import NetworkPolynomial
import GaussianPolynomialNull
import ReflectedState
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Deterministic network witnesses and almost-sure nonvanishing

A nonzero deterministic bond-coefficient sum witnesses a nonzero amplitude
polynomial. Its actual Gaussian zero set is null; the actual reduced Gram
matrix is consequently nonzero almost surely. Arbitrary canceling kernels
are not assumed to satisfy this condition.
-/

namespace ReflectedEntropy.NetworkPolynomialNonzero
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianMoments
open ComplexGaussianMoments ComplexGaussianWick TensorNetworkWick TensorScaling
open NetworkReplicaMatrix NetworkPolynomialParts NetworkPolynomial GaussianPolynomialNull
open scoped BigOperators ComplexOrder
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]

/-- A concrete sample with every complex coordinate equal to the nonzero Gaussian scale. -/
def constantRealSample (J : V → Type*) : (v : V) → J v → Bool → ℝ :=
  fun _ _ b => if b then 0 else 1

theorem tensorEntry_constantRealSample (v : V) (j : J v) :
    tensorEntry (constantRealSample J) v j = gaussianScale := by
  simp [tensorEntry, coordinate, standardComplexCoordinate, constantRealSample]

theorem gaussianAmplitude_constantRealSample {I B : Type*} [Fintype I]
    (K : B → I → ℂ) (localAssignment : (v : V) → I → J v) (b : B) :
    gaussianAmplitude K localAssignment (constantRealSample J) b =
      (∑ i, K b i) * gaussianScale ^ Fintype.card V := by
  simp only [gaussianAmplitude, contractionAmplitude, tensorEntry_constantRealSample,
    Finset.prod_const, Finset.card_univ, Finset.sum_mul]

theorem gaussianScale_ne_zero : gaussianScale ≠ 0 := by
  intro hz
  have H := gaussianScale_square
  rw [hz] at H
  norm_num at H

/-- Nontriviality is discharged by an explicit sample, not supplied as a Gaussian hypothesis. -/
theorem amplitudePolynomial_ne_zero {I B : Type*} [Fintype I]
    (K : B → I → ℂ) (localAssignment : (v : V) → I → J v) (b : B)
    (hK : (∑ i, K b i) ≠ 0) : amplitudePolynomial K localAssignment b ≠ 0 := by
  intro hz
  have H := eval_amplitudePolynomial K localAssignment (constantRealSample J) b
  rw [hz] at H
  have hval : gaussianAmplitude K localAssignment (constantRealSample J) b ≠ 0 := by
    rw [gaussianAmplitude_constantRealSample]
    exact mul_ne_zero hK (pow_ne_zero _ gaussianScale_ne_zero)
  apply hval
  simpa [evalReal] using H.symm

/-- Actual amplitude nonvanishing almost everywhere under the independent tensor Gaussian law. -/
theorem gaussianAmplitude_ae_ne_zero {I B : Type*} [Fintype I]
    (K : B → I → ℂ) (localAssignment : (v : V) → I → J v) (b : B)
    (hK : (∑ i, K b i) ≠ 0) :
    ∀ᵐ x ∂tensorEnsemble J, gaussianAmplitude K localAssignment x b ≠ 0 := by
  have H := gaussian_polynomial_ae_ne_zero (amplitudePolynomial K localAssignment b)
    (amplitudePolynomial_ne_zero K localAssignment b hK)
  rw [← flattenTensor_measurePreserving.map_eq] at H
  have H' := ae_of_ae_map flattenTensor_measurable.aemeasurable H
  filter_upwards [H'] with x hx
  simpa only [eval_amplitudePolynomial] using hx

/-- The actual rectangular amplitude matrix, including all boundary factors. -/
def amplitudeMatrix {I B C : Type*} [Fintype I]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) : Matrix B C ℂ :=
  fun b c => gaussianAmplitude K localAssignment x (b,c)

theorem networkGramMatrix_eq_gram {I B C : Type*} [Fintype I] [Fintype B] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) :
    networkGramMatrix K localAssignment x = amplitudeMatrix K localAssignment x *
      (amplitudeMatrix K localAssignment x).conjTranspose := rfl

theorem networkGramMatrix_posSemidef {I B C : Type*} [Fintype I] [Fintype B] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) : (networkGramMatrix K localAssignment x).PosSemidef := by
  rw [networkGramMatrix_eq_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem networkGramMatrix_isHermitian {I B C : Type*} [Fintype I] [Fintype B] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) : (networkGramMatrix K localAssignment x).IsHermitian :=
  (networkGramMatrix_posSemidef K localAssignment x).isHermitian

/-- A nonzero boundary amplitude forces a strictly positive Gram diagonal. -/
theorem networkGramMatrix_diagonal_re_pos {I B C : Type*}
    [Fintype I] [Fintype B] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) (b : B) (c : C)
    (hx : gaussianAmplitude K localAssignment x (b,c) ≠ 0) :
    0 < (networkGramMatrix K localAssignment x b b).re := by
  unfold networkGramMatrix gaussianGram
  have H : (∑ c', gaussianAmplitude K localAssignment x (b,c') *
      star (gaussianAmplitude K localAssignment x (b,c'))).re =
      ∑ c', Complex.normSq (gaussianAmplitude K localAssignment x (b,c')) := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  rw [H]
  exact Finset.sum_pos' (fun c' _ => Complex.normSq_nonneg _)
    ⟨c, Finset.mem_univ c, Complex.normSq_pos.mpr hx⟩

/-- The genuine reduced Gram matrix is nonzero almost surely. -/
theorem networkGramMatrix_ae_ne_zero {I B C : Type*}
    [Fintype I] [Fintype B] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (b : B) (c : C) (hK : (∑ i, K (b,c) i) ≠ 0) :
    ∀ᵐ x ∂tensorEnsemble J, networkGramMatrix K localAssignment x ≠ 0 := by
  filter_upwards [gaussianAmplitude_ae_ne_zero K localAssignment (b,c) hK] with x hx
  intro hz
  have H := networkGramMatrix_diagonal_re_pos K localAssignment x b c hx
  rw [hz] at H
  simp at H

#print axioms tensorEntry_constantRealSample
#print axioms gaussianAmplitude_constantRealSample
#print axioms gaussianScale_ne_zero
#print axioms amplitudePolynomial_ne_zero
#print axioms gaussianAmplitude_ae_ne_zero
#print axioms networkGramMatrix_eq_gram
#print axioms networkGramMatrix_posSemidef
#print axioms networkGramMatrix_isHermitian
#print axioms networkGramMatrix_diagonal_re_pos
#print axioms networkGramMatrix_ae_ne_zero

end
end ReflectedEntropy.NetworkPolynomialNonzero
