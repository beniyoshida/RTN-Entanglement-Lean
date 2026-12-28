import PhysicalCenteredPowers
import MatrixWordExpansion
import GaussianConditionalPolynomial
import SingularValueMoments

/-! # Normalization and positivity of actual centered mixed network moments -/
namespace ReflectedEntropy.PhysicalCenteredMomentScaling
noncomputable section
open Equiv Matrix MeasureTheory TensorContractions TensorNetworkWick
open GaussianBlockConditional GaussianBlockFamilyConditional MatrixBlockConditional
open UnequalMatrixSewing BoundaryPermutations PhysicalCenteredPowers
open UnequalReplicaMoment UnequalReplicaEnsemble CenteredNetworkNormalization
open GraphBoundarySewing ThreeBoundarySewing NetworkReplicaPhysicalCorrelation
open FlowExistence QuotientCut UnequalNetworkEnergy
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem hermitian_real_smul {I : Type*} (s : ℝ) (M : Matrix I I ℂ)
    (hM : M.IsHermitian) : (s • M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp only [Matrix.smul_apply, Complex.real_smul, StarMul.star_mul,
    Complex.star_def, Complex.conj_ofReal]
  simpa only [mul_comm] using congrArg ((s : ℂ) * ·) (hM.apply a b)

/-- Real scalars commute with the actual alternating realignment trace. -/
theorem alternatingTrace_real_smul {A B : Type*} [Fintype A] [Fintype B]
    (ell : ℕ) (hell : 0 < ell) (s : Replica ell → ℝ)
    (R : Replica ell → Matrix (A × B) (A × B) ℂ) (hR : ∀ d, (R d).IsHermitian) :
    alternatingTrace ell (fun d => s d • R d) =
      (∏ d, (s d : ℂ)) * alternatingTrace ell R := by
  rw [alternatingTrace_eq_matchings ell hell _
    (fun d => hermitian_real_smul (s d) (R d) (hR d))]
  simp only [Matrix.smul_apply, Complex.real_smul]
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum, alternatingTrace_eq_matchings ell hell R hR]

def powerScale (χ C0 b : ℝ) (k : ℕ) : ℝ :=
  χ ^ (-C0 / 2) * (χ ^ C0 / b) ^ (k + 1)

def scaledCenteredPower (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B W U : Finset V) (χ C0 : ℝ) (k : ℕ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :=
  powerScale χ C0 (bondDimension dim) k •
    centeredRawPower ends dim active A B W U k x

theorem scaledCenteredPower_isHermitian (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B W U : Finset V) (χ C0 : ℝ) (k : ℕ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (scaledCenteredPower ends dim active A B W U χ C0 k x).IsHermitian :=
  hermitian_real_smul _ _ (centeredRawPower_isHermitian ends dim active A B W U k x)

theorem product_powerScale {ell : ℕ} (k : Replica ell → ℕ)
    (χ C0 b : ℝ) (hχ : 0 < χ) :
    (∏ d, powerScale χ C0 b (k d)) =
      boundaryNormalization χ C0 (totalLabels k) ell / b ^ totalLabels k := by
  unfold powerScale
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow_eq_pow_sum, div_pow]
  simp only [Replica, Fintype.card_sum, Fintype.card_fin]
  rw [← Real.rpow_mul_natCast hχ.le, ← Real.rpow_mul_natCast hχ.le]
  rw [← mul_div_assoc, ← Real.rpow_add hχ]
  unfold boundaryNormalization totalLabels
  congr 2
  push_cast
  ring

/-- Actual centered mixed matrix words are integrable, derived from their
finite graph observable rather than assumed. -/
theorem mixed_centered_trace_integrable {ell : ℕ} (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B W U : Finset V) :
    Integrable (fun x => alternatingTrace ell
      (fun d => centeredRawPower ends dim active A B W U (k d) x))
      (tensorEnsemble (LocalIndex ends dim)) := by
  have he := funext (mixed_centered_trace_eq_observable ends dim active A B W U ell hell k)
  rw [he]
  exact CenteredNetworkBlockReplica.observable_integrable _ _ _ _ _ _ _

/-- The normalized expected mixed word is nonnegative: its exact Wick sum
has positive real diagram weights even though individual words can vary in sign. -/
theorem normalized_mixed_trace_nonneg {ell : ℕ} (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B W U : Finset V) (weight : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    0 ≤ ((∫ x, alternatingTrace ell
      (fun d => centeredRawPower ends dim active A B W U (k d) x)
      ∂tensorEnsemble (LocalIndex ends dim)) /
      ∏ e, (dim e : ℂ)^Fintype.card (UnequalBoundary.Label k)).re := by
  have he := funext (mixed_centered_trace_eq_observable ends dim active A B W U ell hell k)
  rw [he, CenteredNetworkBlockReplica.observable_flat_wick ends dim active
    (centerMask U) (averageMask W U) Sigma.fst
    (vertexTwist A B (UnequalBoundary.sewn k (gA ell)) (UnequalBoundary.sewn k (gB ell)) 1)
    weight χ hχ hdim]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg hχ.le _)

/-- Bond powers in the actual replica denominator equal the total bond
normalization to the genuine unequal replica count. -/
theorem replica_denominator_eq {ell : ℕ} (k : Replica ell → ℕ) (dim : E → ℕ) :
    (∏ e, (dim e : ℂ)^Fintype.card (UnequalBoundary.Label k)) =
      ((bondDimension dim : ℝ) : ℂ)^totalLabels k := by
  rw [Finset.prod_pow]
  simp only [bondDimension, Complex.ofReal_prod, Complex.ofReal_natCast,
    UnequalNetworkEnergy.replica_label_card, totalLabels]

theorem scaled_mixed_trace_integrable {ell : ℕ} (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B W U : Finset V) (χ C0 : ℝ) :
    Integrable (fun x => alternatingTrace ell
      (fun d => scaledCenteredPower ends dim active A B W U χ C0 (k d) x))
      (tensorEnsemble (LocalIndex ends dim)) := by
  simp only [scaledCenteredPower, alternatingTrace_real_smul ell hell _ _
    (fun d => centeredRawPower_isHermitian ends dim active A B W U (k d) _)]
  exact (mixed_centered_trace_integrable hell k ends dim active A B W U).const_mul _

/-- Exact normalization of the actual scaled mixed physical word. -/
theorem scaled_mixed_trace_integral_eq {ell : ℕ} (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B W U : Finset V) (χ C0 : ℝ) (hχ : 0 < χ) :
    (∫ x, (alternatingTrace ell
      (fun d => scaledCenteredPower ends dim active A B W U χ C0 (k d) x)).re
      ∂tensorEnsemble (LocalIndex ends dim)) =
    boundaryNormalization χ C0 (totalLabels k) ell *
      ((∫ x, alternatingTrace ell
        (fun d => centeredRawPower ends dim active A B W U (k d) x)
        ∂tensorEnsemble (LocalIndex ends dim)) /
        ∏ e, (dim e : ℂ)^Fintype.card (UnequalBoundary.Label k)).re := by
  have hir := integral_re (scaled_mixed_trace_integrable hell k ends dim active A B W U χ C0)
  simp only [RCLike.re_eq_complex_re] at hir
  rw [hir]
  simp only [scaledCenteredPower, alternatingTrace_real_smul ell hell _ _
    (fun d => centeredRawPower_isHermitian ends dim active A B W U (k d) _)]
  rw [integral_const_mul]
  simp only [← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [product_powerScale k χ C0 _ hχ, replica_denominator_eq k dim,
    ← Complex.ofReal_pow, Complex.div_ofReal_re]
  ring

/-- The genuinely integrated scaled physical mixed word obeys the cut
estimate in absolute value, including arbitrary signs of Taylor coefficients. -/
theorem abs_scaled_mixed_moment_upper {ell : ℕ} (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W U D : Finset V) (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    |∫ x, (alternatingTrace ell
      (fun d => scaledCenteredPower ends dim (bulkMask A B C) A B W U
        χ (cutCapacity ends weight W) (k d) x)).re
      ∂tensorEnsemble (LocalIndex ends dim)| ≤
      ((totalLabels k).factorial : ℝ)^Fintype.card V *
        χ^(-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  have hpos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ
  rw [scaled_mixed_trace_integral_eq hell k ends dim _ A B W U χ _ hpos,
    abs_mul, abs_of_nonneg (show 0 ≤ boundaryNormalization χ
      (cutCapacity ends weight W) (totalLabels k) ell from Real.rpow_nonneg hpos.le _),
    abs_of_nonneg (normalized_mixed_trace_nonneg hell k ends dim _ A B W U weight χ hpos hdim)]
  exact mixed_centered_moment_upper hell k ends dim weight A B C W U D hgeo χ hχ hdim

#print axioms hermitian_real_smul
#print axioms alternatingTrace_real_smul
#print axioms scaledCenteredPower_isHermitian
#print axioms product_powerScale
#print axioms mixed_centered_trace_integrable
#print axioms normalized_mixed_trace_nonneg
#print axioms replica_denominator_eq
#print axioms scaled_mixed_trace_integrable
#print axioms scaled_mixed_trace_integral_eq
#print axioms abs_scaled_mixed_moment_upper
end
end ReflectedEntropy.PhysicalCenteredMomentScaling
