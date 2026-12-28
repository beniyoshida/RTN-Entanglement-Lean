import SchattenTriangle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Continuity and measurability of actual Schatten observables

The estimates use actual Gram singular values. A finite-dimensional
Frobenius comparison and the proved reverse triangle inequality give
continuity without any assumption about measurable eigenvector choices.
-/

namespace ReflectedEntropy.SchattenMeasurable
noncomputable section
open MeasureTheory Matrix ReflectedState SingularValueMoments SchattenInequalities SchattenTriangle
open scoped BigOperators Topology

instance matrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))

instance matrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

omit [DecidableEq A] [Fintype A] [Fintype B] in
theorem continuous_coefficientVector :
    Continuous (coefficientVector : Matrix A B ℂ → EuclideanSpace ℂ (A × B)) := by
  exact (PiLp.continuous_equiv_symm 2 _).comp
    (continuous_pi (fun ab => (continuous_apply ab.2).comp (continuous_apply ab.1)))

omit [DecidableEq A] in
theorem continuous_frobeniusNorm : Continuous (frobeniusNorm : Matrix A B ℂ → ℝ) := by
  change Continuous (fun C : Matrix A B ℂ => frobeniusNorm C)
  simpa only [frobeniusNorm_eq_norm] using
    (continuous_coefficientVector (A := A) (B := B)).norm

theorem singularValue_le_frobeniusNorm (C : Matrix A B ℂ) (a : A) :
    singularValue C a ≤ frobeniusNorm C := by
  apply (sq_le_sq₀ (singularValue_nonneg C a) (frobeniusNorm_nonneg C)).mp
  rw [singularValue_sq, frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg C)]
  rw [← gramEigenvalue_sum C]
  exact Finset.single_le_sum (fun b _ => gramEigenvalue_nonneg C b) (Finset.mem_univ a)

theorem singularMoment_le_card_frobenius (C : Matrix A B ℂ) (p : ℝ) (hp : 0 < p) :
    singularMoment C p ≤ (Fintype.card A : ℝ) * frobeniusNorm C ^ p := by
  unfold singularMoment
  calc
    _ ≤ ∑ _a ∈ positiveSingularSpectrum C, frobeniusNorm C ^ p :=
      Finset.sum_le_sum (fun a _ => Real.rpow_le_rpow (singularValue_nonneg C a)
        (singularValue_le_frobeniusNorm C a) hp.le)
    _ ≤ ∑ _a : A, frobeniusNorm C ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Real.rpow_nonneg (frobeniusNorm_nonneg C) _)
    _ = _ := by simp

theorem schatten_le_card_frobenius (C : Matrix A B ℂ) (p : ℝ) (hp : 0 < p) :
    schatten C p ≤ (Fintype.card A : ℝ) ^ (1 / p) * frobeniusNorm C := by
  have h := Real.rpow_le_rpow (singularMoment_nonneg C p)
    (singularMoment_le_card_frobenius C p hp) (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (frobeniusNorm_nonneg C) _),
    ← Real.rpow_mul (frobeniusNorm_nonneg C)] at h
  have he : p * (1 / p) = 1 := by field_simp
  simpa only [he, Real.rpow_one, schatten] using h

theorem continuous_schatten (p : ℝ) (hp : 1 < p) :
    Continuous (fun C : Matrix A B ℂ => schatten C p) := by
  apply continuous_iff_continuousAt.mpr
  intro C
  have hzero : ContinuousAt (fun D : Matrix A B ℂ =>
      (Fintype.card A : ℝ) ^ (1 / p) * frobeniusNorm (D - C)) C :=
    (continuous_const.mul (continuous_frobeniusNorm.comp
      (continuous_id.sub continuous_const))).continuousAt
  have hlim : Filter.Tendsto (fun D : Matrix A B ℂ =>
      (Fintype.card A : ℝ) ^ (1 / p) * frobeniusNorm (D - C)) (𝓝 C) (𝓝 0) := by
    have hz : frobeniusNorm (C - C) = 0 := by
      simp [frobeniusNorm, frobeniusSq]
    simpa only [hz, mul_zero] using hzero.tendsto
  have hbound : ∀ D : Matrix A B ℂ, |schatten D p - schatten C p| ≤
      (Fintype.card A : ℝ) ^ (1 / p) * frobeniusNorm (D - C) := fun D =>
    (abs_schatten_sub_le D C p hp).trans (schatten_le_card_frobenius _ p (by linarith))
  have habs := squeeze_zero (fun _ => abs_nonneg _) hbound hlim
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr (by
    simpa only [Real.norm_eq_abs] using habs)

theorem measurable_schatten (p : ℝ) (hp : 1 < p) :
    Measurable (fun C : Matrix A B ℂ => schatten C p) :=
  (continuous_schatten p hp).measurable

theorem continuous_singularMoment (p : ℝ) (hp : 1 < p) :
    Continuous (fun C : Matrix A B ℂ => singularMoment C p) := by
  have heq : (fun C : Matrix A B ℂ => singularMoment C p) =
      (fun C => schatten C p ^ p) := by
    funext C
    exact (schatten_pow C p (by linarith)).symm
  rw [heq]
  exact (continuous_schatten p hp).rpow_const (fun _ => Or.inr (by linarith))

theorem measurable_singularMoment (p : ℝ) (hp : 1 < p) :
    Measurable (fun C : Matrix A B ℂ => singularMoment C p) :=
  (continuous_singularMoment p hp).measurable

#print axioms matrixMeasurableSpace
#print axioms matrixBorelSpace
#print axioms continuous_coefficientVector
#print axioms continuous_frobeniusNorm
#print axioms singularValue_le_frobeniusNorm
#print axioms singularMoment_le_card_frobenius
#print axioms schatten_le_card_frobenius
#print axioms continuous_schatten
#print axioms measurable_schatten
#print axioms continuous_singularMoment
#print axioms measurable_singularMoment

end
end ReflectedEntropy.SchattenMeasurable
