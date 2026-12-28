import UnequalMatrixSewing
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Finite expansion of actual alternating matrix words

Real linear combinations of Hermitian matrices expand into the actual mixed
realignment words. Gaussian estimates can therefore be applied to each word
without treating the polynomial expansion as an assumption.
-/
namespace ReflectedEntropy.MatrixWordExpansion
noncomputable section
open Matrix MeasureTheory UnequalMatrixSewing BoundaryPermutations
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) :=
  Classical.decEq _
set_option maxHeartbeats 1200000
variable {A B K Ω : Type*} [Fintype A] [Fintype B] [Fintype K]

omit [Fintype A] in
theorem hermitian_sum_real_smul (c : K → ℝ) (R : K → Matrix A A ℂ)
    (hR : ∀ k, (R k).IsHermitian) : (∑ k, c k • R k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, star_sum,
    StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [mul_comm] using congrArg ((c k : ℂ) * ·) ((hR k).apply a b)

/-- The finite expansion uses one independently selected Taylor degree at
each replica position, including the conjugated positions. -/
theorem alternatingTrace_sum (ell : ℕ) (hell : 0 < ell)
    (c : Replica ell → K → ℝ) (R : Replica ell → K → Matrix (A × B) (A × B) ℂ)
    (hR : ∀ d k, (R d k).IsHermitian) :
    alternatingTrace ell (fun d => ∑ k, c d k • R d k) =
      ∑ k : Replica ell → K, (∏ d, (c d (k d) : ℂ)) *
        alternatingTrace ell (fun d => R d (k d)) := by
  rw [alternatingTrace_eq_matchings ell hell _
    (fun d => hermitian_sum_real_smul (c d) (R d) (hR d))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum, alternatingTrace_eq_matchings ell hell _ (fun d => hR d (k d))]

theorem alternatingTrace_sum_re (ell : ℕ) (hell : 0 < ell)
    (c : Replica ell → K → ℝ) (R : Replica ell → K → Matrix (A × B) (A × B) ℂ)
    (hR : ∀ d k, (R d k).IsHermitian) :
    (alternatingTrace ell (fun d => ∑ k, c d k • R d k)).re =
      ∑ k : Replica ell → K, (∏ d, c d (k d)) *
        (alternatingTrace ell (fun d => R d (k d))).re := by
  rw [alternatingTrace_sum ell hell c R hR]
  simp only [← Complex.ofReal_prod, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

variable [MeasurableSpace Ω]

theorem integral_alternatingTrace_sum_re (μ : Measure Ω) (ell : ℕ) (hell : 0 < ell)
    (c : Replica ell → K → ℝ)
    (R : Replica ell → K → Ω → Matrix (A × B) (A × B) ℂ)
    (hR : ∀ d k x, (R d k x).IsHermitian)
    (hI : ∀ k : Replica ell → K,
      Integrable (fun x => (alternatingTrace ell (fun d => R d (k d) x)).re) μ) :
    (∫ x, (alternatingTrace ell (fun d => ∑ k, c d k • R d k x)).re ∂μ) =
      ∑ k : Replica ell → K, (∏ d, c d (k d)) *
        ∫ x, (alternatingTrace ell (fun d => R d (k d) x)).re ∂μ := by
  simp_rw [alternatingTrace_sum_re ell hell c _ (fun d k => hR d k _)]
  rw [integral_finset_sum _ (fun k _ => (hI k).const_mul _)]
  simp only [integral_const_mul]

theorem abs_integral_alternatingTrace_sum_re_le (μ : Measure Ω) (ell : ℕ) (hell : 0 < ell)
    (c : Replica ell → K → ℝ)
    (R : Replica ell → K → Ω → Matrix (A × B) (A × B) ℂ)
    (hR : ∀ d k x, (R d k x).IsHermitian)
    (hI : ∀ k : Replica ell → K,
      Integrable (fun x => (alternatingTrace ell (fun d => R d (k d) x)).re) μ)
    (b : (Replica ell → K) → ℝ)
    (hb : ∀ k, |∫ x, (alternatingTrace ell (fun d => R d (k d) x)).re ∂μ| ≤ b k) :
    |∫ x, (alternatingTrace ell (fun d => ∑ k, c d k • R d k x)).re ∂μ| ≤
      ∑ k : Replica ell → K, |∏ d, c d (k d)| * b k := by
  rw [integral_alternatingTrace_sum_re μ ell hell c R hR hI]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)

#print axioms hermitian_sum_real_smul
#print axioms alternatingTrace_sum
#print axioms alternatingTrace_sum_re
#print axioms integral_alternatingTrace_sum_re
#print axioms abs_integral_alternatingTrace_sum_re_le
end
end ReflectedEntropy.MatrixWordExpansion
