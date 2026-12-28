import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A valid spectral form of Lemma 32

A cutoff that is Lipschitz on logarithmic coordinates is small when every
rescaled nonzero eigenvalue is close to one. The original trace-distance
hypothesis is replaced by this stronger relative spectral hypothesis.

The final result is the actual finite sum for a matrix element in a diagonal
eigenbasis, with both test vectors normalized. Diagonalization and applying
this bound to a random tensor network are separate obligations.
-/

namespace ReflectedEntropy.CorrectedCutoff

/-- The scalar bound used by the corrected cutoff estimate. -/
theorem cutoff_log_bound (f : ℝ → ℝ) (L δ x : ℝ)
    (hL : 0 ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hx : 1 - δ ≤ x)
    (hzero : ∀ t, 0 ≤ t → f t = 0)
    (hLip : ∀ s t, |f s - f t| ≤ L * |s - t|) :
    |f (Real.log x)| ≤ L * (-Real.log (1 - δ)) := by
  have ha : 0 < 1 - δ := sub_pos.mpr hδ1
  have hapos : 0 < x := lt_of_lt_of_le ha hx
  have hlogbase : Real.log (1 - δ) ≤ 0 :=
    Real.log_nonpos (le_of_lt ha) (by linarith)
  by_cases hlarge : 1 ≤ x
  · rw [hzero _ (Real.log_nonneg hlarge), abs_zero]
    exact mul_nonneg hL (neg_nonneg.mpr hlogbase)
  · have hlogx : Real.log x ≤ 0 :=
      Real.log_nonpos (le_of_lt hapos) (le_of_not_ge hlarge)
    have hsmall := hLip (Real.log x) 0
    rw [hzero 0 le_rfl, sub_zero, sub_zero, abs_of_nonpos hlogx] at hsmall
    exact le_trans hsmall (mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log ha hx)) hL)

/-- Cauchy--Schwarz for two unit vectors, expressed in their coordinates. -/
theorem coordinate_norm_product_sum_le_one {I : Type*} (s : Finset I)
    (u v : I → ℂ)
    (hu : ∑ i ∈ s, ‖u i‖ ^ 2 = 1)
    (hv : ∑ i ∈ s, ‖v i‖ ^ 2 = 1) :
    ∑ i ∈ s, ‖u i‖ * ‖v i‖ ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖)
  rw [hu, hv] at hcs
  nlinarith

/-- The corrected Lemma 32 in a diagonal eigenbasis. The expression is
the matrix element of `f(log x)` on the support; zero eigenvalues are excluded. -/
theorem cutoff_matrix_element_bound {I : Type*} (s : Finset I)
    (f : ℝ → ℝ) (L δ : ℝ) (x : I → ℝ) (u v : I → ℂ)
    (hL : 0 ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hx : ∀ i ∈ s, 1 - δ ≤ x i)
    (hzero : ∀ t, 0 ≤ t → f t = 0)
    (hLip : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hu : ∑ i ∈ s, ‖u i‖ ^ 2 = 1)
    (hv : ∑ i ∈ s, ‖v i‖ ^ 2 = 1) :
    ‖∑ i ∈ s, star (u i) * (f (Real.log (x i)) : ℂ) * v i‖ ≤
      L * (-Real.log (1 - δ)) := by
  have hB : 0 ≤ L * (-Real.log (1 - δ)) := by
    apply mul_nonneg hL
    exact neg_nonneg.mpr (Real.log_nonpos
      (le_of_lt (sub_pos.mpr hδ1)) (by linarith))
  calc
    ‖∑ i ∈ s, star (u i) * (f (Real.log (x i)) : ℂ) * v i‖ ≤
        ∑ i ∈ s, ‖star (u i) * (f (Real.log (x i)) : ℂ) * v i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖u i‖ * (L * (-Real.log (1 - δ))) * ‖v i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cutoff_log_bound f L δ (x i)
          hL hδ0 hδ1 (hx i hi) hzero hLip) (norm_nonneg _)) (norm_nonneg _)
    _ = (L * (-Real.log (1 - δ))) * (∑ i ∈ s, ‖u i‖ * ‖v i‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ L * (-Real.log (1 - δ)) := by
      simpa using mul_le_mul_of_nonneg_left
        (coordinate_norm_product_sum_le_one s u v hu hv) hB

end ReflectedEntropy.CorrectedCutoff

#print axioms ReflectedEntropy.CorrectedCutoff.cutoff_log_bound
#print axioms ReflectedEntropy.CorrectedCutoff.coordinate_norm_product_sum_le_one
#print axioms ReflectedEntropy.CorrectedCutoff.cutoff_matrix_element_bound
