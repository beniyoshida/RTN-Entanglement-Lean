import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Actual polynomial approximations to purification powers

The polynomial vanishes exactly at zero and equals one at one. Its
approximation order is proved from the actual analytic expansion of
real powers near one, rather than supplied as a Taylor-error assumption.
Only existence of the coefficients and their finite degree are needed
by the network estimates.
-/

namespace ReflectedEntropy.PurificationTaylor
noncomputable section
open Filter Asymptotics Polynomial Set
open scoped Topology BigOperators

theorem analyticAt_rpow_one (a : ℝ) : AnalyticAt ℝ (fun x : ℝ => x ^ a) 1 := by
  have h : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log x * a)) 1 :=
    analyticAt_rexp.comp ((analyticAt_log (by norm_num : (0 : ℝ) < 1)).mul analyticAt_const)
  apply h.congr
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  exact (Real.rpow_def_of_pos hx a).symm

def powerSeries (a : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  (analyticAt_rpow_one a).choose

theorem powerSeries_has (a : ℝ) : HasFPowerSeriesAt (fun x : ℝ => x ^ a) (powerSeries a) 1 :=
  (analyticAt_rpow_one a).choose_spec

theorem powerSeries_diagonal (a x : ℝ) (k : ℕ) :
    powerSeries a k (fun _ => x) = x ^ k * powerSeries a k (fun _ => 1) := by
  simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (powerSeries a k).map_smul_univ (fun _ => x) (fun _ => (1 : ℝ))

def scalarPolynomial (a : ℝ) (J : ℕ) : Polynomial ℝ :=
  X * ∑ k ∈ Finset.range (J + 1),
    C (powerSeries (a - 1) k (fun _ => 1)) * (X - C 1) ^ k

theorem scalarPolynomial_zero (a : ℝ) (J : ℕ) : (scalarPolynomial a J).eval 0 = 0 := by
  simp [scalarPolynomial]

theorem scalarPolynomial_one (a : ℝ) (J : ℕ) : (scalarPolynomial a J).eval 1 = 1 := by
  have h0 := (powerSeries_has (a - 1)).coeff_zero (fun _ => (1 : ℝ))
  simp only [Real.one_rpow] at h0
  change (powerSeries (a - 1)).coeff 0 = 1 at h0
  simp only [scalarPolynomial, eval_mul, eval_X, eval_finset_sum, eval_C,
    eval_pow, eval_sub, sub_self, one_mul]
  rw [Finset.sum_range_succ']
  simp [h0]

theorem scalarPolynomial_degree (a : ℝ) (J : ℕ) :
    (scalarPolynomial a J).natDegree ≤ J + 1 := by
  unfold scalarPolynomial
  refine natDegree_mul_le.trans ?_
  have hsum : (∑ k ∈ Finset.range (J + 1),
      C (powerSeries (a - 1) k (fun _ => 1)) * (X - C 1) ^ k).natDegree ≤ J := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    refine natDegree_mul_le.trans ?_
    simpa only [natDegree_C, natDegree_pow, natDegree_X_sub_C, zero_add, Nat.mul_one]
      using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simpa only [natDegree_X, Nat.add_comm 1 J] using Nat.add_le_add_left hsum 1

theorem scalarPolynomial_eval (a : ℝ) (J : ℕ) (x : ℝ) :
    (scalarPolynomial a J).eval x = x * (powerSeries (a - 1)).partialSum (J + 1) (x - 1) := by
  simp only [scalarPolynomial, eval_mul, eval_X, eval_finset_sum, eval_C, eval_pow,
    eval_sub, FormalMultilinearSeries.partialSum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [powerSeries_diagonal (a - 1) (x - 1) k]
  ring

/-- The local approximation has any prescribed finite order. -/
theorem scalarPolynomial_error_isBigO (a : ℝ) (J : ℕ) :
    (fun y : ℝ => (1 + y) ^ a - (scalarPolynomial a J).eval (1 + y))
      =O[𝓝 0] (fun y => |y| ^ (J + 1)) := by
  have hrem := (powerSeries_has (a - 1)).isBigO_sub_partialSum_pow (J + 1)
  have hlin : (fun y : ℝ => 1 + y) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    ((continuous_const.add continuous_id).tendsto 0).isBigO_one ℝ
  have H := hlin.mul hrem
  have heq : (fun y : ℝ => (1 + y) *
      ((1 + y) ^ (a - 1) - (powerSeries (a - 1)).partialSum (J + 1) y)) =ᶠ[𝓝 0]
      (fun y => (1 + y) ^ a - (scalarPolynomial a J).eval (1 + y)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy
    have hypos : 0 < 1 + y := by change -1 < y at hy; linarith
    rw [scalarPolynomial_eval, add_sub_cancel_left]
    have hp : (1 + y) * (1 + y) ^ (a - 1) = (1 + y) ^ a := by
      calc
        _ = (1 + y) ^ (1 : ℝ) * (1 + y) ^ (a - 1) := by rw [Real.rpow_one]
        _ = (1 + y) ^ (1 + (a - 1)) := (Real.rpow_add hypos _ _).symm
        _ = _ := by congr 1; ring
    rw [mul_sub, hp]
  exact H.congr' heq (Eventually.of_forall (fun y => by simp [Real.norm_eq_abs]))

/-- A genuine radius and constant can be chosen before the spectrum or
matrix dimension is supplied. -/
theorem scalarPolynomial_error_bound (a : ℝ) (J : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ x : ℝ, |x - 1| < δ →
        |x ^ a - (scalarPolynomial a J).eval x| ≤ C * |x - 1| ^ (J + 1) := by
  obtain ⟨C, hC, hbound⟩ := (scalarPolynomial_error_isBigO a J).exists_pos
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  refine ⟨C, min r (1 / 2), hC, lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  intro x hx
  have hy : dist (x - 1) 0 < r := by
    simpa only [Real.dist_eq, sub_zero] using hx.trans_le (min_le_left _ _)
  have he := H hy
  have heq : 1 + (x - 1) = x := by ring
  simpa only [Real.norm_eq_abs, heq, abs_pow, abs_abs] using he

#print axioms analyticAt_rpow_one
#print axioms powerSeries_has
#print axioms powerSeries_diagonal
#print axioms scalarPolynomial_zero
#print axioms scalarPolynomial_one
#print axioms scalarPolynomial_degree
#print axioms scalarPolynomial_eval
#print axioms scalarPolynomial_error_isBigO
#print axioms scalarPolynomial_error_bound

end
end ReflectedEntropy.PurificationTaylor
