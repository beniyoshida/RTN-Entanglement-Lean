import WedgeOverlap
/-! # A low-rank test against the normalized physical moment -/
namespace ReflectedEntropy.WedgeOverlap
noncomputable section
open Matrix ReflectedState SchattenInequalities SchattenTriangle SingularValueMoments
  RealIndexDual Realignment NetworkReplicaPairing
open scoped BigOperators ComplexOrder Matrix.L2OpNorm
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem rank_holder (X Z : Matrix A B ℂ) (d n : ℝ) (hd : 0 < d) (hn : 1 < n)
    (hr : (Z.rank : ℝ) ≤ d) :
    |(trace (X*Zᴴ)).re| ^ (2*n) ≤ singularMoment X (2*n) * (d ^ (n-1) * frobeniusSq Z ^ n) := by
  let q := conjugateExponent (2*n)
  have hq : 1 < q := conjugate_gt_one _ (by linarith)
  have hq' : q ≤ 2 := ReplicaEntropyScales.conjugate_le_two _ (by linarith)
  have hq0 : 0 < q := by linarith
  have hp : 0 < 2*n := by linarith
  have H := (Complex.abs_re_le_norm (trace (X*Zᴴ))).trans
    (SchattenHolder.trace_pairing_le_schatten X Z (2*n) q (ReplicaEntropyScales.holder_conjugate _ (by linarith)))
  have hs := Real.rpow_le_rpow (abs_nonneg _) H hp.le
  rw [Real.mul_rpow (schatten_nonneg _ _) (schatten_nonneg _ _),schatten_pow _ _ hp] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (singularMoment_nonneg _ _))
  unfold schatten
  rw [← Real.rpow_mul (singularMoment_nonneg _ _)]
  apply (Real.rpow_le_rpow (singularMoment_nonneg _ _)
    (singularMoment_le_of_rank_frobenius_bounds Z q d _ hq0.le hq' hd.le hr le_rfl)
    (show 0 ≤ 1/q*(2*n) by positivity)).trans
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (frobeniusSq_nonneg _) _),
    ← Real.rpow_mul hd.le, ← Real.rpow_mul (frobeniusSq_nonneg _)]
  have hi : 1/q = 1 - 1/(2*n) := inverse_conjugate _ (by linarith)
  rw [show (1-q/2)*(1/q*(2*n)) = n-1 by
        have h : q*(1/q) = 1 := by field_simp
        calc
          _ = (1/q)*(2*n)-q*(1/q)*n := by ring
          _ = n-1 := by rw [h,hi];field_simp;ring,
      show q/2*(1/q*(2*n)) = n by field_simp;ring]

def weight (X H : Matrix A A ℂ) : ℝ :=
  (trace (X * H)).re ^ 2 / (frobeniusSq X * frobeniusSq H)

def moment (X : Matrix (A × B) (A × B) ℂ) (n : ℝ) : ℝ :=
  (trace (cfc (fun x : ℝ => x ^ n) (marginal (realign X)))).re

theorem moment_lower (X H : Matrix (A × B) (A × B) ℂ) (d n : ℝ)
    (hd : 0 < d) (hn : 1 < n) (hH : H.IsHermitian)
    (hX : 0 < frobeniusSq X) (hZ : 0 < frobeniusSq H)
    (hr : ((realign H).rank : ℝ) ≤ d) :
    weight X H ^ n / d ^ (n-1) ≤ moment X n := by
  have G := rank_holder (realign X) (realign H) d n hd hn hr
  rw [← pairing_eq_trace,pairing_realign_eq_trace X H hH,frobeniusSq_realign,
    Real.rpow_mul (abs_nonneg _),Real.rpow_two,sq_abs] at G
  rw [moment, PhysicalMatrixEntropy.marginal_moment_eq_normalized_singularMoment _ n (by linarith),
    frobeniusSq_realign,weight,Real.div_rpow (sq_nonneg _) (by positivity),
    Real.mul_rpow hX.le hZ.le, div_div, mul_assoc, mul_comm (frobeniusSq H ^ n), ← div_div]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr G) (by positivity)

#print axioms rank_holder
#print axioms moment_lower
end
end ReflectedEntropy.WedgeOverlap
