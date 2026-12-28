import WedgeWeight
import WedgeCut

/-! # Geometric lower bound for the true moment on the two flatness events -/
namespace ReflectedEntropy.WedgeOverlap
noncomputable section
open Matrix Realignment ReflectedState
open scoped BigOperators ComplexOrder Matrix.L2OpNorm
set_option maxHeartbeats 1800000
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem entropy_tail (X H : Matrix (A × B) (A × B) ℂ)
    (χ c b g n ε : ℝ) (hχ : 0 < χ) (hn : 1 < n) (he : ε < 1)
    (hH : H.IsHermitian) (hX : 0 < frobeniusSq X) (hZ : 0 < frobeniusSq H)
    (hr : ((realign H).rank : ℝ) ≤ χ ^ (2*g))
    (hw : |weight X H / (χ^b / χ^c) - 1| ≤ ε) :
    (1-ε)^n * χ^(-replicaCost n (c-b) g) ≤
      Real.exp ((1-n) * DensityEntropy.renyi (realign X) n) := by
  have hp : 0 < 1-ε := sub_pos.mpr he
  have hn' : 0 < n := by linarith
  have hu : (1-ε) * (χ^b / χ^c) ≤ weight X H :=
    (le_div_iff₀ (by positivity : 0 < χ^b / χ^c)).mp (by linarith [(abs_le.mp hw).1])
  have hm := moment_lower X H (χ^(2*g)) n (by positivity) hn hH hX hZ hr
  have hl := le_trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow
    (by positivity : 0 ≤ (1-ε) * (χ^b / χ^c)) hu hn'.le) (by positivity)) hm
  have ht : 0 < moment X n := lt_of_lt_of_le (by positivity) hl
  unfold moment at ht
  unfold DensityEntropy.renyi
  rw [renyiEntropy_eq_matrix_trace _ _ hn', mul_div_cancel₀ _ (by linarith : (1:ℝ)-n ≠ 0),
    Real.exp_log ht]
  apply le_trans _ hl
  rw [← Real.rpow_sub hχ, Real.mul_rpow hp.le (by positivity),← Real.rpow_mul hχ.le,
    ← Real.rpow_mul hχ.le,mul_div_assoc,← Real.rpow_sub hχ]
  exact le_of_eq (by unfold replicaCost;ring_nf)

#print axioms entropy_tail
end
end ReflectedEntropy.WedgeOverlap
