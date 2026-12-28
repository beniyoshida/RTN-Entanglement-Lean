import RealIndexEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# The real-index dual-witness exponent

This formalizes the scalar dual step in the local continuation draft. The
matrix Schatten inequality and probability-space Hölder estimate are exposed
as the explicit numerical interface `corr ≤ primal * dual`; they are not
postulated as axioms and are not established here for random tensor networks.
Given that interface, a correlation lower bound and a dual norm upper bound,
the lower bound and its exact real-index exponent are checked below.
-/

namespace ReflectedEntropy.RealIndexDual

noncomputable section

/-- Hölder's conjugate of a real exponent. -/
def conjugateExponent (p : ℝ) : ℝ := p / (p - 1)

/-- The exponent supplied by the rank/Frobenius bound on the dual witness.
`gap` is b_U-C₀; `internal` is a_U. -/
def dualExponent (p gap internal : ℝ) : ℝ :=
  -gap / 2 + 2 * internal * (1 / conjugateExponent p - 1 / 2)

/-- Exact inverse conjugate relation, valid at every real p>1. -/
theorem inverse_conjugate (p : ℝ) (hp : 1 < p) :
    1 / conjugateExponent p = 1 - 1 / p := by
  have hp0 : p ≠ 0 := ne_of_gt (by linarith)
  have hpm : p - 1 ≠ 0 := ne_of_gt (by linarith)
  unfold conjugateExponent
  field_simp

/-- The dual exponent is strictly above one. -/
theorem conjugate_gt_one (p : ℝ) (hp : 1 < p) :
    1 < conjugateExponent p := by
  unfold conjugateExponent
  apply (lt_div_iff₀ (by linarith : 0 < p - 1)).mpr
  linarith

/-- The rank/Frobenius witness exponent simplifies to the draft's formula. -/
theorem dual_exponent_eq (p gap internal : ℝ) (hp : 1 < p) :
    dualExponent p gap internal = -gap / 2 + internal * (1 - 2 / p) := by
  unfold dualExponent
  rw [inverse_conjugate p hp]
  ring

/-- Dividing the correlation by the dual bound yields exactly -F_U(p/2)/p. -/
theorem correlation_minus_dual (p gap internal : ℝ) (hp : 1 < p) :
    -gap - dualExponent p gap internal =
      -ReflectedEntropy.replicaCost (p / 2) gap internal / p := by
  have hp0 : p ≠ 0 := ne_of_gt (by linarith)
  rw [dual_exponent_eq p gap internal hp]
  unfold ReflectedEntropy.replicaCost
  field_simp
  ring

/-- Raising the root exponent to p recovers exactly the affine replica cost. -/
theorem powered_exponent (p gap internal : ℝ) (hp : 1 < p) :
    (-gap - dualExponent p gap internal) * p =
      -ReflectedEntropy.replicaCost (p / 2) gap internal := by
  rw [correlation_minus_dual p gap internal hp]
  exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

/-- The specialization p=2n reproduces the geometric F_U(n) exactly. -/
theorem real_replica_exponent (n gap internal : ℝ) (hn : 1 < n) :
    (-gap - dualExponent (2 * n) gap internal) * (2 * n) =
      -(n * gap + 2 * (n - 1) * internal) := by
  have hp : 1 < 2 * n := by linarith
  have h := powered_exponent (2 * n) gap internal hp
  simpa [ReflectedEntropy.replicaCost] using h

/-- Basic deterministic extraction of a primal lower bound from a pairing.
The explicit interface is what must be proved using Schatten duality and
probability-space Hölder for the intended matrix-valued random variables. -/
theorem pairing_lower_bound (corr primal dual lower upper : ℝ)
    (hprimal : 0 ≤ primal) (hupper : 0 < upper)
    (hcorr : lower ≤ corr) (hpair : corr ≤ primal * dual)
    (hdual : dual ≤ upper) :
    lower / upper ≤ primal := by
  apply (div_le_iff₀ hupper).mpr
  calc
    lower ≤ corr := hcorr
    _ ≤ primal * dual := hpair
    _ ≤ primal * upper := mul_le_mul_of_nonneg_left hdual hprimal

/-- Quantitative root-moment lower bound with all constants retained.
No integrality restriction on p appears. -/
theorem root_moment_lower_bound
    (χ p gap internal c C corr primal dual : ℝ)
    (hχ : 0 < χ) (hp : 1 < p)
    (_hc : 0 < c) (hC : 0 < C) (hprimal : 0 ≤ primal)
    (hcorr : c * χ ^ (-gap) ≤ corr)
    (hpair : corr ≤ primal * dual)
    (hdual : dual ≤ C * χ ^ dualExponent p gap internal) :
    (c / C) * χ ^ (-ReflectedEntropy.replicaCost (p / 2) gap internal / p)
      ≤ primal := by
  have hbound := pairing_lower_bound corr primal dual
    (c * χ ^ (-gap)) (C * χ ^ dualExponent p gap internal)
    hprimal (mul_pos hC (Real.rpow_pos_of_pos hχ _)) hcorr hpair hdual
  have hid : (c * χ ^ (-gap)) / (C * χ ^ dualExponent p gap internal) =
      (c / C) * χ ^ (-ReflectedEntropy.replicaCost (p / 2) gap internal / p) := by
    rw [← correlation_minus_dual p gap internal hp, Real.rpow_sub hχ]
    ring
  rwa [hid] at hbound

/-- The corresponding lower bound on the p-th moment, rather than its root. -/
theorem moment_lower_bound
    (χ p gap internal c C corr primal dual : ℝ)
    (hχ : 0 < χ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 < C) (hprimal : 0 ≤ primal)
    (hcorr : c * χ ^ (-gap) ≤ corr)
    (hpair : corr ≤ primal * dual)
    (hdual : dual ≤ C * χ ^ dualExponent p gap internal) :
    (c / C) ^ p * χ ^ (-ReflectedEntropy.replicaCost (p / 2) gap internal)
      ≤ primal ^ p := by
  have hroot := root_moment_lower_bound χ p gap internal c C corr primal dual
    hχ hp hc hC hprimal hcorr hpair hdual
  have hroot0 : 0 ≤ (c / C) * χ ^
      (-ReflectedEntropy.replicaCost (p / 2) gap internal / p) :=
    mul_nonneg (le_of_lt (div_pos hc hC)) (Real.rpow_nonneg (le_of_lt hχ) _)
  have hpow := Real.rpow_le_rpow hroot0 hroot (by linarith : 0 ≤ p)
  rw [Real.mul_rpow (le_of_lt (div_pos hc hC))
      (Real.rpow_nonneg (le_of_lt hχ) _),
    ← Real.rpow_mul (le_of_lt hχ)] at hpow
  have hp0 : p ≠ 0 := ne_of_gt (by linarith)
  simpa only [div_mul_cancel₀ _ hp0] using hpow

/-- A power-law lower bound gives the corresponding upper bound on the
negative logarithmic exponent, with its finite-scale constant retained. -/
theorem log_exponent_of_lower_bound (χ K F moment : ℝ)
    (hχ : 1 < χ) (hK : 0 < K)
    (hlower : K * χ ^ (-F) ≤ moment) :
    -Real.log moment / Real.log χ ≤ F - Real.log K / Real.log χ := by
  have hχ0 : 0 < χ := by linarith
  have hlogχ : 0 < Real.log χ := Real.log_pos hχ
  have hbase : 0 < K * χ ^ (-F) :=
    mul_pos hK (Real.rpow_pos_of_pos hχ0 _)
  have hlog := Real.log_le_log hbase hlower
  rw [Real.log_mul (ne_of_gt hK) (ne_of_gt (Real.rpow_pos_of_pos hχ0 _)),
    Real.log_rpow hχ0] at hlog
  apply (div_le_iff₀ hlogχ).mpr
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hlogχ)]
  nlinarith

/-- The actual dual-witness lower bound controls the negative logarithmic
moment exponent for every real p>1, including the correction from constants. -/
theorem dual_log_exponent_upper_bound
    (χ p gap internal c C corr primal dual : ℝ)
    (hχ : 1 < χ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 < C) (hprimal : 0 ≤ primal)
    (hcorr : c * χ ^ (-gap) ≤ corr)
    (hpair : corr ≤ primal * dual)
    (hdual : dual ≤ C * χ ^ dualExponent p gap internal) :
    -Real.log (primal ^ p) / Real.log χ ≤
      ReflectedEntropy.replicaCost (p / 2) gap internal -
        p * Real.log (c / C) / Real.log χ := by
  have hχ0 : 0 < χ := by linarith
  have hlower := moment_lower_bound χ p gap internal c C corr primal dual
    hχ0 hp hc hC hprimal hcorr hpair hdual
  have hlog := log_exponent_of_lower_bound χ ((c / C) ^ p)
    (ReflectedEntropy.replicaCost (p / 2) gap internal) (primal ^ p)
    hχ (Real.rpow_pos_of_pos (div_pos hc hC) _) hlower
  rwa [Real.log_rpow (div_pos hc hC)] at hlog

#print axioms inverse_conjugate
#print axioms conjugate_gt_one
#print axioms dual_exponent_eq
#print axioms correlation_minus_dual
#print axioms powered_exponent
#print axioms real_replica_exponent
#print axioms pairing_lower_bound
#print axioms root_moment_lower_bound
#print axioms moment_lower_bound
#print axioms log_exponent_of_lower_bound
#print axioms dual_log_exponent_upper_bound

end

end ReflectedEntropy.RealIndexDual
