import RealIndexDual
import SchattenEnsembleInterpolation

/-! # Exact real-index scales for the final Gaussian entropy assembly -/
namespace ReflectedEntropy.ReplicaEntropyScales
noncomputable section
open RealIndexDual

theorem holder_conjugate (p : ℝ) (hp : 1 < p) :
    p.HolderConjugate (conjugateExponent p) :=
  (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl

theorem conjugate_le_two (p : ℝ) (hp : 2 ≤ p) : conjugateExponent p ≤ 2 := by
  unfold conjugateExponent
  apply (div_le_iff₀ (by linarith : 0 < p - 1)).mpr
  linarith

theorem primal_moment_exponent (n gap internal : ℝ) (hn : 1 < n) :
    (2 * n) * (gap + dualExponent (2 * n) gap internal) =
      replicaCost n gap internal := by
  have H := powered_exponent (2 * n) gap internal (by linarith)
  have hn2 : 2 * n / 2 = n := by ring
  rw [hn2] at H
  linarith

theorem dual_moment_exponent (p outer boundary internal : ℝ) (hp : 1 < p) :
    conjugateExponent p * dualExponent p (boundary - outer) internal =
      conjugateExponent p * outer / 2 -
        replicaCost (conjugateExponent p / 2) boundary internal := by
  unfold dualExponent replicaCost
  have hq := (conjugate_gt_one p hp)
  have hq0 : conjugateExponent p ≠ 0 := by linarith
  field_simp
  ring

theorem entropy_exponent (n gap internal : ℝ) (hn : 1 < n) :
    (2 * n) * (gap + dualExponent (2 * n) gap internal) / (n - 1) =
      replicaCost n gap internal / (n - 1) := by
  rw [primal_moment_exponent n gap internal hn]

/-- Using the unscaled normalized component as the witness avoids an
extra square-root scalar in its polynomial representation. -/
theorem unscaled_witness_primal_exponent (n outer boundary internal : ℝ) (hn : 1 < n) :
    (2 * n) * ((boundary - outer / 2) + dualExponent (2 * n) boundary internal) =
      replicaCost n (boundary - outer) internal := by
  rw [dual_exponent_eq _ _ _ (by linarith : 1 < 2 * n)]
  unfold replicaCost
  have hn0 : n ≠ 0 := by linarith
  field_simp
  ring

theorem unscaled_witness_dual_exponent (p boundary internal : ℝ) (hp : 1 < p) :
    conjugateExponent p * dualExponent p boundary internal =
      -replicaCost (conjugateExponent p / 2) boundary internal := by
  simpa only [sub_zero, mul_zero, zero_div, zero_sub] using
    dual_moment_exponent p 0 boundary internal hp

theorem exists_approximation_order (α F : ℝ) (hα : 0 < α) :
    ∃ D : ℕ, F < α * (D + 1) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (F / α)
  refine ⟨D, ?_⟩
  have h := (div_lt_iff₀ hα).mp hD
  nlinarith

#print axioms holder_conjugate
#print axioms conjugate_le_two
#print axioms primal_moment_exponent
#print axioms dual_moment_exponent
#print axioms entropy_exponent
#print axioms unscaled_witness_primal_exponent
#print axioms unscaled_witness_dual_exponent
#print axioms exists_approximation_order
end
end ReflectedEntropy.ReplicaEntropyScales
