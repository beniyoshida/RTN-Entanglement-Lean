import MomentTail
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Fixed high moments beat the actual cut-space dimension

The finite-component prefactor is independent of the physical dimension.
The empty-component-index case is included using the total field operations.
-/
namespace ReflectedEntropy.FiniteComponentTailLimit
noncomputable section
open Filter
open scoped Topology

theorem tail_bound_power_identity (N ℓ : ℕ) (K χ C₀ gap s : ℝ) (hχ : 0 < χ) :
    (N : ℝ) * ((K * χ ^ C₀ * χ ^ (-(ℓ : ℝ) * gap)) /
      (χ ^ (-s) / N) ^ (2 * ℓ)) =
    ((N : ℝ) ^ (2 * ℓ + 1) * K) * χ ^ (C₀ - (ℓ : ℝ) * (gap - 2 * s)) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hrpow : χ ^ (C₀ - (ℓ : ℝ) * (gap - 2 * s)) =
        χ ^ C₀ * χ ^ (-(ℓ : ℝ) * gap) / (χ ^ (-s)) ^ (2 * ℓ) := by
      rw [← Real.rpow_mul_natCast hχ.le, ← Real.rpow_add hχ, ← Real.rpow_sub hχ]
      congr 1
      push_cast
      ring
    rw [hrpow, div_pow, pow_succ]
    field_simp
    ring

theorem tail_bound_tendsto_zero {I : Type*} (l : Filter I) (χ X : I → ℝ)
    (N : ℕ) (K : ℕ → ℝ) (hK : ∀ ℓ, 0 ≤ K ℓ)
    (C₀ gap s : ℝ) (hgap : 2 * s < gap)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop) (hX : ∀ i, 0 ≤ X i)
    (hbound : ∀ ℓ : ℕ, 0 < ℓ → ∀ i,
      X i ≤ (N : ℝ) * ((K ℓ * χ i ^ C₀ * χ i ^ (-(ℓ : ℝ) * gap)) /
        (χ i ^ (-s) / N) ^ (2 * ℓ))) :
    Tendsto X l (𝓝 0) := by
  obtain ⟨ℓ, hℓ, hexp⟩ := MomentTail.exists_fixed_moment_order C₀ gap s 1 hgap
  let C := (N : ℝ) ^ (2 * ℓ + 1) * K ℓ
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hK ℓ)
  have HB (i : I) : X i ≤ C * χ i ^ (-1 : ℝ) := by
    have H := hbound ℓ hℓ i
    rw [tail_bound_power_identity N ℓ (K ℓ) (χ i) C₀ gap s (zero_lt_one.trans (hχone i))] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hχone i).le hexp) hC)
  apply squeeze_zero hX HB
  have H : Tendsto (fun i => C * χ i ^ (-(1 : ℝ))) l (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hχ)
  simpa only [mul_zero] using H

#print axioms tail_bound_power_identity
#print axioms tail_bound_tendsto_zero
end
end ReflectedEntropy.FiniteComponentTailLimit
