import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite diagram sums and noncancellation of the leading coefficient

These are exact finite power sums with arbitrary signed coefficients.
Strictly higher diagram costs vanish after normalization, leaving precisely
the sum of the minimal-cost coefficients. In particular a unique diagram
of coefficient one gives a relative 1+o(1) limit. Constructing the actual
Gaussian Wick diagrams and their costs remains a separate obligation.
-/

namespace ReflectedEntropy.FinitePowerAsymptotics

open Filter Topology

theorem normalized_sum_tendsto {I J : Type*} {l : Filter J}
    (s : Finset I) (coefficient cost : I → ℝ) (baseCost : ℝ) (χ : J → ℝ)
    (hχ : Tendsto χ l atTop) (hmin : ∀ i ∈ s, baseCost ≤ cost i) :
    Tendsto (fun j => χ j ^ baseCost * ∑ i ∈ s, coefficient i * χ j ^ (-cost i)) l
      (𝓝 (∑ i ∈ s, if cost i = baseCost then coefficient i else 0)) := by
  classical
  have hterm : ∀ i ∈ s, Tendsto (fun j => coefficient i * χ j ^ (baseCost - cost i)) l
      (𝓝 (if cost i = baseCost then coefficient i else 0)) := by
    intro i hi
    by_cases hc : cost i = baseCost
    · simp only [hc, sub_self, Real.rpow_zero, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · have hgap : 0 < cost i - baseCost := by
        have := hmin i hi
        exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hc))
      have ht := ((tendsto_rpow_neg_atTop hgap).comp hχ).const_mul (coefficient i)
      simpa only [neg_sub, mul_zero, if_neg hc] using ht
  have hsum := tendsto_finset_sum s hterm
  have hid : ∀ᶠ j in l,
      χ j ^ baseCost * ∑ i ∈ s, coefficient i * χ j ^ (-cost i) =
        ∑ i ∈ s, coefficient i * χ j ^ (baseCost - cost i) := by
    filter_upwards [hχ.eventually (eventually_gt_atTop 0)] with j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_eq_add_neg, Real.rpow_add hj]
    ring
  exact (tendsto_congr' hid).mpr hsum

theorem unique_minimum_normalized_sum_tendsto {I J : Type*} {l : Filter J}
    (s : Finset I) (coefficient cost : I → ℝ) (base : I) (hbase : base ∈ s)
    (χ : J → ℝ) (hχ : Tendsto χ l atTop)
    (hmin : ∀ i ∈ s, cost base ≤ cost i)
    (hunique : ∀ i ∈ s, cost i = cost base → i = base) :
    Tendsto (fun j => χ j ^ cost base * ∑ i ∈ s, coefficient i * χ j ^ (-cost i)) l
      (𝓝 (coefficient base)) := by
  classical
  have H := normalized_sum_tendsto s coefficient cost (cost base) χ hχ hmin
  have hlead : (∑ i ∈ s, if cost i = cost base then coefficient i else 0) =
      coefficient base := by
    rw [Finset.sum_eq_single base]
    · simp
    · intro i hi hne
      rw [if_neg (fun heq => hne (hunique i hi heq))]
    · intro hnot
      exact False.elim (hnot hbase)
  rwa [hlead] at H

/-- Signed polynomial coefficients cannot cancel a common relative leading
term when their sum is one. Every summand limit is an explicit input. -/
theorem signed_combination_tendsto_one {I J : Type*} {l : Filter J}
    (s : Finset I) (coefficient : I → ℝ) (term : I → J → ℝ)
    (hsum : ∑ i ∈ s, coefficient i = 1)
    (hterm : ∀ i ∈ s, Tendsto (term i) l (𝓝 1)) :
    Tendsto (fun j => ∑ i ∈ s, coefficient i * term i j) l (𝓝 1) := by
  have H := tendsto_finset_sum s (fun i hi => (hterm i hi).const_mul (coefficient i))
  simpa only [mul_one, hsum] using H

end ReflectedEntropy.FinitePowerAsymptotics

#print axioms ReflectedEntropy.FinitePowerAsymptotics.normalized_sum_tendsto
#print axioms ReflectedEntropy.FinitePowerAsymptotics.unique_minimum_normalized_sum_tendsto
#print axioms ReflectedEntropy.FinitePowerAsymptotics.signed_combination_tendsto_one
