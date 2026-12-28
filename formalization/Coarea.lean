import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite discrete coarea and a cut-gap lower bound

Natural-number heights induce Boolean threshold cuts `k < height v`.
The weighted height energy equals the sum of these cut costs.  The
identity permits arbitrary real weights and includes loops and repeated
edges.  A separate theorem sums lower bounds on the threshold cuts;
identifying those cuts with a graph's boundary-constrained minima is a
further application obligation.
-/

namespace ReflectedEntropy.Coarea

/-- The real-valued indicator of membership in a strict superlevel set. -/
def thresholdValue (k x : ℕ) : ℝ := if k < x then 1 else 0

/-- An edge crosses a threshold exactly when its two Boolean labels differ. -/
def thresholdCrossing (k x y : ℕ) : ℝ :=
  if (decide (k < x) : Bool) = decide (k < y) then 0 else 1

theorem threshold_crossing_eq_abs (k x y : ℕ) :
    thresholdCrossing k x y = |thresholdValue k x - thresholdValue k y| := by
  by_cases hx : k < x <;> by_cases hy : k < y <;>
    simp [thresholdCrossing, thresholdValue, hx, hy]

/-- Summing superlevel indicators recovers an integer height. -/
theorem sum_threshold_values (x H : ℕ) (hxH : x ≤ H) :
    (∑ k ∈ Finset.range H, thresholdValue k x) = x := by
  have hsub : Finset.range x ⊆ Finset.range H := Finset.range_mono hxH
  calc
    (∑ k ∈ Finset.range H, thresholdValue k x) =
        ∑ k ∈ Finset.range x, thresholdValue k x := by
      apply (Finset.sum_subset hsub ?_).symm
      intro k _ hkx
      simp only [Finset.mem_range, not_lt] at hkx
      simp [thresholdValue, not_lt_of_ge hkx]
    _ = ∑ _ ∈ Finset.range x, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [thresholdValue, Finset.mem_range.mp hk]
    _ = x := by simp [nsmul_eq_mul]

theorem threshold_value_mono (k x y : ℕ) (hxy : x ≤ y) :
    thresholdValue k x ≤ thresholdValue k y := by
  by_cases hx : k < x
  · have hy : k < y := lt_of_lt_of_le hx hxy
    simp [thresholdValue, hx, hy]
  · by_cases hy : k < y <;> simp [thresholdValue, hx, hy]

/-- The scalar discrete coarea identity: an integer interval is crossed
once by each threshold between its endpoints. -/
theorem scalar_coarea (x y H : ℕ) (hxH : x ≤ H) (hyH : y ≤ H) :
    (∑ k ∈ Finset.range H, thresholdCrossing k x y) = |(x : ℝ) - y| := by
  rcases le_total x y with hxy | hyx
  · calc
      (∑ k ∈ Finset.range H, thresholdCrossing k x y) =
          ∑ k ∈ Finset.range H, (thresholdValue k y - thresholdValue k x) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [threshold_crossing_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (threshold_value_mono k x y hxy))]
        ring
      _ = (y : ℝ) - x := by
        rw [Finset.sum_sub_distrib, sum_threshold_values y H hyH,
          sum_threshold_values x H hxH]
      _ = |(x : ℝ) - y| := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hxy))]
        ring
  · calc
      (∑ k ∈ Finset.range H, thresholdCrossing k x y) =
          ∑ k ∈ Finset.range H, (thresholdValue k x - thresholdValue k y) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [threshold_crossing_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (threshold_value_mono k y x hyx))]
      _ = (x : ℝ) - y := by
        rw [Finset.sum_sub_distrib, sum_threshold_values x H hxH,
          sum_threshold_values y H hyH]
      _ = |(x : ℝ) - y| := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hyx))]

section FiniteGraph

variable {V E : Type*} [Fintype E]

def heightEnergy (ends : E → V × V) (weight : E → ℝ) (height : V → ℕ) : ℝ :=
  ∑ e, weight e * |(height (ends e).1 : ℝ) - height (ends e).2|

def thresholdCutCost (ends : E → V × V) (weight : E → ℝ)
    (height : V → ℕ) (k : ℕ) : ℝ :=
  ∑ e, weight e * thresholdCrossing k (height (ends e).1) (height (ends e).2)

/-- Exact weighted coarea on a finite graph, for arbitrary real weights. -/
theorem weighted_discrete_coarea
    (ends : E → V × V) (weight : E → ℝ) (height : V → ℕ) (H : ℕ)
    (hH : ∀ v, height v ≤ H) :
    heightEnergy ends weight height =
      ∑ k ∈ Finset.range H, thresholdCutCost ends weight height k := by
  unfold heightEnergy thresholdCutCost
  calc
    (∑ e, weight e * |(height (ends e).1 : ℝ) - height (ends e).2|) =
        ∑ e, weight e *
          (∑ k ∈ Finset.range H,
            thresholdCrossing k (height (ends e).1) (height (ends e).2)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [scalar_coarea _ _ H (hH (ends e).1) (hH (ends e).2)]
    _ = ∑ k ∈ Finset.range H,
        ∑ e, weight e * thresholdCrossing k (height (ends e).1) (height (ends e).2) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]

end FiniteGraph

/-- `H` levels bounded below by `C`, with the first `ℓ` levels bounded
below by `C+gap`, contribute at least `H*C+ℓ*gap`.  The statement does not
assume the level costs are attained cut minima. -/
theorem level_sum_gap_lower_bound (cost : ℕ → ℝ) (H ℓ : ℕ) (C gap : ℝ)
    (hℓH : ℓ ≤ H)
    (hbase : ∀ k < H, C ≤ cost k)
    (hgap : ∀ k < ℓ, C + gap ≤ cost k) :
    (H : ℝ) * C + (ℓ : ℝ) * gap ≤ ∑ k ∈ Finset.range H, cost k := by
  calc
    (H : ℝ) * C + (ℓ : ℝ) * gap =
        ∑ k ∈ Finset.range H, (C + thresholdValue k ℓ * gap) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_threshold_values ℓ H hℓH]
      simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range H, cost k := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hkℓ : k < ℓ
      · simpa [thresholdValue, hkℓ] using hgap k hkℓ
      · simpa [thresholdValue, hkℓ] using hbase k (Finset.mem_range.mp hk)

/-- The coarea identity transfers per-level boundary-cut lower bounds
to the energy of a bounded integer height function. -/
theorem height_energy_gap_lower_bound {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (height : V → ℕ)
    (H ℓ : ℕ) (C gap : ℝ)
    (hH : ∀ v, height v ≤ H) (hℓH : ℓ ≤ H)
    (hbase : ∀ k < H, C ≤ thresholdCutCost ends weight height k)
    (hgap : ∀ k < ℓ, C + gap ≤ thresholdCutCost ends weight height k) :
    (H : ℝ) * C + (ℓ : ℝ) * gap ≤ heightEnergy ends weight height := by
  rw [weighted_discrete_coarea ends weight height H hH]
  exact level_sum_gap_lower_bound _ H ℓ C gap hℓH hbase hgap

end ReflectedEntropy.Coarea

#print axioms ReflectedEntropy.Coarea.threshold_crossing_eq_abs
#print axioms ReflectedEntropy.Coarea.sum_threshold_values
#print axioms ReflectedEntropy.Coarea.threshold_value_mono
#print axioms ReflectedEntropy.Coarea.scalar_coarea
#print axioms ReflectedEntropy.Coarea.weighted_discrete_coarea
#print axioms ReflectedEntropy.Coarea.level_sum_gap_lower_bound
#print axioms ReflectedEntropy.Coarea.height_energy_gap_lower_bound
