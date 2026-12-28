import triway.Triway
import Coarea
import FiniteCutGap

/-!
# From a unique graph cut to a coarea energy gap

Boolean threshold cuts with pinned boundary heights are feasible original
graph cuts. A marked high vertex makes the first `ℓ` threshold cuts
different from the minimizing cut. Finite strict uniqueness therefore
supplies the uniform gap needed by the centered cut-Gram cost argument.

Both orientations are covered: low thresholds for the left half and high
thresholds for the right half. This file proves finite combinatorial
statements; no Gaussian Wick identity or probabilistic estimate is assumed.
-/

namespace ReflectedEntropy.CutGapCoarea

open ReflectedEntropy.FiniteCutGap

def highCut {V : Type*} (height : V → ℕ) (k : ℕ) : V → Bool :=
  fun v => decide (k < height v)

def lowCut {V : Type*} (height : V → ℕ) (k : ℕ) : V → Bool :=
  fun v => decide (height v ≤ k)

/-- Complementing both Boolean labels preserves an edge's cut cost. -/
theorem edge_cut_complement (w : ℝ) (x y : Bool) :
    Triway.edgeCutCost w (!x) (!y) = Triway.edgeCutCost w x y := by
  cases x <;> cases y <;> simp [Triway.edgeCutCost]

/-- Complementing a whole cut preserves its weighted graph cost. -/
theorem cut_complement_invariant {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (cut : V → Bool) :
    Triway.cutCost ends weight (fun v => !(cut v)) =
      Triway.cutCost ends weight cut := by
  unfold Triway.cutCost
  apply Finset.sum_congr rfl
  intro e _
  exact edge_cut_complement (weight e) (cut (ends e).1) (cut (ends e).2)

theorem low_cut_eq_complement_high_cut {V : Type*}
    (height : V → ℕ) (k : ℕ) :
    lowCut height k = fun v => !(highCut height k v) := by
  funext v
  by_cases h : k < height v
  · simp [lowCut, highCut, h, not_le_of_gt h]
  · simp [lowCut, highCut, h, le_of_not_gt h]

/-- The coarea threshold cost is precisely the high Boolean cut cost. -/
theorem threshold_cost_eq_high_cut_cost {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (height : V → ℕ) (k : ℕ) :
    Coarea.thresholdCutCost ends weight height k =
      Triway.cutCost ends weight (highCut height k) := by
  unfold Coarea.thresholdCutCost Triway.cutCost
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (decide (k < height (ends e).1) : Bool) =
      decide (k < height (ends e).2)
  · simp [Coarea.thresholdCrossing, Triway.edgeCutCost, highCut, h]
  · simp [Coarea.thresholdCrossing, Triway.edgeCutCost, highCut, h]

/-- The same coarea threshold cost equals the complementary low cut cost. -/
theorem threshold_cost_eq_low_cut_cost {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (height : V → ℕ) (k : ℕ) :
    Coarea.thresholdCutCost ends weight height k =
      Triway.cutCost ends weight (lowCut height k) := by
  rw [low_cut_eq_complement_high_cut, cut_complement_invariant]
  exact threshold_cost_eq_high_cut_cost ends weight height k

/-- True boundary vertices at height zero and false boundary vertices
at height `H` make every low threshold below `H` feasible. -/
theorem low_cut_boundary_feasible {V : Type*}
    (boundary : V → Option Bool) (height : V → ℕ) (H k : ℕ)
    (hk : k < H)
    (hpins : ∀ v b, boundary v = some b → height v = if b then 0 else H) :
    BooleanBoundaryFeasible boundary (lowCut height k) := by
  intro v b hb
  cases b with
  | false =>
      have hv : height v = H := hpins v false hb
      simp [lowCut, hv, not_le_of_gt hk]
  | true =>
      have hv : height v = 0 := hpins v true hb
      simp [lowCut, hv]

/-- True boundary vertices at height `H` and false boundary vertices
at height zero make every high threshold below `H` feasible. -/
theorem high_cut_boundary_feasible {V : Type*}
    (boundary : V → Option Bool) (height : V → ℕ) (H k : ℕ)
    (hk : k < H)
    (hpins : ∀ v b, boundary v = some b → height v = if b then H else 0) :
    BooleanBoundaryFeasible boundary (highCut height k) := by
  intro v b hb
  cases b with
  | false =>
      have hv : height v = 0 := hpins v false hb
      simp [highCut, hv]
  | true =>
      have hv : height v = H := hpins v true hb
      simp [highCut, hv, hk]

/-- A marked high vertex on the true side of the base cut witnesses
that each of the first `ℓ` low cuts differs from the base cut. -/
theorem low_cut_ne_base {V : Type*} (height : V → ℕ) (base : V → Bool)
    (marked : V) (ℓ k : ℕ) (hk : k < ℓ)
    (hmarked : base marked = true) (hheight : ℓ ≤ height marked) :
    lowCut height k ≠ base := by
  intro heq
  have hv := congrFun heq marked
  have hkh : k < height marked := lt_of_lt_of_le hk hheight
  simp [lowCut, not_le_of_gt hkh, hmarked] at hv

/-- A marked high vertex on the false side of the base cut witnesses
that each of the first `ℓ` high cuts differs from the base cut. -/
theorem high_cut_ne_base {V : Type*} (height : V → ℕ) (base : V → Bool)
    (marked : V) (ℓ k : ℕ) (hk : k < ℓ)
    (hmarked : base marked = false) (hheight : ℓ ≤ height marked) :
    highCut height k ≠ base := by
  intro heq
  have hv := congrFun heq marked
  have hkh : k < height marked := lt_of_lt_of_le hk hheight
  simp [highCut, hkh, hmarked] at hv

section Energy

variable {V E : Type*} [Fintype E]

/-- Left orientation of the Gram cost bound, with an explicitly supplied
uniform gap to the base graph cut. -/
theorem low_cut_height_energy_gap
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (height : V → ℕ) (H ℓ : ℕ) (gap : ℝ) (marked : V)
    (hH : ∀ v, height v ≤ H) (hℓH : ℓ ≤ H)
    (hpins : ∀ v b, boundary v = some b → height v = if b then 0 else H)
    (hmarked : base marked = true) (hheight : ℓ ≤ height marked)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hgap : ∀ cut, BooleanBoundaryFeasible boundary cut → cut ≠ base →
      Triway.cutCost ends weight base + gap ≤ Triway.cutCost ends weight cut) :
    (H : ℝ) * Triway.cutCost ends weight base + (ℓ : ℝ) * gap ≤
      Coarea.heightEnergy ends weight height := by
  apply Coarea.height_energy_gap_lower_bound ends weight height H ℓ
    (Triway.cutCost ends weight base) gap hH hℓH
  · intro k hk
    rw [threshold_cost_eq_low_cut_cost]
    exact hmin _ (low_cut_boundary_feasible boundary height H k hk hpins)
  · intro k hk
    rw [threshold_cost_eq_low_cut_cost]
    exact hgap _
      (low_cut_boundary_feasible boundary height H k (lt_of_lt_of_le hk hℓH) hpins)
      (low_cut_ne_base height base marked ℓ k hk hmarked hheight)

/-- Right orientation of the Gram cost bound, with an explicitly supplied
uniform gap to the base graph cut. -/
theorem high_cut_height_energy_gap
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (height : V → ℕ) (H ℓ : ℕ) (gap : ℝ) (marked : V)
    (hH : ∀ v, height v ≤ H) (hℓH : ℓ ≤ H)
    (hpins : ∀ v b, boundary v = some b → height v = if b then H else 0)
    (hmarked : base marked = false) (hheight : ℓ ≤ height marked)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hgap : ∀ cut, BooleanBoundaryFeasible boundary cut → cut ≠ base →
      Triway.cutCost ends weight base + gap ≤ Triway.cutCost ends weight cut) :
    (H : ℝ) * Triway.cutCost ends weight base + (ℓ : ℝ) * gap ≤
      Coarea.heightEnergy ends weight height := by
  apply Coarea.height_energy_gap_lower_bound ends weight height H ℓ
    (Triway.cutCost ends weight base) gap hH hℓH
  · intro k hk
    rw [threshold_cost_eq_high_cut_cost]
    exact hmin _ (high_cut_boundary_feasible boundary height H k hk hpins)
  · intro k hk
    rw [threshold_cost_eq_high_cut_cost]
    exact hgap _
      (high_cut_boundary_feasible boundary height H k (lt_of_lt_of_le hk hℓH) hpins)
      (high_cut_ne_base height base marked ℓ k hk hmarked hheight)

end Energy

/-- For a fixed finite graph, uniqueness itself supplies a positive gap
and hence the left-oriented energy bound. -/
theorem exists_gap_low_cut_height_energy_of_unique_minimum
    {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (height : V → ℕ) (H ℓ : ℕ) (marked : V)
    (_hbase : BooleanBoundaryFeasible boundary base)
    (hH : ∀ v, height v ≤ H) (hℓH : ℓ ≤ H)
    (hpins : ∀ v b, boundary v = some b → height v = if b then 0 else H)
    (hmarked : base marked = true) (hheight : ℓ ≤ height marked)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base) :
    ∃ gap : ℝ, 0 < gap ∧
      (H : ℝ) * Triway.cutCost ends weight base + (ℓ : ℝ) * gap ≤
        Coarea.heightEnergy ends weight height := by
  obtain ⟨gap, hg, hgap⟩ := exists_boolean_boundary_positive_gap boundary
    (Triway.cutCost ends weight) base hmin hunique
  exact ⟨gap, hg, low_cut_height_energy_gap ends weight boundary base height H ℓ gap
    marked hH hℓH hpins hmarked hheight hmin hgap⟩

/-- For a fixed finite graph, uniqueness itself supplies a positive gap
and hence the right-oriented energy bound. -/
theorem exists_gap_high_cut_height_energy_of_unique_minimum
    {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (height : V → ℕ) (H ℓ : ℕ) (marked : V)
    (_hbase : BooleanBoundaryFeasible boundary base)
    (hH : ∀ v, height v ≤ H) (hℓH : ℓ ≤ H)
    (hpins : ∀ v b, boundary v = some b → height v = if b then H else 0)
    (hmarked : base marked = false) (hheight : ℓ ≤ height marked)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base) :
    ∃ gap : ℝ, 0 < gap ∧
      (H : ℝ) * Triway.cutCost ends weight base + (ℓ : ℝ) * gap ≤
        Coarea.heightEnergy ends weight height := by
  obtain ⟨gap, hg, hgap⟩ := exists_boolean_boundary_positive_gap boundary
    (Triway.cutCost ends weight) base hmin hunique
  exact ⟨gap, hg, high_cut_height_energy_gap ends weight boundary base height H ℓ gap
    marked hH hℓH hpins hmarked hheight hmin hgap⟩

end ReflectedEntropy.CutGapCoarea

#print axioms ReflectedEntropy.CutGapCoarea.edge_cut_complement
#print axioms ReflectedEntropy.CutGapCoarea.cut_complement_invariant
#print axioms ReflectedEntropy.CutGapCoarea.low_cut_eq_complement_high_cut
#print axioms ReflectedEntropy.CutGapCoarea.threshold_cost_eq_high_cut_cost
#print axioms ReflectedEntropy.CutGapCoarea.threshold_cost_eq_low_cut_cost
#print axioms ReflectedEntropy.CutGapCoarea.low_cut_boundary_feasible
#print axioms ReflectedEntropy.CutGapCoarea.high_cut_boundary_feasible
#print axioms ReflectedEntropy.CutGapCoarea.low_cut_ne_base
#print axioms ReflectedEntropy.CutGapCoarea.high_cut_ne_base
#print axioms ReflectedEntropy.CutGapCoarea.low_cut_height_energy_gap
#print axioms ReflectedEntropy.CutGapCoarea.high_cut_height_energy_gap
#print axioms ReflectedEntropy.CutGapCoarea.exists_gap_low_cut_height_energy_of_unique_minimum
#print axioms ReflectedEntropy.CutGapCoarea.exists_gap_high_cut_height_energy_of_unique_minimum
