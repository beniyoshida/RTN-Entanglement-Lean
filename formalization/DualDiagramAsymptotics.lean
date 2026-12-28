import ActiveAnchoring
import FinitePowerAsymptotics

/-!
# The actual singleton dual diagram has leading coefficient one

The diagram family has the genuine boundary labels and distinguished-letter
movement conditions. Uniqueness is deduced from the graph cut hypotheses
and the optimizing region, rather than supplied as a leading-mean assumption.
-/
namespace ReflectedEntropy.DualDiagramAsymptotics
noncomputable section
open Equiv Filter Triway FiniteCutGap RegionRestriction SingletonMetric AnchoredDualLift
open ActiveAnchoring PermutationCoarea
open scoped Topology BigOperators
variable {V E α : Type*} [Fintype V] [Fintype E] [Fintype α] [DecidableEq α]

structure Geometry (ends : E → V × V) (weight : E → ℝ)
    (outerBoundary internalBoundary : V → Option Bool) (region base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ) : Prop where
  weight_pos : ∀ e, 0 < weight e
  region_feasible : BooleanBoundaryFeasible outerBoundary region
  base_feasible : BooleanBoundaryFeasible outerBoundary base
  base_minimum : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
    cutCost ends weight base ≤ cutCost ends weight cut
  base_unique : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
    cutCost ends weight cut = cutCost ends weight base → cut = base
  internal_minimum : ∀ s, IsInternalMinimum ends weight internalBoundary s (a s)
  index_gt_one : 1 < n
  region_optimal : ∀ s, BooleanBoundaryFeasible outerBoundary s →
    replicaCost n (cutCost ends weight region - cutCost ends weight base) (a region) ≤
      replicaCost n (cutCost ends weight s - cutCost ends weight base) (a s)

def admissible (boundary : V → Option Bool) (region : V → Bool)
    (full : Perm α) (point : α) (label : V → Perm α) : Prop :=
  activeCut label point = region ∧
    ∀ v b, boundary v = some b → label v = if b then full else 1

def diagrams (boundary : V → Option Bool) (region : V → Bool)
    (full : Perm α) (point : α) : Finset (V → Perm α) := by
  classical
  exact Finset.univ.filter (admissible boundary region full point)

omit [Fintype V] [Fintype α] in
theorem canonical_admissible (boundary : V → Option Bool) (region base : V → Bool)
    (full : Perm α) (point : α) (hfull : full point ≠ point)
    (hinside : RegionLE region base)
    (hr : BooleanBoundaryFeasible boundary region)
    (hb : BooleanBoundaryFeasible boundary base) :
    admissible boundary region full point (canonicalLabel base region full point) := by
  constructor
  · exact canonical_activeCut base region full point hfull hinside
  · intro v b hv
    have hrv := hr v b hv
    have hbv := hb v b hv
    cases b <;> simp [canonicalLabel, hrv, hbv]

omit [Fintype V] in
theorem admissible_pins (boundary : V → Option Bool) (region : V → Bool)
    (full : Perm α) (point : α) (hcycle : full.IsCycle) (hmoves : ∀ x, full x ≠ x)
    (label : V → Perm α) (hlabel : admissible boundary region full point label) :
    ∀ v b, boundary v = some b → singletonHeight (label v) point =
      if b then Fintype.card α - 2 else 0 := by
  intro v b hv
  rw [hlabel.2 v b hv]
  cases b
  · simp [singletonHeight, movedFlag, PermutationLength.cayleyLength]
  · simp [singletonHeight_full_cycle full point hcycle hmoves]

theorem canonical_unique_minimum
    (ends : E → V × V) (weight : E → ℝ)
    (outerBoundary internalBoundary : V → Option Bool) (region base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : Geometry ends weight outerBoundary internalBoundary region base a n)
    (full : Perm α) (point : α) (hcycle : full.IsCycle) (hmoves : ∀ x, full x ≠ x) :
    let canonical := canonicalLabel base region full point
    canonical ∈ diagrams outerBoundary region full point ∧
    (∀ label ∈ diagrams outerBoundary region full point,
      permutationEnergy ends weight canonical ≤ permutationEnergy ends weight label) ∧
    (∀ label ∈ diagrams outerBoundary region full point,
      permutationEnergy ends weight label = permutationEnergy ends weight canonical →
      label = canonical) := by
  classical
  have hinside := replica_minimizer_subset ends weight (fun e => (hgeo.weight_pos e).le)
    outerBoundary internalBoundary region base hgeo.region_feasible hgeo.base_feasible
    hgeo.base_minimum hgeo.base_unique a hgeo.internal_minimum n hgeo.index_gt_one hgeo.region_optimal
  have hc := canonical_admissible outerBoundary region base full point (hmoves point)
    hinside hgeo.region_feasible hgeo.base_feasible
  have hcost := canonical_energy ends weight base region full point (Fintype.card α - 2)
    (hmoves point) (singletonHeight_full_cycle full point hcycle hmoves) hinside
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, ?_, ?_⟩
  · intro label hlabel
    have hl := (Finset.mem_filter.mp hlabel).2
    rw [hcost]
    have H := singleton_dual_cost_lower_bound ends weight outerBoundary base label point
      (Fintype.card α - 2) (fun e => (hgeo.weight_pos e).le)
      (fun v => singletonHeight_le_card_sub_two _ _) (admissible_pins _ _ _ _ hcycle hmoves _ hl)
      hgeo.base_minimum
    simpa only [hl.1] using H
  · intro label hlabel heq
    have hl := (Finset.mem_filter.mp hlabel).2
    rw [hcost] at heq
    exact optimal_region_unique_dual_lift ends weight outerBoundary internalBoundary region base
      label point (Fintype.card α - 2) full (hmoves point) hgeo.weight_pos hgeo.region_feasible
      hgeo.base_feasible hgeo.base_minimum hgeo.base_unique a hgeo.internal_minimum n
      hgeo.index_gt_one hgeo.region_optimal hl.1 (fun v => singletonHeight_le_card_sub_two _ _)
      (admissible_pins _ _ _ _ hcycle hmoves _ hl)
      (fun v hv => by simpa using hl.2 v true hv) heq

theorem normalized_dual_diagrams_tendsto_one
    (ends : E → V × V) (weight : E → ℝ)
    (outerBoundary internalBoundary : V → Option Bool) (region base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : Geometry ends weight outerBoundary internalBoundary region base a n)
    (full : Perm α) (point : α) (hcycle : full.IsCycle) (hmoves : ∀ x, full x ≠ x)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop) :
    Tendsto (fun i => χ i ^ (((Fintype.card α - 2 : ℕ) : ℝ) * cutCost ends weight base +
      cutCost ends weight region) *
        ∑ label ∈ diagrams outerBoundary region full point,
          χ i ^ (-permutationEnergy ends weight label)) l (𝓝 1) := by
  obtain ⟨hc, hmin, huniq⟩ := canonical_unique_minimum ends weight outerBoundary internalBoundary
    region base a n hgeo full point hcycle hmoves
  have H := FinitePowerAsymptotics.unique_minimum_normalized_sum_tendsto
    (diagrams outerBoundary region full point) (fun _ => (1 : ℝ)) (permutationEnergy ends weight)
    (canonicalLabel base region full point) hc χ hχ hmin huniq
  have hinside := replica_minimizer_subset ends weight (fun e => (hgeo.weight_pos e).le)
    outerBoundary internalBoundary region base hgeo.region_feasible hgeo.base_feasible
    hgeo.base_minimum hgeo.base_unique a hgeo.internal_minimum n hgeo.index_gt_one hgeo.region_optimal
  simpa only [one_mul, canonical_energy ends weight base region full point
    (Fintype.card α - 2) (hmoves point) (singletonHeight_full_cycle full point hcycle hmoves) hinside]
    using H

#print axioms canonical_admissible
#print axioms admissible_pins
#print axioms canonical_unique_minimum
#print axioms normalized_dual_diagrams_tendsto_one
end
end ReflectedEntropy.DualDiagramAsymptotics
