import triway.Triway
import FiniteCutGap
import RealIndexEnvelope

/-!
# Restricting an optimizing outer region to the unique wedge

These are actual weighted finite-graph statements. Submodularity and outer
minimality imply that intersection with the minimizing wedge decreases the
outer perimeter. Internal cut minima decrease under restriction as well.
Consequently the real-index component exponent cannot increase for n > 1.
-/

namespace ReflectedEntropy.RegionRestriction

open ReflectedEntropy.FiniteCutGap
open ReflectedEntropy.Triway

/-- Inclusion of regions encoded by Boolean membership functions. -/
def RegionLE {V : Type*} (s t : V → Bool) : Prop :=
  ∀ v, s v = true → t v = true

theorem intersection_subset_left {V : Type*} (s t : V → Bool) :
    RegionLE (fun v => s v && t v) s := by
  intro v hv
  cases h : s v <;> simp_all

theorem boundary_feasible_intersection {V : Type*}
    (boundary : V → Option Bool) (s t : V → Bool)
    (hs : BooleanBoundaryFeasible boundary s)
    (ht : BooleanBoundaryFeasible boundary t) :
    BooleanBoundaryFeasible boundary (fun v => s v && t v) := by
  intro v b hb
  change (s v && t v) = b
  rw [hs v b hb, ht v b hb]
  cases b <;> rfl

theorem boundary_feasible_union {V : Type*}
    (boundary : V → Option Bool) (s t : V → Bool)
    (hs : BooleanBoundaryFeasible boundary s)
    (ht : BooleanBoundaryFeasible boundary t) :
    BooleanBoundaryFeasible boundary (fun v => s v || t v) := by
  intro v b hb
  change (s v || t v) = b
  rw [hs v b hb, ht v b hb]
  cases b <;> rfl

theorem union_ne_of_not_subset {V : Type*} (s base : V → Bool)
    (hnot : ¬ RegionLE s base) : (fun v => s v || base v) ≠ base := by
  intro heq
  apply hnot
  intro v hv
  have H := congrFun heq v
  simpa [hv] using H.symm

section Graph

variable {V E : Type*} [Fintype E]

/-- Intersection with any minimizing outer cut does not increase perimeter. -/
theorem outer_restriction_le
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (boundary : V → Option Bool) (s base : V → Bool)
    (hs : BooleanBoundaryFeasible boundary s)
    (hbase : BooleanBoundaryFeasible boundary base)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut) :
    cutCost ends weight (fun v => s v && base v) ≤ cutCost ends weight s := by
  have hsub := cut_submodular ends weight hw s base
  have hunion := hmin _ (boundary_feasible_union boundary s base hs hbase)
  linarith

/-- Under uniqueness, a region extending outside the wedge has strictly
larger perimeter than its restriction to the wedge. -/
theorem outer_restriction_lt
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (boundary : V → Option Bool) (s base : V → Bool)
    (hs : BooleanBoundaryFeasible boundary s)
    (hbase : BooleanBoundaryFeasible boundary base)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible boundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base)
    (hnot : ¬ RegionLE s base) :
    cutCost ends weight (fun v => s v && base v) < cutCost ends weight s := by
  have hfeas := boundary_feasible_union boundary s base hs hbase
  have hne := union_ne_of_not_subset s base hnot
  have hstrict : cutCost ends weight base < cutCost ends weight (fun v => s v || base v) :=
    lt_of_le_of_ne (hmin _ hfeas) (fun heq => hne (hunique _ hfeas heq.symm))
  have hsub := cut_submodular ends weight hw s base
  linarith

/-- An internal cut charges only edges with both endpoints in the region. -/
def edgeInternalCost (w : ℝ) (s₁ s₂ x y : Bool) : ℝ :=
  if s₁ && s₂ then edgeCutCost w x y else 0

theorem edgeCutCost_nonneg (w : ℝ) (hw : 0 ≤ w) (x y : Bool) :
    0 ≤ edgeCutCost w x y := by
  cases x <;> cases y <;> simp [edgeCutCost, hw]

theorem edgeInternalCost_mono (w : ℝ) (hw : 0 ≤ w)
    (s₁ s₂ t₁ t₂ x y : Bool)
    (h₁ : s₁ = true → t₁ = true) (h₂ : s₂ = true → t₂ = true) :
    edgeInternalCost w s₁ s₂ x y ≤ edgeInternalCost w t₁ t₂ x y := by
  have hz := edgeCutCost_nonneg w hw x y
  cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;>
    simp_all [edgeInternalCost]

def internalCutCost (ends : E → V × V) (weight : E → ℝ)
    (region partition : V → Bool) : ℝ :=
  ∑ e, edgeInternalCost (weight e) (region (ends e).1) (region (ends e).2)
    (partition (ends e).1) (partition (ends e).2)

/-- Restricting a fixed internal A:B partition to fewer vertices removes
nonnegative edge charges and hence cannot increase its cost. -/
theorem internalCutCost_mono
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (s t partition : V → Bool) (hst : RegionLE s t) :
    internalCutCost ends weight s partition ≤ internalCutCost ends weight t partition := by
  apply Finset.sum_le_sum
  intro e _
  exact edgeInternalCost_mono (weight e) (hw e) _ _ _ _ _ _
    (hst (ends e).1) (hst (ends e).2)

/-- Actual attained internal minimum over all globally extended A:B labelings.
Vertices outside the region carry no charge, so their labels are irrelevant. -/
def IsInternalMinimum (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (region : V → Bool) (m : ℝ) : Prop :=
  (∃ partition, BooleanBoundaryFeasible boundary partition ∧
    internalCutCost ends weight region partition = m) ∧
  ∀ partition, BooleanBoundaryFeasible boundary partition →
    m ≤ internalCutCost ends weight region partition

theorem exists_internal_minimum [Fintype V]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (region : V → Bool) :
    ∃ m, IsInternalMinimum ends weight boundary region m := by
  obtain ⟨partition, hp, hmin⟩ := exists_boolean_boundary_minimum boundary
    (internalCutCost ends weight region)
  exact ⟨internalCutCost ends weight region partition, ⟨⟨partition, hp, rfl⟩, hmin⟩⟩

theorem internal_minimum_mono
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (boundary : V → Option Bool) (s t : V → Bool) (hst : RegionLE s t)
    (aₛ aₜ : ℝ) (hs : IsInternalMinimum ends weight boundary s aₛ)
    (ht : IsInternalMinimum ends weight boundary t aₜ) : aₛ ≤ aₜ := by
  obtain ⟨partition, hp, heq⟩ := ht.1
  calc
    aₛ ≤ internalCutCost ends weight s partition := hs.2 partition hp
    _ ≤ internalCutCost ends weight t partition := internalCutCost_mono ends weight hw s t partition hst
    _ = aₜ := heq

/-- The complete real-index component exponent decreases under restriction to
the minimum wedge. Both perimeter and internal-minimum comparisons are proved
from the edge sums above. -/
theorem replicaCost_restriction_le
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (outerBoundary internalBoundary : V → Option Bool) (s base : V → Bool)
    (hs : BooleanBoundaryFeasible outerBoundary s)
    (hbase : BooleanBoundaryFeasible outerBoundary base)
    (hmin : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (aRestricted aOriginal n : ℝ) (hn : 1 < n)
    (haRestricted : IsInternalMinimum ends weight internalBoundary
      (fun v => s v && base v) aRestricted)
    (haOriginal : IsInternalMinimum ends weight internalBoundary s aOriginal) :
    replicaCost n (cutCost ends weight (fun v => s v && base v) - cutCost ends weight base)
      aRestricted ≤
    replicaCost n (cutCost ends weight s - cutCost ends weight base) aOriginal := by
  have ho := outer_restriction_le ends weight hw outerBoundary s base hs hbase hmin
  have hi := internal_minimum_mono ends weight hw internalBoundary _ s
    (intersection_subset_left s base) aRestricted aOriginal haRestricted haOriginal
  unfold replicaCost
  nlinarith

/-- Uniqueness makes the component exponent strictly improve whenever the
original region extends outside the wedge. -/
theorem replicaCost_restriction_lt
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (outerBoundary internalBoundary : V → Option Bool) (s base : V → Bool)
    (hs : BooleanBoundaryFeasible outerBoundary s)
    (hbase : BooleanBoundaryFeasible outerBoundary base)
    (hmin : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base)
    (hnot : ¬ RegionLE s base)
    (aRestricted aOriginal n : ℝ) (hn : 1 < n)
    (haRestricted : IsInternalMinimum ends weight internalBoundary
      (fun v => s v && base v) aRestricted)
    (haOriginal : IsInternalMinimum ends weight internalBoundary s aOriginal) :
    replicaCost n (cutCost ends weight (fun v => s v && base v) - cutCost ends weight base)
      aRestricted <
    replicaCost n (cutCost ends weight s - cutCost ends weight base) aOriginal := by
  have ho := outer_restriction_lt ends weight hw outerBoundary s base hs hbase hmin hunique hnot
  have hi := internal_minimum_mono ends weight hw internalBoundary _ s
    (intersection_subset_left s base) aRestricted aOriginal haRestricted haOriginal
  unfold replicaCost
  nlinarith

/-- Every optimizing real-index outer region lies in the unique minimum wedge. -/
theorem replica_minimizer_subset
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (outerBoundary internalBoundary : V → Option Bool) (s base : V → Bool)
    (hs : BooleanBoundaryFeasible outerBoundary s)
    (hbase : BooleanBoundaryFeasible outerBoundary base)
    (hmin : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base)
    (a : (V → Bool) → ℝ) (ha : ∀ region, IsInternalMinimum ends weight internalBoundary region (a region))
    (n : ℝ) (hn : 1 < n)
    (hopt : ∀ region, BooleanBoundaryFeasible outerBoundary region →
      replicaCost n (cutCost ends weight s - cutCost ends weight base) (a s) ≤
      replicaCost n (cutCost ends weight region - cutCost ends weight base) (a region)) :
    RegionLE s base := by
  by_contra hnot
  have H := replicaCost_restriction_lt ends weight hw outerBoundary internalBoundary s base
    hs hbase hmin hunique hnot (a (fun v => s v && base v)) (a s) n hn (ha _) (ha s)
  have H' := hopt _ (boundary_feasible_intersection outerBoundary s base hs hbase)
  exact (not_lt_of_ge H') H

end Graph
end ReflectedEntropy.RegionRestriction

#print axioms ReflectedEntropy.RegionRestriction.intersection_subset_left
#print axioms ReflectedEntropy.RegionRestriction.boundary_feasible_intersection
#print axioms ReflectedEntropy.RegionRestriction.boundary_feasible_union
#print axioms ReflectedEntropy.RegionRestriction.union_ne_of_not_subset
#print axioms ReflectedEntropy.RegionRestriction.outer_restriction_le
#print axioms ReflectedEntropy.RegionRestriction.outer_restriction_lt
#print axioms ReflectedEntropy.RegionRestriction.edgeCutCost_nonneg
#print axioms ReflectedEntropy.RegionRestriction.edgeInternalCost_mono
#print axioms ReflectedEntropy.RegionRestriction.internalCutCost_mono
#print axioms ReflectedEntropy.RegionRestriction.exists_internal_minimum
#print axioms ReflectedEntropy.RegionRestriction.internal_minimum_mono
#print axioms ReflectedEntropy.RegionRestriction.replicaCost_restriction_le
#print axioms ReflectedEntropy.RegionRestriction.replicaCost_restriction_lt
#print axioms ReflectedEntropy.RegionRestriction.replica_minimizer_subset
