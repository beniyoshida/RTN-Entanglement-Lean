import DualDiagramAsymptotics
import UnequalReplicaEnsemble
import MixedBlockConditional
import NetworkReplicaDualEnsemble

/-! # Genuine finite cut geometry for every centered bulk component -/
namespace ReflectedEntropy.NetworkComponentGeometry
noncomputable section
open FiniteCutGap RegionRestriction Triway FlowExistence QuotientCut
  UnequalReplicaMoment UnequalReplicaEnsemble MixedBlockConditional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def outerBoundary (A B C : Finset V) (v : V) : Option Bool :=
  if v ∈ A ∪ B then some true else if v ∈ C then some false else none

def internalBoundary (A B : Finset V) (v : V) : Option Bool :=
  if v ∈ A then some true else if v ∈ B then some false else none

def setRegion (S : Finset V) (v : V) : Bool := decide (v ∈ S)
def regionSet (s : V → Bool) : Finset V := Finset.univ.filter (fun v => s v = true)

@[simp] theorem mem_regionSet (s : V → Bool) (v : V) : v ∈ regionSet s ↔ s v = true := by
  simp [regionSet]

@[simp] theorem setRegion_regionSet (s : V → Bool) : setRegion (regionSet s) = s := by
  funext v
  cases h : s v <;> simp [setRegion, h]

@[simp] theorem regionSet_setRegion (S : Finset V) : regionSet (setRegion S) = S := by
  ext v
  simp [setRegion]

theorem outer_feasible_iff (A B C S : Finset V) (hABC : Disjoint (A ∪ B) C) :
    BooleanBoundaryFeasible (outerBoundary A B C) (setRegion S) ↔
      A ∪ B ⊆ S ∧ Disjoint C S := by
  classical
  constructor
  · intro h
    constructor
    · intro v hv
      have H := h v true (by simp [outerBoundary, hv])
      simpa [setRegion] using H
    · apply Finset.disjoint_left.mpr
      intro v hvC hvS
      have hvAB : v ∉ A ∪ B := fun h => Finset.disjoint_left.mp hABC h hvC
      have H := h v false (by simp [outerBoundary, hvAB, hvC])
      simp [setRegion, hvS] at H
  · rintro ⟨hAB, hC⟩ v b hb
    by_cases hvAB : v ∈ A ∪ B
    · have he : b = true := by simpa [outerBoundary, hvAB] using hb.symm
      subst b
      simp [setRegion, hAB hvAB]
    · by_cases hvC : v ∈ C
      · have he : b = false := by simpa [outerBoundary, hvAB, hvC] using hb.symm
        subst b
        have hn : v ∉ S := fun h => Finset.disjoint_left.mp hC hvC h
        simp [setRegion, hn]
      · simp [outerBoundary, hvAB, hvC] at hb

theorem internal_feasible_iff (A B S : Finset V) (hAB : Disjoint A B) :
    BooleanBoundaryFeasible (internalBoundary A B) (setRegion S) ↔
      A ⊆ S ∧ Disjoint B S := by
  classical
  constructor
  · intro h
    constructor
    · intro v hv
      have H := h v true (by simp [internalBoundary, hv])
      simpa [setRegion] using H
    · apply Finset.disjoint_left.mpr
      intro v hvB hvS
      have hvA : v ∉ A := fun h => Finset.disjoint_left.mp hAB h hvB
      have H := h v false (by simp [internalBoundary, hvA, hvB])
      simp [setRegion, hvS] at H
  · rintro ⟨hA, hB⟩ v b hb
    by_cases hvA : v ∈ A
    · have he : b = true := by simpa [internalBoundary, hvA] using hb.symm
      subst b
      simp [setRegion, hA hvA]
    · by_cases hvB : v ∈ B
      · have he : b = false := by simpa [internalBoundary, hvA, hvB] using hb.symm
        subst b
        have hn : v ∉ S := fun h => Finset.disjoint_left.mp hB hvB h
        simp [setRegion, hn]
      · simp [internalBoundary, hvA, hvB] at hb

theorem cutCapacity_eq_cutCost (ends : E → V × V) (w : E → ℝ) (S : Finset V) :
    cutCapacity ends w S = cutCost ends w (setRegion S) := by
  classical
  unfold cutCapacity cutCost
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : (ends e).1 ∈ S <;> by_cases hh : (ends e).2 ∈ S <;>
    simp [cutSign, edgeCutCost, setRegion, ht, hh]

theorem internalCapacity_eq_internalCutCost (ends : E → V × V) (w : E → ℝ)
    (U D : Finset V) :
    cutCapacity ends (internalCapacity ends w U) D =
      internalCutCost ends w (setRegion U) (setRegion D) := by
  classical
  unfold cutCapacity internalCutCost
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : (ends e).1 ∈ U <;> by_cases hv : (ends e).2 ∈ U <;>
    by_cases ht : (ends e).1 ∈ D <;> by_cases hh : (ends e).2 ∈ D <;>
    simp [cutSign, internalCapacity, edgeInternalCost, edgeCutCost, setRegion, hu, hv, ht, hh]

theorem bulk_outerBoundary (A B C : Finset V) :
    NetworkReplicaDualEnsemble.bulk (outerBoundary A B C) = bulkMask A B C := by
  funext v
  by_cases hAB : v ∈ A ∪ B <;> by_cases hC : v ∈ C <;>
    simp [NetworkReplicaDualEnsemble.bulk, outerBoundary, bulkMask, hAB, hC] <;> aesop

/-- Every actual bulk subset has a terminal-inclusive feasible region. -/
theorem component_feasible (A B C W J : Finset V)
    (hABC : Disjoint (A ∪ B) C) (hABW : A ∪ B ⊆ W) (hCW : Disjoint C W)
    (hJ : J ⊆ bulkSet (bulkMask A B C) W) :
    BooleanBoundaryFeasible (outerBoundary A B C) (setRegion ((A ∪ B) ∪ J)) ∧
      (A ∪ B) ∪ J ⊆ W ∧
      bulkSet (bulkMask A B C) ((A ∪ B) ∪ J) = J := by
  classical
  have hJW : J ⊆ W := fun _ h => (Finset.mem_filter.mp (hJ h)).1
  have hJbulk (v : V) (hv : v ∈ J) : v ∉ (A ∪ B) ∪ C := by
    have H := (Finset.mem_filter.mp (hJ hv)).2
    simpa [bulkMask] using H
  have hsub : (A ∪ B) ∪ J ⊆ W := Finset.union_subset hABW hJW
  refine ⟨(outer_feasible_iff A B C _ hABC).mpr
    ⟨Finset.subset_union_left, hCW.mono_right hsub⟩, hsub, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨hv, hbulk⟩ := Finset.mem_filter.mp hv
    have hn : v ∉ A ∪ B := by
      intro h
      simp [bulkMask, h] at hbulk
      exact (Finset.mem_union.mp h).elim hbulk.1 hbulk.2.1
    exact (Finset.mem_union.mp hv).resolve_left hn
  · intro hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union_right _ hv, ?_⟩
    have hn := hJbulk v hv
    simpa only [bulkMask, Finset.mem_union, not_or, Bool.false_eq_true, ite_eq_right_iff,
      imp_false] using hn

/-- Boolean minimum-cut geometry supplies the actual flow geometry for
every centered component and the same optimizing real-index envelope. -/
theorem exists_component_cutGeometry
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (chosen base : V → Bool) (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C)
      (internalBoundary A B) chosen base a n)
    (J : Finset V) (hJ : J ⊆ bulkSet (bulkMask A B C) (regionSet base)) :
    ∃ D : Finset V,
      CutGeometry ends w A B C (regionSet base) ((A ∪ B) ∪ J) D ∧
      cutCapacity ends (internalCapacity ends w ((A ∪ B) ∪ J)) D =
        a (setRegion ((A ∪ B) ∪ J)) ∧
      replicaCost n (cutCost ends w chosen - cutCost ends w base) (a chosen) ≤
        replicaCost n (cutCapacity ends w ((A ∪ B) ∪ J) -
          cutCapacity ends w (regionSet base))
          (cutCapacity ends (internalCapacity ends w ((A ∪ B) ∪ J)) D) := by
  classical
  have hb : BooleanBoundaryFeasible (outerBoundary A B C) (setRegion (regionSet base)) := by
    simpa using hgeo.base_feasible
  obtain ⟨hABW, hCW⟩ := (outer_feasible_iff A B C _ hABC).mp hb
  obtain ⟨hf, hsub, _⟩ := component_feasible A B C (regionSet base) J hABC hABW hCW hJ
  obtain ⟨partition, hp, hcost⟩ := (hgeo.internal_minimum (setRegion ((A ∪ B) ∪ J))).1
  have hp' : BooleanBoundaryFeasible (internalBoundary A B) (setRegion (regionSet partition)) := by
    simpa using hp
  obtain ⟨hAD, hBD⟩ := (internal_feasible_iff A B _ hAB).mp hp'
  have he : cutCapacity ends (internalCapacity ends w ((A ∪ B) ∪ J)) (regionSet partition) =
      a (setRegion ((A ∪ B) ∪ J)) := by
    rw [internalCapacity_eq_internalCutCost, setRegion_regionSet, hcost]
  refine ⟨regionSet partition, ?_, he, ?_⟩
  · refine ⟨fun e => (hgeo.weight_pos e).le, hAB, hABC, hA, hB, hC,
      ?_, ?_, hsub, hCW, ?_, hAD, hBD, ?_⟩
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · intro Z hZ hCZ
      have H := hgeo.base_minimum (setRegion Z) ((outer_feasible_iff A B C Z hABC).mpr ⟨hZ, hCZ⟩)
      simpa only [cutCapacity_eq_cutCost, setRegion_regionSet] using H
    · intro Z hAZ hBZ
      rw [he, internalCapacity_eq_internalCutCost]
      exact (hgeo.internal_minimum _).2 _ ((internal_feasible_iff A B Z hAB).mpr ⟨hAZ, hBZ⟩)
  · rw [he, cutCapacity_eq_cutCost, cutCapacity_eq_cutCost, setRegion_regionSet]
    exact hgeo.region_optimal _ hf

#print axioms mem_regionSet
#print axioms setRegion_regionSet
#print axioms regionSet_setRegion
#print axioms outer_feasible_iff
#print axioms internal_feasible_iff
#print axioms cutCapacity_eq_cutCost
#print axioms internalCapacity_eq_internalCutCost
#print axioms bulk_outerBoundary
#print axioms component_feasible
#print axioms exists_component_cutGeometry
end
end ReflectedEntropy.NetworkComponentGeometry
