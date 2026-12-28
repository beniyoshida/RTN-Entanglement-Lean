import NetworkComponentGeometry
import NetworkReplicaMomentInputs

/-! # Canonical physical terminal pins and attained internal seam -/
namespace ReflectedEntropy.NetworkTerminalGeometry
noncomputable section
open FiniteCutGap RegionRestriction NetworkComponentGeometry TensorContractions
  NetworkReplicaGraph NetworkReplicaDualEnsemble NetworkReplicaDualLimit
  GraphBoundarySewing ThreeBoundarySewing CenteredNetworkPhysicalRank
  CenteredNetworkGraphRank NetworkBoundaryReindex
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem terminal_mem (A B C : Finset V) (t : Terminal (bulk (outerBoundary A B C))) :
    t.val ∈ (A ∪ B) ∪ C := by
  have H := t.property
  rw [congrFun (bulk_outerBoundary A B C) t.val] at H
  by_contra hn
  change (if t.val ∈ (A ∪ B) ∪ C then false else true) ≠ true at H
  simp only [if_neg hn, ne_self_iff_false] at H

theorem terminalRegion_A_iff (A B C : Finset V)
    (t : Terminal (bulk (outerBoundary A B C))) :
    terminalRegion (bulk (outerBoundary A B C)) A B t = .A ↔ t.val ∈ A := by
  unfold terminalRegion
  split_ifs <;> simp_all

theorem terminalRegion_B_iff (A B C : Finset V) (hAB : Disjoint A B)
    (t : Terminal (bulk (outerBoundary A B C))) :
    terminalRegion (bulk (outerBoundary A B C)) A B t = .B ↔ t.val ∈ B := by
  unfold terminalRegion
  by_cases ha : t.val ∈ A
  · have hb : t.val ∉ B := fun h => Finset.disjoint_left.mp hAB ha h
    simp [ha, hb]
  · simp [ha]

theorem terminalRegion_C_iff (A B C : Finset V) (hABC : Disjoint (A ∪ B) C)
    (t : Terminal (bulk (outerBoundary A B C))) :
    terminalRegion (bulk (outerBoundary A B C)) A B t = .C ↔ t.val ∈ C := by
  have ht := terminal_mem A B C t
  have hd : t.val ∈ C → t.val ∉ A ∪ B := fun hc hab => Finset.disjoint_left.mp hABC hab hc
  unfold terminalRegion
  by_cases ha : t.val ∈ A <;> by_cases hb : t.val ∈ B <;>
    simp [ha, hb] <;> aesop

theorem terminal_compatibility (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (U side : V → Bool)
    (hU : BooleanBoundaryFeasible (outerBoundary A B C) U)
    (hside : BooleanBoundaryFeasible (internalBoundary A B) side) :
    TerminalCompatibility (bulk (outerBoundary A B C)) U side
      (terminalRegion (bulk (outerBoundary A B C)) A B) := by
  constructor
  · intro t ht
    have ha := (terminalRegion_A_iff A B C t).mp ht
    exact hU t.val true (by simp [outerBoundary, ha])
  · intro t ht
    have hb := (terminalRegion_B_iff A B C hAB t).mp ht
    exact hU t.val true (by simp [outerBoundary, hb])
  · intro t ht
    have hc := (terminalRegion_C_iff A B C hABC t).mp ht
    have hn : t.val ∉ A ∪ B := fun h => Finset.disjoint_left.mp hABC h hc
    exact hU t.val false (by simp [outerBoundary, hn, hc])
  · intro t ht
    have ha := (terminalRegion_A_iff A B C t).mp ht
    exact hside t.val true (by simp [internalBoundary, ha])
  · intro t ht
    have hb := (terminalRegion_B_iff A B C hAB t).mp ht
    have hn : t.val ∉ A := fun h => Finset.disjoint_left.mp hAB h hb
    exact hside t.val false (by simp [internalBoundary, hn, hb])

theorem retain_terminalRegion (A B C : Finset V) :
    retainRegion (terminalRegion (bulk (outerBoundary A B C)) A B) =
      retain (outerBoundary A B C) := by
  funext t
  unfold retainRegion terminalRegion retain outerBoundary
  by_cases ha : t.val ∈ A <;> by_cases hb : t.val ∈ B <;> by_cases hc : t.val ∈ C <;>
    simp [ha, hb, hc]

theorem internalCutCost_eq_seam_sum (ends : E → V × V) (w : E → ℝ)
    (U side : V → Bool) :
    internalCutCost ends w U side = ∑ e ∈ seam ends U side, w e := by
  unfold internalCutCost seam
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  cases hu : U (ends e).1 <;> cases hv : U (ends e).2 <;>
    cases hs : side (ends e).1 <;> cases ht : side (ends e).2 <;>
    simp [edgeInternalCost, Triway.edgeCutCost, leftIncident, rightIncident, hu, hv, hs, ht]

theorem exists_attained_compatible_seam (ends : E → V × V) (w : E → ℝ)
    (A B C : Finset V) (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (U : V → Bool) (hU : BooleanBoundaryFeasible (outerBoundary A B C) U)
    (a : ℝ) (ha : IsInternalMinimum ends w (internalBoundary A B) U a) :
    ∃ side : V → Bool,
      TerminalCompatibility (bulk (outerBoundary A B C)) U side
        (terminalRegion (bulk (outerBoundary A B C)) A B) ∧
      (∑ e ∈ seam ends U side, w e) = a := by
  obtain ⟨side, hs, hc⟩ := ha.1
  exact ⟨side, terminal_compatibility A B C hAB hABC U side hU hs,
    (internalCutCost_eq_seam_sum ends w U side).symm.trans hc⟩

#print axioms terminal_mem
#print axioms terminalRegion_A_iff
#print axioms terminalRegion_B_iff
#print axioms terminalRegion_C_iff
#print axioms terminal_compatibility
#print axioms retain_terminalRegion
#print axioms internalCutCost_eq_seam_sum
#print axioms exists_attained_compatible_seam
end
end ReflectedEntropy.NetworkTerminalGeometry
