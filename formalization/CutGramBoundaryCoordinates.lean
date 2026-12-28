import CutGramCoordinates
import CutGramCardinality
import CutGramGaussianCoordinates

/-! # Original terminal output and half-graph boundary coordinates -/
namespace ReflectedEntropy.CutGramBoundaryCoordinates
noncomputable section
open TensorContractions NetworkReplicaGraph CutGramCutGraph CutGramMatrix
open CutGramCoordinates CutGramCardinality CutGramGaussianCoordinates
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def outputTerminalEquiv (ends : E → V × V) (bulk side : V → Bool) :
    {t : Terminal (halfBulk ends bulk side) // halfCut ends bulk side t ≠ true} ≃
      {v : Terminal bulk // side v.val = true} where
  toFun t := match hv : t.val.val with
    | Sum.inl v => ⟨⟨v.val, by
        have H := t.val.property
        simpa only [halfBulk, hv, Sum.elim_inl] using H⟩, v.property⟩
    | Sum.inr _ => False.elim (by have H := t.property; simp [halfCut, hv] at H)
  invFun v := ⟨⟨Sum.inl ⟨v.val.val, v.property⟩, v.val.property⟩, by simp [halfCut]⟩
  left_inv t := by
    rcases t with ⟨⟨t, ht⟩, hc⟩
    cases t with
    | inl v => rfl
    | inr e => simp [halfCut] at hc
  right_inv _ := rfl

/-- The actual retained original terminal tensor legs are exactly the
half-network output index, including the original local coordinate changes. -/
def outputEquiv (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :
    Output (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val) ≃
      ((v : {v : Terminal bulk // side v.val = true}) → LocalIndex ends d v.val.val) where
  toFun o v := halfLocalEquiv ends d side ⟨v.val.val, v.property⟩
    (o ((outputTerminalEquiv ends bulk side).symm v))
  invFun o t := by
    rcases t with ⟨⟨t, ht⟩, hc⟩
    cases t with
    | inl v => exact (halfLocalEquiv ends d side v).symm (o ⟨⟨v.val, ht⟩, v.property⟩)
    | inr e => simp [halfCut] at hc
  left_inv o := by
    funext t
    rcases t with ⟨⟨t, ht⟩, hc⟩
    cases t with
    | inl v => exact (halfLocalEquiv ends d side v).symm_apply_apply _
    | inr e => simp [halfCut] at hc
  right_inv o := by
    funext v
    exact (halfLocalEquiv ends d side ⟨v.val.val, v.property⟩).apply_symm_apply _

theorem half_graphAssignment_transport (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (v : SideVertex side) (j : (e : E) → Fin (d e)) :
    halfLocalEquiv ends d side v
      (graphAssignment (halfEnds ends side) (fun e => d e.val) (Sum.inl v)
        (fun e => j e.val)) = graphAssignment ends d v.val j := by
  rfl

def halfTensors (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (v : HalfVertex ends side) → LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ
  | Sum.inl v => sideCoordinates ends d side x v
  | Sum.inr _ => fun _ _ => 0

#print axioms outputTerminalEquiv
#print axioms outputEquiv
#print axioms half_graphAssignment_transport
end
end ReflectedEntropy.CutGramBoundaryCoordinates
