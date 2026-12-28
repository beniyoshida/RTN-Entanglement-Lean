import CutGramCardinality

/-! # Actual half-bond coordinate decomposition -/
namespace ReflectedEntropy.CutGramBond
noncomputable section
open Equiv TensorContractions NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramCardinality
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def inputAssignment (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (i : (e : E) → Fin (d e)) :
    Input cut (fun v => LocalIndex ends d v.val) :=
  fun t => graphAssignment ends d t.val.val i

abbrev InternalHalfEdge (ends : E → V × V) (side : V → Bool) :=
  {e : HalfEdge ends side // side (ends e.val).1 = side (ends e.val).2}

theorem inputEquiv_assignment (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (i : (e : HalfEdge ends side) → Fin (d e.val)) (e : CrossEdge ends side) :
    inputEquiv ends d bulk side
      (inputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) i) e = i (crossHalfEdge ends side e) := rfl

/-- An actual half-bond assignment consists of its actual cut input plus its
independent internal bonds. This proves uniform fiber cardinality. -/
def halfBondEquiv (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :
    ((e : HalfEdge ends side) → Fin (d e.val)) ≃
      (Input (halfCut ends bulk side)
        (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val) ×
      ((e : InternalHalfEdge ends side) → Fin (d e.val.val))) where
  toFun i := (inputAssignment (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) i, fun e => i e.val)
  invFun p e := if hc : side (ends e.val).1 ≠ side (ends e.val).2 then
      inputEquiv ends d bulk side p.1 ⟨e.val, hc⟩
    else p.2 ⟨e, not_not.mp hc⟩
  left_inv i := by
    funext e
    dsimp only
    split_ifs with hc
    · rw [inputEquiv_assignment]
      rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply (inputEquiv ends d bulk side).injective
      funext e
      rw [inputEquiv_assignment]
      dsimp only [crossHalfEdge]
      rw [dif_pos e.property]
    · funext e
      dsimp only
      rw [dif_neg (not_not_intro e.property)]

theorem halfBondEquiv_symm_input (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (p : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val) ×
      ((e : InternalHalfEdge ends side) → Fin (d e.val.val))) :
    inputAssignment (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side)
      ((halfBondEquiv ends d bulk side).symm p) = p.1 :=
  congrArg Prod.fst ((halfBondEquiv ends d bulk side).apply_symm_apply p)

#print axioms inputEquiv_assignment
#print axioms halfBondEquiv
#print axioms halfBondEquiv_symm_input
end
end ReflectedEntropy.CutGramBond
