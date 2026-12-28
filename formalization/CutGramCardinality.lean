import CutGramCutGraph
import CutGramMoment

/-! # Actual cut-input index cardinality

Each newly created input vertex has precisely one tensor leg. The complete
input index is therefore one independent bond index per original crossing
edge, rather than an assumed dimension parameter.
-/
namespace ReflectedEntropy.CutGramCardinality
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramCutGraph CutGramMatrix CutGramMoment CutGramGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem halfTail_inr_iff (ends : E → V × V) (side : V → Bool)
    (f : HalfEdge ends side) (e : CrossEdge ends side) :
    halfTail ends side f = Sum.inr e ↔ f.val = e.val ∧ side (ends f.val).1 = false := by
  unfold halfTail
  by_cases ht : side (ends f.val).1 = true
  · simp [ht]
  · have hf : side (ends f.val).1 = false := by cases h : side (ends f.val).1 <;> simp_all
    simp [ht, hf, Subtype.ext_iff]

theorem halfHead_inr_iff (ends : E → V × V) (side : V → Bool)
    (f : HalfEdge ends side) (e : CrossEdge ends side) :
    halfHead ends side f = Sum.inr e ↔ f.val = e.val ∧ side (ends f.val).2 = false := by
  unfold halfHead
  by_cases ht : side (ends f.val).2 = true
  · simp [ht]
  · have hf : side (ends f.val).2 = false := by cases h : side (ends f.val).2 <;> simp_all
    simp [ht, hf, Subtype.ext_iff]

def crossHalfEdge (ends : E → V × V) (side : V → Bool) (e : CrossEdge ends side) :
    HalfEdge ends side := ⟨e.val, by
      have hc := e.property
      cases ht : side (ends e.val).1 <;> cases hh : side (ends e.val).2 <;> simp_all⟩

/-- The unique external endpoint of an actual crossing edge. -/
def inputLeg (ends : E → V × V) (side : V → Bool) (e : CrossEdge ends side) :
    EndpointLeg (halfEnds ends side) (Sum.inr e) :=
  ⟨(crossHalfEdge ends side e, side (ends e.val).1), by
    have hc := e.property
    cases ht : side (ends e.val).1 <;> cases hh : side (ends e.val).2 <;>
      simp_all [EndpointLeg, halfEnds, halfTail, halfHead, crossHalfEdge]⟩

theorem inputLeg_unique (ends : E → V × V) (side : V → Bool) (e : CrossEdge ends side)
    (h : EndpointLeg (halfEnds ends side) (Sum.inr e)) : h = inputLeg ends side e := by
  have H := h.property
  cases hb : h.val.2
  · simp only [hb, halfEnds] at H
    change halfTail ends side h.val.1 = Sum.inr e at H
    obtain ⟨he, hs⟩ := (halfTail_inr_iff ends side h.val.1 e).mp H
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext he
    · change h.val.2 = side (ends e.val).1
      simpa only [hb, he] using hs.symm
  · simp only [hb, halfEnds] at H
    change halfHead ends side h.val.1 = Sum.inr e at H
    obtain ⟨he, hs⟩ := (halfHead_inr_iff ends side h.val.1 e).mp H
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext he
    · change h.val.2 = side (ends e.val).1
      have hc := e.property
      rw [he] at hs
      cases ht : side (ends e.val).1 <;> simp_all

/-- The actual local index at an input terminal is exactly its original
crossing bond index. -/
def inputLocalEquiv (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (e : CrossEdge ends side) :
    LocalIndex (halfEnds ends side) (fun f => d f.val) (Sum.inr e) ≃ Fin (d e.val) where
  toFun j := j (inputLeg ends side e)
  invFun k h := Fin.cast (by
    have HH := congrArg (fun q => q.val.1.val) (inputLeg_unique ends side e h)
    exact congrArg d HH.symm) k
  left_inv j := by
    funext h
    have HH := inputLeg_unique ends side e h
    subst h
    rfl
  right_inv _ := rfl

def inputTerminalEquiv (ends : E → V × V) (bulk side : V → Bool) :
    {t : Terminal (halfBulk ends bulk side) // halfCut ends bulk side t = true} ≃
      CrossEdge ends side where
  toFun t := match hv : t.val.val with
    | Sum.inl v => False.elim (by have H := t.property; simp [halfCut, hv] at H)
    | Sum.inr e => e
  invFun e := ⟨⟨Sum.inr e, by simp [halfBulk]⟩, rfl⟩
  left_inv t := by
    rcases t with ⟨⟨t, ht⟩, hc⟩
    cases t with
    | inl v => simp [halfCut] at hc
    | inr e => rfl
  right_inv _ := rfl

/-- Reindexing actual input terminals and their singleton legs gives precisely
the product of crossing-edge bond spaces. -/
def inputEquiv (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :
    Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val) ≃
      ((e : CrossEdge ends side) → Fin (d e.val)) :=
  { toFun := fun j e => inputLocalEquiv ends d side e
      (j ⟨⟨Sum.inr e, by simp [halfBulk]⟩, rfl⟩)
    invFun := fun k t => by
      rcases t with ⟨⟨t, ht⟩, hc⟩
      cases t with
      | inl v => simp [halfCut] at hc
      | inr e => exact (inputLocalEquiv ends d side e).symm (k e)
    left_inv := fun j => by
      funext t
      rcases t with ⟨⟨t, ht⟩, hc⟩
      cases t with
      | inl v => simp [halfCut] at hc
      | inr e => exact (inputLocalEquiv ends d side e).symm_apply_apply _
    right_inv := fun k => by
      funext e
      exact (inputLocalEquiv ends d side e).apply_symm_apply _ }

theorem input_card (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :
    Fintype.card (Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) =
      ∏ e : CrossEdge ends side, d e.val := by
  rw [Fintype.card_congr (inputEquiv ends d bulk side), Fintype.card_pi]
  simp only [Fintype.card_fin]

theorem halfBase_tail (ends : E → V × V) (side : V → Bool) (e : HalfEdge ends side) :
    halfBase ends side (halfTail ends side e) = side (ends e.val).1 := by
  cases ht : side (ends e.val).1 <;> simp [halfTail, halfBase, ht]

theorem halfBase_head (ends : E → V × V) (side : V → Bool) (e : HalfEdge ends side) :
    halfBase ends side (halfHead ends side e) = side (ends e.val).2 := by
  cases ht : side (ends e.val).2 <;> simp [halfHead, halfBase, ht]

theorem cutDimension_half (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    cutDimension (halfEnds ends side) (fun e => d e.val) (halfBase ends side) =
      ∏ e : CrossEdge ends side, (d e.val : ℝ) := by
  unfold cutDimension halfEnds
  simp only [halfBase_tail, halfBase_head]
  symm
  apply Fintype.prod_of_injective (crossHalfEdge ends side)
    (by intro e f h; exact Subtype.ext (congrArg (fun q : HalfEdge ends side => q.val) h))
    (fun e : CrossEdge ends side => (d e.val : ℝ))
    (fun e : HalfEdge ends side => if side (ends e.val).1 = side (ends e.val).2 then 1 else (d e.val : ℝ))
  · intro e he
    have H : side (ends e.val).1 = side (ends e.val).2 := by
      by_contra hc
      apply he
      exact ⟨⟨e.val, hc⟩, Subtype.ext rfl⟩
    simp only [H, if_true]
  · intro e
    simp only [crossHalfEdge, e.property, if_false]

/-- The dimension in the genuine graph moment bound is the cardinality of
the actual cut-map input space. -/
theorem input_card_eq_cutDimension (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :
    (Fintype.card (Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) : ℝ) =
      cutDimension (halfEnds ends side) (fun e => d e.val)
        (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) := by
  rw [input_card, Nat.cast_prod, half_baseCut, cutDimension_half]

#print axioms halfTail_inr_iff
#print axioms halfHead_inr_iff
#print axioms inputLeg
#print axioms inputLeg_unique
#print axioms inputLocalEquiv
#print axioms inputTerminalEquiv
#print axioms inputEquiv
#print axioms input_card
#print axioms halfBase_tail
#print axioms halfBase_head
#print axioms cutDimension_half
#print axioms input_card_eq_cutDimension
end
end ReflectedEntropy.CutGramCardinality
