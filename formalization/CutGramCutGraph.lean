import CutGramGap

/-! # Actual half-graph cuts inherit the original unique graph minimum

Cutting a graph creates one input terminal for each crossing edge. Every
competing half-network cut extends to the original graph by keeping the other
side fixed. Its edge cost is identical, so strict original uniqueness gives
strict uniqueness in the actual half graph.
-/
namespace ReflectedEntropy.CutGramCutGraph
noncomputable section
open Equiv TensorContractions NetworkReplicaGraph CutGramGap FiniteCutGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

abbrev SideVertex (side : V → Bool) := {v : V // side v = true}
abbrev CrossEdge (ends : E → V × V) (side : V → Bool) :=
  {e : E // side (ends e).1 ≠ side (ends e).2}
abbrev HalfEdge (ends : E → V × V) (side : V → Bool) :=
  {e : E // side (ends e).1 = true ∨ side (ends e).2 = true}
abbrev HalfVertex (ends : E → V × V) (side : V → Bool) :=
  SideVertex side ⊕ CrossEdge ends side

theorem cross_of_tail_out (ends : E → V × V) (side : V → Bool)
    (e : HalfEdge ends side) (h : side (ends e.val).1 ≠ true) :
    side (ends e.val).1 ≠ side (ends e.val).2 := by
  have he := e.property
  cases h₁ : side (ends e.val).1 <;> cases h₂ : side (ends e.val).2 <;> simp_all

theorem cross_of_head_out (ends : E → V × V) (side : V → Bool)
    (e : HalfEdge ends side) (h : side (ends e.val).2 ≠ true) :
    side (ends e.val).1 ≠ side (ends e.val).2 := by
  have he := e.property
  cases h₁ : side (ends e.val).1 <;> cases h₂ : side (ends e.val).2 <;> simp_all

def halfTail (ends : E → V × V) (side : V → Bool) (e : HalfEdge ends side) : HalfVertex ends side :=
  if h : side (ends e.val).1 = true then Sum.inl ⟨(ends e.val).1, h⟩
  else Sum.inr ⟨e.val, cross_of_tail_out ends side e h⟩

def halfHead (ends : E → V × V) (side : V → Bool) (e : HalfEdge ends side) : HalfVertex ends side :=
  if h : side (ends e.val).2 = true then Sum.inl ⟨(ends e.val).2, h⟩
  else Sum.inr ⟨e.val, cross_of_head_out ends side e h⟩

/-- Actual half-network edge endpoints: external ends become cut input terminals. -/
def halfEnds (ends : E → V × V) (side : V → Bool) :
    HalfEdge ends side → HalfVertex ends side × HalfVertex ends side :=
  fun e => (halfTail ends side e, halfHead ends side e)

def halfBase (ends : E → V × V) (side : V → Bool) : HalfVertex ends side → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

def halfBoundary (ends : E → V × V) (side : V → Bool) (boundary : V → Option Bool) :
    HalfVertex ends side → Option Bool :=
  Sum.elim (fun v => boundary v.val) (fun _ => some false)

def extendCut (ends : E → V × V) (side : V → Bool) (c : HalfVertex ends side → Bool) : V → Bool :=
  fun v => if h : side v = true then c (Sum.inl ⟨v, h⟩) else false

theorem extend_halfBase (ends : E → V × V) (side : V → Bool) :
    extendCut ends side (halfBase ends side) = side := by
  funext v
  cases h : side v <;> simp [extendCut, halfBase, h]

theorem halfBase_feasible (ends : E → V × V) (side : V → Bool) (boundary : V → Option Bool)
    (hside : BooleanBoundaryFeasible boundary side) :
    BooleanBoundaryFeasible (halfBoundary ends side boundary) (halfBase ends side) := by
  intro v b hb
  cases v with
  | inl v =>
    have H := hside v.val b hb
    simpa only [halfBase, Sum.elim_inl, v.property] using H
  | inr e => simpa [halfBoundary, halfBase] using hb

theorem extend_feasible (ends : E → V × V) (side : V → Bool) (boundary : V → Option Bool)
    (hside : BooleanBoundaryFeasible boundary side) (c : HalfVertex ends side → Bool)
    (hc : BooleanBoundaryFeasible (halfBoundary ends side boundary) c) :
    BooleanBoundaryFeasible boundary (extendCut ends side c) := by
  intro v b hb
  by_cases h : side v = true
  · have H := hc (Sum.inl ⟨v, h⟩) b hb
    simpa only [extendCut, h, dite_true] using H
  · have H := hside v b hb
    have hbfalse : b = false := by cases b <;> simp_all
    simp [extendCut, h, hbfalse]

theorem input_pins (ends : E → V × V) (side : V → Bool) (boundary : V → Option Bool)
    (c : HalfVertex ends side → Bool)
    (hc : BooleanBoundaryFeasible (halfBoundary ends side boundary) c) :
    ∀ e : CrossEdge ends side, c (Sum.inr e) = false := by
  intro e
  exact hc (Sum.inr e) false rfl

theorem halfTail_value (ends : E → V × V) (side : V → Bool)
    (c : HalfVertex ends side → Bool) (hp : ∀ e : CrossEdge ends side, c (Sum.inr e) = false)
    (e : HalfEdge ends side) :
    c (halfTail ends side e) = extendCut ends side c (ends e.val).1 := by
  unfold halfTail extendCut
  split_ifs with h
  · rfl
  · exact hp _

theorem halfHead_value (ends : E → V × V) (side : V → Bool)
    (c : HalfVertex ends side → Bool) (hp : ∀ e : CrossEdge ends side, c (Sum.inr e) = false)
    (e : HalfEdge ends side) :
    c (halfHead ends side e) = extendCut ends side c (ends e.val).2 := by
  unfold halfHead extendCut
  split_ifs with h
  · rfl
  · exact hp _

/-- Every admissible half cut has exactly the cost of its genuine global extension. -/
theorem cutCost_extend (ends : E → V × V) (w : E → ℝ) (side : V → Bool)
    (c : HalfVertex ends side → Bool) (hp : ∀ e : CrossEdge ends side, c (Sum.inr e) = false) :
    Triway.cutCost ends w (extendCut ends side c) =
      Triway.cutCost (halfEnds ends side) (fun e => w e.val) c := by
  unfold Triway.cutCost
  have H := Fintype.sum_subtype_add_sum_subtype
    (fun e : E => side (ends e).1 = true ∨ side (ends e).2 = true)
    (fun e : E => Triway.edgeCutCost (w e) (extendCut ends side c (ends e).1)
      (extendCut ends side c (ends e).2))
  have HO : (∑ e : {e : E // ¬(side (ends e).1 = true ∨ side (ends e).2 = true)},
      Triway.edgeCutCost (w e.val) (extendCut ends side c (ends e.val).1)
        (extendCut ends side c (ends e.val).2)) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have h := e.property
    push_neg at h
    simp [extendCut, h.1, h.2, Triway.edgeCutCost]
  rw [← H, HO, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  change Triway.edgeCutCost (w e.val) (extendCut ends side c (ends e.val).1)
    (extendCut ends side c (ends e.val).2) =
    Triway.edgeCutCost (w e.val) (c (halfTail ends side e)) (c (halfHead ends side e))
  rw [halfTail_value ends side c hp e, halfHead_value ends side c hp e]

/-- Genuine original cut minimality descends to the actual half-network. -/
theorem half_minimum (ends : E → V × V) (w : E → ℝ) (side : V → Bool)
    (boundary : V → Option Bool) (hside : BooleanBoundaryFeasible boundary side)
    (hmin : ∀ c, BooleanBoundaryFeasible boundary c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c) :
    ∀ c, BooleanBoundaryFeasible (halfBoundary ends side boundary) c →
      Triway.cutCost (halfEnds ends side) (fun e => w e.val) (halfBase ends side) ≤
        Triway.cutCost (halfEnds ends side) (fun e => w e.val) c := by
  intro c hc
  have H := hmin (extendCut ends side c) (extend_feasible ends side boundary hside c hc)
  have HB : Triway.cutCost ends w side =
      Triway.cutCost (halfEnds ends side) (fun e => w e.val) (halfBase ends side) := by
    have HB := cutCost_extend ends w side (halfBase ends side) (fun _ => rfl)
    simpa only [extend_halfBase] using HB
  exact HB.symm.le.trans (H.trans_eq
    (cutCost_extend ends w side c (input_pins ends side boundary c hc)))

/-- Strict original cut uniqueness descends to the actual half-network. -/
theorem half_unique (ends : E → V × V) (w : E → ℝ) (side : V → Bool)
    (boundary : V → Option Bool) (hside : BooleanBoundaryFeasible boundary side)
    (hunique : ∀ c, BooleanBoundaryFeasible boundary c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∀ c, BooleanBoundaryFeasible (halfBoundary ends side boundary) c →
      Triway.cutCost (halfEnds ends side) (fun e => w e.val) c =
        Triway.cutCost (halfEnds ends side) (fun e => w e.val) (halfBase ends side) →
      c = halfBase ends side := by
  intro c hc heq
  have Hcost : Triway.cutCost ends w (extendCut ends side c) = Triway.cutCost ends w side := by
    rw [cutCost_extend ends w side c (input_pins ends side boundary c hc), heq,
      ← cutCost_extend ends w side (halfBase ends side) (fun _ => rfl), extend_halfBase]
  have HG := hunique (extendCut ends side c) (extend_feasible ends side boundary hside c hc) Hcost
  funext v
  cases v with
  | inl v =>
    have H := congrFun HG v.val
    simpa [extendCut, v.property, halfBase] using H
  | inr e => exact input_pins ends side boundary c hc e

/-- The original physical terminals are pinned to the chosen base cut. -/
def physicalBoundary (bulk side : V → Bool) : V → Option Bool :=
  fun v => if bulk v = true then none else some (side v)

def halfBulk (ends : E → V × V) (bulk side : V → Bool) : HalfVertex ends side → Bool :=
  Sum.elim (fun v => bulk v.val) (fun _ => false)

/-- Exactly the new cut-edge terminals are retained as half-network inputs. -/
def halfCut (ends : E → V × V) (bulk side : V → Bool) : Terminal (halfBulk ends bulk side) → Bool :=
  fun v => match v.val with | Sum.inl _ => false | Sum.inr _ => true

theorem physicalBoundary_feasible (bulk side : V → Bool) :
    BooleanBoundaryFeasible (physicalBoundary bulk side) side := by
  intro v b hb
  by_cases h : bulk v = true
  · have hb' : (none : Option Bool) = some b := by
      simpa only [physicalBoundary, h, if_true] using hb
    cases hb'
  · have hb' : some (side v) = some b := by
      simpa only [physicalBoundary, h, if_false] using hb
    exact Option.some.inj hb' 

/-- The graph boundary used by the actual cut Gram is exactly the boundary
of the half graph built by cutting the original network. -/
theorem half_cutBoundary (ends : E → V × V) (bulk side : V → Bool) :
    cutBoundary (halfBulk ends bulk side) (halfCut ends bulk side) =
      halfBoundary ends side (physicalBoundary bulk side) := by
  funext v
  cases v with
  | inl v => cases h : bulk v.val <;>
      simp [cutBoundary, halfBulk, halfCut, halfBoundary, physicalBoundary, h, v.property]
  | inr e => simp [cutBoundary, halfBulk, halfCut, halfBoundary]

theorem half_baseCut (ends : E → V × V) (bulk side : V → Bool) :
    baseCut (halfBulk ends bulk side) (halfCut ends bulk side) = halfBase ends side := by
  funext v
  cases v with
  | inl v => cases h : bulk v.val <;> simp [baseCut, halfBulk, halfCut, halfBase, h]
  | inr e => simp [baseCut, halfBulk, halfCut, halfBase]

/-- Original cut minimality supplies the exact minimum hypothesis of the
actual half-network moment theorem. -/
theorem actual_half_minimum (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c) :
    ∀ c, BooleanBoundaryFeasible (cutBoundary (halfBulk ends bulk side) (halfCut ends bulk side)) c →
      Triway.cutCost (halfEnds ends side) (fun e => w e.val)
        (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) ≤
      Triway.cutCost (halfEnds ends side) (fun e => w e.val) c := by
  simpa only [half_cutBoundary, half_baseCut] using
    half_minimum ends w side (physicalBoundary bulk side) (physicalBoundary_feasible bulk side) hmin

/-- Original strict uniqueness supplies the exact uniqueness hypothesis
of the actual half-network moment theorem. -/
theorem actual_half_unique (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∀ c, BooleanBoundaryFeasible (cutBoundary (halfBulk ends bulk side) (halfCut ends bulk side)) c →
      Triway.cutCost (halfEnds ends side) (fun e => w e.val) c =
        Triway.cutCost (halfEnds ends side) (fun e => w e.val)
          (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) →
      c = baseCut (halfBulk ends bulk side) (halfCut ends bulk side) := by
  simpa only [half_cutBoundary, half_baseCut] using
    half_unique ends w side (physicalBoundary bulk side) (physicalBoundary_feasible bulk side) hunique

#print axioms cross_of_tail_out
#print axioms cross_of_head_out
#print axioms extend_halfBase
#print axioms halfBase_feasible
#print axioms extend_feasible
#print axioms input_pins
#print axioms halfTail_value
#print axioms halfHead_value
#print axioms cutCost_extend
#print axioms half_minimum
#print axioms half_unique
#print axioms physicalBoundary_feasible
#print axioms half_cutBoundary
#print axioms half_baseCut
#print axioms actual_half_minimum
#print axioms actual_half_unique
end
end ReflectedEntropy.CutGramCutGraph
