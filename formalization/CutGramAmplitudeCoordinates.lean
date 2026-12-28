import CutGramAmplitude

/-! # Half contraction and original side coordinates -/
namespace ReflectedEntropy.CutGramAmplitudeCoordinates
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramCardinality CutGramBond CutGramIdentity CutGramHermitian
  CutGramCoordinates CutGramBoundaryCoordinates CutGramFactorization ThreeBoundarySewing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem edgeRegion_A_iff (ends : E → V × V) (side : V → Bool) (e : E) :
    edgeRegion ends side e = .A ↔ side (ends e).1 = true ∧ side (ends e).2 = true := by
  cases ht : side (ends e).1 <;> cases hh : side (ends e).2 <;>
    simp [edgeRegion, ht, hh]

def internalEdgeEquiv (ends : E → V × V) (side : V → Bool) :
    InternalHalfEdge ends side ≃ {e : E // edgeRegion ends side e = .A} where
  toFun e := ⟨e.val.val, (edgeRegion_A_iff ends side e.val.val).mpr (by
    have H := e.val.property
    have He := e.property
    rcases H with H | H
    · exact ⟨H, He ▸ H⟩
    · exact ⟨He.symm ▸ H, H⟩)⟩
  invFun e := ⟨⟨e.val, Or.inl ((edgeRegion_A_iff ends side e.val).mp e.property).1⟩,
    ((edgeRegion_A_iff ends side e.val).mp e.property).1.trans
      ((edgeRegion_A_iff ends side e.val).mp e.property).2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def internalIndexEquiv (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    ((e : InternalHalfEdge ends side) → Fin (d e.val.val)) ≃
      AIndex (edgeRegion ends side) (fun e => Fin (d e)) where
  toFun r e := r ((internalEdgeEquiv ends side).symm e)
  invFun l e := l ((internalEdgeEquiv ends side) e)
  left_inv _ := rfl
  right_inv _ := rfl

def crossIndexEquiv (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    ((e : CrossEdge ends side) → Fin (d e.val)) ≃
      CIndex (edgeRegion ends side) (fun e => Fin (d e)) where
  toFun c e := c ⟨e.val, (edgeRegion_C_iff ends side e.val).mp e.property⟩
  invFun c e := c ⟨e.val, (edgeRegion_C_iff ends side e.val).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cutIndexEquiv (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :=
  (inputEquiv ends d bulk side).trans (crossIndexEquiv ends d side)

theorem halfLocal_assignment (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (v : SideVertex side)
    (k : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val))
    (r : (e : InternalHalfEdge ends side) → Fin (d e.val.val)) :
    halfLocalEquiv ends d side v
      (graphAssignment (halfEnds ends side) (fun e => d e.val) (Sum.inl v)
        ((halfBondEquiv ends d bulk side).symm (k, r))) =
      leftLocal ends d side v (internalIndexEquiv ends d side r)
        (cutIndexEquiv ends d bulk side k) := by
  funext h
  change (if hc : side (ends h.val.1).1 ≠ side (ends h.val.1).2 then
      inputEquiv ends d bulk side k ⟨h.val.1, hc⟩
    else r ⟨((halfLegEquiv ends side v).symm h).val.1, not_not.mp hc⟩ : Fin (d h.val.1)) = _
  cases he : edgeRegion ends side h.val.1 with
  | A =>
    have ha := (edgeRegion_A_iff ends side h.val.1).mp he
    have hn : ¬ side (ends h.val.1).1 ≠ side (ends h.val.1).2 := by
      exact not_not_intro (ha.1.trans ha.2.symm)
    rw [dif_neg hn]
    unfold leftLocal
    split <;> rename_i he' <;> first | rfl | cases he.symm.trans he'
  | B => exact False.elim (left_leg_not_B ends side v h he)
  | C =>
    have hc := (edgeRegion_C_iff ends side h.val.1).mp he
    rw [dif_pos hc]
    unfold leftLocal
    split <;> rename_i he' <;> first | rfl | cases he.symm.trans he'

theorem half_tensorEntry (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (v : SideVertex side)
    (j : LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v)) :
    tensorEntry (halfTensors ends d side x) (Sum.inl v) j =
      tensorEntry x v.val (halfLocalEquiv ends d side v j) := by rfl

def halfBulkEquiv (ends : E → V × V) (bulk side : V → Bool) :
    {v : HalfVertex ends side // halfBulk ends bulk side v = true} ≃
      {v : SideVertex side // bulk v.val = true} where
  toFun v := match hv : v.val with
    | Sum.inl w => ⟨w, by simpa only [halfBulk, hv, Sum.elim_inl] using v.property⟩
    | Sum.inr _ => False.elim (by have H := v.property; simp [halfBulk, hv] at H)
  invFun v := ⟨Sum.inl v.val, v.property⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    cases v with
    | inl v => rfl
    | inr e => simp [halfBulk] at hv
  right_inv _ := rfl

def sideTerminalEquiv (bulk side : V → Bool) :
    {v : SideVertex side // bulk v.val ≠ true} ≃
      {v : Terminal bulk // side v.val = true} where
  toFun v := ⟨⟨v.val.val, v.property⟩, v.val.property⟩
  invFun v := ⟨⟨v.val.val, v.property⟩, v.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem output_assignment_transport (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (k : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val))
    (r : (e : InternalHalfEdge ends side) → Fin (d e.val.val))
    (v : {v : Terminal bulk // side v.val = true}) :
    outputEquiv ends d bulk side
      (outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) ((halfBondEquiv ends d bulk side).symm (k, r))) v =
      leftLocal ends d side ⟨v.val.val, v.property⟩
        (internalIndexEquiv ends d side r) (cutIndexEquiv ends d bulk side k) := by
  exact halfLocal_assignment ends d bulk side ⟨v.val.val, v.property⟩ k r

theorem output_assignment_eq_iff (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (b : Boundary ends d bulk)
    (k : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val))
    (r : (e : InternalHalfEdge ends side) → Fin (d e.val.val)) :
    (outputEquiv ends d bulk side).symm (fun v => b v.val) =
      outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) ((halfBondEquiv ends d bulk side).symm (k, r)) ↔
      ∀ v : {v : SideVertex side // bulk v.val ≠ true},
        b ⟨v.val.val, v.property⟩ = leftLocal ends d side v.val
          (internalIndexEquiv ends d side r) (cutIndexEquiv ends d bulk side k) := by
  constructor
  · intro H v
    have HO := congrArg (outputEquiv ends d bulk side) H
    have HV := congrFun HO ((sideTerminalEquiv bulk side) v)
    exact HV.trans (output_assignment_transport ends d bulk side k r _)
  · intro H
    apply (outputEquiv ends d bulk side).injective
    funext v
    have HV := congrFun ((outputEquiv ends d bulk side).apply_symm_apply (fun v => b v.val)) v
    exact HV.trans ((H ((sideTerminalEquiv bulk side).symm v)).trans
        (output_assignment_transport ends d bulk side k r v).symm)

theorem half_bulk_product (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (k : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val))
    (r : (e : InternalHalfEdge ends side) → Fin (d e.val.val)) :
    (∏ v : {v // halfBulk ends bulk side v = true},
      tensorEntry (halfTensors ends d side x) v.val
        (graphAssignment (halfEnds ends side) (fun e => d e.val) v.val
          ((halfBondEquiv ends d bulk side).symm (k, r)))) =
      ∏ v : {v : SideVertex side // bulk v.val = true},
        tensorEntry x v.val.val (leftLocal ends d side v.val
          (internalIndexEquiv ends d side r) (cutIndexEquiv ends d bulk side k)) := by
  apply Fintype.prod_equiv (halfBulkEquiv ends bulk side)
  intro v
  rcases v with ⟨v, hv⟩
  cases v with
  | inr e => simp [halfBulk] at hv
  | inl v =>
    exact (half_tensorEntry ends d side x v _).trans
      (congrArg (tensorEntry x v.val) (halfLocal_assignment ends d bulk side v k r))

theorem half_summand_eq_side_product (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b : Boundary ends d bulk)
    (k : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val))
    (r : (e : InternalHalfEdge ends side) → Fin (d e.val.val)) :
    (if (outputEquiv ends d bulk side).symm (fun v => b v.val) =
      outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) ((halfBondEquiv ends d bulk side).symm (k, r))
      then (1 : ℂ) else 0) *
      (∏ v : {v // halfBulk ends bulk side v = true},
        tensorEntry (halfTensors ends d side x) v.val
          (graphAssignment (halfEnds ends side) (fun e => d e.val) v.val
            ((halfBondEquiv ends d bulk side).symm (k, r)))) =
      ∏ v : SideVertex side, vertexFactor ends d bulk x b v.val
        (leftLocal ends d side v (internalIndexEquiv ends d side r)
          (cutIndexEquiv ends d bulk side k)) := by
  have HB := half_bulk_product ends d bulk side x k r
  have HK : (if (outputEquiv ends d bulk side).symm (fun v => b v.val) =
      outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) ((halfBondEquiv ends d bulk side).symm (k, r))
      then (1 : ℂ) else 0) =
      ∏ v : {v : SideVertex side // bulk v.val ≠ true}, vertexFactor ends d bulk x b v.val.val
        (leftLocal ends d side v.val (internalIndexEquiv ends d side r)
          (cutIndexEquiv ends d bulk side k)) := by
    have HP : (∏ v : {v : SideVertex side // bulk v.val ≠ true},
        vertexFactor ends d bulk x b v.val.val
          (leftLocal ends d side v.val (internalIndexEquiv ends d side r)
            (cutIndexEquiv ends d bulk side k))) =
        ∏ v : {v : SideVertex side // bulk v.val ≠ true},
          (if b ⟨v.val.val, v.property⟩ = leftLocal ends d side v.val
            (internalIndexEquiv ends d side r) (cutIndexEquiv ends d bulk side k)
            then (1 : ℂ) else 0) := by
      apply Finset.prod_congr rfl
      intro v _
      unfold vertexFactor
      rw [dif_neg v.property]
    refine Eq.trans ?_ HP.symm
    simp only [Fintype.prod_ite_zero, Finset.prod_const_one, output_assignment_eq_iff]
  refine (congrArg₂ (· * ·) HK HB).trans ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : SideVertex side => bulk v.val = true)]
  have HA : (∏ v : {v : SideVertex side // bulk v.val = true},
      vertexFactor ends d bulk x b v.val.val
        (leftLocal ends d side v.val (internalIndexEquiv ends d side r)
          (cutIndexEquiv ends d bulk side k))) =
      ∏ v : {v : SideVertex side // bulk v.val = true}, tensorEntry x v.val.val
        (leftLocal ends d side v.val (internalIndexEquiv ends d side r)
          (cutIndexEquiv ends d bulk side k)) := by
    apply Finset.prod_congr rfl
    intro v _
    exact dif_pos v.property
  rw [HA]
  exact mul_comm _ _

/-- The genuine original contraction on one side of a cut is exactly the
cut map of the actual transported half-network, including retained outputs. -/
theorem half_cutMap_eq_leftAmplitude (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b : Boundary ends d bulk)
    (k : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) :
    cutMap (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
      (halfCut ends bulk side) (halfTensors ends d side x)
      ((outputEquiv ends d bulk side).symm (fun v => b v.val)) k =
      leftAmplitude ends d bulk side x b (cutIndexEquiv ends d bulk side k) := by
  have H := CutGramAmplitude.half_cutMap_eq_internal_sum ends d bulk side
    (halfTensors ends d side x) k ((outputEquiv ends d bulk side).symm (fun v => b v.val))
  refine H.trans ?_
  have HS := Fintype.sum_equiv (internalIndexEquiv ends d side)
    (fun r => ∏ v : SideVertex side, vertexFactor ends d bulk x b v.val
      (leftLocal ends d side v (internalIndexEquiv ends d side r) (cutIndexEquiv ends d bulk side k)))
    (fun l => ∏ v : SideVertex side, vertexFactor ends d bulk x b v.val
      (leftLocal ends d side v l (cutIndexEquiv ends d bulk side k))) (fun _ => rfl)
  refine Eq.trans ?_ HS
  apply Finset.sum_congr (by apply Finset.ext; intro r; simp only [Finset.mem_univ])
  intro r _
  exact half_summand_eq_side_product ends d bulk side x b k r

#print axioms half_summand_eq_side_product
#print axioms half_cutMap_eq_leftAmplitude

#print axioms halfBulkEquiv
#print axioms sideTerminalEquiv
#print axioms output_assignment_transport
#print axioms output_assignment_eq_iff
#print axioms half_bulk_product

#print axioms edgeRegion_A_iff
#print axioms internalEdgeEquiv
#print axioms internalIndexEquiv
#print axioms crossIndexEquiv
#print axioms halfLocal_assignment
#print axioms half_tensorEntry
end
end ReflectedEntropy.CutGramAmplitudeCoordinates
