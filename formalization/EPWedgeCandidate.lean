import EPWedgeAverage
import CutGramGroupedEffective
import CandidateNetworkMoment
import NetworkTerminalGeometry

/-! Pointwise identification of the centered physical wedge with the
full-graph coefficient. The exterior contributes a deterministic scalar. -/
namespace EntanglementOfPurification.Lemma4
noncomputable section
open Matrix Equiv ReflectedEntropy
open TensorContractions NetworkReplicaGraph CutGramMatrix CutGramBond CutGramIdentity
  CutGramCutGraph CutGramCardinality CutGramBoundaryCoordinates CutGramCoordinates
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit NetworkReplicaDualSewing
  NetworkReplicaDualMatrix CenteredNetworkNormalization CenteredNetworkWick
  CenteredNetworkAmputation NetworkBoundaryReindex ThreeBoundarySewing
  CenteredNetworkPhysicalRank CenteredNetworkDualMoment CutGramGroupedEffective
  CutGramEffectiveNetwork FiniteCutGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (u W : V → Bool) (p : Terminal u → Bool)

private abbrev Bonds := (e : E) → Fin (d e)
private abbrev Rows := Input p (fun t => LocalIndex a d t.val)

private def live (x : Sample a d) (i j : Bonds d) (v : V) : ℂ :=
  if u v = true then centeredDouble (x v) (graphAssignment a d v i)
    (graphAssignment a d v j) else 1

private def wire (i j : Bonds d) (e : E) : ℂ :=
  if W (a e).1 = true ∧ W (a e).2 = true then 1 else delta (i e) (j e)

private def summand (x : Sample a d) (k l : Rows a d u p) (i j : Bonds d) : ℂ :=
  (if k = inputAssignment a d u p i then 1 else 0) *
  (if l = inputAssignment a d u p j then 1 else 0) *
  (∏ v : SideVertex W, live a d u x i j v.val) * ∏ e, wire a d W i j e

private theorem terminal_delta (hp : ∀ t, W t.val = p t) (i j : Bonds d) :
    delta (outputAssignment a d u p i) (outputAssignment a d u p j) =
    ∏ t : Terminal u, if W t.val = true then (1 : ℂ) else
      delta (graphAssignment a d t.val i) (graphAssignment a d t.val j) := by
  simp_rw [hp]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => p t = true)]
  have h : (∏ t : {t // p t = true}, if p t.val = true then (1 : ℂ) else
      delta (graphAssignment a d t.val.val i) (graphAssignment a d t.val.val j)) = 1 :=
    Finset.prod_eq_one fun t _ => if_pos t.property
  rw [h, one_mul]
  have ht : (∏ t : {t // p t ≠ true}, if p t.val = true then (1 : ℂ) else
      delta (graphAssignment a d t.val.val i) (graphAssignment a d t.val.val j)) =
      ∏ t : {t // p t ≠ true},
        delta (graphAssignment a d t.val.val i) (graphAssignment a d t.val.val j) :=
    Finset.prod_congr rfl fun t _ => if_neg t.property
  rw [ht]
  unfold delta outputAssignment
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]

private theorem local_product (hp : ∀ t, W t.val = p t) (x : Sample a d) (i j : Bonds d) :
    delta (outputAssignment a d u p i) (outputAssignment a d u p j) *
      (∏ v : {v // u v = true}, componentLocal a d u W x v
        (graphAssignment a d v.val i) (graphAssignment a d v.val j)) =
    (∏ v : SideVertex W, live a d u x i j v.val) * ∏ e, wire a d W i j e := by
  let f := fun v => if W v = true then live a d u x i j v else 1
  let g := fun v => if W v = true then (1 : ℂ) else
    delta (graphAssignment a d v i) (graphAssignment a d v j)
  have hf : (∏ v, f v) = ∏ v : SideVertex W, live a d u x i j v.val := by
    simpa [f] using NetworkReplicaSewing.vertex_split W (live a d u x i j) (fun _ => 1)
  have hg : (∏ v, g v) = ∏ e, wire a d W i j e :=
    inactive_identity_eq_edge_product a d W i j
  rw [terminal_delta a d u W p hp, ← hf, ← hg, ← Finset.prod_mul_distrib, mul_comm]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => u v = true) (fun v => f v * g v)]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    cases hw : W v.val <;> simp [f, g, live, componentLocal, hw, v.property]
  · apply Finset.prod_congr rfl
    intro v _
    cases hw : W v.val <;> simp [f, g, live, hw, v.property]

private def contraction (x : Sample a d) (k l : Rows a d u p) :=
  ∑ i : Bonds d, ∑ j : Bonds d, summand a d u W p x k l i j

private theorem component_entry (hp : ∀ t, W t.val = p t) (x : Sample a d)
    (k l : Rows a d u p) :
    componentDensity a d u W p x k l = contraction a d u W p x k l := by
  unfold componentDensity cutMatrix partialTrace openDouble contraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, output_sewing, mul_assoc _ (delta _ _), local_product a d u W p hp]
  unfold summand
  simp only [mul_assoc]

/-- Edges with both endpoints outside the selected side. -/
abbrev OutsideEdge := {e : E // ¬ (W (a e).1 = true ∨ W (a e).2 = true)}
def outsideDimension : ℝ := ∏ e : OutsideEdge a W, (d e.val : ℝ)

theorem bond_split :
    bondDimension d = bondDimension (wedgeDim a d W) * outsideDimension a d W := by
  exact (Fintype.prod_subtype_mul_prod_subtype
    (fun e => W (a e).1 = true ∨ W (a e).2 = true) (fun e => (d e : ℝ))).symm

theorem exterior_edge_factor (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, delta i j) = (n : ℂ) := by
  simp [delta]

private theorem exterior_sum {I : Type*} [Fintype I] [DecidableEq I] (m : I → ℕ) :
    (∑ i : Bonds m, ∑ j : Bonds m, ∏ e, delta (i e) (j e)) =
      ((bondDimension m : ℝ) : ℂ) := by
  have he (i j : Bonds m) : (∏ e, delta (i e) (j e)) = if j = i then 1 else 0 := by
    simp only [delta, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]
  simp_rw [he]
  simp [bondDimension, Fintype.card_pi]

private def restrictBonds (i : Bonds d) : Bonds (wedgeDim a d W) := fun e => i e.val

private theorem sum_exterior (F : Bonds (wedgeDim a d W) → Bonds (wedgeDim a d W) → ℂ) :
    (∑ i : Bonds d, ∑ j : Bonds d,
      F (restrictBonds a d W i) (restrictBonds a d W j) *
        ∏ e : OutsideEdge a W, delta (i e.val) (j e.val)) =
    (outsideDimension a d W : ℂ) * ∑ i, ∑ j, F i j := by
  let m := fun e : OutsideEdge a W => d e.val
  let splitE : Bonds d ≃ Bonds (wedgeDim a d W) × Bonds m :=
    Equiv.piEquivPiSubtypeProd (fun e => W (a e).1 = true ∨ W (a e).2 = true) (fun e => Fin (d e))
  let G := fun i j : Bonds (wedgeDim a d W) × Bonds m =>
    F i.1 j.1 * ∏ e, delta (i.2 e) (j.2 e)
  have h : (∑ i : Bonds d, ∑ j : Bonds d,
      F (restrictBonds a d W i) (restrictBonds a d W j) *
        ∏ e : OutsideEdge a W, delta (i e.val) (j e.val)) =
      ∑ i, ∑ j, G i j :=
    Fintype.sum_equiv splitE _ _ fun i => Fintype.sum_equiv splitE _ _ fun j => rfl
  rw [h, Finset.mul_sum]
  simp only [Fintype.sum_prod_type, G]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← Finset.mul_sum]
  rw [mul_comm]
  exact congrArg (fun z : ℂ => z * F i j) (exterior_sum m)

private theorem split_wire (i j : Bonds d) :
    (∏ e, wire a d W i j e) =
    (∏ e : HalfEdge a W, wire (halfEnds a W) (wedgeDim a d W) (halfBase a W)
      (restrictBonds a d W i) (restrictBonds a d W j) e) *
      ∏ e : OutsideEdge a W, delta (i e.val) (j e.val) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype
    (fun e => W (a e).1 = true ∨ W (a e).2 = true) (wire a d W i j)]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro e _
    simp only [wire, halfEnds, halfBase_tail, halfBase_head, restrictBonds]
  · apply Finset.prod_congr rfl
    intro e _
    exact if_neg (fun h => e.property (Or.inl h.1))

theorem cancel_exterior (hd : ∀ e, 0 < d e) :
    ((bondDimension d)⁻¹ : ℂ) * (outsideDimension a d W : ℂ) =
      ((bondDimension (wedgeDim a d W))⁻¹ : ℂ) := by
  have h : 0 < outsideDimension a d W :=
    Finset.prod_pos fun e _ => Nat.cast_pos.mpr (hd e.val)
  have hn : (outsideDimension a d W : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [bond_split a d W, Complex.ofReal_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hn, mul_one]

variable (b : V → Option Bool)
local notation "H" => halfEnds a W
local notation "D" => wedgeDim a d W
local notation "Bₕ" => halfBoundary a W b

/-- The original physical outputs of the half map are the retained inputs
in the physical partial trace. This swaps the roles of the two terminal masks. -/
def outputPhysicalEquiv (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W) :
    HalfOutput a d u W ≃ Physical H D Bₕ := by
  clear p
  subst u
  have hf (v : HalfVertex a W) : bulk Bₕ v = halfBulk a (bulk b) W v :=
    congrFun (wedge_bulk a b W) v
  let f : {t : Terminal (bulk Bₕ) // retain Bₕ t = true} →
      {t : Terminal (halfBulk a (bulk b) W) // halfCut a (bulk b) W t ≠ true} :=
    fun t => ⟨⟨t.val.val, by rw [← hf]; exact t.val.property⟩, by
      have h := t.property
      rw [wedge_retain a b W hw] at h
      simpa using h⟩
  let g : {t : Terminal (halfBulk a (bulk b) W) // halfCut a (bulk b) W t ≠ true} →
      {t : Terminal (bulk Bₕ) // retain Bₕ t = true} :=
    fun t => ⟨⟨t.val.val, by rw [hf]; exact t.val.property⟩, by
      rw [wedge_retain a b W hw]
      simpa using t.property⟩
  exact { toFun := fun z t => z (f t)
          invFun := fun z t => z (g t)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

private def rowEquiv (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W)
    (hp : ∀ t, W t.val = p t) : Rows a d u p ≃ Physical H D Bₕ :=
  (show Rows a d u p ≃ ((t : {t : Terminal u // W t.val = true}) →
      LocalIndex a d t.val.val) from
    { toFun := fun z t => z ⟨t.val, (hp t.val).symm.trans t.property⟩
      invFun := fun z t => z ⟨t.val, (hp t.val).trans t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    ((outputEquiv a d u W).symm.trans (outputPhysicalEquiv a d u W b hu hw))

/-- Group A first and B second, with the same equivalence on ket and bra. -/
def groupedPhysicalEquiv (r : Terminal u → Triway.Region)
    (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W)
    (hr : ∀ t, W t.val = retainRegion r t) :
    (AIndex r (fun t => LocalIndex a d t.val) × BIndex r (fun t => LocalIndex a d t.val)) ≃
      Physical H D Bₕ :=
  (outputGroupedEquiv a d u W r hr).trans (outputPhysicalEquiv a d u W b hu hw)

private theorem assignment_transport (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W)
    (hp : ∀ t, W t.val = p t) (i : Bonds d) :
    rowEquiv a d u W p b hu hw hp (inputAssignment a d u p i) =
      inputAssignment H D (bulk Bₕ) (retain Bₕ) (restrictBonds a d W i) := by
  subst u
  apply (outputPhysicalEquiv a d (bulk b) W b rfl hw).symm.injective
  unfold rowEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply (outputEquiv a d (bulk b) W).injective
  rw [Equiv.apply_symm_apply]
  funext t
  exact (half_graphAssignment_transport a d W ⟨t.val.val,t.property⟩ i).symm

private theorem live_transport (hu : bulk b = u) (x : Sample a d) (i j : Bonds d)
    (v : SideVertex W) :
    live H D (bulk Bₕ) (halfTensors a d W x) (restrictBonds a d W i)
      (restrictBonds a d W j) (Sum.inl v) = live a d u x i j v.val := by
  subst u
  unfold live
  have hb : bulk Bₕ (Sum.inl v) = bulk b v.val := rfl
  rw [hb]
  split_ifs
  · unfold centeredDouble
    apply congrArg₂ (· - ·)
    · rfl
    · unfold delta
      have he : graphAssignment a d v.val j = graphAssignment a d v.val i ↔
          graphAssignment H D (Sum.inl v) (restrictBonds a d W j) =
          graphAssignment H D (Sum.inl v) (restrictBonds a d W i) :=
        by
          rw [← half_graphAssignment_transport a d W v j,
            ← half_graphAssignment_transport a d W v i, Equiv.apply_eq_iff_eq]
          rfl
      by_cases h : graphAssignment a d v.val j = graphAssignment a d v.val i
      · rw [if_pos h, if_pos (he.mp h)]
      · rw [if_neg h, if_neg (mt he.mpr h)]
  · rfl

private def sideLift : SideVertex W ≃ SideVertex (halfBase a W) where
  toFun v := ⟨Sum.inl v, rfl⟩
  invFun v := match hv : v.val with
    | Sum.inl i => i
    | Sum.inr _ => False.elim (by have h := v.property; simp [hv, halfBase] at h)
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨v,h⟩
    cases v with
    | inl _ => rfl
    | inr _ => cases h

private theorem summand_transport (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W)
    (hp : ∀ t, W t.val = p t) (x : Sample a d) (k l : Rows a d u p) (i j : Bonds d) :
    let r := rowEquiv a d u W p b hu hw hp
    summand a d u W p x k l i j =
      summand H D (bulk Bₕ) (halfBase a W) (retain Bₕ) (halfTensors a d W x)
        (r k) (r l) (restrictBonds a d W i) (restrictBonds a d W j) *
      ∏ e : OutsideEdge a W, delta (i e.val) (j e.val) := by
  dsimp only
  unfold summand
  rw [split_wire, ← mul_assoc,
    ← assignment_transport a d u W p b hu hw hp i,
    ← assignment_transport a d u W p b hu hw hp j]
  simp only [Equiv.apply_eq_iff_eq]
  have hprod := Fintype.prod_equiv (sideLift a W)
    (fun v => live a d u x i j v.val)
    (fun z => live H D (bulk Bₕ) (halfTensors a d W x) (restrictBonds a d W i)
      (restrictBonds a d W j) z.val) (fun v => (live_transport a d u W b hu x i j v).symm)
  rw [hprod]

private theorem raw_transport (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W)
    (hp : ∀ t, W t.val = p t) (x : Sample a d) (k l : Rows a d u p) :
    let r := rowEquiv a d u W p b hu hw hp
    componentDensity a d u W p x k l =
      (outsideDimension a d W : ℂ) *
        contraction H D (bulk Bₕ) (halfBase a W) (retain Bₕ) (halfTensors a d W x) (r k) (r l) := by
  dsimp only
  rw [component_entry a d u W p hp]
  unfold contraction
  simp_rw [summand_transport a d u W p b hu hw hp]
  rw [sum_exterior]
  apply congrArg (fun z : ℂ => (outsideDimension a d W : ℂ) * z)
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro i _
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro j _
  rfl


private theorem centered_entry (hc : ∀ v, bulk b v = true → W v = true)
    (ht : ∀ t : Terminal (bulk b), W t.val = retain b t)
    (x : Sample a d) (k l : Physical a d b) :
    Qcen a d b x k l = ((bondDimension d)⁻¹ : ℂ) *
      contraction a d (bulk b) W (retain b) x k l := by
  rw [centered_eq_cutMatrix, smul_apply, smul_eq_mul, ← component_entry a d (bulk b) W _ ht]
  have h : componentLocal a d (bulk b) W x =
      fun v : {v // bulk b v = true} => centeredDouble (x v.val) := by
    funext v i j
    rw [componentLocal, if_pos (hc v.val v.property)]
  rw [componentDensity, h]

private theorem half_centered_entry (hw : BooleanBoundaryFeasible b W)
    (x : Sample H D) (k l : Physical H D Bₕ) :
    wedgeQcen a d b W x k l = ((bondDimension D)⁻¹ : ℂ) *
      contraction H D (bulk Bₕ) (halfBase a W) (retain Bₕ) x k l := by
  apply centered_entry
  · intro v hv
    cases v with
    | inl v => rfl
    | inr e => cases hv
  · intro t
    rw [wedge_retain a b W hw]
    rcases t with ⟨v,h⟩
    cases v <;> rfl

/-- For any compatible grouping, the only scalar on the full component
is the reciprocal of the full product of bond dimensions. -/
theorem centered_physical_component (hd : ∀ e, 0 < d e)
    (r : Terminal u → Triway.Region) (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W)
    (hr : ∀ t, W t.val = retainRegion r t) (x : Sample a d) :
    let e := groupedPhysicalEquiv a d u W b r hu hw hr
    (wedgeQcen a d b W (halfTensors a d W x)).submatrix e e =
      ((bondDimension d)⁻¹ : ℂ) • physicalComponent a d u W r x := by
  dsimp only
  rw [physicalComponent_eq_submatrix]
  ext k l
  rw [submatrix_apply, smul_apply, smul_eq_mul, submatrix_apply,
    raw_transport a d u W (retainRegion r) b hu hw hr,
    half_centered_entry a d W b hw, ← mul_assoc, cancel_exterior a d W hd]
  rfl

theorem centered_realign (hd : ∀ e, 0 < d e)
    (r : Terminal u → Triway.Region) (hu : bulk b = u) (hw : BooleanBoundaryFeasible b W)
    (hr : ∀ t, W t.val = retainRegion r t) (x : Sample a d) :
    let e := groupedPhysicalEquiv a d u W b r hu hw hr
    Realignment.realign ((wedgeQcen a d b W (halfTensors a d W x)).submatrix e e) =
      normalizedCoefficient a d u W r x := by
  dsimp only
  rw [centered_physical_component a d u W b hd r hu hw hr]
  rfl

section Candidate
open NetworkComponentGeometry NetworkTerminalGeometry GraphBoundarySewing
  UnequalReplicaEnsemble CandidateNetworkMoment
variable (A B C U : Finset V)
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "b₀" => outerBoundary A B C
local notation "W₀" => centerMask U

/-- Only the outer terminal conditions of CandidateGeometry are needed. -/
theorem candidate_feasible (w : E → ℝ) (Z : Finset V)
    (hg : CandidateGeometry a w A B C U Z) : BooleanBoundaryFeasible b₀ W₀ := by
  have hs := (outer_feasible_iff A B C U hg.ABC_disjoint).mpr
    ⟨Finset.union_subset hg.A_subset_U hg.B_subset_U, hg.C_disjoint_U⟩
  have he : centerMask U = setRegion U := by
    funext v
    by_cases h : v ∈ U <;> simp [centerMask, setRegion, h]
  rw [he]
  exact hs


theorem candidate_terminals (hw : BooleanBoundaryFeasible b₀ W₀) :
    ∀ t : Terminal u₀, W₀ t.val = retainRegion r₀ t := by
  rw [← bulk_outerBoundary A B C]
  exact retained_terminal_match _ _ hw _ (retain_terminalRegion A B C)

/-- Grouped (A,B) to the actual physical row of the cut-open density. -/
def candidateRows (hw : BooleanBoundaryFeasible b₀ W₀) :
    (AIndex r₀ (fun t => LocalIndex a d t.val) × BIndex r₀ (fun t => LocalIndex a d t.val)) ≃
      Physical (halfEnds a W₀) (wedgeDim a d W₀) (halfBoundary a W₀ b₀) :=
  groupedPhysicalEquiv a d u₀ W₀ b₀ r₀ (bulk_outerBoundary A B C) hw
    (candidate_terminals A B C U hw)

theorem wedge_candidate_physical (hw : BooleanBoundaryFeasible b₀ W₀) (hd : ∀ e, 0 < d e) (x : Sample a d) :
    let e := candidateRows a d A B C U hw
    (wedgeQcen a d b₀ W₀ (halfTensors a d W₀ x)).submatrix e e =
      ((bondDimension d)⁻¹ : ℂ) • physicalComponent a d u₀ W₀ r₀ x :=
  centered_physical_component a d u₀ W₀ b₀ hd r₀ (bulk_outerBoundary A B C) hw
    (candidate_terminals A B C U hw) x

/-- The right side is the coefficient in candidate_integer_moment_upper.
No scaling by the outer cut dimension occurs in this identification. -/
theorem wedge_candidate (hw : BooleanBoundaryFeasible b₀ W₀) (hd : ∀ e, 0 < d e) (x : Sample a d) :
    let e := candidateRows a d A B C U hw
    Realignment.realign ((wedgeQcen a d b₀ W₀ (halfTensors a d W₀ x)).submatrix e e) =
      normalizedCoefficient a d u₀ W₀ r₀ x :=
  centered_realign a d u₀ W₀ b₀ hd r₀ (bulk_outerBoundary A B C) hw
    (candidate_terminals A B C U hw) x

/-- The row is the A ket/bra pair, the column the B ket/bra pair. -/
theorem wedge_candidate_entry (hw : BooleanBoundaryFeasible b₀ W₀) (hd : ∀ e, 0 < d e) (x : Sample a d)
    (i : ARow a d u₀ r₀) (j : BCol a d u₀ r₀) :
    let e := candidateRows a d A B C U hw
    wedgeQcen a d b₀ W₀ (halfTensors a d W₀ x) (e (i.1,j.1)) (e (i.2,j.2)) =
      normalizedCoefficient a d u₀ W₀ r₀ x i j :=
  congrFun (congrFun (wedge_candidate a d A B C U hw hd x) i) j

/-- With no wedge bulk sites, centering leaves the raw density unchanged. -/
theorem wedge_candidate_empty_bulk (hw : BooleanBoundaryFeasible b₀ W₀) (hd : ∀ e, 0 < d e) (x : Sample a d)
    (hs : S (halfBoundary a W₀ b₀) = ∅) :
    let e := candidateRows a d A B C U hw
    Realignment.realign ((wedgeQ a d b₀ W₀ (halfTensors a d W₀ x)).submatrix e e) =
      normalizedCoefficient a d u₀ W₀ r₀ x := by
  have he := (empty_bulk (halfEnds a W₀) (wedgeDim a d W₀) (halfBoundary a W₀ b₀)
    hs ∅ (halfTensors a d W₀ x)).2
  unfold wedgeQ
  rw [← he]
  exact wedge_candidate a d A B C U hw hd x

end Candidate
end
end EntanglementOfPurification.Lemma4
