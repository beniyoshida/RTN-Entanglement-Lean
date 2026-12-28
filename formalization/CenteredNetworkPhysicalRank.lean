import CenteredNetworkGraphRank
import NetworkPartialTraceKernel
import GraphBoundarySewing
import NetworkReplicaDualSewing

/-! # Actual physical centered components and the internal-cut factorization -/
namespace ReflectedEntropy.CenteredNetworkPhysicalRank
noncomputable section
open Equiv TensorContractions CenteredNetworkWick NetworkReplicaGraph NetworkReplicaDualSewing
  ThreeBoundarySewing GraphBoundarySewing CenteredNetworkGraphRank CenteredNetworkAmputation
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- A genuine internal partition contains A, B and assigns them to the
appropriate side, while C is outside the active region. -/
structure TerminalCompatibility (bulk U side : V → Bool)
    (region : Terminal bulk → Triway.Region) : Prop where
  activeA : ∀ t, region t = .A → U t.val = true
  activeB : ∀ t, region t = .B → U t.val = true
  inactiveC : ∀ t, region t = .C → U t.val = false
  leftA : ∀ t, region t = .A → side t.val = true
  rightB : ∀ t, region t = .B → side t.val = false

abbrev ARow (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region) :=
  AIndex region (fun t => LocalIndex ends d t.val) × AIndex region (fun t => LocalIndex ends d t.val)
abbrev BCol (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region) :=
  BIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val)

/-- The actual retained A/B matrix of the full-graph centered component. -/
def physicalComponent (ends : E → V × V) (d : E → ℕ) (bulk U : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ReflectedState.partialTraceRight
    (groupedDouble ends d bulk region (componentLocal ends d bulk U x))

/-- The actual left vertex tensor includes fixed A ket/bra boundary values. -/
def leftTensor (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (v : V) (a : ARow ends d bulk region)
    (q : (h : EndpointLeg ends v) → EdgePair d h.val.1) : ℂ :=
  if hv : bulk v = true then
    centeredDouble (x v) (fun h => (q h).1) (fun h => (q h).2)
  else if hr : region ⟨v, hv⟩ = .A then
    delta (fun h => (q h).1) (a.1 ⟨⟨v, hv⟩, hr⟩) *
      delta (fun h => (q h).2) (a.2 ⟨⟨v, hv⟩, hr⟩)
  else 1

/-- The actual right vertex tensor includes fixed B ket/bra boundary values. -/
def rightTensor (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (v : V) (b : BCol ends d bulk region)
    (q : (h : EndpointLeg ends v) → EdgePair d h.val.1) : ℂ :=
  if hv : bulk v = true then
    centeredDouble (x v) (fun h => (q h).1) (fun h => (q h).2)
  else if hr : region ⟨v, hv⟩ = .B then
    delta (fun h => (q h).1) (b.1 ⟨⟨v, hv⟩, hr⟩) *
      delta (fun h => (q h).2) (b.2 ⟨⟨v, hv⟩, hr⟩)
  else 1

/-- The actual terminal contraction after tracing C. -/
def terminalFactor (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (a : ARow ends d bulk region) (b : BCol ends d bulk region)
    (q : (e : E) → EdgePair d e) (t : Terminal bulk) : ℂ :=
  if hr : region t = .A then
    delta (fun h : EndpointLeg ends t.val => (q h.val.1).1) (a.1 ⟨t, hr⟩) *
      delta (fun h : EndpointLeg ends t.val => (q h.val.1).2) (a.2 ⟨t, hr⟩)
  else if hr : region t = .B then
    delta (fun h : EndpointLeg ends t.val => (q h.val.1).1) (b.1 ⟨t, hr⟩) *
      delta (fun h : EndpointLeg ends t.val => (q h.val.1).2) (b.2 ⟨t, hr⟩)
  else delta (fun h : EndpointLeg ends t.val => (q h.val.1).1)
    (fun h : EndpointLeg ends t.val => (q h.val.1).2)

/-- The genuine bulk or terminal double contraction at one vertex. -/
def physicalVertex (ends : E → V × V) (d : E → ℕ) (bulk U : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (a : ARow ends d bulk region) (b : BCol ends d bulk region)
    (q : (e : E) → EdgePair d e) (v : V) : ℂ :=
  if hv : bulk v = true then
    componentLocal ends d bulk U x ⟨v, hv⟩
      (graphAssignment ends d v (fun e => (q e).1))
      (graphAssignment ends d v (fun e => (q e).2))
  else terminalFactor ends d bulk region a b q ⟨v, hv⟩

/-- The actual physical vertex splits into its two active-side factors and
its inactive local identity. -/
theorem physicalVertex_split (ends : E → V × V) (d : E → ℕ) (bulk U side : V → Bool)
    (region : Terminal bulk → Triway.Region) (hc : TerminalCompatibility bulk U side region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (a : ARow ends d bulk region) (b : BCol ends d bulk region)
    (q : (e : E) → EdgePair d e) (v : V) :
    physicalVertex ends d bulk U region x a b q v =
      (if U v = true then if side v = true then
        leftTensor ends d bulk region x v a (pairedLocal ends d v q) else 1 else 1) *
      (if U v = true then if side v = true then 1 else
        rightTensor ends d bulk region x v b (pairedLocal ends d v q) else 1) *
      (if U v = true then 1 else delta
        (graphAssignment ends d v (fun e => (q e).1))
        (graphAssignment ends d v (fun e => (q e).2))) := by
  by_cases hv : bulk v = true
  · cases hu : U v <;> cases hs : side v <;>
      simp [physicalVertex, leftTensor, rightTensor, componentLocal, hv, hu, hs,
        pairedLocal, graphAssignment] <;> rfl
  · cases hr : region ⟨v, hv⟩ with
    | A =>
      have hu := hc.activeA ⟨v, hv⟩ hr
      have hs := hc.leftA ⟨v, hv⟩ hr
      simp [physicalVertex, terminalFactor, leftTensor, rightTensor, hv, hr, hu, hs,
        pairedLocal, graphAssignment]
    | B =>
      have hu := hc.activeB ⟨v, hv⟩ hr
      have hs := hc.rightB ⟨v, hv⟩ hr
      simp [physicalVertex, terminalFactor, leftTensor, rightTensor, hv, hr, hu, hs,
        pairedLocal, graphAssignment]
    | C =>
      have hu := hc.inactiveC ⟨v, hv⟩ hr
      simp [physicalVertex, terminalFactor, hv, hr, hu, graphAssignment]
      rfl

/-- The physical local products give exactly the actual amputated
contraction, including the fixed A/B terminal values. -/
theorem physicalVertex_product (ends : E → V × V) (d : E → ℕ) (bulk U side : V → Bool)
    (region : Terminal bulk → Triway.Region) (hc : TerminalCompatibility bulk U side region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (a : ARow ends d bulk region) (b : BCol ends d bulk region)
    (q : (e : E) → EdgePair d e) :
    (∏ v, physicalVertex ends d bulk U region x a b q v) =
      leftProduct ends d U side (leftTensor ends d bulk region x) a q *
        rightProduct ends d U side (rightTensor ends d bulk region x) b q *
          ∏ e, edgeWeight ends d U e (q e) := by
  simp_rw [physicalVertex_split ends d bulk U side region hc x a b q]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have HL := NetworkReplicaSewing.vertex_split U
    (fun v => if side v = true then leftTensor ends d bulk region x v a (pairedLocal ends d v q) else 1)
    (fun _ => (1 : ℂ))
  have HR := NetworkReplicaSewing.vertex_split U
    (fun v => if side v = true then (1 : ℂ) else rightTensor ends d bulk region x v b (pairedLocal ends d v q))
    (fun _ => (1 : ℂ))
  simp only [Finset.prod_const_one, mul_one] at HL HR
  rw [HL, HR]
  change leftProduct ends d U side (leftTensor ends d bulk region x) a q *
    rightProduct ends d U side (rightTensor ends d bulk region x) b q * _ = _
  congr 1
  exact inactive_identity_eq_edge_product ends d U
    (fun e => (q e).1) (fun e => (q e).2)

/-- The actual vertex contraction, with fixed terminal ket/bra values,
is the matrix already factorized through the internal paired seam. -/
theorem physicalVertex_sum_eq_amputated (ends : E → V × V) (d : E → ℕ)
    (bulk U side : V → Bool) (region : Terminal bulk → Triway.Region)
    (hc : TerminalCompatibility bulk U side region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (fun a b => ∑ q : (e : E) → EdgePair d e,
      ∏ v, physicalVertex ends d bulk U region x a b q v) =
        amputatedMatrix ends d U side (leftTensor ends d bulk region x)
          (rightTensor ends d bulk region x) := by
  funext a b
  exact Finset.sum_congr rfl (fun q _ => physicalVertex_product ends d bulk U side region hc x a b q)

/-- Retaining the ket and bra as a paired edge assignment is an actual
finite change of variables. -/
def pairedAssignmentEquiv (d : E → ℕ) :
    (((e : E) → Fin (d e)) × ((e : E) → Fin (d e))) ≃ ((e : E) → EdgePair d e) where
  toFun p e := (p.1 e, p.2 e)
  invFun q := (fun e => (q e).1, fun e => (q e).2)
  left_inv _p := rfl
  right_inv _q := rfl

/-- Equality of conditional scalars is independent of the particular
native or classical decision procedure used for the proposition. -/
theorem ite_decision_congr {p q : Prop} (dp : Decidable p) (dq : Decidable q)
    (hp : p ↔ q) (a b : ℂ) : @ite ℂ p dp a b = @ite ℂ q dq a b := by
  cases dp with
  | isTrue hp₀ =>
    cases dq with
    | isTrue _ => rfl
    | isFalse hq₀ => exact False.elim (hq₀ (hp.mp hp₀))
  | isFalse hp₀ =>
    cases dq with
    | isTrue hq₀ => exact False.elim (hp₀ (hp.mpr hq₀))
    | isFalse _ => rfl

/-- Tracing the actual C boundary inserts its local identity and retains
the A and B ket/bra values separately. -/
theorem boundaryKernel_ABC (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (a : ARow ends d bulk region) (b : BCol ends d bulk region)
    (i j : (e : E) → Fin (d e)) :
    (∑ c : CIndex region (fun t => LocalIndex ends d t.val),
      boundaryKernel ends d bulk (assembleABC region ((a.1, b.1), c)) i *
        boundaryKernel ends d bulk (assembleABC region ((a.2, b.2), c)) j) =
      ∏ t, terminalFactor ends d bulk region a b (fun e => (i e, j e)) t := by
  have HK := NetworkPartialTraceKernel.boundary_kernel_partialTrace_ABC region
    (fun t => graphAssignment ends d t.val i) (fun t => graphAssignment ends d t.val j)
    a.1 a.2 b.1 b.2
  refine Eq.trans ?_ (HK.trans ?_)
  · apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
    intro c _
    apply congrArg₂ (fun z w : ℂ => z * w)
    · unfold boundaryKernel
      apply Finset.prod_congr rfl
      intro t _
      exact ite_decision_congr _ _ eq_comm 1 0
    · unfold boundaryKernel
      apply Finset.prod_congr rfl
      intro t _
      exact ite_decision_congr _ _ eq_comm 1 0
  · apply Finset.prod_congr rfl
    intro t _
    unfold terminalFactor
    split <;> rename_i hr
    · simp only [hr, dite_true]
      unfold delta
      dsimp only [graphAssignment]
      apply congrArg₂ (fun z w : ℂ => z * w)
      · exact ite_decision_congr _ _ eq_comm 1 0
      · exact ite_decision_congr _ _ eq_comm 1 0
    · simp only [hr, reduceCtorEq, dite_false, dite_true]
      unfold delta
      dsimp only [graphAssignment]
      apply congrArg₂ (fun z w : ℂ => z * w)
      · exact ite_decision_congr _ _ eq_comm 1 0
      · exact ite_decision_congr _ _ eq_comm 1 0
    · simp only [hr, reduceCtorEq, dite_false]
      unfold delta
      dsimp only [graphAssignment]
      exact ite_decision_congr _ _ eq_comm 1 0

/-- The actual realignment of the centered physical AB matrix is exactly
the concrete vertex contraction, with no matrix/graph identity assumed. -/
theorem realign_physicalComponent_eq_vertexSum (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Realignment.realign (physicalComponent ends d bulk U region x) =
      (fun a b => ∑ q : (e : E) → EdgePair d e,
        ∏ v, physicalVertex ends d bulk U region x a b q v) := by
  ext a b
  unfold Realignment.realign physicalComponent ReflectedState.partialTraceRight groupedDouble openDouble
  have HS := Equiv.sum_comp (pairedAssignmentEquiv d)
    (fun q => ∏ v, physicalVertex ends d bulk U region x a b q v)
  refine Eq.trans ?_ HS
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro j _
  rw [← Finset.sum_mul]
  rw [boundaryKernel_ABC ends d bulk region a b i j]
  symm
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => bulk v = true)
    (physicalVertex ends d bulk U region x a b ((pairedAssignmentEquiv d) (i, j)))]
  rw [mul_comm]
  apply congrArg₂ (fun z w : ℂ => z * w)
  · apply Finset.prod_congr rfl
    intro t _
    simp only [physicalVertex, t.property, dite_false]
    rfl
  · apply Finset.prod_congr rfl
    intro v _
    simp only [physicalVertex, v.property, dite_true]
    rfl

/-- The actual physical coefficient matrix factors through precisely the
paired indices on the internal U cut. -/
theorem realign_physicalComponent_eq_amputated (ends : E → V × V) (d : E → ℕ)
    (bulk U side : V → Bool) (region : Terminal bulk → Triway.Region)
    (hc : TerminalCompatibility bulk U side region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Realignment.realign (physicalComponent ends d bulk U region x) =
      amputatedMatrix ends d U side (leftTensor ends d bulk region x)
        (rightTensor ends d bulk region x) :=
  (realign_physicalComponent_eq_vertexSum ends d bulk U region x).trans
    (physicalVertex_sum_eq_amputated ends d bulk U side region hc x)

/-- Actual full-graph centered physical components have the internal-cut
rank bound; it is derived from the actual tensor network contraction. -/
theorem realign_physicalComponent_rank (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk U side : V → Bool) (region : Terminal bulk → Triway.Region)
    (hc : TerminalCompatibility bulk U side region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (Realignment.realign (physicalComponent ends d bulk U region x)).rank ≤
      ∏ e ∈ seam ends U side, d e ^ 2 := by
  rw [realign_physicalComponent_eq_amputated ends d bulk U side region hc x]
  exact amputatedMatrix_rank ends d hd U side _ _

#print axioms ite_decision_congr
#print axioms boundaryKernel_ABC
#print axioms realign_physicalComponent_eq_vertexSum
#print axioms realign_physicalComponent_eq_amputated
#print axioms realign_physicalComponent_rank
#print axioms physicalVertex_split
#print axioms physicalVertex_product
#print axioms physicalVertex_sum_eq_amputated
end
end ReflectedEntropy.CenteredNetworkPhysicalRank
