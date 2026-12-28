import CutGramCutGraph
import ThreeBoundarySewing

/-! # Pure open-state factorization through actual cut bond indices

The complete graph amplitude is factored by regrouping its finite bond sum.
The factors are the actual contractions on the two vertex sides, with the
crossing-edge indices retained. No factorization hypothesis is supplied.
-/
namespace ReflectedEntropy.CutGramFactorization
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Internal left, internal right, and crossing bond variables. -/
def edgeRegion (ends : E → V × V) (side : V → Bool) (e : E) : Triway.Region :=
  if side (ends e).1 = true ∧ side (ends e).2 = true then .A
  else if side (ends e).1 = false ∧ side (ends e).2 = false then .B else .C

theorem edgeRegion_C_iff (ends : E → V × V) (side : V → Bool) (e : E) :
    edgeRegion ends side e = .C ↔ side (ends e).1 ≠ side (ends e).2 := by
  cases ht : side (ends e).1 <;> cases hh : side (ends e).2 <;>
    simp [edgeRegion, ht, hh]

theorem left_leg_not_B (ends : E → V × V) (side : V → Bool)
    (v : {v : V // side v = true}) (h : EndpointLeg ends v.val) :
    edgeRegion ends side h.val.1 ≠ .B := by
  have hv := v.property
  have H := h.property
  cases hb : h.val.2 <;> simp only [EndpointLeg, hb, Bool.false_eq_true, ↓reduceIte] at H
  · have hs : side (ends h.val.1).1 = true := by simpa [H] using hv
    simp only [edgeRegion, hs]
    split_ifs <;> simp_all
  · have hs : side (ends h.val.1).2 = true := by simpa [H] using hv
    simp only [edgeRegion, hs]
    split_ifs <;> simp_all

theorem right_leg_not_A (ends : E → V × V) (side : V → Bool)
    (v : {v : V // side v = false}) (h : EndpointLeg ends v.val) :
    edgeRegion ends side h.val.1 ≠ .A := by
  have hv := v.property
  have H := h.property
  cases hb : h.val.2 <;> simp only [EndpointLeg, hb, Bool.false_eq_true, ↓reduceIte] at H
  · have hs : side (ends h.val.1).1 = false := by simpa [H] using hv
    simp only [edgeRegion, hs]
    split_ifs <;> simp_all
  · have hs : side (ends h.val.1).2 = false := by simpa [H] using hv
    simp only [edgeRegion, hs]
    split_ifs <;> simp_all

def leftLocal (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (v : {v : V // side v = true})
    (l : AIndex (edgeRegion ends side) (fun e => Fin (d e)))
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) : LocalIndex ends d v.val :=
  fun h => match he : edgeRegion ends side h.val.1 with
    | .A => l ⟨h.val.1, he⟩
    | .B => False.elim (left_leg_not_B ends side v h he)
    | .C => c ⟨h.val.1, he⟩

def rightLocal (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (v : {v : V // side v = false})
    (r : BIndex (edgeRegion ends side) (fun e => Fin (d e)))
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) : LocalIndex ends d v.val :=
  fun h => match he : edgeRegion ends side h.val.1 with
    | .A => False.elim (right_leg_not_A ends side v h he)
    | .B => r ⟨h.val.1, he⟩
    | .C => c ⟨h.val.1, he⟩

theorem leftLocal_assemble (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (v : {v : V // side v = true})
    (l : AIndex (edgeRegion ends side) (fun e => Fin (d e)))
    (r : BIndex (edgeRegion ends side) (fun e => Fin (d e)))
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) :
    graphAssignment ends d v.val (assembleABC (edgeRegion ends side) ((l, r), c)) =
      leftLocal ends d side v l c := by
  funext h
  unfold graphAssignment assembleABC leftLocal
  split <;> rename_i he
  · split <;> rename_i he' <;> first | rfl | cases he.symm.trans he'
  · exact False.elim (left_leg_not_B ends side v h he)
  · split <;> rename_i he' <;> first | rfl | cases he.symm.trans he'

theorem rightLocal_assemble (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (v : {v : V // side v = false})
    (l : AIndex (edgeRegion ends side) (fun e => Fin (d e)))
    (r : BIndex (edgeRegion ends side) (fun e => Fin (d e)))
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) :
    graphAssignment ends d v.val (assembleABC (edgeRegion ends side) ((l, r), c)) =
      rightLocal ends d side v r c := by
  funext h
  unfold graphAssignment assembleABC rightLocal
  split <;> rename_i he
  · exact False.elim (right_leg_not_A ends side v h he)
  · split <;> rename_i he' <;> first | rfl | cases he.symm.trans he'
  · split <;> rename_i he' <;> first | rfl | cases he.symm.trans he'

/-- Boundary deltas are included as the local deterministic terminal tensors. -/
def vertexFactor (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : Boundary ends d bulk) (v : V) (j : LocalIndex ends d v) : ℂ :=
  if h : bulk v = true then tensorEntry x v j
  else if b ⟨v, h⟩ = j then 1 else 0

theorem openAmplitude_eq_vertex_product (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : Boundary ends d bulk) :
    openAmplitude ends d bulk x b =
      ∑ i : (e : E) → Fin (d e), ∏ v, vertexFactor ends d bulk x b v
        (graphAssignment ends d v i) := by
  unfold openAmplitude
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => bulk v = true)]
  have HA : (∏ v : {v : V // bulk v = true}, vertexFactor ends d bulk x b v.val
      (graphAssignment ends d v.val i)) =
      ∏ v : {v : V // bulk v = true}, tensorEntry x v.val (graphAssignment ends d v.val i) := by
    apply Finset.prod_congr rfl
    intro v _
    simp only [vertexFactor, v.property, dite_true]
  have HB : (∏ v : Terminal bulk, vertexFactor ends d bulk x b v.val
      (graphAssignment ends d v.val i)) = boundaryKernel ends d bulk b i := by
    unfold boundaryKernel
    apply Finset.prod_congr rfl
    intro v _
    unfold vertexFactor
    rw [dif_neg v.property]
  rw [HA, HB]
  exact mul_comm _ _

def leftAmplitude (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b : Boundary ends d bulk)
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) : ℂ :=
  ∑ l : AIndex (edgeRegion ends side) (fun e => Fin (d e)),
    ∏ v : {v : V // side v = true}, vertexFactor ends d bulk x b v.val
      (leftLocal ends d side v l c)

def rightAmplitude (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b : Boundary ends d bulk)
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) : ℂ :=
  ∑ r : BIndex (edgeRegion ends side) (fun e => Fin (d e)),
    ∏ v : {v : V // side v = false}, vertexFactor ends d bulk x b v.val
      (rightLocal ends d side v r c)

/-- The actual pure graph amplitude factors through one copy of each crossing
bond index. Each factor is an explicit half-network contraction. -/
theorem openAmplitude_cut_factorization (ends : E → V × V) (d : E → ℕ)
    (bulk side : V → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : Boundary ends d bulk) :
    openAmplitude ends d bulk x b =
      ∑ c : CIndex (edgeRegion ends side) (fun e => Fin (d e)),
        leftAmplitude ends d bulk side x b c * rightAmplitude ends d bulk side x b c := by
  rw [openAmplitude_eq_vertex_product]
  have H := Fintype.sum_equiv (boundaryEquiv (edgeRegion ends side) (fun e => Fin (d e)))
    (fun p => ∏ v, vertexFactor ends d bulk x b v
      (graphAssignment ends d v (assembleABC (edgeRegion ends side) p)))
    (fun i => ∏ v, vertexFactor ends d bulk x b v (graphAssignment ends d v i))
    (fun _ => rfl)
  refine H.symm.trans ?_
  simp only [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2
    ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  unfold leftAmplitude rightAmplitude
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have HP := Fintype.prod_fiberwise side
    (fun v => vertexFactor ends d bulk x b v
      (graphAssignment ends d v (assembleABC (edgeRegion ends side) ((l, r), c))))
  simp only [Fintype.prod_bool] at HP
  refine HP.symm.trans ?_
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rw [leftLocal_assemble]
  · apply Finset.prod_congr rfl
    intro v _
    rw [rightLocal_assemble]

#print axioms edgeRegion_C_iff
#print axioms left_leg_not_B
#print axioms right_leg_not_A
#print axioms leftLocal_assemble
#print axioms rightLocal_assemble
#print axioms openAmplitude_eq_vertex_product
#print axioms openAmplitude_cut_factorization
end
end ReflectedEntropy.CutGramFactorization
