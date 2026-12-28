import CutGramReplica

/-! # Genuine finite local centering expansion of cut Gram matrices -/
namespace ReflectedEntropy.CutGramExpansion
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix CutGramReplica
  CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The elementary local centering expansion uses actual independent
Boolean choices at the bulk vertices. -/
theorem prod_add_expansion {A : Type*} [Fintype A] (f g : A → ℂ) :
    (∏ v, (f v + g v)) = ∑ flags : A → Bool, ∏ v, if flags v = true then g v else f v := by
  calc
    _ = ∏ v, ∑ b : Bool, if b = true then g v else f v  := by simp [add_comm]
    _ = _ := Fintype.prod_sum _

/-- Actual cut matrix contractions are multilinear in the local doubles. -/
theorem cutMatrix_add_expansion (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (A Z : (v : {v : V // bulk v = true}) →
      LocalIndex ends d v.val → LocalIndex ends d v.val → ℂ) :
    cutMatrix ends d bulk cut (fun v i j => A v i j + Z v i j) =
      ∑ flags : {v : V // bulk v = true} → Bool,
        cutMatrix ends d bulk cut (fun v i j => if flags v = true then Z v i j else A v i j) := by
  ext ket bra
  simp only [Matrix.sum_apply]
  change (∑ o, ∑ i, ∑ j, (boundaryKernel ends d bulk (assemble cut ket o) i *
    boundaryKernel ends d bulk (assemble cut bra o) j) *
      ∏ v, (A v (graphAssignment ends d v.val i) (graphAssignment ends d v.val j) +
        Z v (graphAssignment ends d v.val i) (graphAssignment ends d v.val j))) = _
  simp_rw [prod_add_expansion, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext o
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext o
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (by apply Finset.ext; intro flags; simp only [Finset.mem_univ])
  intro flags _
  rfl

/-- Extend actual bulk-vertex choices to a Boolean subset of all graph vertices. -/
def selectedOf (bulk : V → Bool) (flags : {v : V // bulk v = true} → Bool) : V → Bool :=
  fun v => if h : bulk v = true then flags ⟨v, h⟩ else false

theorem selectedOf_sub (bulk : V → Bool) (flags : {v : V // bulk v = true} → Bool) :
    ∀ v, selectedOf bulk flags v = true → bulk v = true := by
  intro v hv
  unfold selectedOf at hv
  split_ifs at hv with h
  · exact h

/-- The actual raw Gaussian cut Gram is the finite sum of all local
centered components, including the deterministic empty component. -/
theorem raw_cutMatrix_eq_sum_components (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    cutMatrix ends d bulk cut (fun v i j => gaussianDouble (x v.val) i j) =
      ∑ flags : {v : V // bulk v = true} → Bool,
        component ends d bulk (selectedOf bulk flags) cut x := by
  have HF : (fun (v : {v : V // bulk v = true}) (i j : LocalIndex ends d v.val) =>
      gaussianDouble (x v.val) i j) =
      (fun v i j => delta i j + centeredDouble (x v.val) i j) := by
    funext v i j
    simp [centeredDouble]
  refine Eq.trans (congrArg (cutMatrix ends d bulk cut) HF) ?_
  have H := cutMatrix_add_expansion ends d bulk cut
    (fun _ i j => delta i j) (fun v i j => centeredDouble (x v.val) i j)
  refine Eq.trans H ?_
  apply Finset.sum_congr (by apply Finset.ext; intro flags; simp only [Finset.mem_univ])
  intro flags _
  unfold component localComponent
  apply congrArg (cutMatrix ends d bulk cut)
  funext v i j
  simp only [selectedOf, v.property, dite_true]

#print axioms prod_add_expansion
#print axioms cutMatrix_add_expansion
#print axioms selectedOf_sub
#print axioms raw_cutMatrix_eq_sum_components
end
end ReflectedEntropy.CutGramExpansion
