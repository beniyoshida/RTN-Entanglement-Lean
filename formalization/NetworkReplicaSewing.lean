import NetworkReplicaGraph

/-! # Exact matrix-to-graph replica sewing

The boundary matrices below are actual finite bond contractions. Their
replicated entry products are expanded and their boundary indices summed,
yielding the graph observable used by the Gaussian Wick dictionary.
-/
namespace ReflectedEntropy.NetworkReplicaSewing
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {V E α : Type*} [Fintype V] [Fintype E] [Fintype α]

/-- The genuine terminal-sewn matrix replica, allowing different local
matrices in the individual factors. -/
def matrixReplica (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (F : α → (v : {v : V // active v = true}) → LocalIndex ends d v.val →
      LocalIndex ends d v.val → ℂ) (τ : V → Perm α) : ℂ :=
  ∑ b : α → Boundary ends d active, ∏ r,
    openDouble ends d active (F r) (b r) (fun v => b ((τ v.val)⁻¹ r) v)

/-- The actual finite bond-index expression after terminal sewing. -/
def graphReplica (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (F : α → (v : {v : V // active v = true}) → LocalIndex ends d v.val →
      LocalIndex ends d v.val → ℂ) (τ : V → Perm α) : ℂ :=
  ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
    (∏ v : Terminal active, ∏ r,
      if graphAssignment ends d v.val (j (τ v.val r)) =
        graphAssignment ends d v.val (i r) then (1 : ℂ) else 0) *
    ∏ v : {v : V // active v = true}, ∏ r,
      F r v (graphAssignment ends d v.val (i r)) (graphAssignment ends d v.val (j r))

/-- Expanding actual matrix entries gives independent ket and bra bond indices. -/
theorem replica_entry_expansion (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (F : α → (v : {v : V // active v = true}) → LocalIndex ends d v.val →
      LocalIndex ends d v.val → ℂ) (ket bra : α → Boundary ends d active) :
    (∏ r, openDouble ends d active (F r) (ket r) (bra r)) =
      ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
        ((∏ r, boundaryKernel ends d active (ket r) (i r)) *
          ∏ r, boundaryKernel ends d active (bra r) (j r)) *
        ∏ v : {v : V // active v = true}, ∏ r,
          F r v (graphAssignment ends d v.val (i r)) (graphAssignment ends d v.val (j r)) := by
  unfold openDouble
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.prod_mul_distrib]
  rw [Finset.prod_comm]

/-- Terminal sewing of actual network matrices equals their genuine graph
replica contraction. There is no assumed matrix/graph identification. -/
theorem matrixReplica_eq_graphReplica (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (F : α → (v : {v : V // active v = true}) → LocalIndex ends d v.val →
      LocalIndex ends d v.val → ℂ) (τ : V → Perm α) :
    matrixReplica ends d active F τ = graphReplica ends d active F τ := by
  unfold matrixReplica graphReplica
  simp_rw [replica_entry_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  rw [boundary_sewing]

/-- Split the actual vertex product into bulk and terminal factors. -/
theorem vertex_split (active : V → Bool) (A B : V → ℂ) :
    (∏ v, if active v = true then A v else B v) =
      (∏ v : {v : V // active v = true}, A v.val) *
      ∏ v : Terminal active, B v.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => active v = true)]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    rw [if_pos v.property]
  · apply Finset.prod_congr rfl
    intro v _
    rw [if_neg v.property]

/-- For raw Gaussian local doubles the sewn actual matrix contraction is
exactly the boundary replica observable of the graph Wick theorem. -/
theorem raw_matrixReplica_eq_boundaryObservable (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    matrixReplica ends d active (fun _ v i j => tensorEntry x v.val i * star (tensorEntry x v.val j)) τ =
      boundaryReplicaObservable ends d active τ x := by
  rw [matrixReplica_eq_graphReplica]
  unfold graphReplica boundaryReplicaObservable
  apply Finset.sum_congr (by ext; simp)
  intro i _
  apply Finset.sum_congr (by ext; simp)
  intro j _
  unfold boundaryReplicaIntegrand
  have H := vertex_split active
    (fun v => (∏ r, tensorEntry x v (graphAssignment ends d v (i r))) *
      ∏ r, star (tensorEntry x v (graphAssignment ends d v (j r))))
    (fun v => ∏ r, if graphAssignment ends d v (j (τ v r)) =
      graphAssignment ends d v (i r) then (1 : ℂ) else 0)
  have HE : (∏ v, match active v with
      | true => (∏ r, tensorEntry x v (graphAssignment ends d v (i r))) *
          ∏ r, star (tensorEntry x v (graphAssignment ends d v (j r)))
      | false => ∏ r, if graphAssignment ends d v (j (τ v r)) =
          graphAssignment ends d v (i r) then (1 : ℂ) else 0) =
      (∏ v : {v : V // active v = true},
        (∏ r, tensorEntry x v.val (graphAssignment ends d v.val (i r))) *
          ∏ r, star (tensorEntry x v.val (graphAssignment ends d v.val (j r)))) *
      ∏ v : Terminal active, ∏ r, if graphAssignment ends d v.val (j (τ v.val r)) =
        graphAssignment ends d v.val (i r) then (1 : ℂ) else 0 := by
    convert H using 1
    apply Finset.prod_congr rfl
    intro v _
    cases active v <;> rfl
  convert HE.symm using 1
  · simp only [Finset.prod_mul_distrib]
    exact mul_comm _ _
  · apply Finset.prod_congr rfl
    intro v _
    cases hv : active v
    · apply Finset.prod_congr rfl
      intro r _
      split_ifs <;> rfl
    · rfl

#print axioms replica_entry_expansion
#print axioms matrixReplica_eq_graphReplica
#print axioms vertex_split
#print axioms raw_matrixReplica_eq_boundaryObservable
end
end ReflectedEntropy.NetworkReplicaSewing
