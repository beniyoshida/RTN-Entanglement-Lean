import UnequalBoundary
import ReplicaPartition

/-! # Specialized unequal-block replica network energy

The block lengths and both sewn boundary permutations are actual constructions.
No boundary rank, quotient distance, flow, or charging inequality is assumed.
The local surviving-permutation conditions are stated as no singleton quotient
fiber at active vertices and block preservation at inactive vertices.
-/

namespace ReflectedEntropy.UnequalNetworkEnergy
noncomputable section
open Equiv PathFlowBound FlowExistence FlowDecomposition QuotientCut BlockQuotient
open UnequalBoundary ReplicaPartition PermutationPartition PartitionContraction BoundaryPermutations
open scoped BigOperators

theorem replica_blocks_card {ell : ℕ} (k : Replica ell → ℕ) :
    Nat.card (Quotient (blocks k)) = 2 * ell := by
  rw [blocks_card]
  simp only [Replica, Fintype.card_sum, Fintype.card_fin]
  omega

theorem replica_label_card {ell : ℕ} (k : Replica ell → ℕ) :
    Fintype.card (Label k) = ∑ d, (k d + 1) := by
  simp only [Label, Fintype.card_sigma, Fintype.card_fin]

theorem replica_blocks_rank {ell : ℕ} (k : Replica ell → ℕ) :
    partitionRank (blocks k) = ((∑ d, (k d + 1) : ℕ) : ℝ) - 2 * ell := by
  exact block_rank_eq (blocks k) _ ell (replica_label_card k) (replica_blocks_card k)

theorem sewn_boundary_distance {ell : ℕ} (hell : 0 < ell) (k : Replica ell → ℕ) :
    partitionDistance (cyclePartition (sewn k (gA ell))) (cyclePartition (sewn k (gB ell))) =
      2 * ((ell : ℝ) - 1) := by
  rw [sewn_partitionDistance]
  exact boundary_partitionDistance_real ell hell

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The complete three-charge estimate for actual unequal sewn replica boundaries.
Only the local Wick-survival conditions and genuine minimum-cut choices remain
as graph hypotheses. -/
theorem actual_unequal_block_network_energy {ell : ℕ} (hell : 0 < ell)
    (k : Replica ell → ℕ)
    (ends : E → V × V) (capacity : E → ℝ) (hcapacity : ∀ e, 0 ≤ capacity e)
    (label : V → Perm (Label k))
    (A B C W U D : Finset V) (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hUW : U ⊆ W) (hCW : Disjoint C W)
    (hminW : ∀ Z : Finset V, A ∪ B ⊆ Z → Disjoint C Z →
      cutCapacity ends capacity W ≤ cutCapacity ends capacity Z)
    (hA : ∀ v ∈ A, label v = sewn k (gA ell))
    (hB : ∀ v ∈ B, label v = sewn k (gB ell))
    (hC : ∀ v ∈ C, label v = 1)
    (hactive : ∀ v ∈ U, NoSingletonBlockFiber (blocks k)
      (cyclePartition (label v) ⊔ blocks k) le_sup_right)
    (hinactive : ∀ v ∈ W, v ∉ U → ∀ x, (label v x).1 = x.1)
    (hAD : A ⊆ D) (hBD : Disjoint B D)
    (hminD : ∀ Z : Finset V, A ⊆ Z → Disjoint B Z →
      cutCapacity ends (internalCapacity ends capacity U) D ≤
        cutCapacity ends (internalCapacity ends capacity U) Z) :
    (((∑ d, (k d + 1) : ℕ) : ℝ) - 2 * ell) * cutCapacity ends capacity W +
      ell * cutCapacity ends capacity U +
      (2 * ((ell : ℝ) - 1)) * cutCapacity ends (internalCapacity ends capacity U) D ≤
      ∑ e, capacity e * (PermutationLength.cayleyDistance
        (label (ends e).1) (label (ends e).2) : ℝ) := by
  apply unequal_block_network_energy_ge_replica_charges ends capacity hcapacity
    (blocks k) label A B C W U D hAB hABC ha hb hc hAU hBU hUW hCW hminW
    (hC := hC) (ell := ell) (M := ∑ d, (k d + 1))
    (qA := cyclePartition (sewn k (gA ell))) (qB := cyclePartition (sewn k (gB ell)))
    (hAD := hAD) (hBD := hBD) (hminD := hminD)
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rw [hA v hv]
      exact blocks_le_sewn k (gA ell)
    · rw [hB v hv]
      exact blocks_le_sewn k (gB ell)
  · exact replica_blocks_rank k
  · intro v hv
    exact active_join_distance_ge_ell (blocks k) (label v) ell (replica_blocks_card k) (hactive v hv)
  · intro v hw hu
    apply inactive_join_eq_blocks
    intro x
    exact (hinactive v hw hu x).symm
  · exact sewn_boundary_distance hell k
  · intro v hv
    rw [hA v hv, sewn_join_blocks]
  · intro v hv
    rw [hB v hv, sewn_join_blocks]

#print axioms replica_blocks_card
#print axioms replica_label_card
#print axioms replica_blocks_rank
#print axioms sewn_boundary_distance
#print axioms actual_unequal_block_network_energy

end
end ReflectedEntropy.UnequalNetworkEnergy
