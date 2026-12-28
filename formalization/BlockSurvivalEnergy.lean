import UnequalNetworkEnergy
import BlockSurvival

/-! # Network energy from the concrete block-survival conditions

This applies the unequal-block network estimate using permutation conditions
directly produced by block centering. Boundary survival is proved from the
actual sewn matchings, so no centering assumption is imposed on terminals.
-/

namespace ReflectedEntropy.BlockSurvivalEnergy
noncomputable section
open Equiv PathFlowBound FlowExistence FlowDecomposition QuotientCut BlockQuotient
open UnequalBoundary UnequalNetworkEnergy BlockSurvival BoundaryPermutations
open scoped BigOperators

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem network_energy_of_block_survival {ell : ℕ} (hell : 0 < ell)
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
    (hactive : ∀ v ∈ U, v ∉ A → v ∉ B → ∀ d,
      ¬ ∀ j : Fin (k d + 1), (label v ⟨d, j⟩).1 = d)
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
  apply actual_unequal_block_network_energy hell k ends capacity hcapacity label
    A B C W U D hAB hABC ha hb hc hAU hBU hUW hCW hminW hA hB hC
    (hinactive := hinactive) (hAD := hAD) (hBD := hBD) (hminD := hminD)
  intro v hv
  by_cases hvA : v ∈ A
  · rw [hA v hvA]
    exact sewn_gA_no_singleton k
  · by_cases hvB : v ∈ B
    · rw [hB v hvB]
      exact sewn_gB_no_singleton k
    · exact no_singleton_of_each_block_not_preserved k (label v) (hactive v hv hvA hvB)

#print axioms network_energy_of_block_survival

end
end ReflectedEntropy.BlockSurvivalEnergy
