import UnequalBoundary

/-! # Blockwise surviving permutations force active quotient cost

If a permutation fails to preserve every individual factor block, each block
has a genuine companion in the quotient by its cycles and the original blocks.
This is the local combinatorial bridge from block-centering cancellation to
the active perimeter estimate.
-/

namespace ReflectedEntropy.BlockSurvival
noncomputable section
open Equiv BlockQuotient UnequalBoundary PermutationPartition BoundaryPermutations

theorem no_singleton_of_block_escape {α : Type*} [Fintype α]
    (blocks : Setoid α) (σ : Perm α)
    (hescape : ∀ x, ∃ y, blocks x y ∧ ¬ blocks x (σ y)) :
    NoSingletonBlockFiber blocks (cyclePartition σ ⊔ blocks) le_sup_right := by
  intro a
  induction a using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y, hxy, hescape⟩ := hescape x
    refine ⟨Quotient.mk blocks (σ y), ?_, ?_⟩
    · intro h
      exact hescape (blocks.symm (Quotient.exact h))
    · apply Quotient.sound
      have hedge : (cyclePartition σ ⊔ blocks) y (σ y) :=
        (show cyclePartition σ ≤ cyclePartition σ ⊔ blocks from le_sup_left)
          ((cyclePartition_le_iff _ _).mp le_rfl y)
      exact (cyclePartition σ ⊔ blocks).trans ((cyclePartition σ ⊔ blocks).symm hedge)
        ((show blocks ≤ cyclePartition σ ⊔ blocks from le_sup_right) (blocks.symm hxy))

theorem no_singleton_of_each_block_not_preserved {D : Type*} [Fintype D]
    (k : D → ℕ) (σ : Perm (Label k))
    (hno : ∀ d, ¬ ∀ j : Fin (k d + 1), (σ ⟨d, j⟩).1 = d) :
    NoSingletonBlockFiber (blocks k) (cyclePartition σ ⊔ blocks k) le_sup_right := by
  classical
  apply no_singleton_of_block_escape
  intro x
  obtain ⟨j, hj⟩ := Classical.not_forall.mp (hno x.1)
  exact ⟨⟨x.1, j⟩, rfl, fun h => hj h.symm⟩

theorem sewn_each_block_not_preserved {D : Type*} [Fintype D]
    (k : D → ℕ) (σ : Perm D) (hσ : ∀ d, σ d ≠ d) :
    ∀ d, ¬ ∀ j : Fin (k d + 1), (sewn k σ ⟨d, j⟩).1 = d := by
  intro d h
  have hd := h (Fin.last (k d))
  change (sewn k σ (last k d)).1 = d at hd
  rw [sewn_last] at hd
  exact hσ d hd

theorem gA_derangement (ell : ℕ) : ∀ x, gA ell x ≠ x := by
  intro x hx
  have h := congrArg (gamma ell) hx
  simp only [gA, Perm.mul_apply, Perm.apply_inv_self] at h
  exact gB_derangement ell (gamma ell x) h

theorem sewn_gA_no_singleton {ell : ℕ} (k : Replica ell → ℕ) :
    NoSingletonBlockFiber (blocks k) (cyclePartition (sewn k (gA ell)) ⊔ blocks k) le_sup_right :=
  no_singleton_of_each_block_not_preserved k _
    (sewn_each_block_not_preserved k _ (gA_derangement ell))

theorem sewn_gB_no_singleton {ell : ℕ} (k : Replica ell → ℕ) :
    NoSingletonBlockFiber (blocks k) (cyclePartition (sewn k (gB ell)) ⊔ blocks k) le_sup_right :=
  no_singleton_of_each_block_not_preserved k _
    (sewn_each_block_not_preserved k _ (gB_derangement ell))

#print axioms no_singleton_of_block_escape
#print axioms no_singleton_of_each_block_not_preserved
#print axioms sewn_each_block_not_preserved
#print axioms gA_derangement
#print axioms sewn_gA_no_singleton
#print axioms sewn_gB_no_singleton

end
end ReflectedEntropy.BlockSurvival
