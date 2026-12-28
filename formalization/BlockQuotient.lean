import QuotientCut
import BoundaryPermutations

/-! # Actual block-quotient facts

Coarsening a finite block partition with no singleton quotient fiber costs at
least half the number of blocks. Inactive block-preserving permutations have
trivial quotient partition. These facts do not depend on block cardinalities.
-/

namespace ReflectedEntropy.BlockQuotient
noncomputable section
open PartitionContraction PermutationPartition
open scoped BigOperators

/-- A surjection whose every fiber has a companion uses at least two inputs per output. -/
theorem twice_card_le_of_no_singleton {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Surjective f)
    (hpair : ∀ a, ∃ b, b ≠ a ∧ f b = f a) : 2 * Fintype.card B ≤ Fintype.card A := by
  classical
  apply Finset.mul_card_image_le_card_of_maps_to (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) 2
  intro y _
  obtain ⟨a, rfl⟩ := hf y
  obtain ⟨b, hba, hfb⟩ := hpair a
  have hsub : ({a, b} : Finset A) ⊆ Finset.univ.filter (fun x => f x = f a) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hfb]
  simpa only [Finset.card_pair (Ne.symm hba)] using Finset.card_le_card hsub

/-- Every coarser class has an actual representative block. -/
theorem map_of_le_surjective {α : Type*} (blocks q : Setoid α) (h : blocks ≤ q) :
    Function.Surjective (Setoid.map_of_le h) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ a => exact ⟨Quotient.mk _ a, rfl⟩

/-- No singleton among the quotient's original block classes. -/
def NoSingletonBlockFiber {α : Type*} (blocks q : Setoid α) (h : blocks ≤ q) : Prop :=
  ∀ a : Quotient blocks, ∃ b : Quotient blocks, b ≠ a ∧ Setoid.map_of_le h b = Setoid.map_of_le h a

theorem coarsening_distance_ge_half_blocks {α : Type*} [Fintype α]
    (blocks q : Setoid α) (h : blocks ≤ q) (hno : NoSingletonBlockFiber blocks q h) :
    (Nat.card (Quotient blocks) : ℝ) / 2 ≤ partitionDistance q blocks := by
  classical
  letI : Fintype (Quotient blocks) := Fintype.ofFinite _
  letI : Fintype (Quotient q) := Fintype.ofFinite _
  have hcard := twice_card_le_of_no_singleton (Setoid.map_of_le h) (map_of_le_surjective blocks q h) hno
  have hreal : 2 * (Nat.card (Quotient q) : ℝ) ≤ (Nat.card (Quotient blocks) : ℝ) := by
    simpa only [Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hcard
  unfold partitionDistance
  rw [sup_eq_left.mpr h]
  linarith

/-- The active quotient cost used for `2*ell` unequal blocks. -/
theorem active_join_distance_ge_ell {α : Type*} [Fintype α]
    (blocks : Setoid α) (σ : Equiv.Perm α) (ell : ℕ)
    (hblocks : Nat.card (Quotient blocks) = 2 * ell)
    (hno : NoSingletonBlockFiber blocks (cyclePartition σ ⊔ blocks) le_sup_right) :
    (ell : ℝ) ≤ partitionDistance (cyclePartition σ ⊔ blocks) blocks := by
  have h := coarsening_distance_ge_half_blocks blocks (cyclePartition σ ⊔ blocks) le_sup_right hno
  rw [hblocks, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

/-- Preserving each block pointwise as a set gives the inactive quotient partition. -/
theorem inactive_join_eq_blocks {α : Type*} [Fintype α]
    (blocks : Setoid α) (σ : Equiv.Perm α) (hpres : ∀ x, blocks x (σ x)) :
    cyclePartition σ ⊔ blocks = blocks := by
  exact sup_eq_right.mpr ((cyclePartition_le_iff σ blocks).mpr hpres)

/-- Exact baseline rank from the actual label and block counts. -/
theorem block_rank_eq {α : Type*} [Fintype α] (blocks : Setoid α) (M ell : ℕ)
    (hlabels : Fintype.card α = M) (hblocks : Nat.card (Quotient blocks) = 2 * ell) :
    partitionRank blocks = (M : ℝ) - 2 * ell := by
  simp only [partitionRank, partitionBlockCount_eq_card, hlabels, hblocks, Nat.cast_mul, Nat.cast_ofNat]

#print axioms twice_card_le_of_no_singleton
#print axioms map_of_le_surjective
#print axioms coarsening_distance_ge_half_blocks
#print axioms active_join_distance_ge_ell
#print axioms inactive_join_eq_blocks
#print axioms block_rank_eq

end
end ReflectedEntropy.BlockQuotient
