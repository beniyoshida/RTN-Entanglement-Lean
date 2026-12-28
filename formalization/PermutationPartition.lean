import PartitionContraction
import SingletonMetric

/-!
# Actual permutation cycle partitions

The partition is Mathlib's `SameCycle.setoid`, including every fixed point as
its own block. Quotient blocks correspond to fixed points plus nontrivial
cycle factors. One swap changes the partition by distance at most one, and
deleting moved letters proves the general Cayley comparison by strong
induction. Combining it with actual partition-rank contraction proves the
complete universal `latticeexcess` inequality from the continuation draft.
-/

namespace ReflectedEntropy.PermutationPartition

open Equiv ReflectedEntropy.PermutationLength ReflectedEntropy.PartitionContraction

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev cyclePartition (σ : Perm α) : Setoid α := Perm.SameCycle.setoid σ

abbrev CycleLabel (σ : Perm α) := {x : α // σ x = x} ⊕ σ.cycleFactorsFinset

noncomputable def cycleLabel (σ : Perm α) (x : α) : CycleLabel σ :=
  if h : σ x = x then Sum.inl ⟨x, h⟩ else
    Sum.inr ⟨σ.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr h)⟩

theorem cycleLabel_eq_iff (σ : Perm α) (x y : α) :
    cycleLabel σ x = cycleLabel σ y ↔ σ.SameCycle x y := by
  by_cases hx : σ x = x <;> by_cases hy : σ y = y
  · simp only [cycleLabel, dif_pos hx, dif_pos hy, Sum.inl.injEq, Subtype.mk.injEq]
    exact ⟨fun h => h.sameCycle σ, fun h => h.eq_of_left hx⟩
  · simp only [cycleLabel, dif_pos hx, dif_neg hy, Sum.inl_ne_inr, false_iff]
    intro h
    exact hy (h.apply_eq_self_iff.mp hx)
  · simp only [cycleLabel, dif_neg hx, dif_pos hy, Sum.inr_ne_inl, false_iff]
    intro h
    exact hx (h.apply_eq_self_iff.mpr hy)
  · simp only [cycleLabel, dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq]
    exact (Perm.sameCycle_iff_cycleOf_eq_of_mem_support
      (Perm.mem_support.mpr hx) (Perm.mem_support.mpr hy)).symm

noncomputable def quotientCycleLabel (σ : Perm α) : Quotient (cyclePartition σ) → CycleLabel σ :=
  Quotient.lift (cycleLabel σ) (fun x y h => (cycleLabel_eq_iff σ x y).mpr h)

theorem quotientCycleLabel_injective (σ : Perm α) :
    Function.Injective (quotientCycleLabel σ) := by
  intro p q
  induction p using Quotient.inductionOn with | h x =>
    induction q using Quotient.inductionOn with | h y =>
      intro h
      exact Quotient.sound ((cycleLabel_eq_iff σ x y).mp h)

theorem quotientCycleLabel_surjective (σ : Perm α) :
    Function.Surjective (quotientCycleLabel σ) := by
  intro label
  cases label with
  | inl x =>
    refine ⟨Quotient.mk (cyclePartition σ) x.val, ?_⟩
    simp only [quotientCycleLabel, Quotient.lift_mk, cycleLabel, dif_pos x.prop]
  | inr c =>
    obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    have hσx : σ x ≠ x := Perm.mem_support.mp (Perm.mem_cycleFactorsFinset_support_le c.prop hx)
    refine ⟨Quotient.mk (cyclePartition σ) x, ?_⟩
    simp only [quotientCycleLabel, Quotient.lift_mk, cycleLabel, dif_neg hσx, Sum.inr.injEq]
    apply Subtype.ext
    exact (Perm.cycle_is_cycleOf hx c.prop).symm

noncomputable def cycleQuotientEquiv (σ : Perm α) :
    Quotient (cyclePartition σ) ≃ CycleLabel σ :=
  Equiv.ofBijective (quotientCycleLabel σ)
    ⟨quotientCycleLabel_injective σ, quotientCycleLabel_surjective σ⟩

/-- Fixed points are retained in the actual quotient cycle count. -/
theorem cyclePartition_card (σ : Perm α) :
    Nat.card (Quotient (cyclePartition σ)) = fullCycleCount σ := by
  rw [Nat.card_congr (cycleQuotientEquiv σ), fullCycleCount_eq_fixedPoints_add]
  simp only [CycleLabel, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe]
  rfl

/-- The actual partition rank equals the numerical Cayley length. -/
theorem cyclePartition_rank (σ : Perm α) :
    partitionRank (cyclePartition σ) = (cayleyLength σ : ℝ) := by
  have H := cayleyLength_add_fullCycleCount σ
  have H' : (cayleyLength σ : ℝ) + (fullCycleCount σ : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast H
  simp only [partitionRank, partitionBlockCount_eq_card, cyclePartition_card]
  linarith

omit [DecidableEq α] in
/-- A cycle partition is the equivalence closure of the permutation edges. -/
theorem cyclePartition_le_iff (σ : Perm α) (p : Setoid α) :
    cyclePartition σ ≤ p ↔ ∀ x, p x (σ x) := by
  constructor
  · intro h x
    exact h ⟨1, by simp⟩
  · intro h x y hxy
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    have Hn : ∀ n : ℕ, p x ((σ ^ n) x) := by
      intro k
      induction k with
      | zero => exact p.refl x
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        exact p.trans ih (h _)
    exact Hn n

omit [DecidableEq α] in
theorem cyclePartition_mul_le (σ τ : Perm α) :
    cyclePartition (σ * τ) ≤ cyclePartition σ ⊔ cyclePartition τ := by
  apply (cyclePartition_le_iff _ _).mpr
  intro x
  have hl : cyclePartition σ ≤ cyclePartition σ ⊔ cyclePartition τ := le_sup_left
  have hr : cyclePartition τ ≤ cyclePartition σ ⊔ cyclePartition τ := le_sup_right
  have hτ : (cyclePartition σ ⊔ cyclePartition τ) x (τ x) :=
    hr ((cyclePartition_le_iff τ (cyclePartition τ)).mp le_rfl x)
  have hσ : (cyclePartition σ ⊔ cyclePartition τ) (τ x) (σ (τ x)) :=
    hl ((cyclePartition_le_iff σ (cyclePartition σ)).mp le_rfl (τ x))
  exact (cyclePartition σ ⊔ cyclePartition τ).trans hτ hσ

omit [Fintype α] [DecidableEq α] in
theorem cyclePartition_inv (σ : Perm α) : cyclePartition σ⁻¹ = cyclePartition σ := by
  apply Setoid.ext
  intro x y
  exact Perm.sameCycle_inv

omit [DecidableEq α] in
theorem cyclePartition_mul_join (σ τ : Perm α) :
    cyclePartition (σ * τ) ⊔ cyclePartition τ = cyclePartition σ ⊔ cyclePartition τ := by
  apply le_antisymm
  · exact sup_le (cyclePartition_mul_le σ τ) le_sup_right
  · apply sup_le _ le_sup_right
    have H := cyclePartition_mul_le (σ * τ) τ⁻¹
    simpa only [mul_assoc, mul_inv_cancel, mul_one, cyclePartition_inv] using H

omit [DecidableEq α] in
theorem partitionDistance_triangle (p q r : Setoid α) :
    partitionDistance p r ≤ partitionDistance p q + partitionDistance q r := by
  have hpr : partitionRank (p ⊔ r) ≤ partitionRank ((p ⊔ q) ⊔ (q ⊔ r)) :=
    partitionRank_monotone (sup_le
      (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have hq : partitionRank q ≤ partitionRank ((p ⊔ q) ⊓ (q ⊔ r)) :=
    partitionRank_monotone (le_inf le_sup_right le_sup_left)
  have hs := partitionRank_submodular (p ⊔ q) (q ⊔ r)
  rw [← rankDistance_eq_partitionDistance, ← rankDistance_eq_partitionDistance,
    ← rankDistance_eq_partitionDistance]
  unfold rankDistance
  linarith

theorem sign_eq_neg_one_pow_length (σ : Perm α) :
    Perm.sign σ = (-1 : ℤˣ) ^ cayleyLength σ := by
  have hc := cycle_count_le_support σ
  have H : σ.support.card + σ.cycleFactorsFinset.card =
      cayleyLength σ + 2 * σ.cycleFactorsFinset.card := by unfold cayleyLength; omega
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, cycleType_card, H,
    pow_add, pow_mul]
  norm_num

theorem swap_mul_length_ne (σ : Perm α) (a b : α) (hab : a ≠ b) :
    cayleyLength (swap a b * σ) ≠ cayleyLength σ := by
  intro heq
  have H : Perm.sign (swap a b * σ) = Perm.sign σ := by
    rw [sign_eq_neg_one_pow_length, heq, sign_eq_neg_one_pow_length]
  rw [map_mul, Perm.sign_swap hab] at H
  have Hmul : (-1 : ℤˣ) * Perm.sign σ = 1 * Perm.sign σ := by simpa only [one_mul] using H
  have H' : (-1 : ℤˣ) = 1 := mul_right_cancel Hmul
  norm_num at H'

theorem partitionRank_nonneg (p : Setoid α) : 0 ≤ partitionRank p := by
  have hbot : cyclePartition (1 : Perm α) ≤ p := by
    intro x y hxy
    have heq : x = y := Perm.sameCycle_one.mp hxy
    subst y
    exact p.refl x
  have H := partitionRank_monotone hbot
  simpa only [cyclePartition_rank, cayleyLength_one, Nat.cast_zero] using H

theorem partition_join_rank_le_sum (p q : Setoid α) :
    partitionRank (p ⊔ q) ≤ partitionRank p + partitionRank q := by
  have H := partitionRank_submodular p q
  have Hz := partitionRank_nonneg (p ⊓ q)
  linarith

/-- One transposition changes the cycle partition by distance at most one.
The parity of permutation length rules out a spurious distance-two case. -/
theorem cyclePartition_swap_mul_distance (σ : Perm α) (a b : α) (hab : a ≠ b) :
    partitionDistance (cyclePartition (swap a b * σ)) (cyclePartition σ) ≤ 1 := by
  have hswap : cayleyLength (swap a b) = 1 := cayleyLength_of_isSwap _ ⟨a, b, hab, rfl⟩
  have H₁ := partition_join_rank_le_sum (cyclePartition (swap a b)) (cyclePartition σ)
  rw [← cyclePartition_mul_join, cyclePartition_rank, cyclePartition_rank, hswap] at H₁
  have H₂ := partition_join_rank_le_sum (cyclePartition (swap a b))
    (cyclePartition (swap a b * σ))
  rw [← cyclePartition_mul_join] at H₂
  simp only [← mul_assoc, swap_mul_self, one_mul] at H₂
  rw [sup_comm (cyclePartition σ) (cyclePartition (swap a b * σ)),
    cyclePartition_rank, hswap, cyclePartition_rank] at H₂
  have hne := swap_mul_length_ne σ a b hab
  rw [← rankDistance_eq_partitionDistance]
  unfold rankDistance
  rw [cyclePartition_rank, cyclePartition_rank]
  by_cases hle : cayleyLength σ ≤ cayleyLength (swap a b * σ)
  · have hn : cayleyLength σ + 1 ≤ cayleyLength (swap a b * σ) := by omega
    have hn' : (cayleyLength σ : ℝ) + 1 ≤ (cayleyLength (swap a b * σ) : ℝ) := by exact_mod_cast hn
    norm_num at H₁ H₂
    linarith
  · have hn : cayleyLength (swap a b * σ) + 1 ≤ cayleyLength σ := by omega
    have hn' : (cayleyLength (swap a b * σ) : ℝ) + 1 ≤ (cayleyLength σ : ℝ) := by exact_mod_cast hn
    norm_num at H₁ H₂
    linarith

omit [Fintype α] [DecidableEq α] in
theorem partitionDistance_self (p : Setoid α) : partitionDistance p p = 0 := by
  simp only [partitionDistance, sup_idem]
  ring

/-- Applying any permutation changes the cycle partition by no more than its
numerical Cayley length. Induction deletes one moved letter at each step. -/
theorem cyclePartition_mul_distance (δ τ : Perm α) :
    partitionDistance (cyclePartition (δ * τ)) (cyclePartition τ) ≤ (cayleyLength δ : ℝ) := by
  classical
  generalize hk : cayleyLength δ = k
  induction k using Nat.strong_induction_on generalizing δ τ with
  | h k ih =>
    by_cases hδ : δ = 1
    · subst δ
      simp only [one_mul, partitionDistance_self]
      exact_mod_cast Nat.zero_le k
    have hmoved : ∃ a, δ a ≠ a := by
      by_contra hnone
      apply hδ
      ext a
      by_contra ha
      exact hnone ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hmoved
    let δ' := ReflectedEntropy.SingletonMetric.deleteLetter δ a
    have hlen : cayleyLength δ' + 1 = cayleyLength δ :=
      ReflectedEntropy.SingletonMetric.deleteLetter_length_add_one δ a ha
    have hlt : cayleyLength δ' < k := by omega
    have Hih := ih (cayleyLength δ') hlt δ' τ rfl
    have Hswap := cyclePartition_swap_mul_distance (δ' * τ) a (δ a) ha.symm
    have heq : swap a (δ a) * (δ' * τ) = δ * τ := by
      dsimp [δ', ReflectedEntropy.SingletonMetric.deleteLetter]
      simp only [← mul_assoc, swap_mul_self, one_mul]
    rw [heq] at Hswap
    have Htri := partitionDistance_triangle (cyclePartition (δ * τ))
      (cyclePartition (δ' * τ)) (cyclePartition τ)
    have hlen' : (cayleyLength δ' : ℝ) + 1 = (k : ℝ) := by
      rw [hk] at hlen
      exact_mod_cast hlen
    linarith

/-- Actual permutation cycle partitions are 1-Lipschitz for Cayley distance. -/
theorem cyclePartition_distance_le_cayley (σ τ : Perm α) :
    partitionDistance (cyclePartition σ) (cyclePartition τ) ≤
      (cayleyLength (σ * τ⁻¹) : ℝ) := by
  have H := cyclePartition_mul_distance (σ * τ⁻¹) τ
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using H

/-- The full refined `latticeexcess` inequality from the continuation draft,
with an arbitrary fixed partition X and actual permutation cycle partitions. -/
theorem cayley_distance_ge_partition_contraction (σ τ : Perm α) (x : Setoid α) :
    partitionDistance (cyclePartition σ ⊔ x) (cyclePartition τ ⊔ x) +
      |partitionDefect x (cyclePartition σ) - partitionDefect x (cyclePartition τ)| ≤
        (cayleyLength (σ * τ⁻¹) : ℝ) := by
  exact (partition_distance_contraction_with_defect x (cyclePartition σ) (cyclePartition τ)).trans
    (cyclePartition_distance_le_cayley σ τ)
end ReflectedEntropy.PermutationPartition

#print axioms ReflectedEntropy.PermutationPartition.cycleLabel_eq_iff
#print axioms ReflectedEntropy.PermutationPartition.quotientCycleLabel_injective
#print axioms ReflectedEntropy.PermutationPartition.quotientCycleLabel_surjective
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_card
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_rank
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_le_iff
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_mul_le
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_inv
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_mul_join
#print axioms ReflectedEntropy.PermutationPartition.partitionDistance_triangle
#print axioms ReflectedEntropy.PermutationPartition.sign_eq_neg_one_pow_length
#print axioms ReflectedEntropy.PermutationPartition.swap_mul_length_ne
#print axioms ReflectedEntropy.PermutationPartition.partitionRank_nonneg
#print axioms ReflectedEntropy.PermutationPartition.partition_join_rank_le_sum
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_swap_mul_distance
#print axioms ReflectedEntropy.PermutationPartition.partitionDistance_self
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_mul_distance
#print axioms ReflectedEntropy.PermutationPartition.cyclePartition_distance_le_cayley
#print axioms ReflectedEntropy.PermutationPartition.cayley_distance_ge_partition_contraction
