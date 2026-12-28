import BlockQuotient
import SetoidPullback

/-! # Actual sewn permutations with unequal positive block lengths

Each block has `k d + 1` letters. The first-point lift permutes the first letter
of each block, regardless of its length; composing with the within-block
rotation sews whole blocks into cycles. Its actual cycle partition is the
pullback of the sewing permutation's cycle partition on block indices.
-/

namespace ReflectedEntropy.UnequalBoundary
noncomputable section
open Equiv PartitionContraction PermutationPartition BoundaryPermutations
open scoped BigOperators

variable {D : Type*} [Fintype D] (k : D → ℕ)

abbrev Label := (d : D) × Fin (k d + 1)

def first (d : D) : Label k := ⟨d, 0⟩

def last (d : D) : Label k := ⟨d, Fin.last (k d)⟩

def blocks : Setoid (Label k) := Setoid.ker Sigma.fst

def blockRotation : Perm (Label k) := sigmaCongrRight (fun d => finRotate (k d + 1))

def firstLift (σ : Perm D) : Perm (Label k) where
  toFun x := if x.2 = 0 then first k (σ x.1) else x
  invFun x := if x.2 = 0 then first k (σ⁻¹ x.1) else x
  left_inv x := by
    rcases x with ⟨d, j⟩
    by_cases hj : j = 0
    · subst j
      change first k (σ⁻¹ (σ d)) = first k d
      rw [Perm.inv_apply_self]
    · exact (congrArg (fun x : Label k => if x.2 = 0 then first k (σ⁻¹ x.1) else x)
        (if_neg hj)).trans (if_neg hj)
  right_inv x := by
    rcases x with ⟨d, j⟩
    by_cases hj : j = 0
    · subst j
      change first k (σ (σ⁻¹ d)) = first k d
      rw [Perm.apply_inv_self]
    · exact (congrArg (fun x : Label k => if x.2 = 0 then first k (σ x.1) else x)
        (if_neg hj)).trans (if_neg hj)

def sewn (σ : Perm D) : Perm (Label k) := firstLift k σ * blockRotation k

omit [Fintype D] in
theorem firstLift_first (σ : Perm D) (d : D) :
    firstLift k σ (first k d) = first k (σ d) := by
  simp [firstLift, first]

omit [Fintype D] in
theorem firstLift_one : firstLift k (1 : Perm D) = 1 := by
  apply Equiv.ext
  intro x
  rcases x with ⟨d, j⟩
  by_cases hj : j = 0
  · subst j; simp [firstLift, first]
  · simp [firstLift, hj]

omit [Fintype D] in
theorem sewn_step (σ : Perm D) (d : D) (j : Fin (k d)) :
    sewn k σ ⟨d, j.castSucc⟩ = ⟨d, j.succ⟩ := by
  have hr : finRotate (k d + 1) j.castSucc = j.succ := by
    exact finRotate_of_lt j.isLt
  simp only [sewn, Perm.mul_apply, blockRotation, sigmaCongrRight_apply, hr]
  change (if j.succ = 0 then first k (σ d) else ⟨d, j.succ⟩) = _
  rw [if_neg (Fin.succ_ne_zero j)]

omit [Fintype D] in
theorem sewn_last (σ : Perm D) (d : D) :
    sewn k σ (last k d) = first k (σ d) := by
  simp [sewn, last, blockRotation, firstLift, first, finRotate_last]

theorem first_sameCycle (σ : Perm D) (d : D) (j : Fin (k d + 1)) :
    cyclePartition (sewn k σ) (first k d) ⟨d, j⟩ := by
  induction j using Fin.induction with
  | zero => exact (cyclePartition (sewn k σ)).refl _
  | succ j ih =>
    apply (cyclePartition (sewn k σ)).trans ih
    have h := (cyclePartition_le_iff (sewn k σ) (cyclePartition (sewn k σ))).mp le_rfl
      (⟨d, j.castSucc⟩ : Label k)
    simpa only [sewn_step] using h

theorem sewn_cyclePartition (σ : Perm D) :
    cyclePartition (sewn k σ) = Setoid.comap Sigma.fst (cyclePartition σ) := by
  apply le_antisymm
  · apply (cyclePartition_le_iff _ _).mpr
    intro x
    rcases x with ⟨d, j⟩
    change cyclePartition σ d (sewn k σ ⟨d, j⟩).1
    simp only [sewn, Perm.mul_apply, blockRotation, sigmaCongrRight_apply]
    change cyclePartition σ d
      (if finRotate (k d + 1) j = 0 then first k (σ d) else ⟨d, finRotate (k d + 1) j⟩).1
    split_ifs
    · exact ⟨1, by simp [first]⟩
    · exact (cyclePartition σ).refl _
  · have hbase : cyclePartition σ ≤
        Setoid.comap (first k) (cyclePartition (sewn k σ)) := by
      apply (cyclePartition_le_iff _ _).mpr
      intro d
      have hlast := first_sameCycle k σ d (Fin.last (k d))
      have hedge := (cyclePartition_le_iff (sewn k σ) (cyclePartition (sewn k σ))).mp le_rfl
        (last k d)
      rw [sewn_last] at hedge
      exact (cyclePartition (sewn k σ)).trans hlast hedge
    intro x y h
    rcases x with ⟨d, j⟩
    rcases y with ⟨e, l⟩
    exact (cyclePartition (sewn k σ)).trans ((cyclePartition (sewn k σ)).symm
      (first_sameCycle k σ d j)) ((cyclePartition (sewn k σ)).trans (hbase h)
      (first_sameCycle k σ e l))

theorem blockRotation_cyclePartition : cyclePartition (blockRotation k) = blocks k := by
  have h := sewn_cyclePartition k (1 : Perm D)
  rw [sewn, firstLift_one, one_mul] at h
  rw [h]
  ext x y
  change (1 : Perm D).SameCycle x.1 y.1 ↔ x.1 = y.1
  exact Perm.sameCycle_one

theorem blocks_le_sewn (σ : Perm D) : blocks k ≤ cyclePartition (sewn k σ) := by
  rw [sewn_cyclePartition]
  intro x y h
  change x.1 = y.1 at h
  change cyclePartition σ x.1 y.1
  rw [h]

theorem sewn_join_blocks (σ : Perm D) :
    cyclePartition (sewn k σ) ⊔ blocks k = cyclePartition (sewn k σ) :=
  sup_eq_left.mpr (blocks_le_sewn k σ)

theorem blocks_card : Nat.card (Quotient (blocks k)) = Fintype.card D := by
  rw [blocks, Nat.card_congr (Setoid.quotientKerEquivOfRightInverse (Sigma.fst : Label k → D)
    (first k) (fun _ => rfl))]
  exact Nat.card_eq_fintype_card

theorem sewn_partitionDistance (σ τ : Perm D) :
    partitionDistance (cyclePartition (sewn k σ)) (cyclePartition (sewn k τ)) =
      partitionDistance (cyclePartition σ) (cyclePartition τ) := by
  rw [sewn_cyclePartition, sewn_cyclePartition]
  exact SetoidPullback.distance Sigma.fst (first k) (fun _ => rfl) _ _

#print axioms firstLift_first
#print axioms firstLift_one
#print axioms sewn_step
#print axioms sewn_last
#print axioms first_sameCycle
#print axioms sewn_cyclePartition
#print axioms blockRotation_cyclePartition
#print axioms blocks_le_sewn
#print axioms sewn_join_blocks
#print axioms blocks_card
#print axioms sewn_partitionDistance

end
end ReflectedEntropy.UnequalBoundary
