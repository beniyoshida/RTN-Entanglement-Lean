import BlockQuotient

/-! # Distances of the actual two-matchings replica boundary partitions

The two boundary matchings on `Fin ell ⊕ Fin ell` each have `ell` cycles,
and their join is connected for every positive `ell`. Their partition
distance is consequently exactly `2*(ell-1)`.
-/

namespace ReflectedEntropy.ReplicaPartition
noncomputable section
open Equiv PartitionContraction PermutationPartition BoundaryPermutations PermutationLength

theorem gA_cycle_card (ell : ℕ) :
    Nat.card (Quotient (cyclePartition (gA ell))) = ell := by
  rw [cyclePartition_card]
  have h := cayleyLength_add_fullCycleCount (gA ell)
  rw [gA_length] at h
  simp only [Replica, Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem gB_cycle_card (ell : ℕ) :
    Nat.card (Quotient (cyclePartition (gB ell))) = ell := by
  rw [cyclePartition_card]
  have h := cayleyLength_add_fullCycleCount (gB ell)
  rw [gB_length] at h
  simp only [Replica, Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem boundary_join_top (ell : ℕ) (hell : 0 < ell) :
    cyclePartition (gA ell) ⊔ cyclePartition (gB ell) = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hell)
  let r := cyclePartition (gA (n + 1)) ⊔ cyclePartition (gB (n + 1))
  have hstep (i : Fin n) : r (Sum.inl i.castSucc) (Sum.inl i.succ) := by
    have hprod := cyclePartition_mul_le (gA (n + 1)) (gB (n + 1))
    have h := hprod ((cyclePartition_le_iff _ _).mp le_rfl
      (Sum.inl i.castSucc : Replica (n + 1)))
    rw [gA_mul_gB] at h
    have hr : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simpa only [Perm.sumCongr_apply, Sum.map_inl, hr] using h
  have hupper (i : Fin (n + 1)) : r (Sum.inl (0 : Fin (n + 1))) (Sum.inl i) := by
    induction i using Fin.induction with
    | zero => exact r.refl _
    | succ i ih => exact r.trans ih (hstep i)
  have hall (x : Replica (n + 1)) : r (Sum.inl (0 : Fin (n + 1))) x := by
    cases x with
    | inl i => exact hupper i
    | inr i =>
      apply r.trans (hupper i)
      have h := (show cyclePartition (gB (n + 1)) ≤ r from le_sup_right)
        ((cyclePartition_le_iff _ _).mp le_rfl (Sum.inl i : Replica (n + 1)))
      exact h
  apply top_unique
  intro x y _
  exact r.trans (r.symm (hall x)) (hall y)

theorem boundary_partitionDistance (ell : ℕ) (hell : 0 < ell) :
    partitionDistance (cyclePartition (gA ell)) (cyclePartition (gB ell)) =
      (2 * (ell - 1) : ℕ) := by
  haveI : Nonempty (Replica ell) := ⟨Sum.inl ⟨0, hell⟩⟩
  haveI : Nonempty (Quotient (⊤ : Setoid (Replica ell))) :=
    ⟨Quotient.mk _ (Sum.inl ⟨0, hell⟩)⟩
  haveI : Subsingleton (Quotient (⊤ : Setoid (Replica ell))) :=
    ⟨fun x y => Quotient.inductionOn₂ x y (fun _ _ => Quotient.sound trivial)⟩
  have htop : Nat.card (Quotient (⊤ : Setoid (Replica ell))) = 1 := Nat.card_unique
  unfold partitionDistance
  rw [gA_cycle_card, gB_cycle_card, boundary_join_top ell hell, htop]
  have hsub : ell - 1 + 1 = ell := Nat.sub_add_cancel hell
  have hsub' : ((ell - 1 : ℕ) : ℝ) + 1 = ell := by exact_mod_cast hsub
  push_cast
  linarith

theorem boundary_partitionDistance_real (ell : ℕ) (hell : 0 < ell) :
    partitionDistance (cyclePartition (gA ell)) (cyclePartition (gB ell)) =
      2 * ((ell : ℝ) - 1) := by
  rw [boundary_partitionDistance ell hell]
  have hsub : ((ell - 1 : ℕ) : ℝ) + 1 = ell := by
    exact_mod_cast Nat.sub_add_cancel hell
  push_cast
  linarith

#print axioms gA_cycle_card
#print axioms gB_cycle_card
#print axioms boundary_join_top
#print axioms boundary_partitionDistance
#print axioms boundary_partitionDistance_real

end
end ReflectedEntropy.ReplicaPartition
