import PermutationLength
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Set

/-!
# Actual boundary permutations for the `m = 2` replica model

The convention is Appendix A, Eq. (A.1), of arXiv:2409.17218v2:
`gB` cycles the `m` replicas at fixed `k`, `gamma` shifts the lower
half in the `n` direction, and `gA = gamma⁻¹ * gB * gamma`.
For `m = 2`, the replica type is `Fin n ⊕ Fin n`, with the first summand
upper and the second lower.  Multiplication applies the right factor first.
Thus `gA*gB` rotates the upper replicas forwards and the lower replicas
backwards.  The explicit equivalence to `Fin (2*n)` only changes labels.

We prove the actual cycle-type and Cayley-distance values; none of these
cycle counts are hypotheses.  The file covers `m = 2` only and does not
assert the general permutation/partition/triway optimization theorem.

Source: https://arxiv.org/html/2409.17218v2#A1
-/

namespace ReflectedEntropy.BoundaryPermutations

open Equiv
open ReflectedEntropy.PermutationLength

abbrev Replica (n : ℕ) := Fin n ⊕ Fin n

/-- An explicit coordinate identification with `2*n` consecutively
numbered replicas. Upper replicas come first. -/
def replicaEquiv (n : ℕ) : Replica n ≃ Fin (2 * n) :=
  (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).trans (finCongr (by omega))

/-- `m = 2`: each fixed `k` has its upper and lower copies exchanged. -/
def gB (n : ℕ) : Perm (Replica n) := Equiv.sumComm (Fin n) (Fin n)

/-- The lower-copy cyclic shift in Appendix A. -/
def gamma (n : ℕ) : Perm (Replica n) := Perm.sumCongr 1 (finRotate n)

def gA (n : ℕ) : Perm (Replica n) := (gamma n)⁻¹ * gB n * gamma n

section SumCycles

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [Fintype β] in
/-- The left direct-sum permutation is an extension over the range of
the left injection, so the library's extension theorem applies. -/
theorem sumCongr_left_eq_extendDomain (σ : Perm α) :
    Perm.sumCongr σ (1 : Perm β) =
      σ.extendDomain (Equiv.Set.rangeInl α β).symm := by
  classical
  ext x
  cases x with
  | inl a =>
    simpa only [Perm.sumCongr_apply, Sum.map_inl, Equiv.Set.rangeInl_symm_apply_coe]
      using (Perm.extendDomain_apply_image σ (Equiv.Set.rangeInl α β).symm a).symm
  | inr b =>
    have h : ¬ (Sum.inr b : α ⊕ β) ∈ Set.range Sum.inl := by simp
    rw [Perm.extendDomain_apply_not_subtype σ _ h]
    rfl

omit [Fintype α] in
theorem sumCongr_right_eq_extendDomain (τ : Perm β) :
    Perm.sumCongr (1 : Perm α) τ =
      τ.extendDomain (Equiv.Set.rangeInr α β).symm := by
  classical
  ext x
  cases x with
  | inl a =>
    have h : ¬ (Sum.inl a : α ⊕ β) ∈ Set.range Sum.inr := by simp
    rw [Perm.extendDomain_apply_not_subtype τ _ h]
    rfl
  | inr b =>
    simpa only [Perm.sumCongr_apply, Sum.map_inr, Equiv.Set.rangeInr_symm_apply_coe]
      using (Perm.extendDomain_apply_image τ (Equiv.Set.rangeInr α β).symm b).symm

/-- Cycle types on disjoint summands add, with the fixed-point convention
inherited from Mathlib's nontrivial cycle types. -/
theorem cycleType_sumCongr (σ : Perm α) (τ : Perm β) :
    (Perm.sumCongr σ τ).cycleType = σ.cycleType + τ.cycleType := by
  classical
  have hd : (Perm.sumCongr σ (1 : Perm β)).Disjoint
      (Perm.sumCongr (1 : Perm α) τ) := by
    intro x
    cases x with
    | inl a => exact Or.inr rfl
    | inr b => exact Or.inl rfl
  have hm : Perm.sumCongr σ τ =
      Perm.sumCongr σ (1 : Perm β) * Perm.sumCongr (1 : Perm α) τ := by
    simp only [Perm.sumCongr_mul, mul_one, one_mul]
  rw [hm, hd.cycleType, sumCongr_left_eq_extendDomain,
    sumCongr_right_eq_extendDomain, Perm.cycleType_extendDomain, Perm.cycleType_extendDomain]

end SumCycles

/-- A fixed-point-free involution on `2*n` letters has exactly `n`
transposition cycles, as derived from its cycle type. -/
theorem involution_derangement_length {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (σ : Perm α) (hcard : Fintype.card α = 2 * n)
    (hsq : σ ^ 2 = 1) (hmoves : ∀ x, σ x ≠ x) : cayleyLength σ = n := by
  have heq : ∀ c ∈ σ.cycleType, c = 2 := Perm.pow_prime_eq_one_iff.mp hsq
  have ht : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, heq⟩
  have hsum := Perm.sum_cycleType σ
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id,
    derangement_support_card σ hmoves, hcard] at hsum
  have hc : σ.cycleType.card = n := by omega
  unfold cayleyLength
  rw [derangement_support_card σ hmoves, hcard, ← cycleType_card σ, hc]
  omega

theorem gB_involution (n : ℕ) : gB n ^ 2 = 1 := by
  ext x
  cases x <;> rfl

theorem gB_derangement (n : ℕ) : ∀ x, gB n x ≠ x := by
  intro x
  cases x <;> simp [gB, Equiv.sumComm]

theorem gB_inv (n : ℕ) : (gB n)⁻¹ = gB n := by
  ext x
  cases x <;> rfl

theorem gB_length (n : ℕ) : cayleyLength (gB n) = n := by
  apply involution_derangement_length n (gB n)
  · simp only [Replica, Fintype.card_sum, Fintype.card_fin]
    omega
  · exact gB_involution n
  · exact gB_derangement n

theorem gA_length (n : ℕ) : cayleyLength (gA n) = n := by
  have h := cayleyLength_conj (gB n) (gamma n)⁻¹
  simpa only [inv_inv, gA, gB_length] using h

/-- The product is the actual pair of opposite cyclic shifts. -/
theorem gA_mul_gB (n : ℕ) :
    gA n * gB n = Perm.sumCongr (finRotate n) (finRotate n)⁻¹ := by
  ext x
  cases x <;> simp [gA, gamma, gB, Perm.mul_apply, Perm.sumCongr_apply, Equiv.sumComm]

/-- For `n ≥ 2` both shifts are nontrivial full cycles. -/
theorem gA_mul_gB_cycleType (n : ℕ) (hn : 2 ≤ n) :
    (gA n * gB n).cycleType = {n} + {n} := by
  rw [gA_mul_gB, cycleType_sumCongr, Perm.cycleType_inv,
    cycleType_finRotate_of_le hn]

theorem gA_mul_gB_length (n : ℕ) (hn : 2 ≤ n) :
    cayleyLength (gA n * gB n) = 2 * (n - 1) := by
  rw [cayleyLength_eq_cycle_defects, gA_mul_gB_cycleType n hn]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_singleton]
  omega

theorem distance_id_gB (n : ℕ) : cayleyDistance 1 (gB n) = n := by
  simp only [cayleyDistance, one_mul, cayleyLength_inv, gB_length]

theorem distance_id_gA (n : ℕ) : cayleyDistance 1 (gA n) = n := by
  simp only [cayleyDistance, one_mul, cayleyLength_inv, gA_length]

/-- The `m = 2` boundary tensions in Appendix A, Eq. (A.3). -/
theorem distance_gA_gB (n : ℕ) (hn : 2 ≤ n) :
    cayleyDistance (gA n) (gB n) = 2 * (n - 1) := by
  rw [cayleyDistance, gB_inv, gA_mul_gB_length n hn]

section Relabeling

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Relabeling permutations preserves group multiplication. -/
def relabelHom (e : α ≃ β) : Perm α →* Perm β where
  toFun := e.permCongr
  map_one' := by ext x; simp only [Equiv.permCongr_apply, Perm.one_apply,
    Equiv.apply_symm_apply]
  map_mul' σ τ := by ext x; simp only [Equiv.permCongr_apply, Perm.mul_apply,
    Equiv.symm_apply_apply]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
/-- Relabeling is an extension onto the entire new type. -/
theorem relabel_eq_extendDomain (e : α ≃ β) (σ : Perm α) :
    e.permCongr σ = σ.extendDomain (e.trans (Equiv.Set.univ β).symm) := by
  classical
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  simpa only [Equiv.trans_apply, Equiv.Set.univ_symm_apply, Subtype.coe_mk,
    Equiv.permCongr_apply, Equiv.symm_apply_apply] using
    (Perm.extendDomain_apply_image σ (e.trans (Equiv.Set.univ β).symm) a).symm

theorem cycleType_relabel (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  classical
  rw [relabel_eq_extendDomain, Perm.cycleType_extendDomain]

theorem cayleyLength_relabel (e : α ≃ β) (σ : Perm α) :
    cayleyLength (e.permCongr σ) = cayleyLength σ := by
  rw [cayleyLength_eq_cycle_defects, cayleyLength_eq_cycle_defects, cycleType_relabel]

theorem cayleyDistance_relabel (e : α ≃ β) (σ τ : Perm α) :
    cayleyDistance (e.permCongr σ) (e.permCongr τ) = cayleyDistance σ τ := by
  change cayleyLength (relabelHom e σ * (relabelHom e τ)⁻¹) = cayleyLength (σ * τ⁻¹)
  rw [← map_inv, ← map_mul]
  exact cayleyLength_relabel e _

end Relabeling

/-- The same actual boundary permutations on consecutively numbered replicas. -/
def gAFin (n : ℕ) : Perm (Fin (2 * n)) := (replicaEquiv n).permCongr (gA n)

def gBFin (n : ℕ) : Perm (Fin (2 * n)) := (replicaEquiv n).permCongr (gB n)

theorem distance_id_gAFin (n : ℕ) : cayleyDistance 1 (gAFin n) = n := by
  have heq : (replicaEquiv n).permCongr (1 : Perm (Replica n)) = 1 :=
    (relabelHom (replicaEquiv n)).map_one
  rw [gAFin, ← heq, cayleyDistance_relabel, distance_id_gA]

theorem distance_id_gBFin (n : ℕ) : cayleyDistance 1 (gBFin n) = n := by
  have heq : (replicaEquiv n).permCongr (1 : Perm (Replica n)) = 1 :=
    (relabelHom (replicaEquiv n)).map_one
  rw [gBFin, ← heq, cayleyDistance_relabel, distance_id_gB]

theorem distance_gAFin_gBFin (n : ℕ) (hn : 2 ≤ n) :
    cayleyDistance (gAFin n) (gBFin n) = 2 * (n - 1) := by
  rw [gAFin, gBFin, cayleyDistance_relabel, distance_gA_gB n hn]

end ReflectedEntropy.BoundaryPermutations

#print axioms ReflectedEntropy.BoundaryPermutations.sumCongr_left_eq_extendDomain
#print axioms ReflectedEntropy.BoundaryPermutations.sumCongr_right_eq_extendDomain
#print axioms ReflectedEntropy.BoundaryPermutations.cycleType_sumCongr
#print axioms ReflectedEntropy.BoundaryPermutations.involution_derangement_length
#print axioms ReflectedEntropy.BoundaryPermutations.gB_involution
#print axioms ReflectedEntropy.BoundaryPermutations.gB_derangement
#print axioms ReflectedEntropy.BoundaryPermutations.gB_inv
#print axioms ReflectedEntropy.BoundaryPermutations.gB_length
#print axioms ReflectedEntropy.BoundaryPermutations.gA_length
#print axioms ReflectedEntropy.BoundaryPermutations.gA_mul_gB
#print axioms ReflectedEntropy.BoundaryPermutations.gA_mul_gB_cycleType
#print axioms ReflectedEntropy.BoundaryPermutations.gA_mul_gB_length
#print axioms ReflectedEntropy.BoundaryPermutations.distance_id_gB
#print axioms ReflectedEntropy.BoundaryPermutations.distance_id_gA
#print axioms ReflectedEntropy.BoundaryPermutations.distance_gA_gB
#print axioms ReflectedEntropy.BoundaryPermutations.relabel_eq_extendDomain
#print axioms ReflectedEntropy.BoundaryPermutations.cycleType_relabel
#print axioms ReflectedEntropy.BoundaryPermutations.cayleyLength_relabel
#print axioms ReflectedEntropy.BoundaryPermutations.cayleyDistance_relabel
#print axioms ReflectedEntropy.BoundaryPermutations.distance_id_gAFin
#print axioms ReflectedEntropy.BoundaryPermutations.distance_id_gBFin
#print axioms ReflectedEntropy.BoundaryPermutations.distance_gAFin_gBFin
