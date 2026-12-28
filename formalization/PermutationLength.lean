import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Permutation cycle counts and the derangement length bound

Mathlib's `cycleFactorsFinset` and `cycleType` omit fixed points.  The
paper's cycle count includes them.  We define that full count explicitly
and prove that `N - fullCycleCount` equals support size minus the number
of nontrivial cycles.  This is the usual numerical Cayley length.

The crucial replica-moment estimate proved here is that a derangement of
`2*ℓ` letters has length at least `ℓ`.  We also prove the triangle
inequality directly by counting cycles affected by multiplication and
derive the Lipschitz property of distance potentials.  Identification
with a minimum number of transpositions is not needed for these proofs.
-/

namespace ReflectedEntropy.PermutationLength

open Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of all cycles, with each fixed point counted as a one-cycle. -/
def fullCycleCount (σ : Perm α) : ℕ :=
  Fintype.card α - σ.support.card + σ.cycleFactorsFinset.card

/-- The usual numerical Cayley length, expressed with nontrivial cycles. -/
def cayleyLength (σ : Perm α) : ℕ :=
  σ.support.card - σ.cycleFactorsFinset.card

/-- Mathlib's cycle type records exactly the nontrivial cycle factors. -/
theorem cycleType_card (σ : Perm α) :
    σ.cycleType.card = σ.cycleFactorsFinset.card := by
  simp only [Perm.cycleType_def, Multiset.card_map, Finset.card]

/-- Every nontrivial cycle moves at least two letters. -/
theorem twice_cycle_count_le_support (σ : Perm α) :
    2 * σ.cycleFactorsFinset.card ≤ σ.support.card := by
  calc
    2 * σ.cycleFactorsFinset.card = σ.cycleType.card • (2 : ℕ) := by
      simp only [cycleType_card, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    _ ≤ σ.cycleType.sum :=
      Multiset.card_nsmul_le_sum (fun n hn => Perm.two_le_of_mem_cycleType hn)
    _ = σ.support.card := Perm.sum_cycleType σ

theorem cycle_count_le_support (σ : Perm α) :
    σ.cycleFactorsFinset.card ≤ σ.support.card := by
  have h := twice_cycle_count_le_support σ
  omega

/-- The contribution omitted by `cycleFactorsFinset` is precisely the
number of fixed points. -/
theorem fullCycleCount_eq_fixedPoints_add (σ : Perm α) :
    fullCycleCount σ = Fintype.card (Function.fixedPoints σ) +
      σ.cycleFactorsFinset.card := by
  rw [Perm.card_fixedPoints, Perm.sum_cycleType]
  rfl

theorem fullCycleCount_le_card (σ : Perm α) :
    fullCycleCount σ ≤ Fintype.card α := by
  have hs : σ.support.card ≤ Fintype.card α := Finset.card_le_univ _
  have hc := cycle_count_le_support σ
  unfold fullCycleCount
  omega

/-- The cycle count convention in the paper gives the same length. -/
theorem cayleyLength_eq_card_sub_fullCycleCount (σ : Perm α) :
    cayleyLength σ = Fintype.card α - fullCycleCount σ := by
  have hs : σ.support.card ≤ Fintype.card α := Finset.card_le_univ _
  have hc := cycle_count_le_support σ
  unfold cayleyLength fullCycleCount
  omega

theorem cayleyLength_add_fullCycleCount (σ : Perm α) :
    cayleyLength σ + fullCycleCount σ = Fintype.card α := by
  rw [cayleyLength_eq_card_sub_fullCycleCount]
  exact Nat.sub_add_cancel (fullCycleCount_le_card σ)

/-- Summing `cycle length - 1` over the nontrivial cycles recovers the
same numerical length. -/
theorem cayleyLength_eq_cycle_defects (σ : Perm α) :
    cayleyLength σ = (σ.cycleType.map (fun n => n - 1)).sum := by
  rw [Multiset.sum_map_tsub σ.cycleType
    (fun n hn => le_trans (by decide : 1 ≤ 2) (Perm.two_le_of_mem_cycleType hn))]
  simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_id, mul_one,
    Perm.sum_cycleType, cycleType_card, cayleyLength]

/-- At least half of the moved letters are accounted for by Cayley length. -/
theorem support_le_twice_cayleyLength (σ : Perm α) :
    σ.support.card ≤ 2 * cayleyLength σ := by
  have h := twice_cycle_count_le_support σ
  unfold cayleyLength
  omega

/-- A permutation without fixed points moves the entire underlying type. -/
theorem derangement_support_card (σ : Perm α) (hσ : ∀ x, σ x ≠ x) :
    σ.support.card = Fintype.card α := by
  have hs : σ.support = Finset.univ := by
    ext x
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    exact hσ x
  rw [hs, Finset.card_univ]

/-- A derangement has length at least half the number of letters. -/
theorem card_le_twice_derangement_length (σ : Perm α) (hσ : ∀ x, σ x ≠ x) :
    Fintype.card α ≤ 2 * cayleyLength σ := by
  rw [← derangement_support_card σ hσ]
  exact support_le_twice_cayleyLength σ

/-- The replica-moment form: a derangement on `2*ℓ` letters has length
at least `ℓ`. -/
theorem derangement_length_lower_bound (ℓ : ℕ)
    (σ : Perm (Fin (2 * ℓ))) (hσ : ∀ x, σ x ≠ x) :
    ℓ ≤ cayleyLength σ := by
  have h := card_le_twice_derangement_length σ hσ
  simp only [Fintype.card_fin] at h
  omega

theorem cayleyLength_one : cayleyLength (1 : Perm α) = 0 := by
  simp [cayleyLength]

theorem cayleyLength_eq_zero_iff (σ : Perm α) : cayleyLength σ = 0 ↔ σ = 1 := by
  constructor
  · intro h
    have hs := support_le_twice_cayleyLength σ
    rw [h] at hs
    exact Perm.card_support_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  · rintro rfl
    exact cayleyLength_one

theorem cayleyLength_le_support (σ : Perm α) :
    cayleyLength σ ≤ σ.support.card := Nat.sub_le _ _

/-- A uniform height bound for use in finite coarea. -/
theorem cayleyLength_le_card (σ : Perm α) :
    cayleyLength σ ≤ Fintype.card α :=
  (cayleyLength_le_support σ).trans (Finset.card_le_univ _)

/-- Inversion does not change the numerical Cayley length. -/
theorem cayleyLength_inv (σ : Perm α) : cayleyLength σ⁻¹ = cayleyLength σ := by
  rw [cayleyLength_eq_cycle_defects, cayleyLength_eq_cycle_defects, Perm.cycleType_inv]

/-- Conjugation does not change the numerical Cayley length. -/
theorem cayleyLength_conj (σ τ : Perm α) :
    cayleyLength (τ * σ * τ⁻¹) = cayleyLength σ := by
  rw [cayleyLength_eq_cycle_defects, cayleyLength_eq_cycle_defects, Perm.cycleType_conj]

/-- Disjoint permutations have additive numerical Cayley lengths. -/
theorem cayleyLength_disjoint_mul (σ τ : Perm α) (h : σ.Disjoint τ) :
    cayleyLength (σ * τ) = cayleyLength σ + cayleyLength τ := by
  rw [cayleyLength_eq_cycle_defects, cayleyLength_eq_cycle_defects,
    cayleyLength_eq_cycle_defects, h.cycleType]
  simp only [Multiset.map_add, Multiset.sum_add]

noncomputable def unaffectedCycles (σ τ : Perm α) : Finset (Perm α) :=
  τ.cycleFactorsFinset.filter (fun f => ∀ x ∈ f.support, σ x = x)

noncomputable def affectedCycles (σ τ : Perm α) : Finset (Perm α) :=
  τ.cycleFactorsFinset \ unaffectedCycles σ τ

/-- A cycle of `τ` whose support is fixed pointwise by `σ` remains an
unchanged cycle factor of `σ*τ`. -/
theorem unaffected_cycles_subset_product (σ τ : Perm α) :
    unaffectedCycles σ τ ⊆ (σ * τ).cycleFactorsFinset := by
  classical
  intro f hf
  obtain ⟨hfτ, hfσ⟩ := Finset.mem_filter.mp hf
  obtain ⟨hcycle, heq⟩ := Perm.mem_cycleFactorsFinset_iff.mp hfτ
  apply Perm.mem_cycleFactorsFinset_iff.mpr
  refine ⟨hcycle, ?_⟩
  intro x hx
  rw [Perm.mul_apply, ← heq x hx, hfσ (f x) (Perm.apply_mem_support.mpr hx)]

/-- Distinct affected cycles can be assigned distinct moved letters
of `σ` that are also moved by `τ`. -/
theorem affected_cycle_count_le_intersection (σ τ : Perm α) :
    (affectedCycles σ τ).card ≤ (σ.support ∩ τ.support).card := by
  classical
  have hw : ∀ f ∈ affectedCycles σ τ,
      ∃ x ∈ σ.support ∩ τ.support, x ∈ f.support := by
    intro f hf
    obtain ⟨hfτ, hfnot⟩ := Finset.mem_sdiff.mp hf
    have hnot : ¬ ∀ x ∈ f.support, σ x = x := by
      intro h
      exact hfnot (Finset.mem_filter.mpr ⟨hfτ, h⟩)
    push_neg at hnot
    obtain ⟨x, hxf, hxσ⟩ := hnot
    exact ⟨x, Finset.mem_inter.mpr ⟨Perm.mem_support.mpr hxσ,
      Perm.mem_cycleFactorsFinset_support_le hfτ hxf⟩, hxf⟩
  let pick : ↥(affectedCycles σ τ) → ↥(σ.support ∩ τ.support) := fun f =>
    ⟨(hw f f.prop).choose, (hw f f.prop).choose_spec.1⟩
  have hpick (f : affectedCycles σ τ) : (pick f : α) ∈ (f : Perm α).support :=
    (hw f f.prop).choose_spec.2
  apply Finset.card_le_card_of_injective (f := pick)
  intro f g hfg
  apply Subtype.ext
  by_contra hne
  have hd := τ.cycleFactorsFinset_pairwise_disjoint
    (Finset.mem_sdiff.mp f.prop).1 (Finset.mem_sdiff.mp g.prop).1 hne
  have hsame : (pick f : α) = (pick g : α) := congrArg Subtype.val hfg
  exact Finset.disjoint_left.mp hd.disjoint_support (hpick f) (hsame ▸ hpick g)

/-- A nonidentity factor can increase the numerical length by at most
its support size minus one. The proof counts unaffected and affected
cycles, without assuming a transposition metric. -/
theorem mul_length_add_one_le_support (σ τ : Perm α) (hσ : σ ≠ 1) :
    cayleyLength (σ * τ) + 1 ≤ cayleyLength τ + σ.support.card := by
  classical
  let C := unaffectedCycles σ τ
  let D := affectedCycles σ τ
  let U : Finset α := C.biUnion Perm.support
  have hCτ : C ⊆ τ.cycleFactorsFinset := Finset.filter_subset _ _
  have hCq : C ⊆ (σ * τ).cycleFactorsFinset := unaffected_cycles_subset_product σ τ
  have hCcard : C.card ≤ (σ * τ).cycleFactorsFinset.card := Finset.card_le_card hCq
  have hDcard : D.card ≤ (σ.support ∩ τ.support).card :=
    affected_cycle_count_le_intersection σ τ
  have hparts : C.card + D.card = τ.cycleFactorsFinset.card := by
    rw [Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hCτ
  have hUτ : U ⊆ τ.support := by
    intro x hx
    obtain ⟨f, hfC, hxf⟩ := Finset.mem_biUnion.mp hx
    exact Perm.mem_cycleFactorsFinset_support_le (hCτ hfC) hxf
  have hUfixed : ∀ x ∈ U, σ x = x := by
    intro x hx
    obtain ⟨f, hfC, hxf⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hfC).2 x hxf
  have hτc := cycle_count_le_support τ
  have hqc := cycle_count_le_support (σ * τ)
  by_cases hout : ∃ x ∈ (σ * τ).support, x ∉ U
  · obtain ⟨x, hxq, hxU⟩ := hout
    let f := (σ * τ).cycleOf x
    have hfq : f ∈ (σ * τ).cycleFactorsFinset :=
      Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxq
    have hxf : x ∈ f.support :=
      Perm.mem_support_cycleOf_iff.mpr ⟨Perm.SameCycle.refl (σ * τ) x, hxq⟩
    have hfC : f ∉ C := by
      intro h
      exact hxU (Finset.mem_biUnion.mpr ⟨f, h, hxf⟩)
    have hinsert : insert f C ⊆ (σ * τ).cycleFactorsFinset :=
      Finset.insert_subset hfq hCq
    have hgain : C.card + 1 ≤ (σ * τ).cycleFactorsFinset.card := by
      have h := Finset.card_le_card hinsert
      simpa only [Finset.card_insert_of_not_mem hfC] using h
    have hsup : (σ * τ).support.card ≤ (σ.support ∪ τ.support).card :=
      Finset.card_le_card (Perm.support_mul_le σ τ)
    have hunion := Finset.card_union_add_card_inter σ.support τ.support
    unfold cayleyLength
    omega
  · have hqU : (σ * τ).support ⊆ U := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact hxU
      · exact False.elim (hout ⟨x, hx, hxU⟩)
    have hqτ : (σ * τ).support ⊆ τ.support := hqU.trans hUτ
    obtain ⟨x, hxσ⟩ := Finset.card_pos.mp
      (Nat.pos_of_ne_zero (fun h => hσ (Perm.card_support_eq_zero.mp h)))
    have hxq : x ∉ (σ * τ).support := by
      intro hx
      exact Perm.mem_support.mp hxσ (hUfixed x (hqU hx))
    have hτx : x ∈ τ.support := by
      apply Perm.mem_support.mpr
      intro h
      have hqx := Perm.not_mem_support.mp hxq
      apply Perm.mem_support.mp hxσ
      simpa only [Perm.mul_apply, h] using hqx
    have hinsert : insert x (σ * τ).support ⊆ τ.support :=
      Finset.insert_subset hτx hqτ
    have hloss : (σ * τ).support.card + 1 ≤ τ.support.card := by
      have h := Finset.card_le_card hinsert
      simpa only [Finset.card_insert_of_not_mem hxq] using h
    have hinter : (σ.support ∩ τ.support).card ≤ σ.support.card :=
      Finset.card_le_card Finset.inter_subset_left
    unfold cayleyLength
    omega

/-- The exact support-to-length relation for a single nontrivial cycle. -/
theorem cycle_length_add_one (σ : Perm α) (hσ : σ.IsCycle) :
    cayleyLength σ + 1 = σ.support.card := by
  rw [cayleyLength_eq_cycle_defects, hσ.cycleType]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  exact Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hσ.two_le_card_support)

theorem cayleyLength_of_isSwap (σ : Perm α) (hσ : σ.IsSwap) :
    cayleyLength σ = 1 := by
  have h := cycle_length_add_one σ hσ.isCycle
  have hs := Perm.card_support_eq_two.mpr hσ
  omega

/-- Numerical Cayley length satisfies the triangle inequality. -/
theorem cayleyLength_mul_le (σ τ : Perm α) :
    cayleyLength (σ * τ) ≤ cayleyLength σ + cayleyLength τ := by
  induction σ using Perm.cycle_induction_on generalizing τ with
  | base_one => simp only [one_mul, cayleyLength_one, zero_add, le_refl]
  | base_cycles σ hσ =>
    have h := mul_length_add_one_le_support σ τ hσ.ne_one
    have hs := cycle_length_add_one σ hσ
    omega
  | induction_disjoint σ π hdis _ hσ hπ =>
    have h₁ := hσ (π * τ)
    have h₂ := hπ τ
    rw [← mul_assoc] at h₁
    rw [cayleyLength_disjoint_mul σ π hdis]
    omega

/-- A triangle inequality with one vertex chosen to be the identity. -/
theorem cayleyLength_le_mul_inv_add (σ τ : Perm α) :
    cayleyLength σ ≤ cayleyLength (σ * τ⁻¹) + cayleyLength τ := by
  have h := cayleyLength_mul_le (σ * τ⁻¹) τ
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

/-- Distance to the identity is a 1-Lipschitz potential for the proved
permutation length. The real-valued form feeds directly into coarea. -/
theorem cayleyLength_abs_sub_le (σ τ : Perm α) :
    |(cayleyLength σ : ℝ) - cayleyLength τ| ≤ cayleyLength (σ * τ⁻¹) := by
  have h₁ := cayleyLength_le_mul_inv_add σ τ
  have h₂ := cayleyLength_le_mul_inv_add τ σ
  have hi : cayleyLength (τ * σ⁻¹) = cayleyLength (σ * τ⁻¹) := by
    simpa only [mul_inv_rev, inv_inv] using cayleyLength_inv (σ * τ⁻¹)
  rw [hi] at h₂
  have h₁r : (cayleyLength σ : ℝ) ≤
      (cayleyLength (σ * τ⁻¹) : ℝ) + cayleyLength τ := by exact_mod_cast h₁
  have h₂r : (cayleyLength τ : ℝ) ≤
      (cayleyLength (σ * τ⁻¹) : ℝ) + cayleyLength σ := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The same Lipschitz estimate holds for distance from any fixed
permutation, with the shift cancelled exactly. -/
theorem shifted_cayleyLength_abs_sub_le (base σ τ : Perm α) :
    |(cayleyLength (σ * base⁻¹) : ℝ) - cayleyLength (τ * base⁻¹)| ≤
      cayleyLength (σ * τ⁻¹) := by
  have h := cayleyLength_abs_sub_le (σ * base⁻¹) (τ * base⁻¹)
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using h

/-- Natural-valued permutation distance, with the paper's cycle count. -/
def cayleyDistance (σ τ : Perm α) : ℕ := cayleyLength (σ * τ⁻¹)

theorem cayleyDistance_self (σ : Perm α) : cayleyDistance σ σ = 0 := by
  simp only [cayleyDistance, mul_inv_cancel, cayleyLength_one]

theorem cayleyDistance_symm (σ τ : Perm α) :
    cayleyDistance σ τ = cayleyDistance τ σ := by
  simpa only [cayleyDistance, mul_inv_rev, inv_inv] using
    (cayleyLength_inv (σ * τ⁻¹)).symm

theorem cayleyDistance_eq_zero_iff (σ τ : Perm α) :
    cayleyDistance σ τ = 0 ↔ σ = τ := by
  rw [cayleyDistance, cayleyLength_eq_zero_iff, mul_inv_eq_one]

theorem cayleyDistance_triangle (σ τ π : Perm α) :
    cayleyDistance σ π ≤ cayleyDistance σ τ + cayleyDistance τ π := by
  have h := cayleyLength_mul_le (σ * τ⁻¹) (τ * π⁻¹)
  simpa only [cayleyDistance, mul_assoc, inv_mul_cancel_left] using h

theorem cayleyDistance_le_card (σ τ : Perm α) :
    cayleyDistance σ τ ≤ Fintype.card α := cayleyLength_le_card _

/-- Distances from a base permutation form a bounded 1-Lipschitz
integer height function on permutation-valued graph labelings. -/
theorem distance_potential_lipschitz (base σ τ : Perm α) :
    |(cayleyDistance σ base : ℝ) - cayleyDistance τ base| ≤ cayleyDistance σ τ :=
  shifted_cayleyLength_abs_sub_le base σ τ

end ReflectedEntropy.PermutationLength

#print axioms ReflectedEntropy.PermutationLength.cycleType_card
#print axioms ReflectedEntropy.PermutationLength.twice_cycle_count_le_support
#print axioms ReflectedEntropy.PermutationLength.cycle_count_le_support
#print axioms ReflectedEntropy.PermutationLength.fullCycleCount_eq_fixedPoints_add
#print axioms ReflectedEntropy.PermutationLength.fullCycleCount_le_card
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_eq_card_sub_fullCycleCount
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_add_fullCycleCount
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_eq_cycle_defects
#print axioms ReflectedEntropy.PermutationLength.support_le_twice_cayleyLength
#print axioms ReflectedEntropy.PermutationLength.derangement_support_card
#print axioms ReflectedEntropy.PermutationLength.card_le_twice_derangement_length
#print axioms ReflectedEntropy.PermutationLength.derangement_length_lower_bound
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_one
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_eq_zero_iff
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_le_support
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_le_card
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_inv
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_conj
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_disjoint_mul
#print axioms ReflectedEntropy.PermutationLength.unaffected_cycles_subset_product
#print axioms ReflectedEntropy.PermutationLength.affected_cycle_count_le_intersection
#print axioms ReflectedEntropy.PermutationLength.mul_length_add_one_le_support
#print axioms ReflectedEntropy.PermutationLength.cycle_length_add_one
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_of_isSwap
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_mul_le
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_le_mul_inv_add
#print axioms ReflectedEntropy.PermutationLength.cayleyLength_abs_sub_le
#print axioms ReflectedEntropy.PermutationLength.shifted_cayleyLength_abs_sub_le
#print axioms ReflectedEntropy.PermutationLength.cayleyDistance_self
#print axioms ReflectedEntropy.PermutationLength.cayleyDistance_symm
#print axioms ReflectedEntropy.PermutationLength.cayleyDistance_eq_zero_iff
#print axioms ReflectedEntropy.PermutationLength.cayleyDistance_triangle
#print axioms ReflectedEntropy.PermutationLength.cayleyDistance_le_card
#print axioms ReflectedEntropy.PermutationLength.distance_potential_lipschitz
