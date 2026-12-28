import CenteredWick
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm

/-!
# Mixed finite differences of products of affine functions

Expanding actual cube values and collecting their alternating coefficients
eliminates precisely the assignments that miss a direction. This is the
algebraic core of the elementary scalar Gaussian anticoncentration reduction.
The input functions and cube sums are explicit, not supplied identities.
-/

namespace ReflectedEntropy.PolynomialDifference

open scoped BigOperators

variable {I J R : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

def choiceValue (a : I → R) (b : I → J → R) (i : I) : Option J → R
  | none => a i
  | some j => b i j

def excludedValue (a : I → R) (b : I → J → R) (T : Finset J)
    (i : I) : Option J → R
  | none => a i
  | some j => if j ∈ T then 0 else b i j

def missingDirections (f : I → Option J) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => ∀ i, f i ≠ some j)

omit [DecidableEq I] in
theorem mem_missingDirections (f : I → Option J) (j : J) :
    j ∈ missingDirections f ↔ ∀ i, f i ≠ some j := by
  classical
  simp [missingDirections]

omit [Fintype I] [DecidableEq I] in
theorem sum_excludedValue (a : I → R) (b : I → J → R) (T : Finset J) (i : I) :
    (∑ o : Option J, excludedValue a b T i o) =
      a i + ∑ j ∈ Finset.univ \ T, b i j := by
  classical
  rw [Fintype.sum_option]
  simp only [excludedValue]
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)

omit [DecidableEq I] in
theorem prod_excludedValue (a : I → R) (b : I → J → R) (T : Finset J)
    (f : I → Option J) :
    (∏ i, excludedValue a b T i (f i)) =
      if T ⊆ missingDirections f then ∏ i, choiceValue a b i (f i) else 0 := by
  classical
  by_cases hT : T ⊆ missingDirections f
  · rw [if_pos hT]
    apply Finset.prod_congr rfl
    intro i _
    cases hfi : f i with
    | none => rfl
    | some j =>
      have hj : j ∉ T := by
        intro hj
        exact (mem_missingDirections f j).mp (hT hj) i hfi
      simp [excludedValue, choiceValue, hj]
  · rw [if_neg hT]
    obtain ⟨j, hjT, hjmiss⟩ := Finset.not_subset.mp hT
    have hj : ¬∀ i, f i ≠ some j := by simpa only [mem_missingDirections] using hjmiss
    push_neg at hj
    obtain ⟨i, hi⟩ := hj
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, excludedValue, hjT]

/-- The expansion of a product of actual affine cube coordinates. -/
theorem cube_product_expansion (a : I → R) (b : I → J → R) (T : Finset J) :
    (∏ i, (a i + ∑ j ∈ Finset.univ \ T, b i j)) =
      ∑ f : I → Option J,
        if T ⊆ missingDirections f then ∏ i, choiceValue a b i (f i) else 0 := by
  classical
  simp_rw [← sum_excludedValue a b T]
  rw [Fintype.prod_sum]
  simp_rw [prod_excludedValue]

omit [DecidableEq I] in
theorem sum_allowed_exclusions (f : I → Option J) :
    (∑ T ∈ (Finset.univ : Finset J).powerset,
      if T ⊆ missingDirections f then (-1 : R) ^ T.card else 0) =
      if missingDirections f = ∅ then 1 else 0 := by
  classical
  have hfilter : (Finset.univ : Finset J).powerset.filter
      (fun T => T ⊆ missingDirections f) = (missingDirections f).powerset := by
    ext T
    simp
  rw [← Finset.sum_filter, hfilter, CenteredWick.powerset_alternating_sum]

/-- All terms that miss any direction cancel from the genuine mixed
finite-difference cube sum. -/
theorem alternating_cube_product (a : I → R) (b : I → J → R) :
    (∑ T ∈ (Finset.univ : Finset J).powerset,
      (-1 : R) ^ T.card * ∏ i, (a i + ∑ j ∈ Finset.univ \ T, b i j)) =
      ∑ f : I → Option J,
        if missingDirections f = ∅ then ∏ i, choiceValue a b i (f i) else 0 := by
  classical
  simp_rw [cube_product_expansion, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  have h := congrArg (fun c : R => c * ∏ i, choiceValue a b i (f i))
    (sum_allowed_exclusions (R := R) f)
  simpa only [Finset.sum_mul, ite_mul, zero_mul, one_mul] using h

omit [DecidableEq I] in
theorem missingDirections_eq_empty_iff (f : I → Option J) :
    missingDirections f = ∅ ↔ ∀ j, ∃ i, f i = some j := by
  classical
  simp only [Finset.eq_empty_iff_forall_not_mem, mem_missingDirections,
    not_forall, not_not]

omit [DecidableEq I] in
/-- A product with fewer factors than difference directions is annihilated. -/
theorem missingDirections_nonempty_of_card_lt (f : I → Option J)
    (hcard : Fintype.card I < Fintype.card J) : missingDirections f ≠ ∅ := by
  classical
  intro hzero
  have hsurj := (missingDirections_eq_empty_iff f).mp hzero
  let g : J → I := fun j => Classical.choose (hsurj j)
  have hg (j : J) : f (g j) = some j := Classical.choose_spec (hsurj j)
  have hinj : Function.Injective g := by
    intro j k h
    have h' := congrArg f h
    rw [hg, hg] at h'
    exact Option.some.inj h'
  exact (not_le_of_gt hcard) (Fintype.card_le_of_injective g hinj)

theorem alternating_cube_product_eq_zero_of_card_lt (a : I → R) (b : I → J → R)
    (hcard : Fintype.card I < Fintype.card J) :
    (∑ T ∈ (Finset.univ : Finset J).powerset,
      (-1 : R) ^ T.card * ∏ i, (a i + ∑ j ∈ Finset.univ \ T, b i j)) = 0 := by
  rw [alternating_cube_product]
  exact Finset.sum_eq_zero (fun f _ => if_neg (missingDirections_nonempty_of_card_lt f hcard))

theorem missingDirections_some_perm (σ : Equiv.Perm I) :
    missingDirections (fun i => some (σ i)) = ∅ := by
  rw [missingDirections_eq_empty_iff]
  intro j
  exact ⟨σ.symm j, by rw [σ.apply_symm_apply]⟩

/-- With exactly as many factors as directions, every surviving assignment
uses each direction once and has no basepoint factor. -/
theorem exists_perm_of_missingDirections_eq_empty (f : I → Option I)
    (hfull : missingDirections f = ∅) :
    ∃ σ : Equiv.Perm I, f = fun i => some (σ i) := by
  classical
  have hsurj := (missingDirections_eq_empty_iff f).mp hfull
  let g : I → I := fun j => Classical.choose (hsurj j)
  have hg (j : I) : f (g j) = some j := Classical.choose_spec (hsurj j)
  have hinj : Function.Injective g := by
    intro j k h
    have h' := congrArg f h
    rw [hg, hg] at h'
    exact Option.some.inj h'
  let e : Equiv.Perm I := Equiv.ofBijective g
    ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨e.symm, ?_⟩
  funext i
  have h := hg (e.symm i)
  change f (e (e.symm i)) = some (e.symm i) at h
  simpa only [e.apply_symm_apply] using h

omit [DecidableEq I] in
theorem exists_equiv_of_missingDirections_eq_empty (f : I → Option J)
    (hcard : Fintype.card I = Fintype.card J) (hfull : missingDirections f = ∅) :
    ∃ e : I ≃ J, f = fun i => some (e i) := by
  classical
  let e : I ≃ J := Fintype.equivOfCardEq hcard
  let g : J → Option J := fun j => f (e.symm j)
  have hgfull : missingDirections g = ∅ := by
    rw [missingDirections_eq_empty_iff]
    intro j
    obtain ⟨i, hi⟩ := (missingDirections_eq_empty_iff f).mp hfull j
    exact ⟨e i, by simpa only [g, e.symm_apply_apply] using hi⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_missingDirections_eq_empty g hgfull
  refine ⟨e.trans σ, ?_⟩
  funext i
  have h := congrFun hσ (e i)
  simpa only [g, e.symm_apply_apply, Equiv.trans_apply] using h

omit [DecidableEq I] in
theorem missingDirections_some_equiv (e : I ≃ J) :
    missingDirections (fun i => some (e i)) = ∅ := by
  rw [missingDirections_eq_empty_iff]
  intro j
  exact ⟨e.symm j, by rw [e.apply_symm_apply]⟩

/-- A version with distinct but equally sized factor and direction types. -/
theorem alternating_cube_product_eq_equiv_sum (a : I → R) (b : I → J → R)
    (hcard : Fintype.card I = Fintype.card J) :
    (∑ T ∈ (Finset.univ : Finset J).powerset,
      (-1 : R) ^ T.card * ∏ i, (a i + ∑ j ∈ Finset.univ \ T, b i j)) =
      ∑ e : I ≃ J, ∏ i, b i (e i) := by
  classical
  rw [alternating_cube_product, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun e _ => fun i => some (e i)) ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, missingDirections_some_equiv e⟩
  · intro e _ e' _ h
    apply Equiv.ext
    intro i
    exact Option.some.inj (congrFun h i)
  · intro f hf
    obtain ⟨e, he⟩ := exists_equiv_of_missingDirections_eq_empty f hcard
      (Finset.mem_filter.mp hf).2
    exact ⟨e, Finset.mem_univ _, he.symm⟩
  · intro e _
    simp only [choiceValue]

theorem sum_full_assignments (a : I → R) (b : I → I → R) :
    (∑ f : I → Option I,
      if missingDirections f = ∅ then ∏ i, choiceValue a b i (f i) else 0) =
      ∑ σ : Equiv.Perm I, ∏ i, b i (σ i) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => fun i => some (σ i)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, missingDirections_some_perm σ⟩
  · intro σ _ τ _ h
    apply Equiv.ext
    intro i
    exact Option.some.inj (congrFun h i)
  · intro f hf
    obtain ⟨σ, hσ⟩ := exists_perm_of_missingDirections_eq_empty f (Finset.mem_filter.mp hf).2
    exact ⟨σ, Finset.mem_univ _, hσ.symm⟩
  · intro σ _
    simp only [choiceValue]

/-- Exact mixed difference of a product of affine coordinates: the result
is the permanent of the direction coefficients and is independent of the
basepoint. This includes the empty product and all repeated coordinates. -/
theorem alternating_cube_product_eq_permanent (a : I → R) (b : I → I → R) :
    (∑ T ∈ (Finset.univ : Finset I).powerset,
      (-1 : R) ^ T.card * ∏ i, (a i + ∑ j ∈ Finset.univ \ T, b i j)) =
      ∑ σ : Equiv.Perm I, ∏ i, b i (σ i) := by
  rw [alternating_cube_product, sum_full_assignments]

/-- The basepoint in a full-degree product disappears from its mixed
finite difference without any assumed polynomial identity. -/
theorem alternating_cube_product_independent_basepoint
    (a a' : I → R) (b : I → I → R) :
    (∑ T ∈ (Finset.univ : Finset I).powerset,
      (-1 : R) ^ T.card * ∏ i, (a i + ∑ j ∈ Finset.univ \ T, b i j)) =
    (∑ T ∈ (Finset.univ : Finset I).powerset,
      (-1 : R) ^ T.card * ∏ i, (a' i + ∑ j ∈ Finset.univ \ T, b i j)) := by
  rw [alternating_cube_product_eq_permanent, alternating_cube_product_eq_permanent]

#print axioms mem_missingDirections
#print axioms sum_excludedValue
#print axioms prod_excludedValue
#print axioms cube_product_expansion
#print axioms sum_allowed_exclusions
#print axioms alternating_cube_product
#print axioms missingDirections_eq_empty_iff
#print axioms missingDirections_nonempty_of_card_lt
#print axioms alternating_cube_product_eq_zero_of_card_lt
#print axioms missingDirections_some_perm
#print axioms exists_perm_of_missingDirections_eq_empty
#print axioms exists_equiv_of_missingDirections_eq_empty
#print axioms missingDirections_some_equiv
#print axioms alternating_cube_product_eq_equiv_sum
#print axioms sum_full_assignments
#print axioms alternating_cube_product_eq_permanent
#print axioms alternating_cube_product_independent_basepoint

end
end ReflectedEntropy.PolynomialDifference
