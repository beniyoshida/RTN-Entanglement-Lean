import PolynomialGaussianDifference
import GaussianHermiteTensor
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Coefficient mass of actual Gaussian mixed differences

The coefficients of the actual top mixed difference are counted by
label-preserving bijections. This is a finite combinatorial calculation,
with no assumed norm lower bound.
-/

namespace ReflectedEntropy.GaussianDifferenceNorm

open scoped BigOperators
open GaussianHermiteTensor PolynomialGaussianDifference

noncomputable section

attribute [local instance] Classical.propDecidable

variable {α β ι D : Type*}

/-- Fiber cardinality, independent of a choice of finite enumeration. -/
def labelCount (a : α → ι) (i : ι) : ℕ := Nat.card {j : α // a j = i}

/-- Label-preserving bijections are independent equivalences of fibers,
also when the source and target types differ. -/
def matchingEquivFiberEquiv (a : α → ι) (b : β → ι) :
    {e : α ≃ β // ∀ j, b (e j) = a j} ≃
      (∀ i, {j : α // a j = i} ≃ {j : β // b j = i}) := by
  classical
  exact
    { toFun := fun e i => e.val.subtypeEquiv (fun j => by rw [e.property j])
      invFun := fun e => ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply Equiv.ext
        intro j
        rfl
      right_inv := fun e => by
        funext i
        apply Equiv.ext
        rintro ⟨j, hj⟩
        apply Subtype.ext
        subst i
        rfl }

theorem card_matching_equivs [Fintype α] [Fintype β] [Fintype ι]
    (a : α → ι) (b : β → ι) :
    Nat.card {e : α ≃ β // ∀ j, b (e j) = a j} =
      ∏ i, if labelCount a i = labelCount b i
        then (labelCount a i).factorial else 0 := by
  classical
  simp only [labelCount, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (matchingEquivFiberEquiv a b), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  change Fintype.card ({j : α // a j = i} ≃ {j : β // b j = i}) =
    if Fintype.card {j : α // a j = i} = Fintype.card {j : β // b j = i}
      then (Fintype.card {j : α // a j = i}).factorial else 0
  by_cases h : Fintype.card {j : α // a j = i} = Fintype.card {j : β // b j = i}
  · rw [if_pos h]
    exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · rw [if_neg h]
    letI : IsEmpty ({j : α // a j = i} ≃ {j : β // b j = i}) :=
      ⟨fun e => h (Fintype.card_congr e)⟩
    exact Fintype.card_eq_zero

variable [Fintype ι] [Fintype D] [DecidableEq ι] [DecidableEq D]

/-- Labelled copies of each factor in an ordinary monomial. -/
abbrev Factors (a : ι →₀ ℕ) := (i : ι) × Fin (a i)

def factorFiberEquiv (a : ι →₀ ℕ) (i : ι) :
    {k : Factors a // k.1 = i} ≃ Fin (a i) where
  toFun k := by
    rcases k with ⟨⟨j, n⟩, hj⟩
    change j = i at hj
    subst j
    exact n
  invFun n := ⟨⟨i, n⟩, rfl⟩
  left_inv k := by
    rcases k with ⟨⟨j, n⟩, hj⟩
    change j = i at hj
    subst j
    rfl
  right_inv n := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem multiplicity_factor (a : ι →₀ ℕ) (i : ι) :
    labelCount (fun k : Factors a => k.1) i = a i := by
  rw [labelCount, Nat.card_congr (factorFiberEquiv a i), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The ordinary monomial exponent encoded by a direction word. -/
def wordExponent (w : D → ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (labelCount w)

omit [Fintype D] [DecidableEq ι] [DecidableEq D] in
theorem wordExponent_apply (w : D → ι) (i : ι) :
    wordExponent w i = labelCount w i := rfl

omit [DecidableEq ι] [DecidableEq D] in
theorem wordExponent_degree (w : D → ι) :
    (∑ i, wordExponent w i) = Fintype.card D := by
  simp only [wordExponent_apply, labelCount]
  calc
    _ = Nat.card ((i : ι) × {j : D // w j = i}) := Nat.card_sigma.symm
    _ = _ := by rw [Nat.card_congr (Equiv.sigmaFiberEquiv w), Nat.card_eq_fintype_card]

set_option maxHeartbeats 1000000 in
/-- The indicator appearing in the actual mixed-difference coefficient
counts exactly the label-preserving bijections. -/
theorem indicator_equiv_sum (a : ι →₀ ℕ) (w : D → ι) :
    (∑ e : Factors a ≃ D, if (fun j => (e.symm j).1) = w then (1 : ℝ) else 0) =
      ∏ i, if a i = labelCount w i then ((a i).factorial : ℝ) else 0 := by
  classical
  have hpred (e : Factors a ≃ D) :
      ((fun j => (e.symm j).1) = w) ↔ ∀ k, w (e k) = k.1 := by
    constructor
    · intro h k
      have hk := congrFun h (e k)
      simpa only [e.symm_apply_apply] using hk.symm
    · intro h
      funext j
      simpa only [e.apply_symm_apply] using (h (e.symm j)).symm
  simp_rw [hpred]
  have hcard := card_matching_equivs (fun k : Factors a => k.1) w
  simp_rw [multiplicity_factor] at hcard
  have hsum : (∑ e : Factors a ≃ D,
      if ∀ k, w (e k) = k.1 then (1 : ℝ) else 0) =
        (Nat.card {e : Factors a ≃ D // ∀ k, w (e k) = k.1} : ℝ) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, hcard, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp only [Nat.cast_zero]

theorem indicator_equiv_sum_eq (a : ι →₀ ℕ) (w : D → ι) :
    (∑ e : Factors a ≃ D, if (fun j => (e.symm j).1) = w then (1 : ℝ) else 0) =
      if a = wordExponent w then weight (a : ι → ℕ) else 0 := by
  rw [indicator_equiv_sum]
  by_cases h : a = wordExponent w
  · subst a
    simp [wordExponent_apply, weight]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ labelCount w i := by
      by_contra hn
      apply h
      ext i
      by_contra hne
      exact hn ⟨i, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- An exact coefficient formula: each direction word receives its
ordinary monomial coefficient multiplied by the repeated-factor count. -/
theorem multilinearCoefficient_eq (p : MvPolynomial ι ℝ) (w : D → ι) :
    multilinearCoefficient p w =
      p.coeff (wordExponent w) * weight (wordExponent w : ι → ℕ) := by
  classical
  unfold multilinearCoefficient
  simp_rw [indicator_equiv_sum_eq]
  rw [Finset.sum_eq_single (wordExponent w)]
  · simp
  · intro a _ ha
    simp [ha]
  · intro hnot
    have hcoeff : p.coeff (wordExponent w) = 0 := by
      apply MvPolynomial.not_mem_support_iff.mp
      intro hmem
      exact hnot (Finset.mem_filter.mpr ⟨hmem, wordExponent_degree w⟩)
    simp [hcoeff]

/-- A bijection assigning the labelled factors to direction blocks
encodes exactly its original monomial exponent. -/
def wordOfEquiv (a : ι →₀ ℕ) (e : Factors a ≃ D) : D → ι :=
  fun j => (e.symm j).1

omit [Fintype D] [DecidableEq ι] [DecidableEq D] in
theorem wordExponent_wordOfEquiv (a : ι →₀ ℕ) (e : Factors a ≃ D) :
    wordExponent (wordOfEquiv a e) = a := by
  ext i
  rw [wordExponent_apply, ← multiplicity_factor a i]
  unfold labelCount
  exact (Nat.card_congr (e.subtypeEquiv
    (p := fun k => k.1 = i) (q := fun j => wordOfEquiv a e j = i)
    (fun k => by simp only [wordOfEquiv, e.symm_apply_apply]))).symm

omit [DecidableEq ι] in
theorem weight_ge_one (a : ι → ℕ) : 1 ≤ weight a := by
  unfold weight
  have hnat : 0 < ∏ i, (a i).factorial :=
    Finset.prod_pos (fun i _ => Nat.factorial_pos (a i))
  exact_mod_cast (Nat.succ_le_iff.mpr hnat : 1 ≤ ∏ i, (a i).factorial)

/-- The finite set of ordinary monomials with the required top degree. -/
abbrev TopIndex (p : MvPolynomial ι ℝ) :=
  {a : ι →₀ ℕ // a ∈ p.support.filter (fun a => ∑ i, a i = Fintype.card D)}

def chosenEquiv (p : MvPolynomial ι ℝ) (a : TopIndex (D := D) p) : Factors a.val ≃ D :=
  Fintype.equivOfCardEq (by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using (Finset.mem_filter.mp a.property).2)

def chosenWord (p : MvPolynomial ι ℝ) (a : TopIndex (D := D) p) : D → ι :=
  wordOfEquiv a.val (chosenEquiv p a)

omit [DecidableEq ι] [DecidableEq D] in
theorem wordExponent_chosenWord (p : MvPolynomial ι ℝ) (a : TopIndex (D := D) p) :
    wordExponent (chosenWord p a) = a.val := wordExponent_wordOfEquiv _ _

omit [DecidableEq ι] [DecidableEq D] in
theorem chosenWord_injective (p : MvPolynomial ι ℝ) :
    Function.Injective (chosenWord (D := D) p) := by
  intro a b hab
  apply Subtype.ext
  have h := congrArg wordExponent hab
  simpa only [wordExponent_chosenWord] using h

/-- Each selected coefficient has squared magnitude at least the
corresponding Hermite mass. Repeated factors only strengthen this bound. -/
theorem chosenWord_coefficient_lower (p : MvPolynomial ι ℝ) (a : TopIndex (D := D) p) :
    (p.coeff a.val)^2*weight (a.val : ι → ℕ) ≤ multilinearCoefficient p (chosenWord p a)^2 := by
  rw [multilinearCoefficient_eq, wordExponent_chosenWord, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hweight := weight_ge_one (a.val : ι → ℕ)
  nlinarith

/-- The actual coefficient squared norm of the top mixed difference
dominates the top Hermite squared norm of the original polynomial. -/
theorem coefficient_mass_lower (p : MvPolynomial ι ℝ)
    (hdegree : p.totalDegree ≤ Fintype.card D) :
    topMass p (Fintype.card D) ≤ ∑ w : D → ι, multilinearCoefficient p w^2 := by
  classical
  have hmass : topMass p (Fintype.card D) =
      ∑ a : TopIndex (D := D) p, (p.coeff a.val)^2*weight (a.val : ι → ℕ) := by
    rw [topMass_eq_monomial_sum p _ hdegree]
    exact (Finset.sum_coe_sort _
      (fun a : ι →₀ ℕ => (p.coeff a)^2*weight (a : ι → ℕ))).symm
  rw [hmass]
  apply (Finset.sum_le_sum (fun a _ => chosenWord_coefficient_lower p a)).trans
  have himage : (∑ a : TopIndex (D := D) p,
      multilinearCoefficient p (chosenWord p a)^2) =
        ∑ w ∈ Finset.univ.image (chosenWord (D := D) p), multilinearCoefficient p w^2 := by
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => chosenWord_injective p h
  rw [himage]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

/-- The finite-direction form used by the Gaussian multilinear theorem. -/
theorem coefficient_mass_lower_fin (d : ℕ) (p : MvPolynomial ι ℝ)
    (hdegree : p.totalDegree ≤ d) :
    topMass p d ≤ ∑ w : Fin d → ι, multilinearCoefficient p w^2 := by
  simpa only [Fintype.card_fin] using
    coefficient_mass_lower (D := Fin d) p (by simpa only [Fintype.card_fin] using hdegree)

#print axioms matchingEquivFiberEquiv
#print axioms card_matching_equivs
#print axioms factorFiberEquiv
#print axioms multiplicity_factor
#print axioms wordExponent_apply
#print axioms wordExponent_degree
#print axioms indicator_equiv_sum
#print axioms indicator_equiv_sum_eq
#print axioms multilinearCoefficient_eq
#print axioms wordExponent_wordOfEquiv
#print axioms weight_ge_one
#print axioms wordExponent_chosenWord
#print axioms chosenWord_injective
#print axioms chosenWord_coefficient_lower
#print axioms coefficient_mass_lower
#print axioms coefficient_mass_lower_fin

end
end ReflectedEntropy.GaussianDifferenceNorm
