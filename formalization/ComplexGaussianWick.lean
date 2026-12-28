import ComplexGaussianMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Joint mixed moments for the actual finite complex Gaussian ensemble

Each complex coordinate consists of two real standard Gaussian coordinates.
The ensemble is an actual finite product probability measure. The scalar
factorial formula and Fubini give exact joint integrals and integrability.
-/

namespace ReflectedEntropy.ComplexGaussianWick

open MeasureTheory
open GaussianMoments ComplexGaussianMoments
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The genuine independent complex Gaussian coordinate ensemble. -/
noncomputable def complexGaussianEnsemble (ι : Type*) [Fintype ι] :
    Measure (ι → Bool → ℝ) := Measure.pi (fun _ : ι => productGaussian Bool)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (complexGaussianEnsemble ι) := by
  unfold complexGaussianEnsemble
  constructor
  rw [Measure.pi_univ]
  simp

/-- The complex tensor coordinate at index `i`. -/
noncomputable def coordinate {ι : Type*} (x : ι → Bool → ℝ) (i : ι) : ℂ :=
  standardComplexCoordinate (x i)

/-- Every joint Gaussian mixed monomial is genuinely integrable. -/
theorem joint_mixed_integrable (ι : Type*) [Fintype ι] (a b : ι → ℕ) :
    Integrable (fun x => ∏ i, coordinate x i ^ a i * star (coordinate x i) ^ b i)
      (complexGaussianEnsemble ι) := by
  letI : MeasureSpace (Bool → ℝ) := ⟨productGaussian Bool⟩
  letI : IsProbabilityMeasure (volume : Measure (Bool → ℝ)) :=
    inferInstanceAs (IsProbabilityMeasure (productGaussian Bool))
  change Integrable
    (fun x : ι → Bool → ℝ => ∏ i, standardComplexCoordinate (x i) ^ a i *
      star (standardComplexCoordinate (x i)) ^ b i) volume
  exact Integrable.fintype_prod (fun i => standardComplex_integrable_mixed (a i) (b i))

/-- Exact joint moments of all independent complex Gaussian coordinates. -/
theorem joint_mixed_moment (ι : Type*) [Fintype ι] (a b : ι → ℕ) :
    (∫ x, ∏ i, coordinate x i ^ a i * star (coordinate x i) ^ b i
      ∂complexGaussianEnsemble ι) =
      ∏ i, if a i = b i then (Nat.factorial (a i) : ℂ) else 0 := by
  letI : MeasureSpace (Bool → ℝ) := ⟨productGaussian Bool⟩
  letI : IsProbabilityMeasure (volume : Measure (Bool → ℝ)) :=
    inferInstanceAs (IsProbabilityMeasure (productGaussian Bool))
  change (∫ x : ι → Bool → ℝ, ∏ i, standardComplexCoordinate (x i) ^ a i *
    star (standardComplexCoordinate (x i)) ^ b i) = _
  rw [integral_fintype_prod_eq_prod ι (E := fun _ : ι => Bool → ℝ)
    (fun i x => standardComplexCoordinate x ^ a i * star (standardComplexCoordinate x) ^ b i)]
  exact Finset.prod_congr rfl (fun i _ => standardComplex_mixed_moment (a i) (b i))

/-- A joint moment vanishes unless every coordinate has balanced multiplicity. -/
theorem joint_mixed_moment_indicator (ι : Type*) [Fintype ι] (a b : ι → ℕ) :
    (∫ x, ∏ i, coordinate x i ^ a i * star (coordinate x i) ^ b i
      ∂complexGaussianEnsemble ι) =
      if (∀ i, a i = b i) then ∏ i, (Nat.factorial (a i) : ℂ) else 0 := by
  classical
  rw [joint_mixed_moment]
  by_cases hab : ∀ i, a i = b i
  · simp [hab]
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ := not_forall.mp hab
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Multiplicity of a coordinate in a finite replica word. -/
noncomputable def multiplicity {α ι : Type*} [Fintype α] (a : α → ι) (i : ι) : ℕ := by
  classical
  exact Fintype.card {j : α // a j = i}

/-- An actual replica word groups into powers indexed by Gaussian coordinates. -/
theorem replica_word_grouping {α ι : Type*} [Fintype α] [Fintype ι]
    (a : α → ι) (z : ι → ℂ) :
    (∏ j, z (a j)) = ∏ i, z i ^ multiplicity a i := by
  classical
  simpa only [Finset.prod_const, Finset.card_univ, multiplicity] using
    (Fintype.prod_fiberwise' a z).symm

/-- The raw replica product equals its grouped joint mixed monomial. -/
theorem replica_mixed_grouping {α ι : Type*} [Fintype α] [Fintype ι]
    (a b : α → ι) (z : ι → ℂ) :
    ((∏ j, z (a j)) * ∏ j, star (z (b j))) =
      ∏ i, z i ^ multiplicity a i * star (z i) ^ multiplicity b i := by
  rw [replica_word_grouping a z, replica_word_grouping b (fun i => star (z i)),
    Finset.prod_mul_distrib]

/-- Every actual finite replica contraction monomial is integrable. -/
theorem replica_mixed_integrable {α ι : Type*} [Fintype α] [Fintype ι]
    (a b : α → ι) :
    Integrable (fun x => (∏ j, coordinate x (a j)) * ∏ j, star (coordinate x (b j)))
      (complexGaussianEnsemble ι) := by
  have hfun : (fun x => (∏ j, coordinate x (a j)) * ∏ j, star (coordinate x (b j))) =
      fun x => ∏ i, coordinate x i ^ multiplicity a i *
        star (coordinate x i) ^ multiplicity b i := by
    funext x
    exact replica_mixed_grouping a b (coordinate x)
  rw [hfun]
  exact joint_mixed_integrable ι (multiplicity a) (multiplicity b)

/-- Exact arbitrary replica integrals, including repeated tensor entry labels. -/
theorem replica_mixed_moment {α ι : Type*} [Fintype α] [Fintype ι]
    (a b : α → ι) :
    (∫ x, (∏ j, coordinate x (a j)) * ∏ j, star (coordinate x (b j))
      ∂complexGaussianEnsemble ι) =
      ∏ i, if multiplicity a i = multiplicity b i
        then (Nat.factorial (multiplicity a i) : ℂ) else 0 := by
  have hfun : (fun x => (∏ j, coordinate x (a j)) * ∏ j, star (coordinate x (b j))) =
      fun x => ∏ i, coordinate x i ^ multiplicity a i *
        star (coordinate x i) ^ multiplicity b i := by
    funext x
    exact replica_mixed_grouping a b (coordinate x)
  rw [hfun]
  exact joint_mixed_moment ι (multiplicity a) (multiplicity b)

/-- Matching permutations are exactly independent bijections between each
pair of equally labelled replica fibers. This constructs both directions. -/
noncomputable def matchingFiberEquiv {α ι : Type*} (a b : α → ι) :
    {σ : Equiv.Perm α // ∀ j, b (σ j) = a j} ≃
      (∀ i, {j : α // a j = i} ≃ {j : α // b j = i}) := by
  classical
  exact
    { toFun := fun σ i => σ.val.subtypeEquiv (fun j => by rw [σ.property j])
      invFun := fun e => ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
      left_inv := fun σ => by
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

/-- The number of bijections between two finite label fibers, including
the zero count when their cardinalities differ. -/
theorem card_fiber_equiv {α ι : Type*} [Fintype α]
    (a b : α → ι) (i : ι) :
    Fintype.card ({j : α // a j = i} ≃ {j : α // b j = i}) =
      if multiplicity a i = multiplicity b i
        then Nat.factorial (multiplicity a i) else 0 := by
  classical
  change Fintype.card ({j : α // a j = i} ≃ {j : α // b j = i}) =
    if Fintype.card {j : α // a j = i} = Fintype.card {j : α // b j = i}
      then Nat.factorial (Fintype.card {j : α // a j = i}) else 0
  by_cases h : Fintype.card {j : α // a j = i} = Fintype.card {j : α // b j = i}
  · rw [if_pos h]
    exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · rw [if_neg h]
    letI : IsEmpty ({j : α // a j = i} ≃ {j : α // b j = i}) :=
      ⟨fun e => h (Fintype.card_congr e)⟩
    exact Fintype.card_eq_zero

/-- Exact matching-permutation count, proved from the explicit fiber bijection. -/
theorem card_matching_permutations {α ι : Type*} [Fintype α] [Fintype ι]
    (a b : α → ι) :
    Fintype.card {σ : Equiv.Perm α // ∀ j, b (σ j) = a j} =
      ∏ i, if multiplicity a i = multiplicity b i
        then Nat.factorial (multiplicity a i) else 0 := by
  classical
  calc
    _ = Fintype.card (∀ i, {j : α // a j = i} ≃ {j : α // b j = i}) :=
      Fintype.card_congr (matchingFiberEquiv a b)
    _ = ∏ i, Fintype.card ({j : α // a j = i} ≃ {j : α // b j = i}) :=
      Fintype.card_pi
    _ = _ := Finset.prod_congr rfl (fun i _ => card_fiber_equiv a b i)

/-- The Kronecker-delta coefficient of a permutation is its matching indicator. -/
theorem permutation_delta_product {α ι : Type*} [Fintype α]
    (a b : α → ι) (σ : Equiv.Perm α) :
    (∏ j, if b (σ j) = a j then (1 : ℂ) else 0) =
      if (∀ j, b (σ j) = a j) then 1 else 0 := by
  classical
  by_cases h : ∀ j, b (σ j) = a j
  · simp [h]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

/-- The Wick sum counts all label-matching permutations with coefficient one. -/
theorem permutation_wick_sum_eq_card {α ι : Type*} [Fintype α]
    (a b : α → ι) :
    (∑ σ : Equiv.Perm α, ∏ j, if b (σ j) = a j then (1 : ℂ) else 0) =
      (Fintype.card {σ : Equiv.Perm α // ∀ j, b (σ j) = a j} : ℂ) := by
  classical
  simp only [permutation_delta_product, Finset.sum_boole, Fintype.card_subtype]

/-- The actual finite complex Gaussian permutation Wick theorem. Both the
Gaussian integrals and the matching-permutation count are proved above. -/
theorem complexGaussian_wick {α ι : Type*} [Fintype α] [Fintype ι]
    (a b : α → ι) :
    (∫ x, (∏ j, coordinate x (a j)) * ∏ j, star (coordinate x (b j))
      ∂complexGaussianEnsemble ι) =
      ∑ σ : Equiv.Perm α, ∏ j, if b (σ j) = a j then (1 : ℂ) else 0 := by
  classical
  rw [replica_mixed_moment, permutation_wick_sum_eq_card, card_matching_permutations]
  push_cast
  rfl

end ReflectedEntropy.ComplexGaussianWick

#print axioms ReflectedEntropy.ComplexGaussianWick.joint_mixed_integrable
#print axioms ReflectedEntropy.ComplexGaussianWick.joint_mixed_moment
#print axioms ReflectedEntropy.ComplexGaussianWick.joint_mixed_moment_indicator
#print axioms ReflectedEntropy.ComplexGaussianWick.replica_word_grouping
#print axioms ReflectedEntropy.ComplexGaussianWick.replica_mixed_grouping
#print axioms ReflectedEntropy.ComplexGaussianWick.replica_mixed_integrable
#print axioms ReflectedEntropy.ComplexGaussianWick.replica_mixed_moment
#print axioms ReflectedEntropy.ComplexGaussianWick.card_fiber_equiv
#print axioms ReflectedEntropy.ComplexGaussianWick.card_matching_permutations
#print axioms ReflectedEntropy.ComplexGaussianWick.permutation_delta_product
#print axioms ReflectedEntropy.ComplexGaussianWick.permutation_wick_sum_eq_card
#print axioms ReflectedEntropy.ComplexGaussianWick.complexGaussian_wick
