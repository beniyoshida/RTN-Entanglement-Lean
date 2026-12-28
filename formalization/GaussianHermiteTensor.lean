import GaussianHermite
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite Gaussian Hermite tensor products

The real Hermite polynomials and their tensor products are actual
polynomials evaluated under the finite product Gaussian measure.
Orthogonality and the coefficient squared-norm identity are proved by
univariate Gaussian integration and finite-product Fubini.
-/

namespace ReflectedEntropy.GaussianHermiteTensor

open MeasureTheory Polynomial GaussianMoments
open scoped BigOperators

noncomputable section

/-- The real probabilists' Hermite polynomial, with leading coefficient1. -/
def realHermite (n : ℕ) : Polynomial ℝ :=
  (Polynomial.hermite n).map (Int.castRingHom ℝ)

theorem realHermite_natDegree (n : ℕ) : (realHermite n).natDegree = n := by
  rw [realHermite, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_hermite]

theorem realHermite_coeff_self (n : ℕ) : (realHermite n).coeff n = 1 := by
  simp [realHermite]

theorem realHermite_complex_map (n : ℕ) :
    (realHermite n).map Complex.ofRealHom = GaussianHermite.hermite n := by
  simp only [realHermite, GaussianHermite.hermite, Polynomial.map_map]
  congr 1

theorem realHermite_eval_complex (n : ℕ) (x : ℝ) :
    (((realHermite n).eval x : ℝ) : ℂ) =
      (GaussianHermite.hermite n).eval (x : ℂ) := by
  rw [← realHermite_complex_map, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply Complex.ofRealHom x).symm

theorem realPolynomial_integrable (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x) standardGaussian := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using
      (standardGaussian_integrable_pow n).const_mul c

/-- Actual real Gaussian Hermite orthogonality, including the norm `n!`. -/
theorem realHermite_orthogonality (m n : ℕ) :
    (∫ x : ℝ, (realHermite m).eval x * (realHermite n).eval x ∂standardGaussian) =
      if m = n then (n.factorial : ℝ) else 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.ofReal_mul, realHermite_eval_complex,
    Polynomial.eval_mul, GaussianHermite.expectation, apply_ite Complex.ofReal,
    Complex.ofReal_natCast, Complex.ofReal_zero] using
      GaussianHermite.hermite_orthogonality m n

variable {ι : Type*} [Fintype ι]

/-- An unnormalized Hermite tensor evaluated at a real coordinate vector. -/
def tensor (a : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∏ i, (realHermite (a i)).eval (x i)

/-- The exact squared norm of this tensor. -/
def weight (a : ι → ℕ) : ℝ := ∏ i, (a i).factorial

theorem weight_pos (a : ι → ℕ) : 0 < weight a := by
  unfold weight
  exact Finset.prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos (a i))

theorem tensor_integrable (a : ι → ℕ) :
    Integrable (tensor a) (productGaussian ι) := by
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  change Integrable (fun x : ι → ℝ => ∏ i, (realHermite (a i)).eval (x i))
    (volume : Measure (ι → ℝ))
  exact Integrable.fintype_prod (fun i => realPolynomial_integrable (realHermite (a i)))

theorem tensor_mul_integrable (a b : ι → ℕ) :
    Integrable (fun x => tensor a x * tensor b x) (productGaussian ι) := by
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  have h := Integrable.fintype_prod
    (fun i => realPolynomial_integrable (realHermite (a i) * realHermite (b i)))
  simpa only [Polynomial.eval_mul, Finset.prod_mul_distrib, tensor] using h

/-- Orthogonality for the actual finite Gaussian product measure. -/
theorem tensor_orthogonality (a b : ι → ℕ) :
    (∫ x, tensor a x * tensor b x ∂productGaussian ι) =
      if a = b then weight b else 0 := by
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  have hprod (x : ι → ℝ) : tensor a x*tensor b x =
      ∏ i, (realHermite (a i)).eval (x i)*(realHermite (b i)).eval (x i) := by
    simp only [tensor, Finset.prod_mul_distrib]
  simp_rw [hprod]
  change (∫ x : ι → ℝ,
    ∏ i, (realHermite (a i)).eval (x i)*(realHermite (b i)).eval (x i)) = _
  rw [integral_fintype_prod_eq_prod ι (E := fun _ : ι => ℝ)
    (fun i x => (realHermite (a i)).eval x*(realHermite (b i)).eval x)]
  change (∏ i, ∫ x : ℝ, (realHermite (a i)).eval x*(realHermite (b i)).eval x
    ∂standardGaussian) = _
  simp_rw [realHermite_orthogonality]
  classical
  by_cases hab : a = b
  · subst a
    simp [weight]
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- A finite real Hermite expansion. -/
def expansion (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a ∈ s, c a * tensor a x

theorem expansion_integrable (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    Integrable (expansion s c) (productGaussian ι) := by
  exact integrable_finset_sum s (fun a _ => (tensor_integrable a).const_mul (c a))

theorem expansion_mul_integrable (s t : Finset (ι → ℕ))
    (c d : (ι → ℕ) → ℝ) :
    Integrable (fun x => expansion s c x * expansion t d x) (productGaussian ι) := by
  simp only [expansion, Finset.sum_mul, Finset.mul_sum]
  apply integrable_finset_sum
  intro a _
  apply integrable_finset_sum
  intro b _
  convert (tensor_mul_integrable b a).const_mul (c b * d a) using 1
  funext x
  ring

/-- Actual Gaussian pairing of two finite Hermite expansions. -/
theorem expansion_pairing (s : Finset (ι → ℕ)) (c d : (ι → ℕ) → ℝ) :
    (∫ x, expansion s c x * expansion s d x ∂productGaussian ι) =
      ∑ a ∈ s, c a * d a * weight a := by
  classical
  simp only [expansion, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum s (fun b _ => by
    convert (tensor_mul_integrable b a).const_mul (c b*d a) using 1
    funext x
    ring))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finset_sum _ (fun b _ => by
    convert (tensor_mul_integrable b a).const_mul (c b*d a) using 1
    funext x
    ring)]
  have hterm : ∀ b, (∫ x, c b * tensor b x * (d a * tensor a x)
      ∂productGaussian ι) = c b*d a*(if b = a then weight a else 0) := by
    intro b
    calc
      _ = ∫ x, (c b*d a)*(tensor b x*tensor a x) ∂productGaussian ι := by
        congr 1
        funext x
        ring
      _ = _ := by rw [integral_const_mul, tensor_orthogonality]
  simp_rw [hterm]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · exact fun h => (h ha).elim

/-- The coefficient squared-norm identity, proved for the actual Gaussian
integral, with no orthogonality assumption. -/
theorem expansion_squared_norm (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    (∫ x, expansion s c x ^ 2 ∂productGaussian ι) =
      ∑ a ∈ s, c a ^ 2 * weight a := by
  simpa only [pow_two] using expansion_pairing s c c

/-- Bounded-degree univariate Hermite span. -/
def realSpan (N : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin (N+1) => realHermite k)

theorem realSpan_mono {m n : ℕ} (hmn : m ≤ n) : realSpan m ≤ realSpan n := by
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k, lt_of_lt_of_le k.isLt (Nat.add_le_add_right hmn 1)⟩, rfl⟩

/-- Triangularity with leading coefficient1 proves completeness, preserving
the degree bound. No Hermite expansion is assumed. -/
theorem realPolynomial_mem_realSpan (N : ℕ) (p : Polynomial ℝ)
    (hdegree : p.natDegree ≤ N) : p ∈ realSpan N := by
  induction N using Nat.strong_induction_on generalizing p with
  | h N ih =>
    by_cases hp : p = 0
    · subst p
      exact Submodule.zero_mem _
    by_cases hlt : p.natDegree < N
    · exact realSpan_mono (Nat.le_of_lt hlt) (ih _ hlt p le_rfl)
    have hdeg : p.natDegree = N := le_antisymm hdegree (Nat.le_of_not_lt hlt)
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hreg : IsSMulRegular ℝ p.leadingCoeff := by
      intro x y hxy
      exact mul_left_cancel₀ hlc hxy
    have hHermite : (realHermite N).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, realHermite_natDegree, realHermite_coeff_self]
    have hHermite_ne : realHermite N ≠ 0 := by
      intro hzero
      have h := realHermite_coeff_self N
      rw [hzero, Polynomial.coeff_zero] at h
      exact zero_ne_one h
    have hheaddeg : p.degree = (p.leadingCoeff • realHermite N).degree := by
      rw [Polynomial.degree_smul_of_smul_regular _ hreg,
        Polynomial.degree_eq_natDegree hp, hdeg,
        Polynomial.degree_eq_natDegree hHermite_ne, realHermite_natDegree]
    have hheadlc : p.leadingCoeff = (p.leadingCoeff • realHermite N).leadingCoeff := by
      rw [Polynomial.leadingCoeff_smul_of_smul_regular _ hreg, hHermite, smul_eq_mul, mul_one]
    have hheadmem : p.leadingCoeff • realHermite N ∈ realSpan N :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨N, Nat.lt_succ_self N⟩, rfl⟩)
    by_cases htail : p - p.leadingCoeff • realHermite N = 0
    · exact sub_eq_zero.mp htail ▸ hheadmem
    have htaildegree : (p - p.leadingCoeff • realHermite N).natDegree < N := by
      apply (Polynomial.natDegree_lt_iff_degree_lt htail).mpr
      simpa only [Polynomial.degree_eq_natDegree hp, hdeg] using
        Polynomial.degree_sub_lt hheaddeg hp hheadlc
    have htailmem : p - p.leadingCoeff • realHermite N ∈ realSpan N :=
      realSpan_mono (Nat.le_of_lt htaildegree) (ih _ htaildegree _ le_rfl)
    simpa only [sub_add_cancel] using Submodule.add_mem _ htailmem hheadmem

/-- Every ordinary monomial has a finite Hermite expansion using degrees
at most its own degree. -/
theorem power_hermite_expansion (n : ℕ) :
    ∃ c : Fin (n+1) → ℝ, ∀ x : ℝ,
      x^n = ∑ k, c k * (realHermite k).eval x := by
  have hmem := realPolynomial_mem_realSpan n (Polynomial.X^n) (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨c, fun x => ?_⟩
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) hc
  simpa only [Polynomial.eval_finset_sum, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_pow, Polynomial.eval_X] using h.symm

/-- Multi-indices allowed by a total-degree bound. -/
def BoundedIndex (d : ℕ) := {a : ι → ℕ // ∑ i, a i ≤ d}

/-- The degree-bounded span of evaluated tensor Hermite polynomials. -/
def tensorSpan (d : ℕ) : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun a : BoundedIndex (ι := ι) d => tensor a.val)

theorem monomial_mem_tensorSpan (a : ι → ℕ) (d : ℕ) (hdegree : ∑ i, a i ≤ d) :
    (fun x : ι → ℝ => ∏ i, x i ^ a i) ∈ tensorSpan d := by
  classical
  choose c hc using fun i : ι => power_hermite_expansion (a i)
  have hexpand : (fun x : ι → ℝ => ∏ i, x i ^ a i) =
      ∑ j : (i : ι) → Fin (a i+1),
        (∏ i, c i (j i)) • tensor (fun i => (j i : ℕ)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hc]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.prod_mul_distrib, tensor]
  rw [hexpand]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨⟨fun i => (j i : ℕ), ?_⟩, rfl⟩
  exact (Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (j i).isLt)).trans hdegree

/-- Every actual finite-variable polynomial lies in the Hermite tensor
span at its own total degree. -/
theorem mvPolynomial_mem_tensorSpan (p : MvPolynomial ι ℝ) :
    (fun x : ι → ℝ => MvPolynomial.eval x p) ∈ tensorSpan p.totalDegree := by
  classical
  have hexpand : (fun x : ι → ℝ => MvPolynomial.eval x p) =
      ∑ a ∈ p.support, p.coeff a • (fun x : ι → ℝ => ∏ i, x i^a i) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_eq']
  rw [hexpand]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  apply monomial_mem_tensorSpan
  have h := MvPolynomial.le_totalDegree ha
  rwa [Finsupp.sum_fintype] at h
  intro i
  rfl

/-- Degree-controlled Hermite completeness for every `MvPolynomial`.
The coefficients are finitely supported; no representation hypothesis is
needed. -/
theorem mvPolynomial_hermite_expansion (p : MvPolynomial ι ℝ) :
    ∃ c : BoundedIndex (ι := ι) p.totalDegree →₀ ℝ,
      ∀ x : ι → ℝ, MvPolynomial.eval x p =
        c.sum (fun a r => r * tensor a.val x) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (mvPolynomial_mem_tensorSpan p)
  refine ⟨c, fun x => ?_⟩
  have h := congrArg (fun f : (ι → ℝ) → ℝ => f x) hc
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using h.symm

/-- Actual finite Hermite coefficients of an arbitrary multivariate
polynomial. Their characterization by Gaussian integration is proved
below, so the initial choice does not affect their values. -/
def hermiteCoefficients (p : MvPolynomial ι ℝ) : (ι → ℕ) →₀ ℝ :=
  (Classical.choose (mvPolynomial_hermite_expansion p)).embDomain
    (Function.Embedding.subtype _)

theorem eval_eq_hermite_sum (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x p =
      (hermiteCoefficients p).sum (fun a r => r*tensor a x) := by
  simpa only [hermiteCoefficients, Finsupp.sum_embDomain,
    Function.Embedding.subtype_apply] using
      Classical.choose_spec (mvPolynomial_hermite_expansion p) x

/-- No Hermite coefficient above the polynomial's total degree is used. -/
theorem hermiteCoefficients_degree (p : MvPolynomial ι ℝ) (a : ι → ℕ)
    (ha : a ∈ (hermiteCoefficients p).support) : ∑ i, a i ≤ p.totalDegree := by
  classical
  rw [hermiteCoefficients, Finsupp.support_embDomain] at ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
  exact b.property

theorem hermiteCoefficients_eq_zero_of_degree_lt (p : MvPolynomial ι ℝ)
    (a : ι → ℕ) (ha : p.totalDegree < ∑ i, a i) : hermiteCoefficients p a = 0 := by
  apply Finsupp.not_mem_support_iff.mp
  intro hmem
  exact (not_le_of_gt ha) (hermiteCoefficients_degree p a hmem)

theorem mvPolynomial_integrable (p : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x p) (productGaussian ι) := by
  have heq : (fun x => MvPolynomial.eval x p) =
      expansion (hermiteCoefficients p).support (hermiteCoefficients p) := by
    funext x
    exact eval_eq_hermite_sum p x
  rw [heq]
  exact expansion_integrable _ _

theorem mvPolynomial_mul_integrable (p q : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x p * MvPolynomial.eval x q)
      (productGaussian ι) := by
  simpa only [← map_mul] using mvPolynomial_integrable (p*q)

/-- The exact Hermite coefficient identity for the actual Gaussian
squared norm of every finite multivariate polynomial. -/
theorem mvPolynomial_squared_norm (p : MvPolynomial ι ℝ) :
    (∫ x, MvPolynomial.eval x p ^ 2 ∂productGaussian ι) =
      (hermiteCoefficients p).sum (fun a r => r^2*weight a) := by
  have heq : (fun x => MvPolynomial.eval x p) =
      expansion (hermiteCoefficients p).support (hermiteCoefficients p) := by
    funext x
    exact eval_eq_hermite_sum p x
  simp_rw [show ∀ x, MvPolynomial.eval x p =
    expansion (hermiteCoefficients p).support (hermiteCoefficients p) x from
      fun x => congrFun heq x]
  exact expansion_squared_norm _ _

/-- Coefficient extraction by actual Gaussian pairing; in particular the
chosen Hermite coefficients are canonical. -/
theorem hermiteCoefficients_mul_weight (p : MvPolynomial ι ℝ) (b : ι → ℕ) :
    hermiteCoefficients p b * weight b =
      ∫ x, MvPolynomial.eval x p * tensor b x ∂productGaussian ι := by
  classical
  simp_rw [eval_eq_hermite_sum, Finsupp.sum, Finset.sum_mul]
  rw [integral_finset_sum _ (fun a _ => by
    convert (tensor_mul_integrable a b).const_mul (hermiteCoefficients p a) using 1
    funext x
    ring)]
  have hterm (a : ι → ℕ) :
      (∫ x, hermiteCoefficients p a * tensor a x * tensor b x ∂productGaussian ι) =
        hermiteCoefficients p a * (if a = b then weight b else 0) := by
    rw [show (fun x => hermiteCoefficients p a * tensor a x * tensor b x) =
      (fun x => hermiteCoefficients p a * (tensor a x * tensor b x)) by
        funext x
        ring, integral_const_mul, tensor_orthogonality]
  simp_rw [hterm]
  symm
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    simp [hab]
  · intro hb
    simp [Finsupp.not_mem_support_iff.mp hb]

theorem hermiteCoefficients_eq_integral (p : MvPolynomial ι ℝ) (b : ι → ℕ) :
    hermiteCoefficients p b =
      (∫ x, MvPolynomial.eval x p * tensor b x ∂productGaussian ι) / weight b := by
  exact (eq_div_iff (ne_of_gt (weight_pos b))).mpr (hermiteCoefficients_mul_weight p b)

/-- A monomial of degree at most n pairs with H_n only in degree n. -/
theorem power_realHermite_pairing (d n : ℕ) (hdn : d ≤ n) :
    (∫ x : ℝ, x^d*(realHermite n).eval x ∂standardGaussian) =
      if d = n then (n.factorial : ℝ) else 0 := by
  have hcomplex : GaussianHermite.expectation
      (GaussianHermite.hermite n * Polynomial.X^d) =
        if d = n then (n.factorial : ℂ) else 0 := by
    rw [GaussianHermite.hermite_integration_by_parts]
    by_cases heq : d = n
    · subst d
      rw [if_pos rfl, Polynomial.iterate_derivative_X_pow_eq_C_mul]
      simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
        GaussianHermite.expectation_C]
    · rw [if_neg heq, Polynomial.iterate_derivative_eq_zero
        (by rw [Polynomial.natDegree_X_pow]; omega)]
      simp [GaussianHermite.expectation]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [GaussianHermite.expectation, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_mul, Complex.ofReal_pow,
    realHermite_eval_complex, apply_ite Complex.ofReal,
    Complex.ofReal_natCast, Complex.ofReal_zero, mul_comm] using hcomplex

theorem monomial_mul_tensor_integrable (d a : ι → ℕ) :
    Integrable (fun x : ι → ℝ => (∏ i, x i^d i)*tensor a x)
      (productGaussian ι) := by
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  have h := Integrable.fintype_prod
    (fun i => realPolynomial_integrable (Polynomial.X^d i * realHermite (a i)))
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.prod_mul_distrib, tensor] using h

/-- At the top total degree, monomial/Hermite pairing is diagonal. The
other monomial degrees may exceed individual Hermite indices; the proof
uses the one coordinate which must then have lower degree. -/
theorem monomial_tensor_pairing_top (d a : ι → ℕ)
    (hdegree : ∑ i, d i ≤ ∑ i, a i) :
    (∫ x : ι → ℝ, (∏ i, x i^d i)*tensor a x ∂productGaussian ι) =
      if d = a then weight a else 0 := by
  classical
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  have hprod (x : ι → ℝ) : (∏ i, x i^d i)*tensor a x =
      ∏ i, x i^d i*(realHermite (a i)).eval (x i) := by
    simp only [tensor, Finset.prod_mul_distrib]
  simp_rw [hprod]
  change (∫ x : ι → ℝ, ∏ i, x i^d i*(realHermite (a i)).eval (x i)) = _
  rw [integral_fintype_prod_eq_prod ι (E := fun _ : ι => ℝ)
    (fun i x => x^d i*(realHermite (a i)).eval x)]
  change (∏ i, ∫ x : ℝ, x^d i*(realHermite (a i)).eval x ∂standardGaussian) = _
  by_cases heq : d = a
  · subst d
    simp [power_realHermite_pairing _ _ le_rfl, weight]
  · rw [if_neg heq]
    have hcoordinate : ∃ i, d i < a i := by
      by_contra hnot
      have hcoordle : ∀ i, a i ≤ d i :=
        fun i => Nat.le_of_not_lt (fun hi => hnot ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
      have hstrict : a i < d i := by have := hcoordle i; omega
      have hsum : (∑ i, a i) < ∑ i, d i :=
        Finset.sum_lt_sum (fun i _ => hcoordle i) ⟨i, Finset.mem_univ i, hstrict⟩
      exact (not_lt_of_ge hdegree) hsum
    obtain ⟨i, hi⟩ := hcoordinate
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [power_realHermite_pairing _ _ hi.le, if_neg (ne_of_lt hi)]

/-- At the highest degree, actual Hermite coefficients equal ordinary
monomial coefficients, including the zero case above the degree. -/
theorem hermiteCoefficients_top (p : MvPolynomial ι ℝ) (a : ι →₀ ℕ)
    (hdegree : p.totalDegree ≤ ∑ i, a i) :
    hermiteCoefficients p a = p.coeff a := by
  classical
  apply mul_right_cancel₀ (ne_of_gt (weight_pos (a : ι → ℕ)))
  rw [hermiteCoefficients_mul_weight]
  have hexpand : (fun x : ι → ℝ => MvPolynomial.eval x p * tensor a x) =
      fun x => ∑ d ∈ p.support, p.coeff d * ((∏ i, x i^d i)*tensor a x) := by
    funext x
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hexpand, integral_finset_sum _ (fun (d : ι →₀ ℕ) _ =>
    (monomial_mul_tensor_integrable d a).const_mul (p.coeff d))]
  have hterm (d : ι →₀ ℕ) (hd : d ∈ p.support) :
      (∫ x, p.coeff d * ((∏ i, x i^d i)*tensor a x) ∂productGaussian ι) =
        p.coeff d*(if d = a then weight a else 0) := by
    rw [integral_const_mul]
    have hbound : (∑ i, d i) ≤ ∑ i, a i := by
      apply le_trans _ hdegree
      have h := MvPolynomial.le_totalDegree hd
      rwa [Finsupp.sum_fintype] at h
      intro i
      rfl
    rw [monomial_tensor_pairing_top d a hbound]
    congr 1
    simp only [Finsupp.ext_iff, funext_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single a]
  · simp
  · intro d _ hda
    simp [hda]
  · intro ha
    simp [MvPolynomial.not_mem_support_iff.mp ha]

/-- Embed a univariate polynomial into the selected multivariate
coordinate, retaining its actual polynomial structure. -/
def coordinatePolynomial (i : ι) (p : Polynomial ℝ) : MvPolynomial ι ℝ :=
  ∑ n ∈ p.support, MvPolynomial.C (p.coeff n) * MvPolynomial.X i ^ n

omit [Fintype ι] in
theorem coordinatePolynomial_eval (i : ι) (p : Polynomial ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (coordinatePolynomial i p) = p.eval (x i) := by
  simp only [coordinatePolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    map_pow, MvPolynomial.eval_X, Polynomial.eval_eq_sum, Polynomial.sum]

omit [Fintype ι] in
theorem coordinatePolynomial_totalDegree (i : ι) (p : Polynomial ℝ) :
    (coordinatePolynomial i p).totalDegree ≤ p.natDegree := by
  unfold coordinatePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
  exact Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hn)

/-- The tensor Hermite polynomial itself, before evaluation. -/
def tensorPolynomial (a : ι → ℕ) : MvPolynomial ι ℝ :=
  ∏ i, coordinatePolynomial i (realHermite (a i))

theorem tensorPolynomial_eval (a : ι → ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x (tensorPolynomial a) = tensor a x := by
  simp only [tensorPolynomial, map_prod, coordinatePolynomial_eval, tensor]

theorem tensorPolynomial_totalDegree (a : ι → ℕ) :
    (tensorPolynomial a).totalDegree ≤ ∑ i, a i := by
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  exact Finset.sum_le_sum (fun i _ => by
    simpa only [realHermite_natDegree] using
      coordinatePolynomial_totalDegree i (realHermite (a i)))

/-- Hermite truncation is an actual multivariate polynomial. -/
def truncate (p : MvPolynomial ι ℝ) (k : ℕ) : MvPolynomial ι ℝ :=
  ∑ a ∈ (hermiteCoefficients p).support.filter (fun a => ∑ i, a i ≤ k),
    MvPolynomial.C (hermiteCoefficients p a) * tensorPolynomial a

theorem truncate_totalDegree (p : MvPolynomial ι ℝ) (k : ℕ) :
    (truncate p k).totalDegree ≤ k := by
  classical
  unfold truncate
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact (tensorPolynomial_totalDegree a).trans (Finset.mem_filter.mp ha).2

theorem truncate_eval (p : MvPolynomial ι ℝ) (k : ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x (truncate p k) =
      expansion ((hermiteCoefficients p).support.filter (fun a => ∑ i, a i ≤ k))
        (hermiteCoefficients p) x := by
  simp only [truncate, map_sum, map_mul, MvPolynomial.eval_C, tensorPolynomial_eval,
    expansion]

theorem truncate_error_eval (p : MvPolynomial ι ℝ) (k : ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x p - MvPolynomial.eval x (truncate p k) =
      expansion ((hermiteCoefficients p).support.filter (fun a => k < ∑ i, a i))
        (hermiteCoefficients p) x := by
  classical
  rw [eval_eq_hermite_sum, truncate_eval, Finsupp.sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (hermiteCoefficients p).support
    (fun a => ∑ i, a i ≤ k) (fun a => hermiteCoefficients p a*tensor a x)
  simp only [not_le] at hsplit
  exact sub_eq_iff_eq_add.mpr (by simpa only [expansion, add_comm] using hsplit.symm)

/-- Exact Gaussian L2 error of the actual lower-degree Hermite truncation. -/
theorem truncate_error_squared_norm (p : MvPolynomial ι ℝ) (k : ℕ) :
    (∫ x, (MvPolynomial.eval x p - MvPolynomial.eval x (truncate p k))^2
      ∂productGaussian ι) =
        ∑ a ∈ (hermiteCoefficients p).support.filter (fun a => k < ∑ i, a i),
          hermiteCoefficients p a ^ 2 * weight a := by
  simp_rw [truncate_error_eval]
  exact expansion_squared_norm _ _

/-- The Gaussian squared norm of the degree-d Hermite component. -/
def topMass (p : MvPolynomial ι ℝ) (d : ℕ) : ℝ :=
  ∑ a ∈ (hermiteCoefficients p).support.filter (fun a => ∑ i, a i = d),
    hermiteCoefficients p a ^ 2 * weight a

theorem topMass_nonneg (p : MvPolynomial ι ℝ) (d : ℕ) : 0 ≤ topMass p d := by
  classical
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (sq_nonneg _) (weight_pos a).le)

/-- Removing the top degree from a degree-at-most-d polynomial leaves a
degree-at-most-(d-1) polynomial and loses exactly its top Hermite mass. -/
theorem truncate_error_squared_norm_top (p : MvPolynomial ι ℝ) (d : ℕ)
    (hd : 0 < d) (hdegree : p.totalDegree ≤ d) :
    (∫ x, (MvPolynomial.eval x p - MvPolynomial.eval x (truncate p (d-1)))^2
      ∂productGaussian ι) = topMass p d := by
  classical
  rw [truncate_error_squared_norm]
  unfold topMass
  congr 1
  apply Finset.filter_congr
  intro a ha
  have habound := (hermiteCoefficients_degree p a ha).trans hdegree
  omega

/-- The retained Hermite mass is the actual squared norm of truncation. -/
theorem truncate_squared_norm (p : MvPolynomial ι ℝ) (k : ℕ) :
    (∫ x, MvPolynomial.eval x (truncate p k)^2 ∂productGaussian ι) =
      ∑ a ∈ (hermiteCoefficients p).support.filter (fun a => ∑ i, a i ≤ k),
        hermiteCoefficients p a^2*weight a := by
  simp_rw [truncate_eval]
  exact expansion_squared_norm _ _

/-- Pythagoras for the actual polynomial and its Hermite truncation. -/
theorem truncate_squared_norm_add_error (p : MvPolynomial ι ℝ) (k : ℕ) :
    (∫ x, MvPolynomial.eval x (truncate p k)^2 ∂productGaussian ι) +
      (∫ x, (MvPolynomial.eval x p-MvPolynomial.eval x (truncate p k))^2
        ∂productGaussian ι) =
          ∫ x, MvPolynomial.eval x p^2 ∂productGaussian ι := by
  classical
  rw [truncate_squared_norm, truncate_error_squared_norm, mvPolynomial_squared_norm]
  simpa only [Finsupp.sum, not_le] using
    Finset.sum_filter_add_sum_filter_not (hermiteCoefficients p).support
      (fun a => ∑ i, a i ≤ k) (fun a => hermiteCoefficients p a^2*weight a)

theorem truncate_squared_norm_eq_full_sub_top (p : MvPolynomial ι ℝ) (d : ℕ)
    (hd : 0 < d) (hdegree : p.totalDegree ≤ d) :
    (∫ x, MvPolynomial.eval x (truncate p (d-1))^2 ∂productGaussian ι) =
      (∫ x, MvPolynomial.eval x p^2 ∂productGaussian ι) - topMass p d := by
  have h := truncate_squared_norm_add_error p (d-1)
  rw [truncate_error_squared_norm_top p d hd hdegree] at h
  exact eq_sub_of_add_eq h

/-- Top Hermite mass equals the weighted sum of the ordinary top-degree
monomial coefficients. This supplies the coefficient bridge to the
Gaussian finite-difference calculation. -/
theorem topMass_eq_monomial_sum (p : MvPolynomial ι ℝ) (d : ℕ)
    (hdegree : p.totalDegree ≤ d) :
    topMass p d =
      ∑ a ∈ p.support.filter (fun a => ∑ i, a i = d),
        (p.coeff a)^2*weight (a : ι → ℕ) := by
  classical
  let emb : (ι →₀ ℕ) ↪ (ι → ℕ) :=
    ⟨fun a => a, by intro a b hab; ext i; exact congrFun hab i⟩
  have hsets : (hermiteCoefficients p).support.filter (fun a => ∑ i, a i = d) =
      (p.support.filter (fun a => ∑ i, a i = d)).map emb := by
    ext a
    constructor
    · intro ha
      obtain ⟨hasupp, hadegree⟩ := Finset.mem_filter.mp ha
      let b : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm a
      have hbtop : hermiteCoefficients p b = p.coeff b :=
        hermiteCoefficients_top p b (by simpa only [b, Finsupp.coe_equivFunOnFinite_symm,
          hadegree] using hdegree)
      apply Finset.mem_map.mpr
      refine ⟨b, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · apply MvPolynomial.mem_support_iff.mpr
        rw [← hbtop]
        exact Finsupp.mem_support_iff.mp hasupp
      · exact hadegree
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨hbsupp, hbdegree⟩ := Finset.mem_filter.mp hb
      apply Finset.mem_filter.mpr
      refine ⟨?_, hbdegree⟩
      apply Finsupp.mem_support_iff.mpr
      change hermiteCoefficients p b ≠ 0
      rw [hermiteCoefficients_top p b (by rw [hbdegree]; exact hdegree)]
      exact MvPolynomial.mem_support_iff.mp hbsupp
  unfold topMass
  rw [hsets, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  change hermiteCoefficients p a^2*weight (a : ι → ℕ) = _
  rw [hermiteCoefficients_top p a
    (by rw [(Finset.mem_filter.mp ha).2]; exact hdegree)]

#print axioms realHermite_natDegree
#print axioms realHermite_coeff_self
#print axioms realHermite_complex_map
#print axioms realHermite_eval_complex
#print axioms realPolynomial_integrable
#print axioms realHermite_orthogonality
#print axioms weight_pos
#print axioms tensor_integrable
#print axioms tensor_mul_integrable
#print axioms tensor_orthogonality
#print axioms expansion_integrable
#print axioms expansion_mul_integrable
#print axioms expansion_pairing
#print axioms expansion_squared_norm
#print axioms realSpan_mono
#print axioms realPolynomial_mem_realSpan
#print axioms power_hermite_expansion
#print axioms monomial_mem_tensorSpan
#print axioms mvPolynomial_mem_tensorSpan
#print axioms mvPolynomial_hermite_expansion
#print axioms eval_eq_hermite_sum
#print axioms hermiteCoefficients_degree
#print axioms hermiteCoefficients_eq_zero_of_degree_lt
#print axioms mvPolynomial_integrable
#print axioms mvPolynomial_mul_integrable
#print axioms mvPolynomial_squared_norm
#print axioms hermiteCoefficients_mul_weight
#print axioms hermiteCoefficients_eq_integral
#print axioms power_realHermite_pairing
#print axioms monomial_mul_tensor_integrable
#print axioms monomial_tensor_pairing_top
#print axioms hermiteCoefficients_top
#print axioms coordinatePolynomial_eval
#print axioms coordinatePolynomial_totalDegree
#print axioms tensorPolynomial_eval
#print axioms tensorPolynomial_totalDegree
#print axioms truncate_totalDegree
#print axioms truncate_eval
#print axioms truncate_error_eval
#print axioms truncate_error_squared_norm
#print axioms topMass_nonneg
#print axioms truncate_error_squared_norm_top
#print axioms truncate_squared_norm
#print axioms truncate_squared_norm_add_error
#print axioms truncate_squared_norm_eq_full_sub_top
#print axioms topMass_eq_monomial_sum

end
end ReflectedEntropy.GaussianHermiteTensor
