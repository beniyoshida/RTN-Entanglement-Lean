import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-!
# Genuine Gaussian integral moments

The integrals in this file are with respect to mathlib's actual Gaussian
probability measure. The moment recurrence is derived by differentiating its
proved moment generating function; a Wick expansion is not a hypothesis.
Complex Gaussian contractions and tensor index-loop identities are separate.
-/

namespace ReflectedEntropy.GaussianMoments

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

/-- Standard real Gaussian probability measure. -/
noncomputable def standardGaussian : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure standardGaussian := by
  unfold standardGaussian
  infer_instance

/-- The actual Gaussian moment generating function. -/
theorem standardGaussian_mgf (t : ℝ) :
    mgf id standardGaussian t = Real.exp (t ^ 2 / 2) := by
  simpa [standardGaussian] using
    mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1)
      (by simp) t

/-- Exponential integrability holds for every real parameter. -/
theorem standardGaussian_integrableExpSet :
    integrableExpSet id standardGaussian = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true]
  exact mgf_pos_iff.mp (by rw [standardGaussian_mgf]; positivity)

/-- All powers are genuinely integrable under the Gaussian measure. -/
theorem standardGaussian_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) standardGaussian := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := id)
  simp [standardGaussian_integrableExpSet]

/-- Gaussian moments are derivatives of its explicit MGF. -/
theorem standardGaussian_moment_eq_derivative (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂standardGaussian) =
      iteratedDeriv n (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 := by
  calc
    _ = iteratedDeriv n (mgf id standardGaussian) 0 := by
      simpa using (iteratedDeriv_mgf_zero (X := id) (μ := standardGaussian)
        (by simp [standardGaussian_integrableExpSet]) n).symm
    _ = _ := by
      congr 2
      funext t
      exact standardGaussian_mgf t

/-- The special Leibniz identity for multiplication by the coordinate. -/
theorem iteratedDeriv_coordinate_mul (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f)
    (n : ℕ) :
    iteratedDeriv (n + 1) (fun t => t * f t) = fun t =>
      t * iteratedDeriv (n + 1) f t + (n + 1 : ℝ) * iteratedDeriv n f t := by
  have hdiff (k : ℕ) : Differentiable ℝ (iteratedDeriv k f) :=
    hf.differentiable_iteratedDeriv k (by simp)
  induction n with
  | zero =>
    ext t
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [deriv_mul (c := fun x : ℝ => x) (d := f)
      (differentiableAt_id) (hf.differentiable (by simp) t)]
    simp only [deriv_id'', one_mul, Nat.cast_zero, zero_add]
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    rw [deriv_add]
    · rw [deriv_mul (c := fun x : ℝ => x) (d := iteratedDeriv (n + 1) f)
        differentiableAt_id (hdiff (n + 1) t),
        deriv_const_mul _ (hdiff n t)]
      simp only [deriv_id'', one_mul, ← iteratedDeriv_succ, Nat.cast_add, Nat.cast_one]
      ring
    · exact differentiableAt_id.mul (hdiff (n + 1) t)
    · exact (hdiff n t).const_mul _

/-- The MGF differential equation yields the exact two-step recurrence. -/
theorem standardGaussian_moment_recurrence (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂standardGaussian) =
      (n + 1 : ℝ) * ∫ x : ℝ, x ^ n ∂standardGaussian := by
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2)
  have hf : ContDiff ℝ ⊤ f := ((contDiff_id.pow 2).div_const 2).exp
  have hderiv : deriv f = fun t => t * f t := by
    ext t
    have H := ((hasDerivAt_id t).pow 2 |>.div_const 2).exp
    convert H.deriv using 1
    simp [f]
    ring
  rw [standardGaussian_moment_eq_derivative, standardGaussian_moment_eq_derivative]
  change iteratedDeriv (n + 1 + 1) f 0 = _
  rw [iteratedDeriv_succ', hderiv, iteratedDeriv_coordinate_mul f hf]
  simp [f]

/-- The zeroth moment is one. -/
theorem standardGaussian_moment_zero :
    (∫ x : ℝ, x ^ (0 : ℕ) ∂standardGaussian) = 1 := by simp

/-- The first moment vanishes, proved from the actual MGF. -/
theorem standardGaussian_moment_one :
    (∫ x : ℝ, x ^ (1 : ℕ) ∂standardGaussian) = 0 := by
  rw [standardGaussian_moment_eq_derivative]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have H := ((hasDerivAt_id (0 : ℝ)).pow 2 |>.div_const 2).exp
  simpa using H.deriv

/-- Every odd Gaussian integral moment vanishes. -/
theorem standardGaussian_moment_odd (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n + 1) ∂standardGaussian) = 0 := by
  induction n with
  | zero => simpa using standardGaussian_moment_one
  | succ n ih =>
    have h : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [h, standardGaussian_moment_recurrence, ih, mul_zero]

/-- Every even moment is the product of the first odd positive integers. -/
theorem standardGaussian_moment_even (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂standardGaussian) =
      ∏ j ∈ Finset.range n, (2 * j + 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 * (n + 1) = (2 * n) + 2 := by omega
    rw [h, standardGaussian_moment_recurrence, ih, Finset.prod_range_succ]
    push_cast
    ring

/-- Explicit numerical value of a real standard Gaussian monomial. -/
noncomputable def gaussianMonomialValue (n : ℕ) : ℝ :=
  if n % 2 = 0 then ∏ j ∈ Finset.range (n / 2), (2 * j + 1 : ℝ) else 0

/-- Exact formula for every order, including odd orders and order zero. -/
theorem standardGaussian_moment (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂standardGaussian) = gaussianMonomialValue n := by
  by_cases h : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, standardGaussian_moment_even]
    simp [gaussianMonomialValue]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, standardGaussian_moment_odd]
    simp [gaussianMonomialValue]

/-- The actual finite product Gaussian measure on coordinate vectors. -/
noncomputable def productGaussian (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => standardGaussian)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (productGaussian ι) := by
  unfold productGaussian
  infer_instance

/-- Coordinate monomials under the finite product Gaussian are integrable. -/
theorem productGaussian_integrable_monomial (ι : Type*) [Fintype ι] (a : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, x i ^ a i) (productGaussian ι) := by
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  change Integrable (fun x : ι → ℝ => ∏ i, x i ^ a i) (volume : Measure (ι → ℝ))
  exact Integrable.fintype_prod (fun i => standardGaussian_integrable_pow (a i))

/-- Every finite real Gaussian monomial has its explicit product value.
This is a genuine integral identity for the ensemble, including zero odd
moments; independence is realized by the product measure definition. -/
theorem productGaussian_monomial (ι : Type*) [Fintype ι] (a : ι → ℕ) :
    (∫ x : ι → ℝ, ∏ i, x i ^ a i ∂productGaussian ι) =
      ∏ i, gaussianMonomialValue (a i) := by
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  change (∫ x : ι → ℝ, ∏ i, x i ^ a i) = _
  rw [integral_fintype_prod_eq_prod ι (E := fun _ : ι => ℝ) (fun i x => x ^ a i)]
  exact Finset.prod_congr rfl (fun i _ => standardGaussian_moment (a i))

/-- The expected value of any explicitly expanded finite Gaussian polynomial
is obtained by applying the monomial rule term by term. -/
theorem productGaussian_polynomial (ι J : Type*) [Fintype ι] [Fintype J]
    (c : J → ℝ) (a : J → ι → ℕ) :
    (∫ x : ι → ℝ, ∑ j, c j * ∏ i, x i ^ a j i ∂productGaussian ι) =
      ∑ j, c j * ∏ i, gaussianMonomialValue (a j i) := by
  rw [integral_finset_sum _ (fun j _ =>
    (productGaussian_integrable_monomial ι (a j)).const_mul (c j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, productGaussian_monomial]

/-- Complex monomials in real Gaussian coordinates are integrable. Complex
tensor entries can be represented by linear combinations of these coordinates. -/
theorem productGaussian_integrable_complex_monomial (ι : Type*) [Fintype ι]
    (a : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, (x i : ℂ) ^ a i) (productGaussian ι) := by
  have H := (productGaussian_integrable_monomial ι a).ofReal (𝕜 := ℂ)
  convert H using 1
  funext x
  push_cast
  rfl

/-- The exact complex integral version of the real-coordinate moment rule. -/
theorem productGaussian_complex_monomial (ι : Type*) [Fintype ι] (a : ι → ℕ) :
    (∫ x : ι → ℝ, ∏ i, (x i : ℂ) ^ a i ∂productGaussian ι) =
      ∏ i, (gaussianMonomialValue (a i) : ℂ) := by
  have H := congrArg Complex.ofReal (productGaussian_monomial ι a)
  simpa only [← integral_complex_ofReal, Complex.ofReal_prod, Complex.ofReal_pow] using H

/-- Exact integration of every explicitly expanded complex polynomial in the
finite Gaussian coordinate ensemble. This includes arbitrary tensor contraction
polynomials once their finite algebraic expansion has been supplied. -/
theorem productGaussian_complex_polynomial (ι J : Type*) [Fintype ι] [Fintype J]
    (c : J → ℂ) (a : J → ι → ℕ) :
    (∫ x : ι → ℝ, ∑ j, c j * ∏ i, (x i : ℂ) ^ a j i ∂productGaussian ι) =
      ∑ j, c j * ∏ i, (gaussianMonomialValue (a j i) : ℂ) := by
  rw [integral_finset_sum _ (fun j _ =>
    (productGaussian_integrable_complex_monomial ι (a j)).const_mul (c j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, productGaussian_complex_monomial]

end ReflectedEntropy.GaussianMoments

#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_mgf
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_integrableExpSet
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_integrable_pow
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_moment_eq_derivative
#print axioms ReflectedEntropy.GaussianMoments.iteratedDeriv_coordinate_mul
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_moment_recurrence
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_moment_zero
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_moment_one
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_moment_odd
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_moment_even
#print axioms ReflectedEntropy.GaussianMoments.standardGaussian_moment
#print axioms ReflectedEntropy.GaussianMoments.productGaussian_integrable_monomial
#print axioms ReflectedEntropy.GaussianMoments.productGaussian_monomial
#print axioms ReflectedEntropy.GaussianMoments.productGaussian_polynomial
#print axioms ReflectedEntropy.GaussianMoments.productGaussian_integrable_complex_monomial
#print axioms ReflectedEntropy.GaussianMoments.productGaussian_complex_monomial
#print axioms ReflectedEntropy.GaussianMoments.productGaussian_complex_polynomial
