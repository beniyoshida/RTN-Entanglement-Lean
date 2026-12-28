import GaussianStein
import Mathlib.Algebra.Star.Basic

/-!
# Complex standard Gaussian mixed moments

A complex coordinate is represented by two independent real standard Gaussian
coordinates. Integration by parts is proved in `GaussianStein`; no Wick
expansion is an assumption here.
-/

namespace ReflectedEntropy.ComplexGaussianMoments

open MeasureTheory MvPolynomial
open GaussianMoments GaussianStein
open scoped BigOperators

abbrev Poly := MvPolynomial Bool ℂ

/-- Unscaled complex coordinate `x + i y`. -/
noncomputable def Z : Poly := X false + C Complex.I * X true

/-- Its conjugate on real coordinates. -/
noncomputable def Zbar : Poly := X false - C Complex.I * X true

theorem gaussianExpectation_one : gaussianExpectation (1 : Poly) = 1 := by
  change gaussianExpectation (monomial 0 1) = 1
  rw [gaussianExpectation_monomial]
  simp [gaussianMonomialValue]

theorem gaussianExpectation_zero : gaussianExpectation (0 : Poly) = 0 := by
  simp [gaussianExpectation, evalReal]

theorem gaussianExpectation_map_conj {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) :
    gaussianExpectation (MvPolynomial.map (starRingEnd ℂ) p) =
      star (gaussianExpectation p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [map_monomial, gaussianExpectation_monomial, gaussianExpectation_monomial]
    simp
  | add p q hp hq =>
    rw [map_add, gaussianExpectation_add, gaussianExpectation_add, hp, hq, star_add]

theorem Zbar_eq_conj : Zbar = MvPolynomial.map (starRingEnd ℂ) Z := by
  simp [Z, Zbar, sub_eq_add_neg]

theorem gaussian_complex_stein (p : Poly) :
    gaussianExpectation (Z * p) =
      gaussianExpectation (pderiv false p + C Complex.I * pderiv true p) := by
  rw [Z, add_mul, mul_assoc, gaussianExpectation_add, gaussianExpectation_C_mul,
    gaussian_stein false, gaussian_stein true,
    gaussianExpectation_add, gaussianExpectation_C_mul]

theorem complex_derivative_combination (a b : ℕ) :
    pderiv false (Z ^ a * Zbar ^ b) + C Complex.I * pderiv true (Z ^ a * Zbar ^ b) =
      C (2 * b : ℂ) * Z ^ a * Zbar ^ (b - 1) := by
  have HI : (C Complex.I : Poly) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq]
    simp
  have hZF : pderiv false Z = 1 := by simp [Z, pderiv_mul, pderiv_C]
  have hZT : pderiv true Z = C Complex.I := by simp [Z, pderiv_mul, pderiv_C]
  have hBF : pderiv false Zbar = 1 := by simp [Zbar, pderiv_mul, pderiv_C]
  have hBT : pderiv true Zbar = -C Complex.I := by simp [Zbar, pderiv_mul, pderiv_C]
  simp only [pderiv_mul, pderiv_pow, hZF, hZT, hBF, hBT, mul_one]
  rw [map_mul, map_natCast]
  norm_num only [map_ofNat]
  ring_nf
  rw [HI]
  ring

/-- Genuine Gaussian mixed moments satisfy the complex contraction recurrence. -/
theorem unscaled_mixed_recurrence (a b : ℕ) :
    gaussianExpectation (Z ^ (a + 1) * Zbar ^ b) =
      (2 * b : ℂ) * gaussianExpectation (Z ^ a * Zbar ^ (b - 1)) := by
  have H : Z ^ (a + 1) * Zbar ^ b = Z * (Z ^ a * Zbar ^ b) := by ring
  rw [H, gaussian_complex_stein, complex_derivative_combination,
    mul_assoc, gaussianExpectation_C_mul]

theorem unscaled_holomorphic_moment (a : ℕ) :
    gaussianExpectation (Z ^ (a + 1)) = 0 := by
  simpa using unscaled_mixed_recurrence a 0

theorem unscaled_antiholomorphic_moment (b : ℕ) :
    gaussianExpectation (Zbar ^ (b + 1)) = 0 := by
  rw [Zbar_eq_conj, ← map_pow, gaussianExpectation_map_conj,
    unscaled_holomorphic_moment, star_zero]

/-- All unscaled complex Gaussian mixed moments, with the exact coefficient. -/
theorem unscaled_mixed_moment (a b : ℕ) :
    gaussianExpectation (Z ^ a * Zbar ^ b) =
      if a = b then (2 : ℂ) ^ a * (Nat.factorial a : ℂ) else 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [gaussianExpectation_one]
    | succ b => simp [unscaled_antiholomorphic_moment]
  | succ a ih =>
    cases b with
    | zero => simp [unscaled_holomorphic_moment]
    | succ b =>
      rw [unscaled_mixed_recurrence]
      simp only [Nat.add_sub_cancel, ih, Nat.succ.injEq]
      by_cases hab : a = b
      · subst b
        simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, pow_succ]
        ring
      · simp [hab]

/-- The conventional complex Gaussian normalization gives unit second moment. -/
noncomputable def gaussianScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem gaussianScale_square : gaussianScale ^ 2 * 2 = 1 := by
  have H : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 * 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold gaussianScale
  exact_mod_cast H

noncomputable def standardZ : Poly := C gaussianScale * Z
noncomputable def standardZbar : Poly := C gaussianScale * Zbar

/-- The exact factorial mixed-moment rule for the unit-variance coordinate. -/
theorem standard_mixed_moment (a b : ℕ) :
    gaussianExpectation (standardZ ^ a * standardZbar ^ b) =
      if a = b then (Nat.factorial a : ℂ) else 0 := by
  have H : standardZ ^ a * standardZbar ^ b =
      C (gaussianScale ^ (a + b)) * (Z ^ a * Zbar ^ b) := by
    simp only [standardZ, standardZbar, mul_pow, map_pow, pow_add, map_mul]
    ring
  rw [H, gaussianExpectation_C_mul, unscaled_mixed_moment]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    have hs : gaussianScale ^ (a + a) * (2 : ℂ) ^ a = 1 := by
      have he : a + a = 2 * a := by omega
      rw [he, pow_mul, ← mul_pow, gaussianScale_square, one_pow]
    rw [← mul_assoc, hs, one_mul]
  · simp [hab]

/-- A concrete standard complex Gaussian random variable built from two
independent real standard Gaussian coordinates. -/
noncomputable def standardComplexCoordinate (x : Bool → ℝ) : ℂ :=
  gaussianScale * ((x false : ℂ) + Complex.I * (x true : ℂ))

theorem standardZ_eval (x : Bool → ℝ) :
    evalReal standardZ x = standardComplexCoordinate x := by
  simp [evalReal, standardZ, Z, standardComplexCoordinate]

theorem standardZbar_eval (x : Bool → ℝ) :
    evalReal standardZbar x = star (standardComplexCoordinate x) := by
  simp [evalReal, standardZbar, Zbar, standardComplexCoordinate, gaussianScale,
    sub_eq_add_neg]

/-- Mixed powers of the actual random variable are integrable. -/
theorem standardComplex_integrable_mixed (a b : ℕ) :
    Integrable (fun x => standardComplexCoordinate x ^ a *
      star (standardComplexCoordinate x) ^ b) (productGaussian Bool) := by
  have H := evalReal_integrable (standardZ ^ a * standardZbar ^ b)
  have hfun : evalReal (standardZ ^ a * standardZbar ^ b) = fun x =>
      standardComplexCoordinate x ^ a * star (standardComplexCoordinate x) ^ b := by
    funext x
    simp only [evalReal, map_mul, map_pow]
    exact congrArg₂ (fun z w : ℂ => z ^ a * w ^ b) (standardZ_eval x) (standardZbar_eval x)
  rwa [hfun] at H

/-- The genuine complex standard Gaussian mixed-monomial integral.
This is the scalar input for the permutation Wick rule. -/
theorem standardComplex_mixed_moment (a b : ℕ) :
    (∫ x, standardComplexCoordinate x ^ a * star (standardComplexCoordinate x) ^ b
      ∂productGaussian Bool) = if a = b then (Nat.factorial a : ℂ) else 0 := by
  have H := standard_mixed_moment a b
  simpa only [gaussianExpectation, evalReal, map_mul, map_pow,
    show ∀ x, MvPolynomial.eval (fun i => (x i : ℂ)) standardZ =
      standardComplexCoordinate x from standardZ_eval,
    show ∀ x, MvPolynomial.eval (fun i => (x i : ℂ)) standardZbar =
      star (standardComplexCoordinate x) from standardZbar_eval] using H

end ReflectedEntropy.ComplexGaussianMoments

#print axioms ReflectedEntropy.ComplexGaussianMoments.gaussianExpectation_one
#print axioms ReflectedEntropy.ComplexGaussianMoments.gaussianExpectation_zero
#print axioms ReflectedEntropy.ComplexGaussianMoments.gaussianExpectation_map_conj
#print axioms ReflectedEntropy.ComplexGaussianMoments.Zbar_eq_conj
#print axioms ReflectedEntropy.ComplexGaussianMoments.gaussian_complex_stein
#print axioms ReflectedEntropy.ComplexGaussianMoments.complex_derivative_combination
#print axioms ReflectedEntropy.ComplexGaussianMoments.unscaled_mixed_recurrence
#print axioms ReflectedEntropy.ComplexGaussianMoments.unscaled_holomorphic_moment
#print axioms ReflectedEntropy.ComplexGaussianMoments.unscaled_antiholomorphic_moment
#print axioms ReflectedEntropy.ComplexGaussianMoments.unscaled_mixed_moment
#print axioms ReflectedEntropy.ComplexGaussianMoments.gaussianScale_square
#print axioms ReflectedEntropy.ComplexGaussianMoments.standard_mixed_moment
#print axioms ReflectedEntropy.ComplexGaussianMoments.standardZ_eval
#print axioms ReflectedEntropy.ComplexGaussianMoments.standardZbar_eval
#print axioms ReflectedEntropy.ComplexGaussianMoments.standardComplex_integrable_mixed
#print axioms ReflectedEntropy.ComplexGaussianMoments.standardComplex_mixed_moment
