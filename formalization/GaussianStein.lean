import GaussianMoments
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Gaussian integration by parts for genuine polynomial integrals

This is derived from the proved moments of the actual finite product Gaussian
measure, rather than postulated as a stochastic or Wick identity.
-/

namespace ReflectedEntropy.GaussianStein

open MeasureTheory MvPolynomial
open GaussianMoments
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Evaluate a complex polynomial on real Gaussian coordinates. -/
noncomputable def evalReal (p : MvPolynomial ι ℂ) (x : ι → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) p

theorem evalReal_monomial (d : ι →₀ ℕ) (c : ℂ) (x : ι → ℝ) :
    evalReal (monomial d c) x = c * ∏ i, (x i : ℂ) ^ d i := by
  rw [evalReal, eval_monomial, Finsupp.prod_pow]

theorem evalReal_integrable (p : MvPolynomial ι ℂ) :
    Integrable (evalReal p) (productGaussian ι) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have H : evalReal (monomial d c) = fun x => c * ∏ i, (x i : ℂ) ^ d i :=
      funext (evalReal_monomial d c)
    rw [H]
    exact (productGaussian_integrable_complex_monomial ι d).const_mul c
  | add p q hp hq =>
    have H : evalReal (p + q) = evalReal p + evalReal q := by
      funext x
      exact map_add _ p q
    rw [H]
    exact hp.add hq

/-- The actual expectation functional on complex coordinate polynomials. -/
noncomputable def gaussianExpectation (p : MvPolynomial ι ℂ) : ℂ :=
  ∫ x, evalReal p x ∂productGaussian ι

theorem gaussianExpectation_monomial (d : ι →₀ ℕ) (c : ℂ) :
    gaussianExpectation (monomial d c) =
      c * ∏ i, (gaussianMonomialValue (d i) : ℂ) := by
  simp only [gaussianExpectation, evalReal_monomial, integral_const_mul,
    productGaussian_complex_monomial]

theorem gaussianExpectation_add (p q : MvPolynomial ι ℂ) :
    gaussianExpectation (p + q) = gaussianExpectation p + gaussianExpectation q := by
  simp only [gaussianExpectation, evalReal, map_add]
  exact integral_add (evalReal_integrable p) (evalReal_integrable q)

theorem gaussianExpectation_C_mul (c : ℂ) (p : MvPolynomial ι ℂ) :
    gaussianExpectation (C c * p) = c * gaussianExpectation p := by
  simp only [gaussianExpectation, evalReal, map_mul, eval_C, integral_const_mul]

theorem gaussianMonomialValue_recurrence (n : ℕ) :
    gaussianMonomialValue (n + 1) = n * gaussianMonomialValue (n - 1) := by
  cases n with
  | zero => simp [gaussianMonomialValue]
  | succ n =>
    rw [← standardGaussian_moment, ← standardGaussian_moment]
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      standardGaussian_moment_recurrence n

theorem monomial_stein (i : ι) (d : ι →₀ ℕ) (c : ℂ) :
    gaussianExpectation (X i * monomial d c) =
      gaussianExpectation (pderiv i (monomial d c)) := by
  classical
  rw [X, monomial_mul, one_mul, pderiv_monomial,
    gaussianExpectation_monomial, gaussianExpectation_monomial]
  let f : ι → ℂ := fun j =>
    (gaussianMonomialValue ((Finsupp.single i 1 + d : ι →₀ ℕ) j) : ℂ)
  let g : ι → ℂ := fun j =>
    (gaussianMonomialValue ((d - Finsupp.single i 1 : ι →₀ ℕ) j) : ℂ)
  change c * ∏ j, f j = c * (d i : ℂ) * ∏ j, g j
  rw [← Finset.mul_prod_erase (Finset.univ : Finset ι) f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ : Finset ι) g (Finset.mem_univ i)]
  dsimp only [f, g]
  have hprod :
      (∏ j ∈ Finset.univ.erase i,
        (gaussianMonomialValue ((Finsupp.single i 1 + d : ι →₀ ℕ) j) : ℂ)) =
      ∏ j ∈ Finset.univ.erase i,
        (gaussianMonomialValue ((d - Finsupp.single i 1 : ι →₀ ℕ) j) : ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Finsupp.single_apply, hji, Ne.symm hji]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_tsub,
    Pi.sub_apply] at *
  rw [hprod, add_comm 1, gaussianMonomialValue_recurrence]
  push_cast
  ring

/-- Gaussian integration by parts for every finite coordinate polynomial. -/
theorem gaussian_stein (i : ι) (p : MvPolynomial ι ℂ) :
    gaussianExpectation (X i * p) = gaussianExpectation (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c => exact monomial_stein i d c
  | add p q hp hq =>
    rw [mul_add, map_add, gaussianExpectation_add, gaussianExpectation_add, hp, hq]

end ReflectedEntropy.GaussianStein

#print axioms ReflectedEntropy.GaussianStein.evalReal_monomial
#print axioms ReflectedEntropy.GaussianStein.evalReal_integrable
#print axioms ReflectedEntropy.GaussianStein.gaussianExpectation_monomial
#print axioms ReflectedEntropy.GaussianStein.gaussianExpectation_add
#print axioms ReflectedEntropy.GaussianStein.gaussianExpectation_C_mul
#print axioms ReflectedEntropy.GaussianStein.gaussianMonomialValue_recurrence
#print axioms ReflectedEntropy.GaussianStein.monomial_stein
#print axioms ReflectedEntropy.GaussianStein.gaussian_stein
