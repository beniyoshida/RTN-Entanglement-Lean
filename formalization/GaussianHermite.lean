import GaussianStein
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Actual Gaussian Hermite integration

The Hermite integration-by-parts identity and orthogonality are proved for
the actual Gaussian measure. These supply a foundation for a scalar
fixed-degree anticoncentration proof, not that proof itself.
-/

namespace ReflectedEntropy.GaussianHermite

open MeasureTheory Polynomial
open GaussianMoments
open scoped BigOperators

noncomputable def expectation (p : Polynomial ℂ) : ℂ :=
  ∫ x : ℝ, p.eval (x : ℂ) ∂standardGaussian

theorem polynomial_integrable (p : Polynomial ℂ) :
    Integrable (fun x : ℝ => p.eval (x : ℂ)) standardGaussian := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
    have hint := (standardGaussian_integrable_pow n).ofReal (𝕜 := ℂ)
    convert hint.const_mul c using 1
    funext x
    simp only [Polynomial.eval_monomial]
    push_cast
    rfl

theorem expectation_monomial (n : ℕ) (c : ℂ) :
    expectation (Polynomial.monomial n c) =
      c * (gaussianMonomialValue n : ℂ) := by
  unfold expectation
  simp only [Polynomial.eval_monomial, integral_const_mul]
  have h := congrArg Complex.ofReal (standardGaussian_moment n)
  simpa only [← integral_complex_ofReal, Complex.ofReal_pow] using congrArg (c * ·) h

theorem expectation_add (p q : Polynomial ℂ) :
    expectation (p + q) = expectation p + expectation q := by
  unfold expectation
  simp only [Polynomial.eval_add]
  exact integral_add (polynomial_integrable p) (polynomial_integrable q)

theorem expectation_sub (p q : Polynomial ℂ) :
    expectation (p - q) = expectation p - expectation q := by
  unfold expectation
  simp only [Polynomial.eval_sub]
  exact integral_sub (polynomial_integrable p) (polynomial_integrable q)

theorem expectation_C (c : ℂ) : expectation (Polynomial.C c) = c := by
  simp [expectation]

/-- Stein's identity with no assumed distributional or stochastic rule. -/
theorem polynomial_stein (p : Polynomial ℂ) :
    expectation (Polynomial.X * p) = expectation p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, expectation_add, expectation_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.X_mul_monomial, Polynomial.derivative_monomial,
      expectation_monomial, expectation_monomial,
      GaussianStein.gaussianMonomialValue_recurrence]
    push_cast
    ring

theorem gaussian_adjoint (p q : Polynomial ℂ) :
    expectation ((Polynomial.X * p - p.derivative) * q) =
      expectation (p * q.derivative) := by
  have h := polynomial_stein (p * q)
  rw [Polynomial.derivative_mul, expectation_add] at h
  rw [sub_mul, expectation_sub, mul_assoc, h]
  abel

noncomputable def hermite (n : ℕ) : Polynomial ℂ :=
  (Polynomial.hermite n).map (Int.castRingHom ℂ)

theorem hermite_zero : hermite 0 = 1 := by simp [hermite]

theorem hermite_succ (n : ℕ) :
    hermite (n + 1) = Polynomial.X * hermite n - (hermite n).derivative := by
  simp [hermite, Polynomial.hermite_succ]

theorem hermite_natDegree (n : ℕ) : (hermite n).natDegree = n := by
  rw [hermite, Polynomial.natDegree_map_eq_of_injective (Int.cast_injective),
    Polynomial.natDegree_hermite]

theorem hermite_coeff_self (n : ℕ) : (hermite n).coeff n = 1 := by
  simp [hermite]

/-- Repeated integration by parts transfers every Hermite factor to
ordinary derivatives of the other polynomial. -/
theorem hermite_integration_by_parts (n : ℕ) (p : Polynomial ℂ) :
    expectation (hermite n * p) = expectation (Polynomial.derivative^[n] p) := by
  induction n generalizing p with
  | zero => simp only [hermite_zero, one_mul, Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [hermite_succ, gaussian_adjoint, ih, Function.iterate_succ_apply]

theorem hermite_integral (n : ℕ) :
    expectation (hermite n) = if n = 0 then 1 else 0 := by
  have h := hermite_integration_by_parts n (1 : Polynomial ℂ)
  rw [mul_one] at h
  by_cases hn : n = 0
  · subst n
    simp [expectation, hermite_zero]
  · rw [Polynomial.iterate_derivative_one (Nat.pos_of_ne_zero hn)] at h
    simpa [expectation, hn] using h

theorem hermite_orthogonal_of_lt (m n : ℕ) (hmn : m < n) :
    expectation (hermite n * hermite m) = 0 := by
  rw [hermite_integration_by_parts,
    Polynomial.iterate_derivative_eq_zero (by simpa only [hermite_natDegree] using hmn)]
  simp [expectation]

theorem hermite_top_derivative (n : ℕ) :
    Polynomial.derivative^[n] (hermite n) = Polynomial.C (n.factorial : ℂ) := by
  ext k
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hk : k = 0
  · subst k
    simp [hermite_coeff_self, Nat.descFactorial_self]
  · have hnk : n < k + n := by omega
    have hzero : (hermite n).coeff (k + n) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa only [hermite_natDegree] using hnk)
    simp [hzero, hk]

/-- Unnormalized probabilists' Hermite polynomials have Gaussian squared
norm `n!`, and distinct degrees have zero Gaussian pairing. -/
theorem hermite_orthogonality (m n : ℕ) :
    expectation (hermite m * hermite n) = if m = n then (n.factorial : ℂ) else 0 := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · rw [mul_comm, hermite_orthogonal_of_lt m n hlt, if_neg (ne_of_lt hlt)]
  · subst m
    rw [if_pos rfl, hermite_integration_by_parts, hermite_top_derivative, expectation_C]
  · rw [hermite_orthogonal_of_lt n m hgt, if_neg (ne_of_gt hgt)]

#print axioms polynomial_integrable
#print axioms expectation_monomial
#print axioms expectation_add
#print axioms expectation_sub
#print axioms expectation_C
#print axioms polynomial_stein
#print axioms gaussian_adjoint
#print axioms hermite_zero
#print axioms hermite_succ
#print axioms hermite_natDegree
#print axioms hermite_coeff_self
#print axioms hermite_integration_by_parts
#print axioms hermite_integral
#print axioms hermite_orthogonal_of_lt
#print axioms hermite_top_derivative
#print axioms hermite_orthogonality

end ReflectedEntropy.GaussianHermite
