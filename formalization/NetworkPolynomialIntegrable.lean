import NetworkPolynomialRectangular
import SchattenMeasurable

/-! # Genuine integrability of positive real Schatten powers of polynomial networks -/

namespace ReflectedEntropy.NetworkPolynomialIntegrable
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianMoments GaussianHermiteTensor
open NetworkPolynomialParts NetworkPolynomial NetworkPolynomialRectangular
open SchattenInequalities SchattenMeasurable SchattenTriangle ReflectedState TensorNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Every nonnegative polynomial has integrable nonnegative real powers under the actual Gaussian. -/
theorem nonnegative_polynomial_rpow_integrable {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hn : ∀ x, 0 ≤ MvPolynomial.eval x p)
    (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun x => MvPolynomial.eval x p ^ q) (productGaussian ι) := by
  obtain ⟨k, hk⟩ := exists_nat_gt q
  have hp : Integrable (fun x => MvPolynomial.eval x p ^ k) (productGaussian ι) := by
    simpa only [map_pow] using mvPolynomial_integrable (p^k)
  have hb := (integrable_const (1 : ℝ)).add hp
  apply hb.mono'
    ((p.continuous_eval.rpow_const (fun _ => Or.inr hq)).aestronglyMeasurable)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hn x) _)]
  by_cases hx : MvPolynomial.eval x p ≤ 1
  · exact (Real.rpow_le_one (hn x) hx hq).trans (le_add_of_nonneg_right (pow_nonneg (hn x) _))
  · have H := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hk.le
    rw [Real.rpow_natCast] at H
    exact H.trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomial matrix evaluation is genuinely continuous. -/
theorem evaluatedMatrix_continuous (M : Matrix A B (Poly J)) :
    Continuous (fun x : ScalarIndex J → ℝ => M.map (fun p => evalReal p x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact GaussianPolynomialNull.continuous_evalReal (M i j)

theorem eval_frobeniusSq_polynomial (M : Matrix A B (Poly J)) (x : ScalarIndex J → ℝ) :
    MvPolynomial.eval x (rectangularWitness M M) =
      frobeniusSq (M.map (fun p => evalReal p x)) := by
  rw [eval_rectangularWitness, trace_gram, Complex.ofReal_re]

/-- Positive real powers of the actual squared Frobenius norm are Gaussian integrable. -/
theorem frobeniusSq_rpow_integrable (M : Matrix A B (Poly J)) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun x : ScalarIndex J → ℝ => frobeniusSq (M.map (fun p => evalReal p x)) ^ q)
      (productGaussian (ScalarIndex J)) := by
  have H := nonnegative_polynomial_rpow_integrable (rectangularWitness M M)
    (fun x => by rw [eval_frobeniusSq_polynomial]; exact frobeniusSq_nonneg _) q hq
  simpa only [eval_frobeniusSq_polynomial] using H

theorem frobeniusNorm_rpow_integrable (M : Matrix A B (Poly J)) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun x : ScalarIndex J → ℝ => frobeniusNorm (M.map (fun p => evalReal p x)) ^ q)
      (productGaussian (ScalarIndex J)) := by
  have H := frobeniusSq_rpow_integrable M (q/2) (by positivity)
  convert H using 1
  funext x
  rw [frobeniusNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul (frobeniusSq_nonneg _)]
  congr 1
  ring

/-- All positive real Schatten moments exist for actual finite Gaussian polynomial matrices. -/
theorem schatten_rpow_integrable (M : Matrix A B (Poly J)) (p q : ℝ)
    (hp : 1 < p) (hq : 0 ≤ q) :
    Integrable (fun x : ScalarIndex J → ℝ => schatten (M.map (fun r => evalReal r x)) p ^ q)
      (productGaussian (ScalarIndex J)) := by
  let C : ℝ := (Fintype.card A : ℝ) ^ (1/p)
  have hC : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have H := (frobeniusNorm_rpow_integrable M q hq).const_mul (C^q)
  apply H.mono'
    (((continuous_schatten p hp).comp (evaluatedMatrix_continuous M)).rpow_const
      (fun _ => Or.inr hq)).aestronglyMeasurable
  apply ae_of_all
  intro x
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (schatten_nonneg _ _) _)]
  have h := Real.rpow_le_rpow (schatten_nonneg _ _)
    (schatten_le_card_frobenius (M.map (fun r => evalReal r x)) p (by linarith)) hq
  exact h.trans_eq (Real.mul_rpow hC (frobeniusNorm_nonneg _))

/-- The same integrability holds on the original independent tensor Gaussian sample space. -/
theorem tensor_schatten_rpow_integrable (M : Matrix A B (Poly J)) (p q : ℝ)
    (hp : 1 < p) (hq : 0 ≤ q) :
    Integrable (fun x : (v : V) → J v → Bool → ℝ =>
      schatten (M.map (fun r => evalReal r (flattenTensor x))) p ^ q) (tensorEnsemble J) := by
  have H := schatten_rpow_integrable M p q hp hq
  exact (flattenTensor_measurePreserving.integrable_comp H.aestronglyMeasurable).mpr H

#print axioms nonnegative_polynomial_rpow_integrable
#print axioms evaluatedMatrix_continuous
#print axioms eval_frobeniusSq_polynomial
#print axioms frobeniusSq_rpow_integrable
#print axioms frobeniusNorm_rpow_integrable
#print axioms schatten_rpow_integrable
#print axioms tensor_schatten_rpow_integrable

end
end ReflectedEntropy.NetworkPolynomialIntegrable
