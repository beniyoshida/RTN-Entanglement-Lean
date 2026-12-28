import SchattenEnsembleInterpolation
import NetworkPolynomialRectangularSmallBall
import MatrixEntropyAssembly

/-!
# Gaussian polynomial matrices: the actual Schatten logarithmic exponent

This assembles the verified scalar anti-concentration, actual rectangular
matrix Hölder, and genuine polynomial integrability. The only analytic
premises left are the indicated network moment estimates and scalar
correlation estimate; their specialized graph proofs live separately.
-/

namespace ReflectedEntropy.NetworkPolynomialExponent
noncomputable section
open MeasureTheory Filter Matrix MvPolynomial
open NetworkPolynomialParts NetworkPolynomial NetworkPolynomialRectangular
open NetworkPolynomialIntegrable GaussianStein GaussianMoments GaussianPolynomialMeanSmallBall
open SchattenInequalities SchattenTriangle SingularValueMoments
open scoped Topology

variable {I V : Type*} [Fintype V] {J : I → V → Type*} [∀ i v, Fintype (J i v)]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]

omit [∀ i, DecidableEq (B i)] in
theorem pairing_mean_ne_zero_schatten_ae_pos (i : I)
    (M N : Matrix (A i) (B i) (Poly (J i))) (p : ℝ)
    (hmean : (∫ x : ScalarIndex (J i) → ℝ,
      (Matrix.trace ((M.map (fun r => evalReal r x)) *
        (N.map (fun r => evalReal r x)).conjTranspose)).re
          ∂productGaussian (ScalarIndex (J i))) ≠ 0) :
    ∀ᵐ x ∂productGaussian (ScalarIndex (J i)),
      0 < schatten (M.map (fun r => evalReal r x)) p := by
  classical
  have hM : M ≠ 0 := by
    intro hz
    apply hmean
    have HM : ∀ x : ScalarIndex (J i) → ℝ, M.map (fun r => evalReal r x) = 0 := by
      intro x
      ext r s
      simp [hz, Matrix.map_apply, evalReal]
    simp only [HM, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, integral_zero]
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hM
  obtain ⟨s, hrs⟩ := Function.ne_iff.mp hr
  filter_upwards [GaussianPolynomialNull.gaussian_polynomial_ae_ne_zero (M r s) hrs] with x hx
  apply MatrixEntropyAssembly.schatten_pos_of_ne_zero
  intro hz
  have H := congrArg (fun C : Matrix (A i) (B i) ℂ => C r s) hz
  exact hx H

theorem schatten_logarithmic_exponent (l : Filter I) (χ : I → ℝ)
    (M N : (i : I) → Matrix (A i) (B i) (Poly (J i)))
    (d e : ℕ) (hM : ∀ i r s, (M i r s).totalDegree ≤ d)
    (hN : ∀ i r s, (N i r s).totalDegree ≤ e)
    (p q a b ε c KX KZ : ℝ) (hp : 1 < p) (hq : 1 < q)
    (hpq : p.HolderConjugate q) (hε : 0 < ε) (hc : 0 < c)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hupperM : ∀ᶠ i in l, (∫ x : ScalarIndex (J i) → ℝ,
      singularMoment ((M i).map (fun r => evalReal r x)) p ∂productGaussian (ScalarIndex (J i))) ≤
        KX * χ i ^ (-p * (a + b)))
    (hupperN : ∀ᶠ i in l, (∫ x : ScalarIndex (J i) → ℝ,
      singularMoment ((N i).map (fun r => evalReal r x)) q ∂productGaussian (ScalarIndex (J i))) ≤
        KZ * χ i ^ (q * b))
    (hmean : ∀ᶠ i in l, c * χ i ^ (-a) ≤ |∫ x : ScalarIndex (J i) → ℝ,
      (Matrix.trace (((M i).map (fun r => evalReal r x)) *
        ((N i).map (fun r => evalReal r x)).conjTranspose)).re
          ∂productGaussian (ScalarIndex (J i))|) :
    Tendsto (fun i => (productGaussian (ScalarIndex (J i))).real {x |
      ε < |-Real.log (schatten ((M i).map (fun r => evalReal r x)) p) /
        Real.log (χ i) - (a + b)|}) l (𝓝 0) := by
  classical
  apply GaussianPolynomialSmallBall.gaussian_polynomial_witness_logarithmic_exponent_eventually
    l (fun i => ScalarIndex (J i)) (fun i => rectangularWitness (M i) (N i)) (d + e)
    (fun i x => schatten ((M i).map (fun r => evalReal r x)) p)
    (fun i x => schatten ((N i).map (fun r => evalReal r x)) q) χ
    a b p ε c q KX KZ (by linarith) hε hc (by linarith)
  · intro i
    exact rectangularWitness_totalDegree (M i) (N i) d e (hM i) (hN i)
  · exact hχone
  · exact hχ
  · exact fun _ _ => schatten_nonneg _ _
  · exact fun _ _ => schatten_nonneg _ _
  · exact fun i x => rectangularWitness_holder (M i) (N i) x p q hpq
  · exact fun i => schatten_rpow_integrable (M i) p p hp (by linarith)
  · filter_upwards [hupperM] with i hi
    simpa only [schatten_pow _ p (by linarith : 0 < p)] using hi
  · exact fun i => schatten_rpow_integrable (N i) q q hq (by linarith)
  · filter_upwards [hupperN] with i hi
    simpa only [schatten_pow _ q (by linarith : 0 < q)] using hi
  · filter_upwards [hmean] with i hi
    simpa only [polynomialMean, eval_rectangularWitness] using hi

#print axioms pairing_mean_ne_zero_schatten_ae_pos
#print axioms schatten_logarithmic_exponent
end
end ReflectedEntropy.NetworkPolynomialExponent
