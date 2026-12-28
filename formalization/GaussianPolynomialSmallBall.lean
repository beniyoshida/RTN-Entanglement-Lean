import GaussianPolynomialTopSmallBall
import GaussianPolynomialMeanSmallBall
import ScalarWitnessQualitative

/-!
# The scalar Gaussian anti-concentration needed by the paper

The mean-normalized modulus and varying-dimension limit below are
unconditional theorems about actual Gaussian polynomial evaluations.
They have no supplied anti-concentration, Hermite, or moment-comparison
hypothesis. The quantitative sharp Carbery--Wright rate is not asserted.

The witness consequences retain only the separate pairing and network
moment hypotheses. Gaussian small-ball control is discharged here.
-/

namespace ReflectedEntropy.GaussianPolynomialSmallBall
noncomputable section
open MeasureTheory ProbabilityTheory Filter GaussianMoments
open GaussianPolynomialTopSmallBall GaussianPolynomialMeanSmallBall
open scoped Topology

universe u v

/-- The dimension-uniform mean-relative Gaussian polynomial modulus,
with degree as its only structural parameter. -/
theorem gaussian_uniformMeanSmallBall (d : ℕ) : UniformMeanSmallBall.{u} d :=
  uniformMeanSmallBall_of_uniformSmallBall d (gaussian_uniformSmallBall d)

/-- The coordinate count and all coefficients may vary with the limit
index. The degree is fixed and the actual Gaussian mean is nonzero. -/
theorem gaussian_varying_dimension_mean_sublevel_tendsto_zero (d : ℕ)
    {I : Type v} (l : Filter I) (ι : I → Type u)
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (p : ∀ i, MvPolynomial (ι i) ℝ) (hp : ∀ i, (p i).totalDegree ≤ d)
    (hm : ∀ i, polynomialMean (p i) ≠ 0) (t : I → ℝ)
    (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => (productGaussian (ι i)).real
      {x | |MvPolynomial.eval x (p i)| ≤ t i * |polynomialMean (p i)|}) l (𝓝 0) :=
  varying_dimension_mean_sublevel_tendsto_zero d (gaussian_uniformSmallBall d)
    l ι p hp hm t ht

section Witness
variable {I : Type v} (l : Filter I) (ι : I → Type u)
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (p : ∀ i, MvPolynomial (ι i) ℝ) (d : ℕ)
    (X Z : (i : I) → (ι i → ℝ) → ℝ) (χ : I → ℝ)

/-- Genuine Gaussian polynomial anti-concentration supplies the lower
norm-exponent tail from a scalar witness, without a CW assumption. -/
theorem gaussian_polynomial_witness_lower_tail_tendsto_zero
    (a b ε c q K : ℝ) (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q)
    (hp : ∀ i, (p i).totalDegree ≤ d)
    (hχpos : ∀ i, 0 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i x, 0 ≤ X i x) (hZ : ∀ i x, 0 ≤ Z i x)
    (hpair : ∀ i x, |MvPolynomial.eval x (p i)| ≤ X i x * Z i x)
    (hintZ : ∀ i, Integrable (fun x => Z i x ^ q) (productGaussian (ι i)))
    (hupperZ : ∀ i, (∫ x, Z i x ^ q ∂productGaussian (ι i)) ≤ K * χ i ^ (q*b))
    (hmean : ∀ i, c * χ i ^ (-a) ≤ |polynomialMean (p i)|) :
    Tendsto (fun i => (productGaussian (ι i)).real
      {x | X i x ≤ χ i ^ (-(a+b)-ε)}) l (𝓝 0) := by
  have hm : ∀ i, polynomialMean (p i) ≠ 0 := by
    intro i hi
    have H := hmean i
    rw [hi, abs_zero] at H
    exact (not_le_of_gt (mul_pos hc (Real.rpow_pos_of_pos (hχpos i) _))) H
  have ht : Tendsto (fun i => χ i ^ (-ε/3)) l (𝓝 0) := by
    simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < ε/3)).comp hχ
  have hs := gaussian_varying_dimension_mean_sublevel_tendsto_zero d l ι p hp hm
    (fun i => χ i ^ (-ε/3)) ht
  exact ScalarWitnessQualitative.lower_power_tail_tendsto_zero
    (fun i => productGaussian (ι i)) l X Z (fun i x => MvPolynomial.eval x (p i)) χ
    a b ε c q K hε hc hq hχpos hχ hX hZ hpair hintZ
    (Eventually.of_forall hupperZ) (Eventually.of_forall hmean) hs

/-- Both logarithmic tails follow from the actual Gaussian polynomial
witness, its mean lower bound, and the two indicated upper moments. -/
theorem gaussian_polynomial_witness_logarithmic_exponent
    (a b r ε c q KX KZ : ℝ) (hr : 0 < r) (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q)
    (hp : ∀ i, (p i).totalDegree ≤ d)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i x, 0 ≤ X i x) (hZ : ∀ i x, 0 ≤ Z i x)
    (hpair : ∀ i x, |MvPolynomial.eval x (p i)| ≤ X i x * Z i x)
    (hintX : ∀ i, Integrable (fun x => X i x ^ r) (productGaussian (ι i)))
    (hupperX : ∀ i, (∫ x, X i x ^ r ∂productGaussian (ι i)) ≤ KX * χ i ^ (-r*(a+b)))
    (hintZ : ∀ i, Integrable (fun x => Z i x ^ q) (productGaussian (ι i)))
    (hupperZ : ∀ i, (∫ x, Z i x ^ q ∂productGaussian (ι i)) ≤ KZ * χ i ^ (q*b))
    (hmean : ∀ i, c * χ i ^ (-a) ≤ |polynomialMean (p i)|) :
    Tendsto (fun i => (productGaussian (ι i)).real
      {x | ε < |-Real.log (X i x)/Real.log (χ i)-(a+b)|}) l (𝓝 0) := by
  have hχpos : ∀ i, 0 < χ i := fun i => lt_trans zero_lt_one (hχone i)
  have hm : ∀ i, polynomialMean (p i) ≠ 0 := by
    intro i hi
    have H := hmean i
    rw [hi, abs_zero] at H
    exact (not_le_of_gt (mul_pos hc (Real.rpow_pos_of_pos (hχpos i) _))) H
  have ht : Tendsto (fun i => χ i ^ (-ε/3)) l (𝓝 0) := by
    simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < ε/3)).comp hχ
  have hs := gaussian_varying_dimension_mean_sublevel_tendsto_zero d l ι p hp hm
    (fun i => χ i ^ (-ε/3)) ht
  exact ScalarWitnessQualitative.logarithmic_exponent_tendsto_probability_zero
    (fun i => productGaussian (ι i)) l X Z (fun i x => MvPolynomial.eval x (p i)) χ
    a b r ε c q KX KZ hr hε hc hq hχone hχ hX hZ hpair hintX
    (Eventually.of_forall hupperX) hintZ (Eventually.of_forall hupperZ) (Eventually.of_forall hmean) hs

/-- Asymptotic network estimates need hold only eventually. A nonzero
leading correlation supplies precisely this form of the mean bound. -/
theorem gaussian_polynomial_witness_logarithmic_exponent_eventually
    (a b r ε c q KX KZ : ℝ) (hr : 0 < r) (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q)
    (hp : ∀ i, (p i).totalDegree ≤ d)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i x, 0 ≤ X i x) (hZ : ∀ i x, 0 ≤ Z i x)
    (hpair : ∀ i x, |MvPolynomial.eval x (p i)| ≤ X i x * Z i x)
    (hintX : ∀ i, Integrable (fun x => X i x ^ r) (productGaussian (ι i)))
    (hupperX : ∀ᶠ i in l, (∫ x, X i x ^ r ∂productGaussian (ι i)) ≤ KX * χ i ^ (-r*(a+b)))
    (hintZ : ∀ i, Integrable (fun x => Z i x ^ q) (productGaussian (ι i)))
    (hupperZ : ∀ᶠ i in l, (∫ x, Z i x ^ q ∂productGaussian (ι i)) ≤ KZ * χ i ^ (q*b))
    (hmean : ∀ᶠ i in l, c * χ i ^ (-a) ≤ |polynomialMean (p i)|) :
    Tendsto (fun i => (productGaussian (ι i)).real
      {x | ε < |-Real.log (X i x)/Real.log (χ i)-(a+b)|}) l (𝓝 0) := by
  classical
  let p' : ∀ i, MvPolynomial (ι i) ℝ := fun i => if polynomialMean (p i) = 0 then 1 else p i
  have hp' : ∀ i, (p' i).totalDegree ≤ d := by
    intro i
    by_cases hm : polynomialMean (p i) = 0
    · simp [p', hm]
    · simpa only [p', if_neg hm] using hp i
  have hm' : ∀ i, polynomialMean (p' i) ≠ 0 := by
    intro i
    by_cases hm : polynomialMean (p i) = 0
    · rw [show p' i = 1 from if_pos hm]
      simp [polynomialMean]
    · simpa only [p', if_neg hm] using hm
  have heq : ∀ᶠ i in l, p' i = p i := by
    filter_upwards [hmean] with i hi
    have hn : polynomialMean (p i) ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hi
      exact (not_le_of_gt (mul_pos hc (Real.rpow_pos_of_pos
        (lt_trans zero_lt_one (hχone i)) _))) hi
    exact if_neg hn
  have ht : Tendsto (fun i => χ i ^ (-ε/3)) l (𝓝 0) := by
    simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < ε/3)).comp hχ
  have hs' := gaussian_varying_dimension_mean_sublevel_tendsto_zero d l ι p' hp' hm'
    (fun i => χ i ^ (-ε/3)) ht
  have hs : Tendsto (fun i => (productGaussian (ι i)).real
      {x | |MvPolynomial.eval x (p i)| ≤ χ i ^ (-ε/3) * |polynomialMean (p i)|}) l (𝓝 0) := by
    apply (Filter.tendsto_congr' (heq.mono (fun i hi => ?_))).mp hs'
    simp only [hi]
  exact ScalarWitnessQualitative.logarithmic_exponent_tendsto_probability_zero
    (fun i => productGaussian (ι i)) l X Z (fun i x => MvPolynomial.eval x (p i)) χ
    a b r ε c q KX KZ hr hε hc hq hχone hχ hX hZ hpair hintX hupperX hintZ hupperZ hmean hs

end Witness

#print axioms gaussian_uniformMeanSmallBall
#print axioms gaussian_varying_dimension_mean_sublevel_tendsto_zero
#print axioms gaussian_polynomial_witness_lower_tail_tendsto_zero
#print axioms gaussian_polynomial_witness_logarithmic_exponent
#print axioms gaussian_polynomial_witness_logarithmic_exponent_eventually

end
end ReflectedEntropy.GaussianPolynomialSmallBall
