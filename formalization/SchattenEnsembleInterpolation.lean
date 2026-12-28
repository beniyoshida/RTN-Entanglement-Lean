import NetworkPolynomialIntegrable
import PhysicalMatrixEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Real moments of actual random matrices

Finite singular-value Hölder and measure Hölder give interpolation directly
on a measurable matrix family. No measurable choice of singular vectors or
ensemble spectral counting measure is assumed. For polynomial Gaussian
matrices every integrability premise is discharged by the proved polynomial
integrability theorem.
-/

namespace ReflectedEntropy.SchattenEnsembleInterpolation
noncomputable section
open MeasureTheory Matrix ReflectedState SingularValueMoments SchattenInequalities
open SchattenMeasurable NetworkPolynomialParts NetworkPolynomial NetworkPolynomialIntegrable
open SchattenTriangle
open GaussianStein GaussianMoments GaussianHermiteTensor
open scoped BigOperators ENNReal

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

theorem singularMoment_interpolation (C : Matrix A B ℂ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    singularMoment C ((1 - θ) * a + θ * b) ≤
      singularMoment C a ^ (1 - θ) * singularMoment C b ^ θ := by
  simpa only [weightedRealMoment, singularMoment, one_mul] using
    weighted_moment_interpolation (positiveSingularSpectrum C) (fun _ => 1)
      (singularValue C) (fun _ _ => zero_le_one) (fun i _ => singularValue_nonneg C i)
      a b θ ha hb hθ₀ hθ₁

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_singularMoment_interpolation (μ : Measure Ω)
    (C : Ω → Matrix A B ℂ) (hC : Measurable C) (a b θ : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (singularMoment (C ω) ((1 - θ) * a + θ * b)) ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (singularMoment (C ω) a) ∂μ) ^ (1 - θ) *
        (∫⁻ ω, ENNReal.ofReal (singularMoment (C ω) b) ∂μ) ^ θ := by
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (singularMoment (C ω) a) ^ (1 - θ) *
        ENNReal.ofReal (singularMoment (C ω) b) ^ θ ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg (singularMoment_nonneg _ _) (by linarith),
        ENNReal.ofReal_rpow_of_nonneg (singularMoment_nonneg _ _) hθ₀,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (singularMoment_nonneg _ _) _)]
      exact ENNReal.ofReal_le_ofReal (singularMoment_interpolation (C ω) a b θ
        (by linarith) (by linarith) hθ₀ hθ₁)
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le
      (((measurable_singularMoment a ha).comp hC).ennreal_ofReal.aemeasurable)
      (((measurable_singularMoment b hb).comp hC).ennreal_ofReal.aemeasurable)
      (by linarith) hθ₀ (by ring)

theorem integral_singularMoment_interpolation (μ : Measure Ω)
    (C : Ω → Matrix A B ℂ) (hC : Measurable C) (a b θ : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hi : Integrable (fun ω => singularMoment (C ω) ((1 - θ) * a + θ * b)) μ)
    (hia : Integrable (fun ω => singularMoment (C ω) a) μ)
    (hib : Integrable (fun ω => singularMoment (C ω) b) μ) :
    (∫ ω, singularMoment (C ω) ((1 - θ) * a + θ * b) ∂μ) ≤
      (∫ ω, singularMoment (C ω) a ∂μ) ^ (1 - θ) *
        (∫ ω, singularMoment (C ω) b ∂μ) ^ θ := by
  have hna : 0 ≤ ∫ ω, singularMoment (C ω) a ∂μ :=
    integral_nonneg (fun ω => singularMoment_nonneg (C ω) a)
  have hnb : 0 ≤ ∫ ω, singularMoment (C ω) b ∂μ :=
    integral_nonneg (fun ω => singularMoment_nonneg (C ω) b)
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hna _) (Real.rpow_nonneg hnb _))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun ω => singularMoment_nonneg _ _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hna _),
    ← ENNReal.ofReal_rpow_of_nonneg hna (by linarith),
    ← ENNReal.ofReal_rpow_of_nonneg hnb hθ₀,
    ofReal_integral_eq_lintegral_ofReal hia (ae_of_all _ (fun ω => singularMoment_nonneg _ _)),
    ofReal_integral_eq_lintegral_ofReal hib (ae_of_all _ (fun ω => singularMoment_nonneg _ _))]
  exact lintegral_singularMoment_interpolation μ C hC a b θ ha hb hθ₀ hθ₁

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]

theorem polynomial_singularMoment_integrable (M : Matrix A B (Poly J))
    (p : ℝ) (hp : 1 < p) :
    Integrable (fun x : ScalarIndex J → ℝ =>
      singularMoment (M.map (fun r => evalReal r x)) p) (productGaussian (ScalarIndex J)) := by
  classical
  have H := schatten_rpow_integrable M p p hp (by linarith)
  simpa only [schatten_pow _ p (by linarith : 0 < p)] using H

theorem polynomial_integral_singularMoment_interpolation (M : Matrix A B (Poly J))
    (a b θ : ℝ) (ha : 1 < a) (hb : 1 < b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (∫ x : ScalarIndex J → ℝ, singularMoment (M.map (fun r => evalReal r x))
      ((1 - θ) * a + θ * b) ∂productGaussian (ScalarIndex J)) ≤
    (∫ x : ScalarIndex J → ℝ, singularMoment (M.map (fun r => evalReal r x)) a
      ∂productGaussian (ScalarIndex J)) ^ (1 - θ) *
    (∫ x : ScalarIndex J → ℝ, singularMoment (M.map (fun r => evalReal r x)) b
      ∂productGaussian (ScalarIndex J)) ^ θ := by
  classical
  have hq : 1 < (1 - θ) * a + θ * b := by
    have hm : 1 < min a b := lt_min ha hb
    have hma := mul_nonneg (sub_nonneg.mpr hθ₁) (sub_nonneg.mpr (min_le_left a b))
    have hmb := mul_nonneg hθ₀ (sub_nonneg.mpr (min_le_right a b))
    nlinarith
  exact integral_singularMoment_interpolation _ _ (evaluatedMatrix_continuous M).measurable
    a b θ ha hb hθ₀ hθ₁ (polynomial_singularMoment_integrable M _ hq)
    (polynomial_singularMoment_integrable M a ha) (polynomial_singularMoment_integrable M b hb)

/-- Rank/Frobenius interpolation after averaging over the genuine ensemble. -/
theorem lintegral_rank_frobenius_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Ω → Matrix A B ℂ) (hC : Measurable C) (q R : ℝ)
    (hq₀ : 0 ≤ q) (hq₂ : q ≤ 2) (hR : 0 ≤ R)
    (hrank : ∀ ω, ((C ω).rank : ℝ) ≤ R) :
    (∫⁻ ω, ENNReal.ofReal (singularMoment (C ω) q) ∂μ) ≤
      ENNReal.ofReal (R ^ (1 - q / 2)) *
        (∫⁻ ω, ENNReal.ofReal (frobeniusSq (C ω)) ∂μ) ^ (q / 2) := by
  have hf := ((PhysicalMatrixEntropy.measurable_frobeniusSq).comp hC).ennreal_ofReal
  have Hj := lintegral_moment_interpolation μ (fun ω => ENNReal.ofReal (frobeniusSq (C ω)))
    hf.aemeasurable 0 1 (q / 2) (by norm_num) (by norm_num) (by linarith) (by linarith)
  simp only [mul_zero, mul_one, zero_add, ENNReal.rpow_zero, ENNReal.rpow_one,
    lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, one_mul] at Hj
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (R ^ (1 - q / 2)) *
        ENNReal.ofReal (frobeniusSq (C ω)) ^ (q / 2) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg (frobeniusSq_nonneg _) (by linarith),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR _)]
      exact ENNReal.ofReal_le_ofReal (singularMoment_le_of_rank_frobenius_bounds
        (C ω) q R (frobeniusSq (C ω)) hq₀ hq₂ hR (hrank ω) le_rfl)
    _ = ENNReal.ofReal (R ^ (1 - q / 2)) *
        ∫⁻ ω, ENNReal.ofReal (frobeniusSq (C ω)) ^ (q / 2) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_left' Hj _

theorem integral_rank_frobenius_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Ω → Matrix A B ℂ) (hC : Measurable C) (q R : ℝ)
    (hq₀ : 0 ≤ q) (hq₂ : q ≤ 2) (hR : 0 ≤ R)
    (hrank : ∀ ω, ((C ω).rank : ℝ) ≤ R)
    (hiq : Integrable (fun ω => singularMoment (C ω) q) μ)
    (hif : Integrable (fun ω => frobeniusSq (C ω)) μ) :
    (∫ ω, singularMoment (C ω) q ∂μ) ≤
      R ^ (1 - q / 2) * (∫ ω, frobeniusSq (C ω) ∂μ) ^ (q / 2) := by
  have hn : 0 ≤ ∫ ω, frobeniusSq (C ω) ∂μ := integral_nonneg (fun ω => frobeniusSq_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg hn _))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hiq (ae_of_all _ (fun ω => singularMoment_nonneg _ _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hR _),
    ← ENNReal.ofReal_rpow_of_nonneg hn (by linarith),
    ofReal_integral_eq_lintegral_ofReal hif (ae_of_all _ (fun ω => frobeniusSq_nonneg _))]
  exact lintegral_rank_frobenius_bound μ C hC q R hq₀ hq₂ hR hrank

theorem polynomial_integral_rank_frobenius_bound (M : Matrix A B (Poly J))
    (q R : ℝ) (hq₁ : 1 < q) (hq₂ : q ≤ 2) (hR : 0 ≤ R)
    (hrank : ∀ x : ScalarIndex J → ℝ, ((M.map (fun r => evalReal r x)).rank : ℝ) ≤ R) :
    (∫ x : ScalarIndex J → ℝ, singularMoment (M.map (fun r => evalReal r x)) q
      ∂productGaussian (ScalarIndex J)) ≤
      R ^ (1 - q / 2) * (∫ x : ScalarIndex J → ℝ,
        frobeniusSq (M.map (fun r => evalReal r x)) ∂productGaussian (ScalarIndex J)) ^ (q / 2) := by
  classical
  have hif := frobeniusSq_rpow_integrable M 1 (by norm_num)
  simp only [Real.rpow_one] at hif
  exact integral_rank_frobenius_bound _ _ (evaluatedMatrix_continuous M).measurable
    q R (by linarith) hq₂ hR hrank (polynomial_singularMoment_integrable M q hq₁) hif

/-- The geometric dual exponent, including constants from finite centering sums. -/
theorem polynomial_expected_dual_bound (M : Matrix A B (Poly J))
    (q χ Cᵣ Cₘ gap internal : ℝ) (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    (hχ : 0 < χ) (hCᵣ : 0 ≤ Cᵣ) (hCₘ : 0 ≤ Cₘ)
    (hrank : ∀ x : ScalarIndex J → ℝ,
      ((M.map (fun r => evalReal r x)).rank : ℝ) ≤ Cᵣ * χ ^ (2 * internal))
    (hfrobenius : (∫ x : ScalarIndex J → ℝ,
      frobeniusSq (M.map (fun r => evalReal r x)) ∂productGaussian (ScalarIndex J)) ≤
      Cₘ * χ ^ (-gap)) :
    (∫ x : ScalarIndex J → ℝ, singularMoment (M.map (fun r => evalReal r x)) q
      ∂productGaussian (ScalarIndex J)) ≤
      Cᵣ ^ (1 - q / 2) * Cₘ ^ (q / 2) * χ ^ (-replicaCost (q / 2) gap internal) := by
  have H := polynomial_integral_rank_frobenius_bound M q (Cᵣ * χ ^ (2 * internal))
    hq₁ hq₂ (mul_nonneg hCᵣ (Real.rpow_nonneg hχ.le _)) hrank
  have hn : 0 ≤ ∫ x : ScalarIndex J → ℝ,
      frobeniusSq (M.map (fun r => evalReal r x)) ∂productGaussian (ScalarIndex J) :=
    integral_nonneg (fun _ => frobeniusSq_nonneg _)
  apply (H.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hn hfrobenius (by linarith)) (Real.rpow_nonneg
      (mul_nonneg hCᵣ (Real.rpow_nonneg hχ.le _)) _))).trans_eq
  rw [Real.mul_rpow hCᵣ (Real.rpow_nonneg hχ.le _),
    Real.mul_rpow hCₘ (Real.rpow_nonneg hχ.le _),
    ← Real.rpow_mul hχ.le, ← Real.rpow_mul hχ.le]
  calc
    _ = Cᵣ ^ (1 - q / 2) * Cₘ ^ (q / 2) *
        (χ ^ ((2 * internal) * (1 - q / 2)) * χ ^ ((-gap) * (q / 2))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hχ]
      congr 2
      unfold replicaCost
      ring

#print axioms singularMoment_interpolation
#print axioms lintegral_singularMoment_interpolation
#print axioms integral_singularMoment_interpolation
#print axioms polynomial_singularMoment_integrable
#print axioms polynomial_integral_singularMoment_interpolation
#print axioms lintegral_rank_frobenius_bound
#print axioms integral_rank_frobenius_bound
#print axioms polynomial_integral_rank_frobenius_bound
#print axioms polynomial_expected_dual_bound

end
end ReflectedEntropy.SchattenEnsembleInterpolation
