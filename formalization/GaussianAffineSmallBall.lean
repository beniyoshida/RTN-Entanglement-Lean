import GaussianSmallBall
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
# Actual Gaussian affine-polynomial small-ball estimates

The input measure is the genuine finite product of standard Gaussian laws.
Linear combinations have their exact Gaussian law, derived from characteristic
functions and finite product integration rather than assumed.
-/

namespace ReflectedEntropy.GaussianAffineSmallBall

open MeasureTheory ProbabilityTheory Set
open GaussianMoments GaussianSmallBall
open scoped BigOperators NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

def linearForm (a : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, a i * x i

def coefficientVariance (a : ι → ℝ) : ℝ≥0 :=
  ⟨∑ i, a i ^ 2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩

theorem linearForm_measurable (a : ι → ℝ) : Measurable (linearForm a) := by
  unfold linearForm
  fun_prop

/-- The exact characteristic function of an arbitrary finite Gaussian
linear combination, including zero coefficients and empty input dimension. -/
theorem linearForm_charFun (a : ι → ℝ) (t : ℝ) :
    charFun ((productGaussian ι).map (linearForm a)) t =
      Complex.exp (-(coefficientVariance a : ℂ) * (t : ℂ) ^ 2 / 2) := by
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  rw [charFun_apply_real, integral_map (linearForm_measurable a).aemeasurable
    ((by fun_prop : Continuous (fun x : ℝ =>
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable)]
  have heq (x : ι → ℝ) :
      Complex.exp ((t : ℂ) * (linearForm a x : ℂ) * Complex.I) =
        ∏ i, Complex.exp (((a i * t : ℝ) : ℂ) * (x i : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [linearForm, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [heq]
  change (∫ x : ι → ℝ, ∏ i,
    Complex.exp (((a i * t : ℝ) : ℂ) * (x i : ℂ) * Complex.I)) = _
  rw [integral_fintype_prod_eq_prod ι
    (fun i (x : ℝ) => Complex.exp (((a i * t : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have hcoord (i : ι) : (∫ x : ℝ,
      Complex.exp (((a i * t : ℝ) : ℂ) * (x : ℂ) * Complex.I)) =
        Complex.exp (-(((a i * t : ℝ) : ℂ) ^ 2) / 2) := by
    simpa [standardGaussian, charFun_apply_real, neg_div] using
      (charFun_gaussianReal (μ := 0) (v := 1) (a i * t))
  simp_rw [hcoord]
  rw [← Complex.exp_sum]
  congr 1
  simp only [coefficientVariance, NNReal.coe_mk, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_mul, Finset.sum_div, Finset.sum_neg_distrib,
    Finset.sum_mul, mul_pow]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- A genuine arbitrary-dimensional Gaussian linear functional has variance
equal to the sum of squares of its coefficients. -/
theorem linearForm_map (a : ι → ℝ) :
    (productGaussian ι).map (linearForm a) = gaussianReal 0 (coefficientVariance a) := by
  letI : IsProbabilityMeasure ((productGaussian ι).map (linearForm a)) :=
    isProbabilityMeasure_map (linearForm_measurable a).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [linearForm_charFun, charFun_gaussianReal]
  simp
  congr 1
  ring

/-- The exact law of every scalar affine Gaussian polynomial. -/
theorem affineForm_map (a : ι → ℝ) (b : ℝ) :
    (productGaussian ι).map (fun x => linearForm a x + b) =
      gaussianReal b (coefficientVariance a) := by
  change (productGaussian ι).map ((fun y : ℝ => y + b) ∘ linearForm a) = _
  rw [← Measure.map_map (by fun_prop : Measurable (fun y : ℝ => y + b))
    (linearForm_measurable a),
    linearForm_map, gaussianReal_map_add_const]
  simp

/-- An elementary Gaussian density decay bound, used to make affine
small-ball constants uniform over the mean as well as the variance. -/
theorem mul_exp_neg_sq_le_one (u : ℝ) :
    u * Real.exp (-(u ^ 2) / 2) ≤ 1 := by
  have h : u ≤ Real.exp (u ^ 2 / 2) := by
    have hexp := Real.add_one_le_exp (u ^ 2 / 2)
    nlinarith [sq_nonneg (u - 1)]
  rw [show -(u ^ 2) / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
  exact (div_le_one (Real.exp_pos _)).mpr h

/-- Integrating a pointwise density bound over an actual Gaussian interval. -/
theorem standardGaussian_interval_of_pdf_le (c r M : ℝ) (hr : 0 ≤ r)
    (hpdf : ∀ x ∈ Icc (c - r) (c + r), gaussianPDFReal 0 1 x ≤ M) :
    standardGaussian.real (Icc (c - r) (c + r)) ≤ 2 * r * M := by
  rw [measureReal_def, standardGaussian, gaussianReal_apply_eq_integral 0 (one_ne_zero)]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
  have hconst : IntegrableOn (fun _ : ℝ => M) (Icc (c - r) (c + r)) volume :=
    integrableOn_const.mpr (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have h := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).restrict hconst
    measurableSet_Icc hpdf
  have hlen : (c + r) - (c - r) = 2 * r := by ring
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Icc, hlen, ENNReal.toReal_ofReal (show 0 ≤ 2 * r by positivity),
    smul_eq_mul] using h

def affineSmallBallConstant : ℝ := 8 * (gaussianPeak + 1)

theorem affineSmallBallConstant_ge_four : 4 ≤ affineSmallBallConstant := by
  unfold affineSmallBallConstant
  linarith [gaussianPeak_pos]

/-- An interval far from the Gaussian mean has an exponentially improved
density bound, essential for affine L2 normalization with large intercept. -/
theorem standardGaussian_offcenter_interval (c r : ℝ) (hr : 0 ≤ r)
    (hfar : r ≤ |c| / 2) :
    standardGaussian.real (Icc (c - r) (c + r)) ≤
      2 * r * (gaussianPeak * Real.exp (-(c ^ 2) / 8)) := by
  apply standardGaussian_interval_of_pdf_le c r _ hr
  intro x hx
  have hdist : |x - c| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : |c| ≤ |x| + |x - c| := by
    calc
      |c| = |x - (x - c)| := by congr 1; ring
      _ ≤ |x| + |x - c| := abs_sub _ _
  have hxabs : |c| / 2 ≤ |x| := by linarith
  have hsq : c ^ 2 / 4 ≤ x ^ 2 := by
    nlinarith [sq_abs c, sq_abs x, sq_nonneg (|x| - |c| / 2)]
  have he : -(x ^ 2) / 2 ≤ -(c ^ 2) / 8 := by linarith
  change (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ *
    Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ))) ≤ _
  simp only [mul_one, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) gaussianPeak_pos.le

/-- A uniform Gaussian interval estimate normalized by the true affine
second moment. The same numerical constant works for every center. -/
theorem standardGaussian_normalized_interval (c t : ℝ) (ht : 0 < t) :
    standardGaussian.real (Icc (c - t * Real.sqrt (1 + c ^ 2))
      (c + t * Real.sqrt (1 + c ^ 2))) ≤ affineSmallBallConstant * t := by
  have hC := affineSmallBallConstant_ge_four
  have hP := gaussianPeak_pos
  have hD : 0 ≤ Real.sqrt (1 + c ^ 2) := Real.sqrt_nonneg _
  by_cases htlarge : 1 / 4 ≤ t
  · have hprob : standardGaussian.real (Icc (c - t * Real.sqrt (1 + c ^ 2))
        (c + t * Real.sqrt (1 + c ^ 2))) ≤ 1 := by
      simpa using measureReal_mono (μ := standardGaussian) (subset_univ _)
    exact hprob.trans (by nlinarith)
  · by_cases hc : |c| ≤ 1
    · have hDle : Real.sqrt (1 + c ^ 2) ≤ 2 := by
        apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr
        nlinarith [sq_abs c, mul_self_le_mul_self (abs_nonneg c) hc]
      apply (standardGaussian_interval c (t * Real.sqrt (1 + c ^ 2))
        (mul_nonneg ht.le hD)).trans
      unfold affineSmallBallConstant
      nlinarith [mul_le_mul_of_nonneg_left hDle ht.le]
    · have hcpos : 1 < |c| := lt_of_not_ge hc
      have hDle : Real.sqrt (1 + c ^ 2) ≤ 2 * |c| := by
        apply (Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ 2 * |c|)).mpr
        nlinarith [sq_abs c]
      have hrad : t * Real.sqrt (1 + c ^ 2) ≤ |c| / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hDle ht.le]
      have hdecay : |c| * Real.exp (-(c ^ 2) / 8) ≤ 2 := by
        have h := mul_exp_neg_sq_le_one (|c| / 2)
        have he : -((|c| / 2) ^ 2) / 2 = -(c ^ 2) / 8 := by rw [div_pow, sq_abs]; ring
        rw [he] at h
        linarith
      apply (standardGaussian_offcenter_interval c
        (t * Real.sqrt (1 + c ^ 2)) (mul_nonneg ht.le hD) hrad).trans
      have hExp := Real.exp_pos (-(c ^ 2) / 8)
      calc
        _ ≤ 2 * (t * (2 * |c|)) * (gaussianPeak * Real.exp (-(c ^ 2) / 8)) := by
          gcongr
        _ ≤ 8 * gaussianPeak * t := by
          nlinarith [mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ 4 * gaussianPeak * t)]
        _ ≤ _ := by unfold affineSmallBallConstant; nlinarith

/-- The actual second moment of a scalar affine Gaussian polynomial. -/
theorem standardGaussian_affine_secondMoment (s b : ℝ) :
    (∫ x : ℝ, |s * x + b| ^ 2 ∂standardGaussian) = s ^ 2 + b ^ 2 := by
  have h₁ : Integrable (fun x : ℝ => x) standardGaussian := by
    simpa using standardGaussian_integrable_pow 1
  have h₂ := standardGaussian_integrable_pow 2
  have hm₁ : (∫ x : ℝ, x ∂standardGaussian) = 0 := by
    simpa using standardGaussian_moment_one
  have hm₂ : (∫ x : ℝ, x ^ 2 ∂standardGaussian) = 1 := by
    simpa using standardGaussian_moment_even 1
  calc
    _ = ∫ x : ℝ, (s ^ 2 * x ^ 2 + (2 * s * b) * x) + b ^ 2 ∂standardGaussian := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp only; rw [sq_abs]; ring)
    _ = _ := by
      have houter := integral_add ((h₂.const_mul (s ^ 2)).add (h₁.const_mul (2 * s * b)))
        (integrable_const (b ^ 2))
      have hinner := integral_add (h₂.const_mul (s ^ 2)) (h₁.const_mul (2 * s * b))
      simp only [Pi.add_apply] at houter hinner
      rw [houter, hinner, integral_const_mul,
        integral_const_mul, hm₁, hm₂]
      simp

/-- A genuine L2-normalized Carbery--Wright estimate for all real affine
polynomials in one Gaussian variable, uniformly over slope and intercept. -/
theorem standardGaussian_affine_smallBall (s b t : ℝ)
    (hP : 0 < s ^ 2 + b ^ 2) (ht : 0 < t) :
    standardGaussian.real {x : ℝ | |s * x + b| ≤ t * Real.sqrt (s ^ 2 + b ^ 2)} ≤
      affineSmallBallConstant * t := by
  by_cases hs : s = 0
  · subst s
    have hb : 0 < |b| := by
      apply abs_pos.mpr
      intro hb
      simp [hb] at hP
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_mul,
      Real.sqrt_sq_eq_abs]
    by_cases htlarge : 1 ≤ t
    · have hprob : standardGaussian.real {x : ℝ | |b| ≤ t * |b|} ≤ 1 := by
        simpa using measureReal_mono (μ := standardGaussian) (subset_univ _)
      exact hprob.trans (by nlinarith [affineSmallBallConstant_ge_four])
    · have hset : {x : ℝ | |b| ≤ t * |b|} = ∅ := by
        ext x
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        nlinarith
      rw [hset, measureReal_empty]
      exact mul_nonneg (le_trans (by norm_num) affineSmallBallConstant_ge_four) ht.le
  · let c : ℝ := -b / s
    have hroot : Real.sqrt (s ^ 2 + b ^ 2) = |s| * Real.sqrt (1 + c ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs s, ← Real.sqrt_mul (sq_nonneg s)]
      congr 1
      dsimp [c]
      field_simp [hs]
    have hset : {x : ℝ | |s * x + b| ≤ t * Real.sqrt (s ^ 2 + b ^ 2)} =
        Icc (c - t * Real.sqrt (1 + c ^ 2)) (c + t * Real.sqrt (1 + c ^ 2)) := by
      ext x
      have heq : s * x + b = s * (x - c) := by dsimp [c]; field_simp [hs]; ring
      rw [mem_setOf_eq, heq, abs_mul, hroot,
        show t * (|s| * Real.sqrt (1 + c ^ 2)) =
          |s| * (t * Real.sqrt (1 + c ^ 2)) by ring,
        mul_le_mul_left (abs_pos.mpr hs), abs_le]
      simp only [mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hset]
    exact standardGaussian_normalized_interval c t ht

/-- Every real Gaussian law is realized by scaling and shifting the genuine
standard Gaussian, including the zero-variance constant law. -/
theorem gaussianReal_standard_representation (b : ℝ) (v : ℝ≥0) :
    standardGaussian.map (fun x : ℝ => Real.sqrt (v : ℝ) * x + b) = gaussianReal b v := by
  have hvar : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = v := by
    apply Subtype.ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one,
      Real.sq_sqrt v.coe_nonneg]
    rfl
  change standardGaussian.map
    ((fun y : ℝ => y + b) ∘ (fun x : ℝ => Real.sqrt (v : ℝ) * x)) = _
  rw [← Measure.map_map (by fun_prop : Measurable (fun y : ℝ => y + b))
    (by fun_prop : Measurable (fun x : ℝ => Real.sqrt (v : ℝ) * x)), standardGaussian,
    gaussianReal_map_const_mul, gaussianReal_map_add_const, hvar]
  simp

/-- The L2 normalizer is the actual finite-dimensional Gaussian integral. -/
theorem affineForm_secondMoment (a : ι → ℝ) (b : ℝ) :
    (∫ x, |linearForm a x + b| ^ 2 ∂productGaussian ι) =
      (coefficientVariance a : ℝ) + b ^ 2 := by
  calc
    _ = ∫ y : ℝ, |y| ^ 2 ∂((productGaussian ι).map (fun x => linearForm a x + b)) :=
      (integral_map ((linearForm_measurable a).add_const b).aemeasurable
        (continuous_abs.pow 2).aestronglyMeasurable).symm
    _ = ∫ y : ℝ, |y| ^ 2 ∂gaussianReal b (coefficientVariance a) := by rw [affineForm_map]
    _ = ∫ z : ℝ, |Real.sqrt (coefficientVariance a : ℝ) * z + b| ^ 2
        ∂standardGaussian := by
      rw [← gaussianReal_standard_representation,
        integral_map (by fun_prop : Measurable (fun x : ℝ =>
          Real.sqrt (coefficientVariance a : ℝ) * x + b)).aemeasurable
          (continuous_abs.pow 2).aestronglyMeasurable]
    _ = _ := by
      rw [standardGaussian_affine_secondMoment,
        Real.sq_sqrt (coefficientVariance a).coe_nonneg]

/-- Genuine scalar Gaussian Carbery--Wright for every nonzero affine
polynomial in arbitrary finite input dimension. The numerical constant is
independent of the input dimension, coefficients, and intercept. -/
theorem affineForm_L2_smallBall (a : ι → ℝ) (b t : ℝ)
    (hP : 0 < (coefficientVariance a : ℝ) + b ^ 2) (ht : 0 < t) :
    (productGaussian ι).real {x | |linearForm a x + b| ≤
      t * Real.sqrt (∫ z, |linearForm a z + b| ^ 2 ∂productGaussian ι)} ≤
        affineSmallBallConstant * t := by
  rw [affineForm_secondMoment]
  have hset : MeasurableSet {y : ℝ | |y| ≤
      t * Real.sqrt ((coefficientVariance a : ℝ) + b ^ 2)} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hs : Real.sqrt (coefficientVariance a : ℝ) ^ 2 = (coefficientVariance a : ℝ) :=
    Real.sq_sqrt (coefficientVariance a).coe_nonneg
  calc
    _ = ((productGaussian ι).map (fun x => linearForm a x + b)).real
        {y : ℝ | |y| ≤ t * Real.sqrt ((coefficientVariance a : ℝ) + b ^ 2)} :=
      (map_measureReal_apply ((linearForm_measurable a).add_const b) hset).symm
    _ = (standardGaussian.map (fun x : ℝ => Real.sqrt (coefficientVariance a : ℝ) * x + b)).real
        {y : ℝ | |y| ≤ t * Real.sqrt ((coefficientVariance a : ℝ) + b ^ 2)} := by
      rw [affineForm_map, gaussianReal_standard_representation]
    _ = standardGaussian.real {x : ℝ | |Real.sqrt (coefficientVariance a : ℝ) * x + b| ≤
        t * Real.sqrt ((coefficientVariance a : ℝ) + b ^ 2)} :=
      map_measureReal_apply (by fun_prop) hset
    _ ≤ _ := by
      simpa only [hs] using standardGaussian_affine_smallBall
        (Real.sqrt (coefficientVariance a : ℝ)) b t (by rw [hs]; exact hP) ht

/-- The mean-normalized form needed by a scalar replica observable.
It follows from the proved L2 bound and the exact affine second moment. -/
theorem affineForm_intercept_smallBall (a : ι → ℝ) (b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) :
    (productGaussian ι).real {x | |linearForm a x + b| ≤ t * |b|} ≤
      affineSmallBallConstant * t := by
  have hP : 0 < (coefficientVariance a : ℝ) + b ^ 2 :=
    add_pos_of_nonneg_of_pos (coefficientVariance a).coe_nonneg (sq_pos_of_ne_zero hb)
  apply (measureReal_mono (s₂ := {x | |linearForm a x + b| ≤
    t * Real.sqrt (∫ z, |linearForm a z + b| ^ 2 ∂productGaussian ι)}) ?_).trans
    (affineForm_L2_smallBall a b t hP ht)
  intro x hx
  rw [affineForm_secondMoment]
  change |linearForm a x + b| ≤ t * Real.sqrt ((coefficientVariance a : ℝ) + b ^ 2)
  change |linearForm a x + b| ≤ t * |b| at hx
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [← Real.sqrt_sq_eq_abs b]
  apply Real.sqrt_le_sqrt
  linarith [(coefficientVariance a).coe_nonneg]

theorem standardGaussian_affine_mean (s b : ℝ) :
    (∫ x : ℝ, s * x + b ∂standardGaussian) = b := by
  have h₁ : Integrable (fun x : ℝ => x) standardGaussian := by
    simpa using standardGaussian_integrable_pow 1
  have hm₁ : (∫ x : ℝ, x ∂standardGaussian) = 0 := by
    simpa using standardGaussian_moment_one
  have hadd := integral_add (h₁.const_mul s) (integrable_const b)
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_const_mul, hm₁]
  simp

/-- The intercept is the actual expectation, not a supplied normalization. -/
theorem affineForm_mean (a : ι → ℝ) (b : ℝ) :
    (∫ x, linearForm a x + b ∂productGaussian ι) = b := by
  calc
    _ = ∫ y : ℝ, y ∂((productGaussian ι).map (fun x => linearForm a x + b)) :=
      (integral_map ((linearForm_measurable a).add_const b).aemeasurable
        continuous_id.aestronglyMeasurable).symm
    _ = ∫ y : ℝ, y ∂gaussianReal b (coefficientVariance a) := by rw [affineForm_map]
    _ = ∫ z : ℝ, Real.sqrt (coefficientVariance a : ℝ) * z + b ∂standardGaussian := by
      rw [← gaussianReal_standard_representation]
      exact integral_map (f := fun y : ℝ => y)
        (by fun_prop : Measurable (fun x : ℝ =>
          Real.sqrt (coefficientVariance a : ℝ) * x + b)).aemeasurable
          continuous_id.aestronglyMeasurable
    _ = b := standardGaussian_affine_mean _ b

/-- Dimension-independent small-ball control normalized by the actual mean,
in the scalar form used for the replica observable. -/
theorem affineForm_mean_smallBall (a : ι → ℝ) (b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) :
    (productGaussian ι).real {x | |linearForm a x + b| ≤
      t * |∫ z, linearForm a z + b ∂productGaussian ι|} ≤ affineSmallBallConstant * t := by
  rw [affineForm_mean]
  exact affineForm_intercept_smallBall a b t hb ht

#print axioms linearForm_measurable
#print axioms linearForm_charFun
#print axioms linearForm_map
#print axioms affineForm_map
#print axioms mul_exp_neg_sq_le_one
#print axioms standardGaussian_interval_of_pdf_le
#print axioms affineSmallBallConstant_ge_four
#print axioms standardGaussian_offcenter_interval
#print axioms standardGaussian_normalized_interval
#print axioms standardGaussian_affine_secondMoment
#print axioms standardGaussian_affine_smallBall
#print axioms gaussianReal_standard_representation
#print axioms affineForm_secondMoment
#print axioms affineForm_L2_smallBall
#print axioms affineForm_intercept_smallBall
#print axioms standardGaussian_affine_mean
#print axioms affineForm_mean
#print axioms affineForm_mean_smallBall

end

end ReflectedEntropy.GaussianAffineSmallBall
