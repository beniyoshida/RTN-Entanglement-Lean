import GaussianSmallBall
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dimension-free Gaussian diagonal quadratic small balls

Actual nonnegative weighted sums of squares are controlled by their Laplace
integrals. The coefficient count is arbitrary. The result does not assert
orthogonal diagonalization of a general matrix-valued quadratic form.
-/

namespace ReflectedEntropy.GaussianQuadraticSmallBall
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments
open scoped BigOperators ENNReal NNReal

/-- The exact actual Gaussian Laplace integral of a square. -/
theorem gaussian_square_laplace (s : ℝ) (hs : 0 ≤ s) :
    (∫ x : ℝ, Real.exp (-s * x ^ 2) ∂standardGaussian) =
      1 / Real.sqrt (1 + 2 * s) := by
  rw [standardGaussian, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (-s * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s + 1 / 2) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian]
  have hb : 0 < s + 1 / 2 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (s + 1 / 2)) =
      Real.sqrt (Real.pi / (s + 1 / 2)) / Real.sqrt (2 * Real.pi) by ring,
    ← Real.sqrt_div (div_nonneg Real.pi_pos.le hb.le)]
  rw [show Real.pi / (s + 1 / 2) / (2 * Real.pi) = 1 / (1 + 2 * s) by
    field_simp; ring]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

def diagonalQuadratic {ι : Type*} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, w i * x i ^ 2

theorem diagonalQuadratic_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) : 0 ≤ diagonalQuadratic w x :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

theorem quadratic_laplace_integrable {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x => Real.exp (-s * diagonalQuadratic w x)) (productGaussian ι) := by
  apply (integrable_const (1 : ℝ)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold diagonalQuadratic
    fun_prop
  · apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (diagonalQuadratic_nonneg w hw x)

/-- Independence factorizes the actual quadratic Laplace integral. -/
theorem quadratic_laplace {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x, Real.exp (-s * diagonalQuadratic w x) ∂productGaussian ι) =
      ∏ i, 1 / Real.sqrt (1 + 2 * s * w i) := by
  have heq : (fun x : ι → ℝ => Real.exp (-s * diagonalQuadratic w x)) =
      fun x => ∏ i, Real.exp (-(s * w i) * x i ^ 2) := by
    funext x
    rw [diagonalQuadratic, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  rw [heq]
  letI : MeasureSpace ℝ := ⟨standardGaussian⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) :=
    inferInstanceAs (IsProbabilityMeasure standardGaussian)
  change (∫ x : ι → ℝ, ∏ i, Real.exp (-(s * w i) * x i ^ 2)) = _
  rw [integral_fintype_prod_eq_prod ι (E := fun _ => ℝ)
    (fun i x => Real.exp (-(s * w i) * x ^ 2))]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [mul_assoc] using gaussian_square_laplace (s * w i) (mul_nonneg hs (hw i))

theorem one_add_sum_le_prod {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) : 1 + ∑ i ∈ S, u i ≤ ∏ i ∈ S, (1 + u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hua := hu a (Finset.mem_insert_self _ _)
    have huS : ∀ i ∈ S, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have H := ih huS
    have hsum : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg huS
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg hua hsum]

/-- Squaring removes all square roots in the exact Laplace product. -/
theorem quadratic_laplace_sq {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x, Real.exp (-s * diagonalQuadratic w x) ∂productGaussian ι) ^ 2 =
      1 / ∏ i, (1 + 2 * s * w i) := by
  rw [quadratic_laplace w hw s hs, ← Finset.prod_pow]
  have hsqrt : ∀ i, Real.sqrt (1 + 2 * s * w i) ^ 2 = 1 + 2 * s * w i :=
    fun i => Real.sq_sqrt (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by norm_num) hs) (hw i)))
  simp_rw [div_pow, one_pow, hsqrt]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

/-- A dimension-free Laplace bound for normalized diagonal PSD quadratics. -/
theorem quadratic_laplace_sq_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (htrace : ∑ i, w i = 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (∫ x, Real.exp (-s * diagonalQuadratic w x) ∂productGaussian ι) ^ 2 ≤
      1 / (1 + 2 * s) := by
  rw [quadratic_laplace_sq w hw s hs]
  have H := one_add_sum_le_prod Finset.univ (fun i => 2 * s * w i)
    (fun i _ => mul_nonneg (mul_nonneg (by norm_num) hs) (hw i))
  rw [← Finset.mul_sum, htrace, mul_one] at H
  exact one_div_le_one_div_of_le (by positivity) H

/-- Genuine dimension-free quadratic Gaussian anti-concentration.
The coordinate count and all normalized nonnegative weights are arbitrary. -/
theorem gaussian_diagonal_quadratic_smallBall {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (htrace : ∑ i, w i = 1)
    (ε : ℝ) (hε : 0 < ε) :
    (productGaussian ι).real {x | diagonalQuadratic w x ≤ ε} ≤
      Real.exp 1 * Real.sqrt ε := by
  let L : ℝ := ∫ x, Real.exp (-(1 / ε) * diagonalQuadratic w x) ∂productGaussian ι
  have hs : 0 ≤ 1 / ε := by positivity
  have Hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := productGaussian ι)
    (ae_of_all _ (fun x => (Real.exp_pos (-(1 / ε) * diagonalQuadratic w x)).le))
    (quadratic_laplace_integrable w hw (1 / ε) hs) (Real.exp (-1))
  have hsub : {x | diagonalQuadratic w x ≤ ε} ⊆
      {x | Real.exp (-1) ≤ Real.exp (-(1 / ε) * diagonalQuadratic w x)} := by
    intro x hx
    apply Real.exp_le_exp.mpr
    change diagonalQuadratic w x ≤ ε at hx
    have H := (div_le_one hε).mpr hx
    rw [show -(1 / ε) * diagonalQuadratic w x = -(diagonalQuadratic w x / ε) by ring]
    exact neg_le_neg H
  have H : Real.exp (-1) * (productGaussian ι).real {x | diagonalQuadratic w x ≤ ε} ≤ L :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans Hmarkov
  have HLsq := quadratic_laplace_sq_le w hw htrace (1 / ε) hs
  have Hrecip : 1 / (1 + 2 * (1 / ε)) ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + 2 * (1 / ε))).mpr
    have heq : ε * (1 + 2 * (1 / ε)) = ε + 2 := by field_simp
    rw [heq]
    linarith
  have HL : L ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (HLsq.trans Hrecip)
  have H' : (productGaussian ι).real {x | diagonalQuadratic w x ≤ ε} ≤ Real.exp 1 * L := by
    have Hdiv : (productGaussian ι).real {x | diagonalQuadratic w x ≤ ε} ≤ L / Real.exp (-1) :=
      (le_div_iff₀ (Real.exp_pos (-1))).mpr (by simpa only [mul_comm] using H)
    simpa only [Real.exp_neg, div_inv_eq_mul, mul_comm] using Hdiv
  exact H'.trans (mul_le_mul_of_nonneg_left HL (Real.exp_pos _).le)

theorem diagonalQuadratic_mean {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (∫ x, diagonalQuadratic w x ∂productGaussian ι) = ∑ i, w i := by
  classical
  have heq (i : ι) (x : ι → ℝ) :
      (∏ j, x j ^ (if j = i then 2 else 0)) = x i ^ 2 := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have H := productGaussian_polynomial ι ι w (fun i j => if j = i then 2 else 0)
  simp only [heq] at H
  have hg (i j : ι) : gaussianMonomialValue (if j = i then 2 else 0) = 1 := by
    by_cases hj : j = i <;> simp [hj, gaussianMonomialValue]
  simp only [hg, Finset.prod_const_one, mul_one] at H
  exact H

/-- The trace normalization is the actual absolute first Gaussian moment. -/
theorem diagonalQuadratic_abs_mean {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∫ x, |diagonalQuadratic w x| ∂productGaussian ι) = ∑ i, w i := by
  simp_rw [abs_of_nonneg (diagonalQuadratic_nonneg w hw _)]
  exact diagonalQuadratic_mean w

/-- The normalized quadratic result written with its actual Gaussian L1 norm. -/
theorem gaussian_diagonal_quadratic_L1_smallBall {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (htrace : ∑ i, w i = 1)
    (ε : ℝ) (hε : 0 < ε) :
    (productGaussian ι).real {x | |diagonalQuadratic w x| ≤
      ε * ∫ y, |diagonalQuadratic w y| ∂productGaussian ι} ≤ Real.exp 1 * Real.sqrt ε := by
  simp_rw [diagonalQuadratic_abs_mean w hw, htrace, mul_one,
    abs_of_nonneg (diagonalQuadratic_nonneg w hw _)]
  exact gaussian_diagonal_quadratic_smallBall w hw htrace ε hε

#print axioms diagonalQuadratic_mean
#print axioms diagonalQuadratic_abs_mean
#print axioms gaussian_diagonal_quadratic_L1_smallBall

#print axioms one_add_sum_le_prod
#print axioms quadratic_laplace_sq
#print axioms quadratic_laplace_sq_le
#print axioms gaussian_diagonal_quadratic_smallBall

#print axioms gaussian_square_laplace
#print axioms diagonalQuadratic_nonneg
#print axioms quadratic_laplace_integrable
#print axioms quadratic_laplace

end
end ReflectedEntropy.GaussianQuadraticSmallBall
