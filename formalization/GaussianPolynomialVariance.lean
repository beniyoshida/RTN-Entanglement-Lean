import GaussianHermiteTensor

/-!
# Gaussian means and Hermite truncation

These identities concern the actual finite product Gaussian measure and
actual multivariate polynomial evaluation. They supply the mean-preserving
truncation step for dimension-uniform polynomial anti-concentration.
-/

namespace ReflectedEntropy.GaussianPolynomialVariance
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianHermiteTensor
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem tensor_zero (x : ι → ℝ) : tensor (0 : ι → ℕ) x = 1 := by
  simp [tensor, realHermite, Polynomial.hermite_zero]

omit [DecidableEq ι] in
theorem weight_zero : weight (0 : ι → ℕ) = 1 := by
  simp [weight]

omit [DecidableEq ι] in
theorem tensor_integral (a : ι → ℕ) :
    (∫ x, tensor a x ∂productGaussian ι) = if a = 0 then 1 else 0 := by
  simpa only [tensor_zero, mul_one, weight_zero] using
    tensor_orthogonality a (0 : ι → ℕ)

omit [DecidableEq ι] in
theorem mean_eq_zero_coefficient (p : MvPolynomial ι ℝ) :
    (∫ x, MvPolynomial.eval x p ∂productGaussian ι) = hermiteCoefficients p 0 := by
  simpa only [tensor_zero, mul_one, weight_zero] using
    (hermiteCoefficients_mul_weight p (0 : ι → ℕ)).symm

omit [DecidableEq ι] in
theorem truncate_mean (p : MvPolynomial ι ℝ) (k : ℕ) :
    (∫ x, MvPolynomial.eval x (truncate p k) ∂productGaussian ι) =
      ∫ x, MvPolynomial.eval x p ∂productGaussian ι := by
  simp_rw [truncate_eval, expansion]
  rw [integral_finset_sum _ (fun a _ => (tensor_integrable a).const_mul _)]
  simp_rw [integral_const_mul, tensor_integral, mul_ite, mul_one, mul_zero]
  rw [mean_eq_zero_coefficient]
  by_cases h : (0 : ι → ℕ) ∈ (hermiteCoefficients p).support
  · simp [h]
  · simp [h, Finsupp.not_mem_support_iff.mp h]

omit [DecidableEq ι] in
theorem centered_integral (p : MvPolynomial ι ℝ) :
    (∫ x, MvPolynomial.eval x
      (p - MvPolynomial.C (∫ y, MvPolynomial.eval y p ∂productGaussian ι))
        ∂productGaussian ι) = 0 := by
  simp only [map_sub, MvPolynomial.eval_C]
  rw [integral_sub (mvPolynomial_integrable p) (integrable_const _)]
  simp

omit [DecidableEq ι] in
theorem degree_zero_centered_squared_norm (p : MvPolynomial ι ℝ)
    (hp : p.totalDegree = 0)
    (hm : (∫ x, MvPolynomial.eval x p ∂productGaussian ι) = 0) :
    (∫ x, MvPolynomial.eval x p ^ 2 ∂productGaussian ι) = 0 := by
  have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp
  rw [heq] at hm ⊢
  simpa using hm

/-- Markov applied to the actual squared error; no distributional
anti-concentration hypothesis is used here. -/
theorem squared_error_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable (fun x => f x ^ 2) μ) (r : ℝ) (hr : 0 < r) :
    μ.real {x | r ≤ |f x|} ≤ (∫ x, f x ^ 2 ∂μ) / r ^ 2 := by
  have hs : {x | r ≤ |f x|} ⊆ {x | r ^ 2 ≤ f x ^ 2} := by
    intro x hx
    have hx' : r ^ 2 ≤ |f x| ^ 2 := sq_le_sq₀ hr.le (abs_nonneg _) |>.mpr hx
    simpa only [sq_abs] using hx'
  apply (measureReal_mono hs).trans
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => sq_nonneg (f x))) hf (r ^ 2)

/-- Transferring a scalar concentration window through an actual L2
approximation, with its squared-error tail explicitly controlled. -/
theorem window_transfer {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f g : α → ℝ)
    (hf : Integrable (fun x => (f x - g x) ^ 2) μ)
    (u t r : ℝ) (hr : 0 < r) :
    μ.real {x | |f x - u| ≤ t} ≤
      μ.real {x | |g x - u| ≤ t + r} +
        (∫ x, (f x - g x) ^ 2 ∂μ) / r ^ 2 := by
  have hs : {x | |f x - u| ≤ t} ⊆
      {x | |g x - u| ≤ t + r} ∪ {x | r ≤ |f x - g x|} := by
    intro x hx
    change |f x - u| ≤ t at hx
    by_cases he : r ≤ |f x - g x|
    · exact Or.inr he
    · left
      have ha : |g x - u| ≤ |f x - u| + |f x - g x| := by
        calc
          _ = |(f x - u) - (f x - g x)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      exact ha.trans (by linarith [lt_of_not_ge he])
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (squared_error_tail μ (fun x => f x - g x) hf r hr) _))

#print axioms tensor_zero
#print axioms weight_zero
#print axioms tensor_integral
#print axioms mean_eq_zero_coefficient
#print axioms truncate_mean
#print axioms centered_integral
#print axioms degree_zero_centered_squared_norm
#print axioms squared_error_tail
#print axioms window_transfer

end
end ReflectedEntropy.GaussianPolynomialVariance
