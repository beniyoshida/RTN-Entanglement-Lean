import GaussianDifferenceCubeFin
import GaussianAffineSmallBall

/-! # Actual Gaussian block laws for finite differences

Finite Gaussian block addition and subtraction are obtained from exact scalar
characteristic functions and genuine product-measure transport.
-/

namespace ReflectedEntropy.GaussianDifferenceBlocks
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianDifferenceCube GaussianDifferenceCubeFin
open scoped BigOperators NNReal

/-- The exact convolution law of two independent centered real Gaussian variables. -/
theorem gaussian_add_map (v w : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 w)).map (fun z : ℝ × ℝ => z.1 + z.2) =
      gaussianReal 0 (v + w) := by
  letI : IsProbabilityMeasure
      (((gaussianReal 0 v).prod (gaussianReal 0 w)).map (fun z : ℝ × ℝ => z.1 + z.2)) :=
    isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1 + z.2)).aemeasurable
    ((by fun_prop : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable)]
  have heq (z : ℝ × ℝ) :
      Complex.exp ((t : ℂ) * ((z.1 + z.2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * (z.1 : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * (z.2 : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  simp_rw [heq]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
    (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))]
  rw [← charFun_apply_real, ← charFun_apply_real]
  rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_sub, NNReal.coe_add, Complex.ofReal_add]
  ring

theorem gaussian_add_measurePreserving (v w : ℝ≥0) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1 + z.2)
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) (gaussianReal 0 (v + w)) :=
  ⟨by fun_prop, gaussian_add_map v w⟩

theorem gaussian_neg_measurePreserving (v : ℝ≥0) :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) := by
  refine ⟨by fun_prop, ?_⟩
  simpa only [neg_one_mul, mul_zero, neg_one_sq, NNReal.mk_one, one_mul] using
    (gaussianReal_map_const_mul (μ := 0) (v := v) (-1))

theorem gaussian_sub_measurePreserving (v w : ℝ≥0) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1 - z.2)
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) (gaussianReal 0 (v + w)) := by
  exact (gaussian_add_measurePreserving v w).comp
    ((MeasurePreserving.id (gaussianReal 0 v)).prod (gaussian_neg_measurePreserving w))

/-- A genuine finite product of centered real Gaussians with scalar variance `v`. -/
def gaussianVector (ι : Type*) [Fintype ι] (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 v)

instance gaussianVector_probability (ι : Type*) [Fintype ι] (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianVector ι v) := by
  unfold gaussianVector
  infer_instance

/-- Coordinatewise addition of independent Gaussian vectors adds their variances. -/
theorem gaussianVector_add_measurePreserving {ι : Type*} [Fintype ι] (v w : ℝ≥0) :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => z.1 + z.2)
      ((gaussianVector ι v).prod (gaussianVector ι w)) (gaussianVector ι (v + w)) := by
  have hp := measurePreserving_pi
    (fun _ : ι => (gaussianReal 0 v).prod (gaussianReal 0 w))
    (fun _ : ι => gaussianReal 0 (v + w))
    (fun _ => gaussian_add_measurePreserving v w)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 v) (fun _ => gaussianReal 0 w)
  exact hp.comp he.symm

/-- Coordinatewise differences of independent Gaussian vectors have added variance. -/
theorem gaussianVector_sub_measurePreserving {ι : Type*} [Fintype ι] (v w : ℝ≥0) :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => z.1 - z.2)
      ((gaussianVector ι v).prod (gaussianVector ι w)) (gaussianVector ι (v + w)) := by
  have hp := measurePreserving_pi
    (fun _ : ι => (gaussianReal 0 v).prod (gaussianReal 0 w))
    (fun _ : ι => gaussianReal 0 (v + w))
    (fun _ => gaussian_sub_measurePreserving v w)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 v) (fun _ => gaussianReal 0 w)
  exact hp.comp he.symm


/-- Zero scalar variance gives the actual point mass at the zero vector. -/
theorem gaussianVector_zero {ι : Type*} [Fintype ι] :
    gaussianVector ι 0 = Measure.dirac 0 := by
  have hz : MeasurePreserving (fun _ : ℝ => (0 : ℝ)) standardGaussian (gaussianReal 0 0) := by
    refine ⟨measurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
  have hp := measurePreserving_pi (fun _ : ι => standardGaussian)
    (fun _ : ι => gaussianReal 0 0) (fun _ => hz)
  have hm := hp.map_eq
  rw [Measure.map_const, measure_univ, one_smul] at hm
  exact hm.symm

/-- Exact Gaussian law of a recursive sum of `n` independent vector blocks. -/
theorem productSum_gaussian_measurePreserving {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (n : ℕ) :
    MeasurePreserving (productSum (α := ι → ℝ) n)
      (productMeasure (gaussianVector ι v) n) (gaussianVector ι ((n : ℝ≥0) * v)) := by
  induction n with
  | zero =>
    refine ⟨measurable_productSum 0, ?_⟩
    rw [productMeasure, Measure.map_dirac (measurable_productSum 0)]
    simp only [Nat.cast_zero, zero_mul, productSum, gaussianVector_zero]
  | succ n ih =>
    have h := (gaussianVector_add_measurePreserving v ((n : ℝ≥0) * v)).comp
      ((MeasurePreserving.id (gaussianVector ι v)).prod ih)
    have heq : v + (n : ℝ≥0) * v = (n + 1 : ℕ) * v := by push_cast; ring
    rw [heq] at h
    exact h

/-- Exact Gaussian law of the usual finite sum of independent vector blocks. -/
theorem finSum_gaussian_measurePreserving {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → (ι → ℝ) => ∑ i, x i)
      (Measure.pi (fun _ : Fin n => gaussianVector ι v)) (gaussianVector ι ((n : ℝ≥0) * v)) := by
  have h := (productSum_gaussian_measurePreserving (ι := ι) v n).comp
    (finEquiv_measurePreserving (gaussianVector ι v) n)
  simpa only [Function.comp_def, productSum_finEquiv] using h

/-- Variance `1/n` in each of `n` independent vector blocks sums to a standard Gaussian vector. -/
theorem normalized_finSum_gaussian_measurePreserving {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) :
    MeasurePreserving (fun x : Fin n → (ι → ℝ) => ∑ i, x i)
      (Measure.pi (fun _ : Fin n => gaussianVector ι (n : ℝ≥0)⁻¹)) (productGaussian ι) := by
  have h := finSum_gaussian_measurePreserving (ι := ι) (n : ℝ≥0)⁻¹ n
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [mul_inv_cancel₀ hn0] at h
  exact h

/-- Taking the difference separately in every independent pair retains independence of blocks. -/
theorem finDifferences_gaussian_measurePreserving {ι : Type*} [Fintype ι]
    (v w : ℝ≥0) (n : ℕ) :
    MeasurePreserving (fun z : Fin n → (ι → ℝ) × (ι → ℝ) => fun i => (z i).1 - (z i).2)
      (Measure.pi (fun _ : Fin n => (gaussianVector ι v).prod (gaussianVector ι w)))
      (Measure.pi (fun _ : Fin n => gaussianVector ι (v + w))) := by
  exact measurePreserving_pi _ _ (fun _ => gaussianVector_sub_measurePreserving v w)

/-- Each difference has variance `2/n`, and all resulting vector blocks are independent. -/
theorem normalized_finDifferences_gaussian_measurePreserving {ι : Type*} [Fintype ι]
    (n : ℕ) :
    MeasurePreserving (fun z : Fin n → (ι → ℝ) × (ι → ℝ) => fun i => (z i).1 - (z i).2)
      (Measure.pi (fun _ : Fin n =>
        (gaussianVector ι (n : ℝ≥0)⁻¹).prod (gaussianVector ι (n : ℝ≥0)⁻¹)))
      (Measure.pi (fun _ : Fin n => gaussianVector ι (2 / (n : ℝ≥0)))) := by
  have h := finDifferences_gaussian_measurePreserving (ι := ι) (n : ℝ≥0)⁻¹ (n : ℝ≥0)⁻¹ n
  simpa only [div_eq_mul_inv, two_mul] using h


/-- A standard Gaussian sublevel event reduces to the actual independent-pair difference cube. -/
theorem gaussian_sublevel_pow_le_difference {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) {f : (ι → ℝ) → ℝ} (hf : Measurable f) (ε : ℝ) :
    (productGaussian ι).real {x | |f x| ≤ ε} ^ (2 ^ n) ≤
      (Measure.pi (fun _ : Fin n =>
        (gaussianVector ι (n : ℝ≥0)⁻¹).prod (gaussianVector ι (n : ℝ≥0)⁻¹))).real
        {z | |finDifference (fun x => f (∑ i, x i)) z| ≤ (2 : ℝ) ^ n * ε} := by
  have h := probability_sum_sublevel_pow_le_difference_fin
    (gaussianVector ι (n : ℝ≥0)⁻¹) n hf ε
  have hs : MeasurableSet {x | |f x| ≤ ε} :=
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  have hm := (normalized_finSum_gaussian_measurePreserving (ι := ι) n hn).measureReal_preimage
    hs.nullMeasurableSet
  change (Measure.pi (fun _ : Fin n => gaussianVector ι (n : ℝ≥0)⁻¹)).real
    {x | |f (∑ i, x i)| ≤ ε} = _ at hm
  rw [hm] at h
  exact h

/-- Measurable events in all the independent pair differences have the product Gaussian law. -/
theorem normalized_difference_event_probability {ι : Type*} [Fintype ι]
    (n : ℕ) {S : Set (Fin n → (ι → ℝ))} (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin n =>
        (gaussianVector ι (n : ℝ≥0)⁻¹).prod (gaussianVector ι (n : ℝ≥0)⁻¹))).real
      {z | (fun i => (z i).1 - (z i).2) ∈ S} =
      (Measure.pi (fun _ : Fin n => gaussianVector ι (2 / (n : ℝ≥0)))).real S := by
  exact (normalized_finDifferences_gaussian_measurePreserving (ι := ι) n).measureReal_preimage
    hS.nullMeasurableSet

#print axioms gaussian_sublevel_pow_le_difference
#print axioms normalized_difference_event_probability

#print axioms gaussianVector_zero
#print axioms productSum_gaussian_measurePreserving
#print axioms finSum_gaussian_measurePreserving
#print axioms normalized_finSum_gaussian_measurePreserving
#print axioms finDifferences_gaussian_measurePreserving
#print axioms normalized_finDifferences_gaussian_measurePreserving

#print axioms gaussian_add_map
#print axioms gaussian_add_measurePreserving
#print axioms gaussian_neg_measurePreserving
#print axioms gaussian_sub_measurePreserving
#print axioms gaussianVector_probability
#print axioms gaussianVector_add_measurePreserving
#print axioms gaussianVector_sub_measurePreserving

end
end ReflectedEntropy.GaussianDifferenceBlocks
