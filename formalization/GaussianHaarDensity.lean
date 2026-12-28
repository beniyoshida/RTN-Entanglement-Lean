import GaussianHaarRadial
import Mathlib.MeasureTheory.Integral.Pi

/-! # Actual radial density of the finite-dimensional standard Gaussian -/

namespace ReflectedEntropy.GaussianHaarDensity
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianOrthogonal GaussianHaarRadial
open scoped BigOperators ENNReal NNReal
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

def radialDensity (ι : Type*) [Fintype ι] (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-r ^ 2 / 2))

theorem radialDensity_measurable : Measurable (radialDensity ι) := by
  unfold radialDensity
  fun_prop

theorem gaussian_product_density : productGaussian ι =
    (volume : Measure (ι → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  unfold productGaussian
  apply Measure.pi_eq
  intro s hs
  have hpdf : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) volume :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)
  have hnonneg (x : ι → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
    Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hpdf.restrict (ae_of_all _ hnonneg)]
  have hprod : (∫ x in Set.univ.pi s, ∏ i, gaussianPDFReal 0 1 (x i)) =
      ∏ i, ∫ x in s i, gaussianPDFReal 0 1 x := by
    rw [show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => volume) by rfl,
      Measure.restrict_pi_pi]
    exact @integral_fintype_prod_eq_prod ℝ _ ι _ (fun _ => ℝ)
      (fun _ x => gaussianPDFReal 0 1 x)
      (fun i => ⟨(volume : Measure ℝ).restrict (s i)⟩)
      (fun i => inferInstanceAs (SigmaFinite ((volume : Measure ℝ).restrict (s i))))
  rw [hprod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    exact (gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0) (s i)).symm
  · intro i _
    exact integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _)

theorem gaussian_product_density_radial (x : ι → ℝ) :
    ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) =
      radialDensity ι ‖(EuclideanSpace.measurableEquiv ι).symm x‖ := by
  unfold radialDensity
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Real.exp_sum]
  congr 2
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℝ)]
  simp only [EuclideanSpace.coe_measurableEquiv_symm, WithLp.equiv_symm_pi_apply,
    Real.norm_eq_abs, sq_abs, Finset.sum_div, Finset.sum_neg_distrib]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The actual standard Gaussian product law in Euclidean space has the
radial Lebesgue density obtained by multiplying its coordinate densities. -/
theorem euclideanGaussian_density : euclideanGaussian ι =
    (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun x => radialDensity ι ‖x‖) := by
  unfold euclideanGaussian
  rw [gaussian_product_density]
  have H := measurePreserving_withDensity
    (EuclideanSpace.volume_preserving_measurableEquiv ι).symm
    (fun x : EuclideanSpace ℝ ι => radialDensity ι ‖x‖)
    (radialDensity_measurable.comp measurable_norm)
  have heq : (fun x : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) =
      (fun x : EuclideanSpace ℝ ι => radialDensity ι ‖x‖) ∘
        (EuclideanSpace.measurableEquiv ι).symm := by
    funext x
    exact gaussian_product_density_radial x
  rw [heq]
  exact H.map_eq

/-- The normalized actual real Gaussian vector has the canonical surface
probability measure, independently defined by Lebesgue polar coordinates. -/
theorem euclideanGaussian_normalize_map [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    (euclideanGaussian ι).map (normalize e) = sphereProbability := by
  rw [euclideanGaussian_density]
  letI : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (fun x => radialDensity ι ‖x‖)) := by
    rw [← euclideanGaussian_density]
    infer_instance
  exact radial_normalize_map _ radialDensity_measurable e

#print axioms radialDensity_measurable
#print axioms gaussian_product_density
#print axioms gaussian_product_density_radial
#print axioms euclideanGaussian_density
#print axioms euclideanGaussian_normalize_map

end
end ReflectedEntropy.GaussianHaarDensity
