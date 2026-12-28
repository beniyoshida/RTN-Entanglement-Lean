import GaussianHaarComplex
import TensorScaling

/-! # Gaussian–Haar coupling for the actual complex tensor ensemble

The Haar vector law here is the normalized canonical surface measure
`volume.toSphere`, independently defined by Lebesgue polar coordinates.
The actual Gaussian tensor ensemble is coupled to this law by normalization.
-/

namespace ReflectedEntropy.GaussianHaar
noncomputable section
open MeasureTheory GaussianMoments GaussianOrthogonal GaussianHaarRadial GaussianHaarDensity
open GaussianHaarComplex ComplexGaussianMoments ComplexGaussianWick TensorScaling
open scoped BigOperators ENNReal NNReal
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

/-- A harmless fallback at the Gaussian null event where the vector is zero. -/
def sphereBasepoint (ι : Type*) [Fintype ι] [Nonempty ι] :
    Metric.sphere (0 : EuclideanSpace ℂ ι) 1 :=
  ⟨EuclideanSpace.single (Classical.choice (inferInstance : Nonempty ι)) 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_single, norm_one]⟩

/-- The canonical Haar random vector probability law, defined from surface measure. -/
abbrev haarVector (ι : Type*) [Fintype ι] [Nonempty ι] :
    Measure (Metric.sphere (0 : EuclideanSpace ℂ ι) 1) := sphereProbability

instance [Nonempty ι] : IsProbabilityMeasure (haarVector ι) := by
  rw [haarVector, ← complexEuclideanGaussian_normalize_map (sphereBasepoint ι)]
  exact isProbabilityMeasure_map (normalize_measurable _).aemeasurable

theorem normalize_positive_smul [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) (s : ℝ) (hs : 0 < s)
    (x : EuclideanSpace ℂ ι) : normalize e (s • x) = normalize e x := by
  by_cases hx : x = 0
  · subst x
    simp
  · apply Subtype.ext
    rw [normalize_of_ne_zero e (smul_ne_zero hs.ne' hx), normalize_of_ne_zero e hx,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_inv, smul_smul]
    congr 1
    field_simp

/-- The realification before the positive complex Gaussian scale. -/
def unscaledVector (x : ι → Bool → ℝ) : EuclideanSpace ℂ ι :=
  realification ι ((EuclideanSpace.measurableEquiv (RealIndex ι)).symm (flatten x))

theorem unscaledVector_measurePreserving : MeasurePreserving (unscaledVector (ι := ι))
    (complexGaussianEnsemble ι) (complexEuclideanGaussian ι) := by
  exact (show MeasurePreserving (realification ι) (euclideanGaussian (RealIndex ι))
    (complexEuclideanGaussian ι) from
      ⟨(realification ι).continuous.measurable, rfl⟩).comp
    (euclideanGaussian_coordinate_preserving.comp flatten_measurePreserving)

/-- The vector radial denominator of the actual complex Gaussian never vanishes
outside a null set. -/
theorem complexVector_ae_ne_zero [Nonempty ι] :
    ∀ᵐ x ∂complexGaussianEnsemble ι, complexVector x ≠ 0 := by
  have H : ∀ᵐ x ∂complexGaussianEnsemble ι, unscaledVector x ≠ 0 := by
    have H := complexEuclideanGaussian_ae_ne_zero (ι := ι)
    rw [← unscaledVector_measurePreserving.map_eq] at H
    exact ae_of_ae_map unscaledVector_measurePreserving.measurable.aemeasurable H
  filter_upwards [H] with x hx
  rw [complexVector_realification]
  exact smul_ne_zero gaussianScale_pos.ne' hx

/-- Exact Gaussian–Haar coupling: normalizing the actual independent complex
Gaussian coordinates gives canonical surface probability. -/
theorem gaussian_haar_map [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :
    (complexGaussianEnsemble ι).map (fun x => normalize e (complexVector x)) = haarVector ι := by
  have hfun : (fun x => normalize e (complexVector x)) = normalize e ∘ unscaledVector := by
    funext x
    rw [complexVector_realification]
    exact normalize_positive_smul e _ gaussianScale_pos _
  rw [hfun, ← Measure.map_map (normalize_measurable e) unscaledVector_measurePreserving.measurable,
    unscaledVector_measurePreserving.map_eq, complexEuclideanGaussian_normalize_map]

/-- The concrete coupling map, retaining an arbitrary fallback on the null set. -/
def gaussianToHaar (ι : Type*) [Fintype ι] [Nonempty ι] (x : ι → Bool → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℂ ι) 1 := normalize (sphereBasepoint ι) (complexVector x)

theorem gaussianToHaar_measurePreserving [Nonempty ι] :
    MeasurePreserving (gaussianToHaar ι) (complexGaussianEnsemble ι) (haarVector ι) :=
  ⟨(normalize_measurable _).comp complexVector_measurable, gaussian_haar_map _⟩

/-- Every real orthogonal transformation preserves the actual complex
Euclidean Gaussian density. Complex unitary maps are included below. -/
theorem complexGaussian_orthogonal_map
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι) :
    (complexEuclideanGaussian ι).map U = complexEuclideanGaussian ι := by
  rw [complexEuclideanGaussian_density]
  have H := measurePreserving_withDensity U.measurePreserving
    (fun x : EuclideanSpace ℂ ι => radialDensity (RealIndex ι) ‖x‖)
    (radialDensity_measurable.comp measurable_norm)
  simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using H.map_eq

/-- Restriction of a complex unitary map to its real orthogonal map. -/
def unitaryReal (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
  { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }

/-- Action of any real orthogonal map on the canonical unit sphere. -/
def sphereAction (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι)
    (x : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ ι) 1 :=
  ⟨U x, by simpa only [mem_sphere_zero_iff_norm, U.norm_map] using x.property⟩

theorem sphereAction_measurable
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι) : Measurable (sphereAction U) :=
  (U.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem normalize_orthogonal [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℂ ι) 1)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι)
    {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    normalize e (U x) = sphereAction U (normalize e x) := by
  apply Subtype.ext
  rw [normalize_of_ne_zero e (by simpa using hx)]
  change ‖U x‖⁻¹ • U x = U ((normalize e x).val)
  rw [normalize_of_ne_zero e hx, U.norm_map, U.map_smul]

/-- Canonical surface probability is rotation invariant, proved from its
independent polar construction and the genuine radial Gaussian density. -/
theorem haarVector_orthogonal_map [Nonempty ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι) :
    (haarVector ι).map (sphereAction U) = haarVector ι := by
  let e := sphereBasepoint ι
  rw [haarVector, ← complexEuclideanGaussian_normalize_map e,
    Measure.map_map (sphereAction_measurable U) (normalize_measurable e)]
  calc
    _ = (complexEuclideanGaussian ι).map (normalize e ∘ U) := by
      apply Measure.map_congr
      filter_upwards [complexEuclideanGaussian_ae_ne_zero (ι := ι)] with x hx
      exact (normalize_orthogonal e U hx).symm
    _ = (complexEuclideanGaussian ι).map (normalize e) := by
      rw [← Measure.map_map (normalize_measurable e) U.continuous.measurable,
        complexGaussian_orthogonal_map]

/-- In particular the coupled vectors have the canonical unitary-invariant
Haar random vector law on the complex unit sphere. -/
theorem haarVector_unitary_map [Nonempty ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (haarVector ι).map (sphereAction (unitaryReal U)) = haarVector ι :=
  haarVector_orthogonal_map _

#print axioms normalize_positive_smul
#print axioms unscaledVector_measurePreserving
#print axioms complexVector_ae_ne_zero
#print axioms gaussian_haar_map
#print axioms gaussianToHaar_measurePreserving
#print axioms complexGaussian_orthogonal_map
#print axioms sphereAction_measurable
#print axioms normalize_orthogonal
#print axioms haarVector_orthogonal_map
#print axioms haarVector_unitary_map

end
end ReflectedEntropy.GaussianHaar
