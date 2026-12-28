import GaussianHaarDensity
import ComplexGaussianWick

/-! # Complex Gaussian coordinates and their actual Euclidean law -/

namespace ReflectedEntropy.GaussianHaarComplex
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianOrthogonal
open GaussianHaarRadial GaussianHaarDensity ComplexGaussianMoments ComplexGaussianWick
open scoped BigOperators ENNReal NNReal
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

instance complexEuclideanMeasurableSpace : MeasurableSpace (EuclideanSpace ℂ ι) := borel _
instance complexEuclideanBorelSpace : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩

abbrev RealIndex (ι : Type*) := Sigma (fun _ : ι => Fin 2)

/-- Orthonormal real coordinates of a complex Euclidean vector. -/
def realification (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ (RealIndex ι) ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
  (Pi.orthonormalBasis (fun _ : ι => Complex.orthonormalBasisOneI)).repr.symm

theorem realification_coordinate (x : EuclideanSpace ℝ (RealIndex ι)) (i : ι) :
    realification ι x i = (x ⟨i, 0⟩ : ℂ) + Complex.I * (x ⟨i, 1⟩ : ℂ) := by
  have H := LinearIsometryEquiv.symm_apply_apply (realification ι) x
  have h0 := congrArg (fun y : EuclideanSpace ℝ (RealIndex ι) => y ⟨i, 0⟩) H
  have h1 := congrArg (fun y : EuclideanSpace ℝ (RealIndex ι) => y ⟨i, 1⟩) H
  change (realification ι x i).re = x ⟨i, 0⟩ at h0
  change (realification ι x i).im = x ⟨i, 1⟩ at h1
  apply Complex.ext <;> simp [h0, h1]

/-- Flatten the actual pairs of real Gaussian samples into real orthonormal coordinates. -/
def flatten (x : ι → Bool → ℝ) (j : RealIndex ι) : ℝ := x j.1 (finTwoEquiv j.2)

theorem flatten_measurable : Measurable (flatten (ι := ι)) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply (finTwoEquiv j.2)).comp (measurable_pi_apply j.1)

theorem flatten_measurePreserving : MeasurePreserving (flatten (ι := ι))
    (complexGaussianEnsemble ι) (productGaussian (RealIndex ι)) := by
  refine ⟨flatten_measurable, ?_⟩
  unfold productGaussian
  apply (Measure.pi_eq _).symm
  intro s hs
  rw [Measure.map_apply flatten_measurable (MeasurableSet.univ_pi hs)]
  have hpre : flatten ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun b => s ⟨i, finTwoEquiv.symm b⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, flatten]
    constructor
    · intro hx i b
      simpa using hx ⟨i, finTwoEquiv.symm b⟩
    · intro hx ⟨i, j⟩
      fin_cases j
      · simpa [finTwoEquiv] using hx i false
      · simpa [finTwoEquiv] using hx i true
  rw [hpre]
  unfold complexGaussianEnsemble productGaussian
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  exact finTwoEquiv.prod_comp (fun b => (gaussianReal 0 1) (s ⟨i, finTwoEquiv.symm b⟩)) |>.symm

/-- The Euclidean vector of actual standard complex Gaussian coordinates. -/
def complexVector (x : ι → Bool → ℝ) : EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm (coordinate x)

theorem complexVector_measurable : Measurable (complexVector (ι := ι)) := by
  apply (PiLp.continuous_equiv_symm 2 (fun _ : ι => ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  unfold coordinate standardComplexCoordinate
  fun_prop

/-- The coordinate scale is positive; it will cancel under normalization. -/
theorem gaussianScale_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem complexVector_realification (x : ι → Bool → ℝ) :
    complexVector x = (Real.sqrt 2)⁻¹ • realification ι
      ((EuclideanSpace.measurableEquiv (RealIndex ι)).symm (flatten x)) := by
  ext i
  rw [PiLp.smul_apply, realification_coordinate]
  simp only [complexVector, WithLp.equiv_symm_pi_apply, coordinate, standardComplexCoordinate,
    gaussianScale, Complex.real_smul, EuclideanSpace.coe_measurableEquiv_symm,
    WithLp.equiv_symm_pi_apply, flatten]
  rfl

/-- The unscaled complex realification of independent real Gaussians. -/
def complexEuclideanGaussian (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℂ ι) :=
  (euclideanGaussian (RealIndex ι)).map (realification ι)

instance : IsProbabilityMeasure (complexEuclideanGaussian ι) :=
  isProbabilityMeasure_map (realification ι).continuous.measurable.aemeasurable

theorem complexEuclideanGaussian_density : complexEuclideanGaussian ι =
    (volume : Measure (EuclideanSpace ℂ ι)).withDensity
      (fun x => radialDensity (RealIndex ι) ‖x‖) := by
  unfold complexEuclideanGaussian
  rw [euclideanGaussian_density]
  have H := measurePreserving_withDensity (realification ι).measurePreserving
    (fun x : EuclideanSpace ℂ ι => radialDensity (RealIndex ι) ‖x‖)
    (radialDensity_measurable.comp measurable_norm)
  simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using H.map_eq

theorem complexEuclideanGaussian_ae_ne_zero [Nonempty ι] :
    ∀ᵐ x ∂complexEuclideanGaussian ι, x ≠ 0 := by
  rw [complexEuclideanGaussian_density]
  apply ae_iff.mpr
  apply withDensity_absolutelyContinuous _ _
  simpa only [not_not, Set.setOf_eq_eq_singleton] using
    (measure_singleton (0 : EuclideanSpace ℂ ι))

theorem complexEuclideanGaussian_normalize_map [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :
    (complexEuclideanGaussian ι).map (normalize e) = sphereProbability := by
  rw [complexEuclideanGaussian_density]
  letI : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℂ ι)).withDensity
      (fun x => radialDensity (RealIndex ι) ‖x‖)) := by
    rw [← complexEuclideanGaussian_density]
    infer_instance
  exact radial_normalize_map _ radialDensity_measurable e

#print axioms realification_coordinate
#print axioms flatten_measurable
#print axioms flatten_measurePreserving
#print axioms complexVector_measurable
#print axioms gaussianScale_pos
#print axioms complexVector_realification
#print axioms complexEuclideanGaussian_density
#print axioms complexEuclideanGaussian_ae_ne_zero
#print axioms complexEuclideanGaussian_normalize_map

end
end ReflectedEntropy.GaussianHaarComplex
