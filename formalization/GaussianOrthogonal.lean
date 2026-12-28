import GaussianAffineSmallBall
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthogonal invariance of the actual finite product Gaussian

The Euclidean Gaussian is the pushforward of the genuine independent
coordinate Gaussian law. Its radial characteristic function follows from
actual Gaussian linear-combination integration, and determines its law.
-/

namespace ReflectedEntropy.GaussianOrthogonal

open MeasureTheory ProbabilityTheory
open GaussianMoments GaussianAffineSmallBall
open scoped BigOperators InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

def euclideanGaussian (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι) :=
  (productGaussian ι).map (EuclideanSpace.measurableEquiv ι).symm

instance : IsProbabilityMeasure (euclideanGaussian ι) :=
  isProbabilityMeasure_map (EuclideanSpace.measurableEquiv ι).symm.measurable.aemeasurable

/-- Coordinate realization of the genuine product Gaussian in Euclidean
space preserves its probability law by construction. -/
theorem euclideanGaussian_coordinate_preserving :
    MeasurePreserving (EuclideanSpace.measurableEquiv ι).symm
      (productGaussian ι) (euclideanGaussian ι) :=
  ⟨(EuclideanSpace.measurableEquiv ι).symm.measurable, rfl⟩

theorem euclideanGaussian_charFun (t : EuclideanSpace ℝ ι) :
    charFun (euclideanGaussian ι) t = Complex.exp (-((‖t‖ : ℂ) ^ 2) / 2) := by
  have hinner (x : ι → ℝ) :
      ⟪(EuclideanSpace.measurableEquiv ι).symm x, t⟫_ℝ =
        linearForm (fun i => t i) x := by
    simp [PiLp.inner_apply, linearForm, EuclideanSpace.coe_measurableEquiv_symm, mul_comm]
  have hvar : (coefficientVariance (fun i => t i) : ℝ) = ‖t‖ ^ 2 := by
    simpa only [coefficientVariance, NNReal.coe_mk, Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℝ) t).symm
  calc
    _ = charFun ((productGaussian ι).map (linearForm (fun i => t i))) 1 := by
      rw [charFun_apply, euclideanGaussian,
        integral_map (EuclideanSpace.measurableEquiv ι).symm.measurable.aemeasurable
          (by fun_prop : Continuous (fun x : EuclideanSpace ℝ ι =>
            Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable,
        charFun_apply_real, integral_map (linearForm_measurable _).aemeasurable
          (by fun_prop : Continuous (fun x : ℝ =>
            Complex.exp ((((1 : ℝ) : ℂ)) * (x : ℂ) * Complex.I))).aestronglyMeasurable]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [hinner, Complex.ofReal_one, one_mul])
    _ = _ := by
      rw [linearForm_charFun]
      simp only [Complex.ofReal_one, one_pow, mul_one]
      rw [← Complex.ofReal_pow, ← hvar]

/-- Every real orthogonal linear change of coordinates preserves the actual
finite product Gaussian law. No invariance assumption is supplied. -/
theorem orthogonal_map (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    (euclideanGaussian ι).map U = euclideanGaussian ι := by
  letI : IsProbabilityMeasure ((euclideanGaussian ι).map U) :=
    isProbabilityMeasure_map U.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  calc
    _ = charFun (euclideanGaussian ι) (U.symm t) := by
      rw [charFun_apply, integral_map U.continuous.measurable.aemeasurable
        (by fun_prop : Continuous (fun x : EuclideanSpace ℝ ι =>
          Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable,
        charFun_apply]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp only; rw [U.inner_map_eq_flip])
    _ = _ := by rw [euclideanGaussian_charFun, euclideanGaussian_charFun, U.symm.norm_map]

theorem orthogonal_measurePreserving
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving U (euclideanGaussian ι) (euclideanGaussian ι) :=
  ⟨U.continuous.measurable, orthogonal_map U⟩

/-- Coordinate functions and Euclidean vectors realize exactly the same
actual Gaussian law in the reverse direction as well. -/
theorem euclideanGaussian_coordinates_preserving :
    MeasurePreserving (EuclideanSpace.measurableEquiv ι)
      (euclideanGaussian ι) (productGaussian ι) :=
  euclideanGaussian_coordinate_preserving.symm

/-- An orthogonal change of coordinates written on ordinary real coordinate
functions, for direct use by polynomial and diagonal quadratic integrals. -/
def orthogonalCoordinates
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x : ι → ℝ) : ι → ℝ :=
  EuclideanSpace.measurableEquiv ι (U ((EuclideanSpace.measurableEquiv ι).symm x))

theorem orthogonalCoordinates_measurePreserving
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving (orthogonalCoordinates U) (productGaussian ι) (productGaussian ι) :=
  euclideanGaussian_coordinates_preserving.comp
    ((orthogonal_measurePreserving U).comp euclideanGaussian_coordinate_preserving)

theorem orthogonalCoordinates_map
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    (productGaussian ι).map (orthogonalCoordinates U) = productGaussian ι :=
  (orthogonalCoordinates_measurePreserving U).map_eq

def orthogonalCoordinatesEquiv
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  ((EuclideanSpace.measurableEquiv ι).symm.trans U.toMeasurableEquiv).trans
    (EuclideanSpace.measurableEquiv ι)

/-- Orthogonal diagonalization can be inserted into any actual Gaussian
Bochner integral, with no integrability hypothesis needed for the identity. -/
theorem integral_orthogonalCoordinates
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (f : (ι → ℝ) → F) :
    (∫ x, f (orthogonalCoordinates U x) ∂productGaussian ι) =
      ∫ x, f x ∂productGaussian ι := by
  have h : MeasurePreserving (orthogonalCoordinatesEquiv U)
      (productGaussian ι) (productGaussian ι) := orthogonalCoordinates_measurePreserving U
  exact h.integral_comp' f

/-- The corresponding Euclidean-coordinate integral invariance. -/
theorem integral_orthogonal
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → F) :
    (∫ x, f (U x) ∂euclideanGaussian ι) = ∫ x, f x ∂euclideanGaussian ι := by
  have h : MeasurePreserving U.toMeasurableEquiv (euclideanGaussian ι)
      (euclideanGaussian ι) := orthogonal_measurePreserving U
  exact h.integral_comp' f

#print axioms euclideanGaussian_coordinate_preserving
#print axioms euclideanGaussian_charFun
#print axioms orthogonal_map
#print axioms orthogonal_measurePreserving
#print axioms euclideanGaussian_coordinates_preserving
#print axioms orthogonalCoordinates_measurePreserving
#print axioms orthogonalCoordinates_map
#print axioms integral_orthogonalCoordinates
#print axioms integral_orthogonal

end

end ReflectedEntropy.GaussianOrthogonal
