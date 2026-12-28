import VonNeumannMatrix
import HaarReflectedEntropy

/-! # Canonical Gaussian–Haar law for the separate von Neumann endpoint -/
namespace ReflectedEntropy.HaarVonNeumann
noncomputable section
open Matrix MeasureTheory ReflectedState ComplexGaussianWick TensorScaling HaarReflectedEntropy
open scoped Matrix.L2OpNorm
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B]

def reflectedVonNeumann (m : ℝ)
    (D : Matrix ((A × B) × C) ((A × B) × C) ℂ) : ℝ :=
  DensityEntropy.vonNeumann
    (Realignment.realign (cfc (fun x : ℝ => x ^ (m / 2)) (partialTraceRight D)))

theorem reflectedVonNeumann_measurable (m : ℝ) (hm : 0 ≤ m) :
    Measurable (reflectedVonNeumann (A := A) (B := B) (C := C) m) := by
  exact VonNeumannMatrix.measurable_vonNeumann.comp
    (continuous_realign.measurable.comp
      ((MatrixCFCMeasurable.measurable_cfc _
        (Real.continuous_rpow_const (by linarith : 0 ≤ m / 2))).comp
          continuous_partialTraceRight.measurable))

variable {V : Type*} [Fintype V] {J : V → Type*}
  [∀ v, Fintype (J v)] [∀ v, Nonempty (J v)]

theorem reflected_vonNeumann_law {I : Type*} [Fintype I]
    (K : ((A × B) × C) → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m : ℝ) (hm : 0 ≤ m) :
    (GaussianHaarTensor.tensorGaussian J).map (fun x =>
      reflectedVonNeumann m (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j)))) =
    (GaussianHaarTensor.tensorHaar J).map (fun z =>
      reflectedVonNeumann m (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j)))) := by
  have H := congrArg (fun μ => μ.map (reflectedVonNeumann (A := A) (B := B) (C := C) m))
    (GaussianHaarTensor.contracted_density_law K localAssignment)
  dsimp only at H
  rw [Measure.map_map (reflectedVonNeumann_measurable m hm)
      (gaussian_density_measurable K localAssignment),
    Measure.map_map (reflectedVonNeumann_measurable m hm)
      (GaussianHaarTensor.haar_density_measurable K localAssignment)] at H
  exact H

theorem reflected_vonNeumann_bad_event_eq {I : Type*} [Fintype I]
    (K : ((A × B) × C) → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m χ L ε : ℝ) (hm : 0 ≤ m) :
    (GaussianHaarTensor.tensorGaussian J) {x |
      ε < |reflectedVonNeumann m (normalizedBoundaryDensity
        (contractionAmplitude K localAssignment (fun v j => coordinate (x v) j))) /
          Real.log χ - L|} =
    (GaussianHaarTensor.tensorHaar J) {z |
      ε < |reflectedVonNeumann m (normalizedBoundaryDensity
        (contractionAmplitude K localAssignment (fun v j => (z v).val j))) /
          Real.log χ - L|} := by
  have hset : MeasurableSet {t : ℝ | ε < |t / Real.log χ - L|} :=
    measurableSet_lt measurable_const ((measurable_id.div_const _).sub_const _).abs
  have H := congrArg (fun μ : Measure ℝ => μ {t : ℝ | ε < |t / Real.log χ - L|})
    (reflected_vonNeumann_law K localAssignment m hm)
  dsimp only at H
  have hG : Measurable (fun x : (v : V) → J v → Bool → ℝ =>
      reflectedVonNeumann m (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j)))) :=
    (reflectedVonNeumann_measurable m hm).comp (gaussian_density_measurable K localAssignment)
  have hH : Measurable (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 =>
      reflectedVonNeumann m (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j)))) :=
    (reflectedVonNeumann_measurable m hm).comp
      (GaussianHaarTensor.haar_density_measurable K localAssignment)
  rw [Measure.map_apply hG hset, Measure.map_apply hH hset] at H
  exact H

theorem reflected_vonNeumann_mean_error_eq {I : Type*} [Fintype I]
    (K : ((A × B) × C) → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m χ L : ℝ) (hm : 0 ≤ m) :
    (∫ x, |reflectedVonNeumann m (normalizedBoundaryDensity
      (contractionAmplitude K localAssignment (fun v j => coordinate (x v) j))) /
        Real.log χ - L| ∂GaussianHaarTensor.tensorGaussian J) =
    (∫ z, |reflectedVonNeumann m (normalizedBoundaryDensity
      (contractionAmplitude K localAssignment (fun v j => (z v).val j))) /
        Real.log χ - L| ∂GaussianHaarTensor.tensorHaar J) := by
  have hg : Measurable (fun t : ℝ => |t / Real.log χ - L|) :=
    ((measurable_id.div_const _).sub_const _).abs
  have hG : Measurable (fun x : (v : V) → J v → Bool → ℝ =>
      reflectedVonNeumann m (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j)))) :=
    (reflectedVonNeumann_measurable m hm).comp (gaussian_density_measurable K localAssignment)
  have hH : Measurable (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 =>
      reflectedVonNeumann m (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j)))) :=
    (reflectedVonNeumann_measurable m hm).comp
      (GaussianHaarTensor.haar_density_measurable K localAssignment)
  rw [← integral_map hG.aemeasurable hg.aestronglyMeasurable,
    ← integral_map hH.aemeasurable hg.aestronglyMeasurable,
    reflected_vonNeumann_law K localAssignment m hm]

#print axioms reflectedVonNeumann_measurable
#print axioms reflected_vonNeumann_law
#print axioms reflected_vonNeumann_bad_event_eq
#print axioms reflected_vonNeumann_mean_error_eq
end
end ReflectedEntropy.HaarVonNeumann
