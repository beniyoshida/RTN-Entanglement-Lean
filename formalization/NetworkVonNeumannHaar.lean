import NetworkHaarEntropy
import HaarVonNeumann

/-! # The actual bulk-only Haar model at the von Neumann endpoint -/
namespace ReflectedEntropy.NetworkVonNeumannHaar
noncomputable section
open MeasureTheory Matrix GaussianStein GaussianMoments NetworkPolynomial
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing GraphBoundarySewing
  TensorScaling ComplexGaussianWick GaussianHaarTensor HaarReflectedEntropy HaarVonNeumann NetworkHaarEntropy
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def gaussianVonNeumann (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region) (m : ℝ)
    (y : ScalarIndex (LocalIndex ends d) → ℝ) : ℝ :=
  reflectedVonNeumann m (normalizedBoundaryDensity
    (groupedAmplitude ends d bulk region (unflattenTensor y)))

variable (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
variable [∀ v : Bulk bulk, Nonempty (LocalIndex ends d v.val)]

def haarVonNeumann (m : ℝ)
    (z : (v : Bulk bulk) → Metric.sphere (0 : EuclideanSpace ℂ (LocalIndex ends d v.val)) 1) : ℝ :=
  reflectedVonNeumann m (normalizedBoundaryDensity
    (networkAmplitude ends d bulk region (fun v j => (z v).val j)))

theorem gaussian_haar_vonNeumann_bad_event_eq (m χ L ε : ℝ) (hm : 0 ≤ m) :
    (productGaussian (ScalarIndex (LocalIndex ends d))).real {y |
      ε < |gaussianVonNeumann ends d bulk region m y / Real.log χ - L|} =
    (tensorHaar (fun v : Bulk bulk => LocalIndex ends d v.val)).real {z |
      ε < |haarVonNeumann ends d bulk region m z / Real.log χ - L|} := by
  let K := fun p => boundaryKernel ends d bulk (assembleABC region p)
  let assignment := fun (v : Bulk bulk) i => graphAssignment ends d v.val i
  have hf : Measurable (fun x : (v : Bulk bulk) → LocalIndex ends d v.val → Bool → ℝ =>
      reflectedVonNeumann m (normalizedBoundaryDensity
        (contractionAmplitude K assignment (fun v j => coordinate (x v) j)))) :=
    (reflectedVonNeumann_measurable m hm).comp (gaussian_density_measurable K assignment)
  have hs : MeasurableSet {x : (v : Bulk bulk) → LocalIndex ends d v.val → Bool → ℝ |
      ε < |reflectedVonNeumann m (normalizedBoundaryDensity
        (contractionAmplitude K assignment (fun v j => coordinate (x v) j))) / Real.log χ - L|} :=
    measurableSet_lt measurable_const ((hf.div_const _).sub_const _).abs
  have H := (scalar_bulk_measurePreserving ends d bulk).measureReal_preimage hs.nullMeasurableSet
  exact H.trans (congrArg ENNReal.toReal (reflected_vonNeumann_bad_event_eq K assignment m χ L ε hm))

theorem gaussian_haar_vonNeumann_mean_error_eq (m χ L : ℝ) (hm : 0 ≤ m) :
    (∫ y, |gaussianVonNeumann ends d bulk region m y / Real.log χ - L|
      ∂productGaussian (ScalarIndex (LocalIndex ends d))) =
    (∫ z, |haarVonNeumann ends d bulk region m z / Real.log χ - L|
      ∂tensorHaar (fun v : Bulk bulk => LocalIndex ends d v.val)) := by
  let K := fun p => boundaryKernel ends d bulk (assembleABC region p)
  let assignment := fun (v : Bulk bulk) i => graphAssignment ends d v.val i
  let f := fun x : (v : Bulk bulk) → LocalIndex ends d v.val → Bool → ℝ =>
      |reflectedVonNeumann m (normalizedBoundaryDensity
        (contractionAmplitude K assignment (fun v j => coordinate (x v) j))) / Real.log χ - L|
  have hf : Measurable f :=
    ((((reflectedVonNeumann_measurable m hm).comp
      (gaussian_density_measurable K assignment)).div_const _).sub_const _).abs
  have H := integral_map (μ := productGaussian (ScalarIndex (LocalIndex ends d)))
    (scalar_bulk_measurePreserving ends d bulk).measurable.aemeasurable hf.aestronglyMeasurable
  rw [(scalar_bulk_measurePreserving ends d bulk).map_eq] at H
  exact H.symm.trans (reflected_vonNeumann_mean_error_eq K assignment m χ L hm)

#print axioms gaussian_haar_vonNeumann_bad_event_eq
#print axioms gaussian_haar_vonNeumann_mean_error_eq
end
end ReflectedEntropy.NetworkVonNeumannHaar
