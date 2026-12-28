import HaarEntropyLimitTransfer
import CutGramGaussianCoordinates
import GraphBoundarySewing

/-! # The actual open network's Gaussian and canonical Haar entropy laws

Only bulk tensors are random. The Gaussian coordinates at terminals used in
the polynomial construction are projected out before applying the Haar law.
-/
namespace ReflectedEntropy.NetworkHaarEntropy
noncomputable section
open MeasureTheory Matrix Filter GaussianStein GaussianMoments NetworkPolynomial
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing GraphBoundarySewing
  TensorScaling ComplexGaussianWick GaussianHaarTensor HaarReflectedEntropy
  CutGramGaussianCoordinates
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

abbrev Bulk (bulk : V → Bool) := {v : V // bulk v = true}

def networkAmplitude (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (z : (v : Bulk bulk) → LocalIndex ends d v.val → ℂ) :=
  contractionAmplitude
    (fun p => boundaryKernel ends d bulk (assembleABC region p))
    (fun (v : Bulk bulk) i => graphAssignment ends d v.val i) z

theorem groupedAmplitude_eq_networkAmplitude (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    groupedAmplitude ends d bulk region x =
      networkAmplitude ends d bulk region (fun v j => coordinate (x v.val) j) := rfl

def gaussianEntropy (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region) (m n : ℝ)
    (y : ScalarIndex (LocalIndex ends d) → ℝ) : ℝ :=
  reflectedEntropy m n (normalizedBoundaryDensity
    (groupedAmplitude ends d bulk region (unflattenTensor y)))

variable (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
variable [∀ v : Bulk bulk, Nonempty (LocalIndex ends d v.val)]

def haarEntropy (m n : ℝ)
    (z : (v : Bulk bulk) → Metric.sphere (0 : EuclideanSpace ℂ (LocalIndex ends d v.val)) 1) : ℝ :=
  reflectedEntropy m n (normalizedBoundaryDensity
    (networkAmplitude ends d bulk region (fun v j => (z v).val j)))

theorem scalar_bulk_measurePreserving :
    MeasurePreserving (fun y : ScalarIndex (LocalIndex ends d) → ℝ =>
      fun v : Bulk bulk => unflattenTensor y v.val)
      (productGaussian (ScalarIndex (LocalIndex ends d)))
      (tensorGaussian (fun v : Bulk bulk => LocalIndex ends d v.val)) := by
  exact (pi_restriction_measurePreserving
    (fun v => complexGaussianEnsemble (LocalIndex ends d v)) (fun v => bulk v = true)).comp
      unflattenTensor_measurePreserving

theorem gaussian_haar_bad_event_eq (m n χ L ε : ℝ) (hm : 0 ≤ m) (hn : 1 < n) :
    (productGaussian (ScalarIndex (LocalIndex ends d))).real {y |
      ε < |gaussianEntropy ends d bulk region m n y / Real.log χ - L|} =
    (tensorHaar (fun v : Bulk bulk => LocalIndex ends d v.val)).real {z |
      ε < |haarEntropy ends d bulk region m n z / Real.log χ - L|} := by
  let K := fun p => boundaryKernel ends d bulk (assembleABC region p)
  let assignment := fun (v : Bulk bulk) i => graphAssignment ends d v.val i
  have hf : Measurable (fun x : (v : Bulk bulk) → LocalIndex ends d v.val → Bool → ℝ =>
      reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude K assignment (fun v j => coordinate (x v) j)))) :=
    (reflectedEntropy_measurable m n hm hn).comp (gaussian_density_measurable K assignment)
  have hs : MeasurableSet {x : (v : Bulk bulk) → LocalIndex ends d v.val → Bool → ℝ |
      ε < |reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude K assignment (fun v j => coordinate (x v) j))) / Real.log χ - L|} :=
    measurableSet_lt measurable_const ((hf.div_const _).sub_const _).abs
  have H := (scalar_bulk_measurePreserving ends d bulk).measureReal_preimage hs.nullMeasurableSet
  have HH := congrArg ENNReal.toReal (reflected_entropy_bad_event_eq K assignment m n χ L ε hm hn)
  exact H.trans HH

theorem gaussian_haar_mean_error_eq (m n χ L : ℝ) (hm : 0 ≤ m) (hn : 1 < n) :
    (∫ y, |gaussianEntropy ends d bulk region m n y / Real.log χ - L|
      ∂productGaussian (ScalarIndex (LocalIndex ends d))) =
    (∫ z, |haarEntropy ends d bulk region m n z / Real.log χ - L|
      ∂tensorHaar (fun v : Bulk bulk => LocalIndex ends d v.val)) := by
  let K := fun p => boundaryKernel ends d bulk (assembleABC region p)
  let assignment := fun (v : Bulk bulk) i => graphAssignment ends d v.val i
  let f := fun x : (v : Bulk bulk) → LocalIndex ends d v.val → Bool → ℝ =>
      |reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude K assignment (fun v j => coordinate (x v) j))) / Real.log χ - L|
  have hf : Measurable f :=
    ((((reflectedEntropy_measurable m n hm hn).comp
      (gaussian_density_measurable K assignment)).div_const _).sub_const _).abs
  have H := integral_map (μ := productGaussian (ScalarIndex (LocalIndex ends d)))
    (scalar_bulk_measurePreserving ends d bulk).measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [(scalar_bulk_measurePreserving ends d bulk).map_eq] at H
  exact H.symm.trans (reflected_entropy_mean_error_eq K assignment m n χ L hm hn)

#print axioms groupedAmplitude_eq_networkAmplitude
#print axioms scalar_bulk_measurePreserving
#print axioms gaussian_haar_bad_event_eq
#print axioms gaussian_haar_mean_error_eq
end
end ReflectedEntropy.NetworkHaarEntropy
