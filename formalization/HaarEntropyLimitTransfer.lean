import HaarReflectedEntropy
import NetworkPolynomial

/-! # Exact transfer of scalar Gaussian entropy limits to canonical Haar tensors -/
namespace ReflectedEntropy.HaarEntropyLimitTransfer
noncomputable section
open MeasureTheory Filter GaussianStein GaussianMoments NetworkPolynomial
open TensorNetworkWick HaarReflectedEntropy TensorScaling ComplexGaussianWick
open scoped Topology

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]

theorem scalar_bad_event_eq_tensor (f : ((v : V) → J v → Bool → ℝ) → ℝ)
    (hf : Measurable f) (χ L ε : ℝ) :
    (productGaussian (ScalarIndex J)).real {y |
      ε < |f (unflattenTensor y) / Real.log χ - L|} =
    (GaussianHaarTensor.tensorGaussian J).real {x |
      ε < |f x / Real.log χ - L|} := by
  have hs : MeasurableSet {x | ε < |f x / Real.log χ - L|} :=
    measurableSet_lt measurable_const ((hf.div_const _).sub_const _).abs
  have hm : (productGaussian (ScalarIndex J)).map (unflattenTensor (J := J)) =
      GaussianHaarTensor.tensorGaussian J := unflattenTensor_measurePreserving.map_eq
  have h := congrArg (fun μ => μ {x | ε < |f x / Real.log χ - L|}) hm
  dsimp only at h
  rw [Measure.map_apply unflattenTensor_measurable hs] at h
  exact congrArg ENNReal.toReal h

theorem scalar_mean_error_eq_tensor (f : ((v : V) → J v → Bool → ℝ) → ℝ)
    (χ L : ℝ) :
    (∫ y, |f (unflattenTensor y) / Real.log χ - L| ∂productGaussian (ScalarIndex J)) =
    (∫ x, |f x / Real.log χ - L| ∂GaussianHaarTensor.tensorGaussian J) := by
  exact (show MeasurePreserving (tensorCoordinates (J := J)).symm _ _ from
    unflattenTensor_measurePreserving).integral_comp' (fun x => |f x / Real.log χ - L|)

variable {I : Type*} {J' : I → V → Type*} [∀ i v, Fintype (J' i v)]
    [∀ i v, Nonempty (J' i v)]
    {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]

/-- The scalar Gaussian computation supplies both limits for the
independently defined canonical Haar model, with the exact physical entropy. -/
theorem haar_probability_and_mean
    (l : Filter I) (χ : I → ℝ) (m n L : ℝ) (hm : 0 ≤ m) (hn : 1 < n)
    (K : (i : I) → ((A i × B i) × C i) → D i → ℂ)
    (assignment : (i : I) → (v : V) → D i → J' i v)
    (hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i =>
      (productGaussian (ScalarIndex (J' i))).real {y | ε <
        |reflectedEntropy m n (normalizedBoundaryDensity
          (contractionAmplitude (K i) (assignment i)
            (fun v j => coordinate (unflattenTensor y v) j))) / Real.log (χ i) - L|}) l (𝓝 0))
    (hmean : Tendsto (fun i => ∫ y,
      |reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude (K i) (assignment i)
          (fun v j => coordinate (unflattenTensor y v) j))) / Real.log (χ i) - L|
        ∂productGaussian (ScalarIndex (J' i))) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i =>
      (GaussianHaarTensor.tensorHaar (J' i)).real {z | ε <
        |reflectedEntropy m n (normalizedBoundaryDensity
          (contractionAmplitude (K i) (assignment i) (fun v j => (z v).val j))) /
            Real.log (χ i) - L|}) l (𝓝 0)) ∧
    Tendsto (fun i => ∫ z,
      |reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude (K i) (assignment i) (fun v j => (z v).val j))) /
          Real.log (χ i) - L| ∂GaussianHaarTensor.tensorHaar (J' i)) l (𝓝 0) := by
  have hmeas (i : I) : Measurable (fun x : (v : V) → J' i v → Bool → ℝ =>
      reflectedEntropy m n (normalizedBoundaryDensity
      (contractionAmplitude (K i) (assignment i) (fun v j => coordinate (x v) j)))) :=
    (reflectedEntropy_measurable m n hm hn).comp
      (gaussian_density_measurable (K i) (assignment i))
  constructor
  · intro ε hε
    apply (hprob ε hε).congr'
    filter_upwards [] with i
    rw [scalar_bad_event_eq_tensor _ (hmeas i)]
    exact congrArg ENNReal.toReal
      (reflected_entropy_bad_event_eq (K i) (assignment i) m n (χ i) L ε hm hn)
  · apply hmean.congr'
    filter_upwards [] with i
    exact (scalar_mean_error_eq_tensor (fun x : (v : V) → J' i v → Bool → ℝ =>
      reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude (K i) (assignment i) (fun v j => coordinate (x v) j))))
          (χ i) L).trans
      (reflected_entropy_mean_error_eq (K i) (assignment i) m n (χ i) L hm hn)

#print axioms scalar_bad_event_eq_tensor
#print axioms scalar_mean_error_eq_tensor
#print axioms haar_probability_and_mean
end
end ReflectedEntropy.HaarEntropyLimitTransfer
