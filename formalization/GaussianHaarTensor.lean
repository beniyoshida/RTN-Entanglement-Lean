import GaussianHaar

/-! # Independent vertex Haar coupling and contracted physical density

The product law is proved for arbitrary finite vertex sets and arbitrary
dependent nonzero local dimensions. The a.e. coupling preserves the actual
finite tensor contraction's normalized boundary density.
-/

namespace ReflectedEntropy.GaussianHaarTensor
noncomputable section
open MeasureTheory GaussianHaarRadial GaussianHaarComplex GaussianHaar
open ComplexGaussianWick TensorScaling
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {J : V → Type*}
  [∀ v, Fintype (J v)] [∀ v, Nonempty (J v)]

/-- Actual independent complex Gaussian tensors, with vertex-dependent dimensions. -/
def tensorGaussian (J : V → Type*) [∀ v, Fintype (J v)] :
    Measure ((v : V) → J v → Bool → ℝ) :=
  Measure.pi (fun v => complexGaussianEnsemble (J v))

/-- The independently defined product of canonical surface probability measures. -/
def tensorHaar (J : V → Type*) [∀ v, Fintype (J v)] [∀ v, Nonempty (J v)] :
    Measure ((v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1) :=
  Measure.pi (fun v => haarVector (J v))

instance : IsProbabilityMeasure (tensorGaussian J) := by
  unfold tensorGaussian
  infer_instance

instance : IsProbabilityMeasure (tensorHaar J) := by
  unfold tensorHaar
  infer_instance

/-- Normalize the actual Gaussian tensor separately at each vertex. -/
def tensorCoupling (x : (v : V) → J v → Bool → ℝ) (v : V) :
    Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 := gaussianToHaar (J v) (x v)

/-- Independent Gaussian vertices retain the exact product Haar law. -/
theorem tensorCoupling_measurePreserving :
    MeasurePreserving (tensorCoupling (J := J)) (tensorGaussian J) (tensorHaar J) :=
  measurePreserving_pi _ _ (fun _ => gaussianToHaar_measurePreserving)

theorem tensorCoupling_map : (tensorGaussian J).map tensorCoupling = tensorHaar J :=
  tensorCoupling_measurePreserving.map_eq

/-- Every tensor has positive radial norm simultaneously outside one null set. -/
theorem tensor_radii_ae_ne_zero :
    ∀ᵐ x ∂tensorGaussian J, ∀ v, complexVector (x v) ≠ 0 := by
  apply ae_all_iff.mpr
  intro v
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun v => complexGaussianEnsemble (J v)) (i := v)).eventually
      complexVector_ae_ne_zero

/-- Exact coordinate rescaling at each nonzero Gaussian tensor. -/
theorem coupling_coordinate {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → Bool → ℝ) (hx : complexVector x ≠ 0) (i : ι) :
    (gaussianToHaar ι x).val i = (‖complexVector x‖⁻¹ : ℂ) * coordinate x i := by
  unfold gaussianToHaar
  rw [normalize_of_ne_zero _ hx, PiLp.smul_apply]
  simp only [Complex.real_smul, complexVector, WithLp.equiv_symm_pi_apply, Complex.ofReal_inv]

/-- The physical normalized density of the contracted network is unchanged
by the genuine Gaussian-to-Haar coupling, almost surely. -/
theorem contracted_density_coupling_ae
    {I B : Type*} [Fintype I] [Fintype B]
    (K : B → I → ℂ) (localAssignment : (v : V) → I → J v) :
    ∀ᵐ x ∂tensorGaussian J,
      normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (tensorCoupling x v).val j)) =
      normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j)) := by
  filter_upwards [tensor_radii_ae_ne_zero (J := J)] with x hx
  have heq : (fun v j => (tensorCoupling x v).val j) =
      fun v j => (‖complexVector (x v)‖⁻¹ : ℂ) * coordinate (x v) j := by
    funext v j
    exact coupling_coordinate (x v) (hx v) j
  rw [heq]
  apply contracted_density_radial_invariance
  intro v
  exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (hx v))

/-- The contracted density is a measurable observable of the canonical Haar tensors. -/
theorem haar_density_measurable
    {I B : Type*} [Fintype I] [Fintype B]
    (K : B → I → ℂ) (localAssignment : (v : V) → I → J v) :
    Measurable (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 =>
      normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j))) := by
  have hcoord (v : V) (j : J v) : Continuous
      (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 => (z v).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply v))
  have hamp (b : B) : Continuous
      (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 =>
        contractionAmplitude K localAssignment (fun v j => (z v).val j) b) := by
    unfold contractionAmplitude
    apply continuous_finset_sum
    intro i _
    apply continuous_const.mul
    apply continuous_finset_prod
    intro v _
    exact hcoord v (localAssignment v i)
  have hnorm : Continuous
      (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 =>
        boundaryNormSq (contractionAmplitude K localAssignment (fun v j => (z v).val j))) := by
    unfold boundaryNormSq
    apply continuous_finset_sum
    intro b _
    exact Complex.continuous_normSq.comp (hamp b)
  apply measurable_pi_lambda
  intro b
  apply measurable_pi_lambda
  intro d
  exact ((hamp b).measurable.mul (Complex.continuous_conj.comp (hamp d)).measurable).div
    (Complex.continuous_ofReal.measurable.comp hnorm.measurable)

/-- The actual Gaussian and independent Haar tensor models give exactly the
same probability law for the normalized contracted boundary density. -/
theorem contracted_density_law
    {I B : Type*} [Fintype I] [Fintype B]
    (K : B → I → ℂ) (localAssignment : (v : V) → I → J v) :
    (tensorGaussian J).map (fun x =>
      normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j))) =
    (tensorHaar J).map (fun z =>
      normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j))) := by
  rw [← tensorCoupling_map, Measure.map_map (haar_density_measurable K localAssignment)
    tensorCoupling_measurePreserving.measurable]
  apply Measure.map_congr
  filter_upwards [contracted_density_coupling_ae K localAssignment] with x hx
  exact hx.symm

#print axioms tensorCoupling_measurePreserving
#print axioms tensorCoupling_map
#print axioms tensor_radii_ae_ne_zero
#print axioms coupling_coordinate
#print axioms contracted_density_coupling_ae
#print axioms haar_density_measurable
#print axioms contracted_density_law

end
end ReflectedEntropy.GaussianHaarTensor
