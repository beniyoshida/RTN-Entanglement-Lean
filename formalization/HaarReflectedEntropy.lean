import GaussianHaarTensor
import MatrixCFCMeasurable
import PhysicalMatrixEntropy

/-!
# Gaussian–Haar equality for the actual reflected entropy

The observable takes the contracted boundary density, traces out C,
applies the actual purification power, realigns the result, and computes
the normalized reflected marginal's Rényi entropy.
-/
namespace ReflectedEntropy.HaarReflectedEntropy
noncomputable section
open Matrix MeasureTheory ReflectedState ComplexGaussianWick TensorScaling
open scoped Matrix.L2OpNorm
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B]

def reflectedEntropy (m n : ℝ)
    (D : Matrix ((A × B) × C) ((A × B) × C) ℂ) : ℝ :=
  DensityEntropy.renyi
    (Realignment.realign (cfc (fun x : ℝ => x ^ (m / 2)) (partialTraceRight D))) n

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem continuous_partialTraceRight : Continuous
    (partialTraceRight : Matrix ((A × B) × C) ((A × B) × C) ℂ →
      Matrix (A × B) (A × B) ℂ) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  exact continuous_finset_sum _ (fun c _ =>
    (continuous_apply (b, c)).comp (continuous_apply (a, c)))

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem continuous_realign : Continuous
    (Realignment.realign : Matrix (A × B) (A × B) ℂ → Matrix (A × A) (B × B) ℂ) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  exact (continuous_apply (a.2, b.2)).comp (continuous_apply (a.1, b.1))

theorem reflectedEntropy_measurable (m n : ℝ) (hm : 0 ≤ m) (hn : 1 < n) :
    Measurable (reflectedEntropy (A := A) (B := B) (C := C) m n) := by
  exact (PhysicalMatrixEntropy.measurable_renyi n hn).comp
    (continuous_realign.measurable.comp
      ((MatrixCFCMeasurable.measurable_cfc _
        (Real.continuous_rpow_const (by linarith : 0 ≤ m / 2))).comp
          continuous_partialTraceRight.measurable))

variable {V : Type*} [Fintype V] {J : V → Type*}
  [∀ v, Fintype (J v)] [∀ v, Nonempty (J v)]

omit [∀ v, Nonempty (J v)] in
theorem gaussian_density_measurable {I D : Type*} [Fintype I] [Fintype D]
    (K : D → I → ℂ) (localAssignment : (v : V) → I → J v) :
    Measurable (fun x : (v : V) → J v → Bool → ℝ =>
      normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j))) := by
  have hcoord (v : V) (j : J v) : Continuous
      (fun x : (v : V) → J v → Bool → ℝ => coordinate (x v) j) := by
    unfold coordinate ComplexGaussianMoments.standardComplexCoordinate
    fun_prop
  have hamp (b : D) : Continuous
      (fun x : (v : V) → J v → Bool → ℝ =>
        contractionAmplitude K localAssignment (fun v j => coordinate (x v) j) b) := by
    unfold contractionAmplitude
    apply continuous_finset_sum
    intro i _
    apply continuous_const.mul
    apply continuous_finset_prod
    intro v _
    exact hcoord v (localAssignment v i)
  have hnorm : Continuous
      (fun x : (v : V) → J v → Bool → ℝ =>
        boundaryNormSq (contractionAmplitude K localAssignment (fun v j => coordinate (x v) j))) := by
    unfold boundaryNormSq
    exact continuous_finset_sum _ (fun b _ => Complex.continuous_normSq.comp (hamp b))
  apply measurable_pi_lambda
  intro b
  apply measurable_pi_lambda
  intro d
  exact ((hamp b).measurable.mul (Complex.continuous_conj.comp (hamp d)).measurable).div
    (Complex.continuous_ofReal.measurable.comp hnorm.measurable)

/-- The final physical reflected entropy has exactly the same law in the
actual Gaussian and canonical independent Haar tensor models. -/
theorem reflected_entropy_law {I : Type*} [Fintype I]
    (K : ((A × B) × C) → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m n : ℝ) (hm : 0 ≤ m) (hn : 1 < n) :
    (GaussianHaarTensor.tensorGaussian J).map (fun x =>
      reflectedEntropy m n (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j)))) =
    (GaussianHaarTensor.tensorHaar J).map (fun z =>
      reflectedEntropy m n (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j)))) := by
  have H := congrArg (fun μ => μ.map (reflectedEntropy (A := A) (B := B) (C := C) m n))
    (GaussianHaarTensor.contracted_density_law K localAssignment)
  dsimp only at H
  rw [Measure.map_map (reflectedEntropy_measurable m n hm hn)
      (gaussian_density_measurable K localAssignment),
    Measure.map_map (reflectedEntropy_measurable m n hm hn)
      (GaussianHaarTensor.haar_density_measurable K localAssignment)] at H
  exact H

theorem reflected_entropy_bad_event_eq {I : Type*} [Fintype I]
    (K : ((A × B) × C) → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m n χ L ε : ℝ) (hm : 0 ≤ m) (hn : 1 < n) :
    (GaussianHaarTensor.tensorGaussian J) {x |
      ε < |reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude K localAssignment (fun v j => coordinate (x v) j))) /
          Real.log χ - L|} =
    (GaussianHaarTensor.tensorHaar J) {z |
      ε < |reflectedEntropy m n (normalizedBoundaryDensity
        (contractionAmplitude K localAssignment (fun v j => (z v).val j))) /
          Real.log χ - L|} := by
  have hset : MeasurableSet {t : ℝ | ε < |t / Real.log χ - L|} :=
    measurableSet_lt measurable_const ((measurable_id.div_const _).sub_const _).abs
  have H := congrArg (fun μ : Measure ℝ => μ {t : ℝ | ε < |t / Real.log χ - L|})
    (reflected_entropy_law K localAssignment m n hm hn)
  dsimp only at H
  have hG : Measurable (fun x : (v : V) → J v → Bool → ℝ =>
      reflectedEntropy m n (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j)))) :=
    (reflectedEntropy_measurable m n hm hn).comp (gaussian_density_measurable K localAssignment)
  have hH : Measurable (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 =>
      reflectedEntropy m n (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j)))) :=
    (reflectedEntropy_measurable m n hm hn).comp
      (GaussianHaarTensor.haar_density_measurable K localAssignment)
  rw [Measure.map_apply hG hset, Measure.map_apply hH hset] at H
  exact H

theorem reflected_entropy_mean_error_eq {I : Type*} [Fintype I]
    (K : ((A × B) × C) → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m n χ L : ℝ) (hm : 0 ≤ m) (hn : 1 < n) :
    (∫ x, |reflectedEntropy m n (normalizedBoundaryDensity
      (contractionAmplitude K localAssignment (fun v j => coordinate (x v) j))) /
        Real.log χ - L| ∂GaussianHaarTensor.tensorGaussian J) =
    (∫ z, |reflectedEntropy m n (normalizedBoundaryDensity
      (contractionAmplitude K localAssignment (fun v j => (z v).val j))) /
        Real.log χ - L| ∂GaussianHaarTensor.tensorHaar J) := by
  have hg : Measurable (fun t : ℝ => |t / Real.log χ - L|) :=
    ((measurable_id.div_const _).sub_const _).abs
  have hG : Measurable (fun x : (v : V) → J v → Bool → ℝ =>
      reflectedEntropy m n (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => coordinate (x v) j)))) :=
    (reflectedEntropy_measurable m n hm hn).comp (gaussian_density_measurable K localAssignment)
  have hH : Measurable (fun z : (v : V) → Metric.sphere (0 : EuclideanSpace ℂ (J v)) 1 =>
      reflectedEntropy m n (normalizedBoundaryDensity (contractionAmplitude K localAssignment
        (fun v j => (z v).val j)))) :=
    (reflectedEntropy_measurable m n hm hn).comp
      (GaussianHaarTensor.haar_density_measurable K localAssignment)
  rw [← integral_map hG.aemeasurable hg.aestronglyMeasurable,
    ← integral_map hH.aemeasurable hg.aestronglyMeasurable,
    reflected_entropy_law K localAssignment m n hm hn]

#print axioms continuous_partialTraceRight
#print axioms continuous_realign
#print axioms reflectedEntropy_measurable
#print axioms gaussian_density_measurable
#print axioms reflected_entropy_law
#print axioms reflected_entropy_bad_event_eq
#print axioms reflected_entropy_mean_error_eq
end
end ReflectedEntropy.HaarReflectedEntropy
