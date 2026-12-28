import CenteredNetworkSingletonMoment

/-! # Actual fourth moment of the normalized centered comparison

The extra conditional averages outside the selected base restrict the genuine
Wick survivor set. Thus the same graph energy bound controls the actual
comparison matrix, on the scalar Gaussian space used for entropy continuity.
-/
namespace ReflectedEntropy.CenteredNetworkSingletonMoment
noncomputable section
open MeasureTheory Equiv Matrix TensorContractions TensorNetworkWick NetworkReplicaGraph
  ThreeBoundarySewing GraphBoundarySewing CenteredNetworkPhysicalRank
  UnequalBoundary BoundaryPermutations UnequalReplicaEnsemble UnequalReplicaMoment
  PhysicalCenteredMomentScaling CenteredNetworkNormalization SingularValueMoments
  CenteredNetworkComparisonNormalization CenteredNetworkDualMoment NetworkPolynomial
  GaussianStein GaussianMoments
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The comparison's exact normalization agrees with the singleton power scale. -/
theorem scaledCoefficient_eq_singleton (χ C0 : ℝ) (hχ : 0 < χ)
    (ends : E → V × V) (dim : E → ℕ) (bulk U : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    scaledCoefficient χ C0 ends dim bulk U region x =
      Realignment.realign (powerScale χ C0 (bondDimension dim) 0 •
        physicalComponent ends dim bulk U region x) := by
  have hr : χ ^ (-C0 / 2) * χ ^ C0 = χ ^ (C0 / 2) := by
    rw [← Real.rpow_add hχ]
    congr 1
    ring
  have hs : χ ^ (C0 / 2) * (bondDimension dim)⁻¹ =
      powerScale χ C0 (bondDimension dim) 0 := by
    calc
      _ = (χ ^ (-C0 / 2) * χ ^ C0) * (bondDimension dim)⁻¹ := by rw [hr]
      _ = _ := by simp only [powerScale, Nat.zero_add, pow_one]; ring
  ext a b
  simp only [scaledCoefficient, normalizedCoefficient, Realignment.realign,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hs]

/-- Fully averaged centered-comparison purity on the actual tensor ensemble. -/
theorem scaledCoefficient_tensor_fourth_moment_upper
    (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W D : Finset V) (hgeo : CutGeometry ends weight A B C W W D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    (∫ x, singularMoment (scaledCoefficient χ (FlowExistence.cutCapacity ends weight W)
      ends dim (bulkMask A B C) (centerMask W) (terminalRegion (bulkMask A B C) A B) x) 4
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      ((4 : ℕ).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-(2 * FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends weight W) D)) := by
  have HE : (∫ x, singularMoment (scaledCoefficient χ (FlowExistence.cutCapacity ends weight W)
      ends dim (bulkMask A B C) (centerMask W) (terminalRegion (bulkMask A B C) A B) x) 4
      ∂tensorEnsemble (LocalIndex ends dim)) =
      (∫ x, singularMoment (Realignment.realign
        (powerScale χ (FlowExistence.cutCapacity ends weight W) (bondDimension dim) 0 •
          physicalComponent ends dim (bulkMask A B C) (centerMask W)
            (terminalRegion (bulkMask A B C) A B) x)) 4
        ∂tensorEnsemble (LocalIndex ends dim)) := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg (fun M => singularMoment M 4)
      (scaledCoefficient_eq_singleton χ _ (zero_lt_one.trans_le hχ) ends dim _ _ _ x)
  refine HE.trans_le ?_
  have H := scaled_component_integer_moment_upper (ell := 2) (by decide)
    ends dim weight A B C W W D hgeo χ hχ hdim
  have hlabels : totalLabels (fun _ : Replica 2 => 0) = 4 := by
    simp [totalLabels, Replica]
  have hcost : replicaCost (2 : ℝ) (FlowExistence.cutCapacity ends weight W -
      FlowExistence.cutCapacity ends weight W)
      (FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends weight W) D) =
      2 * FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends weight W) D := by
    unfold replicaCost
    ring
  have horder : 2 * (2 : ℝ) = 4 := by norm_num
  simpa only [Nat.cast_ofNat, hlabels, hcost, horder] using H

/-- The actual scalar-coordinate Gaussian fourth moment required at n=1. -/
theorem scaledCoefficient_fourth_moment_upper
    (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W D : Finset V) (hgeo : CutGeometry ends weight A B C W W D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    (∫ y : ScalarIndex (LocalIndex ends dim) → ℝ,
      singularMoment (scaledCoefficient χ (FlowExistence.cutCapacity ends weight W)
        ends dim (bulkMask A B C) (centerMask W) (terminalRegion (bulkMask A B C) A B)
          (unflattenTensor y)) 4 ∂productGaussian (ScalarIndex (LocalIndex ends dim))) ≤
      ((4 : ℕ).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-(2 * FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends weight W) D)) := by
  have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends dim)).symm _ _ from
    unflattenTensor_measurePreserving).integral_comp' (fun x =>
      singularMoment (scaledCoefficient χ (FlowExistence.cutCapacity ends weight W)
        ends dim (bulkMask A B C) (centerMask W) (terminalRegion (bulkMask A B C) A B) x) 4)
  exact H.trans_le (scaledCoefficient_tensor_fourth_moment_upper
    ends dim weight A B C W D hgeo χ hχ hdim)

#print axioms scaledCoefficient_eq_singleton
#print axioms scaledCoefficient_tensor_fourth_moment_upper
#print axioms scaledCoefficient_fourth_moment_upper
end
end ReflectedEntropy.CenteredNetworkSingletonMoment
