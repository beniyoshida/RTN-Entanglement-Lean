import CenteredNetworkDualMoment
import GaussianPolynomialNull

/-! # Genuine almost-everywhere nonzero centered comparison

The exact positive second moment makes at least one actual matrix-entry
polynomial nonzero. The Gaussian polynomial null-set theorem then gives
almost-everywhere nonvanishing, as required for normalization of the
comparison purification. No assertion is made at exceptional zero samples.
-/
namespace ReflectedEntropy.CenteredNetworkNonzero
noncomputable section
open MeasureTheory Matrix MvPolynomial GaussianStein GaussianMoments GaussianPolynomialNull
  NetworkPolynomial NetworkPolynomialParts ReflectedState TensorContractions TensorNetworkWick
  NetworkReplicaGraph NetworkReplicaDualEnsemble NetworkReplicaDualLimit NetworkBoundaryReindex
  CenteredNetworkDualMoment
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false

/-- A positive actual polynomial-matrix second moment supplies a nonzero
entry polynomial and hence an almost-everywhere nonzero matrix. -/
theorem polynomial_matrix_ae_ne_zero {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    (P : Matrix A B (MvPolynomial ι ℂ))
    (hmean : 0 < ∫ y, frobeniusSq (P.map (fun p => evalReal p y)) ∂productGaussian ι) :
    ∀ᵐ y ∂productGaussian ι, P.map (fun p => evalReal p y) ≠ 0 := by
  have hp : P ≠ 0 := by
    intro hz
    have HE : ∀ y, frobeniusSq (P.map (fun p => evalReal p y)) = 0 := by
      intro y
      apply (frobeniusSq_eq_zero_iff _).mpr
      ext a b
      simp only [Matrix.map_apply, hz, Matrix.zero_apply, evalReal, map_zero]
    simp only [HE, integral_zero, lt_self_iff_false] at hmean
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hp
  obtain ⟨b, hab⟩ := Function.ne_iff.mp ha
  filter_upwards [gaussian_polynomial_ae_ne_zero (P a b) hab] with y hy
  intro hz
  apply hy
  exact congrFun (congrFun hz a) b

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Exact positive Frobenius mean on the scalar Gaussian coordinate space. -/
theorem coefficientPolynomial_mean_pos (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hflat : ∀ e, (d e : ℝ) = χ ^ w e) :
    0 < ∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
      frobeniusSq ((coefficientPolynomial ends d (bulk boundary) U region).map
        (fun p => evalReal p y)) ∂productGaussian (ScalarIndex (LocalIndex ends d)) := by
  have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends d)) _ _ from
    flattenTensor_measurePreserving).integral_comp'
      (fun y => frobeniusSq ((coefficientPolynomial ends d (bulk boundary) U region).map
        (fun p => evalReal p y)))
  have H' : (∫ x, frobeniusSq (normalizedCoefficient ends d (bulk boundary) U region x)
        ∂tensorEnsemble (LocalIndex ends d)) =
      (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
        frobeniusSq ((coefficientPolynomial ends d (bulk boundary) U region).map
          (fun p => evalReal p y)) ∂productGaussian (ScalarIndex (LocalIndex ends d))) := by
    simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      eval_coefficientPolynomial] using H
  rw [← H', expected_normalizedCoefficient_frobeniusSq ends d boundary U hU region hretain w χ hχ hflat]
  exact Real.rpow_pos_of_pos hχ _

/-- The genuine centered physical comparison coefficient is nonzero almost
surely, even though it can vanish on exceptional samples. -/
theorem normalizedCoefficient_ae_ne_zero (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hflat : ∀ e, (d e : ℝ) = χ ^ w e) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d),
      normalizedCoefficient ends d (bulk boundary) U region x ≠ 0 := by
  have H := polynomial_matrix_ae_ne_zero (coefficientPolynomial ends d (bulk boundary) U region)
    (coefficientPolynomial_mean_pos ends d boundary U hU region hretain w χ hχ hflat)
  rw [← flattenTensor_measurePreserving.map_eq] at H
  have H' := ae_of_ae_map flattenTensor_measurable.aemeasurable H
  filter_upwards [H'] with x hx
  simpa only [eval_coefficientPolynomial] using hx

theorem normalizedCoefficient_frobeniusSq_ae_pos (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hflat : ∀ e, (d e : ℝ) = χ ^ w e) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d),
      0 < frobeniusSq (normalizedCoefficient ends d (bulk boundary) U region x) := by
  filter_upwards [normalizedCoefficient_ae_ne_zero ends d boundary U hU region hretain w χ hχ hflat] with x hx
  exact (frobeniusSq_pos_iff _).mpr hx

#print axioms polynomial_matrix_ae_ne_zero
#print axioms coefficientPolynomial_mean_pos
#print axioms normalizedCoefficient_ae_ne_zero
#print axioms normalizedCoefficient_frobeniusSq_ae_pos
end
end ReflectedEntropy.CenteredNetworkNonzero
