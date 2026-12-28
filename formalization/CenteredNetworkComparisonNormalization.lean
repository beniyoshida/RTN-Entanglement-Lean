import CenteredNetworkPhysicalComparison
import CenteredNetworkNonzero
import NetworkReplicaGaussianNonzero
import PurificationLinearComparison
import FrobeniusComparisonProbability

/-! # Actual normalized centered comparison

The actual linear Gram purification is exactly χ^(C₀/2) times the raw
realigned density. Its genuine centered comparison is measurable and
nonzero almost everywhere. The network cut-gap estimate gives their
vanishing difference on the same scalar Gaussian coordinate space.
-/
namespace ReflectedEntropy.CenteredNetworkComparisonNormalization
noncomputable section
open MeasureTheory Equiv Matrix Filter GaussianStein GaussianMoments NetworkPolynomial NetworkPolynomialParts
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  NetworkBoundaryReindex CenteredNetworkNormalization CenteredNetworkDualMoment
  NetworkReplicaPhysicalCorrelation NetworkReplicaRawPolynomial CenteredNetworkNonzero
  CenteredNetworkComparison CenteredNetworkPhysicalComparison ReflectedState
  SchattenInequalities PurificationFamilyApprox PurificationEntropyAssembly
  FrobeniusComparisonProbability
open scoped BigOperators Topology Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def scaledCoefficient (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (bulk base : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((χ ^ (C₀ / 2) : ℝ) : ℂ) • normalizedCoefficient ends d bulk base region x

def scaledRaw (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((χ ^ (C₀ / 2) : ℝ) : ℂ) • Realignment.realign (normalizedRaw ends d bulk region x)

theorem scaledCoefficient_flat_measurable (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (bulk base : V → Bool) (region : Terminal bulk → Triway.Region) :
    Measurable (fun y : ScalarIndex (LocalIndex ends d) → ℝ =>
      scaledCoefficient χ C₀ ends d bulk base region (unflattenTensor y)) := by
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  have HE (y : ScalarIndex (LocalIndex ends d) → ℝ) :=
    congrArg (fun M => M a b) (eval_coefficientPolynomial ends d bulk base region (unflattenTensor y))
  change ∀ y, _ at HE
  have H : Measurable (fun y : ScalarIndex (LocalIndex ends d) → ℝ =>
      ((χ ^ (C₀ / 2) : ℝ) : ℂ) * evalReal (coefficientPolynomial ends d bulk base region a b) y) :=
    measurable_const.mul (GaussianPolynomialNull.continuous_evalReal
      (coefficientPolynomial ends d bulk base region a b)).measurable
  convert H using 1
  funext y
  exact (congrArg (((χ ^ (C₀ / 2) : ℝ) : ℂ) * ·) (HE y)).symm

theorem scaledCoefficient_ae_ne_zero (χ C₀ : ℝ) (hχ : 0 < χ)
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region) (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d), scaledCoefficient χ C₀ ends d (bulk boundary) base region x ≠ 0 := by
  filter_upwards [normalizedCoefficient_ae_ne_zero ends d boundary base hb region hretain w χ hχ hd] with x hx
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hχ _).ne') hx

theorem scaledCoefficient_flat_ae_ne_zero (χ C₀ : ℝ) (hχ : 0 < χ)
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region) (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends d)),
      scaledCoefficient χ C₀ ends d (bulk boundary) base region (unflattenTensor y) ≠ 0 := by
  have H := scaledCoefficient_ae_ne_zero χ C₀ hχ ends d boundary base hb region hretain w hd
  rw [← unflattenTensor_measurePreserving.map_eq] at H
  exact ae_of_ae_map unflattenTensor_measurable.aemeasurable H

theorem linearPurification_eq_scaledRaw {K : Type*} [Fintype K]
    (χ C₀ : ℝ) (hχ : 0 < χ) (hcard : (Fintype.card K : ℝ) = χ ^ C₀)
    (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (T : Matrix (AIndex region (fun v => LocalIndex ends d v.val) ×
      BIndex region (fun v => LocalIndex ends d v.val)) K ℂ)
    (hGram : T * Tᴴ = ((χ ^ C₀ : ℝ) : ℂ) • normalizedRaw ends d bulk region x) :
    Realignment.realign (((Real.sqrt (Fintype.card K))⁻¹ : ℂ) •
      cfc (fun y : ℝ => y ^ (1 : ℝ)) (T * Tᴴ)) = scaledRaw χ C₀ ends d bulk region x := by
  simp only [Real.rpow_one]
  rw [cfc_id' (p := IsSelfAdjoint) ℝ (T * Tᴴ) (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian,
    hGram, smul_smul, ← Complex.ofReal_inv, inverse_sqrt_cutCard χ C₀ hχ hcard]
  have hs : ((χ ^ (-C₀ / 2) : ℝ) : ℂ) * ((χ ^ C₀ : ℝ) : ℂ) = ((χ ^ (C₀ / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hχ]
    congr 2
    ring
  rw [hs]
  rfl

theorem scaledRaw_sub_eq_scaledDifference (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    scaledRaw χ C₀ ends d (bulk boundary) region x - scaledCoefficient χ C₀ ends d (bulk boundary) base region x =
      scaledDifference χ C₀ ends d boundary base region x := by
  unfold scaledRaw scaledCoefficient scaledDifference physicalDifference
  exact (smul_sub _ _ _).symm

/-- Measurable-equivalence transport is exact for every event. -/
theorem flat_event_probability (ends : E → V × V) (d : E → ℕ)
    (S : Set ((v : V) → LocalIndex ends d v → Bool → ℝ)) :
    (productGaussian (ScalarIndex (LocalIndex ends d))).real {y | unflattenTensor y ∈ S} =
      (tensorEnsemble (LocalIndex ends d)).real S := by
  have H := (tensorCoordinates (J := LocalIndex ends d)).symm.map_apply
    (μ := productGaussian (ScalarIndex (LocalIndex ends d))) S
  have HM : Measure.map (tensorCoordinates (J := LocalIndex ends d)).symm
      (productGaussian (ScalarIndex (LocalIndex ends d))) = tensorEnsemble (LocalIndex ends d) :=
    unflattenTensor_measurePreserving.map_eq
  rw [HM] at H
  exact (congrArg ENNReal.toReal H).symm

/-- The actual cut gap supplies absolute comparison convergence on the
same scalar Gaussian space as the effective cut factor. -/
theorem scaledRaw_comparison_probability_zero (ends : E → V × V)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region) (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop) (hχone : ∀ i, 1 ≤ χ i)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {y |
      ε < frobeniusNorm (scaledRaw (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region (unflattenTensor y) -
        scaledCoefficient (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) base region (unflattenTensor y))}) l (𝓝 0) := by
  have H := scaledDifference_probability_tendsto_zero ends boundary base hb region hretain w g (g / 4)
    (by linarith) hgap l χ hχ hχone d hd
  intro ε hε
  have hsmall : ∀ᶠ i in l, χ i ^ (-(g / 4)) < ε :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < g / 4)).comp hχ).eventually (eventually_lt_nhds hε)
  simp_rw [scaledRaw_sub_eq_scaledDifference]
  have Hfixed : Tendsto (fun i => (tensorEnsemble (LocalIndex ends (d i))).real {x |
      ε < frobeniusNorm (scaledDifference (χ i) (Triway.cutCost ends w base) ends (d i) boundary base region x)}) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ H
    filter_upwards [hsmall] with i hi
    exact measureReal_mono (fun _ hx => hi.trans hx) (measure_ne_top _ _)
  apply Hfixed.congr'
  filter_upwards [] with i
  exact (flat_event_probability ends (d i) {x |
    ε < frobeniusNorm (scaledDifference (χ i) (Triway.cutCost ends w base) ends (d i) boundary base region x)}).symm

#print axioms scaledCoefficient_flat_measurable
#print axioms scaledCoefficient_ae_ne_zero
#print axioms scaledCoefficient_flat_ae_ne_zero
#print axioms linearPurification_eq_scaledRaw
#print axioms scaledRaw_sub_eq_scaledDifference
#print axioms flat_event_probability
#print axioms scaledRaw_comparison_probability_zero
end
end ReflectedEntropy.CenteredNetworkComparisonNormalization
