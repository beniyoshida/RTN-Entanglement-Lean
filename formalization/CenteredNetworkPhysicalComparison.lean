import CenteredNetworkComparison
import NetworkReplicaPhysicalCorrelation
import MomentTail

/-! # Actual physical comparison and its probability tail

The retained-boundary comparison is transported through the genuine A/B
regrouping and realignment. Its support-rank scaling has mean square
O(χ^-g), and therefore Frobenius error O_P(χ^-α) for every 2α<g.
-/
namespace ReflectedEntropy.CenteredNetworkPhysicalComparison
noncomputable section
open MeasureTheory Equiv Matrix Filter GaussianStein GaussianMoments
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  NetworkBoundaryReindex CenteredNetworkNormalization CenteredNetworkDualMoment
  NetworkReplicaPhysicalCorrelation CenteredNetworkComparison ReflectedState
  SchattenInequalities MomentTail
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def physicalDifference (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  Realignment.realign (normalizedRaw ends d (bulk boundary) region x) -
    normalizedCoefficient ends d (bulk boundary) base region x

theorem physicalDifference_frobeniusSq (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    frobeniusSq (physicalDifference ends d boundary base region x) =
      frobeniusSq (normalizedRawDensity ends d boundary x - normalizedDensity ends d boundary base x) := by
  unfold physicalDifference normalizedRaw normalizedCoefficient
  change frobeniusSq (Realignment.realign
    (((bondDimension d)⁻¹ : ℂ) • rawPhysical ends d (bulk boundary) region x -
      ((bondDimension d)⁻¹ : ℂ) • CenteredNetworkPhysicalRank.physicalComponent ends d (bulk boundary) base region x)) = _
  rw [frobeniusSq_realign, rawPhysical_eq_submatrix, physicalComponent_eq_submatrix]
  change frobeniusSq
    ((((bondDimension d)⁻¹ : ℂ) • rawDensity ends d (bulk boundary) (retainRegion region) x -
       ((bondDimension d)⁻¹ : ℂ) • componentDensity ends d (bulk boundary) base (retainRegion region) x).submatrix
      (retainedEquiv region (fun t => LocalIndex ends d t.val))
      (retainedEquiv region (fun t => LocalIndex ends d t.val))) = _
  rw [frobeniusSq_submatrix, hretain]
  rfl

theorem physicalDifference_frobenius_integrable (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary) :
    Integrable (fun x => frobeniusSq (physicalDifference ends d boundary base region x))
      (tensorEnsemble (LocalIndex ends d)) := by
  simp_rw [physicalDifference_frobeniusSq ends d boundary base region hretain]
  exact comparison_frobenius_integrable ends d boundary base

def scaledDifference (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((χ ^ (C₀ / 2) : ℝ) : ℂ) • physicalDifference ends d boundary base region x

theorem scaledDifference_frobeniusSq (χ C₀ : ℝ) (hχ : 0 < χ)
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool) (base : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    frobeniusSq (scaledDifference χ C₀ ends d boundary base region x) =
      χ ^ C₀ * frobeniusSq (normalizedRawDensity ends d boundary x - normalizedDensity ends d boundary base x) := by
  rw [scaledDifference, frobeniusSq_smul, Complex.normSq_ofReal,
    ← Real.rpow_add hχ, physicalDifference_frobeniusSq ends d boundary base region hretain]
  congr 2
  ring

theorem scaledDifference_frobenius_integrable (χ C₀ : ℝ) (hχ : 0 < χ)
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool) (base : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary) :
    Integrable (fun x => frobeniusSq (scaledDifference χ C₀ ends d boundary base region x))
      (tensorEnsemble (LocalIndex ends d)) := by
  simp_rw [scaledDifference_frobeniusSq χ C₀ hχ ends d boundary base region hretain]
  exact (comparison_frobenius_integrable ends d boundary base).const_mul _

theorem scaledDifference_mean_bound (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (g χ : ℝ) (hχ : 1 ≤ χ) (hχpos : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U) :
    (∫ x, frobeniusSq (scaledDifference χ (Triway.cutCost ends w base) ends d boundary base region x)
      ∂tensorEnsemble (LocalIndex ends d)) ≤
      (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) ^ 2 * χ ^ (-g) := by
  simp_rw [scaledDifference_frobeniusSq χ (Triway.cutCost ends w base) hχpos ends d boundary base region hretain]
  rw [integral_const_mul]
  exact scaled_comparison_mean_bound ends d boundary base hb w g χ hχ hχpos hd hgap

/-- Actual Frobenius probability tail from the graph gap. -/
theorem scaledDifference_probability_bound (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (g χ α : ℝ) (hχ : 1 ≤ χ) (hχpos : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U) :
    (tensorEnsemble (LocalIndex ends d)).real {x | χ ^ (-α) <
      frobeniusNorm (scaledDifference χ (Triway.cutCost ends w base) ends d boundary base region x)} ≤
      (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) ^ 2 *
        χ ^ (-(g - 2 * α)) := by
  have hint : Integrable (fun x => frobeniusNorm
      (scaledDifference χ (Triway.cutCost ends w base) ends d boundary base region x) ^ 2)
        (tensorEnsemble (LocalIndex ends d)) := by
    simpa only [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _)] using
      scaledDifference_frobenius_integrable χ (Triway.cutCost ends w base) hχpos ends d boundary base region hretain
  have hbound : (∫ x, frobeniusNorm
      (scaledDifference χ (Triway.cutCost ends w base) ends d boundary base region x) ^ 2
        ∂tensorEnsemble (LocalIndex ends d)) ≤
      (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) ^ 2 * χ ^ (-g) := by
    simpa only [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _)] using
      scaledDifference_mean_bound ends d boundary base hb region hretain w g χ hχ hχpos hd hgap
  have H := measure_gt_le_bound_div (tensorEnsemble (LocalIndex ends d))
    (fun x => frobeniusNorm (scaledDifference χ (Triway.cutCost ends w base) ends d boundary base region x))
    2 (χ ^ (-α)) _ (fun _ => frobeniusNorm_nonneg _) hint (Real.rpow_pos_of_pos hχpos _) hbound
  apply H.trans_eq
  rw [← Real.rpow_mul_natCast hχpos.le, mul_div_assoc, ← Real.rpow_sub hχpos]
  congr 1
  congr 1
  norm_num
  ring

/-- Genuine comparison probability convergence across varying network
dimensions; only the fixed positive graph gap and 2α<g are used. -/
theorem scaledDifference_probability_tendsto_zero (ends : E → V × V)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (g α : ℝ) (hα : 2 * α < g)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (hχone : ∀ i, 1 ≤ χ i) (d : I → E → ℕ)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e) :
    Tendsto (fun i => (tensorEnsemble (LocalIndex ends (d i))).real {x | χ i ^ (-α) <
      frobeniusNorm (scaledDifference (χ i) (Triway.cutCost ends w base) ends (d i) boundary base region x)}) l (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun i => scaledDifference_probability_bound ends (d i) boundary base hb region hretain w g (χ i) α
      (hχone i) (lt_of_lt_of_le zero_lt_one (hχone i)) (hd i) hgap)
  simpa only [mul_zero] using
    (((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp hχ).const_mul
      ((((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) ^ 2))

#print axioms physicalDifference_frobeniusSq
#print axioms physicalDifference_frobenius_integrable
#print axioms scaledDifference_frobeniusSq
#print axioms scaledDifference_frobenius_integrable
#print axioms scaledDifference_mean_bound
#print axioms scaledDifference_probability_bound
#print axioms scaledDifference_probability_tendsto_zero
end
end ReflectedEntropy.CenteredNetworkPhysicalComparison
