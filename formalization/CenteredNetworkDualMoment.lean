import NetworkBoundaryReindex
import CenteredNetworkNormalization
import NetworkPolynomialRectangular
import SchattenEnsembleInterpolation

/-! # Actual normalized centered physical dual moments

The pointwise internal-cut rank and the exact Gaussian second moment are
proved for the actual contraction. Polynomial coordinates discharge all
measurability and integrability requirements in the real-order moment bound.
-/
namespace ReflectedEntropy.CenteredNetworkDualMoment
noncomputable section
open MeasureTheory Equiv Matrix MvPolynomial TensorContractions TensorNetworkWick NetworkReplicaGraph
  ThreeBoundarySewing CenteredNetworkPhysicalRank CenteredNetworkGraphRank NetworkBoundaryReindex
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  CenteredNetworkNormalization NetworkComponentPolynomial NetworkPolynomial NetworkPolynomialParts
  NetworkPolynomialRectangular ReflectedState SingularValueMoments SchattenEnsembleInterpolation
  GaussianStein GaussianMoments
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Actual normalized coefficient matrix of the centered physical component. -/
def normalizedCoefficient (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((bondDimension d)⁻¹ : ℂ) • Realignment.realign (physicalComponent ends d bulk U region x)

/-- The actual normalized and realigned component, with polynomial entries. -/
def coefficientPolynomial (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region) :
    Matrix (ARow ends d bulk region) (BCol ends d bulk region) (Poly (LocalIndex ends d)) :=
  fun a b => C ((bondDimension d)⁻¹ : ℂ) *
    componentMatrixPolynomial ends d bulk U (retainRegion region)
      (retainedEquiv region (fun t => LocalIndex ends d t.val) (a.1, b.1))
      (retainedEquiv region (fun t => LocalIndex ends d t.val) (a.2, b.2))

theorem eval_coefficientPolynomial (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (coefficientPolynomial ends d bulk U region).map (fun p => evalReal p (flattenTensor x)) =
      normalizedCoefficient ends d bulk U region x := by
  ext a b
  unfold coefficientPolynomial normalizedCoefficient
  rw [physicalComponent_eq_submatrix]
  change evalReal (C ((bondDimension d)⁻¹ : ℂ) * _) (flattenTensor x) = _
  simp only [evalReal, map_mul, eval_C]
  change _ * evalReal _ (flattenTensor x) = _
  rw [eval_componentMatrixPolynomial]
  rfl

theorem coefficientPolynomial_totalDegree (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region) (a b) :
    (coefficientPolynomial ends d bulk U region a b).totalDegree ≤ 2 * Fintype.card V := by
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  exact componentMatrixPolynomial_totalDegree ends d bulk U (retainRegion region) _ _

/-- Scalar normalization retains the actual paired-seam factorization. -/
theorem normalizedCoefficient_rank (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk U side : V → Bool) (region : Terminal bulk → Triway.Region)
    (hc : TerminalCompatibility bulk U side region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (normalizedCoefficient ends d bulk U region x).rank ≤ ∏ e ∈ seam ends U side, d e ^ 2 := by
  unfold normalizedCoefficient
  rw [realign_physicalComponent_eq_amputated ends d bulk U side region hc x,
    amputatedMatrix_eq_mul ends d hd U side, ← Matrix.smul_mul,
    ← seamIndex_card ends d U side]
  exact NetworkRankFactorization.rank_factorization_le _ _

theorem normalizedCoefficient_rank_flat (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk U side : V → Bool) (region : Terminal bulk → Triway.Region)
    (hc : TerminalCompatibility bulk U side region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e) :
    ((normalizedCoefficient ends d bulk U region x).rank : ℝ) ≤
      χ ^ (2 * ∑ e ∈ seam ends U side, w e) := by
  rw [← NetworkRankFactorization.pairedSeam_card_flat (seam ends U side) d w χ hχ hflat,
    NetworkRankFactorization.pairedSeam_card]
  exact_mod_cast normalizedCoefficient_rank ends d hd bulk U side region hc x

/-- The physical boundary regrouping preserves the exact normalized second
moment, assuming only the actual A/B/C terminal classification. -/
theorem normalizedCoefficient_frobeniusSq (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    frobeniusSq (normalizedCoefficient ends d (bulk boundary) U region x) =
      frobeniusSq (normalizedDensity ends d boundary U x) := by
  unfold normalizedCoefficient normalizedDensity
  rw [frobeniusSq_smul, frobeniusSq_smul, realigned_physical_frobeniusSq, hretain]

theorem expected_normalizedCoefficient_frobeniusSq (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, frobeniusSq (normalizedCoefficient ends d (bulk boundary) U region x)
      ∂tensorEnsemble (LocalIndex ends d)) = χ ^ (-Triway.cutCost ends w U) := by
  simp_rw [normalizedCoefficient_frobeniusSq ends d boundary U region hretain]
  exact expected_normalized_frobeniusSq ends d boundary U hU w χ hχ hflat

/-- The actual normalized physical dual bound for every q in (1,2]. The
rank, Gaussian second moment, and polynomial integrability are all discharged. -/
theorem expected_normalizedCoefficient_dual_bound (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (boundary : V → Option Bool) (U side : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hc : TerminalCompatibility (bulk boundary) U side region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (χ q : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (hq₁ : 1 < q) (hq₂ : q ≤ 2) :
    (∫ x, singularMoment (normalizedCoefficient ends d (bulk boundary) U region x) q
      ∂tensorEnsemble (LocalIndex ends d)) ≤
      χ ^ (-replicaCost (q / 2) (Triway.cutCost ends w U) (∑ e ∈ seam ends U side, w e)) := by
  let P := coefficientPolynomial ends d (bulk boundary) U region
  have heval : ∀ y : ScalarIndex (LocalIndex ends d) → ℝ,
      P.map (fun p => evalReal p y) =
        normalizedCoefficient ends d (bulk boundary) U region (unflattenTensor y) :=
    fun y => eval_coefficientPolynomial ends d (bulk boundary) U region (unflattenTensor y)
  have hrank : ∀ y : ScalarIndex (LocalIndex ends d) → ℝ,
      ((P.map (fun p => evalReal p y)).rank : ℝ) ≤ 1 * χ ^ (2 * ∑ e ∈ seam ends U side, w e) := by
    intro y
    rw [heval, one_mul]
    exact normalizedCoefficient_rank_flat ends d hd (bulk boundary) U side region hc _ w χ hχ hflat
  have hf : (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
      frobeniusSq (P.map (fun p => evalReal p y)) ∂productGaussian (ScalarIndex (LocalIndex ends d))) =
      χ ^ (-Triway.cutCost ends w U) := by
    have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends d)) _ _ from
      flattenTensor_measurePreserving).integral_comp'
        (fun y => frobeniusSq (P.map (fun p => evalReal p y)))
    have H' : (∫ x, frobeniusSq (normalizedCoefficient ends d (bulk boundary) U region x)
        ∂tensorEnsemble (LocalIndex ends d)) =
        (∫ y : ScalarIndex (LocalIndex ends d) → ℝ, frobeniusSq (P.map (fun p => evalReal p y))
          ∂productGaussian (ScalarIndex (LocalIndex ends d))) := by
      simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        eval_coefficientPolynomial, P] using H
    exact H'.symm.trans (expected_normalizedCoefficient_frobeniusSq ends d boundary U hU region hretain w χ hχ hflat)
  have H := polynomial_expected_dual_bound P q χ 1 1 (Triway.cutCost ends w U)
    (∑ e ∈ seam ends U side, w e) hq₁ hq₂ hχ (by norm_num) (by norm_num) hrank (by simpa only [one_mul] using hf.le)
  simp only [Real.one_rpow, one_mul] at H
  have Hcoord := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends d)) _ _ from
    flattenTensor_measurePreserving).integral_comp'
      (fun y => singularMoment (P.map (fun p => evalReal p y)) q)
  have Hcoord' : (∫ x, singularMoment (normalizedCoefficient ends d (bulk boundary) U region x) q
      ∂tensorEnsemble (LocalIndex ends d)) =
      (∫ y : ScalarIndex (LocalIndex ends d) → ℝ, singularMoment (P.map (fun p => evalReal p y)) q
        ∂productGaussian (ScalarIndex (LocalIndex ends d))) := by
    simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      eval_coefficientPolynomial, P] using Hcoord
  exact Hcoord'.trans_le H

#print axioms eval_coefficientPolynomial
#print axioms coefficientPolynomial_totalDegree
#print axioms normalizedCoefficient_rank
#print axioms normalizedCoefficient_rank_flat
#print axioms normalizedCoefficient_frobeniusSq
#print axioms expected_normalizedCoefficient_frobeniusSq
#print axioms expected_normalizedCoefficient_dual_bound
end
end ReflectedEntropy.CenteredNetworkDualMoment
