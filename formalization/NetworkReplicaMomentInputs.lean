import NetworkReplicaRawPolynomial
import ReplicaEntropyScales

/-! # Actual Gaussian-coordinate inputs for the final entropy assembly

The centered dual moment and the Taylor correlation are transferred to the
same concrete polynomial matrices and flat real Gaussian coordinates used
by the analytic entropy theorem. No desired moment or mean bound is assumed.
-/
namespace ReflectedEntropy.NetworkReplicaMomentInputs
noncomputable section
open MeasureTheory Equiv Matrix Filter GaussianStein GaussianMoments NetworkPolynomial NetworkPolynomialParts
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  CenteredNetworkPhysicalRank CenteredNetworkGraphRank NetworkBoundaryReindex
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  CenteredNetworkNormalization CenteredNetworkDualMoment NetworkReplicaPairing
  NetworkReplicaPhysicalCorrelation NetworkReplicaTaylorCorrelation NetworkReplicaRawPolynomial
  SingularValueMoments RealIndexDual
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The concrete normalized dual polynomial obeys the actual q moment bound
on the exact flat Gaussian sample space of the entropy assembly. -/
theorem coefficientPolynomial_dual_bound (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (boundary : V → Option Bool) (U side : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hc : TerminalCompatibility (bulk boundary) U side region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (χ q : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (hq₁ : 1 < q) (hq₂ : q ≤ 2) :
    (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
      singularMoment ((coefficientPolynomial ends d (bulk boundary) U region).map (fun p => evalReal p y)) q
        ∂productGaussian (ScalarIndex (LocalIndex ends d))) ≤
      χ ^ (-replicaCost (q / 2) (Triway.cutCost ends w U) (∑ e ∈ seam ends U side, w e)) := by
  have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends d)) _ _ from
    flattenTensor_measurePreserving).integral_comp'
      (fun y => singularMoment ((coefficientPolynomial ends d (bulk boundary) U region).map
        (fun p => evalReal p y)) q)
  have H' : (∫ x, singularMoment (normalizedCoefficient ends d (bulk boundary) U region x) q
      ∂tensorEnsemble (LocalIndex ends d)) =
      (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
        singularMoment ((coefficientPolynomial ends d (bulk boundary) U region).map
          (fun p => evalReal p y)) q ∂productGaussian (ScalarIndex (LocalIndex ends d))) := by
    simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, eval_coefficientPolynomial] using H
  rw [← H']
  exact expected_normalizedCoefficient_dual_bound ends d hd boundary U side hU region hc hretain
    w χ q hχ hflat hq₁ hq₂

/-- Exact scalar mean of the common polynomial matrix pairing. -/
theorem common_polynomial_pairing_mean {K : Type*} [Fintype K] (a : ℝ) (D : ℕ)
    (χ C₀ : ℝ) (hχ : 0 < χ) (hcard : (Fintype.card K : ℝ) = χ ^ C₀)
    (ends : E → V × V) (d : E → ℕ) (bulk U : V → Bool)
    (region : Terminal bulk → Triway.Region) :
    (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
      (Matrix.trace (((PolynomialGramPurification.approximation (K := K) a D
        (effectiveGramPolynomial χ C₀ ends d bulk region)).map (fun p => evalReal p y)) *
          ((coefficientPolynomial ends d bulk U region).map (fun p => evalReal p y))ᴴ)).re
            ∂productGaussian (ScalarIndex (LocalIndex ends d))) =
      (∫ x, (pairing (physicalPolynomial (PurificationTaylor.scalarPolynomial a D) χ C₀ ends d bulk region x)
        (normalizedCoefficient ends d bulk U region x)).re ∂tensorEnsemble (LocalIndex ends d)) := by
  have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends d)) _ _ from
    flattenTensor_measurePreserving).integral_comp'
      (fun y => (Matrix.trace (((PolynomialGramPurification.approximation (K := K) a D
        (effectiveGramPolynomial χ C₀ ends d bulk region)).map (fun p => evalReal p y)) *
          ((coefficientPolynomial ends d bulk U region).map (fun p => evalReal p y))ᴴ)).re)
  refine H.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  change (Matrix.trace (((PolynomialGramPurification.approximation (K := K) a D
    (effectiveGramPolynomial χ C₀ ends d bulk region)).map (fun p => evalReal p (flattenTensor x))) *
      ((coefficientPolynomial ends d bulk U region).map (fun p => evalReal p (flattenTensor x)))ᴴ)).re = _
  rw [eval_common_approximation a D χ C₀ hχ hcard, eval_coefficientPolynomial, ← pairing_eq_trace]

/-- The final qη scale for the genuine unscaled centered dual polynomial. -/
theorem coefficientPolynomial_conjugate_bound (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (boundary : V → Option Bool) (U side : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hc : TerminalCompatibility (bulk boundary) U side region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (χ n : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (hn : 1 < n) :
    (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
      singularMoment ((coefficientPolynomial ends d (bulk boundary) U region).map (fun p => evalReal p y))
        (conjugateExponent (2 * n)) ∂productGaussian (ScalarIndex (LocalIndex ends d))) ≤
      χ ^ (conjugateExponent (2 * n) * dualExponent (2 * n) (Triway.cutCost ends w U)
        (∑ e ∈ seam ends U side, w e)) := by
  rw [ReplicaEntropyScales.unscaled_witness_dual_exponent (2 * n) _ _ (by linarith)]
  exact coefficientPolynomial_dual_bound ends d hd boundary U side hU region hc hretain w χ _ hχ hflat
    (conjugate_gt_one _ (by linarith)) (ReplicaEntropyScales.conjugate_le_two _ (by linarith))

/-- The actual flat-coordinate scalar mean lower bound for the same common
Taylor matrix and the same unscaled dual polynomial used by the entropy
assembly. Its constant is explicitly one half. -/
theorem common_polynomial_pairing_mean_lower (a₀ : ℝ) (D : ℕ)
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base a n)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    {I : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i)
    (hcard : ∀ i, (Fintype.card (K i) : ℝ) = χ i ^ Triway.cutCost ends w base) :
    ∀ᶠ i in l, (1 / 2 : ℝ) * χ i ^ (-(Triway.cutCost ends w U - Triway.cutCost ends w base / 2)) ≤
      |∫ y : ScalarIndex (LocalIndex ends (d i)) → ℝ,
        (Matrix.trace (((PolynomialGramPurification.approximation (K := K i) a₀ D
          (effectiveGramPolynomial (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region)).map
            (fun p => evalReal p y)) * ((coefficientPolynomial ends (d i) (bulk boundary) U region).map
              (fun p => evalReal p y))ᴴ)).re ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))| := by
  have H := physicalPolynomial_pairing_mean_lower (PurificationTaylor.scalarPolynomial a₀ D)
    (PurificationTaylor.scalarPolynomial_zero a₀ D) (PurificationTaylor.scalarPolynomial_one a₀ D)
    ends w boundary internalBoundary U base a n hgeo region hretain l χ hχ d hd hχpos
  filter_upwards [H] with i hi
  rw [common_polynomial_pairing_mean a₀ D (χ i) (Triway.cutCost ends w base) (hχpos i) (hcard i)]
  exact hi

#print axioms coefficientPolynomial_dual_bound
#print axioms common_polynomial_pairing_mean
#print axioms coefficientPolynomial_conjugate_bound
#print axioms common_polynomial_pairing_mean_lower
end
end ReflectedEntropy.NetworkReplicaMomentInputs
