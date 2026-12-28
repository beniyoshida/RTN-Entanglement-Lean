import NetworkReplicaMomentInputs
import GaussianEffectivePurificationEntropy

/-! # Specialized graph-polynomial entropy assembly

Actual centered-network rank, Gaussian second moment, scalar correlation,
polynomial construction, bounded degree and scalar anti-concentration have
been discharged. The remaining geometric-network interfaces are the actual
effective-Gram identity, its measurable factor and flat tail, the boundary
dimension bound, and the actual primary moment upper bound.
-/
namespace ReflectedEntropy.NetworkReplicaEntropyAssembly
noncomputable section
open MeasureTheory Equiv Matrix Filter GaussianStein GaussianMoments NetworkPolynomial NetworkPolynomialParts
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  CenteredNetworkPhysicalRank CenteredNetworkGraphRank NetworkBoundaryReindex
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  CenteredNetworkNormalization CenteredNetworkDualMoment NetworkReplicaPairing
  NetworkReplicaPhysicalCorrelation NetworkReplicaTaylorCorrelation NetworkReplicaRawPolynomial
  NetworkReplicaMomentInputs SingularValueMoments RealIndexDual PurificationFamilyApprox
open scoped BigOperators Topology Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Actual graph entropy from its effective cut factor and primary upper
moment, with the actual dual q estimate and mean correlation proved rather
than assumed. This is an integration theorem, not a claim that the two
remaining geometric estimates have been established by this module. -/
theorem actual_network_entropy_probability_and_mean
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base side : V → Bool)
    (internalCost : (V → Bool) → ℝ) (n : ℝ) (hn : 1 < n)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base internalCost n)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hc : TerminalCompatibility (bulk boundary) U side region)
    (hretain : retainRegion region = retain boundary)
    {I : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop) (hχone : ∀ i, 1 < χ i)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hcard : ∀ i, (Fintype.card (K i) : ℝ) = χ i ^ Triway.cutCost ends w base)
    (t : (i : I) → (ScalarIndex (LocalIndex ends (d i)) → ℝ) →
      Matrix (AIndex region (fun v => LocalIndex ends (d i) v.val) ×
        BIndex region (fun v => LocalIndex ends (d i) v.val)) (K i) ℂ)
    (ht : ∀ i, Measurable (t i))
    (hGram : ∀ i x, (t i x) * (t i x)ᴴ =
      ((χ i ^ Triway.cutCost ends w base : ℝ) : ℂ) •
        normalizedRaw ends (d i) (bulk boundary) region (unflattenTensor x))
    (a : ℝ) (ha : 0 < a) (D : ℕ) (α dimPower KX : ℝ) (hα : 0 < α)
    (horder : (Triway.cutCost ends w U - Triway.cutCost ends w base / 2) +
      dualExponent (2 * n) (Triway.cutCost ends w U) (∑ e ∈ seam ends U side, w e) < α * (D + 1))
    (hdimPower : 0 ≤ dimPower)
    (hdim : ∀ i, (Fintype.card (ARow ends (d i) (bulk boundary) region) : ℝ) ≤ χ i ^ dimPower)
    (hflat : Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {x |
      χ i ^ (-α) < ‖(t i x)ᴴ * t i x - 1‖}) l (𝓝 0))
    (hupper : ∀ᶠ i in l,
      (∫ x, singularMoment (physicalPolynomial (PurificationTaylor.scalarPolynomial a D) (χ i)
        (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x) (2 * n)
          ∂tensorEnsemble (LocalIndex ends (d i))) ≤
      KX * χ i ^ (-replicaCost n (Triway.cutCost ends w U - Triway.cutCost ends w base)
        (∑ e ∈ seam ends U side, w e))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {x |
      ε < |DensityEntropy.renyi (realignedPower (I := I) (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val)) (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) a i (t i x)) n / Real.log (χ i) -
        replicaCost n (Triway.cutCost ends w U - Triway.cutCost ends w base)
          (∑ e ∈ seam ends U side, w e) / (n - 1)|}) l (𝓝 0)) ∧
    Tendsto (fun i => ∫ x : ScalarIndex (LocalIndex ends (d i)) → ℝ,
      |DensityEntropy.renyi (realignedPower (I := I) (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val)) (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) a i (t i x)) n / Real.log (χ i) -
        replicaCost n (Triway.cutCost ends w U - Triway.cutCost ends w base)
          (∑ e ∈ seam ends U side, w e) / (n - 1)|
            ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) l (𝓝 0) := by
  have hχpos : ∀ i, 0 < χ i := fun i => zero_lt_one.trans (hχone i)
  have hdimpos : ∀ i e, 0 < d i e := by
    intro i e
    have H : (0 : ℝ) < d i e := by rw [hd]; exact Real.rpow_pos_of_pos (hχpos i) _
    exact_mod_cast H
  letI (i : I) : Nonempty (K i) := Fintype.card_pos_iff.mp (by
    have H : (0 : ℝ) < Fintype.card (K i) := by rw [hcard]; exact Real.rpow_pos_of_pos (hχpos i) _
    exact_mod_cast H)
  let M := fun i => PolynomialGramPurification.approximation (K := K i) a D
    (effectiveGramPolynomial (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region)
  let N := fun i => coefficientPolynomial ends (d i) (bulk boundary) U region
  have hM : ∀ i r s, (M i r s).totalDegree ≤ (D + 1) * (2 * Fintype.card V) :=
    fun i r s => common_approximation_totalDegree a D (χ i) (Triway.cutCost ends w base)
      ends (d i) (bulk boundary) region r s
  have hN : ∀ i r s, (N i r s).totalDegree ≤ 2 * Fintype.card V :=
    fun i r s => coefficientPolynomial_totalDegree ends (d i) (bulk boundary) U region r s
  have heval : ∀ i x, (M i).map (fun p => evalReal p x) = realignedPolynomial (I := I) (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val)) (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) a D i (t i x) := by
    intro i x
    have HR : (effectiveGramPolynomial (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region).map
        (fun p => evalReal p x) = (t i x) * (t i x)ᴴ :=
      (eval_effectiveGramPolynomial (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region
        (unflattenTensor x)).trans (hGram i x).symm
    exact PolynomialGramPurification.eval_approximation a D _ (t i x) x HR
  have hupperM : ∀ᶠ i in l,
      (∫ x : ScalarIndex (LocalIndex ends (d i)) → ℝ,
        singularMoment ((M i).map (fun p => evalReal p x)) (2 * n)
          ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) ≤
      KX * χ i ^ (-(2 * n) * ((Triway.cutCost ends w U - Triway.cutCost ends w base / 2) +
        dualExponent (2 * n) (Triway.cutCost ends w U) (∑ e ∈ seam ends U side, w e))) := by
    filter_upwards [hupper] with i hi
    have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends (d i))) _ _ from
      flattenTensor_measurePreserving).integral_comp'
        (fun x => singularMoment ((M i).map (fun p => evalReal p x)) (2 * n))
    have H' : (∫ x, singularMoment (physicalPolynomial (PurificationTaylor.scalarPolynomial a D) (χ i)
        (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x) (2 * n)
          ∂tensorEnsemble (LocalIndex ends (d i))) =
        (∫ x : ScalarIndex (LocalIndex ends (d i)) → ℝ,
          singularMoment ((M i).map (fun p => evalReal p x)) (2 * n)
            ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) := by
      simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, M,
        eval_common_approximation a D (χ i) (Triway.cutCost ends w base) (hχpos i) (hcard i)] using H
    rw [← H']
    have Hscale := ReplicaEntropyScales.unscaled_witness_primal_exponent n
      (Triway.cutCost ends w base) (Triway.cutCost ends w U) (∑ e ∈ seam ends U side, w e) hn
    simpa only [neg_mul, Hscale] using hi
  have hupperN : ∀ᶠ i in l,
      (∫ x : ScalarIndex (LocalIndex ends (d i)) → ℝ,
        singularMoment ((N i).map (fun p => evalReal p x)) (conjugateExponent (2 * n))
          ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) ≤
      1 * χ i ^ (conjugateExponent (2 * n) * dualExponent (2 * n) (Triway.cutCost ends w U)
        (∑ e ∈ seam ends U side, w e)) := by
    exact Filter.Eventually.of_forall (fun i => by
      simpa only [N, one_mul] using coefficientPolynomial_conjugate_bound ends (d i) (hdimpos i) boundary U side
        hU region hc hretain w (χ i) n (hχpos i) (hd i) hn)
  have hmean := common_polynomial_pairing_mean_lower a D ends w boundary internalBoundary U base internalCost n hgeo
    region hretain l χ hχ d hd hχpos hcard
  have H := GaussianEffectivePurificationEntropy.actual_entropy_probability_and_mean (I := I) (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val)) (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) (J := fun i => LocalIndex ends (d i)) l χ t ht M N
    ((D + 1) * (2 * Fintype.card V)) (2 * Fintype.card V) hM hN a ha D α
    (Triway.cutCost ends w U - Triway.cutCost ends w base / 2)
    (dualExponent (2 * n) (Triway.cutCost ends w U) (∑ e ∈ seam ends U side, w e))
    n (conjugateExponent (2 * n)) (1 / 2) KX 1 dimPower heval hα hn
    (conjugate_gt_one _ (by linarith)) (ReplicaEntropyScales.holder_conjugate _ (by linarith))
    horder (by norm_num) hdimPower hχone hχ hdim hflat hupperM hupperN hmean
  simpa only [ReplicaEntropyScales.unscaled_witness_primal_exponent n _ _ _ hn] using H

#print axioms actual_network_entropy_probability_and_mean
end
end ReflectedEntropy.NetworkReplicaEntropyAssembly
