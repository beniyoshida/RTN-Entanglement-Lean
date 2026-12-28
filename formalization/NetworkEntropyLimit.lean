import NetworkEffectiveEntropy
import NetworkReplicaEntropyAssembly
import NetworkTerminalGeometry
import NetworkFiniteOptimization

/-! # Physical Gaussian and canonical Haar entropy limit assembly -/
namespace ReflectedEntropy.NetworkEntropyLimit
noncomputable section
open Matrix MeasureTheory Filter TensorContractions TensorNetworkWick NetworkReplicaGraph
  GaussianStein GaussianMoments NetworkPolynomial NetworkReplicaPhysicalCorrelation
  NetworkReplicaTaylorCorrelation NetworkReplicaDualEnsemble NetworkReplicaDualLimit
  NetworkComponentGeometry NetworkTerminalGeometry NetworkReplicaDimensions
  NetworkBoundaryReindex ThreeBoundarySewing GraphBoundarySewing
  CenteredNetworkPhysicalRank CenteredNetworkGraphRank CutGramEffectiveNetwork
  CutGramGroupedEffective CutGramPhysicalEffective CutGramFlatness
  NetworkHaarEntropy NetworkEffectiveEntropy PurificationFamilyApprox SingularValueMoments
open scoped BigOperators Topology Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

def ProbabilityAndMeanLimit {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : I) → Measure (Ω i)) (l : Filter I) (χ : I → ℝ)
    (f : (i : I) → Ω i → ℝ) (L : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
    ε < |f i x / Real.log (χ i) - L|}) l (𝓝 0)) ∧
  Tendsto (fun i => ∫ x, |f i x / Real.log (χ i) - L| ∂μ i) l (𝓝 0)

variable {V E I : Type*} [Fintype V] [Fintype E]

/-- All specialized inputs except the primary Taylor upper bound are
discharged here, including the physical normalization and the actual Haar
model with only bulk tensors. The next theorem supplies that last bound. -/
theorem physical_limits_of_primary
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (chosen base : V → Bool) (a : (V → Bool) → ℝ)
    (m n : ℝ) (hm : 0 < m) (hn : 1 < n)
    (hgeo : DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C)
      (internalBoundary A B) chosen base a n)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    [∀ i v, Nonempty (LocalIndex ends (d i) v)]
    (hprimary : ∀ D : ℕ, ∃ KX : ℝ, ∀ᶠ i in l,
      (∫ x, singularMoment (physicalPolynomial (PurificationTaylor.scalarPolynomial (m / 2) D)
        (χ i) (Triway.cutCost ends w base) ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) x) (2 * n)
          ∂tensorEnsemble (LocalIndex ends (d i))) ≤
        KX * χ i ^ (-replicaCost n (Triway.cutCost ends w chosen - Triway.cutCost ends w base)
          (a chosen))) :
    ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      (replicaCost n (Triway.cutCost ends w chosen - Triway.cutCost ends w base) (a chosen) / (n - 1)) ∧
    ProbabilityAndMeanLimit (fun i => GaussianHaarTensor.tensorHaar
      (fun v : Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      (replicaCost n (Triway.cutCost ends w chosen - Triway.cutCost ends w base) (a chosen) / (n - 1)) := by
  let active := bulk (outerBoundary A B C)
  let region := terminalRegion active A B
  letI (i : I) : Fintype (HalfInput ends (d i) active base) := Fintype.ofFinite _
  letI (i : I) : Fintype (HalfInput ends (d i) active (CutGramComplement.complement base)) := Fintype.ofFinite _
  letI (i : I) : DecidableEq (HalfInput ends (d i) active base) := Classical.decEq _
  letI (i : I) : DecidableEq (HalfInput ends (d i) active (CutGramComplement.complement base)) := Classical.decEq _
  letI (i : I) : Fintype (HalfOutput ends (d i) active base) := Fintype.ofFinite _
  letI (i : I) : Fintype (HalfOutput ends (d i) active (CutGramComplement.complement base)) := Fintype.ofFinite _
  have hr : retainRegion region = retain (outerBoundary A B C) := retain_terminalRegion A B C
  have hs : ∀ t : Terminal active, base t.val = retainRegion region t :=
    retained_terminal_match (outerBoundary A B C) base hgeo.base_feasible region hr
  let K := fun i => HalfInput ends (d i) active base
  let T := fun i => groupedFactor ends (d i) active base region hs
  have hχpos : ∀ i, 0 < χ i := fun i => zero_lt_one.trans (hχone i)
  have hcard : ∀ i, (Fintype.card (K i) : ℝ) = χ i ^ Triway.cutCost ends w base :=
    fun i => input_card_eq_rpow ends (d i) active base w (χ i) (hχpos i) (hd i)
  letI (i : I) : Nonempty (K i) := cutSpace_nonempty_of_flat (χ i) _ (hχpos i) (hcard i)
  have hGram : ∀ i x, T i x * (T i x)ᴴ =
      ((χ i ^ Triway.cutCost ends w base : ℝ) : ℂ) •
        normalizedRaw ends (d i) active region (unflattenTensor x) :=
    fun i x => groupedFactor_gram_flat ends (d i) active base region hs w (χ i) (hχpos i) (hd i) x
  have hmin : ∀ c, FiniteCutGap.BooleanBoundaryFeasible (CutGramCutGraph.physicalBoundary active base) c →
      Triway.cutCost ends w base ≤ Triway.cutCost ends w c := by
    simpa only [active, physicalBoundary_bulk_eq _ _ hgeo.base_feasible] using hgeo.base_minimum
  have huniq : ∀ c, FiniteCutGap.BooleanBoundaryFeasible (CutGramCutGraph.physicalBoundary active base) c →
      Triway.cutCost ends w c = Triway.cutCost ends w base → c = base := by
    simpa only [active, physicalBoundary_bulk_eq _ _ hgeo.base_feasible] using hgeo.base_unique
  obtain ⟨α, hα, hflat⟩ := exists_groupedFactor_flat_tail l ends w active base region hs
    (fun e => (hgeo.weight_pos e).le) d χ hχone hχ hd hmin huniq
  obtain ⟨side, hc, hseam⟩ := exists_attained_compatible_seam ends w A B C hAB hABC
    chosen hgeo.region_feasible (a chosen) (hgeo.internal_minimum chosen)
  obtain ⟨D, hD⟩ := ReplicaEntropyScales.exists_approximation_order α
    ((Triway.cutCost ends w chosen - Triway.cutCost ends w base / 2) +
      RealIndexDual.dualExponent (2 * n) (Triway.cutCost ends w chosen) (a chosen)) hα
  obtain ⟨KX, hupper⟩ := hprimary D
  have horder : (Triway.cutCost ends w chosen - Triway.cutCost ends w base / 2) +
      RealIndexDual.dualExponent (2 * n) (Triway.cutCost ends w chosen)
        (∑ e ∈ seam ends chosen side, w e) < α * (D + 1) := by rw [hseam]; exact hD
  have HU := NetworkReplicaEntropyAssembly.actual_network_entropy_probability_and_mean
    ends w (outerBoundary A B C) (internalBoundary A B) chosen base side a n hn hgeo
    hgeo.region_feasible region hc hr l χ hχ hχone d hd hcard T
    (fun i => groupedFactor_measurable ends (d i) active base region hs) hGram
    (m / 2) (by linarith) D α (boundaryDimensionPower ends w active region) KX hα horder
    (boundaryDimensionPower_nonneg ends w (fun e => (hgeo.weight_pos e).le) active region)
    (fun i => (boundary_card_flat ends (d i) w active region (χ i) (hχpos i) (hd i)).le)
    hflat (by simpa only [hseam] using hupper)
  have HE (i : I) (x : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
      gaussianEntropy ends (d i) active region m n x =
      DensityEntropy.renyi (realignedPower (I := I)
        (P := fun i => AIndex region (fun t => LocalIndex ends (d i) t.val))
        (Q := fun i => BIndex region (fun t => LocalIndex ends (d i) t.val))
        (K := K) (m / 2) i (T i x)) n := by
    simpa only [realignedPower] using gaussianEntropy_eq_effective ends (d i) active region w
      (χ i) (Triway.cutCost ends w base) (hχpos i) (hd i) (T i x) x (hGram i x) m n hm (by linarith)
  have HG : ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) active region m n)
      (replicaCost n (Triway.cutCost ends w chosen - Triway.cutCost ends w base) (a chosen) / (n - 1)) := by
    simpa only [ProbabilityAndMeanLimit, ← HE, hseam] using HU
  refine ⟨HG, ?_⟩
  constructor
  · intro ε hε
    apply (HG.1 ε hε).congr'
    filter_upwards [] with i
    exact gaussian_haar_bad_event_eq ends (d i) active region m n (χ i) _ ε hm.le hn
  · apply HG.2.congr'
    filter_upwards [] with i
    exact gaussian_haar_mean_error_eq ends (d i) active region m n (χ i) _ hm.le hn

#print axioms physical_limits_of_primary
end
end ReflectedEntropy.NetworkEntropyLimit
