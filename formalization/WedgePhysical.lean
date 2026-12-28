import WedgeNetworkMatrix
import PhysicalTaylorPrimary
import WedgeEndpoint
import NetworkTerminalGeometry
import NetworkFiniteOptimization

/-! # From polynomial moments to a lower entropy bound on the Gaussian state -/
namespace ReflectedEntropy.WedgeTight
noncomputable section
open PhysicalTaylorPrimary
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

variable {V E I : Type*} [Fintype V] [Fintype E]

theorem physical_lower
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (chosen base : V → Bool) (a : (V → Bool) → ℝ)
    (m n : ℝ) (hm : 0 < m) (hn : 1 < n)
    (hgeo : DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C)
      (internalBoundary A B) chosen base a n)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    [∀ i v, Nonempty (LocalIndex ends (d i) v)] :
    LowerBound (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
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
  let F := replicaCost n (Triway.cutCost ends w chosen - Triway.cutCost ends w base) (a chosen)
  obtain ⟨D,hD⟩ := ReplicaEntropyScales.exists_approximation_order α (F/(2*n)) hα
  let p := PurificationTaylor.scalarPolynomial (m / 2) D
  let KX := primaryMomentConstant p n (Fintype.card V)
    (MixedBlockConditional.bulkSet (UnequalReplicaEnsemble.bulkMask A B C) (regionSet base)).card
  have HU := network_matrix_lower ends w (outerBoundary A B C) base n F hn
    region l χ hχ hχone d hcard T hGram (m/2) (by linarith) D α KX hα hD hflat
    (Filter.Eventually.of_forall (fun i =>
      scalarTaylor_primary_upper m D ends (d i) w A B C hAB hABC hA hB hC
        chosen base a n hgeo (χ i) (hχone i).le (hd i)))
  have HE (i : I) (x : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
      gaussianEntropy ends (d i) active region m n x =
      DensityEntropy.renyi (realignedPower (I := I)
        (P := fun i => AIndex region (fun t => LocalIndex ends (d i) t.val))
        (Q := fun i => BIndex region (fun t => LocalIndex ends (d i) t.val))
        (K := K) (m / 2) i (T i x)) n := by
    simpa only [realignedPower] using gaussianEntropy_eq_effective ends (d i) active region w
      (χ i) (Triway.cutCost ends w base) (hχpos i) (hd i) (T i x) x (hGram i x) m n hm (by linarith)
  simpa only [LowerBound, ← HE, F] using HU

#print axioms physical_lower
end
end ReflectedEntropy.WedgeTight
