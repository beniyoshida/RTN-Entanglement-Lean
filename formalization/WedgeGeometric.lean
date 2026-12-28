import WedgeTail

/-! # A sharp one-sided moment estimate directly from the open cut
The normalized moment is exp ((1-n) S). This proof has no Taylor,
centered-witness or small-ball input. It allows ties of the triway cost. -/
namespace ReflectedEntropy.WedgeOverlap
noncomputable section
open NetworkFiniteOptimization NetworkTriwayEnvelope Triway FiniteCutGap OrdinaryNetworkEntropy
  WedgeMinimum WedgeFlatness CutGramNormInstances ReflectedEntropyNormalization
open Matrix MeasureTheory Filter TensorContractions TensorNetworkWick NetworkReplicaGraph
  GaussianStein GaussianMoments NetworkPolynomial NetworkReplicaPhysicalCorrelation
  NetworkReplicaTaylorCorrelation NetworkReplicaDualEnsemble NetworkReplicaDualLimit
  NetworkComponentGeometry NetworkTerminalGeometry NetworkReplicaDimensions
  NetworkBoundaryReindex ThreeBoundarySewing GraphBoundarySewing
  CenteredNetworkPhysicalRank CenteredNetworkGraphRank CutGramEffectiveNetwork
  CutGramGroupedEffective CutGramPhysicalEffective CutGramFlatness
  NetworkHaarEntropy NetworkEffectiveEntropy PurificationFamilyApprox SingularValueMoments
open scoped BigOperators Topology ComplexOrder Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [Fintype E]

theorem geometric_moment_lower
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (base : V → Bool) (m n : ℝ) (hm : 0 < m) (hn : 1 < n)
    (hw : ∀ e, 0 < w e)
    (hb : BooleanBoundaryFeasible (outerBoundary A B C) base)
    (hmin : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w base ≤ cutCost ends w U)
    (hunique : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w U = cutCost ends w base → U = base)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Filter.Tendsto χ l Filter.atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e) :
    letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
      fun i v => NetworkReplicaDimensions.localIndex_nonempty_of_flat ends (d i) w
        (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real
      {y | Real.exp ((1-n) * gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n y) <
       (1-ε)^n * χ i ^ (-(triwayMinimum ends w A B C n - n * cutCost ends w base))}) l (𝓝 0) := by
  letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
    fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
  intro ε he he'
  obtain ⟨chosen,hgeo,_,hi⟩ := exists_inner_minimizer ends w A B C base n hn hw hb hmin hunique
  let a := internalMinimum ends w A B
  have cost : replicaCost n (cutCost ends w chosen - cutCost ends w base) (a chosen) =
      triwayMinimum ends w A B C n - n * cutCost ends w base := by
    rw [← replica_envelope_eq_triwayMinimum ends w A B C base n hn.le]
    obtain ⟨hf,ho⟩ := minimizingRegion_spec ends w A B C base n
    exact le_antisymm (hgeo.region_optimal _ hf) (ho chosen hgeo.region_feasible)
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
  letI (i : I) : Fintype (HalfInput ends (d i) active chosen) := Fintype.ofFinite _
  letI (i : I) : Fintype (HalfInput ends (d i) active (CutGramComplement.complement chosen)) := Fintype.ofFinite _
  letI (i : I) : DecidableEq (HalfInput ends (d i) active chosen) := Classical.decEq _
  letI (i : I) : DecidableEq (HalfInput ends (d i) active (CutGramComplement.complement chosen)) := Classical.decEq _
  letI (i : I) : Fintype (HalfOutput ends (d i) active chosen) := Fintype.ofFinite _
  letI (i : I) : Fintype (HalfOutput ends (d i) active (CutGramComplement.complement chosen)) := Fintype.ofFinite _
  have hu : ∀ t : Terminal active, chosen t.val = retainRegion region t :=
    retained_terminal_match (outerBoundary A B C) chosen hgeo.region_feasible region hr
  let L := fun i => HalfInput ends (d i) active chosen
  let M := fun i => groupedMap ends (d i) active chosen region hu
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
  have hmin' : ∀ c, FiniteCutGap.BooleanBoundaryFeasible (CutGramCutGraph.physicalBoundary active base) c →
      Triway.cutCost ends w base ≤ Triway.cutCost ends w c := by
    simpa only [active, physicalBoundary_bulk_eq _ _ hgeo.base_feasible] using hgeo.base_minimum
  have huniq : ∀ c, FiniteCutGap.BooleanBoundaryFeasible (CutGramCutGraph.physicalBoundary active base) c →
      Triway.cutCost ends w c = Triway.cutCost ends w base → c = base := by
    simpa only [active, physicalBoundary_bulk_eq _ _ hgeo.base_feasible] using hgeo.base_unique
  obtain ⟨α, hα, hflat⟩ := exists_groupedFactor_flat_tail l ends w active base region hs
    (fun e => (hgeo.weight_pos e).le) d χ hχone hχ hd hmin' huniq
  obtain ⟨side, hc, hseam⟩ := exists_attained_compatible_seam ends w A B C hAB hABC
    chosen hgeo.region_feasible (a chosen) (hgeo.internal_minimum chosen)
  have hcardU : ∀ i, (Fintype.card (L i) : ℝ) = χ i ^ cutCost ends w chosen :=
    fun i => input_card_eq_rpow ends (d i) active chosen w (χ i) (hχpos i) (hd i)
  letI (i : I) : Nonempty (L i) := cutSpace_nonempty_of_flat (χ i) _ (hχpos i) (hcardU i)
  have hgap : InsideGap ends w (CutGramCutGraph.physicalBoundary active chosen) chosen := by
    simpa only [active,physicalBoundary_bulk_eq _ _ hgeo.region_feasible] using hi
  obtain ⟨β,hβ,hflatU⟩ := inside_flat l ends w active chosen (fun e => (hw e).le)
    region hu d χ hχone hχ hd hgap
  obtain ⟨δ,hδ,good⟩ := uniform_weight
    (A := fun i => AIndex region (fun t => LocalIndex ends (d i) t.val) ×
      BIndex region (fun t => LocalIndex ends (d i) t.val)) (K := K) (L := L)
      (m/2) (by linarith) ε he
  have H := hflat.add hflatU
  rw [zero_add] at H
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ H
  filter_upwards [((tendsto_rpow_neg_atTop hα).comp hχ).eventually (eventually_lt_nhds hδ),
    ((tendsto_rpow_neg_atTop hβ).comp hχ).eventually (eventually_lt_nhds hδ)] with i ha hb'
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro y hy
  simp only [Set.mem_union,Set.mem_setOf_eq] at hy ⊢
  by_contra! bad
  have supp : Supported (T i y * (T i y)ᴴ) (M i y * (M i y)ᴴ) := by
    rw [hGram i y]
    exact raw_supported ends (d i) active chosen region hu y w (χ i) (hχpos i) (hd i) _
  obtain ⟨hX,hZ,hwt⟩ := good i (T i y) (M i y) (bad.1.trans ha.le) (bad.2.trans hb'.le) supp
  rw [hcard,hcardU] at hwt
  have hR := WedgeRank.gram_rank ends (d i) active chosen side region hu y
    (bond_pos_of_flat (d i) w (χ i) (hχpos i) (hd i)) hc w (χ i) (hχpos i) (hd i)
  rw [hseam] at hR
  apply (not_le_of_gt hy)
  rw [gaussianEntropy_eq_effective ends (d i) active region w (χ i) (cutCost ends w base)
      (hχpos i) (hd i) (T i y) y (hGram i y) m n hm (by linarith),
    realignedPower_entropy_eq_raw _ _ n (by linarith),← cost]
  exact entropy_tail _ _ _ _ _ _ _ _ (hχpos i) hn he'
    (posSemidef_self_mul_conjTranspose (M i y)).isHermitian hX hZ hR hwt

#print axioms geometric_moment_lower
end
end ReflectedEntropy.WedgeOverlap
