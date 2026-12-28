import WedgeContinuity
/-! # Bounded error at the von Neumann endpoint for the physical networks -/
namespace ReflectedEntropy.WedgeTight
noncomputable section
open PurificationLinearComparison CenteredNetworkPhysicalComparison OrdinaryNetworkVonNeumann
open Matrix MeasureTheory Filter ReflectedState TensorContractions TensorNetworkWick
  GaussianStein GaussianMoments NetworkPolynomial NetworkReplicaGraph ThreeBoundarySewing
  GraphBoundarySewing NetworkReplicaDualEnsemble NetworkReplicaDualLimit
  NetworkReplicaPhysicalCorrelation CenteredNetworkDualMoment CenteredNetworkPhysicalRank
  CenteredNetworkComparisonNormalization CenteredNetworkEndpointComparison
  NetworkReplicaGaussianNonzero NetworkReplicaDimensions NetworkComponentGeometry
  NetworkFiniteOptimization NetworkTerminalGeometry CutGramEffectiveNetwork
  CutGramGroupedEffective CutGramPhysicalEffective CutGramFlatness
  NetworkEntropyLimit NetworkVonNeumannHaar NetworkVonNeumannEffective
  PurificationFamilyApprox PurificationEntropyAssembly VonNeumannComparisonAssembly
  SingularValueMoments SchattenEnsembleInterpolation NetworkBoundaryReindex SchattenInequalities
open scoped BigOperators Topology Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false


variable {V E I : Type*} [Fintype V] [Fintype E]

theorem network_tight_vonNeumann
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (base : V → Bool) (m : ℝ) (hm : 0 < m)
    (hw : ∀ e, 0 < w e)
    (hb : FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) base)
    (hmin : ∀ U, FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) U →
      Triway.cutCost ends w base ≤ Triway.cutCost ends w U)
    (hunique : ∀ U, FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) U →
      Triway.cutCost ends w U = Triway.cutCost ends w base → U = base)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e) :
    letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
      fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
    BoundedError (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianVonNeumann ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m)
      (2 * internalMinimum ends w A B base) ∧
    BoundedError (fun i => GaussianHaarTensor.tensorHaar
      (fun v : NetworkHaarEntropy.Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarVonNeumann ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m)
      (2 * internalMinimum ends w A B base) := by
  letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
    fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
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
    retained_terminal_match (outerBoundary A B C) base hb region hr
  let K := fun i => HalfInput ends (d i) active base
  let T := fun i => groupedFactor ends (d i) active base region hs
  let D := fun i y => scaledCoefficient (χ i) (Triway.cutCost ends w base)
    ends (d i) active base region (unflattenTensor y)
  let F := fun i y => realignedPower
    (P := fun i => AIndex region (fun t => LocalIndex ends (d i) t.val))
    (Q := fun i => BIndex region (fun t => LocalIndex ends (d i) t.val))
    (K := K) (m/2) i (T i y)
  have hχpos : ∀ i, 0 < χ i := fun i => zero_lt_one.trans (hχone i)
  have hcard : ∀ i, (Fintype.card (K i) : ℝ) = χ i ^ Triway.cutCost ends w base :=
    fun i => input_card_eq_rpow ends (d i) active base w (χ i) (hχpos i) (hd i)
  letI (i : I) : Nonempty (K i) := cutSpace_nonempty_of_flat (χ i) _ (hχpos i) (hcard i)
  have hGram : ∀ i y, T i y * (T i y)ᴴ =
      ((χ i ^ Triway.cutCost ends w base : ℝ) : ℂ) •
        normalizedRaw ends (d i) active region (unflattenTensor y) :=
    fun i y => groupedFactor_gram_flat ends (d i) active base region hs w (χ i) (hχpos i) (hd i) y
  have hmin' : ∀ c, FiniteCutGap.BooleanBoundaryFeasible (CutGramCutGraph.physicalBoundary active base) c →
      Triway.cutCost ends w base ≤ Triway.cutCost ends w c := by
    simpa only [active, physicalBoundary_bulk_eq _ _ hb] using hmin
  have huniq' : ∀ c, FiniteCutGap.BooleanBoundaryFeasible (CutGramCutGraph.physicalBoundary active base) c →
      Triway.cutCost ends w c = Triway.cutCost ends w base → c = base := by
    simpa only [active, physicalBoundary_bulk_eq _ _ hb] using hunique
  obtain ⟨α, hα, hflat⟩ := exists_groupedFactor_flat_tail l ends w active base region hs
    (fun e => (hw e).le) d χ hχone hχ hd hmin' huniq'
  obtain ⟨g, hg, hgap⟩ := FiniteCutGap.exists_boolean_boundary_positive_gap
    (outerBoundary A B C) (Triway.cutCost ends w) base hmin hunique
  have hcompare := actual_comparison_normalization_and_relative ends w (outerBoundary A B C)
    base hb region hr g hg hgap l χ hχ hχone d hd hcard T hGram (m/2) α (by linarith) hα hflat
  obtain ⟨side, hcompat, hseam⟩ := exists_attained_compatible_seam ends w A B C hAB hABC
    base hb (internalMinimum ends w A B base) (internalMinimum_spec ends w A B base)
  have ha : 0 ≤ internalMinimum ends w A B base := by
    rw [← hseam]
    exact Finset.sum_nonneg (fun e _ => (hw e).le)
  have hrank : ∀ i y, ((D i y).rank : ℝ) ≤ χ i ^ (2 * internalMinimum ends w A B base) := by
    intro i y
    have H := normalizedCoefficient_rank_flat ends (d i) (bond_pos_of_flat (d i) w (χ i) (hχpos i) (hd i))
      active base side region hcompat (unflattenTensor y) w (χ i) (hχpos i) (hd i)
    rw [hseam] at H
    exact (show ((D i y).rank : ℝ) ≤
      ((normalizedCoefficient ends (d i) active base region (unflattenTensor y)).rank : ℝ) from
        by exact_mod_cast rank_smul_le _ _).trans H
  have hFne : ∀ i, ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends (d i))), F i y ≠ 0 := by
    intro i
    exact effectivePurification_flat_ae_ne_zero ends (d i) w (χ i) _ (m/2) (hχpos i) (hd i)
      active region (T i) (hGram i)
  have hDne : ∀ i, ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends (d i))), D i y ≠ 0 :=
    fun i => scaledCoefficient_flat_ae_ne_zero (χ i) _ (hχpos i) ends (d i)
      (outerBoundary A B C) base hb region hr w (hd i)
  let μ := fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))
  let R := fun i y => scaledRaw (χ i) (Triway.cutCost ends w base)
    ends (d i) active region (unflattenTensor y)
  have hFR : Tendsto (fun i => (μ i).real {y |
      χ i ^ (-(α/2)) < frobeniusNorm (F i y - R i y)}) l (𝓝 0) := by
    have H := normalized_error_power_tight μ l χ T (m/2) (by linarith) 0 α hα hχ hχpos hflat
    simp only [Nat.cast_zero, zero_add, mul_one] at H
    have Htail := RandomApproximation.power_tight_tail_tendsto_zero μ l χ _ α (α/2)
      (half_pos hα) hχone hχ H
    rw [show -α + α / 2 = -(α / 2) by ring] at Htail
    have Hlinear (i : I) (y : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
        realignedPower (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val))
          (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) 1 i (T i y) =
        R i y := linearPurification_eq_scaledRaw (χ i) _ (hχpos i) (hcard i)
          ends (d i) active region (unflattenTensor y) (T i y) (hGram i y)
    simp_rw [← Hlinear]
    simp only [F,linear_difference_eq_error]
    exact Htail
  have hRD : Tendsto (fun i => (μ i).real {y |
      χ i ^ (-(g/4)) < frobeniusNorm (R i y - D i y)}) l (𝓝 0) := by
    have H := scaledDifference_probability_tendsto_zero ends (outerBoundary A B C) base hb region hr w g
      (g/4) (by linarith) hgap l χ hχ (fun i => (hχone i).le) d hd
    apply H.congr'
    filter_upwards [] with i
    simpa only [μ, R, D, scaledRaw_sub_eq_scaledDifference, active] using
      (flat_event_probability ends (d i) {x | χ i ^ (-(g/4)) < frobeniusNorm
        (scaledDifference (χ i) (Triway.cutCost ends w base) ends (d i) (outerBoundary A B C)
          base region x)}).symm
  have H := upper_of_comparison (μ := μ) F D R (boundaryDimensionPower ends w active region)
    (2 * internalMinimum ends w A B base) (α/2) (g/4)
    (boundaryDimensionPower_nonneg ends w (fun e => (hw e).le) active region)
    (by positivity) (by positivity) (by positivity) hχone hχ hrank hcompare.1 hFne hDne
    (fun i => (boundary_card_flat ends (d i) w active region (χ i) (hχpos i) (hd i)).le)
    hFR hRD
  have HE (i : I) (y : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
      gaussianVonNeumann ends (d i) active region m y = DensityEntropy.vonNeumann (F i y) := by
    simpa only [F, realignedPower] using gaussianVonNeumann_eq_effective ends (d i) active region w
      (χ i) (Triway.cutCost ends w base) (hχpos i) (hd i) (T i y) y (hGram i y) m hm
  obtain ⟨δ,hδ,hconst⟩ := WedgeMinimum.interval ends w A B C base hw hb hmin hunique
  have hk : 1 < 1+δ/2 := by linarith
  have Hlo := (network_tight_triway ends w A B C hAB hABC hA hB hC base m (1+δ/2)
    hm hk hw hb hmin hunique l χ hχone hχ d hd).1
  rw [hconst _ hk (by linarith)] at Hlo
  have HG : BoundedError μ l χ (fun i => gaussianVonNeumann ends (d i) active region m)
      (2 * internalMinimum ends w A B base) := by
    apply bounded_squeeze Hlo
    · filter_upwards [] with i
      intro y
      unfold gaussianVonNeumann NetworkHaarEntropy.gaussianEntropy HaarVonNeumann.reflectedVonNeumann
        HaarReflectedEntropy.reflectedEntropy
      exact (WedgeEndpoint.sandwich _ hk le_rfl).2
    · simp_rw [HE]
      exact H
  refine ⟨HG, ?_⟩
  intro ε hε
  obtain ⟨C',hC',G⟩ := HG ε hε
  refine ⟨C',hC',?_⟩
  filter_upwards [G] with i hi
  have he := gaussian_haar_vonNeumann_bad_event_eq ends (d i) active region m (Real.exp 1)
    (2 * internalMinimum ends w A B base * Real.log (χ i)) C' hm.le
  simp only [Real.log_exp,div_one] at he
  rwa [← he]

#print axioms network_tight_vonNeumann
end
end ReflectedEntropy.WedgeTight
