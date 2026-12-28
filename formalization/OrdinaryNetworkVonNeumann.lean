import VonNeumannComparisonAssembly
import NetworkVonNeumannEffective
import NetworkEntropyLimit
import CenteredNetworkPurity

/-! # The actual ordinary-network von Neumann endpoint -/
namespace ReflectedEntropy.OrdinaryNetworkVonNeumann
noncomputable section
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
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

/-- Scalar multiplication cannot increase the actual matrix rank. -/
theorem rank_smul_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (z : ℂ) (M : Matrix A B ℂ) : (z • M).rank ≤ M.rank := by
  have he : z • M = (z • (1 : Matrix A A ℂ)) * M := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [he]
  exact Matrix.rank_mul_le_right _ _

variable {V E I : Type*} [Fintype V] [Fintype E]

/-- The actual scaled centered coefficient has all positive Gaussian
Schatten moments of order greater than one, from its polynomial entries. -/
theorem scaledCoefficient_flat_singularMoment_integrable
    (ends : E → V × V) (d : E → ℕ) (active base : V → Bool)
    (region : Terminal active → Triway.Region) (χ C0 q : ℝ) (hq : 1 < q) :
    Integrable (fun y : ScalarIndex (LocalIndex ends d) → ℝ =>
      singularMoment (scaledCoefficient χ C0 ends d active base region (unflattenTensor y)) q)
      (productGaussian (ScalarIndex (LocalIndex ends d))) := by
  let z : ℂ := ((χ^(C0/2) : ℝ) : ℂ)
  let P : Matrix (ARow ends d active region) (BCol ends d active region)
      (Poly (LocalIndex ends d)) :=
    fun a b => MvPolynomial.C z * coefficientPolynomial ends d active base region a b
  have he (y : ScalarIndex (LocalIndex ends d) → ℝ) :
      P.map (fun p => evalReal p y) =
        scaledCoefficient χ C0 ends d active base region (unflattenTensor y) := by
    have H := eval_coefficientPolynomial ends d active base region (unflattenTensor y)
    change (coefficientPolynomial ends d active base region).map (fun p => evalReal p y) = _ at H
    ext a b
    change evalReal (MvPolynomial.C z * coefficientPolynomial ends d active base region a b) y =
      z * normalizedCoefficient ends d active base region (unflattenTensor y) a b
    simp only [evalReal, map_mul, MvPolynomial.eval_C]
    exact congrArg (z * ·) (congrArg (fun M => M a b) H)
  exact (polynomial_singularMoment_integrable P q hq).congr
    (Filter.Eventually.of_forall (fun y => congrArg (fun M => singularMoment M q) (he y)))

/-- The original minimizing outer cut and the attained finite internal
minimum give the genuine equal-region replica cut geometry. -/
theorem exists_base_cutGeometry
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (base : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (hb : FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) base)
    (hmin : ∀ U, FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) U →
      Triway.cutCost ends w base ≤ Triway.cutCost ends w U) :
    ∃ D : Finset V,
      UnequalReplicaMoment.CutGeometry ends w A B C (regionSet base) (regionSet base) D ∧
      FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends w (regionSet base)) D =
        internalMinimum ends w A B base := by
  have hb' : FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C)
      (setRegion (regionSet base)) := by simpa only [setRegion_regionSet] using hb
  obtain ⟨hABW, hCW⟩ := (outer_feasible_iff A B C _ hABC).mp hb'
  obtain ⟨partition, hp, hcost⟩ := (internalMinimum_spec ends w A B base).1
  have hp' : FiniteCutGap.BooleanBoundaryFeasible (internalBoundary A B)
      (setRegion (regionSet partition)) := by simpa only [setRegion_regionSet] using hp
  obtain ⟨hAD, hBD⟩ := (internal_feasible_iff A B _ hAB).mp hp'
  have he : FlowExistence.cutCapacity ends
      (QuotientCut.internalCapacity ends w (regionSet base)) (regionSet partition) =
        internalMinimum ends w A B base := by
    rw [internalCapacity_eq_internalCutCost, setRegion_regionSet, setRegion_regionSet, hcost]
  refine ⟨regionSet partition, ?_, he⟩
  refine ⟨hw, hAB, hABC, hA, hB, hC,
    Finset.subset_union_left.trans hABW, Finset.subset_union_right.trans hABW,
    Finset.Subset.refl _, hCW, ?_, hAD, hBD, ?_⟩
  · intro Z hZ hCZ
    have H := hmin (setRegion Z) ((outer_feasible_iff A B C Z hABC).mpr ⟨hZ, hCZ⟩)
    simpa only [cutCapacity_eq_cutCost, setRegion_regionSet] using H
  · intro Z hAZ hBZ
    rw [he, internalCapacity_eq_internalCutCost, setRegion_regionSet]
    exact (internalMinimum_spec ends w A B base).2 _
      ((internal_feasible_iff A B Z hAB).mpr ⟨hAZ, hBZ⟩)

/-- The endpoint assembly for the actual network. The sole replica input is
its genuine scaled centered fourth moment; all rank, nonvanishing,
normalization, effective flatness and Haar transfer are discharged here. -/
theorem physical_limits_of_fourth_moment
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (base : V → Bool) (m : ℝ) (hm : 0 < m) (hw : ∀ e, 0 < w e)
    (hb : FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) base)
    (hmin : ∀ U, FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) U →
      Triway.cutCost ends w base ≤ Triway.cutCost ends w U)
    (hunique : ∀ U, FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) U →
      Triway.cutCost ends w U = Triway.cutCost ends w base → U = base)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    [∀ i v, Nonempty (LocalIndex ends (d i) v)]
    (K4 : ℝ)
    (hmoment : ∀ᶠ i in l,
      (∫ y : ScalarIndex (LocalIndex ends (d i)) → ℝ,
        singularMoment (scaledCoefficient (χ i) (Triway.cutCost ends w base)
          ends (d i) (bulk (outerBoundary A B C)) base
          (terminalRegion (bulk (outerBoundary A B C)) A B) (unflattenTensor y)) 4
            ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) ≤
        K4 * χ i ^ (-(2 * internalMinimum ends w A B base))) :
    ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianVonNeumann ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m)
      (2 * internalMinimum ends w A B base) ∧
    ProbabilityAndMeanLimit (fun i => GaussianHaarTensor.tensorHaar
      (fun v : NetworkHaarEntropy.Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarVonNeumann ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m)
      (2 * internalMinimum ends w A B base) := by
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
  have hFmeas : ∀ i, Measurable (F i) :=
    measurable_realignedPower T (fun i => groupedFactor_measurable ends (d i) active base region hs)
      (m/2) (by linarith)
  have hFne : ∀ i, ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends (d i))), F i y ≠ 0 := by
    intro i
    exact effectivePurification_flat_ae_ne_zero ends (d i) w (χ i) _ (m/2) (hχpos i) (hd i)
      active region (T i) (hGram i)
  have hDne : ∀ i, ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends (d i))), D i y ≠ 0 :=
    fun i => scaledCoefficient_flat_ae_ne_zero (χ i) _ (hχpos i) ends (d i)
      (outerBoundary A B C) base hb region hr w (hd i)
  have H := limits_of_fourth_moment_comparison
    (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ hχone hχ F D
    (2 * internalMinimum ends w A B base) K4 (boundaryDimensionPower ends w active region)
    (by positivity) (boundaryDimensionPower_nonneg ends w (fun e => (hw e).le) active region)
    hrank (fun i => scaledCoefficient_flat_singularMoment_integrable ends (d i) active base region
      (χ i) _ 4 (by norm_num)) hmoment hcompare.1 hFmeas hFne hDne
    (fun i => (boundary_card_flat ends (d i) w active region (χ i) (hχpos i) (hd i)).le) hcompare.2
  have HE (i : I) (y : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
      gaussianVonNeumann ends (d i) active region m y = DensityEntropy.vonNeumann (F i y) := by
    simpa only [F, realignedPower] using gaussianVonNeumann_eq_effective ends (d i) active region w
      (χ i) (Triway.cutCost ends w base) (hχpos i) (hd i) (T i y) y (hGram i y) m hm
  have HG : ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianVonNeumann ends (d i) active region m)
      (2 * internalMinimum ends w A B base) := by
    simpa only [ProbabilityAndMeanLimit, ← HE] using H
  refine ⟨HG, ?_⟩
  constructor
  · intro ε hε
    apply (HG.1 ε hε).congr'
    filter_upwards [] with i
    exact gaussian_haar_vonNeumann_bad_event_eq ends (d i) active region m (χ i) _ ε hm.le
  · apply HG.2.congr'
    filter_upwards [] with i
    exact gaussian_haar_vonNeumann_mean_error_eq ends (d i) active region m (χ i) _ hm.le

/-- Fixed m>0: the physical Gaussian and independently canonical Haar
ordinary networks have the genuine von Neumann reflected-entropy coefficient
2 times the attained internal cut of the unique original outer cut. -/
theorem ordinary_network_vonNeumann_limit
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
    ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianVonNeumann ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m)
      (2 * internalMinimum ends w A B base) ∧
    ProbabilityAndMeanLimit (fun i => GaussianHaarTensor.tensorHaar
      (fun v : NetworkHaarEntropy.Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarVonNeumann ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m)
      (2 * internalMinimum ends w A B base) := by
  letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
    fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
  obtain ⟨D, hgeometry, hcost⟩ := exists_base_cutGeometry ends w A B C hAB hABC hA hB hC
    base (fun e => (hw e).le) hb hmin
  have hcut : FlowExistence.cutCapacity ends w (regionSet base) = Triway.cutCost ends w base := by
    rw [cutCapacity_eq_cutCost, setRegion_regionSet]
  have hcenter : UnequalReplicaEnsemble.centerMask (regionSet base) = base := by
    funext v
    cases hv : base v <;> simp [UnequalReplicaEnsemble.centerMask, mem_regionSet, hv]
  apply physical_limits_of_fourth_moment ends w A B C hAB hABC base m hm hw hb hmin hunique
    l χ hχone hχ d hd (((4 : ℕ).factorial : ℝ) ^ Fintype.card V)
  exact Filter.Eventually.of_forall (fun i => by
    have H := CenteredNetworkSingletonMoment.scaledCoefficient_fourth_moment_upper
      ends (d i) w A B C (regionSet base) D hgeometry (χ i) (hχone i).le (hd i)
    have he := congrArg (fun active : V → Bool =>
      ∫ y : ScalarIndex (LocalIndex ends (d i)) → ℝ,
        singularMoment (scaledCoefficient (χ i) (Triway.cutCost ends w base)
          ends (d i) active base (terminalRegion active A B) (unflattenTensor y)) 4
            ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) (bulk_outerBoundary A B C)
    dsimp only at he
    rw [he]
    simpa only [hcut, hcost, hcenter] using H)

#print axioms rank_smul_le
#print axioms scaledCoefficient_flat_singularMoment_integrable
#print axioms exists_base_cutGeometry
#print axioms physical_limits_of_fourth_moment
#print axioms ordinary_network_vonNeumann_limit
end
end ReflectedEntropy.OrdinaryNetworkVonNeumann
