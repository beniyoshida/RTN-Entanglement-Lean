import OrdinaryNetworkVonNeumann
import CanonicalSqrtComparison
import CanonicalTwoCopy
import CanonicalPhysicalObservable

/-! # An independent two-copy proof of the canonical reflected-entropy endpoint

This proof uses the direct square-root purification, its two-copy purity,
the centered fourth moment and cut-rank bound. It does not invoke an
operator-flatness estimate or the real-index Taylor/small-ball assembly.
-/
namespace ReflectedEntropy.CanonicalNetworkVonNeumann
noncomputable section
open Matrix MeasureTheory Filter ReflectedState TensorContractions TensorNetworkWick
  GaussianStein GaussianMoments NetworkPolynomial NetworkReplicaGraph ThreeBoundarySewing
  GraphBoundarySewing NetworkReplicaDualEnsemble NetworkReplicaDualLimit
  NetworkReplicaPhysicalCorrelation CenteredNetworkDualMoment CenteredNetworkPhysicalRank
  CenteredNetworkComparisonNormalization CenteredNetworkEndpointComparison
  NetworkReplicaGaussianNonzero NetworkReplicaDimensions NetworkComponentGeometry
  NetworkFiniteOptimization NetworkTerminalGeometry CutGramEffectiveNetwork
  CutGramGroupedEffective CutGramPhysicalEffective
  NetworkEntropyLimit NetworkVonNeumannHaar
  PurificationFamilyApprox PurificationEntropyAssembly VonNeumannComparisonAssembly
  SingularValueMoments SchattenEnsembleInterpolation NetworkBoundaryReindex SchattenInequalities
  FrobeniusComparisonProbability OrdinaryNetworkVonNeumann CanonicalSqrtComparison MomentTail
  CenteredNetworkComparison
open scoped BigOperators Topology Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

section Probability
variable {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]

/-- A vanishing genuine mean square gives absolute Frobenius convergence. -/
theorem difference_probability_of_mean_square
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (l : Filter I) (C L : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (hint : ∀ i, Integrable (fun x => frobeniusSq (C i x - L i x)) (μ i))
    (hmean : Tendsto (fun i => ∫ x, frobeniusSq (C i x - L i x) ∂μ i) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (C i x - L i x)}) l (𝓝 0) := by
  intro ε hε
  have hbound (i : I) : (μ i).real {x | ε < frobeniusNorm (C i x - L i x)} ≤
      (∫ x, frobeniusSq (C i x - L i x) ∂μ i) / ε ^ 2 := by
    have hi : Integrable (fun x => frobeniusNorm (C i x - L i x) ^ 2) (μ i) := by
      simpa only [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _)] using hint i
    simpa only [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _)] using
      measure_gt_le_moment_div (μ i) (fun x => frobeniusNorm (C i x - L i x))
        2 ε (fun _ => frobeniusNorm_nonneg _) hi hε
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound
    (by simpa using hmean.div_const (ε ^ 2))

/-- Absolute comparison and true purification normalization supply both
the centered normalization and the relative approximation needed by entropy
continuity. This is independent of effective-factor flatness. -/
theorem comparison_normalization_and_relative
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (l : Filter I) (C L D : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (hnorm : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |frobeniusSq (C i x) - 1|}) l (𝓝 0))
    (hCL : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (C i x - L i x)}) l (𝓝 0))
    (hLD : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (L i x - D i x)}) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |frobeniusSq (D i x) - 1|}) l (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)}) l (𝓝 0)) := by
  have hdiff := difference_chain_probability_zero μ l C L D hCL hLD
  exact ⟨comparison_square_normalization_probability μ l C D hnorm hdiff,
    relative_error_probability μ l C D
      (comparison_norm_normalization_probability μ l C D hnorm hdiff) hdiff⟩
end Probability

section DirectSqrt
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def directSqrt (R : Matrix (P × Q) (P × Q) ℂ) : Matrix (P × P) (Q × Q) ℂ :=
  Realignment.realign (cfc Real.sqrt R)

theorem directSqrt_frobeniusSq (R : Matrix (P × Q) (P × Q) ℂ) (hR : R.PosSemidef) :
    frobeniusSq (directSqrt R) = (Matrix.trace R).re := by
  rw [directSqrt, frobeniusSq_realign, frobeniusSq_cfc_sqrt_eq_trace R hR]

theorem directSqrt_linear_difference (R : Matrix (P × Q) (P × Q) ℂ) (r : ℝ) :
    frobeniusSq (directSqrt R - Realignment.realign (((Real.sqrt r : ℝ) : ℂ) • R)) =
      sqrtError R r := by
  change frobeniusSq (Realignment.realign
    (cfc Real.sqrt R - ((Real.sqrt r : ℝ) : ℂ) • R)) = _
  exact frobeniusSq_realign _
end DirectSqrt

section TwoCopyProbability
variable {I : Type*} {Ω P Q : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

/-- The exact first moment, the two-copy purity and the cut-rank bound
alone give normalization and the square-root-to-linear comparison. -/
theorem directSqrt_normalization_and_linear_probability
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I)
    (R : (i : I) → Ω i → Matrix (P i × Q i) (P i × Q i) ℂ)
    (r δ : I → ℝ) (hr : ∀ i, 0 < r i) (hδ : Tendsto δ l (𝓝 0))
    (hR : ∀ i, Measurable (R i)) (hPSD : ∀ i x, (R i x).PosSemidef)
    (hrank : ∀ i x, ((R i x).rank : ℝ) ≤ r i)
    (hF : ∀ i, Integrable (fun x => frobeniusSq (R i x)) (μ i))
    (hT : ∀ i, Integrable (fun x => (Matrix.trace (R i x)).re) (μ i))
    (hmean : ∀ i, (∫ x, (Matrix.trace (R i x)).re ∂μ i) = 1)
    (hpurity : ∀ i, r i * (∫ x, frobeniusSq (R i x) ∂μ i) ≤ 1 + δ i) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |frobeniusSq (directSqrt (R i x)) - 1|}) l (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (directSqrt (R i x) -
        Realignment.realign (((Real.sqrt (r i) : ℝ) : ℂ) • R i x))}) l (𝓝 0)) := by
  have hsqrtInt (i : I) := sqrt_error_integrable (μ i) (R i) (hR i) (hPSD i)
    (r i) (hr i) (hrank i) (hF i) (hT i)
  have hsqrtBound (i : I) := sqrt_error_expected_le (μ i) (R i) (hR i) (hPSD i)
    (r i) (δ i) (hr i) (hrank i) (hF i) (hT i) (hmean i) (hpurity i)
  have hsqrtMean : Tendsto (fun i => ∫ x, sqrtError (R i x) (r i) ∂μ i) l (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => frobeniusSq_nonneg _)) hsqrtBound hδ
  constructor
  · intro ε hε
    have hbound (i : I) : (μ i).real {x | ε < |frobeniusSq (directSqrt (R i x)) - 1|} ≤
        δ i / ε ^ 2 := by
      simp_rw [directSqrt_frobeniusSq _ (hPSD i _)]
      have hi := trace_variance_integrable (μ i) (R i) (fun x => (hPSD i x).isHermitian)
        (r i) (hrank i) (hF i) (hT i)
      have hb := trace_variance_expected_le (μ i) (R i) (fun x => (hPSD i x).isHermitian)
        (r i) (δ i) (hrank i) (hF i) (hT i) (hmean i) (hpurity i)
      apply measure_gt_le_bound_div (μ i) (fun x => |(Matrix.trace (R i x)).re - 1|)
        2 ε (δ i) (fun _ => abs_nonneg _) _ hε _
      · simpa only [sq_abs] using hi
      · simpa only [sq_abs] using hb
    exact squeeze_zero (fun _ => measureReal_nonneg) hbound (by simpa using hδ.div_const (ε ^ 2))
  · apply difference_probability_of_mean_square μ l
      (fun i x => directSqrt (R i x))
      (fun i x => Realignment.realign (((Real.sqrt (r i) : ℝ) : ℂ) • R i x))
    · intro i
      simpa only [directSqrt_linear_difference] using hsqrtInt i
    · simpa only [directSqrt_linear_difference] using hsqrtMean
end TwoCopyProbability

variable {V E : Type*} [Fintype V] [Fintype E]

theorem scalar_integral_eq_tensor (ends : E → V × V) (d : E → ℕ)
    (f : ((v : V) → LocalIndex ends d v → Bool → ℝ) → ℝ) :
    (∫ y, f (unflattenTensor y) ∂productGaussian (ScalarIndex (LocalIndex ends d))) =
      ∫ x, f x ∂tensorEnsemble (LocalIndex ends d) := by
  exact (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends d)).symm _ _ from
    unflattenTensor_measurePreserving).integral_comp' f

theorem scalar_integrable_of_tensor (ends : E → V × V) (d : E → ℕ)
    (f : ((v : V) → LocalIndex ends d v → Bool → ℝ) → ℝ)
    (hf : Integrable f (tensorEnsemble (LocalIndex ends d))) :
    Integrable (fun y => f (unflattenTensor y))
      (productGaussian (ScalarIndex (LocalIndex ends d))) := by
  exact (unflattenTensor_measurePreserving.integrable_comp hf.aestronglyMeasurable).mpr hf

theorem normalizedRaw_trace_eq_retained
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (Matrix.trace (normalizedRaw ends d (bulk boundary) region x)).re =
      (Matrix.trace (normalizedRawDensity ends d boundary x)).re := by
  unfold normalizedRaw
  rw [rawPhysical_eq_submatrix, Matrix.trace_smul, trace_submatrix_equiv, hretain]
  simp only [normalizedRawDensity, Matrix.trace_smul]

theorem normalizedRaw_frobeniusSq_eq_retained
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    frobeniusSq (normalizedRaw ends d (bulk boundary) region x) =
      frobeniusSq (normalizedRawDensity ends d boundary x) := by
  unfold normalizedRaw
  rw [rawPhysical_eq_submatrix]
  change frobeniusSq
    ((((CenteredNetworkNormalization.bondDimension d)⁻¹ : ℂ) •
      NetworkReplicaDualMatrix.rawDensity ends d (bulk boundary) (retainRegion region) x).submatrix
      (retainedEquiv region (fun t => LocalIndex ends d t.val))
      (retainedEquiv region (fun t => LocalIndex ends d t.val))) = _
  rw [frobeniusSq_submatrix, hretain]
  rfl

theorem physical_trace_integrable
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary) :
    Integrable (fun y : ScalarIndex (LocalIndex ends d) → ℝ =>
      (Matrix.trace (normalizedRaw ends d (bulk boundary) region (unflattenTensor y))).re)
      (productGaussian (ScalarIndex (LocalIndex ends d))) := by
  simp_rw [normalizedRaw_trace_eq_retained ends d boundary region hretain]
  exact scalar_integrable_of_tensor ends d _
    (CanonicalTwoCopy.normalizedRaw_trace_integrable ends d boundary).re

theorem physical_frobenius_integrable
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary) :
    Integrable (fun y : ScalarIndex (LocalIndex ends d) → ℝ =>
      frobeniusSq (normalizedRaw ends d (bulk boundary) region (unflattenTensor y)))
      (productGaussian (ScalarIndex (LocalIndex ends d))) := by
  simp_rw [normalizedRaw_frobeniusSq_eq_retained ends d boundary region hretain]
  exact scalar_integrable_of_tensor ends d _
    (CanonicalTwoCopy.normalizedRaw_frobenius_integrable ends d boundary)

theorem expected_physical_trace
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary) (hd : ∀ e, 0 < d e) :
    (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
      (Matrix.trace (normalizedRaw ends d (bulk boundary) region (unflattenTensor y))).re
        ∂productGaussian (ScalarIndex (LocalIndex ends d))) = 1 := by
  simp_rw [normalizedRaw_trace_eq_retained ends d boundary region hretain]
  rw [scalar_integral_eq_tensor ends d (fun x => (Matrix.trace (normalizedRawDensity ends d boundary x)).re)]
  have HIR := integral_re (CanonicalTwoCopy.normalizedRaw_trace_integrable ends d boundary)
  simp only [RCLike.re_eq_complex_re] at HIR
  rw [HIR,
    CanonicalTwoCopy.expected_normalizedRaw_trace ends d hd boundary, Complex.one_re]

theorem scaled_physical_purity_bound
    (ends : E → V × V) (d : E → ℕ) (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    (w : E → ℝ) (g χ : ℝ) (hχ : 1 ≤ χ) (hχpos : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U) :
    χ ^ Triway.cutCost ends w base *
      (∫ y : ScalarIndex (LocalIndex ends d) → ℝ,
        frobeniusSq (normalizedRaw ends d (bulk boundary) region (unflattenTensor y))
          ∂productGaussian (ScalarIndex (LocalIndex ends d))) ≤
      1 + (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) *
        χ ^ (-g) := by
  simp_rw [normalizedRaw_frobeniusSq_eq_retained ends d boundary region hretain]
  rw [scalar_integral_eq_tensor ends d (fun x => frobeniusSq (normalizedRawDensity ends d boundary x))]
  exact CanonicalTwoCopy.scaled_normalizedRaw_purity_bound ends d boundary base hb
    w g χ hχ hχpos hd hgap

/-- The algebraic cut factorization gives the raw reduced state's rank.
No estimate on either cut Gram matrix is used. -/
theorem normalizedRaw_rank_flat
    (ends : E → V × V) (d : E → ℕ) (active base : V → Bool)
    (region : Terminal active → Triway.Region)
    (hs : ∀ t : Terminal active, base t.val = retainRegion region t)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (y : ScalarIndex (LocalIndex ends d) → ℝ) :
    ((normalizedRaw ends d active region (unflattenTensor y)).rank : ℝ) ≤
      χ ^ Triway.cutCost ends w base := by
  letI : Fintype (HalfInput ends d active base) := Fintype.ofFinite _
  letI : Fintype (HalfInput ends d active (CutGramComplement.complement base)) := Fintype.ofFinite _
  letI : DecidableEq (HalfInput ends d active base) := Classical.decEq _
  letI : DecidableEq (HalfInput ends d active (CutGramComplement.complement base)) := Classical.decEq _
  letI : Fintype (HalfOutput ends d active base) := Fintype.ofFinite _
  letI : Fintype (HalfOutput ends d active (CutGramComplement.complement base)) := Fintype.ofFinite _
  let T := groupedFactor ends d active base region hs y
  let R := normalizedRaw ends d active region (unflattenTensor y)
  let r := χ ^ Triway.cutCost ends w base
  have hr : 0 < r := Real.rpow_pos_of_pos hχ _
  have hGram : T * Tᴴ = (r : ℂ) • R :=
    groupedFactor_gram_flat ends d active base region hs w χ hχ hd y
  have he : R = ((r : ℂ)⁻¹) • (T * Tᴴ) := by
    rw [hGram, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
  have H : R.rank ≤ Fintype.card (HalfInput ends d active base) := by
    rw [he]
    exact (rank_smul_le _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
  have H' : (R.rank : ℝ) ≤ (Fintype.card (HalfInput ends d active base) : ℝ) := by
    exact_mod_cast H
  exact H'.trans_eq (input_card_eq_rpow ends d active base w χ hχ hd)

/-- The canonical `m=n=1` reflected entropy, proved directly from the
one- and two-copy Gaussian normalization, the square-root comparison, and the
centered fourth-moment/rank sandwich. The hypotheses are graph data only. -/
theorem canonical_network_vonNeumann_limit
    {I : Type*}
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (base : V → Bool) (hw : ∀ e, 0 < w e)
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
        (terminalRegion (bulk (outerBoundary A B C)) A B) 1)
      (2 * internalMinimum ends w A B base) ∧
    ProbabilityAndMeanLimit (fun i => GaussianHaarTensor.tensorHaar
      (fun v : NetworkHaarEntropy.Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarVonNeumann ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) 1)
      (2 * internalMinimum ends w A B base) := by
  letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
    fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
  let boundary := outerBoundary A B C
  let active := bulk boundary
  let region := terminalRegion active A B
  let R := fun i y => normalizedRaw ends (d i) active region (unflattenTensor y)
  let F := fun i y => directSqrt (R i y)
  let L := fun i y => scaledRaw (χ i) (Triway.cutCost ends w base) ends (d i) active region (unflattenTensor y)
  let D := fun i y => scaledCoefficient (χ i) (Triway.cutCost ends w base)
    ends (d i) active base region (unflattenTensor y)
  have hχpos : ∀ i, 0 < χ i := fun i => zero_lt_one.trans (hχone i)
  have hr : retainRegion region = retain boundary := retain_terminalRegion A B C
  have hs : ∀ t : Terminal active, base t.val = retainRegion region t :=
    retained_terminal_match boundary base hb region hr
  obtain ⟨g, hg, hgap⟩ := FiniteCutGap.exists_boolean_boundary_positive_gap
    boundary (Triway.cutCost ends w) base hmin hunique
  let K2 : ℝ := (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ)
  have hδ : Tendsto (fun i => K2 * χ i ^ (-g)) l (𝓝 0) := by
    simpa only [mul_zero] using (((tendsto_rpow_neg_atTop hg).comp hχ).const_mul K2)
  have hcopy := directSqrt_normalization_and_linear_probability
    (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l R
    (fun i => χ i ^ Triway.cutCost ends w base) (fun i => K2 * χ i ^ (-g))
    (fun i => Real.rpow_pos_of_pos (hχpos i) _) hδ
    (fun i => CanonicalPhysicalObservable.normalizedRaw_flat_measurable ends (d i) active region)
    (fun i y => CanonicalPhysicalObservable.normalizedRaw_posSemidef ends (d i) active region (unflattenTensor y))
    (fun i y => normalizedRaw_rank_flat ends (d i) active base region hs w (χ i) (hχpos i) (hd i) y)
    (fun i => physical_frobenius_integrable ends (d i) boundary region hr)
    (fun i => physical_trace_integrable ends (d i) boundary region hr)
    (fun i => expected_physical_trace ends (d i) boundary region hr
      (bond_pos_of_flat (d i) w (χ i) (hχpos i) (hd i)))
    (fun i => scaled_physical_purity_bound ends (d i) boundary base hb region hr
      w g (χ i) (hχone i).le (hχpos i) (hd i) hgap)
  have hlinear (i : I) (y : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
      Realignment.realign (((Real.sqrt (χ i ^ Triway.cutCost ends w base) : ℝ) : ℂ) • R i y) = L i y := by
    have he : Real.sqrt (χ i ^ Triway.cutCost ends w base) = χ i ^ (Triway.cutCost ends w base / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hχpos i).le]
      congr 1
      ring
    rw [he]
    rfl
  have hCL : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {y |
        ε < frobeniusNorm (F i y - L i y)}) l (𝓝 0) := by
    simpa only [hlinear] using hcopy.2
  have hLD := scaledRaw_comparison_probability_zero ends boundary base hb region hr w g hg hgap
    l χ hχ (fun i => (hχone i).le) d hd
  have hcompare := comparison_normalization_and_relative
    (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l F L D hcopy.1 hCL hLD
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
    fun i => CanonicalPhysicalObservable.directSqrt_measurable ends (d i) active region
  have hFne : ∀ i, ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends (d i))), F i y ≠ 0 :=
    fun i => CanonicalPhysicalObservable.directSqrt_flat_ae_ne_zero ends (d i) w (χ i)
      (hχpos i) (hd i) active region
  have hDne : ∀ i, ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends (d i))), D i y ≠ 0 :=
    fun i => scaledCoefficient_flat_ae_ne_zero (χ i) _ (hχpos i) ends (d i)
      boundary base hb region hr w (hd i)
  obtain ⟨S, hgeometry, hcost⟩ := exists_base_cutGeometry ends w A B C hAB hABC hA hB hC
    base (fun e => (hw e).le) hb hmin
  have hcut : FlowExistence.cutCapacity ends w (regionSet base) = Triway.cutCost ends w base := by
    rw [cutCapacity_eq_cutCost, setRegion_regionSet]
  have hcenter : UnequalReplicaEnsemble.centerMask (regionSet base) = base := by
    funext v
    cases hv : base v <;> simp [UnequalReplicaEnsemble.centerMask, mem_regionSet, hv]
  have hmoment : ∀ᶠ i in l,
      (∫ y : ScalarIndex (LocalIndex ends (d i)) → ℝ, singularMoment (D i y) 4
        ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) ≤
          (((4 : ℕ).factorial : ℝ) ^ Fintype.card V) *
            χ i ^ (-(2 * internalMinimum ends w A B base)) := by
    apply Eventually.of_forall
    intro i
    have H := CenteredNetworkSingletonMoment.scaledCoefficient_fourth_moment_upper
      ends (d i) w A B C (regionSet base) S hgeometry (χ i) (hχone i).le (hd i)
    have he := congrArg (fun active : V → Bool =>
      ∫ y : ScalarIndex (LocalIndex ends (d i)) → ℝ,
        singularMoment (scaledCoefficient (χ i) (Triway.cutCost ends w base)
          ends (d i) active base (terminalRegion active A B) (unflattenTensor y)) 4
            ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) (bulk_outerBoundary A B C)
    dsimp only at he
    rw [he]
    simpa only [hcut, hcost, hcenter] using H
  have H := limits_of_fourth_moment_comparison
    (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ hχone hχ F D
    (2 * internalMinimum ends w A B base) (((4 : ℕ).factorial : ℝ) ^ Fintype.card V)
    (boundaryDimensionPower ends w active region)
    (by positivity) (boundaryDimensionPower_nonneg ends w (fun e => (hw e).le) active region)
    hrank (fun i => scaledCoefficient_flat_singularMoment_integrable ends (d i) active base region
      (χ i) _ 4 (by norm_num)) hmoment hcompare.1 hFmeas hFne hDne
    (fun i => (boundary_card_flat ends (d i) w active region (χ i) (hχpos i) (hd i)).le) hcompare.2
  have HE (i : I) (y : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
      gaussianVonNeumann ends (d i) active region 1 y = DensityEntropy.vonNeumann (F i y) := by
    exact CanonicalPhysicalObservable.gaussianVonNeumann_eq_directSqrt ends (d i) active region
      (CanonicalTwoCopy.bondDimension_pos (d i) (bond_pos_of_flat (d i) w (χ i) (hχpos i) (hd i))) y
  have HG : ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianVonNeumann ends (d i) active region 1)
      (2 * internalMinimum ends w A B base) := by
    simpa only [ProbabilityAndMeanLimit, ← HE] using H
  refine ⟨HG, ?_⟩
  constructor
  · intro ε hε
    apply (HG.1 ε hε).congr'
    filter_upwards [] with i
    exact gaussian_haar_vonNeumann_bad_event_eq ends (d i) active region 1 (χ i) _ ε (by norm_num)
  · apply HG.2.congr'
    filter_upwards [] with i
    exact gaussian_haar_vonNeumann_mean_error_eq ends (d i) active region 1 (χ i) _ (by norm_num)

#print axioms difference_probability_of_mean_square
#print axioms comparison_normalization_and_relative
#print axioms normalizedRaw_rank_flat
#print axioms normalizedRaw_trace_eq_retained
#print axioms normalizedRaw_frobeniusSq_eq_retained
#print axioms directSqrt_frobeniusSq
#print axioms directSqrt_linear_difference
#print axioms directSqrt_normalization_and_linear_probability
#print axioms scalar_integral_eq_tensor
#print axioms scalar_integrable_of_tensor
#print axioms physical_trace_integrable
#print axioms physical_frobenius_integrable
#print axioms expected_physical_trace
#print axioms scaled_physical_purity_bound
#print axioms canonical_network_vonNeumann_limit
end
end ReflectedEntropy.CanonicalNetworkVonNeumann
