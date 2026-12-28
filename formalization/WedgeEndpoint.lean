import WedgeMinimum
import OrdinaryNetworkVonNeumann
import CandidateRenyiBounds

/-! # Reflected entropy as the index tends to one from above -/
namespace ReflectedEntropy.WedgeEndpoint
noncomputable section
open Triway RegionRestriction FiniteCutGap NetworkComponentGeometry
  NetworkFiniteOptimization NetworkTriwayEnvelope NetworkEntropyLimit
  TensorContractions TensorNetworkWick NetworkReplicaGraph GaussianMoments NetworkPolynomial
  NetworkHaarEntropy GraphBoundarySewing NetworkReplicaDualEnsemble
  Matrix MeasureTheory Filter FiniteRealReplica DensityEntropy ReflectedState
  VonNeumannMatrix CandidateRenyiBounds
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 20000
variable {V E I : Type*} [Fintype V] [Fintype E]

theorem sandwich {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (X : Matrix A B ℂ) {n k : ℝ} (hn : 1 < n) (hnk : n ≤ k) :
    renyi X k ≤ renyi X n ∧ renyi X n ≤ vonNeumann X := by
  by_cases h : X = 0
  · simp [h, PhysicalMatrixEntropy.renyi_zero k (by linarith),
      PhysicalMatrixEntropy.renyi_zero n (by linarith), vonNeumann_zero]
  have he := positiveSpectrum_pos X
  have hs := positiveSpectrum_sum X h
  refine ⟨renyi_mono_above_one _ _ he hs n k hn hnk, ?_⟩
  have hlim := (renyi_tendsto_spectralEntropy _ _ he hs).mono_left (nhdsGT_le_nhdsNE 0)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < n-1 by linarith))] with t ht ht'
  change 0 < t at ht
  change t < n - 1 at ht'
  exact renyi_mono_above_one _ _ he hs (1+t) n (by linarith) (by linarith)

def InProbability {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : I) → Measure (Ω i)) (l : Filter I) (χ : I → ℝ)
    (f : (i : I) → Ω i → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
    ε < |f i x / Real.log (χ i) - L|}) l (𝓝 0)

theorem squeeze {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : I) → Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    {l : Filter I} {χ : I → ℝ} {f g h : (i : I) → Ω i → ℝ} {L : ℝ}
    (hc : ∀ i, 1 < χ i)
    (hf : ProbabilityAndMeanLimit μ l χ f L) (hh : ProbabilityAndMeanLimit μ l χ h L)
    (hord : ∀ᶠ i in l, ∀ x, f i x ≤ g i x ∧ g i x ≤ h i x) :
    InProbability μ l χ g L := by
  intro ε hε
  have H := (hf.1 ε hε).add (hh.1 ε hε)
  rw [zero_add] at H
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ H
  filter_upwards [hord] with i hi
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro x hx
  obtain ⟨h1, h2⟩ := hi x
  have hp := (Real.log_pos (hc i)).le
  simp only [Set.mem_union, Set.mem_setOf_eq] at hx ⊢
  by_contra! bad
  exact (not_lt_of_ge (abs_le.mpr (show -ε ≤ g i x / Real.log (χ i) - L ∧
      g i x / Real.log (χ i) - L ≤ ε from
    ⟨(abs_le.mp bad.1).1.trans (sub_le_sub (div_le_div_of_nonneg_right h1 hp) le_rfl),
      (sub_le_sub (div_le_div_of_nonneg_right h2 hp) le_rfl).trans (abs_le.mp bad.2).2⟩))) hx

/-- Both ensembles, any fixed positive power, arbitrary joint scaling from the right. -/
theorem joint_network_limit
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (base : V → Bool) (m : ℝ) (hm : 0 < m)
    (hw : ∀ e, 0 < w e)
    (hb : BooleanBoundaryFeasible (outerBoundary A B C) base)
    (hmin : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w base ≤ cutCost ends w U)
    (hunique : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w U = cutCost ends w base → U = base)
    (l : Filter I) (n : I → ℝ) (hn : ∀ᶠ i in l, 1 < n i) (hlim : Tendsto n l (𝓝 1))
     (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Filter.Tendsto χ l Filter.atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e) :
    letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
      fun i v => NetworkReplicaDimensions.localIndex_nonempty_of_flat ends (d i) w
        (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
    InProbability (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m (n i))
      (2 * internalMinimum ends w A B base) ∧
    InProbability (fun i => GaussianHaarTensor.tensorHaar
      (fun v : Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m (n i))
      (2 * internalMinimum ends w A B base) := by
  letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
    fun i v => NetworkReplicaDimensions.localIndex_nonempty_of_flat ends (d i) w
      (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
  obtain ⟨δ, hδ, hconst⟩ := WedgeMinimum.interval ends w A B C base hw hb hmin hunique
  let k := 1 + δ/2
  have hk : 1 < k := by dsimp [k]; linarith
  have hk' := hconst k hk (by dsimp [k]; linarith)
  have lo := ordinary_network_entropy_limit_triway ends w A B C hAB hABC hA hB hC base m k
    hm hk hw hb hmin hunique l χ hχone hχ d hd
  rw [hk'] at lo
  have hi := OrdinaryNetworkVonNeumann.ordinary_network_vonNeumann_limit ends w A B C hAB hABC
    hA hB hC base m hm hw hb hmin hunique l χ hχone hχ d hd
  constructor
  · apply squeeze hχone lo.1 hi.1
    filter_upwards [hn, hlim.eventually_lt_const hk] with i h1 h2
    intro x
    unfold gaussianEntropy NetworkVonNeumannHaar.gaussianVonNeumann
      HaarReflectedEntropy.reflectedEntropy HaarVonNeumann.reflectedVonNeumann
    exact sandwich _ h1 h2.le
  · apply squeeze hχone lo.2 hi.2
    filter_upwards [hn, hlim.eventually_lt_const hk] with i h1 h2
    intro x
    unfold haarEntropy NetworkVonNeumannHaar.haarVonNeumann
      HaarReflectedEntropy.reflectedEntropy HaarVonNeumann.reflectedVonNeumann
    exact sandwich _ h1 h2.le

#print axioms sandwich
#print axioms squeeze
#print axioms joint_network_limit
end
end ReflectedEntropy.WedgeEndpoint
