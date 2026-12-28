import WedgeVonNeumann
/-! # The error stays bounded as the index tends to one from the right -/
namespace ReflectedEntropy.WedgeTight
open WedgeEndpoint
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


theorem squeeze_tight {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : I) → Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    {l : Filter I} {χ : I → ℝ} {f g h : (i : I) → Ω i → ℝ} {L : ℝ}
    (hf : BoundedError μ l χ f L) (hh : BoundedError μ l χ h L)
    (hord : ∀ᶠ i in l, ∀ x, f i x ≤ g i x ∧ g i x ≤ h i x) :
    BoundedError μ l χ g L := by
  intro ε hε
  obtain ⟨a,ha,hf'⟩ := hf (ε/2) (by linarith)
  obtain ⟨b,hb,hh'⟩ := hh (ε/2) (by linarith)
  refine ⟨a+b,by positivity,?_⟩
  filter_upwards [hf',hh',hord] with i hlo hhi hi
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hlo hhi).trans (by linarith)))
  intro x hx
  obtain ⟨h1,h2⟩ := hi x
  simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
  by_contra! h
  have u := abs_le.mp h.1
  have v := abs_le.mp h.2
  exact (not_le_of_gt hx) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Both ensembles, any fixed positive power, arbitrary joint scaling from the right. -/
theorem joint_network_tight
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
    BoundedError (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m (n i))
      (2 * internalMinimum ends w A B base) ∧
    BoundedError (fun i => GaussianHaarTensor.tensorHaar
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
  have lo := network_tight_triway ends w A B C hAB hABC hA hB hC base m k
    hm hk hw hb hmin hunique l χ hχone hχ d hd
  rw [hk'] at lo
  have hi := network_tight_vonNeumann ends w A B C hAB hABC
    hA hB hC base m hm hw hb hmin hunique l χ hχone hχ d hd
  constructor
  · apply squeeze_tight lo.1 hi.1
    filter_upwards [hn, hlim.eventually_lt_const hk] with i h1 h2
    intro x
    unfold gaussianEntropy NetworkVonNeumannHaar.gaussianVonNeumann
      HaarReflectedEntropy.reflectedEntropy HaarVonNeumann.reflectedVonNeumann
    exact sandwich _ h1 h2.le
  · apply squeeze_tight lo.2 hi.2
    filter_upwards [hn, hlim.eventually_lt_const hk] with i h1 h2
    intro x
    unfold haarEntropy NetworkVonNeumannHaar.haarVonNeumann
      HaarReflectedEntropy.reflectedEntropy HaarVonNeumann.reflectedVonNeumann
    exact sandwich _ h1 h2.le


#print axioms squeeze_tight
#print axioms joint_network_tight
end
end ReflectedEntropy.WedgeTight
