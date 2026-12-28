import WedgePhysical
import WedgeGeometric

/-! # End-to-end ordinary-network reflected entropy for real n > 1

The Taylor moment estimate bounds entropy below. The open network
overlap bounds it above, without a scalar small-ball hypothesis.
-/
namespace ReflectedEntropy.WedgeTight
noncomputable section
open NetworkTriwayEnvelope Triway FiniteCutGap OrdinaryNetworkEntropy
open Matrix MeasureTheory Filter TensorContractions TensorNetworkWick NetworkReplicaGraph
  GaussianMoments NetworkPolynomial NetworkReplicaPhysicalCorrelation NetworkReplicaTaylorCorrelation
  NetworkReplicaDualEnsemble NetworkComponentGeometry NetworkFiniteOptimization NetworkReplicaDimensions
  GraphBoundarySewing NetworkHaarEntropy NetworkEntropyLimit PhysicalTaylorPrimary
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [Fintype E]

theorem combine_bounds {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : I) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter I} {χ : I → ℝ} {f : (i : I) → Ω i → ℝ}
    (F n : ℝ) (hn : 1 < n) (hc : ∀ i, 1 < χ i)
    (hlo : LowerBound μ l χ f (F/(n-1)))
    (hi : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun i => (μ i).real {y | Real.exp ((1-n)*f i y) <
        (1-ε)^n * χ i ^ (-F)}) l (𝓝 0)) :
    BoundedError μ l χ f (F/(n-1)) := by
  intro ε he
  obtain ⟨b,hb,low⟩ := hlo _ (half_pos he)
  let q := 1 - Real.exp (-1)
  have hq : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hq' : q < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht := (hi q hq hq').eventually_lt_const (half_pos he)
  have h1 : 0 < n-1 := by linarith
  have h2 : 0 < n/(n-1) := div_pos (by linarith) h1
  refine ⟨b + n/(n-1),by positivity,?_⟩
  filter_upwards [low,ht] with i hlow hhigh
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hlow hhigh.le).trans (le_of_eq (add_halves ε))))
  intro x hx
  simp only [Set.mem_union, Set.mem_setOf_eq] at hx ⊢
  by_contra! bad
  have hχ := zero_lt_one.trans (hc i)
  have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hq') n)
      (Real.rpow_pos_of_pos hχ (-F))) bad.2
  rw [Real.log_mul (Real.rpow_pos_of_pos (sub_pos.mpr hq') n).ne'
      (Real.rpow_pos_of_pos hχ _).ne',Real.log_rpow (sub_pos.mpr hq'),Real.log_rpow hχ,
    show 1-q = Real.exp (-1) by unfold q;ring,Real.log_exp,Real.log_exp] at h
  apply not_le_of_gt hx
  refine abs_le.mpr ⟨by linarith [bad.1], ?_⟩
  apply le_trans _ (show n/(n-1) ≤ b+n/(n-1) by linarith)
  rw [div_mul_eq_mul_div,sub_le_iff_le_add,← add_div,le_div_iff₀ h1]
  linarith

theorem network_tight_triway
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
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
    BoundedError (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      ((triwayMinimum ends w A B C n - n * cutCost ends w base) / (n - 1)) ∧
    BoundedError (fun i => GaussianHaarTensor.tensorHaar
      (fun v : Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      ((triwayMinimum ends w A B C n - n * cutCost ends w base) / (n - 1)) := by
  letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
    fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
  have hlow := physical_lower ends w A B C hAB hABC hA hB hC
    (minimizingRegion ends w A B C base n) base (internalMinimum ends w A B) m n hm hn
    (minimizingRegion_geometry ends w A B C base n hn hw hb hmin hunique) l χ hχone hχ d hd
  rw [replica_envelope_eq_triwayMinimum ends w A B C base n hn.le] at hlow
  have HG := combine_bounds _ n hn hχone hlow
    (WedgeOverlap.geometric_moment_lower ends w A B C hAB hABC base m n hm hn
      hw hb hmin hunique l χ hχone hχ d hd)
  refine ⟨HG,?_⟩
  intro ε he
  obtain ⟨C',hC',H⟩ := HG ε he
  refine ⟨C',hC',?_⟩
  filter_upwards [H] with i hi
  let active := bulk (outerBoundary A B C)
  let region := terminalRegion active A B
  have heq := gaussian_haar_bad_event_eq ends (d i) active region m n (Real.exp 1)
    ((triwayMinimum ends w A B C n - n * cutCost ends w base)/(n-1) * Real.log (χ i)) C' hm.le hn
  simp only [Real.log_exp,div_one,active,region] at heq
  rwa [← heq]

#print axioms combine_bounds
#print axioms network_tight_triway
end
end ReflectedEntropy.WedgeTight
