import OrdinaryNetworkEntropy
import WeightedTriway

/-! # The actual weighted triway minimum equals the nested replica envelope

An outer Boolean region and an internal Boolean partition determine a genuine
three-color vertex assignment. Conversely every three-color assignment supplies
such a pair. The equality of attained minima follows from these constructions;
neither optimization inequality is supplied as a hypothesis.
-/
namespace ReflectedEntropy.NetworkTriwayEnvelope
noncomputable section
open Triway RegionRestriction FiniteCutGap NetworkComponentGeometry
  NetworkFiniteOptimization WeightedTriway OrdinaryNetworkEntropy NetworkEntropyLimit
  TensorContractions TensorNetworkWick NetworkReplicaGraph GaussianMoments NetworkPolynomial
  NetworkHaarEntropy GraphBoundarySewing NetworkReplicaDualEnsemble
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V E I : Type*} [Fintype V] [Fintype E]

/-- The actual terminal constraints for a three-region partition. -/
def triwayBoundary (A B C : Finset V) (v : V) : Option Region :=
  if v ∈ A then some Region.A else if v ∈ B then some Region.B
  else if v ∈ C then some Region.C else none

def splitColor (u p : Bool) : Region :=
  if u then if p then Region.A else Region.B else Region.C

def joinOuter (c : Region) : Bool := if c = Region.C then false else true
def joinInner (c : Region) : Bool := if c = Region.A then true else false

theorem split_join (c : Region) : splitColor (joinOuter c) (joinInner c) = c := by
  cases c <;> rfl

theorem split_feasible (A B C : Finset V) (U P : V → Bool)
    (hU : BooleanBoundaryFeasible (outerBoundary A B C) U)
    (hP : BooleanBoundaryFeasible (internalBoundary A B) P) :
    TriwayFeasible (triwayBoundary A B C) (fun v => splitColor (U v) (P v)) := by
  intro v c hc
  by_cases hA : v ∈ A
  · have hu := hU v true (by simp [outerBoundary, hA])
    have hp := hP v true (by simp [internalBoundary, hA])
    simpa [triwayBoundary, hA, splitColor, hu, hp] using hc
  · by_cases hB : v ∈ B
    · have hu := hU v true (by simp [outerBoundary, hB])
      have hp := hP v false (by simp [internalBoundary, hA, hB])
      simpa [triwayBoundary, hA, hB, splitColor, hu, hp] using hc
    · by_cases hC : v ∈ C
      · have hu := hU v false (by simp [outerBoundary, hA, hB, hC])
        simpa [triwayBoundary, hA, hB, hC, splitColor, hu] using hc
      · simp [triwayBoundary, hA, hB, hC] at hc

theorem join_feasible (A B C : Finset V) (label : V → Region)
    (hl : TriwayFeasible (triwayBoundary A B C) label) :
    BooleanBoundaryFeasible (outerBoundary A B C) (joinOuter ∘ label) ∧
    BooleanBoundaryFeasible (internalBoundary A B) (joinInner ∘ label) := by
  have hA : ∀ v, v ∈ A → label v = Region.A := by
    intro v hv
    exact hl v Region.A (by simp [triwayBoundary, hv])
  have hB : ∀ v, v ∉ A → v ∈ B → label v = Region.B := by
    intro v ha hb
    exact hl v Region.B (by simp [triwayBoundary, ha, hb])
  have hC : ∀ v, v ∉ A → v ∉ B → v ∈ C → label v = Region.C := by
    intro v ha hb hc
    exact hl v Region.C (by simp [triwayBoundary, ha, hb, hc])
  constructor
  · intro v b hb
    by_cases ha : v ∈ A
    · simpa [outerBoundary, ha, Function.comp_apply, hA v ha, joinOuter] using hb.symm
    · by_cases hbb : v ∈ B
      · simpa [outerBoundary, hbb, Function.comp_apply, hB v ha hbb, joinOuter] using hb.symm
      · by_cases hc : v ∈ C
        · simpa [outerBoundary, ha, hbb, hc, Function.comp_apply, hC v ha hbb hc,
            joinOuter] using hb.symm
        · simp [outerBoundary, ha, hbb, hc] at hb
  · intro v b hb
    by_cases ha : v ∈ A
    · simpa [internalBoundary, ha, Function.comp_apply, hA v ha, joinInner] using hb.symm
    · by_cases hbb : v ∈ B
      · simpa [internalBoundary, ha, hbb, Function.comp_apply, hB v ha hbb,
          joinInner] using hb.symm
      · simp [internalBoundary, ha, hbb] at hb

theorem edge_split_cost (n w : ℝ) (u v p q : Bool) :
    edgeReplicaCost n w (splitColor u p) (splitColor v q) =
      n * edgeCutCost w u v + 2 * (n - 1) * edgeInternalCost w u v p q := by
  cases u <;> cases v <;> cases p <;> cases q <;>
    simp [edgeReplicaCost, splitColor, edgeCutCost, edgeInternalCost] <;> ring

theorem split_cost (ends : E → V × V) (w : E → ℝ) (n : ℝ) (U P : V → Bool) :
    replicaTriwayCost ends w n (fun v => splitColor (U v) (P v)) =
      n * cutCost ends w U + 2 * (n - 1) * internalCutCost ends w U P := by
  simp only [replicaTriwayCost, cutCost, internalCutCost, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e _ => edge_split_cost n (w e) _ _ _ _)

theorem join_cost (ends : E → V × V) (w : E → ℝ) (n : ℝ) (label : V → Region) :
    replicaTriwayCost ends w n label =
      n * cutCost ends w (joinOuter ∘ label) +
        2 * (n - 1) * internalCutCost ends w (joinOuter ∘ label) (joinInner ∘ label) := by
  have h := split_cost ends w n (joinOuter ∘ label) (joinInner ∘ label)
  simpa only [Function.comp_apply, split_join] using h

/-- An attained weighted triway minimizer over actual vertex colorings. -/
def minimizingTriway (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (n : ℝ) : V → Region :=
  Classical.choose (exists_replica_triway_minimum ends w n (triwayBoundary A B C))

def triwayMinimum (ends : E → V × V) (w : E → ℝ) (A B C : Finset V) (n : ℝ) : ℝ :=
  replicaTriwayCost ends w n (minimizingTriway ends w A B C n)

theorem triwayMinimum_spec (ends : E → V × V) (w : E → ℝ)
    (A B C : Finset V) (n : ℝ) :
    TriwayFeasible (triwayBoundary A B C) (minimizingTriway ends w A B C n) ∧
      ∀ label, TriwayFeasible (triwayBoundary A B C) label →
        triwayMinimum ends w A B C n ≤ replicaTriwayCost ends w n label :=
  Classical.choose_spec (exists_replica_triway_minimum ends w n (triwayBoundary A B C))

/-- The nested outer-region/internal-cut envelope is exactly the weighted
triway minimum minus the outer-cut normalization. This finite graph identity
needs no unique minimizer and no sign condition on edge weights. -/
theorem replica_envelope_eq_triwayMinimum (ends : E → V × V) (w : E → ℝ)
    (A B C : Finset V) (base : V → Bool) (n : ℝ) (hn : 1 ≤ n) :
    replicaCost n
      (cutCost ends w (minimizingRegion ends w A B C base n) - cutCost ends w base)
      (internalMinimum ends w A B (minimizingRegion ends w A B C base n)) =
      triwayMinimum ends w A B C n - n * cutCost ends w base := by
  let U := minimizingRegion ends w A B C base n
  let L := minimizingTriway ends w A B C n
  have hU := minimizingRegion_spec ends w A B C base n
  have hL := triwayMinimum_spec ends w A B C n
  have hcoef : 0 ≤ 2 * (n - 1) := by linarith
  apply le_antisymm
  · have hf := join_feasible A B C L hL.1
    have ho := hU.2 (joinOuter ∘ L) hf.1
    have hi := (internalMinimum_spec ends w A B (joinOuter ∘ L)).2 (joinInner ∘ L) hf.2
    have hm := mul_le_mul_of_nonneg_left hi hcoef
    have hc := join_cost ends w n L
    change replicaTriwayCost ends w n L = _ at hc
    change _ ≤ replicaTriwayCost ends w n L - n * cutCost ends w base
    dsimp only [replicaCost] at ho ⊢
    linarith
  · obtain ⟨P, hp, he⟩ := (internalMinimum_spec ends w A B U).1
    have hf := split_feasible A B C U P hU.1 hp
    have hm := hL.2 _ hf
    rw [split_cost, he] at hm
    change _ ≤ replicaCost n (cutCost ends w U - cutCost ends w base)
      (internalMinimum ends w A B U)
    dsimp only [replicaCost]
    linarith

theorem entropyCoefficient_eq_triwayMinimum (ends : E → V × V) (w : E → ℝ)
    (A B C : Finset V) (base : V → Bool) (n : ℝ) (hn : 1 ≤ n) :
    entropyCoefficient ends w A B C base n =
      (triwayMinimum ends w A B C n - n * cutCost ends w base) / (n - 1) := by
  unfold entropyCoefficient
  rw [replica_envelope_eq_triwayMinimum ends w A B C base n hn]

/-- The physical entropy theorem in the paper's explicit weighted-triway form.
The minimum is over actual three-color vertex partitions with terminal pins;
its pair tensions are `2 * (n - 1), n, n`. -/
theorem ordinary_network_entropy_limit_triway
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
    ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      ((triwayMinimum ends w A B C n - n * cutCost ends w base) / (n - 1)) ∧
    ProbabilityAndMeanLimit (fun i => GaussianHaarTensor.tensorHaar
      (fun v : Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      ((triwayMinimum ends w A B C n - n * cutCost ends w base) / (n - 1)) := by
  simpa only [entropyCoefficient_eq_triwayMinimum ends w A B C base n hn.le] using
    ordinary_network_entropy_limit ends w A B C hAB hABC hA hB hC base m n hm hn
      hw hb hmin hunique l χ hχone hχ d hd

#print axioms split_join
#print axioms split_feasible
#print axioms join_feasible
#print axioms edge_split_cost
#print axioms split_cost
#print axioms join_cost
#print axioms triwayMinimum_spec
#print axioms replica_envelope_eq_triwayMinimum
#print axioms entropyCoefficient_eq_triwayMinimum
#print axioms ordinary_network_entropy_limit_triway
end
end ReflectedEntropy.NetworkTriwayEnvelope
