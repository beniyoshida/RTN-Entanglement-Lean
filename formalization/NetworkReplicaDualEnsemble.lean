import CenteredNetworkDualReplica
import CenteredNetworkSingleton
import DualDiagramAsymptotics

/-! # Actual Gaussian dual observable and the unique leading graph diagram -/
namespace ReflectedEntropy.NetworkReplicaDualEnsemble
noncomputable section
open MeasureTheory Equiv Filter TensorContractions TensorNetworkWick
  CenteredNetworkSingleBlock CenteredNetworkSingleton DualDiagramAsymptotics SingletonMetric
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V E α β : Type*} [Fintype V] [Fintype E] [Fintype α] [Fintype β]

/-- Gaussian vertices are precisely the nonterminal vertices. -/
def bulk (boundary : V → Option Bool) (v : V) : Bool := (boundary v).isNone

/-- The actual AB/C terminal replica twists. -/
def twist (boundary : V → Option Bool) (full : Perm α) (v : V) : Perm α :=
  match boundary v with | none => 1 | some b => if b then full else 1

/-- The Gaussian dual survivor condition is exactly the actual graph
admissibility condition, including the distinguished-letter movement flag. -/
theorem survivor_iff_admissible (boundary : V → Option Bool) (region : V → Bool)
    (full : Perm α) (point : α) (hmoves : full point ≠ point)
    (hregion : FiniteCutGap.BooleanBoundaryFeasible boundary region)
    (tag : α → β) (c : β) (hfiber : ∀ r, tag r = c ↔ r = point)
    (label : V → Perm α) :
    (∀ v, CenteredNetworkDualReplica.allowed (bulk boundary) region tag c
      (twist boundary full) v (label v)) ↔
      admissible boundary region full point label := by
  classical
  have H (v : V) :
      CenteredNetworkDualReplica.allowed (bulk boundary) region tag c
        (twist boundary full) v (label v) ↔
      (decide (label v point ≠ point) = region v) ∧
        ∀ b, boundary v = some b → label v = if b then full else 1 := by
    unfold CenteredNetworkDualReplica.allowed bulk twist
    cases hb : boundary v with
    | none =>
      cases hr : region v <;>
        simp [dualAllowed, hr, preserves_singleton_iff tag c point hfiber]
    | some b =>
      have hr := hregion v b hb
      cases b <;> simp [hr, hmoves]
      · intro hl; rw [hl]; rfl
      · intro hl; rwa [hl]
  simp_rw [H]
  unfold admissible activeCut
  constructor
  · intro h
    exact ⟨funext (fun v => (h v).1), fun v => (h v).2⟩
  · intro h v
    exact ⟨congrFun h.1 v, h.2 v⟩

/-- The actual normalized Gaussian dual moment is the genuine finite
admissible diagram sum used by the graph uniqueness theorem. -/
theorem normalized_observable_eq_diagrams (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (region : V → Bool)
    (full : Perm α) (point : α) (hmoves : full point ≠ point)
    (hregion : FiniteCutGap.BooleanBoundaryFeasible boundary region)
    (tag : α → β) (c : β) (hfiber : ∀ r, tag r = c ↔ r = point)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, CenteredNetworkDualReplica.observable ends d (bulk boundary) region tag c
      (twist boundary full) x ∂tensorEnsemble (LocalIndex ends d)) /
        (∏ e, (d e : ℂ)^Fintype.card α) =
      ((∑ label ∈ diagrams boundary region full point,
        χ^(-PermutationCoarea.permutationEnergy ends w label) : ℝ) : ℂ) := by
  classical
  rw [CenteredNetworkDualReplica.observable_flat_wick ends d (bulk boundary) region tag c
    (twist boundary full) w χ hχ hd]
  have HE (label : V → Perm α) : graphEnergy ends w label =
      PermutationCoarea.permutationEnergy ends w label := by
    unfold graphEnergy PermutationCoarea.permutationEnergy
    apply Finset.sum_congr rfl
    intro e _
    congr 2
    exact PermutationLength.cayleyDistance_symm _ _
  simp_rw [HE]
  apply congrArg Complex.ofReal
  symm
  apply Finset.sum_subtype (diagrams boundary region full point)
  intro label
  simp only [diagrams, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (survivor_iff_admissible boundary region full point hmoves hregion tag c hfiber label).symm

/-- The actual Gaussian dual moment has leading coefficient one, proved
from the graph hypotheses and actual Gaussian integration. -/
theorem normalized_observable_tendsto_one
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (region base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : Geometry ends w boundary internalBoundary region base a n)
    (full : Perm α) (point : α) (hcycle : full.IsCycle) (hmoves : ∀ r, full r ≠ r)
    (tag : α → β) (c : β) (hfiber : ∀ r, tag r = c ↔ r = point)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i) :
    Tendsto (fun i => (χ i ^ (((Fintype.card α - 2 : ℕ) : ℝ) *
      Triway.cutCost ends w base + Triway.cutCost ends w region) : ℝ) *
      ((∫ x, CenteredNetworkDualReplica.observable ends (d i) (bulk boundary) region tag c
        (twist boundary full) x ∂tensorEnsemble (LocalIndex ends (d i))) /
          (∏ e, (d i e : ℂ)^Fintype.card α))) l (𝓝 (1 : ℂ)) := by
  have H := normalized_dual_diagrams_tendsto_one ends w boundary internalBoundary region base a n
    hgeo full point hcycle hmoves l χ hχ
  have HC := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp H
  simp only [Complex.ofReal_one, Complex.ofReal_mul] at HC
  convert HC using 1
  funext i
  rw [normalized_observable_eq_diagrams ends (d i) boundary region full point (hmoves point)
    hgeo.region_feasible tag c hfiber w (χ i) (hχpos i) (hd i)]
  simp only [Function.comp_apply, Complex.ofReal_mul]

#print axioms survivor_iff_admissible
#print axioms normalized_observable_eq_diagrams
#print axioms normalized_observable_tendsto_one
end
end ReflectedEntropy.NetworkReplicaDualEnsemble
