import CutGramMatrix
import CenteredNetworkReplica

/-! # Actual locally centered cut Gram components

Each component inserts centered Gaussian doubles at its selected vertices
and deterministic identities at all other bulk vertices. The true matrix
trace power is identified with the graph Wick observable, so the Gaussian
integral has genuine local derangement restrictions.
-/
namespace ReflectedEntropy.CutGramReplica
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaSewing CutGramMatrix CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 200000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {V E α : Type*} [Fintype V] [Fintype E] [Fintype α]

/-- A genuine component local matrix: `D-I` on the selected subset and
identity at every remaining bulk vertex. -/
def localComponent (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (v : {v : V // bulk v = true}) (i j : LocalIndex ends d v.val) : ℂ :=
  if selected v.val = true then centeredDouble (x v.val) i j else delta i j

/-- Actual cut Gram component before deterministic normalization. -/
def component (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (Input cut (fun v => LocalIndex ends d v.val))
      (Input cut (fun v => LocalIndex ends d v.val)) ℂ :=
  cutMatrix ends d bulk cut (localComponent ends d bulk selected x)

/-- The local product in the actual graph contraction equals the centered
vertex observable, with all nonselected bulk vertices pinned to identity. -/
theorem component_matrixReplica (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (τ : V → Perm α) (hpin : ∀ v, bulk v = true → τ v = 1)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    matrixReplica ends d bulk (fun _ => localComponent ends d bulk selected x) τ =
      CenteredNetworkReplica.observable ends d selected (fun _ => true) τ x := by
  rw [matrixReplica_eq_graphReplica]
  unfold graphReplica CenteredNetworkReplica.observable
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold CenteredNetworkReplica.integrand
  let A : V → ℂ := fun v => ∏ r : α,
    if selected v = true then centeredDouble (x v)
      (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r))
    else delta (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r))
  let B : V → ℂ := fun v => ∏ r : α,
    if graphAssignment ends d v (j (τ v r)) = graphAssignment ends d v (i r) then 1 else 0
  have H := vertex_split bulk A B
  calc
    _ = (∏ v : {v : V // bulk v = true}, A v.val) *
        ∏ v : Terminal bulk, B v.val := mul_comm _ _
    _ = ∏ v, if bulk v = true then A v else B v := H.symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      unfold CenteredNetworkReplica.vertexFactor
      cases hs : selected v
      · cases hb : bulk v
        · simp [A, B, hb, hs]
        · simp [A, B, hb, hs, hpin v hb, delta]
      · have hb := hsub v hs
        simp [A, B, hb, hs]

/-- Exact cyclic matrix trace power for the actual component, before
integration. Output terminals are identity-pinned and cut terminals cyclic. -/
theorem component_trace_power (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.trace (component ends d bulk selected cut x ^ (n + 1)) =
      CenteredNetworkReplica.observable ends d selected (fun _ => true)
        (fun v => if h : bulk v ≠ true then
          if cut ⟨v, h⟩ = true then (finRotate (n + 1))⁻¹ else 1 else 1) x := by
  unfold component
  rw [trace_cutMatrix_power]
  apply component_matrixReplica ends d bulk selected hsub
  intro v hv
  simp [hv]

/-- The actual component trace power is Gaussian-integrable. -/
theorem component_trace_integrable (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) :
    Integrable (fun x => Matrix.trace (component ends d bulk selected cut x ^ (n + 1)))
      (tensorEnsemble (LocalIndex ends d)) := by
  simp_rw [component_trace_power n ends d bulk selected hsub cut]
  unfold CenteredNetworkReplica.observable
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact CenteredNetworkReplica.integrand_integrable _ _ _ _ _ _ _

/-- The genuine Gaussian moment of a cut Gram component, with exact graph
edge loop powers and locally centered derangement labels. -/
theorem component_trace_wick (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) :
    (∫ x, Matrix.trace (component ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∑ label : V → Perm (Fin (n + 1)),
        (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
          (fun v => if h : bulk v ≠ true then
            if cut ⟨v, h⟩ = true then (finRotate (n + 1))⁻¹ else 1 else 1) v (label v)
          then (1 : ℂ) else 0) *
        ∏ e, (d e : ℂ)^PermutationLength.fullCycleCount
          (label (ends e).2 * (label (ends e).1)⁻¹) := by
  simp_rw [component_trace_power n ends d bulk selected hsub cut]
  have H := CenteredNetworkReplica.observable_wick (α := Fin (n + 1)) ends d selected
    (fun _ => true) (fun v => if h : bulk v ≠ true then
      if cut ⟨v, h⟩ = true then (finRotate (n + 1))⁻¹ else 1 else 1)
  refine Eq.trans H ?_
  apply Finset.sum_congr (by apply Finset.ext; intro label; simp only [Finset.mem_univ])
  intro label _
  apply congrArg (fun z : ℂ => (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
    (fun v => if h : bulk v ≠ true then
      if cut ⟨v, h⟩ = true then (finRotate (n + 1))⁻¹ else 1 else 1) v (label v)
      then (1 : ℂ) else 0) * z)
  apply Finset.prod_congr rfl
  intro e _
  apply congrArg (fun k : ℕ => (d e : ℂ) ^ k)
  exact congrArg (fun dec : DecidableEq (Fin (n + 1)) =>
    @PermutationLength.fullCycleCount (Fin (n + 1)) inferInstance dec
      (label (ends e).2 * (label (ends e).1)⁻¹)) (Subsingleton.elim _ _)

#print axioms component_matrixReplica
#print axioms component_trace_power
#print axioms component_trace_integrable
#print axioms component_trace_wick
end
end ReflectedEntropy.CutGramReplica
