import NetworkReplicaSewing
import CenteredNetworkSingleton
import CenteredNetworkDualReplica

/-! # Actual mixed raw/component matrix sewing for the dual witness -/
namespace ReflectedEntropy.NetworkReplicaDualSewing
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaSewing CenteredNetworkWick CenteredNetworkBlocks
  CenteredNetworkSingleBlock CenteredNetworkSingleton
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {V E α β : Type*} [Fintype V] [Fintype E] [Fintype α] [Fintype β]

/-- Actual raw local Gaussian double. -/
def rawLocal (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (v : {v : V // bulk v = true}) (i j : LocalIndex ends d v.val) : ℂ :=
  gaussianDouble (x v.val) i j

/-- The local matrix of the full-graph centered component R_U. -/
def componentLocal (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (v : {v : V // bulk v = true}) (i j : LocalIndex ends d v.val) : ℂ :=
  if selected v.val = true then centeredDouble (x v.val) i j else delta i j

/-- A genuine mixed raw/component boundary matrix replica equals the actual
single-block dual graph observable. The distinguished factor has one replica. -/
theorem matrixReplica_eq_dualObservable (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (tag : α → β) (c : β) (r₀ : α)
    (hfiber : ∀ r, tag r = c ↔ r = r₀) (τ : V → Perm α)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    matrixReplica ends d bulk
      (fun r => if r = r₀ then componentLocal ends d bulk selected x else rawLocal ends d bulk x) τ =
      CenteredNetworkDualReplica.observable ends d bulk selected tag c τ x := by
  rw [matrixReplica_eq_graphReplica]
  unfold graphReplica CenteredNetworkDualReplica.observable
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold CenteredNetworkDualReplica.integrand
  let A : V → ℂ := fun v => ∏ r : α, if r = r₀ then
    (if selected v = true then centeredDouble (x v)
      (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r))
    else delta (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r)))
    else gaussianDouble (x v) (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r))
  let B : V → ℂ := fun v => ∏ r : α, if graphAssignment ends d v (j (τ v r)) =
    graphAssignment ends d v (i r) then (1 : ℂ) else 0
  have H := vertex_split bulk A B
  calc
    _ = (∏ v : {v : V // bulk v = true}, A v.val) *
        ∏ v : Terminal bulk, B v.val := by
      rw [mul_comm]
      apply congrArg (fun z : ℂ => z * ∏ v : Terminal bulk, B v.val)
      apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro r _
      dsimp only
      simp only [ite_apply]
      unfold rawLocal componentLocal
      split_ifs <;> rfl
    _ = ∏ v, if bulk v = true then A v else B v := H.symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      unfold CenteredNetworkDualReplica.vertexFactor
      cases hb : bulk v
      · simp only [if_neg Bool.false_ne_true]
        unfold B
        apply Finset.prod_congr rfl
        intro r _
        split_ifs <;> rfl
      · simp only [if_true]
        unfold A
        have HW := dualWord_singleton (selected v) tag
          (fun r => graphAssignment ends d v (i r))
          (fun r => graphAssignment ends d v (j r)) c r₀ hfiber (x v)
        refine Eq.trans ?_ HW
        apply Finset.prod_congr rfl
        intro r _
        unfold centeredDouble delta
        split_ifs <;> rfl

#print axioms matrixReplica_eq_dualObservable
end
end ReflectedEntropy.NetworkReplicaDualSewing
