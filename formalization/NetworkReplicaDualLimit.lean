import NetworkReplicaDualMatrix
import NetworkReplicaDualEnsemble
import Mathlib.GroupTheory.Perm.Fin

/-! # Genuine physical Gaussian dual correlation with leading coefficient one -/
namespace ReflectedEntropy.NetworkReplicaDualLimit
noncomputable section
open MeasureTheory Equiv Filter TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaDualMatrix NetworkReplicaDualEnsemble
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The retained boundary is precisely AB, while C is traced. -/
def retain (boundary : V → Option Bool) (v : Terminal (bulk boundary)) : Bool :=
  (boundary v.val).getD false

/-- The actual cyclic partial-trace twist is the AB/C graph twist. -/
theorem partialTrace_twist (boundary : V → Option Bool) {α : Type*} (full : Perm α) :
    (fun v => if h : bulk boundary v ≠ true then
      if retain boundary ⟨v, h⟩ = true then full else 1 else 1) = twist boundary full := by
  funext v
  cases hb : boundary v with
  | none => simp [bulk, retain, twist, hb]
  | some b => cases b <;> simp [bulk, retain, twist, hb]

/-- Every genuine cyclic replica of length at least two moves every letter. -/
theorem inverse_finRotate_moves (k : ℕ) (hk : 0 < k) (r : Fin (k + 1)) :
    (finRotate (k + 1))⁻¹ r ≠ r := by
  have hm : finRotate (k + 1) r ≠ r := by
    apply Perm.mem_support.mp
    rw [support_finRotate_of_le (by omega)]
    exact Finset.mem_univ _
  intro h
  apply hm
  have H := congrArg (finRotate (k + 1)) h
  simpa only [Perm.apply_inv_self] using H.symm

/-- The actual raw matrix power paired with its centered component has
leading normalized Gaussian correlation one, as a theorem of the graph cut
geometry and actual Wick integration. -/
theorem normalized_trace_tendsto_one (k : ℕ) (hk : 0 < k)
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base a n)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i) :
    Tendsto (fun i => (χ i ^ (((Fintype.card (Fin (k + 1)) - 2 : ℕ) : ℝ) *
      Triway.cutCost ends w base + Triway.cutCost ends w U) : ℝ) *
      ((∫ x, Matrix.trace (rawDensity ends (d i) (bulk boundary) (retain boundary) x ^ k *
        componentDensity ends (d i) (bulk boundary) U (retain boundary) x)
          ∂tensorEnsemble (LocalIndex ends (d i))) /
        (∏ e, (d i e : ℂ)^Fintype.card (Fin (k + 1))))) l (𝓝 (1 : ℂ)) := by
  have HC := normalized_observable_tendsto_one ends w boundary internalBoundary U base a n hgeo
    ((finRotate (k + 1))⁻¹) (Fin.last k)
    (isCycle_finRotate_of_le (by omega)).inv (inverse_finRotate_moves k hk)
    (singletonTag k) true (singletonTag_fiber k) l χ hχ d hd hχpos
  apply HC.congr'
  filter_upwards [] with i
  congr 2
  apply integral_congr_ae
  filter_upwards [] with x
  exact ((trace_power_component k ends (d i) (bulk boundary) U (retain boundary) x).trans
    (congrArg (fun τ => CenteredNetworkDualReplica.observable ends (d i) (bulk boundary) U
      (singletonTag k) true τ x) (partialTrace_twist boundary ((finRotate (k + 1))⁻¹)))).symm

#print axioms partialTrace_twist
#print axioms inverse_finRotate_moves
#print axioms normalized_trace_tendsto_one
end
end ReflectedEntropy.NetworkReplicaDualLimit
