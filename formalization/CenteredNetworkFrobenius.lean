import CenteredNetworkTwoReplica
import CutGramHermitian
import NetworkReplicaHermitian
import ReflectedState

/-! # Exact genuine second moment of full-graph centered boundary matrices -/
namespace ReflectedEntropy.CenteredNetworkFrobenius
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit NetworkReplicaDualMatrix
  CenteredNetworkTwoReplica CutGramMatrix ReflectedState
open Matrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) finTwoDecidableEq : DecidableEq (Fin 2) := Classical.decEq _
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Selecting only bulk vertices does not change the actual bulk component. -/
theorem component_eq_selected (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    componentDensity ends d (bulk boundary) U (retain boundary) x =
      CutGramReplica.component ends d (bulk boundary) (selected boundary U) (retain boundary) x := by
  unfold componentDensity CutGramReplica.component
  apply congrArg (cutMatrix ends d (bulk boundary) (retain boundary))
  funext v i j
  simp [NetworkReplicaDualSewing.componentLocal, CutGramReplica.localComponent, selected, v.property]

/-- Actual powers of the component matrix give the genuine two-copy centered
graph observable with its physical AB/C terminal twists. -/
theorem component_square_trace (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.trace (componentDensity ends d (bulk boundary) U (retain boundary) x ^ 2) =
      CenteredNetworkReplica.observable ends d (selected boundary U) (fun _ => true)
        (twist boundary full) x := by
  rw [component_eq_selected]
  have H := CutGramReplica.component_trace_power 1 ends d (bulk boundary) (selected boundary U)
    (by intro v h; cases hb : bulk boundary v <;> simp_all [selected])
    (retain boundary) x
  refine H.trans ?_
  exact congrArg (fun τ => CenteredNetworkReplica.observable ends d (selected boundary U)
    (fun _ => true) τ x) (partialTrace_twist boundary full)

/-- The actual centered density is Hermitian. -/
theorem component_isHermitian (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (componentDensity ends d (bulk boundary) U (retain boundary) x).IsHermitian := by
  rw [component_eq_selected]
  exact CutGramHermitian.component_isHermitian ends d (bulk boundary) (selected boundary U) (retain boundary) x

/-- Actual Frobenius square is the genuine Hermitian trace-square observable. -/
theorem trace_square_eq_frobenius (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.trace (componentDensity ends d (bulk boundary) U (retain boundary) x ^ 2) =
      (frobeniusSq (componentDensity ends d (bulk boundary) U (retain boundary) x) : ℂ) := by
  have HH := component_isHermitian ends d boundary U x
  have HE : componentDensity ends d (bulk boundary) U (retain boundary) x ^ 2 =
      componentDensity ends d (bulk boundary) U (retain boundary) x *
        (componentDensity ends d (bulk boundary) U (retain boundary) x)ᴴ := by
    rw [HH, pow_two]
  exact (congrArg Matrix.trace HE).trans (trace_gram _)

/-- The actual Frobenius second moment follows from the unique swap
Wick diagram and exact matrix trace identity. -/
theorem expected_frobeniusSq (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U) :
    (∫ x, frobeniusSq (componentDensity ends d (bulk boundary) U (retain boundary) x)
      ∂tensorEnsemble (LocalIndex ends d)) =
        ∏ e, (d e : ℝ) ^ (if U (ends e).1 = U (ends e).2 then 2 else 1) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall
    (fun x => (trace_square_eq_frobenius ends d boundary U x).symm.trans
      (component_square_trace ends d boundary U x)))) ?_
  have H := observable_second_moment ends d boundary U hU
  refine H.trans ?_
  simp only [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast]

#print axioms component_eq_selected
#print axioms component_square_trace
#print axioms component_isHermitian
#print axioms trace_square_eq_frobenius
#print axioms expected_frobeniusSq
end
end ReflectedEntropy.CenteredNetworkFrobenius
