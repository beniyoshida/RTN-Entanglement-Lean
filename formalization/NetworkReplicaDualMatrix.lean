import NetworkReplicaDualSewing
import CutGramMatrix

/-! # Actual powers paired with full-graph centered components

The physical boundary matrix retains the AB terminals and traces the C
terminals. A power times its actual centered component is a cyclic matrix
word; its genuine Gaussian graph observable has one distinguished singleton.
-/
namespace ReflectedEntropy.NetworkReplicaDualMatrix
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaSewing NetworkReplicaDualSewing CutGramMatrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The actual AB:C raw boundary density before deterministic bond normalization. -/
def rawDensity (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))]
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (Input retain (fun v => LocalIndex ends d v.val))
      (Input retain (fun v => LocalIndex ends d v.val)) ℂ :=
  cutMatrix ends d bulk retain (rawLocal ends d bulk x)

/-- Its actual full-graph centered component R_U. -/
def componentDensity (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))]
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (Input retain (fun v => LocalIndex ends d v.val))
      (Input retain (fun v => LocalIndex ends d v.val)) ℂ :=
  cutMatrix ends d bulk retain (componentLocal ends d bulk selected x)

/-- The label of the actual distinguished singleton factor. -/
def singletonTag (k : ℕ) (r : Fin (k + 1)) : Bool := decide (r = Fin.last k)

@[simp] theorem singletonTag_fiber (k : ℕ) (r : Fin (k + 1)) :
    singletonTag k r = true ↔ r = Fin.last k := by simp [singletonTag]

/-- Finite snoc words place the centered component after k raw factors. -/
theorem snoc_const_eq_if_last {A : Type*} (k : ℕ) (M N : A) :
    Fin.snoc (fun _ : Fin k => M) N =
      (fun r : Fin (k + 1) => if r = Fin.last k then N else M) := by
  funext r
  refine Fin.lastCases ?_ ?_ r
  · simp
  · intro i
    simp only [Fin.snoc_castSucc, Fin.castSucc_ne_last, if_false]

/-- The actual matrix power/component trace equals its genuine dual graph
observable, with AB cyclically sewn and C sewn within each factor. -/
theorem trace_power_component (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (retain : Terminal bulk → Bool)
    [Fintype (Input retain (fun v => LocalIndex ends d v.val))]
    [DecidableEq (Input retain (fun v => LocalIndex ends d v.val))]
    [Fintype (Boundary ends d bulk)]
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))]
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.trace (rawDensity ends d bulk retain x ^ k *
      componentDensity ends d bulk selected retain x) =
      CenteredNetworkDualReplica.observable ends d bulk selected (singletonTag k) true
        (fun v => if h : bulk v ≠ true then
          if retain ⟨v, h⟩ = true then (finRotate (k + 1))⁻¹ else 1 else 1) x := by
  let τ : V → Perm (Fin (k + 1)) := fun v => if h : bulk v ≠ true then
    if retain ⟨v, h⟩ = true then (finRotate (k + 1))⁻¹ else 1 else 1
  let F : Fin (k + 1) → (v : {v : V // bulk v = true}) →
      LocalIndex ends d v.val → LocalIndex ends d v.val → ℂ :=
    Fin.snoc (fun _ : Fin k => rawLocal ends d bulk x) (componentLocal ends d bulk selected x)
  have HF : F = (fun r => @ite _ (r = Fin.last k) (Classical.propDecidable _)
      (componentLocal ends d bulk selected x) (rawLocal ends d bulk x)) := by
    refine (snoc_const_eq_if_last k _ _).trans ?_
    funext r
    split_ifs <;> rfl
  have HH := matrixReplica_eq_dualObservable ends d bulk selected (singletonTag k) true
    (Fin.last k) (singletonTag_fiber k) τ x
  have HM : matrixReplica ends d bulk F τ =
      CenteredNetworkDualReplica.observable ends d bulk selected (singletonTag k) true τ x :=
    (congrArg (fun G => matrixReplica ends d bulk G τ) HF).trans HH
  have H := trace_cutMatrix_word k ends d bulk retain F
  have HL : (List.ofFn (fun r => cutMatrix ends d bulk retain (F r))).prod =
      rawDensity ends d bulk retain x ^ k * componentDensity ends d bulk selected retain x := by
    simp only [List.ofFn_succ', F, Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_const, List.prod_concat, List.prod_replicate, rawDensity, componentDensity]
  exact (congrArg Matrix.trace HL).symm.trans (H.trans HM)

/-- The actual power/component trace is Gaussian-integrable. -/
theorem trace_power_component_integrable (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (retain : Terminal bulk → Bool)
    [Fintype (Input retain (fun v => LocalIndex ends d v.val))]
    [DecidableEq (Input retain (fun v => LocalIndex ends d v.val))]
    [Fintype (Boundary ends d bulk)]
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))] :
    Integrable (fun x => Matrix.trace (rawDensity ends d bulk retain x ^ k *
      componentDensity ends d bulk selected retain x)) (tensorEnsemble (LocalIndex ends d)) := by
  have HE := funext (fun x => trace_power_component k ends d bulk selected retain x)
  rw [HE]
  exact CenteredNetworkDualReplica.observable_integrable _ _ _ _ _ _ _

/-- The genuine raw power/centered-component Gaussian correlation is the
exact graph survivor sum. -/
theorem trace_power_component_wick (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (retain : Terminal bulk → Bool)
    [Fintype (Input retain (fun v => LocalIndex ends d v.val))]
    [DecidableEq (Input retain (fun v => LocalIndex ends d v.val))]
    [Fintype (Boundary ends d bulk)]
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))] :
    (∫ x, Matrix.trace (rawDensity ends d bulk retain x ^ k *
      componentDensity ends d bulk selected retain x)
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∑ label : CenteredNetworkDualReplica.Survivor bulk selected (singletonTag k) true
        (fun v => if h : bulk v ≠ true then
          if retain ⟨v, h⟩ = true then (finRotate (k + 1))⁻¹ else 1 else 1),
        ∏ e, (d e : ℂ)^PermutationLength.fullCycleCount
          (label.val (ends e).2 * (label.val (ends e).1)⁻¹) := by
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall
    (fun x => trace_power_component k ends d bulk selected retain x))) ?_
  have HW := CenteredNetworkDualReplica.observable_surviving_wick ends d bulk selected (singletonTag k) true
    (fun v => if h : bulk v ≠ true then
      if retain ⟨v, h⟩ = true then (finRotate (k + 1))⁻¹ else 1 else 1)
  refine Eq.trans HW ?_
  apply Finset.sum_congr (by ext label; simp only [Finset.mem_univ])
  intro label _
  apply Finset.prod_congr rfl
  intro e _
  apply congrArg (fun q : ℕ => (d e : ℂ) ^ q)
  exact congrArg (fun dec : DecidableEq (Fin (k + 1)) =>
    @PermutationLength.fullCycleCount (Fin (k + 1)) inferInstance dec
      (label.val (ends e).2 * (label.val (ends e).1)⁻¹)) (Subsingleton.elim _ _)

#print axioms singletonTag_fiber
#print axioms snoc_const_eq_if_last
#print axioms trace_power_component
#print axioms trace_power_component_integrable
#print axioms trace_power_component_wick
end
end ReflectedEntropy.NetworkReplicaDualMatrix
