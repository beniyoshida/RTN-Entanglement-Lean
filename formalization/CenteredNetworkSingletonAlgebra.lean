import PhysicalTaylorMoment
import CenteredNetworkComparisonNormalization
import NetworkReplicaHermitian

/-! # Genuine fully averaged centered-component replica moments -/
namespace ReflectedEntropy.CenteredNetworkSingletonMoment
noncomputable section
open Matrix Equiv MeasureTheory TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaSewing NetworkReplicaDualSewing CenteredNetworkWick CenteredNetworkBlocks
  CenteredNetworkSingleton CutGramMatrix ThreeBoundarySewing GraphBoundarySewing
  CenteredNetworkPhysicalRank UnequalBoundary BoundaryPermutations UnequalMatrixSewing
  MatrixTwistConjugation NetworkReplicaHermitian NetworkBoundaryReindex
  UnequalReplicaEnsemble UnequalReplicaMoment PhysicalTaylorMoment
  PhysicalCenteredMomentScaling CenteredNetworkNormalization SingularValueMoments
  CenteredNetworkComparisonNormalization CenteredNetworkDualMoment
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 100000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def zeroLabelEquiv (ell : ℕ) : Label (fun _ : Replica ell => 0) ≃ Replica ell where
  toFun := Sigma.fst
  invFun d := ⟨d, 0⟩
  left_inv r := by
    rcases r with ⟨d,j⟩
    have hj : j = 0 := Fin.eq_zero j
    cases hj
    rfl
  right_inv _ := rfl

theorem zero_tag_fiber (ell : ℕ) (d : Replica ell) (r : Label (fun _ : Replica ell => 0)) :
    r.1 = d ↔ r = ⟨d,0⟩ := by
  constructor
  · intro h
    rcases r with ⟨e,j⟩
    dsimp only at h
    subst e
    have hj : j = 0 := Fin.eq_zero j
    cases hj
    rfl
  · intro h; cases h; rfl

theorem singleton_modeWord {ι : Type*} [Fintype ι] (ell : ℕ) (center : Bool)
    (a b : Label (fun _ : Replica ell => 0) → ι) (x : ι → Bool → ℝ) :
    modeWord center true Sigma.fst a b x =
      ∏ r, if center = true then centeredDouble x (a r) (b r) else delta (a r) (b r) := by
  have HW (d : Replica ell) := blockWord_singleton Sigma.fst a b d ⟨d,0⟩ (zero_tag_fiber ell d) x
  have HM (d : Replica ell) := blockMean_singleton Sigma.fst a b d ⟨d,0⟩ (zero_tag_fiber ell d)
  unfold modeWord
  cases center
  · simp only [Bool.false_eq_true, if_false, if_true]
    simp_rw [HM]
    exact Equiv.prod_comp (zeroLabelEquiv ell).symm (fun r => delta (a r) (b r))
  · simp only [if_true]
    simp_rw [HW, HM]
    exact Equiv.prod_comp (zeroLabelEquiv ell).symm (fun r => centeredDouble x (a r) (b r))


/-- Finite replica words are independent of the enumerating instances. -/
theorem threeWord_congr_fintype {I A B C : Type*}
    (fi gi : Fintype I) (fa ga : Fintype A) (fb gb : Fintype B) (fc gc : Fintype C)
    (F G : I → Matrix ((A × B) × C) ((A × B) × C) ℂ)
    (σ τ ρ : Perm I) (h : F = G) :
    @threeWord I A B C fi fa fb fc F σ τ ρ =
      @threeWord I A B C gi ga gb gc G σ τ ρ := by
  cases Subsingleton.elim fi gi
  cases Subsingleton.elim fa ga
  cases Subsingleton.elim fb gb
  cases Subsingleton.elim fc gc
  exact congrArg (fun H => threeWord H σ τ ρ) h


#print axioms zeroLabelEquiv
#print axioms zero_tag_fiber
#print axioms singleton_modeWord
#print axioms threeWord_congr_fintype
end
end ReflectedEntropy.CenteredNetworkSingletonMoment
