import CenteredNetworkPhysicalRank
import CenteredNetworkFrobenius
import NetworkComponentPolynomial

/-! # Exact retained-boundary and grouped A/B index equivalence -/
namespace ReflectedEntropy.NetworkBoundaryReindex
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  ThreeBoundarySewing NetworkReplicaDualMatrix CenteredNetworkPhysicalRank ReflectedState
open Matrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {T : Type*} {J : T → Type*}

/-- The A and B terminals are retained and the C terminals are traced. -/
def retainRegion (region : T → Triway.Region) (t : T) : Bool :=
  match region t with | .A => true | .B => true | .C => false

/-- The actual retained dependent index is the product of its A and B restrictions. -/
def retainedEquiv (region : T → Triway.Region) (J : T → Type*) :
    (AIndex region J × BIndex region J) ≃ Input (retainRegion region) J where
  toFun p t := match hr : region t.val with
    | .A => p.1 ⟨t.val, hr⟩
    | .B => p.2 ⟨t.val, hr⟩
    | .C => False.elim (by have h := t.property; simp [retainRegion, hr] at h)
  invFun z := (fun t => z ⟨t.val, by simp [retainRegion, t.property]⟩,
    fun t => z ⟨t.val, by simp [retainRegion, t.property]⟩)
  left_inv p := by
    apply Prod.ext
    · funext t
      dsimp only
      split <;> rename_i hr <;> first | rfl | cases t.property.symm.trans hr
    · funext t
      dsimp only
      split <;> rename_i hr <;> first | rfl | cases t.property.symm.trans hr
  right_inv z := by
    funext t
    dsimp only
    split <;> rename_i hr
    · rfl
    · rfl
    · exact False.elim (by have h := t.property; simp [retainRegion, hr] at h)

/-- The actual traced dependent index is precisely its C restriction. -/
def tracedEquiv (region : T → Triway.Region) (J : T → Type*) :
    CIndex region J ≃ Output (retainRegion region) J where
  toFun c t := c ⟨t.val, by
    have h := t.property
    cases hr : region t.val <;> simp_all [retainRegion]⟩
  invFun z t := z ⟨t.val, by simp [retainRegion, t.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Retained/traced assembly agrees with actual A/B/C assembly. -/
theorem assemble_equivs (region : T → Triway.Region) (a : AIndex region J)
    (b : BIndex region J) (c : CIndex region J) :
    assemble (retainRegion region) (retainedEquiv region J (a, b)) (tracedEquiv region J c) =
      assembleABC region ((a, b), c) := by
  funext t
  unfold assembleABC
  split <;> rename_i hr
  · simp [assemble, retainRegion, retainedEquiv, hr]
    split <;> rename_i he <;> first | rfl | cases hr.symm.trans he
  · simp [assemble, retainRegion, retainedEquiv, hr]
    split <;> rename_i he <;> first | rfl | cases hr.symm.trans he
  · simp [assemble, retainRegion, tracedEquiv, hr]

variable [Fintype T] [∀ t, Fintype (J t)]

/-- The two actual partial-trace matrices differ only by the explicit A/B
index equivalence; no equality of contractions is assumed. -/
theorem partialTrace_grouped (region : T → Triway.Region)
    [Fintype (Output (retainRegion region) J)] [Fintype (CIndex region J)]
    (M : Matrix ((t : T) → J t) ((t : T) → J t) ℂ) :
    partialTraceRight (fun p q => M (assembleABC region p) (assembleABC region q)) =
      (partialTrace (retainRegion region) M).submatrix (retainedEquiv region J) (retainedEquiv region J) := by
  ext a b
  change (∑ c : CIndex region J, M (assembleABC region (a, c)) (assembleABC region (b, c))) =
    ∑ o : Output (retainRegion region) J,
      M (assemble (retainRegion region) (retainedEquiv region J a) o)
        (assemble (retainRegion region) (retainedEquiv region J b) o)
  apply Fintype.sum_equiv (tracedEquiv region J)
  intro c
  rw [assemble_equivs, assemble_equivs]

/-- Actual Frobenius squares are invariant under any index equivalences. -/
theorem frobeniusSq_submatrix {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (M : Matrix A B ℂ) (e : C ≃ A) (f : D ≃ B) :
    frobeniusSq (M.submatrix e f) = frobeniusSq M := by
  unfold frobeniusSq Matrix.submatrix
  have H := Equiv.sum_comp e (fun a => ∑ b, Complex.normSq (M a b))
  refine Eq.trans ?_ H
  apply Finset.sum_congr rfl
  intro a _
  exact Equiv.sum_comp f (fun b => Complex.normSq (M (e a) b))

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The grouped physical component is exactly the actual cut-boundary
component with its retained A/B index regrouped. -/
theorem physicalComponent_eq_submatrix (ends : E → V × V) (d : E → ℕ) (bulk U : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    physicalComponent ends d bulk U region x =
      (componentDensity ends d bulk U (retainRegion region) x).submatrix
        (retainedEquiv region (fun t => LocalIndex ends d t.val))
        (retainedEquiv region (fun t => LocalIndex ends d t.val)) :=
  partialTrace_grouped region (openDouble ends d bulk (NetworkReplicaDualSewing.componentLocal ends d bulk U x))

/-- Physical realignment and retained-index regrouping preserve the actual
Frobenius square exactly. -/
theorem realigned_physical_frobeniusSq (ends : E → V × V) (d : E → ℕ) (bulk U : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    frobeniusSq (Realignment.realign (physicalComponent ends d bulk U region x)) =
      frobeniusSq (componentDensity ends d bulk U (retainRegion region) x) := by
  rw [frobeniusSq_realign, physicalComponent_eq_submatrix]
  exact frobeniusSq_submatrix _ _ _

#print axioms retainedEquiv
#print axioms tracedEquiv
#print axioms assemble_equivs
#print axioms partialTrace_grouped
#print axioms frobeniusSq_submatrix
#print axioms physicalComponent_eq_submatrix
#print axioms realigned_physical_frobeniusSq
end
end ReflectedEntropy.NetworkBoundaryReindex
