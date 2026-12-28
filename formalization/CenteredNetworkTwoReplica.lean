import CutGramReplica
import NetworkReplicaDualLimit

/-! # The actual second centered Gaussian graph moment has one swap diagram -/
namespace ReflectedEntropy.CenteredNetworkTwoReplica
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick CenteredNetworkReplica
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit PermutationLength
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) finTwoDecidableEq : DecidableEq (Fin 2) := Classical.decEq _
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def full : Perm (Fin 2) := (finRotate 2)⁻¹

theorem full_moves (r : Fin 2) : full r ≠ r :=
  inverse_finRotate_moves 1 (by omega) r

/-- On two actual replica letters there is exactly one derangement. -/
theorem derangement_unique (σ τ : Perm (Fin 2)) (hσ : ∀ r, σ r ≠ r) (hτ : ∀ r, τ r ≠ r) :
    σ = τ := by
  ext r
  have hs : (σ r : ℕ) ≠ (r : ℕ) := fun h => hσ r (Fin.ext h)
  have ht : (τ r : ℕ) ≠ (r : ℕ) := fun h => hτ r (Fin.ext h)
  have hsr := (σ r).isLt
  have htr := (τ r).isLt
  have hrr := r.isLt
  omega

theorem derangement_iff (σ : Perm (Fin 2)) : (∀ r, σ r ≠ r) ↔ σ = full := by
  constructor
  · intro h
    exact derangement_unique σ full h full_moves
  · rintro rfl
    exact full_moves

theorem full_inv : full⁻¹ = full := by
  apply derangement_unique _ full _ full_moves
  intro r h
  have H := congrArg full h
  exact full_moves r (by simpa only [Perm.apply_inv_self] using H.symm)

theorem full_mul_self : full * full = 1 := by
  rw [← full_inv]
  exact inv_mul_cancel _

theorem full_length : cayleyLength full = 1 := by
  have H := cycle_length_add_one full (isCycle_finRotate_of_le (by omega : 2 ≤ 2)).inv
  have HS : full.support = Finset.univ := by
    ext r
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    exact full_moves r
  rw [HS] at H
  norm_num at H
  omega

theorem full_count : fullCycleCount full = 1 := by
  have H := cayleyLength_add_fullCycleCount full
  rw [full_length] at H
  norm_num at H
  omega

theorem identity_count : fullCycleCount (1 : Perm (Fin 2)) = 2 := by
  have H := cayleyLength_add_fullCycleCount (1 : Perm (Fin 2))
  simpa only [cayleyLength_one, zero_add, Fintype.card_fin] using H

/-- Only genuinely selected bulk vertices are Gaussian in the component. -/
def selected (boundary : V → Option Bool) (U : V → Bool) (v : V) : Bool :=
  bulk boundary v && U v

/-- The actual unique two-replica label is swap on U and identity outside. -/
def canonical (U : V → Bool) (v : V) : Perm (Fin 2) := if U v = true then full else 1

theorem allowed_iff_canonical (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U) (v : V) (σ : Perm (Fin 2)) :
    allowed (selected boundary U) (fun _ => true) (twist boundary full) v σ ↔ σ = canonical U v := by
  cases hb : boundary v with
  | none =>
    cases hu : U v <;>
      simp [allowed, selected, bulk, twist, canonical, hb, hu, derangement_iff]
  | some b =>
    have hu := hU v b hb
    cases b <;> simp [allowed, selected, bulk, twist, canonical, hb, hu]

/-- The unique diagram's edge loop count is two within U or its complement,
and one across the actual outer cut. -/
theorem canonical_edge_count (ends : E → V × V) (U : V → Bool) (e : E) :
    fullCycleCount (canonical U (ends e).2 * (canonical U (ends e).1)⁻¹) =
      if U (ends e).1 = U (ends e).2 then 2 else 1 := by
  cases h₁ : U (ends e).1 <;> cases h₂ : U (ends e).2 <;>
    simp [canonical, h₁, h₂, full_inv, full_mul_self, full_count, identity_count]

/-- Actual Gaussian integration reduces the component's second graph
moment to its single swap diagram; no second-moment hypothesis is supplied. -/
theorem observable_second_moment (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U) :
    (∫ x, observable ends d (selected boundary U) (fun _ => true)
      (twist boundary full) x ∂tensorEnsemble (LocalIndex ends d)) =
        ∏ e, (d e : ℂ) ^ (if U (ends e).1 = U (ends e).2 then 2 else 1) := by
  have H := observable_wick ends d (selected boundary U) (fun _ => true) (twist boundary full)
  refine H.trans ?_
  rw [Finset.sum_eq_single (canonical U)]
  · have HP : (∏ v, if allowed (selected boundary U) (fun _ => true)
        (twist boundary full) v (canonical U v) then (1 : ℂ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro v _
      exact if_pos ((allowed_iff_canonical boundary U hU v _).mpr rfl)
    rw [HP, one_mul]
    apply Finset.prod_congr rfl
    intro e _
    rw [canonical_edge_count]
  · intro label _ hne
    have Hne : ∃ v, label v ≠ canonical U v := Function.ne_iff.mp hne
    obtain ⟨v, hv⟩ := Hne
    have hn : ¬ allowed (selected boundary U) (fun _ => true) (twist boundary full) v (label v) :=
      fun h => hv ((allowed_iff_canonical boundary U hU v _).mp h)
    have HP : (∏ v, if allowed (selected boundary U) (fun _ => true)
        (twist boundary full) v (label v) then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hn)
    rw [HP, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

#print axioms full_moves
#print axioms derangement_unique
#print axioms derangement_iff
#print axioms full_inv
#print axioms full_mul_self
#print axioms full_length
#print axioms full_count
#print axioms identity_count
#print axioms allowed_iff_canonical
#print axioms canonical_edge_count
#print axioms observable_second_moment
end
end ReflectedEntropy.CenteredNetworkTwoReplica
