import UnequalMatrixPowers
import ReflectedState

/-! # Actual alternating realignment words and unequal replica sewing

Finite matrix multiplication, Hermiticity, and changes of boundary indices
derive the two matching twists. Expanding arbitrary positive powers derives
the unequal within-block rotations. The partial trace over C gives identity
sewing on C. All identities concern actual finite matrix entries.
-/

namespace ReflectedEntropy.UnequalMatrixSewing
noncomputable section
open Equiv UnequalBoundary UnequalMatrixPowers NetworkReplicaMatrix BoundaryPermutations
open Realignment ReflectedState
open Matrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) := Classical.decEq _
set_option maxHeartbeats 1600000

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def alternatingTrace (ell : ℕ) (Y : Replica ell → Matrix (A × B) (A × B) ℂ) : ℂ :=
  Matrix.trace (List.ofFn (fun j : Fin ell => realign (Y (Sum.inl j)) *
    (realign (Y (Sum.inr j)))ᴴ)).prod

def mixedIndexEquiv (ell : ℕ) :
    ((Fin ell → A × A) × (Fin ell → B × B)) ≃ (Replica ell → A × B) where
  toFun p r := match r with
    | Sum.inl j => ((p.1 j).1, (p.2 j).1)
    | Sum.inr j => ((p.1 (finRotate ell j)).2, (p.2 j).2)
  invFun z := (fun j => ((z (Sum.inl j)).1, (z (Sum.inr ((finRotate ell)⁻¹ j))).1),
    fun j => ((z (Sum.inl j)).2, (z (Sum.inr j)).2))
  left_inv p := by
    apply Prod.ext
    · funext j; simp only [Perm.apply_inv_self, Prod.mk.eta]
    · funext j; rfl
  right_inv z := by
    funext r
    cases r <;> simp only [Perm.inv_apply_self, Prod.mk.eta]

/-- The alternating realignment trace is the actual two-matching boundary
contraction. Hermiticity accounts for every conjugated factor. -/
theorem alternatingTrace_eq_matchings (ell : ℕ) (hell : 0 < ell)
    (Y : Replica ell → Matrix (A × B) (A × B) ℂ) (hY : ∀ d, (Y d).IsHermitian) :
    alternatingTrace ell Y = ∑ z : Replica ell → A × B, ∏ d,
      Y d (z d) ((z (gA ell d)).1, (z (gB ell d)).2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hell)
  rw [alternatingTrace, trace_matrix_word]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, realign]
  simp_rw [Fintype.prod_sum]
  calc
    _ = ∑ p : (Fin (n + 1) → A × A) × (Fin (n + 1) → B × B), ∏ j,
        Y (Sum.inl j) ((p.1 j).1, (p.2 j).1) ((p.1 j).2, (p.2 j).2) *
        star (Y (Sum.inr j) ((p.1 (finRotate (n + 1) j)).1, (p.2 j).1)
          ((p.1 (finRotate (n + 1) j)).2, (p.2 j).2)) := by
      symm
      exact Fintype.sum_prod_type _
    _ = _ := by
      apply Fintype.sum_equiv (mixedIndexEquiv (n + 1))
      intro p
      rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      simp only [mixedIndexEquiv, Equiv.coe_fn_mk, gA, gamma, gB, Perm.mul_apply,
        Perm.sumCongr_apply, sumComm, Sum.map_inl, Sum.map_inr, Perm.apply_inv_self]
      rw [(hY (Sum.inr j)).apply]
      simp [Perm.sumCongr_inv]

theorem alternatingTrace_powers_eq_sewn (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ) (R : Matrix (A × B) (A × B) ℂ) (hR : R.IsHermitian) :
    alternatingTrace ell (fun d => R ^ (k d + 1)) =
      ∑ z : Label k → A × B, ∏ r,
        R (z r) ((z (sewn k (gA ell) r)).1, (z (sewn k (gB ell) r)).2) := by
  rw [alternatingTrace_eq_matchings ell hell _ (fun d => hR.pow _)]
  convert powers_eq_sewn k (gA ell) (gB ell) R using 1 <;>
    apply Finset.sum_congr (by ext z; simp) <;> intro z _ <;> rfl

omit [Fintype A] [Fintype B] in
theorem partialTraceRight_isHermitian (D : Matrix ((A × B) × C) ((A × B) × C) ℂ)
    (hD : D.IsHermitian) : (partialTraceRight D).IsHermitian := by
  ext i j
  change star (∑ c, D (j, c) (i, c)) = ∑ c, D (i, c) (j, c)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact hD.apply _ _

def pairFunctionEquiv (I X Y : Type*) : ((I → X) × (I → Y)) ≃ (I → X × Y) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv p := rfl
  right_inv z := by funext i; exact Prod.eta _

/-- The actual reduced matrix powers, in the mixed realignment word, sew
the full boundary by unequal A/B permutations and identity on C. -/
theorem alternatingTrace_partialTrace_powers (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ)
    (D : Matrix ((A × B) × C) ((A × B) × C) ℂ) (hD : D.IsHermitian) :
    alternatingTrace ell (fun d => (partialTraceRight D) ^ (k d + 1)) =
      ∑ z : Label k → (A × B) × C, ∏ r,
        D (z r) (((z (sewn k (gA ell) r)).1.1, (z (sewn k (gB ell) r)).1.2), (z r).2) := by
  rw [alternatingTrace_powers_eq_sewn ell hell k _ (partialTraceRight_isHermitian D hD)]
  simp only [partialTraceRight]
  simp_rw [Fintype.prod_sum]
  calc
    _ = ∑ p : (Label k → A × B) × (Label k → C), ∏ r,
        D (p.1 r, p.2 r) (((p.1 (sewn k (gA ell) r)).1,
          (p.1 (sewn k (gB ell) r)).2), p.2 r) := by
      symm
      exact Fintype.sum_prod_type _
    _ = _ := by
      apply Fintype.sum_equiv (pairFunctionEquiv (Label k) (A × B) C)
      intro p
      rfl

#print axioms mixedIndexEquiv
#print axioms alternatingTrace_eq_matchings
#print axioms alternatingTrace_powers_eq_sewn
#print axioms partialTraceRight_isHermitian
#print axioms pairFunctionEquiv
#print axioms alternatingTrace_partialTrace_powers

end
end ReflectedEntropy.UnequalMatrixSewing
