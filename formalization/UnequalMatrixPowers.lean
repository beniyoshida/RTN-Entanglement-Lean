import UnequalBoundary
import NetworkReplicaMatrix

/-! # Actual matrix-power entries sewn across unequal blocks

The initial index and all internal multiplication indices form exactly the
sigma type of positive-length blocks. Summing them derives the first-point
sewing permutation for arbitrary powers, with no tensor-network identity
supplied as a hypothesis.
-/

namespace ReflectedEntropy.UnequalMatrixPowers
noncomputable section
open Equiv UnequalBoundary NetworkReplicaMatrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) := Classical.decEq _
set_option maxHeartbeats 1200000

variable {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]

theorem power_entry (n : ℕ) (R : Matrix A A ℂ) (i j : A) :
    (R ^ (n + 1)) i j = ∑ z : Fin n → A, ∏ r : Fin (n + 1),
      R (Fin.cons (α := fun _ => A) i z r) (Fin.snoc (α := fun _ => A) z j r) := by
  have h := matrix_word_entry n (fun _ => R) i j
  simpa only [List.ofFn_const, List.prod_replicate] using h

def blockIndexEquiv (k : D → ℕ) :
    ((D → A) × ((d : D) → Fin (k d) → A)) ≃ (Label k → A) where
  toFun p r := Fin.cons (α := fun _ => A) (p.1 r.1) (p.2 r.1) r.2
  invFun z := (fun d => z ⟨d, 0⟩, fun d j => z ⟨d, j.succ⟩)
  left_inv p := by
    apply Prod.ext
    · funext d; rfl
    · funext d j; rfl
  right_inv z := by
    funext r
    rcases r with ⟨d, j⟩
    exact Fin.cases rfl (fun _ => rfl) j

omit [Fintype A] [Fintype D] in
theorem blockIndexEquiv_sewn (k : D → ℕ) (σ : Perm D)
    (p : (D → A) × ((d : D) → Fin (k d) → A)) (d : D) (j : Fin (k d + 1)) :
    blockIndexEquiv k p (sewn k σ ⟨d, j⟩) =
      Fin.snoc (α := fun _ => A) (p.2 d) (p.1 (σ d)) j := by
  induction j using Fin.lastCases with
  | last =>
    rw [show (⟨d, Fin.last (k d)⟩ : Label k) = last k d from rfl, sewn_last]
    simp [blockIndexEquiv, first]
  | cast i =>
    rw [sewn_step]
    simp [blockIndexEquiv]

/-- Expanding all actual matrix powers gives precisely the unequal-block sewn
contraction, with separate sewing on the two tensor factors. -/
theorem powers_eq_sewn (k : D → ℕ) (σ τ : Perm D)
    (R : Matrix (A × B) (A × B) ℂ) :
    (∑ z : D → A × B, ∏ d, (R ^ (k d + 1)) (z d) ((z (σ d)).1, (z (τ d)).2)) =
      ∑ z : Label k → A × B, ∏ r,
        R (z r) ((z (sewn k σ r)).1, (z (sewn k τ r)).2) := by
  simp_rw [power_entry, Fintype.prod_sum]
  calc
    _ = ∑ p : (D → A × B) × ((d : D) → Fin (k d) → A × B), ∏ d, ∏ j,
        R (Fin.cons (α := fun _ => A × B) (p.1 d) (p.2 d) j)
          (Fin.snoc (α := fun _ => A × B) (p.2 d) ((p.1 (σ d)).1, (p.1 (τ d)).2) j) := by
      symm
      apply (Fintype.sum_prod_type _).trans
      apply Finset.sum_congr rfl
      intro z _
      rfl
    _ = _ := by
      apply Fintype.sum_equiv (blockIndexEquiv k)
      intro p
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro d _
      apply Finset.prod_congr rfl
      intro j _
      rw [blockIndexEquiv_sewn, blockIndexEquiv_sewn]
      congr 1
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp

#print axioms power_entry
#print axioms blockIndexEquiv
#print axioms blockIndexEquiv_sewn
#print axioms powers_eq_sewn

end
end ReflectedEntropy.UnequalMatrixPowers
