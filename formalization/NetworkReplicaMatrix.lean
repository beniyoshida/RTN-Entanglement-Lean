import TensorNetworkWick
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Matrix trace words as actual tensor-network replica contractions -/

namespace ReflectedEntropy.NetworkReplicaMatrix
noncomputable section
open MeasureTheory TensorNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

variable {B : Type*} [Fintype B]

def consEquiv (n : ℕ) : B × (Fin n → B) ≃ (Fin (n + 1) → B) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by simp
  right_inv f := by funext i; exact Fin.cases rfl (fun j => rfl) i

/-- Expansion of a genuine ordered matrix product into all internal matrix indices. -/
theorem matrix_word_entry (n : ℕ) (M : Fin (n + 1) → Matrix B B ℂ) (i j : B) :
    (List.ofFn M).prod i j = ∑ b : Fin n → B,
      ∏ r : Fin (n + 1), M r (Fin.cons (α := fun _ => B) i b r) (Fin.snoc (α := fun _ => B) b j r) := by
  induction n generalizing i with
  | zero => simp [List.ofFn_succ, Fin.prod_univ_succ, Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih]
    simp only [Finset.mul_sum]
    have H := Fintype.sum_prod_type (fun p : B × (Fin n → B) =>
      M 0 i p.1 * ∏ r : Fin (n + 1), M r.succ
        (Fin.cons (α := fun _ => B) p.1 p.2 r)
        (Fin.snoc (α := fun _ => B) p.2 j r))
    calc
      _ = ∑ p : B × (Fin n → B), M 0 i p.1 * ∏ r : Fin (n + 1),
          M r.succ (Fin.cons (α := fun _ => B) p.1 p.2 r)
            (Fin.snoc (α := fun _ => B) p.2 j r) := by
        symm
        apply H.trans
        apply Finset.sum_congr (by ext; simp)
        intro k _
        apply Finset.sum_congr (by ext; simp)
        intro b _
        rfl
      _ = _ := by
        apply Fintype.sum_equiv (consEquiv n)
        intro b
        simp only [consEquiv, Equiv.coe_fn_mk]
        rw [← Fin.cons_snoc_eq_snoc_cons]
        conv_rhs => rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]

/-- Every nonempty ordered matrix word has the ordinary cyclic replica index expansion. -/
theorem trace_matrix_word (n : ℕ) (M : Fin (n + 1) → Matrix B B ℂ) :
    Matrix.trace (List.ofFn M).prod = ∑ b : Fin (n + 1) → B,
      ∏ r, M r (b r) (b (finRotate (n + 1) r)) := by
  unfold Matrix.trace Matrix.diag
  simp_rw [matrix_word_entry]
  calc
    _ = ∑ p : B × (Fin n → B), ∏ r,
        M r (Fin.cons (α := fun _ => B) p.1 p.2 r)
          (Fin.snoc (α := fun _ => B) p.2 p.1 r) := by
      have H := Fintype.sum_prod_type (fun p : B × (Fin n → B) => ∏ r : Fin (n + 1),
        M r (Fin.cons (α := fun _ => B) p.1 p.2 r)
          (Fin.snoc (α := fun _ => B) p.2 p.1 r))
      symm
      apply H.trans
      apply Finset.sum_congr (by ext; simp)
      intro i _
      apply Finset.sum_congr (by ext; simp)
      intro b _
      rfl
    _ = _ := by
      apply Fintype.sum_equiv (consEquiv n)
      intro b
      simp only [consEquiv, Equiv.coe_fn_mk, Fin.snoc_eq_cons_rotate]

/-- The actual mixed Gram word defined from Gaussian network amplitudes
is exactly the trace of the ordered product of its actual Gram matrices. -/
theorem gaussianGramWord_eq_trace {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    {J : V → Type*} [∀ v, Fintype (J v)]
    (n : ℕ) (K : Fin (n + 1) → B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) :
    gaussianGramWord K localAssignment (finRotate (n + 1)) x =
      Matrix.trace (@List.prod (Matrix B B ℂ) inferInstance inferInstance
        (List.ofFn (fun r => (gaussianGram (K r) localAssignment x : Matrix B B ℂ)))) := by
  have H := trace_matrix_word n (fun r => (gaussianGram (K r) localAssignment x : Matrix B B ℂ))
  rw [H]
  unfold gaussianGramWord
  apply Finset.sum_congr (by ext; simp)
  intro b _
  rfl

/-- The actual network Gram matrix, with matrix rather than pointwise algebra. -/
def networkGramMatrix {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    {J : V → Type*} [∀ v, Fintype (J v)]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) : Matrix B B ℂ :=
  gaussianGram K localAssignment x

/-- In particular the equal-factor replica observable is an actual matrix trace power. -/
theorem gaussianGramWord_eq_trace_power {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    {J : V → Type*} [∀ v, Fintype (J v)]
    (n : ℕ) (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) :
    gaussianGramWord (fun _ : Fin (n + 1) => K) localAssignment (finRotate (n + 1)) x =
      Matrix.trace (networkGramMatrix K localAssignment x ^ (n + 1)) := by
  rw [gaussianGramWord_eq_trace]
  simp only [List.ofFn_const]
  change Matrix.trace (List.replicate (n + 1) (networkGramMatrix K localAssignment x)).prod = _
  rw [List.prod_replicate]

#print axioms matrix_word_entry
#print axioms trace_matrix_word
#print axioms gaussianGramWord_eq_trace
#print axioms gaussianGramWord_eq_trace_power

end
end ReflectedEntropy.NetworkReplicaMatrix
