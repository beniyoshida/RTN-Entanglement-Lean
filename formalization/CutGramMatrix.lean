import NetworkReplicaSewing
import NetworkReplicaMatrix
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Cut boundary partial traces and their actual matrix replica words

A boundary is split into cut inputs and physical outputs. The matrix below
traces the physical output indices of the genuine open network matrix.
Its trace words sew only the cut inputs cyclically; output indices are sewn
inside each replica. This is the cut Gram contraction used by Lemma 32.
-/
namespace ReflectedEntropy.CutGramMatrix
noncomputable section
open Equiv TensorContractions NetworkReplicaGraph NetworkReplicaSewing NetworkReplicaMatrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] {J : T → Type*} [∀ t, Fintype (J t)]

abbrev Input (cut : T → Bool) (J : T → Type*) := (t : {t : T // cut t = true}) → J t.val
abbrev Output (cut : T → Bool) (J : T → Type*) := (t : {t : T // cut t ≠ true}) → J t.val

/-- Assemble the actual cut and output indices into one boundary assignment. -/
def assemble (cut : T → Bool) (i : Input cut J) (o : Output cut J) : (t : T) → J t :=
  fun t => if h : cut t = true then i ⟨t, h⟩ else o ⟨t, h⟩

/-- Partial trace over the physical outputs, with the cut indices retained. -/
def partialTrace (cut : T → Bool) [Fintype (Output cut J)] (M : Matrix ((t : T) → J t) ((t : T) → J t) ℂ) :
    Matrix (Input cut J) (Input cut J) ℂ :=
  fun i j => ∑ o : Output cut J, M (assemble cut i o) (assemble cut j o)

/-- The cut Gram of an actual boundary amplitude. Its transpose is the
usual right Gram of the output-by-input amplitude matrix. -/
theorem partialTrace_rankOne (cut : T → Bool) [Fintype (Output cut J)] (ψ : ((t : T) → J t) → ℂ) (i j : Input cut J) :
    partialTrace cut (fun b c => ψ b * star (ψ c)) i j =
      ∑ o : Output cut J, ψ (assemble cut i o) * star (ψ (assemble cut j o)) := rfl

/-- Actual partial traces preserve Hermiticity. -/
theorem partialTrace_isHermitian (cut : T → Bool) [Fintype (Output cut J)]
    (M : Matrix ((t : T) → J t) ((t : T) → J t) ℂ) (hM : M.IsHermitian) :
    (partialTrace cut M).IsHermitian := by
  ext i j
  change star (∑ o : Output cut J, M (assemble cut j o) (assemble cut i o)) = _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro o _
  exact congrFun (congrFun hM (assemble cut i o)) (assemble cut j o)

/-- The replica boundary change of variables is an actual finite equivalence. -/
def replicaEquiv (cut : T → Bool) (α : Type*) :
    ((α → Input cut J) × (α → Output cut J)) ≃ (α → (t : T) → J t) where
  toFun p r := assemble cut (p.1 r) (p.2 r)
  invFun b := (fun r t => b r t.val, fun r t => b r t.val)
  left_inv p := by
    apply Prod.ext
    · funext r t
      simp [assemble, t.property]
    · funext r t
      simp [assemble, t.property]
  right_inv b := by
    funext r t
    simp only [assemble]
    split_ifs <;> rfl

/-- Ordinary trace words of cut partial traces equal actual boundary sewing:
cut indices rotate once and output indices stay in their own replica. -/
theorem trace_partialTrace_word (n : ℕ) (cut : T → Bool)
    [Fintype (Input cut J)] [DecidableEq (Input cut J)] [Fintype (Output cut J)] [Fintype ((t : T) → J t)]
    (M : Fin (n + 1) → Matrix ((t : T) → J t) ((t : T) → J t) ℂ) :
    Matrix.trace (List.ofFn (fun r => partialTrace cut (M r))).prod =
      ∑ b : Fin (n + 1) → (t : T) → J t, ∏ r,
        M r (b r) (fun t => b (if cut t = true then finRotate (n + 1) r else r) t) := by
  have HH := trace_matrix_word n (fun r => partialTrace cut (M r))
  convert HH.trans ?_ using 1
  · congr 2
    exact congrArg (fun e : DecidableEq (Input cut J) =>
      @Matrix.one (Input cut J) ℂ e Complex.instZero Complex.instOne) (Subsingleton.elim _ _)
  simp only [partialTrace]
  simp_rw [Fintype.prod_sum]
  calc
    _ = ∑ p : (Fin (n + 1) → Input cut J) × (Fin (n + 1) → Output cut J),
        ∏ r, M r (assemble cut (p.1 r) (p.2 r))
          (assemble cut (p.1 (finRotate (n + 1) r)) (p.2 r)) := by
      symm
      exact Fintype.sum_prod_type (fun p : (Fin (n + 1) → Input cut J) ×
        (Fin (n + 1) → Output cut J) => ∏ r, M r (assemble cut (p.1 r) (p.2 r))
          (assemble cut (p.1 (finRotate (n + 1) r)) (p.2 r)))
    _ = _ := by
      apply Fintype.sum_equiv (replicaEquiv cut (Fin (n + 1)))
      intro p
      apply Finset.prod_congr rfl
      intro r _
      apply congrArg (M r (assemble cut (p.1 r) (p.2 r)))
      funext t
      by_cases h : cut t = true <;> simp [replicaEquiv, assemble, h]

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Actual centered or raw cut boundary matrix, obtained by contracting
local vertex matrices and tracing the physical boundary outputs. -/
def cutMatrix (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (cut : Terminal active → Bool)
    [Fintype (Output cut (fun v => LocalIndex ends d v.val))]
    (F : (v : {v : V // active v = true}) → LocalIndex ends d v.val → LocalIndex ends d v.val → ℂ) :
    Matrix (Input cut (fun v => LocalIndex ends d v.val))
      (Input cut (fun v => LocalIndex ends d v.val)) ℂ :=
  partialTrace cut (openDouble ends d active F)

/-- The genuine cut Gram word is a terminal-pinned graph matrix replica.
This theorem supplies the matrix-to-replica identification, rather than
assuming a trace/graph moment formula. -/
theorem trace_cutMatrix_word (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (cut : Terminal active → Bool)
    [Fintype (Input cut (fun v => LocalIndex ends d v.val))]
    [DecidableEq (Input cut (fun v => LocalIndex ends d v.val))]
    [Fintype (Output cut (fun v => LocalIndex ends d v.val))]
    [Fintype (Boundary ends d active)]
    (F : Fin (n + 1) → (v : {v : V // active v = true}) →
      LocalIndex ends d v.val → LocalIndex ends d v.val → ℂ) :
    Matrix.trace (List.ofFn (fun r => cutMatrix ends d active cut (F r))).prod =
      matrixReplica ends d active F
        (fun v => if h : active v ≠ true then
          if cut ⟨v, h⟩ = true then (finRotate (n + 1))⁻¹ else 1 else 1) := by
  unfold cutMatrix
  rw [trace_partialTrace_word n cut (fun r => openDouble ends d active (F r))]
  unfold matrixReplica
  apply Finset.sum_congr (by apply Finset.ext; intro b; simp only [Finset.mem_univ])
  intro b _
  apply Finset.prod_congr rfl
  intro r _
  apply congrArg (openDouble ends d active (F r) (b r))
  funext v
  simp only [v.property, dite_true]
  by_cases h : cut v = true <;> simp [h]

/-- Equal factors give a genuine matrix trace power. -/
theorem trace_cutMatrix_power (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (cut : Terminal active → Bool)
    [Fintype (Input cut (fun v => LocalIndex ends d v.val))]
    [DecidableEq (Input cut (fun v => LocalIndex ends d v.val))]
    [Fintype (Output cut (fun v => LocalIndex ends d v.val))]
    [Fintype (Boundary ends d active)]
    (F : (v : {v : V // active v = true}) →
      LocalIndex ends d v.val → LocalIndex ends d v.val → ℂ) :
    Matrix.trace (cutMatrix ends d active cut F ^ (n + 1)) =
      matrixReplica ends d active (fun _ : Fin (n + 1) => F)
        (fun v => if h : active v ≠ true then
          if cut ⟨v, h⟩ = true then (finRotate (n + 1))⁻¹ else 1 else 1) := by
  have H := trace_cutMatrix_word n ends d active cut (fun _ => F)
  simpa only [List.ofFn_const, List.prod_replicate] using H

#print axioms partialTrace_rankOne
#print axioms partialTrace_isHermitian
#print axioms trace_partialTrace_word
#print axioms trace_cutMatrix_word
#print axioms trace_cutMatrix_power
end
end ReflectedEntropy.CutGramMatrix
