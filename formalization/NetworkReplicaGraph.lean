import TensorContractions
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Actual open graph boundary matrices and terminal replica sewing

Boundary indices are the actual tensor-leg indices at terminal vertices.
The state and double matrix are explicit bond-index contractions. Summing
boundary replica indices produces the prescribed terminal permutation deltas.
-/

namespace ReflectedEntropy.NetworkReplicaGraph
noncomputable section
open Equiv TensorContractions TensorNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {V E α : Type*} [Fintype V] [Fintype E] [Fintype α]

abbrev Terminal (active : V → Bool) := {v : V // active v ≠ true}
abbrev Boundary (ends : E → V × V) (d : E → ℕ) (active : V → Bool) :=
  (v : Terminal active) → LocalIndex ends d v.val

/-- The boundary kernel imposes the actual terminal tensor-leg values. -/
def boundaryKernel (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (b : Boundary ends d active) (i : (e : E) → Fin (d e)) : ℂ :=
  ∏ v : Terminal active, if b v = graphAssignment ends d v.val i then 1 else 0

/-- All terminal kernels are real Kronecker products. -/
theorem star_boundaryKernel (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (b : Boundary ends d active) (i : (e : E) → Fin (d e)) :
    star (boundaryKernel ends d active b i) = boundaryKernel ends d active b i := by
  simp only [boundaryKernel, star_prod]
  apply Finset.prod_congr rfl
  intro v _
  split_ifs <;> simp

/-- The actual open graph state amplitude. Gaussian tensors occur only at active vertices. -/
def openAmplitude (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : Boundary ends d active) : ℂ :=
  ∑ i : (e : E) → Fin (d e), boundaryKernel ends d active b i *
    ∏ v : {v : V // active v = true}, tensorEntry x v.val (graphAssignment ends d v.val i)

/-- The actual boundary double contraction, allowing centered or deterministic
local doubles as well as raw Gaussian outer products. -/
def openDouble (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (F : (v : {v : V // active v = true}) → LocalIndex ends d v.val →
      LocalIndex ends d v.val → ℂ) :
    Matrix (Boundary ends d active) (Boundary ends d active) ℂ := fun b c =>
  ∑ i : (e : E) → Fin (d e), ∑ j : (e : E) → Fin (d e),
    (boundaryKernel ends d active b i * boundaryKernel ends d active c j) *
      ∏ v : {v : V // active v = true}, F v (graphAssignment ends d v.val i)
        (graphAssignment ends d v.val j)

/-- Raw local Gaussian doubles give precisely the outer matrix of the actual
open boundary state, without assuming a tensor-network contraction identity. -/
theorem openDouble_raw (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b c : Boundary ends d active) :
    openDouble ends d active (fun v i j => tensorEntry x v.val i * star (tensorEntry x v.val j)) b c =
      openAmplitude ends d active x b * star (openAmplitude ends d active x c) := by
  unfold openDouble openAmplitude
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, star_mul, star_prod, star_boundaryKernel]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib]
  ring

/-- All ket terminal kernels together specify a unique replicated boundary assignment. -/
theorem ket_kernel_indicator (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (i : α → (e : E) → Fin (d e)) (b : α → Boundary ends d active) :
    (∏ r, boundaryKernel ends d active (b r) (i r)) =
      if b = (fun (r : α) (v : Terminal active) => graphAssignment ends d v.val (i r)) then 1 else 0 := by
  unfold boundaryKernel
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one]
  have heq : (∀ r v, b r v = graphAssignment ends d v.val (i r)) ↔
      b = (fun (r : α) (v : Terminal active) => graphAssignment ends d v.val (i r)) := by
    constructor
    · intro h; funext r v; exact h r v
    · intro h; subst b; simp
  simp only [heq]

/-- Sewing all actual boundary indices gives exactly the requested terminal
permutation contraction. The inverse in the bra assignment fixes orientation. -/
theorem boundary_sewing (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (τ : V → Perm α) (i j : α → (e : E) → Fin (d e)) :
    (∑ b : α → Boundary ends d active,
      (∏ r, boundaryKernel ends d active (b r) (i r)) *
      ∏ r, boundaryKernel ends d active (fun v => b ((τ v.val)⁻¹ r) v) (j r)) =
      ∏ v : Terminal active, ∏ r,
        if graphAssignment ends d v.val (j (τ v.val r)) =
          graphAssignment ends d v.val (i r) then (1 : ℂ) else 0 := by
  conv_lhs =>
    arg 2
    ext b
    arg 1
    rw [ket_kernel_indicator]
  rw [Finset.sum_eq_single (fun (r : α) (v : Terminal active) => graphAssignment ends d v.val (i r))]
  · simp only [if_pos rfl, if_true, one_mul, boundaryKernel]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro v _
    have H := Equiv.prod_comp (τ v.val) (fun r =>
      if graphAssignment ends d v.val (i ((τ v.val)⁻¹ r)) =
        graphAssignment ends d v.val (j r) then (1 : ℂ) else 0)
    rw [← H]
    apply Finset.prod_congr rfl
    intro r _
    simp only [Perm.inv_apply_self]
    split_ifs with h h' <;> simp_all
  · intro b _ hb
    rw [if_neg hb, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

#print axioms star_boundaryKernel
#print axioms openDouble_raw
#print axioms ket_kernel_indicator
#print axioms boundary_sewing

end
end ReflectedEntropy.NetworkReplicaGraph
