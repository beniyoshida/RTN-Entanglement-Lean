import NetworkReplicaDualSewing
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Actual local-double network matrices are Hermitian -/
namespace ReflectedEntropy.NetworkReplicaHermitian
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph NetworkReplicaDualSewing
  CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {V E ι : Type*} [Fintype V] [Fintype E] [Fintype ι]

theorem star_gaussianDouble (x : ι → Bool → ℝ) (i j : ι) :
    star (gaussianDouble x j i) = gaussianDouble x i j := by
  simp only [gaussianDouble, star_mul, star_star, mul_comm]

theorem star_centeredDouble (x : ι → Bool → ℝ) (i j : ι) :
    star (centeredDouble x j i) = centeredDouble x i j := by
  classical
  unfold centeredDouble delta
  rw [star_sub, star_gaussianDouble]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

/-- Hermitian local doubles give a genuine Hermitian contracted boundary matrix. -/
theorem openDouble_isHermitian (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (F : (v : {v : V // active v = true}) → LocalIndex ends d v.val →
      LocalIndex ends d v.val → ℂ)
    (hF : ∀ v i j, star (F v j i) = F v i j) :
    (openDouble ends d active F).IsHermitian := by
  ext b c
  change star (∑ i : (e : E) → Fin (d e), ∑ j : (e : E) → Fin (d e),
    (boundaryKernel ends d active c i * boundaryKernel ends d active b j) *
      ∏ v : {v : V // active v = true}, F v (graphAssignment ends d v.val i)
        (graphAssignment ends d v.val j)) = _
  rw [star_sum]
  simp only [star_sum, star_mul, star_prod, star_boundaryKernel]
  rw [Finset.sum_comm]
  unfold openDouble
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have HP : (∏ v : {v : V // active v = true},
      star (F v (graphAssignment ends d v.val j) (graphAssignment ends d v.val i))) =
      ∏ v : {v : V // active v = true},
        F v (graphAssignment ends d v.val i) (graphAssignment ends d v.val j) := by
    apply Finset.prod_congr rfl
    intro v _
    exact hF v _ _
  rw [HP]
  ring

theorem raw_openDouble_isHermitian (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (openDouble ends d bulk (rawLocal ends d bulk x)).IsHermitian :=
  openDouble_isHermitian ends d bulk _ (fun v i j => star_gaussianDouble (x v.val) i j)

theorem component_openDouble_isHermitian (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (openDouble ends d bulk (componentLocal ends d bulk selected x)).IsHermitian := by
  apply openDouble_isHermitian
  intro v i j
  unfold componentLocal
  by_cases h : selected v.val = true
  · simp only [h, if_true]
    unfold centeredDouble delta
    rw [star_sub, star_gaussianDouble]
    by_cases he : i = j
    · subst j; simp
    · simp [he, Ne.symm he]
  · simp only [h, Bool.false_eq_true, if_false]
    unfold delta
    by_cases he : i = j
    · subst j; simp
    · simp [he, Ne.symm he]

#print axioms star_gaussianDouble
#print axioms star_centeredDouble
#print axioms openDouble_isHermitian
#print axioms raw_openDouble_isHermitian
#print axioms component_openDouble_isHermitian
end
end ReflectedEntropy.NetworkReplicaHermitian
