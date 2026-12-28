import UnequalMatrixSewing

/-! # Conjugation and orientation of actual replica boundary words

Independent changes of replica coordinates turn conjugation into inversion of
each boundary permutation. Two matching twists are involutions, so alternating
realignment words of Hermitian matrices are real. This reconciles forward
matrix-power sewing with the inverse-bra convention of the graph replica API.
-/

namespace ReflectedEntropy.MatrixTwistConjugation
noncomputable section
open Equiv Matrix UnequalBoundary UnequalMatrixSewing BoundaryPermutations ReflectedState
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) := Classical.decEq _
set_option maxHeartbeats 1600000

variable {I A B C : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype C]

def twoIndexEquiv (σ τ : Perm I) : (I → A × B) ≃ (I → A × B) where
  toFun z i := ((z (σ i)).1, (z (τ i)).2)
  invFun z i := ((z (σ⁻¹ i)).1, (z (τ⁻¹ i)).2)
  left_inv z := by funext i; simp only [Perm.apply_inv_self, Prod.mk.eta]
  right_inv z := by funext i; simp only [Perm.inv_apply_self, Prod.mk.eta]

def twoWord (F : I → Matrix (A × B) (A × B) ℂ) (σ τ : Perm I) : ℂ :=
  ∑ z : I → A × B, ∏ i, F i (z i) ((z (σ i)).1, (z (τ i)).2)

theorem star_twoWord (F : I → Matrix (A × B) (A × B) ℂ) (hF : ∀ i, (F i).IsHermitian)
    (σ τ : Perm I) : star (twoWord F σ τ) = twoWord F σ⁻¹ τ⁻¹ := by
  unfold twoWord
  rw [star_sum]
  simp_rw [star_prod]
  apply Fintype.sum_equiv (twoIndexEquiv σ τ)
  intro z
  apply Finset.prod_congr rfl
  intro i _
  rw [(hF i).apply]
  simp only [twoIndexEquiv, Equiv.coe_fn_mk, Perm.apply_inv_self, Prod.mk.eta]

theorem gA_inv (ell : ℕ) : (gA ell)⁻¹ = gA ell := by
  simp only [gA, _root_.mul_inv_rev, inv_inv, gB_inv, mul_assoc]

theorem alternatingTrace_star (ell : ℕ) (hell : 0 < ell)
    (Y : Replica ell → Matrix (A × B) (A × B) ℂ) (hY : ∀ d, (Y d).IsHermitian) :
    star (alternatingTrace ell Y) = alternatingTrace ell Y := by
  have heq : alternatingTrace ell Y = twoWord Y (gA ell) (gB ell) := by
    unfold twoWord
    convert alternatingTrace_eq_matchings ell hell Y hY using 1
    apply Finset.sum_congr (by ext z; simp)
    intro z _
    rfl
  rw [heq, star_twoWord Y hY, gA_inv, gB_inv]

def threeIndexEquiv (σ τ ρ : Perm I) : (I → (A × B) × C) ≃ (I → (A × B) × C) where
  toFun z i := (((z (σ i)).1.1, (z (τ i)).1.2), (z (ρ i)).2)
  invFun z i := (((z (σ⁻¹ i)).1.1, (z (τ⁻¹ i)).1.2), (z (ρ⁻¹ i)).2)
  left_inv z := by funext i; simp only [Perm.apply_inv_self, Prod.mk.eta]
  right_inv z := by funext i; simp only [Perm.inv_apply_self, Prod.mk.eta]

def threeWord (F : I → Matrix ((A × B) × C) ((A × B) × C) ℂ) (σ τ ρ : Perm I) : ℂ :=
  ∑ z : I → (A × B) × C, ∏ i,
    F i (z i) (((z (σ i)).1.1, (z (τ i)).1.2), (z (ρ i)).2)

theorem star_threeWord (F : I → Matrix ((A × B) × C) ((A × B) × C) ℂ)
    (hF : ∀ i, (F i).IsHermitian) (σ τ ρ : Perm I) :
    star (threeWord F σ τ ρ) = threeWord F σ⁻¹ τ⁻¹ ρ⁻¹ := by
  unfold threeWord
  rw [star_sum]
  simp_rw [star_prod]
  apply Fintype.sum_equiv (threeIndexEquiv σ τ ρ)
  intro z
  apply Finset.prod_congr rfl
  intro i _
  rw [(hF i).apply]
  simp only [threeIndexEquiv, Equiv.coe_fn_mk, Perm.apply_inv_self, Prod.mk.eta]

/-- Exact agreement with the inverse-bra convention used by `matrixReplica`.
The boundary twists are the actual forward sewn permutations. -/
theorem alternatingTrace_eq_inverse_boundaryWord (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ)
    (D : Matrix ((A × B) × C) ((A × B) × C) ℂ) (hD : D.IsHermitian) :
    alternatingTrace ell (fun d => (partialTraceRight D) ^ (k d + 1)) =
      threeWord (fun _ : Label k => D) (sewn k (gA ell))⁻¹ (sewn k (gB ell))⁻¹ 1 := by
  have heq : alternatingTrace ell (fun d => (partialTraceRight D) ^ (k d + 1)) =
      threeWord (fun _ : Label k => D) (sewn k (gA ell)) (sewn k (gB ell)) 1 := by
    unfold threeWord
    convert alternatingTrace_partialTrace_powers ell hell k D hD using 1
    apply Finset.sum_congr (by ext z; simp)
    intro z _
    rfl
  calc
    _ = star (alternatingTrace ell (fun d => (partialTraceRight D) ^ (k d + 1))) :=
      (alternatingTrace_star ell hell _ (fun d => (partialTraceRight_isHermitian D hD).pow _)).symm
    _ = star (threeWord (fun _ : Label k => D) (sewn k (gA ell)) (sewn k (gB ell)) 1) :=
      congrArg star heq
    _ = _ := by rw [star_threeWord _ (fun _ => hD), inv_one]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem outer_isHermitian (ψ : (A × B) × C → ℂ) : (Realignment.outer ψ).IsHermitian := by
  ext i j
  simp [Realignment.outer, Matrix.conjTranspose_apply, mul_comm]

theorem alternatingTrace_rawDensity (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ) (ψ : (A × B) × C → ℂ) :
    alternatingTrace ell (fun d => (partialTraceRight (Realignment.outer ψ)) ^ (k d + 1)) =
      threeWord (fun _ : Label k => Realignment.outer ψ)
        (sewn k (gA ell))⁻¹ (sewn k (gB ell))⁻¹ 1 :=
  alternatingTrace_eq_inverse_boundaryWord ell hell k _ (outer_isHermitian ψ)

#print axioms twoIndexEquiv
#print axioms star_twoWord
#print axioms gA_inv
#print axioms alternatingTrace_star
#print axioms threeIndexEquiv
#print axioms star_threeWord
#print axioms alternatingTrace_eq_inverse_boundaryWord
#print axioms outer_isHermitian
#print axioms alternatingTrace_rawDensity

end
end ReflectedEntropy.MatrixTwistConjugation
