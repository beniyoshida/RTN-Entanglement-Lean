import GramSupportFlatness
import Mathlib.Tactic.NoncommRing

/-! # The actual two-cut-map spectral flatness estimate -/
namespace ReflectedEntropy.GramPairFlatness
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
theorem weighted_gram_factor (L : Matrix A B ℂ) {S : Matrix B B ℂ} (hS : S.PosSemidef) :
    L * S * Lᴴ = (L * hS.sqrt) * (L * hS.sqrt)ᴴ := by
  rw [Matrix.conjTranspose_mul, hS.posSemidef_sqrt.isHermitian.eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc hS.sqrt hS.sqrt, hS.sqrt_mul_self]

omit [DecidableEq A] in
theorem weighted_right_gram_error (L : Matrix A B ℂ)
    {S : Matrix B B ℂ} (hS : S.PosSemidef) :
    ‖(L * hS.sqrt)ᴴ * (L * hS.sqrt) - 1‖ ≤
      ‖S‖ * ‖Lᴴ * L - 1‖ + ‖S - 1‖ := by
  have hstar : star hS.sqrt = hS.sqrt := hS.posSemidef_sqrt.isHermitian.eq
  have hnorm : ‖hS.sqrt‖ * ‖hS.sqrt‖ = ‖S‖ := by
    rw [← CStarRing.norm_self_mul_star, hstar, hS.sqrt_mul_self]
  have heq : (L * hS.sqrt)ᴴ * (L * hS.sqrt) - 1 =
      hS.sqrt * (Lᴴ * L - 1) * hS.sqrt + (S - 1) := by
    rw [Matrix.conjTranspose_mul, hS.posSemidef_sqrt.isHermitian.eq]
    calc
      _ = hS.sqrt * (Lᴴ * L - 1) * hS.sqrt + (hS.sqrt * hS.sqrt - 1) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc]
        abel
      _ = _ := by rw [hS.sqrt_mul_self]
  rw [heq]
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  calc
    _ ≤ ‖hS.sqrt * (Lᴴ * L - 1)‖ * ‖hS.sqrt‖ := norm_mul_le _ _
    _ ≤ (‖hS.sqrt‖ * ‖Lᴴ * L - 1‖) * ‖hS.sqrt‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by rw [mul_right_comm, hnorm]

omit [DecidableEq A] in
theorem weighted_right_gram_error_of_flat [Nonempty B] (L : Matrix A B ℂ)
    {S : Matrix B B ℂ} (hS : S.PosSemidef) (δ : ℝ) (hδ : 0 ≤ δ)
    (hL : ‖Lᴴ * L - 1‖ ≤ δ) (hR : ‖S - 1‖ ≤ δ) :
    ‖(L * hS.sqrt)ᴴ * (L * hS.sqrt) - 1‖ ≤ δ * (2 + δ) := by
  have hSbound : ‖S‖ ≤ 1 + δ := by
    have H := norm_add_le (S - 1) (1 : Matrix B B ℂ)
    rw [sub_add_cancel, norm_one] at H
    linarith
  calc
    _ ≤ ‖S‖ * ‖Lᴴ * L - 1‖ + ‖S - 1‖ := weighted_right_gram_error L hS
    _ ≤ (1 + δ) * δ + δ :=
      add_le_add (mul_le_mul hSbound hL (norm_nonneg _) (by linarith)) hR
    _ = _ := by ring

#print axioms weighted_gram_factor
#print axioms weighted_right_gram_error
#print axioms weighted_right_gram_error_of_flat
end
end ReflectedEntropy.GramPairFlatness
