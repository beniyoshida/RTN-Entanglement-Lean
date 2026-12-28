import MatrixPurificationApprox
import PurificationNormalization
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Rectangular Gram flatness on the actual nonzero spectral support -/
namespace ReflectedEntropy.GramSupportFlatness
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A rectangular matrix's nonzero left-Gram spectrum is close to one
whenever its right Gram matrix is close to the identity. -/
theorem nonzero_left_gram_eigenvalue_flat (T : Matrix A B ℂ) (i : A)
    (hi : (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian.eigenvalues i ≠ 0) :
    |(Matrix.posSemidef_self_mul_conjTranspose T).isHermitian.eigenvalues i - 1| ≤
      ‖Tᴴ * T - 1‖ := by
  let hD := (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian
  let v : EuclideanSpace ℂ A := hD.eigenvectorBasis i
  let w : EuclideanSpace ℂ B := Matrix.toEuclideanLin Tᴴ v
  let eig : ℝ := hD.eigenvalues i
  have hv : v ≠ 0 := hD.eigenvectorBasis.orthonormal.ne_zero i
  have heig : (T * Tᴴ) *ᵥ (v : A → ℂ) = eig • (v : A → ℂ) := hD.mulVec_eigenvectorBasis i
  have hw : w ≠ 0 := by
    intro hwzero
    have hwfun : Tᴴ *ᵥ (v : A → ℂ) = 0 := by
      exact congrArg (fun u : EuclideanSpace ℂ B => (u : B → ℂ)) hwzero
    have he : eig • (v : A → ℂ) = 0 := by
      rw [← heig, ← mulVec_mulVec, hwfun, mulVec_zero]
    have hvzero : (v : A → ℂ) = 0 := (smul_eq_zero.mp he).resolve_left hi
    exact hv ((WithLp.equiv 2 _).injective hvzero)
  have hew : (Tᴴ * T - 1) *ᵥ (w : B → ℂ) = (eig - 1) • (w : B → ℂ) := by
    change (Tᴴ * T - 1) *ᵥ (Tᴴ *ᵥ (v : A → ℂ)) =
      (eig - 1) • (Tᴴ *ᵥ (v : A → ℂ))
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← mulVec_mulVec,
      mulVec_mulVec (v : A → ℂ) T Tᴴ,
      heig, Matrix.mulVec_smul, sub_smul, one_smul]
  have hew' : Matrix.toEuclideanCLM (n := B) (𝕜 := ℂ) (Tᴴ * T - 1) w = (eig - 1) • w := by
    apply (WithLp.equiv 2 _).injective
    exact hew
  have H := (Matrix.toEuclideanCLM (n := B) (𝕜 := ℂ) (Tᴴ * T - 1)).le_opNorm w
  rw [hew', norm_smul, Real.norm_eq_abs] at H
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  exact (mul_le_mul_right hnorm).mp H

omit [DecidableEq A] in
theorem rank_left_gram_of_flat (T : Matrix A B ℂ) (hflat : ‖Tᴴ * T - 1‖ < 1) :
    (T * Tᴴ).rank = Fintype.card B := by
  have hu : IsUnit (Tᴴ * T) := by
    have H : ‖1 - Tᴴ * T‖ < 1 := by rwa [norm_sub_rev]
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one H
  rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self T]
  exact Matrix.rank_of_isUnit _ hu

/-- The denominator is the fixed cut-space dimension, with no supplied
rank identity. Full rank and all support estimates follow on the same
operator-flat event. -/
theorem purification_normalization_of_right_gram_flat [Nonempty B]
    (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ T : Matrix A B ℂ,
      ‖Tᴴ * T - 1‖ ≤ δ →
      |ReflectedState.frobeniusSq (cfc (fun x : ℝ => x ^ a) (T * Tᴴ)) /
        Fintype.card B - 1| ≤ ε := by
  obtain ⟨r, hr, H⟩ := PurificationNormalization.purification_normalization_near_one
    (A := A) a ha ε hε
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro T hT
  have hflat : ‖Tᴴ * T - 1‖ < 1 := hT.trans_lt
    ((min_le_right _ _).trans_lt (by norm_num))
  have hrank := rank_left_gram_of_flat T hflat
  have hpos : 0 < (T * Tᴴ).rank := by rw [hrank]; exact Fintype.card_pos
  have he := H (T * Tᴴ) (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian hpos
    (fun i hi => (nonzero_left_gram_eigenvalue_flat T i hi).trans
      (hT.trans (min_le_left _ _)))
  simpa only [hrank] using he

theorem normalized_purification_polynomial_error [Nonempty B]
    (a : ℝ) (ha : 0 < a) (J : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (T : Matrix A B ℂ) (t : ℝ), 0 ≤ t → t < δ → ‖Tᴴ * T - 1‖ ≤ t →
        SchattenInequalities.frobeniusNorm
          (((Real.sqrt (Fintype.card B))⁻¹ : ℂ) •
            (cfc (fun x : ℝ => x ^ a) (T * Tᴴ) -
              cfc (PurificationTaylor.scalarPolynomial a J).eval (T * Tᴴ))) ≤
          C * t ^ (J + 1) := by
  obtain ⟨C, δ, hC, hδ, hδhalf, H⟩ :=
    MatrixPurificationApprox.purification_polynomial_error (A := A) a ha J
  refine ⟨C, δ, hC, hδ, hδhalf.trans_lt (by norm_num), ?_⟩
  intro T t ht htδ hT
  have hflat : ‖Tᴴ * T - 1‖ < 1 := hT.trans_lt (htδ.trans (hδhalf.trans_lt (by norm_num)))
  have hrank := rank_left_gram_of_flat T hflat
  have hs : 0 < Real.sqrt (Fintype.card B) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := B))
  have he := H (T * Tᴴ) (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian t ht htδ
    (fun i hi => (nonzero_left_gram_eigenvalue_flat T i hi).trans hT)
  rw [hrank] at he
  rw [SchattenInequalities.frobeniusNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs]
  calc
    _ ≤ (Real.sqrt (Fintype.card B))⁻¹ *
        (Real.sqrt (Fintype.card B) * (C * t ^ (J + 1))) :=
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hs.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

#print axioms nonzero_left_gram_eigenvalue_flat
#print axioms rank_left_gram_of_flat
#print axioms purification_normalization_of_right_gram_flat
#print axioms normalized_purification_polynomial_error
end
end ReflectedEntropy.GramSupportFlatness
