import SchattenInequalities

/-!
# Constructed singular vectors

The left basis is the spectral basis of `C Cᴴ`; the right vectors are the
normalized nonzero rows of `Uᴴ C`. No singular-vector decomposition is supplied
as an external hypothesis.
-/

namespace ReflectedEntropy.SchattenBasis

noncomputable section

open scoped BigOperators ComplexOrder
open Matrix ReflectedState SingularValueMoments SchattenInequalities

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

def leftMatrix (C : Matrix A B ℂ) : Matrix A A ℂ :=
  (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.eigenvectorUnitary

def diagonalRows (C : Matrix A B ℂ) : Matrix A B ℂ := (leftMatrix C)ᴴ * C

def rawRightVector (C : Matrix A B ℂ) (a : A) : EuclideanSpace ℂ B :=
  (WithLp.equiv 2 _).symm (diagonalRows C a)

def rightVector (C : Matrix A B ℂ) (a : A) : EuclideanSpace ℂ B :=
  ((singularValue C a : ℂ)⁻¹) • rawRightVector C a

theorem leftMatrix_star_mul (C : Matrix A B ℂ) : (leftMatrix C)ᴴ * leftMatrix C = 1 := by
  simpa only [leftMatrix, star_eq_conjTranspose] using
    unitary.coe_star_mul_self (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.eigenvectorUnitary

theorem leftMatrix_mul_star (C : Matrix A B ℂ) : leftMatrix C * (leftMatrix C)ᴴ = 1 := by
  simpa only [leftMatrix, star_eq_conjTranspose] using
    unitary.coe_mul_star_self (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.eigenvectorUnitary

theorem reconstruct_diagonalRows (C : Matrix A B ℂ) : leftMatrix C * diagonalRows C = C := by
  rw [diagonalRows, ← Matrix.mul_assoc, leftMatrix_mul_star, Matrix.one_mul]

theorem diagonalRows_gram (C : Matrix A B ℂ) :
    diagonalRows C * (diagonalRows C)ᴴ = Matrix.diagonal (fun a => (gramEigenvalue C a : ℂ)) := by
  simp only [diagonalRows, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simpa only [leftMatrix, star_eq_conjTranspose, Matrix.mul_assoc, gramEigenvalue,
    Function.comp_def] using
    (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.star_mul_self_mul_eq_diagonal

theorem rawRightVector_inner (C : Matrix A B ℂ) (a b : A) :
    @inner ℂ _ _ (rawRightVector C a) (rawRightVector C b) =
      if b = a then (gramEigenvalue C b : ℂ) else 0 := by
  rw [rawRightVector, rawRightVector, inner_matrix_row_row, diagonalRows_gram]
  rfl

theorem rawRightVector_norm_sq (C : Matrix A B ℂ) (a : A) :
    ‖rawRightVector C a‖ ^ 2 = gramEigenvalue C a := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), rawRightVector_inner]
  simp

theorem rawRightVector_norm (C : Matrix A B ℂ) (a : A) :
    ‖rawRightVector C a‖ = singularValue C a := by
  rw [singularValue, ← rawRightVector_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem rightVector_norm_one (C : Matrix A B ℂ) (a : A)
    (ha : a ∈ positiveSingularSpectrum C) : ‖rightVector C a‖ = 1 := by
  rw [rightVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (singularValue_nonneg C a), rawRightVector_norm]
  exact inv_mul_cancel₀ (ne_of_gt (positiveSingularSpectrum_pos C a ha))

/-- The actual right singular vectors indexed by positive Gram eigenspaces
form an orthonormal family. -/
theorem rightVector_orthonormal (C : Matrix A B ℂ) :
    Orthonormal ℂ (fun a : {a // a ∈ positiveSingularSpectrum C} => rightVector C a) := by
  rw [orthonormal_iff_ite]
  intro a b
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, rightVector_norm_one C a a.2]
    norm_num
  · have hne : b.val ≠ a.val := fun h => hab (Subtype.ext h.symm)
    rw [if_neg hab]
    rw [rightVector, rightVector, inner_smul_left, inner_smul_right, rawRightVector_inner,
      if_neg hne]
    simp

theorem rawRightVector_eq_singular_smul (C : Matrix A B ℂ) (a : A) :
    rawRightVector C a = (singularValue C a : ℂ) • rightVector C a := by
  by_cases hz : singularValue C a = 0
  · have hr : rawRightVector C a = 0 := norm_eq_zero.mp (by rw [rawRightVector_norm, hz])
    simp [hz, hr]
  · rw [rightVector, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hz), one_smul]

theorem norm_inner_rawRightVector (C D : Matrix A B ℂ) (a b : A) :
    ‖@inner ℂ _ _ (rawRightVector D b) (rawRightVector C a)‖ =
      singularValue C a * singularValue D b *
        ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖ := by
  rw [rawRightVector_eq_singular_smul D b, rawRightVector_eq_singular_smul C a,
    inner_smul_left, inner_smul_right]
  simp [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (singularValue_nonneg D b), abs_of_nonneg (singularValue_nonneg C a),
    mul_assoc, mul_comm, mul_left_comm]

theorem unitary_row_norm_sq_sum (W : Matrix A A ℂ) (hW : W * Wᴴ = 1) (a : A) :
    ∑ b, ‖W a b‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hW a) a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hreal := congrArg Complex.re h
  simpa only [Complex.re_sum, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.one_re] using hreal

theorem unitary_col_norm_sq_sum (W : Matrix A A ℂ) (hW : Wᴴ * W = 1) (a : A) :
    ∑ b, ‖W b a‖ ^ 2 = 1 := by
  have h := unitary_row_norm_sq_sum Wᴴ (by simpa using hW) a
  simpa only [Matrix.conjTranspose_apply, norm_star] using h

def leftOverlap (C D : Matrix A B ℂ) : Matrix A A ℂ := (leftMatrix D)ᴴ * leftMatrix C

theorem leftOverlap_mul_star (C D : Matrix A B ℂ) : leftOverlap C D * (leftOverlap C D)ᴴ = 1 := by
  simp only [leftOverlap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (leftMatrix C), leftMatrix_mul_star,
    Matrix.one_mul, leftMatrix_star_mul]

theorem leftOverlap_star_mul (C D : Matrix A B ℂ) : (leftOverlap C D)ᴴ * leftOverlap C D = 1 := by
  simp only [leftOverlap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (leftMatrix D), leftMatrix_mul_star,
    Matrix.one_mul, leftMatrix_star_mul]

theorem trace_pairing_eq_sum_rows (C D : Matrix A B ℂ) :
    Matrix.trace (C * Dᴴ) = ∑ a, ∑ b, leftOverlap C D b a *
      @inner ℂ _ _ (rawRightVector D b) (rawRightVector C a) := by
  have heq : C * Dᴴ = leftMatrix C * (diagonalRows C * (diagonalRows D)ᴴ) * (leftMatrix D)ᴴ := by
    conv_lhs => rw [← reconstruct_diagonalRows C, ← reconstruct_diagonalRows D]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [heq, Matrix.trace_mul_cycle]
  simp only [leftOverlap, rawRightVector, inner_matrix_row_row, Matrix.trace,
    Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]

#print axioms leftMatrix_star_mul
#print axioms leftMatrix_mul_star
#print axioms reconstruct_diagonalRows
#print axioms diagonalRows_gram
#print axioms rawRightVector_inner
#print axioms rawRightVector_norm_sq
#print axioms rawRightVector_norm
#print axioms rightVector_norm_one
#print axioms rightVector_orthonormal
#print axioms rawRightVector_eq_singular_smul
#print axioms norm_inner_rawRightVector
#print axioms unitary_row_norm_sq_sum
#print axioms unitary_col_norm_sq_sum
#print axioms leftOverlap_mul_star
#print axioms leftOverlap_star_mul
#print axioms trace_pairing_eq_sum_rows

end
end ReflectedEntropy.SchattenBasis
