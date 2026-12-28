import SchattenHolder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi

/-!
# Schatten triangle via a constructed norming matrix

A dual matrix is built from the actual Gram eigenbasis and right singular
vectors. Its Gram matrix and trace pairing are computed explicitly.
-/

namespace ReflectedEntropy.SchattenTriangle

noncomputable section
open scoped BigOperators ComplexOrder
open Matrix ReflectedState SingularValueMoments SchattenInequalities SchattenBasis SchattenHolder

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- The concrete unitary diagonal representation as a real star-algebra map. -/
def spectralHom (U : unitary (Matrix A A ℂ)) : (A → ℂ) →⋆ₐ[ℝ] Matrix A A ℂ where
  toFun d := (U : Matrix A A ℂ) * diagonal d * star (U : Matrix A A ℂ)
  map_one' := by simp [Pi.one_def]
  map_zero' := by simp [Pi.zero_def]
  map_add' d e := by
    change (U : Matrix A A ℂ) * diagonal (fun a => d a + e a) * star (U : Matrix A A ℂ) = _
    rw [← diagonal_add, mul_add, add_mul]
  map_mul' d e := by
    simp only [Pi.mul_def, mul_assoc]
    rw [← mul_assoc (star (U : Matrix A A ℂ)), unitary.coe_star_mul_self, one_mul,
      ← diagonal_mul_diagonal]
    simp only [mul_assoc]
  commutes' r := by
    rw [← mul_one (algebraMap ℝ (Matrix A A ℂ) r), ← unitary.coe_mul_star_self U,
      ← Algebra.left_comm, mul_assoc]
    rfl
  map_star' d := by
    simp only [Pi.star_def, StarMul.star_mul, star_star, mul_assoc, star_eq_conjTranspose,
      diagonal_conjTranspose, conjTranspose_conjTranspose]

theorem spectralHom_apply (U : unitary (Matrix A A ℂ)) (d : A → ℂ) :
    spectralHom U d = (U : Matrix A A ℂ) * diagonal d *
      star (U : Matrix A A ℂ) := rfl

theorem cfc_spectralHom (U : unitary (Matrix A A ℂ)) (d : A → ℝ) (f : ℝ → ℝ) :
    cfc f (spectralHom U (fun a => (d a : ℂ))) =
      spectralHom U (fun a => (f (d a) : ℂ)) := by
  have hd : _root_.IsSelfAdjoint (fun a => (d a : ℂ)) := by
    simp [_root_.IsSelfAdjoint, Pi.star_def]
  have hUd : _root_.IsSelfAdjoint (spectralHom U (fun a => (d a : ℂ))) := by
    exact hd.map (spectralHom U)
  have hc : Continuous (spectralHom U) := by
    change Continuous (fun d : A → ℂ => (U : Matrix A A ℂ) *
      diagonal d * star (U : Matrix A A ℂ))
    fun_prop
  have hspeca : ∀ a, spectrum ℝ (d a : ℂ) = {d a} :=
    fun a => CFC.spectrum_algebraMap_eq (R := ℝ) (A := ℂ) (d a)
  have hfinite : (⋃ a, spectrum ℝ (d a : ℂ)).Finite := by
    simp_rw [hspeca]
    simpa using Set.finite_range d
  have hf := hfinite.continuousOn f
  rw [← (spectralHom U).map_cfc f (fun a => (d a : ℂ))
    (by rwa [Pi.spectrum_eq]) hc hd hUd]
  congr 1
  rw [cfc_map_pi (S := ℝ) f (fun a => (d a : ℂ)) hf hd
    (fun a => by simp [_root_.IsSelfAdjoint])]
  ext a
  exact cfc_algebraMap (A := ℂ) (d a) f

theorem trace_cfc_spectralHom (U : unitary (Matrix A A ℂ)) (d : A → ℝ) (f : ℝ → ℝ) :
    trace (cfc f (spectralHom U (fun a => (d a : ℂ)))) = ((∑ a, f (d a) : ℝ) : ℂ) := by
  rw [cfc_spectralHom, spectralHom_apply, trace_mul_cycle]
  simp [unitary.coe_star_mul_self, Matrix.trace, Matrix.diag]

/-- A zero singular row contributes no normalized right vector. -/
theorem rightVector_zero_outside (C : Matrix A B ℂ) (a : A)
    (ha : a ∉ positiveSingularSpectrum C) : rightVector C a = 0 := by
  simp [rightVector, singularValue_zero_outside C a ha]

/-- Rows of the explicit dual witness before rotating back to the original basis. -/
def dualRows (C : Matrix A B ℂ) (p : ℝ) : Matrix A B ℂ :=
  fun a b => ((singularValue C a ^ (p - 1) : ℝ) : ℂ) * rightVector C a b

/-- The actual matrix that norms the Schatten p pairing. -/
def dualMatrix (C : Matrix A B ℂ) (p : ℝ) : Matrix A B ℂ :=
  leftMatrix C * dualRows C p

theorem dualRows_row (C : Matrix A B ℂ) (p : ℝ) (a : A) :
    (WithLp.equiv 2 _).symm (dualRows C p a) =
      ((singularValue C a ^ (p - 1) : ℝ) : ℂ) • rightVector C a := rfl

theorem dualRows_gram (C : Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    dualRows C p * (dualRows C p)ᴴ =
      diagonal (fun a => ((singularValue C a ^ (2 * (p - 1)) : ℝ) : ℂ)) := by
  ext a b
  rw [← inner_matrix_row_row, dualRows_row, dualRows_row, inner_smul_left, inner_smul_right]
  by_cases ha : a ∈ positiveSingularSpectrum C
  · by_cases hb : b ∈ positiveSingularSpectrum C
    · have hv := (orthonormal_iff_ite.mp (rightVector_orthonormal C)) ⟨b, hb⟩ ⟨a, ha⟩
      simp only [Subtype.mk.injEq] at hv
      rw [hv]
      by_cases hab : a = b
      · subst b
        simp only [ite_true, diagonal_apply_eq, mul_one, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Real.rpow_add (positiveSingularSpectrum_pos C a ha)]
        congr 2
        ring
      · simp [hab, Ne.symm hab, diagonal_apply_ne]
    · rw [rightVector_zero_outside C b hb]
      simp only [inner_zero_left, mul_zero, zero_mul]
      by_cases hab : a = b
      · exact False.elim (hb (hab ▸ ha))
      · simp [diagonal_apply_ne _ hab]
  · rw [rightVector_zero_outside C a ha]
    simp only [inner_zero_right, mul_zero, zero_mul]
    by_cases hab : a = b
    · subst b
      rw [diagonal_apply_eq, singularValue_zero_outside C a ha,
        Real.zero_rpow (by linarith : 2 * (p - 1) ≠ 0)]
      rfl
    · simp [diagonal_apply_ne _ hab]

theorem dualMatrix_gram (C : Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    dualMatrix C p * (dualMatrix C p)ᴴ =
      spectralHom (posSemidef_self_mul_conjTranspose C).isHermitian.eigenvectorUnitary
        (fun a => ((singularValue C a ^ (2 * (p - 1)) : ℝ) : ℂ)) := by
  simp only [dualMatrix, conjTranspose_mul, conjTranspose_conjTranspose, spectralHom_apply]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dualRows C p), dualRows_gram C p hp]
  simp only [leftMatrix, star_eq_conjTranspose, Matrix.mul_assoc]

theorem trace_pairing_dualMatrix (C : Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    trace (C * (dualMatrix C p)ᴴ) = (singularMoment C p : ℂ) := by
  have heq : C * (dualMatrix C p)ᴴ =
      leftMatrix C * (diagonalRows C * (dualRows C p)ᴴ) * (leftMatrix C)ᴴ := by
    conv_lhs => arg 1; rw [← reconstruct_diagonalRows C]
    simp only [dualMatrix, conjTranspose_mul, Matrix.mul_assoc]
  rw [heq, trace_mul_cycle, leftMatrix_star_mul, one_mul]
  rw [singularMoment, positiveSingularSpectrum_sum_apply C (fun x : ℝ => x ^ p)
    (Real.zero_rpow (by linarith : p ≠ 0))]
  simp only [trace, diag, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← inner_matrix_row_row, dualRows_row]
  change @inner ℂ _ _ (((singularValue C a ^ (p - 1) : ℝ) : ℂ) • rightVector C a)
    (rawRightVector C a) = _
  rw [rawRightVector_eq_singular_smul, inner_smul_left, inner_smul_right]
  by_cases ha : a ∈ positiveSingularSpectrum C
  · rw [inner_self_eq_norm_sq_to_K, rightVector_norm_one C a ha]
    simp only [one_pow, Complex.ofReal_one, mul_one, Complex.conj_ofReal]
    norm_num only [RCLike.ofReal_one, one_pow, mul_one]
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      singularValue C a ^ (p - 1) * singularValue C a =
          singularValue C a ^ (p - 1) * singularValue C a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = singularValue C a ^ ((p - 1) + 1) :=
        (Real.rpow_add (positiveSingularSpectrum_pos C a ha) _ _).symm
      _ = singularValue C a ^ p := by congr 1; ring
  · simp [singularValue_zero_outside C a ha,
      Real.zero_rpow (by linarith : p ≠ 0)]

theorem singularMoment_dualMatrix (C : Matrix A B ℂ) (p q : ℝ)
    (hpq : p.HolderConjugate q) :
    singularMoment (dualMatrix C p) q = singularMoment C p := by
  have hhalf : 0 < q / 2 := by linarith [hpq.symm.pos]
  have he : q = 2 * (q / 2) := by ring
  conv_lhs => rw [he]
  rw [singularMoment_eq_trace_cfc _ _ hhalf, dualMatrix_gram C p hpq.lt,
    trace_cfc_spectralHom]
  simp only [Complex.ofReal_re]
  rw [singularMoment, positiveSingularSpectrum_sum_apply C (fun x : ℝ => x ^ p)
    (Real.zero_rpow hpq.pos.ne')]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Real.rpow_mul (singularValue_nonneg C a)]
  congr 1
  calc
    2 * (p - 1) * (q / 2) = (p - 1) * q := by ring
    _ = p := hpq.sub_one_mul_conj

theorem schatten_nonneg (C : Matrix A B ℂ) (p : ℝ) : 0 ≤ schatten C p :=
  Real.rpow_nonneg (singularMoment_nonneg C p) _

theorem schatten_pow (C : Matrix A B ℂ) (p : ℝ) (hp : 0 < p) :
    schatten C p ^ p = singularMoment C p := by
  rw [schatten, ← Real.rpow_mul (singularMoment_nonneg C p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

theorem schatten_dualMatrix (C : Matrix A B ℂ) (p q : ℝ)
    (hpq : p.HolderConjugate q) :
    schatten (dualMatrix C p) q = schatten C p ^ (p - 1) := by
  rw [schatten, singularMoment_dualMatrix C p q hpq, schatten,
    ← Real.rpow_mul (singularMoment_nonneg C p)]
  congr 1
  calc
    1 / q = (p / q) / p := by field_simp [hpq.ne_zero, hpq.symm.ne_zero]
    _ = (p - 1) / p := by rw [hpq.div_conj_eq_sub_one]
    _ = 1 / p * (p - 1) := by ring

/-- Triangle for actual rectangular complex Schatten p norms, for every
real p > 1. The dual witness is constructed from the input sum. -/
theorem schatten_add_le (C D : Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    schatten (C + D) p ≤ schatten C p + schatten D p := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  by_cases hz : schatten (C + D) p = 0
  · rw [hz]
    exact add_nonneg (schatten_nonneg C p) (schatten_nonneg D p)
  have hs : 0 < schatten (C + D) p := lt_of_le_of_ne (schatten_nonneg _ _) (Ne.symm hz)
  have hf : 0 < schatten (C + D) p ^ (p - 1) := Real.rpow_pos_of_pos hs _
  have H : schatten (C + D) p * schatten (C + D) p ^ (p - 1) ≤
      (schatten C p + schatten D p) * schatten (C + D) p ^ (p - 1) := by
    calc
      _ = singularMoment (C + D) p := by
        calc
          _ = schatten (C + D) p ^ (1 : ℝ) * schatten (C + D) p ^ (p - 1) := by
            rw [Real.rpow_one]
          _ = schatten (C + D) p ^ (1 + (p - 1)) := (Real.rpow_add hs _ _).symm
          _ = singularMoment (C + D) p := by
            rw [show (1 : ℝ) + (p - 1) = p by ring, schatten_pow _ _ hpq.pos]
      _ = ‖trace ((C + D) * (dualMatrix (C + D) p)ᴴ)‖ := by
        rw [trace_pairing_dualMatrix _ _ hp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (singularMoment_nonneg _ _)]
      _ ≤ ‖trace (C * (dualMatrix (C + D) p)ᴴ)‖ +
          ‖trace (D * (dualMatrix (C + D) p)ᴴ)‖ := by
        rw [Matrix.add_mul, Matrix.trace_add]
        exact norm_add_le _ _
      _ ≤ schatten C p * schatten (dualMatrix (C + D) p) q +
          schatten D p * schatten (dualMatrix (C + D) p) q :=
        add_le_add (trace_pairing_le_schatten C _ p q hpq)
          (trace_pairing_le_schatten D _ p q hpq)
      _ = _ := by rw [schatten_dualMatrix _ p q hpq, add_mul]
  exact (mul_le_mul_right hf).mp H

theorem gramEigenvalue_eq_of_gram_eq (C D : Matrix A B ℂ)
    (hgram : C * Cᴴ = D * Dᴴ) : gramEigenvalue C = gramEigenvalue D := by
  have auxiliary {M N : Matrix A A ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian)
      (h : M = N) : hM.eigenvalues = hN.eigenvalues := by
    subst N
    rfl
  exact auxiliary (posSemidef_self_mul_conjTranspose C).isHermitian
    (posSemidef_self_mul_conjTranspose D).isHermitian hgram

theorem schatten_eq_of_gram_eq (C D : Matrix A B ℂ) (p : ℝ)
    (hgram : C * Cᴴ = D * Dᴴ) : schatten C p = schatten D p := by
  have h := gramEigenvalue_eq_of_gram_eq C D hgram
  simp only [schatten, singularMoment, positiveSingularSpectrum, singularValue, h]

theorem schatten_neg (C : Matrix A B ℂ) (p : ℝ) : schatten (-C) p = schatten C p := by
  apply schatten_eq_of_gram_eq
  simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem schatten_sub_le (C D : Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    schatten (C - D) p ≤ schatten C p + schatten D p := by
  simpa only [sub_eq_add_neg, schatten_neg] using schatten_add_le C (-D) p hp

/-- Actual reverse triangle, as needed for approximation of random coefficient matrices. -/
theorem abs_schatten_sub_le (C D : Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    |schatten C p - schatten D p| ≤ schatten (C - D) p := by
  apply abs_le.mpr
  constructor
  · have H := schatten_add_le C (D - C) p hp
    have headd : C + (D - C) = D := by abel
    rw [headd] at H
    have heq : D - C = -(C - D) := by abel
    rw [heq, schatten_neg] at H
    linarith
  · have H := schatten_add_le (C - D) D p hp
    rw [sub_add_cancel] at H
    linarith

/-- The draft's Schatten approximation error is controlled by the actual
entrywise Frobenius error whenever p ≥ 2. -/
theorem abs_schatten_sub_le_frobenius (C D : Matrix A B ℂ) (p : ℝ) (hp : 2 ≤ p) :
    |schatten C p - schatten D p| ≤ frobeniusNorm (C - D) :=
  (abs_schatten_sub_le C D p (by linarith)).trans (schatten_le_frobenius (C - D) p hp)

#print axioms gramEigenvalue_eq_of_gram_eq
#print axioms schatten_eq_of_gram_eq
#print axioms schatten_neg
#print axioms schatten_sub_le
#print axioms abs_schatten_sub_le
#print axioms abs_schatten_sub_le_frobenius

#print axioms schatten_add_le

#print axioms trace_pairing_dualMatrix
#print axioms singularMoment_dualMatrix
#print axioms schatten_nonneg
#print axioms schatten_pow
#print axioms schatten_dualMatrix

#print axioms rightVector_zero_outside
#print axioms dualRows_row
#print axioms dualRows_gram
#print axioms dualMatrix_gram

#print axioms spectralHom_apply
#print axioms cfc_spectralHom
#print axioms trace_cfc_spectralHom

end
end ReflectedEntropy.SchattenTriangle
