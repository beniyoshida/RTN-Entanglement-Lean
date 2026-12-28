import SingularValueMoments
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Schatten and Frobenius inequalities for actual complex matrices

The Hilbert--Schmidt norm and pairing below are defined directly on matrix
entries. The singular values are the actual Gram singular values from
`SingularValueMoments`. General real-exponent matrix Hölder requires the
additional spectral overlap argument; scalar interpolation alone does not
establish that result.
-/

namespace ReflectedEntropy.SchattenInequalities

noncomputable section

open scoped BigOperators ComplexOrder
open Matrix ReflectedState SingularValueMoments

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- The actual coefficient matrix as a Hilbert space vector. -/
def coefficientVector (C : Matrix A B ℂ) : EuclideanSpace ℂ (A × B) :=
  (WithLp.equiv 2 _).symm (fun p => C p.1 p.2)

def frobeniusNorm (C : Matrix A B ℂ) : ℝ := Real.sqrt (frobeniusSq C)

/-- The actual finite singular-value Schatten expression. -/
def schatten (C : Matrix A B ℂ) (p : ℝ) : ℝ := singularMoment C p ^ (1 / p)

omit [DecidableEq A] in
theorem coefficientVector_norm_sq (C : Matrix A B ℂ) :
    ‖coefficientVector C‖ ^ 2 = frobeniusSq C := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [coefficientVector, frobeniusSq, Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]

omit [DecidableEq A] in
theorem frobeniusNorm_eq_norm (C : Matrix A B ℂ) :
    frobeniusNorm C = ‖coefficientVector C‖ := by
  rw [frobeniusNorm, ← coefficientVector_norm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq A] in
theorem frobeniusNorm_nonneg (C : Matrix A B ℂ) : 0 ≤ frobeniusNorm C := Real.sqrt_nonneg _

theorem schatten_two (C : Matrix A B ℂ) : schatten C 2 = frobeniusNorm C := by
  rw [schatten, singularMoment_two, frobeniusNorm, Real.sqrt_eq_rpow]

omit [DecidableEq A] in
/-- The actual matrix trace pairing is the Hilbert coefficient inner product. -/
theorem trace_pairing_eq_inner (C D : Matrix A B ℂ) :
    Matrix.trace (C * Dᴴ) = @inner ℂ (EuclideanSpace ℂ (A × B)) _
      (coefficientVector D) (coefficientVector C) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    coefficientVector, EuclideanSpace.inner_piLp_equiv_symm, dotProduct,
    Fintype.sum_prod_type]
  rfl

omit [DecidableEq A] in
/-- Genuine complex Hilbert--Schmidt Hölder, with rectangular matrices allowed. -/
theorem trace_pairing_le_frobenius (C D : Matrix A B ℂ) :
    ‖Matrix.trace (C * Dᴴ)‖ ≤ frobeniusNorm C * frobeniusNorm D := by
  rw [trace_pairing_eq_inner, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, mul_comm]
  exact norm_inner_le_norm _ _

theorem trace_pairing_le_schatten_two (C D : Matrix A B ℂ) :
    ‖Matrix.trace (C * Dᴴ)‖ ≤ schatten C 2 * schatten D 2 := by
  simpa only [schatten_two] using trace_pairing_le_frobenius C D

omit [DecidableEq A] in
theorem coefficientVector_add (C D : Matrix A B ℂ) :
    coefficientVector (C + D) = coefficientVector C + coefficientVector D := rfl

omit [DecidableEq A] in
/-- Actual Frobenius triangle inequality. -/
theorem frobeniusNorm_add_le (C D : Matrix A B ℂ) :
    frobeniusNorm (C + D) ≤ frobeniusNorm C + frobeniusNorm D := by
  simp_rw [frobeniusNorm_eq_norm, coefficientVector_add]
  exact norm_add_le _ _

omit [DecidableEq A] in
theorem frobeniusNorm_sub_le (C D : Matrix A B ℂ) :
    |frobeniusNorm C - frobeniusNorm D| ≤ frobeniusNorm (C - D) := by
  simp_rw [frobeniusNorm_eq_norm]
  exact abs_norm_sub_norm_le _ _

omit [DecidableEq A] in
theorem frobeniusNorm_smul (a : ℂ) (C : Matrix A B ℂ) :
    frobeniusNorm (a • C) = ‖a‖ * frobeniusNorm C := by
  simp_rw [frobeniusNorm_eq_norm]
  exact norm_smul a (coefficientVector C)

/-- Superadditivity of positive real powers over a finite nonnegative sum. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) (hr : 1 ≤ r) :
    (∑ i ∈ s, f i ^ r) ≤ (∑ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : r ≠ 0)]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hfrest : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      exact (add_le_add_left (ih hfrest) _).trans
        (Real.add_rpow_le_rpow_add (hf i (Finset.mem_insert_self i s))
          (Finset.sum_nonneg hfrest) hr)

/-- Actual Schatten moments above order two are controlled by Frobenius. -/
theorem singularMoment_le_frobenius_power (C : Matrix A B ℂ) (p : ℝ) (hp : 2 ≤ p) :
    singularMoment C p ≤ frobeniusSq C ^ (p / 2) := by
  have H := sum_rpow_le_rpow_sum (positiveSingularSpectrum C)
    (fun a => singularValue C a ^ 2) (fun _ _ => sq_nonneg _) (p / 2) (by linarith)
  have hid : ∀ a, (singularValue C a ^ 2) ^ (p / 2) = singularValue C a ^ p := by
    intro a
    rw [← Real.rpow_natCast, ← Real.rpow_mul (singularValue_nonneg C a)]
    congr 1
    ring
  simpa only [hid, positiveSingularSpectrum_sq_sum] using H

/-- The approximation-error comparison used by the continuation proof,
for genuine rectangular matrix Schatten expressions and every real p≥2. -/
theorem schatten_le_frobenius (C : Matrix A B ℂ) (p : ℝ) (hp : 2 ≤ p) :
    schatten C p ≤ frobeniusNorm C := by
  have hp0 : 0 < p := by linarith
  have H := Real.rpow_le_rpow (singularMoment_nonneg C p)
    (singularMoment_le_frobenius_power C p hp) (one_div_nonneg.mpr hp0.le)
  change schatten C p ≤ _ at H
  apply H.trans_eq
  rw [← Real.rpow_mul (frobeniusSq_nonneg C), frobeniusNorm, Real.sqrt_eq_rpow]
  congr 1
  field_simp
  ring

omit [DecidableEq A] in
/-- Matrix-vector multiplication obeys the actual Frobenius bound. -/
theorem mulVec_norm_le_frobenius [DecidableEq B] (C : Matrix A B ℂ) (v : EuclideanSpace ℂ B) :
    ‖Matrix.toEuclideanLin C v‖ ≤ frobeniusNorm C * ‖v‖ := by
  let row : A → EuclideanSpace ℂ B := fun a =>
    (WithLp.equiv 2 _).symm (fun b => star (C a b))
  have hrow : ∀ a, (Matrix.toEuclideanLin C v) a = @inner ℂ _ _ (row a) v := by
    intro a
    change (∑ b, C a b * v b) = ∑ b, v b * star (star (C a b))
    simp [mul_comm]
  have hrownorm : ∑ a, ‖row a‖ ^ 2 = frobeniusSq C := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    simp [row, frobeniusSq, Complex.normSq_eq_norm_sq]
  apply le_of_sq_le_sq _ (mul_nonneg (frobeniusNorm_nonneg C) (norm_nonneg v))
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    (∑ a, ‖(Matrix.toEuclideanLin C v) a‖ ^ 2) ≤ ∑ a, (‖row a‖ * ‖v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [hrow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = (∑ a, ‖row a‖ ^ 2) * ‖v‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
    _ = (frobeniusNorm C * ‖v‖) ^ 2 := by
      rw [hrownorm, mul_pow, frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg C)]

omit [DecidableEq A] in
open scoped Matrix.L2OpNorm in
set_option maxHeartbeats 800000 in
/-- Comparison with the actual Euclidean operator norm. -/
theorem operatorNorm_le_frobenius [DecidableEq B] (C : Matrix A B ℂ) : ‖C‖ ≤ frobeniusNorm C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg C)
    (fun v => mulVec_norm_le_frobenius C v)

#print axioms coefficientVector_norm_sq
#print axioms frobeniusNorm_eq_norm
#print axioms frobeniusNorm_nonneg
#print axioms schatten_two
#print axioms trace_pairing_eq_inner
#print axioms trace_pairing_le_frobenius
#print axioms trace_pairing_le_schatten_two
#print axioms coefficientVector_add
#print axioms frobeniusNorm_add_le
#print axioms frobeniusNorm_sub_le
#print axioms frobeniusNorm_smul
#print axioms sum_rpow_le_rpow_sum
#print axioms singularMoment_le_frobenius_power
#print axioms schatten_le_frobenius
#print axioms mulVec_norm_le_frobenius
#print axioms operatorNorm_le_frobenius

end
end ReflectedEntropy.SchattenInequalities
