import HaarReflectedEntropy
import PurificationEntropyAssembly

/-! # Scalar normalization of the actual reflected entropy

Normalized boundary density, normalized purification coefficients and raw
purification Gram matrices give the same reflected marginal entropy. The
zero state is handled by the same total definitions.
-/
namespace ReflectedEntropy.ReflectedEntropyNormalization
noncomputable section
open Matrix ReflectedState TensorScaling PurificationEntropyAssembly
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
set_option maxHeartbeats 800000

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem gram_smul (z : ℂ) (M : Matrix A B ℂ) :
    (z • M) * (z • M)ᴴ = (Complex.normSq z : ℂ) • (M * Mᴴ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    StarMul.star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (z * star z) * (M i k * star (M j k)) := by ring
    _ = _ := congrArg (fun w : ℂ => w * (M i k * star (M j k))) (Complex.mul_conj z)

omit [DecidableEq A] in
theorem marginal_smul (z : ℂ) (hz : z ≠ 0) (M : Matrix A B ℂ) :
    marginal (z • M) = marginal M := by
  have hnorm : Complex.normSq z ≠ 0 := mt Complex.normSq_eq_zero.mp hz
  rw [marginal, frobeniusSq_smul, gram_smul]
  ext i j
  simp only [marginal, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, _root_.mul_inv_rev]
  have hc : (Complex.normSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
  simp only [mul_assoc, mul_left_comm, mul_comm, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc,
    one_mul, mul_one]

theorem renyi_smul (z : ℂ) (hz : z ≠ 0) (M : Matrix A B ℂ) (n : ℝ) (hn : 0 < n) :
    DensityEntropy.renyi (z • M) n = DensityEntropy.renyi M n := by
  rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace _ n hn,
    marginal_smul z hz, ← renyiEntropy_eq_matrix_trace M n hn]
  rfl

theorem renyi_real_smul (r : ℝ) (hr : r ≠ 0) (M : Matrix A B ℂ) (n : ℝ) (hn : 0 < n) :
    DensityEntropy.renyi (r • M) n = DensityEntropy.renyi M n := by
  have h : r • M = (r : ℂ) • M := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [h]
  exact renyi_smul _ (Complex.ofReal_ne_zero.mpr hr) M n hn

variable {P Q K : Type*} [Fintype P] [Fintype Q] [Fintype K]
    [DecidableEq P] [DecidableEq Q] [Nonempty K]

theorem realignedPower_entropy_eq_raw (M : Matrix (P × Q) K ℂ) (a n : ℝ) (hn : 0 < n) :
    DensityEntropy.renyi
      (PurificationFamilyApprox.realignedPower (I := Unit) (P := fun _ => P)
        (Q := fun _ => Q) (K := fun _ => K) a () M) n =
      DensityEntropy.renyi (Realignment.realign (cfc (fun x : ℝ => x ^ a) (M * Mᴴ))) n := by
  have hsqrt : (Real.sqrt (Fintype.card K)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := K))).ne'
  have hs : (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt)
  have hcomplex (z : ℂ) (D : Matrix (P × Q) (P × Q) ℂ) :
      Realignment.realign (z • D) = z • Realignment.realign D := rfl
  rw [PurificationFamilyApprox.realignedPower, hcomplex, renyi_smul _ hs _ n hn]

theorem normalized_purification_entropy (M : Matrix (P × Q) K ℂ)
    (a n : ℝ) (ha : 0 < a) (hn : 0 < n) :
    DensityEntropy.renyi (Realignment.realign (cfc (fun x : ℝ => x ^ a) (marginal M))) n =
      DensityEntropy.renyi
        (PurificationFamilyApprox.realignedPower (I := Unit) (P := fun _ => P)
          (Q := fun _ => Q) (K := fun _ => K) a () M) n := by
  have hsqrt : (Real.sqrt (Fintype.card K)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := K))).ne'
  have hs : (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) ≠ 0 := by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt)
  have hrealign (r : ℝ) (D : Matrix (P × Q) (P × Q) ℂ) :
      Realignment.realign (r • D) = r • Realignment.realign D := rfl
  have hcomplex (z : ℂ) (D : Matrix (P × Q) (P × Q) ℂ) :
      Realignment.realign (z • D) = z • Realignment.realign D := rfl
  rw [PurificationFamilyApprox.realignedPower, hcomplex, renyi_smul _ hs _ n hn]
  by_cases hM : M = 0
  · subst M
    simp [marginal, frobeniusSq, Real.zero_rpow ha.ne']
  · have hf : 0 < frobeniusSq M := (frobeniusSq_pos_iff M).mpr hM
    rw [marginal, PhysicalMatrixEntropy.cfc_smul_rpow
      (Matrix.posSemidef_self_mul_conjTranspose M) _ a (inv_nonneg.mpr hf.le), hrealign]
    exact renyi_real_smul _ (Real.rpow_pos_of_pos (inv_pos.mpr hf) a).ne' _ n hn

/-- The physical boundary-state definition equals the actual raw Gram
purification coefficient used in the analytic assembly. -/
theorem physical_reflectedEntropy_eq_raw_purification
    (M : Matrix (P × Q) K ℂ) (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    HaarReflectedEntropy.reflectedEntropy m n
      (normalizedBoundaryDensity (fun p : (P × Q) × K => M p.1 p.2)) =
      DensityEntropy.renyi
        (PurificationFamilyApprox.realignedPower (I := Unit) (P := fun _ => P)
          (Q := fun _ => Q) (K := fun _ => K) (m / 2) () M) n := by
  rw [HaarReflectedEntropy.reflectedEntropy, ← marginal_eq_partialTrace M]
  exact normalized_purification_entropy M (m / 2) n (by linarith) hn

/-- The effective cut factor may have a different column space from the
original C boundary. Exact proportional Gram matrices suffice. -/
theorem physical_reflectedEntropy_eq_of_gram_smul
    {C : Type*} [Fintype C] [Nonempty C]
    (M : Matrix (P × Q) C ℂ) (T : Matrix (P × Q) K ℂ)
    (r : ℝ) (hr : 0 < r) (hGram : M * Mᴴ = r • (T * Tᴴ))
    (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    HaarReflectedEntropy.reflectedEntropy m n
      (normalizedBoundaryDensity (fun p : (P × Q) × C => M p.1 p.2)) =
      DensityEntropy.renyi
        (PurificationFamilyApprox.realignedPower (I := Unit) (P := fun _ => P)
          (Q := fun _ => Q) (K := fun _ => K) (m / 2) () T) n := by
  rw [physical_reflectedEntropy_eq_raw_purification M m n hm hn,
    realignedPower_entropy_eq_raw M (m / 2) n hn,
    realignedPower_entropy_eq_raw T (m / 2) n hn, hGram,
    PhysicalMatrixEntropy.cfc_smul_rpow (Matrix.posSemidef_self_mul_conjTranspose T) r _ hr.le]
  have hs (s : ℝ) (D : Matrix (P × Q) (P × Q) ℂ) :
      Realignment.realign (s • D) = s • Realignment.realign D := rfl
  rw [hs]
  exact renyi_real_smul _ (Real.rpow_pos_of_pos hr _).ne' _ n hn

#print axioms gram_smul
#print axioms marginal_smul
#print axioms renyi_smul
#print axioms renyi_real_smul
#print axioms realignedPower_entropy_eq_raw
#print axioms normalized_purification_entropy
#print axioms physical_reflectedEntropy_eq_raw_purification
#print axioms physical_reflectedEntropy_eq_of_gram_smul
end
end ReflectedEntropy.ReflectedEntropyNormalization
