import HaarVonNeumann
import ReflectedEntropyNormalization

/-! # Exact scale invariance and effective-factor von Neumann normalization -/
namespace ReflectedEntropy.VonNeumannNormalization
noncomputable section
open Matrix ReflectedState EntropyContinuity ReflectedEntropyNormalization
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
set_option maxHeartbeats 1200000
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

theorem vonNeumann_smul (z : ℂ) (hz : z ≠ 0) (M : Matrix A B ℂ) :
    DensityEntropy.vonNeumann (z • M) = DensityEntropy.vonNeumann M := by
  change FiniteRealReplica.spectralEntropy _ _ = FiniteRealReplica.spectralEntropy _ _
  rw [← vonNeumannEntropy_marginal, ← vonNeumannEntropy_marginal, marginal_smul z hz]

theorem vonNeumann_real_smul (r : ℝ) (hr : r ≠ 0) (M : Matrix A B ℂ) :
    DensityEntropy.vonNeumann (r • M) = DensityEntropy.vonNeumann M := by
  have he : r • M = (r : ℂ) • M := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he]
  exact vonNeumann_smul _ (Complex.ofReal_ne_zero.mpr hr) M

variable {P Q K : Type*} [Fintype P] [Fintype Q] [Fintype K]
  [DecidableEq P] [DecidableEq Q] [Nonempty K]

theorem realignedPower_vonNeumann_eq_raw (M : Matrix (P × Q) K ℂ) (a : ℝ) :
    DensityEntropy.vonNeumann
      (PurificationFamilyApprox.realignedPower (I := Unit) (P := fun _ => P)
        (Q := fun _ => Q) (K := fun _ => K) a () M) =
      DensityEntropy.vonNeumann (Realignment.realign (cfc (fun x : ℝ => x ^ a) (M * Mᴴ))) := by
  have hsqrt : (Real.sqrt (Fintype.card K)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := K))).ne'
  have hs : (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt)
  have he (z : ℂ) (D : Matrix (P × Q) (P × Q) ℂ) :
      Realignment.realign (z • D) = z • Realignment.realign D := rfl
  rw [PurificationFamilyApprox.realignedPower, he, vonNeumann_smul _ hs]

theorem normalized_purification_vonNeumann (M : Matrix (P × Q) K ℂ)
    (a : ℝ) (ha : 0 < a) :
    DensityEntropy.vonNeumann (Realignment.realign (cfc (fun x : ℝ => x ^ a) (marginal M))) =
      DensityEntropy.vonNeumann
        (PurificationFamilyApprox.realignedPower (I := Unit) (P := fun _ => P)
          (Q := fun _ => Q) (K := fun _ => K) a () M) := by
  rw [realignedPower_vonNeumann_eq_raw]
  by_cases hM : M = 0
  · subst M
    simp [marginal, frobeniusSq, Real.zero_rpow ha.ne']
  · have hf : 0 < frobeniusSq M := (frobeniusSq_pos_iff M).mpr hM
    rw [marginal, PhysicalMatrixEntropy.cfc_smul_rpow
      (Matrix.posSemidef_self_mul_conjTranspose M) _ a (inv_nonneg.mpr hf.le)]
    have he (r : ℝ) (D : Matrix (P × Q) (P × Q) ℂ) :
        Realignment.realign (r • D) = r • Realignment.realign D := rfl
    rw [he]
    exact vonNeumann_real_smul _ (Real.rpow_pos_of_pos (inv_pos.mpr hf) a).ne' _

theorem physical_vonNeumann_eq_of_gram_smul
    {C : Type*} [Fintype C] [Nonempty C]
    (M : Matrix (P × Q) C ℂ) (T : Matrix (P × Q) K ℂ)
    (r : ℝ) (hr : 0 < r) (hGram : M * Mᴴ = r • (T * Tᴴ))
    (m : ℝ) (hm : 0 < m) :
    HaarVonNeumann.reflectedVonNeumann m
      (TensorScaling.normalizedBoundaryDensity (fun p : (P × Q) × C => M p.1 p.2)) =
      DensityEntropy.vonNeumann
        (PurificationFamilyApprox.realignedPower (I := Unit) (P := fun _ => P)
          (Q := fun _ => Q) (K := fun _ => K) (m / 2) () T) := by
  rw [HaarVonNeumann.reflectedVonNeumann, ← marginal_eq_partialTrace M,
    normalized_purification_vonNeumann M (m / 2) (by linarith),
    realignedPower_vonNeumann_eq_raw M (m / 2), realignedPower_vonNeumann_eq_raw T (m / 2), hGram,
    PhysicalMatrixEntropy.cfc_smul_rpow (Matrix.posSemidef_self_mul_conjTranspose T) r _ hr.le]
  have he (s : ℝ) (D : Matrix (P × Q) (P × Q) ℂ) :
      Realignment.realign (s • D) = s • Realignment.realign D := rfl
  rw [he]
  exact vonNeumann_real_smul _ (Real.rpow_pos_of_pos hr _).ne' _

#print axioms vonNeumann_smul
#print axioms vonNeumann_real_smul
#print axioms realignedPower_vonNeumann_eq_raw
#print axioms normalized_purification_vonNeumann
#print axioms physical_vonNeumann_eq_of_gram_smul
end
end ReflectedEntropy.VonNeumannNormalization
