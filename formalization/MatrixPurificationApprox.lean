import PurificationTaylor
import SchattenMeasurable
import MatrixSpectralBounds

/-!
# Support-sensitive approximation for actual Hermitian matrices

The squared Frobenius error is the sum of the actual squared scalar
spectral errors. If both scalar functions vanish at zero, only the
nonzero spectral support contributes. This is the rank-sensitive estimate
needed when the matrix has a large kernel.
-/

namespace ReflectedEntropy.MatrixPurificationApprox
noncomputable section
open Matrix ReflectedState SchattenInequalities
open scoped BigOperators Matrix.L2OpNorm

variable {A : Type*} [Fintype A] [DecidableEq A]
local instance : CStarAlgebra (Matrix A A ℂ) := {}

theorem frobeniusSq_cfc {D : Matrix A A ℂ} (hD : D.IsHermitian) (f : ℝ → ℝ) :
    frobeniusSq (cfc f D) = ∑ a, f (hD.eigenvalues a) ^ 2 := by
  have hf : ContinuousOn f (spectrum ℝ D) :=
    (Matrix.finite_real_spectrum (A := D)).continuousOn f
  have hstar : (cfc f D)ᴴ = cfc f D := IsSelfAdjoint.cfc.star_eq
  have H : (frobeniusSq (cfc f D) : ℂ) =
      ((∑ a, f (hD.eigenvalues a) ^ 2 : ℝ) : ℂ) := by
    rw [← trace_gram, hstar, ← cfc_mul f f D hf hf]
    simpa only [pow_two] using trace_cfc_eq_sum_eigenvalues hD (fun x => f x * f x)
  exact_mod_cast H

theorem frobeniusSq_cfc_sub {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f g : ℝ → ℝ) :
    frobeniusSq (cfc f D - cfc g D) =
      ∑ a, (f (hD.eigenvalues a) - g (hD.eigenvalues a)) ^ 2 := by
  have hf : ContinuousOn f (spectrum ℝ D) :=
    (Matrix.finite_real_spectrum (A := D)).continuousOn f
  have hg : ContinuousOn g (spectrum ℝ D) :=
    (Matrix.finite_real_spectrum (A := D)).continuousOn g
  rw [← cfc_sub f g D hf hg]
  exact frobeniusSq_cfc hD _

def nonzeroSpectrum {D : Matrix A A ℂ} (hD : D.IsHermitian) : Finset A :=
  Finset.univ.filter (fun a => hD.eigenvalues a ≠ 0)

theorem frobeniusSq_cfc_sub_support {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f g : ℝ → ℝ) (hzero : f 0 = g 0) :
    frobeniusSq (cfc f D - cfc g D) =
      ∑ a ∈ nonzeroSpectrum hD, (f (hD.eigenvalues a) - g (hD.eigenvalues a)) ^ 2 := by
  rw [frobeniusSq_cfc_sub hD]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ ha
  have he : hD.eigenvalues a = 0 := by simpa [nonzeroSpectrum] using ha
  simp [he, hzero]

theorem frobeniusSq_cfc_sub_le_support {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f g : ℝ → ℝ) (hzero : f 0 = g 0) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ a ∈ nonzeroSpectrum hD,
      |f (hD.eigenvalues a) - g (hD.eigenvalues a)| ≤ ε) :
    frobeniusSq (cfc f D - cfc g D) ≤ (nonzeroSpectrum hD).card * ε ^ 2 := by
  rw [frobeniusSq_cfc_sub_support hD f g hzero]
  calc
    _ ≤ ∑ _a ∈ nonzeroSpectrum hD, ε ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hε).mpr (h a ha)
    _ = _ := by simp

theorem frobenius_cfc_sub_le_support {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f g : ℝ → ℝ) (hzero : f 0 = g 0) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ a ∈ nonzeroSpectrum hD,
      |f (hD.eigenvalues a) - g (hD.eigenvalues a)| ≤ ε) :
    frobeniusNorm (cfc f D - cfc g D) ≤
      Real.sqrt (nonzeroSpectrum hD).card * ε := by
  unfold frobeniusNorm
  calc
    _ ≤ Real.sqrt ((nonzeroSpectrum hD).card * ε ^ 2) :=
      Real.sqrt_le_sqrt (frobeniusSq_cfc_sub_le_support hD f g hzero ε hε h)
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]

theorem nonzeroSpectrum_card_eq_rank {D : Matrix A A ℂ} (hD : D.IsHermitian) :
    (nonzeroSpectrum hD).card = D.rank := by
  rw [hD.rank_eq_card_non_zero_eigs]
  simp [nonzeroSpectrum, Fintype.card_subtype]

theorem frobenius_cfc_sub_le_rank {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f g : ℝ → ℝ) (hzero : f 0 = g 0) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ a, hD.eigenvalues a ≠ 0 →
      |f (hD.eigenvalues a) - g (hD.eigenvalues a)| ≤ ε) :
    frobeniusNorm (cfc f D - cfc g D) ≤ Real.sqrt D.rank * ε := by
  rw [← nonzeroSpectrum_card_eq_rank hD]
  apply frobenius_cfc_sub_le_support hD f g hzero ε hε
  intro a ha
  exact h a (by simpa [nonzeroSpectrum] using ha)

/-- A scalar estimate transfers with exactly the same constants at every
matrix size. This form permits their choice before a varying dimension. -/
theorem purification_polynomial_error_of_scalar_bound (a : ℝ) (ha : 0 < a) (J : ℕ)
    (C δ : ℝ) (hC : 0 ≤ C)
    (H : ∀ x : ℝ, |x - 1| < δ →
      |x ^ a - (PurificationTaylor.scalarPolynomial a J).eval x| ≤ C * |x - 1| ^ (J + 1))
    (D : Matrix A A ℂ) (hD : D.IsHermitian) (t : ℝ)
    (ht : 0 ≤ t) (htδ : t < δ)
    (hflat : ∀ i, hD.eigenvalues i ≠ 0 → |hD.eigenvalues i - 1| ≤ t) :
    frobeniusNorm (cfc (fun x : ℝ => x ^ a) D -
      cfc (PurificationTaylor.scalarPolynomial a J).eval D) ≤
      Real.sqrt D.rank * (C * t ^ (J + 1)) := by
  apply frobenius_cfc_sub_le_rank hD _ _
    (by simp [Real.zero_rpow ha.ne', PurificationTaylor.scalarPolynomial_zero])
    _ (mul_nonneg hC (pow_nonneg ht _))
  intro i hi
  exact (H _ ((hflat i hi).trans_lt htδ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hflat i hi) _) hC)

/-- The constants and radius are chosen independently of matrix size and
rank. Only nonzero eigenvalues need to be close to one. -/
theorem purification_polynomial_error (a : ℝ) (ha : 0 < a) (J : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (D : Matrix A A ℂ) (hD : D.IsHermitian) (t : ℝ),
        0 ≤ t → t < δ →
        (∀ i, hD.eigenvalues i ≠ 0 → |hD.eigenvalues i - 1| ≤ t) →
        frobeniusNorm (cfc (fun x : ℝ => x ^ a) D -
          cfc (PurificationTaylor.scalarPolynomial a J).eval D) ≤
          Real.sqrt D.rank * (C * t ^ (J + 1)) := by
  obtain ⟨C, δ, hC, hδ, hδhalf, H⟩ := PurificationTaylor.scalarPolynomial_error_bound a J
  refine ⟨C, δ, hC, hδ, hδhalf, ?_⟩
  intro D hD t ht htδ hflat
  exact purification_polynomial_error_of_scalar_bound a ha J C δ hC.le H D hD t ht htδ hflat

theorem support_average_square_error {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f : ℝ → ℝ) (hfzero : f 0 = 0) (hrank : 0 < D.rank)
    (ε : ℝ) (h : ∀ i, hD.eigenvalues i ≠ 0 →
      |f (hD.eigenvalues i) ^ 2 - 1| ≤ ε) :
    |frobeniusSq (cfc f D) / D.rank - 1| ≤ ε := by
  have hs : frobeniusSq (cfc f D) =
      ∑ i ∈ nonzeroSpectrum hD, f (hD.eigenvalues i) ^ 2 := by
    rw [frobeniusSq_cfc hD]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have he : hD.eigenvalues i = 0 := by simpa [nonzeroSpectrum] using hi
    simp [he, hfzero]
  have hr : (0 : ℝ) < D.rank := by exact_mod_cast hrank
  have H : |frobeniusSq (cfc f D) - D.rank| ≤ D.rank * ε := by
    rw [hs, ← nonzeroSpectrum_card_eq_rank hD]
    calc
      _ = |∑ i ∈ nonzeroSpectrum hD, (f (hD.eigenvalues i) ^ 2 - 1)| := by
        simp [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ nonzeroSpectrum hD, |f (hD.eigenvalues i) ^ 2 - 1| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ nonzeroSpectrum hD, ε := by
        apply Finset.sum_le_sum
        intro i hi
        exact h i (by simpa [nonzeroSpectrum] using hi)
      _ = _ := by simp
  calc
    _ = |frobeniusSq (cfc f D) - D.rank| / D.rank := by
      rw [show frobeniusSq (cfc f D) / D.rank - 1 =
        (frobeniusSq (cfc f D) - D.rank) / D.rank by
          rw [sub_div, div_self hr.ne']]
      rw [abs_div, abs_of_pos hr]
    _ ≤ (D.rank * ε) / D.rank := div_le_div_of_nonneg_right H hr.le
    _ = ε := by field_simp

#print axioms frobeniusSq_cfc
#print axioms frobeniusSq_cfc_sub
#print axioms frobeniusSq_cfc_sub_support
#print axioms frobeniusSq_cfc_sub_le_support
#print axioms frobenius_cfc_sub_le_support
#print axioms nonzeroSpectrum_card_eq_rank
#print axioms frobenius_cfc_sub_le_rank
#print axioms purification_polynomial_error_of_scalar_bound
#print axioms purification_polynomial_error
#print axioms support_average_square_error

end
end ReflectedEntropy.MatrixPurificationApprox
