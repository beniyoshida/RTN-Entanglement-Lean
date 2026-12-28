import SchattenBasis

/-!
# Rectangular Schatten Hölder from actual singular vectors

The overlap weights are constructed from the two actual left Gram eigenbases
and the two actual right singular-vector families. Bessel and scalar Cauchy
prove that their row and column sums are at most one.
-/

namespace ReflectedEntropy.SchattenHolder

noncomputable section

open scoped BigOperators ComplexOrder
open Matrix ReflectedState SingularValueMoments SchattenInequalities SchattenBasis

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

abbrev PositiveIndex (C : Matrix A B ℂ) := ↥(positiveSingularSpectrum C)

def overlapWeight (C D : Matrix A B ℂ) (a : PositiveIndex C) (b : PositiveIndex D) : ℝ :=
  ‖leftOverlap C D b a‖ * ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖

theorem overlapWeight_nonneg (C D : Matrix A B ℂ) (a : PositiveIndex C) (b : PositiveIndex D) :
    0 ≤ overlapWeight C D a b := mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sum_mul_le_one_of_sq_sums {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : (∑ i ∈ s, f i ^ 2) ≤ 1) (hg : (∑ i ∈ s, g i ^ 2) ≤ 1) :
    (∑ i ∈ s, f i * g i) ≤ 1 := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hnonnegf : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnonnegg : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hprod : (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) ≤ 1 := by nlinarith
  nlinarith

theorem overlapWeight_row_sum_le (C D : Matrix A B ℂ) (a : PositiveIndex C) :
    ∑ b : PositiveIndex D, overlapWeight C D a b ≤ 1 := by
  apply sum_mul_le_one_of_sq_sums
  · rw [Finset.sum_coe_sort (positiveSingularSpectrum D)
      (fun b => ‖leftOverlap C D b a‖ ^ 2)]
    rw [← unitary_col_norm_sq_sum (leftOverlap C D) (leftOverlap_star_mul C D) a]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  · have H := (rightVector_orthonormal D).sum_inner_products_le (rightVector C a)
      (s := Finset.univ)
    simpa only [rightVector_norm_one C a a.2, one_pow] using H

theorem overlapWeight_col_sum_le (C D : Matrix A B ℂ) (b : PositiveIndex D) :
    ∑ a : PositiveIndex C, overlapWeight C D a b ≤ 1 := by
  apply sum_mul_le_one_of_sq_sums
  · rw [Finset.sum_coe_sort (positiveSingularSpectrum C)
      (fun a => ‖leftOverlap C D b a‖ ^ 2)]
    rw [← unitary_row_norm_sq_sum (leftOverlap C D) (leftOverlap_mul_star C D) b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  · have H := (rightVector_orthonormal C).sum_inner_products_le (rightVector D b)
      (s := Finset.univ)
    have H' : ∑ a : PositiveIndex C,
        ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖ ^ 2 ≤ 1 := by
      simpa only [norm_inner_symm (𝕜 := ℂ), rightVector_norm_one D b b.2, one_pow] using H
    exact H'

/-- The actual matrix pairing is bounded by the constructed spectral weights. -/
theorem trace_pairing_le_weighted_singular (C D : Matrix A B ℂ) :
    ‖Matrix.trace (C * Dᴴ)‖ ≤ ∑ a : PositiveIndex C, ∑ b : PositiveIndex D,
      singularValue C a * singularValue D b * overlapWeight C D a b := by
  have H : ‖Matrix.trace (C * Dᴴ)‖ ≤ ∑ a, ∑ b,
      singularValue C a * singularValue D b *
        (‖leftOverlap C D b a‖ * ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖) := by
    rw [trace_pairing_eq_sum_rows]
    calc
      _ ≤ ∑ a, ∑ b, ‖leftOverlap C D b a *
          @inner ℂ _ _ (rawRightVector D b) (rawRightVector C a)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [norm_mul, norm_inner_rawRightVector]
        ring
  apply H.trans_eq
  unfold overlapWeight
  rw [Finset.sum_coe_sort (positiveSingularSpectrum C)
    (fun a => ∑ b : PositiveIndex D, singularValue C a * singularValue D b *
      (‖leftOverlap C D b a‖ * ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖))]
  have hrestrict : ∀ a : A, (∑ b : PositiveIndex D,
      singularValue C a * singularValue D b *
        (‖leftOverlap C D b a‖ * ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖)) =
      ∑ b : A, singularValue C a * singularValue D b *
        (‖leftOverlap C D b a‖ * ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖) := by
    intro a
    rw [Finset.sum_coe_sort (positiveSingularSpectrum D)
      (fun b => singularValue C a * singularValue D b *
        (‖leftOverlap C D b a‖ * ‖@inner ℂ _ _ (rightVector D b) (rightVector C a)‖))]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b _ hb
    rw [singularValue_zero_outside D b hb]
    simp
  simp only [hrestrict]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ ha
  rw [singularValue_zero_outside C a ha]
  simp

/-- Scalar Hölder for nonnegative doubly substochastic overlap weights. -/
theorem substochastic_holder {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) (w : I → J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, ∑ j, w i j ≤ 1) (hcol : ∀ j, ∑ i, w i j ≤ 1)
    (p q : ℝ) (hpq : p.HolderConjugate q) :
    (∑ i, ∑ j, x i * y j * w i j) ≤
      (∑ i, x i ^ p) ^ (1 / p) * (∑ j, y j ^ q) ^ (1 / q) := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hsplit : ∀ i j, x i * y j * w i j =
      (x i * w i j ^ (1 / p)) * (y j * w i j ^ (1 / q)) := by
    intro i j
    by_cases hz : w i j = 0
    · rw [hz, Real.zero_rpow (by positivity : 1 / p ≠ 0),
        Real.zero_rpow (by positivity : 1 / q ≠ 0)]
      ring
    · have hid : w i j ^ (1 / p) * w i j ^ (1 / q) = w i j := by
        rw [← Real.rpow_add (lt_of_le_of_ne (hw i j) (Ne.symm hz)), one_div, one_div,
          hpq.inv_add_inv_eq_one, Real.rpow_one]
      calc
        x i * y j * w i j = x i * y j * (w i j ^ (1 / p) * w i j ^ (1 / q)) := by rw [hid]
        _ = _ := by ring
  have hpowp : ∀ i j, (w i j ^ (1 / p)) ^ p = w i j := by
    intro i j
    rw [← Real.rpow_mul (hw i j), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hpowq : ∀ i j, (w i j ^ (1 / q)) ^ q = w i j := by
    intro i j
    rw [← Real.rpow_mul (hw i j), one_div_mul_cancel hq.ne', Real.rpow_one]
  have hsumx : (∑ z : I × J, (x z.1 * w z.1 z.2 ^ (1 / p)) ^ p) ≤ ∑ i, x i ^ p := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    simp_rw [Real.mul_rpow (hx i) (Real.rpow_nonneg (hw i _) _), hpowp]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hx i) _) (hrow i)
  have hsumy : (∑ z : I × J, (y z.2 * w z.1 z.2 ^ (1 / q)) ^ q) ≤ ∑ j, y j ^ q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    simp_rw [Real.mul_rpow (hy j) (Real.rpow_nonneg (hw _ j) _), hpowq]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hy j) _) (hcol j)
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun z : I × J => x z.1 * w z.1 z.2 ^ (1 / p))
    (g := fun z : I × J => y z.2 * w z.1 z.2 ^ (1 / q)) hpq
    (fun z _ => mul_nonneg (hx z.1) (Real.rpow_nonneg (hw z.1 z.2) _))
    (fun z _ => mul_nonneg (hy z.2) (Real.rpow_nonneg (hw z.1 z.2) _))
  calc
    _ = ∑ z : I × J,
        (x z.1 * w z.1 z.2 ^ (1 / p)) * (y z.2 * w z.1 z.2 ^ (1 / q)) := by
      rw [Fintype.sum_prod_type]
      simp only [← hsplit]
    _ ≤ _ := H
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg (fun z _ =>
        Real.rpow_nonneg (mul_nonneg (hx z.1) (Real.rpow_nonneg (hw z.1 z.2) _)) _))
          hsumx (one_div_nonneg.mpr hp.le))
      (Real.rpow_le_rpow (Finset.sum_nonneg (fun z _ =>
        Real.rpow_nonneg (mul_nonneg (hy z.2) (Real.rpow_nonneg (hw z.1 z.2) _)) _))
          hsumy (one_div_nonneg.mpr hq.le))
      (Real.rpow_nonneg (Finset.sum_nonneg (fun z _ =>
        Real.rpow_nonneg (mul_nonneg (hy z.2) (Real.rpow_nonneg (hw z.1 z.2) _)) _)) _)
      (Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) _)

/-- Genuine rectangular complex Schatten Hölder for all real conjugate
exponents. The singular-vector and overlap hypotheses have all been proved
for the input matrices, rather than supplied to this theorem. -/
theorem trace_pairing_le_schatten (C D : Matrix A B ℂ) (p q : ℝ)
    (hpq : p.HolderConjugate q) :
    ‖Matrix.trace (C * Dᴴ)‖ ≤ schatten C p * schatten D q := by
  have H := substochastic_holder
    (fun a : PositiveIndex C => singularValue C a)
    (fun b : PositiveIndex D => singularValue D b) (overlapWeight C D)
    (fun a => singularValue_nonneg C a) (fun b => singularValue_nonneg D b)
    (overlapWeight_nonneg C D) (overlapWeight_row_sum_le C D) (overlapWeight_col_sum_le C D) p q hpq
  apply (trace_pairing_le_weighted_singular C D).trans H |>.trans_eq
  rw [Finset.sum_coe_sort (positiveSingularSpectrum C) (fun a => singularValue C a ^ p),
    Finset.sum_coe_sort (positiveSingularSpectrum D) (fun b => singularValue D b ^ q)]
  rfl

#print axioms overlapWeight_nonneg
#print axioms sum_mul_le_one_of_sq_sums
#print axioms overlapWeight_row_sum_le
#print axioms overlapWeight_col_sum_le
#print axioms trace_pairing_le_weighted_singular
#print axioms substochastic_holder
#print axioms trace_pairing_le_schatten

end
end ReflectedEntropy.SchattenHolder
