import ReflectedState
import RealMomentInterpolation
import RankMomentBound
import Mathlib.Data.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Actual singular-value moments

Singular values are square roots of the eigenvalues of the actual positive
Gram matrix `C * Cᴴ`. Their squared sum is the actual Frobenius squared norm,
and their positive support has cardinality exactly `C.rank`. Finite Hölder
therefore proves the rank/Frobenius moment estimate without supplied spectral
data. This file does not assert Schatten triangle or matrix Hölder inequalities.
-/

namespace ReflectedEntropy.SingularValueMoments

noncomputable section

open scoped BigOperators ComplexOrder ENNReal
open Matrix MeasureTheory ReflectedState

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- Eigenvalues of the actual left Gram matrix. -/
def gramEigenvalue (C : Matrix A B ℂ) : A → ℝ :=
  (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.eigenvalues

/-- Actual singular values, indexed by the left Gram eigenspaces. -/
def singularValue (C : Matrix A B ℂ) (a : A) : ℝ := Real.sqrt (gramEigenvalue C a)

theorem gramEigenvalue_nonneg (C : Matrix A B ℂ) (a : A) : 0 ≤ gramEigenvalue C a :=
  (Matrix.posSemidef_self_mul_conjTranspose C).eigenvalues_nonneg a

theorem singularValue_nonneg (C : Matrix A B ℂ) (a : A) : 0 ≤ singularValue C a :=
  Real.sqrt_nonneg _

theorem singularValue_sq (C : Matrix A B ℂ) (a : A) :
    singularValue C a ^ 2 = gramEigenvalue C a :=
  Real.sq_sqrt (gramEigenvalue_nonneg C a)

theorem gramEigenvalue_sum (C : Matrix A B ℂ) : ∑ a, gramEigenvalue C a = frobeniusSq C := by
  have h := trace_eq_sum_eigenvalues (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian
  rw [trace_gram] at h
  exact_mod_cast h.symm

/-- The squared singular values sum to the actual entrywise Frobenius norm. -/
theorem singularValue_sq_sum (C : Matrix A B ℂ) :
    ∑ a, singularValue C a ^ 2 = frobeniusSq C := by
  simp_rw [singularValue_sq]
  exact gramEigenvalue_sum C

/-- Only positive singular values are counted, so the zeroth moment is rank. -/
def positiveSingularSpectrum (C : Matrix A B ℂ) : Finset A :=
  Finset.univ.filter (fun a => 0 < singularValue C a)

theorem positiveSingularSpectrum_pos (C : Matrix A B ℂ) (a : A)
    (ha : a ∈ positiveSingularSpectrum C) : 0 < singularValue C a := by
  simpa [positiveSingularSpectrum] using ha

theorem singularValue_zero_outside (C : Matrix A B ℂ) (a : A)
    (ha : a ∉ positiveSingularSpectrum C) : singularValue C a = 0 := by
  have hnpos : ¬0 < singularValue C a := by simpa [positiveSingularSpectrum] using ha
  exact le_antisymm (not_lt.mp hnpos) (singularValue_nonneg C a)

theorem positiveSingularSpectrum_sum_apply (C : Matrix A B ℂ) (f : ℝ → ℝ)
    (hf : f 0 = 0) :
    ∑ a ∈ positiveSingularSpectrum C, f (singularValue C a) = ∑ a, f (singularValue C a) := by
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun a _ ha => by
    rw [singularValue_zero_outside C a ha, hf])

theorem positiveSingularSpectrum_sq_sum (C : Matrix A B ℂ) :
    ∑ a ∈ positiveSingularSpectrum C, singularValue C a ^ 2 = frobeniusSq C := by
  rw [positiveSingularSpectrum_sum_apply C (fun x : ℝ => x ^ 2) (by norm_num)]
  exact singularValue_sq_sum C

/-- Positive singular support equals the rank of the actual Gram matrix. -/
theorem positiveSingularSpectrum_card_eq_gram_rank (C : Matrix A B ℂ) :
    (positiveSingularSpectrum C).card = (C * Cᴴ).rank := by
  rw [(Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  congr 1
  ext a
  simp only [positiveSingularSpectrum, Finset.mem_filter, Finset.mem_univ, true_and]
  change (0 < singularValue C a) ↔ gramEigenvalue C a ≠ 0
  rw [singularValue, Real.sqrt_pos]
  exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (gramEigenvalue_nonneg C a) h.symm⟩

/-- For complex matrices the Gram rank is exactly the original matrix rank. -/
theorem positiveSingularSpectrum_card_eq_rank (C : Matrix A B ℂ) :
    (positiveSingularSpectrum C).card = C.rank := by
  rw [positiveSingularSpectrum_card_eq_gram_rank, Matrix.rank_self_mul_conjTranspose]

theorem positiveSingularSpectrum_card_le_rank (C : Matrix A B ℂ) :
    (positiveSingularSpectrum C).card ≤ C.rank :=
  (positiveSingularSpectrum_card_eq_rank C).le

/-- The actual nonzero-singular-value power sum. At exponent zero it is rank. -/
def singularMoment (C : Matrix A B ℂ) (q : ℝ) : ℝ :=
  ∑ a ∈ positiveSingularSpectrum C, singularValue C a ^ q

theorem singularMoment_nonneg (C : Matrix A B ℂ) (q : ℝ) : 0 ≤ singularMoment C q :=
  Finset.sum_nonneg (fun a _ => Real.rpow_nonneg (singularValue_nonneg C a) q)

theorem singularMoment_zero (C : Matrix A B ℂ) : singularMoment C 0 = (C.rank : ℝ) := by
  simp [singularMoment, positiveSingularSpectrum_card_eq_rank]

theorem singularMoment_two (C : Matrix A B ℂ) : singularMoment C 2 = frobeniusSq C := by
  simpa [singularMoment] using positiveSingularSpectrum_sq_sum C

/-- Unconditional rank/Frobenius control for an actual rectangular matrix. -/
theorem singularMoment_le_rank_frobenius (C : Matrix A B ℂ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    singularMoment C q ≤ (C.rank : ℝ) ^ (1 - q / 2) * (frobeniusSq C) ^ (q / 2) := by
  have hθ0 : 0 ≤ q / 2 := by linarith
  have hθ1 : q / 2 ≤ 1 := by linarith
  have H := finite_holder_interpolation (positiveSingularSpectrum C)
    (fun _ => (1 : ℝ)) (fun a => singularValue C a ^ 2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (q / 2) hθ0 hθ1
  have hpower : ∀ a, (singularValue C a ^ 2) ^ (q / 2) = singularValue C a ^ q := by
    intro a
    rw [← Real.rpow_natCast, ← Real.rpow_mul (singularValue_nonneg C a)]
    congr 1
    ring
  simp only [Real.one_rpow, one_mul, hpower] at H
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one,
    positiveSingularSpectrum_card_eq_rank, positiveSingularSpectrum_sq_sum] using H

/-- The genuine singular-value counting measure, with one Dirac mass per
positive eigenspace and its multiplicity retained. -/
def singularCountingMeasure (C : Matrix A B ℂ) : Measure ℝ :=
  ∑ a ∈ positiveSingularSpectrum C, Measure.dirac (singularValue C a)

theorem lintegral_singularCountingMeasure (C : Matrix A B ℂ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂singularCountingMeasure C) =
      ∑ a ∈ positiveSingularSpectrum C, f (singularValue C a) := by
  simp [singularCountingMeasure]

theorem singularCountingMeasure_mass (C : Matrix A B ℂ) :
    singularCountingMeasure C Set.univ = (C.rank : ℝ≥0∞) := by
  have h := lintegral_singularCountingMeasure C (fun _ => 1)
  simpa [positiveSingularSpectrum_card_eq_rank] using h

/-- Every nonnegative real moment of the actual measure is the actual
finite singular-value moment, including the zero and second endpoints. -/
theorem singularCountingMeasure_moment (C : Matrix A B ℂ) (q : ℝ) (hq : 0 ≤ q) :
    (∫⁻ x : ℝ, (ENNReal.ofReal x) ^ q ∂singularCountingMeasure C) =
      ENNReal.ofReal (singularMoment C q) := by
  rw [lintegral_singularCountingMeasure]
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (singularValue_nonneg C _) hq]
  exact (ENNReal.ofReal_sum_of_nonneg
    (fun a _ => Real.rpow_nonneg (singularValue_nonneg C a) q)).symm

theorem singularCountingMeasure_second (C : Matrix A B ℂ) :
    (∫⁻ x : ℝ, (ENNReal.ofReal x) ^ (2 : ℝ) ∂singularCountingMeasure C) =
      ENNReal.ofReal (frobeniusSq C) := by
  rw [singularCountingMeasure_moment C 2 (by norm_num), singularMoment_two]

/-- Real singular-value moment of order `2 n` equals the actual positive
Gram matrix's functional-calculus power trace. -/
theorem singularMoment_eq_trace_cfc (C : Matrix A B ℂ) (n : ℝ) (hn : 0 < n) :
    singularMoment C (2 * n) =
      (Matrix.trace (cfc (fun x : ℝ => x ^ n) (C * Cᴴ))).re := by
  have hpower : ∀ a, singularValue C a ^ (2 * n) = gramEigenvalue C a ^ n := by
    intro a
    rw [← singularValue_sq C a, ← Real.rpow_natCast,
      ← Real.rpow_mul (singularValue_nonneg C a)]
    rfl
  rw [singularMoment, positiveSingularSpectrum_sum_apply C (fun x : ℝ => x ^ (2 * n))
    (Real.zero_rpow (by positivity))]
  simp_rw [hpower]
  rw [trace_cfc_eq_sum_eigenvalues (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian]
  rfl

/-- At positive integer orders, the actual singular-value moment agrees
with an ordinary matrix-power trace, suitable for Wick expansion. -/
theorem singularMoment_nat_eq_trace_pow (C : Matrix A B ℂ) (k : ℕ) (hk : 0 < k) :
    singularMoment C (2 * (k : ℝ)) = (Matrix.trace ((C * Cᴴ) ^ k)).re := by
  rw [singularMoment_eq_trace_cfc C (k : ℝ) (by exact_mod_cast hk)]
  simp only [Real.rpow_natCast, cfc_pow_id (R := ℝ) (p := IsSelfAdjoint)
    (C * Cᴴ) k (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian]

/-- Scalar rank and Frobenius estimates now apply to the actual matrix
moment, rather than to independently supplied singular-value data. -/
theorem singularMoment_le_of_rank_frobenius_bounds (C : Matrix A B ℂ)
    (q R M : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hR : 0 ≤ R)
    (hrank : (C.rank : ℝ) ≤ R) (hfrobenius : frobeniusSq C ≤ M) :
    singularMoment C q ≤ R ^ (1 - q / 2) * M ^ (q / 2) := by
  apply (singularMoment_le_rank_frobenius C q hq0 hq2).trans
  exact mul_le_mul
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hrank (by linarith))
    (Real.rpow_le_rpow (frobeniusSq_nonneg C) hfrobenius (by linarith))
    (Real.rpow_nonneg (frobeniusSq_nonneg C) _) (Real.rpow_nonneg hR _)

/-- The rank/Frobenius inequality for the genuine counting measure. -/
theorem singularCountingMeasure_rank_frobenius_bound (C : Matrix A B ℂ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    (∫⁻ x : ℝ, (ENNReal.ofReal x) ^ q ∂singularCountingMeasure C) ≤
      ENNReal.ofReal ((C.rank : ℝ) ^ (1 - q / 2) * (frobeniusSq C) ^ (q / 2)) := by
  rw [singularCountingMeasure_moment C q hq0]
  exact ENNReal.ofReal_le_ofReal (singularMoment_le_rank_frobenius C q hq0 hq2)

/-- The exact geometric exponent follows when this actual matrix has the
specified rank and Frobenius bounds. These are scalar matrix hypotheses,
not a supplied singular-value representation. -/
theorem singularMoment_replica_bound (C : Matrix A B ℂ)
    (q χ gap internal : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (hχ : 0 < χ)
    (hrank : (C.rank : ℝ) ≤ χ ^ (2 * internal))
    (hfrobenius : frobeniusSq C ≤ χ ^ (-gap)) :
    singularMoment C q ≤ χ ^ (-replicaCost (q / 2) gap internal) := by
  have H := singularMoment_le_of_rank_frobenius_bounds C q
    (χ ^ (2 * internal)) (χ ^ (-gap)) hq0 hq2 (Real.rpow_nonneg hχ.le _) hrank hfrobenius
  apply H.trans_eq
  rw [← Real.rpow_mul hχ.le, ← Real.rpow_mul hχ.le, ← Real.rpow_add hχ]
  congr 1
  unfold replicaCost
  ring

#print axioms gramEigenvalue_nonneg
#print axioms singularValue_nonneg
#print axioms singularValue_sq
#print axioms gramEigenvalue_sum
#print axioms singularValue_sq_sum
#print axioms positiveSingularSpectrum_pos
#print axioms singularValue_zero_outside
#print axioms positiveSingularSpectrum_sum_apply
#print axioms positiveSingularSpectrum_sq_sum
#print axioms positiveSingularSpectrum_card_eq_gram_rank
#print axioms positiveSingularSpectrum_card_eq_rank
#print axioms positiveSingularSpectrum_card_le_rank
#print axioms singularMoment_nonneg
#print axioms singularMoment_zero
#print axioms singularMoment_two
#print axioms singularMoment_le_rank_frobenius
#print axioms lintegral_singularCountingMeasure
#print axioms singularCountingMeasure_mass
#print axioms singularCountingMeasure_moment
#print axioms singularCountingMeasure_second
#print axioms singularMoment_eq_trace_cfc
#print axioms singularMoment_nat_eq_trace_pow
#print axioms singularMoment_le_of_rank_frobenius_bounds
#print axioms singularCountingMeasure_rank_frobenius_bound
#print axioms singularMoment_replica_bound

end
end ReflectedEntropy.SingularValueMoments
