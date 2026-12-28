import MatrixPurificationApprox
import PhysicalMatrixEntropy
import MatrixCFCMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # A two-copy square-root comparison for the canonical purification

The deterministic estimates use only positivity and the actual matrix rank.
No operator flatness, higher replica interpolation, or small-ball theorem enters.
-/
namespace ReflectedEntropy.CanonicalSqrtComparison
noncomputable section
open Matrix ReflectedState MatrixPurificationApprox MeasureTheory
open scoped BigOperators Matrix.L2OpNorm ComplexOrder

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

theorem sqrt_sub_self_sq_le (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x - x) ^ 2 ≤ (x - 1) ^ 2 := by
  have ht : (Real.sqrt x - (Real.sqrt x) ^ 2) ^ 2 ≤
      ((Real.sqrt x) ^ 2 - 1) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.sqrt x - 1))
      (show 0 ≤ 2 * Real.sqrt x + 1 by positivity)]
  simpa only [Real.sq_sqrt hx] using ht

theorem sqrt_scaled_sub_sq_le (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    (Real.sqrt x - Real.sqrt r * x) ^ 2 ≤ r * x ^ 2 - 2 * x + 1 / r := by
  apply (mul_le_mul_left hr).mp
  calc
    r * (Real.sqrt x - Real.sqrt r * x) ^ 2 =
        (Real.sqrt (r*x) - r*x) ^ 2 := by
      rw [Real.sqrt_mul hr.le]
      ring_nf
      rw [Real.sq_sqrt hr.le]
      ring
    _ ≤ (r*x-1)^2 := sqrt_sub_self_sq_le _ (mul_nonneg hr.le hx)
    _ = r * (r*x^2-2*x+1/r) := by field_simp; ring

variable {A : Type*} [Fintype A] [DecidableEq A]
local instance : CStarAlgebra (Matrix A A ℂ) := {}

theorem cfc_sqrt_linear (R : Matrix A A ℂ) (hR : R.IsHermitian) (r : ℝ) :
    cfc (fun x : ℝ => Real.sqrt r * x) R = ((Real.sqrt r : ℝ) : ℂ) • R := by
  rw [cfc_const_mul _ _ R ((Matrix.finite_real_spectrum (A := R)).continuousOn _),
    cfc_id' (p := IsSelfAdjoint) ℝ R hR]
  rfl

/-- Only the nonzero support contributes to the square-root error. -/
theorem sqrt_error_spectral (R : Matrix A A ℂ) (hR : R.IsHermitian) (r : ℝ) :
    frobeniusSq (cfc Real.sqrt R - ((Real.sqrt r : ℝ) : ℂ) • R) =
      ∑ a ∈ nonzeroSpectrum hR,
        (Real.sqrt (hR.eigenvalues a) - Real.sqrt r * hR.eigenvalues a)^2 := by
  rw [← cfc_sqrt_linear R hR r]
  exact frobeniusSq_cfc_sub_support hR _ _ (by simp)

/-- The canonical square-root error is controlled by its two-copy purity. -/
theorem sqrt_error_le_purity (R : Matrix A A ℂ) (hR : R.PosSemidef)
    (r : ℝ) (hr : 0 < r) :
    frobeniusSq (cfc Real.sqrt R - ((Real.sqrt r : ℝ) : ℂ) • R) ≤
      r * frobeniusSq R - 2 * (Matrix.trace R).re + (R.rank : ℝ) / r := by
  let S := nonzeroSpectrum hR.isHermitian
  have hs₁ : ∑ a ∈ S, hR.isHermitian.eigenvalues a = (Matrix.trace R).re := by
    rw [trace_eq_sum_eigenvalues hR.isHermitian, Complex.ofReal_re]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    simpa [S, nonzeroSpectrum] using ha
  have hs₂ : ∑ a ∈ S, hR.isHermitian.eigenvalues a ^ 2 = frobeniusSq R := by
    have H := frobeniusSq_cfc hR.isHermitian (fun x : ℝ => x)
    rw [cfc_id' (p := IsSelfAdjoint) ℝ R hR.isHermitian] at H
    rw [H]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    have he : hR.isHermitian.eigenvalues a = 0 := by
      simpa [S, nonzeroSpectrum] using ha
    simp [he]
  rw [sqrt_error_spectral R hR.isHermitian r]
  calc
    _ ≤ ∑ a ∈ S, (r * hR.isHermitian.eigenvalues a ^ 2 -
        2 * hR.isHermitian.eigenvalues a + 1/r) := by
      apply Finset.sum_le_sum
      intro a ha
      exact sqrt_scaled_sub_sq_le r _ hr (hR.eigenvalues_nonneg a)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hs₁, hs₂]
      rw [show S.card = R.rank from nonzeroSpectrum_card_eq_rank hR.isHermitian]
      ring

/-- Rank truncation converts the support term to one. -/
theorem sqrt_error_le_purity_of_rank (R : Matrix A A ℂ) (hR : R.PosSemidef)
    (r : ℝ) (hr : 0 < r) (hrank : (R.rank : ℝ) ≤ r) :
    frobeniusSq (cfc Real.sqrt R - ((Real.sqrt r : ℝ) : ℂ) • R) ≤
      r * frobeniusSq R - 2 * (Matrix.trace R).re + 1 := by
  exact (sqrt_error_le_purity R hR r hr).trans
    (add_le_add_left ((div_le_one hr).mpr hrank) _)

theorem frobeniusSq_cfc_sqrt_eq_trace (R : Matrix A A ℂ) (hR : R.PosSemidef) :
    frobeniusSq (cfc Real.sqrt R) = (Matrix.trace R).re := by
  rw [frobeniusSq_cfc hR.isHermitian,
    trace_eq_sum_eigenvalues hR.isHermitian, Complex.ofReal_re]
  apply Finset.sum_congr rfl
  intro a _
  exact Real.sq_sqrt (hR.eigenvalues_nonneg a)

theorem trace_sq_le_rank_frobeniusSq (R : Matrix A A ℂ) (hR : R.IsHermitian) :
    (Matrix.trace R).re ^ 2 ≤ (R.rank : ℝ) * frobeniusSq R := by
  let S := nonzeroSpectrum hR
  have hs₁ : ∑ a ∈ S, hR.eigenvalues a = (Matrix.trace R).re := by
    rw [trace_eq_sum_eigenvalues hR, Complex.ofReal_re]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    simpa [S, nonzeroSpectrum] using ha
  have hs₂ : ∑ a ∈ S, hR.eigenvalues a ^ 2 = frobeniusSq R := by
    have H := frobeniusSq_cfc hR (fun x : ℝ => x)
    rw [cfc_id' (p := IsSelfAdjoint) ℝ R hR] at H
    rw [H]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    have he : hR.eigenvalues a = 0 := by simpa [S, nonzeroSpectrum] using ha
    simp [he]
  have H := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) hR.eigenvalues
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    hs₁, hs₂, show S.card = R.rank from nonzeroSpectrum_card_eq_rank hR] using H

theorem trace_variance_le_purity (R : Matrix A A ℂ) (hR : R.IsHermitian)
    (r : ℝ) (hrank : (R.rank : ℝ) ≤ r) :
    ((Matrix.trace R).re - 1)^2 ≤ r * frobeniusSq R - 2 * (Matrix.trace R).re + 1 := by
  have H := (trace_sq_le_rank_frobeniusSq R hR).trans
    (mul_le_mul_of_nonneg_right hrank (frobeniusSq_nonneg R))
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def sqrtError (R : Matrix A A ℂ) (r : ℝ) : ℝ :=
  frobeniusSq (cfc Real.sqrt R - ((Real.sqrt r : ℝ) : ℂ) • R)

theorem sqrtError_measurable (R : Ω → Matrix A A ℂ) (hR : Measurable R) (r : ℝ) :
    Measurable (fun ω => sqrtError (R ω) r) := by
  exact PhysicalMatrixEntropy.measurable_frobeniusSq.comp
    (((MatrixCFCMeasurable.measurable_cfc Real.sqrt Real.continuous_sqrt).comp hR).sub
      (measurable_const.smul hR))

omit [DecidableEq A] in
theorem purity_deviation_integral_le (R : Ω → Matrix A A ℂ) (r δ : ℝ)
    (hF : Integrable (fun ω => frobeniusSq (R ω)) μ)
    (hT : Integrable (fun ω => (Matrix.trace (R ω)).re) μ)
    (hmean : (∫ ω, (Matrix.trace (R ω)).re ∂μ) = 1)
    (hpurity : r * (∫ ω, frobeniusSq (R ω) ∂μ) ≤ 1 + δ) :
    (∫ ω, r * frobeniusSq (R ω) - 2 * (Matrix.trace (R ω)).re + 1 ∂μ) ≤ δ := by
  have H : (∫ ω, r * frobeniusSq (R ω) - 2 * (Matrix.trace (R ω)).re + 1 ∂μ) =
      r * (∫ ω, frobeniusSq (R ω) ∂μ) - 2 * (∫ ω, (Matrix.trace (R ω)).re ∂μ) + 1 := by
    have H₁ := integral_add ((hF.const_mul r).sub (hT.const_mul 2))
      (integrable_const (1 : ℝ))
    have H₂ := integral_sub (hF.const_mul r) (hT.const_mul 2)
    simp only [Pi.sub_apply] at H₁ H₂
    rw [H₁, H₂, integral_const_mul, integral_const_mul]
    simp
  rw [H, hmean]
  linarith

theorem sqrt_error_integrable (R : Ω → Matrix A A ℂ) (hR : Measurable R)
    (hPSD : ∀ ω, (R ω).PosSemidef) (r : ℝ) (hr : 0 < r)
    (hrank : ∀ ω, ((R ω).rank : ℝ) ≤ r)
    (hF : Integrable (fun ω => frobeniusSq (R ω)) μ)
    (hT : Integrable (fun ω => (Matrix.trace (R ω)).re) μ) :
    Integrable (fun ω => sqrtError (R ω) r) μ := by
  apply (((hF.const_mul r).sub (hT.const_mul 2)).add (integrable_const 1)).mono'
    (sqrtError_measurable R hR r).aestronglyMeasurable
  exact ae_of_all μ (fun ω => by
    change ‖frobeniusSq (cfc Real.sqrt (R ω) - ((Real.sqrt r : ℝ) : ℂ) • R ω)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (frobeniusSq_nonneg _)]
    exact sqrt_error_le_purity_of_rank (R ω) (hPSD ω) r hr (hrank ω))

theorem sqrt_error_expected_le (R : Ω → Matrix A A ℂ) (hR : Measurable R)
    (hPSD : ∀ ω, (R ω).PosSemidef) (r δ : ℝ) (hr : 0 < r)
    (hrank : ∀ ω, ((R ω).rank : ℝ) ≤ r)
    (hF : Integrable (fun ω => frobeniusSq (R ω)) μ)
    (hT : Integrable (fun ω => (Matrix.trace (R ω)).re) μ)
    (hmean : (∫ ω, (Matrix.trace (R ω)).re ∂μ) = 1)
    (hpurity : r * (∫ ω, frobeniusSq (R ω) ∂μ) ≤ 1 + δ) :
    (∫ ω, sqrtError (R ω) r ∂μ) ≤ δ := by
  apply (integral_mono (sqrt_error_integrable μ R hR hPSD r hr hrank hF hT)
    (((hF.const_mul r).sub (hT.const_mul 2)).add (integrable_const 1))
    (fun ω => sqrt_error_le_purity_of_rank (R ω) (hPSD ω) r hr (hrank ω))).trans
  exact purity_deviation_integral_le μ R r δ hF hT hmean hpurity

theorem trace_variance_integrable (R : Ω → Matrix A A ℂ)
    (hHerm : ∀ ω, (R ω).IsHermitian) (r : ℝ)
    (hrank : ∀ ω, ((R ω).rank : ℝ) ≤ r)
    (hF : Integrable (fun ω => frobeniusSq (R ω)) μ)
    (hT : Integrable (fun ω => (Matrix.trace (R ω)).re) μ) :
    Integrable (fun ω => ((Matrix.trace (R ω)).re - 1)^2) μ := by
  apply (((hF.const_mul r).sub (hT.const_mul 2)).add (integrable_const 1)).mono'
    ((hT.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
  exact ae_of_all μ (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact trace_variance_le_purity (R ω) (hHerm ω) r (hrank ω))

theorem trace_variance_expected_le (R : Ω → Matrix A A ℂ)
    (hHerm : ∀ ω, (R ω).IsHermitian) (r δ : ℝ)
    (hrank : ∀ ω, ((R ω).rank : ℝ) ≤ r)
    (hF : Integrable (fun ω => frobeniusSq (R ω)) μ)
    (hT : Integrable (fun ω => (Matrix.trace (R ω)).re) μ)
    (hmean : (∫ ω, (Matrix.trace (R ω)).re ∂μ) = 1)
    (hpurity : r * (∫ ω, frobeniusSq (R ω) ∂μ) ≤ 1 + δ) :
    (∫ ω, ((Matrix.trace (R ω)).re - 1)^2 ∂μ) ≤ δ := by
  apply (integral_mono (trace_variance_integrable μ R hHerm r hrank hF hT)
    (((hF.const_mul r).sub (hT.const_mul 2)).add (integrable_const 1))
    (fun ω => trace_variance_le_purity (R ω) (hHerm ω) r (hrank ω))).trans
  exact purity_deviation_integral_le μ R r δ hF hT hmean hpurity

#print axioms sqrt_sub_self_sq_le
#print axioms sqrt_scaled_sub_sq_le
#print axioms cfc_sqrt_linear
#print axioms sqrt_error_spectral
#print axioms sqrt_error_le_purity
#print axioms sqrt_error_le_purity_of_rank
#print axioms frobeniusSq_cfc_sqrt_eq_trace
#print axioms trace_sq_le_rank_frobeniusSq
#print axioms trace_variance_le_purity
#print axioms sqrtError_measurable
#print axioms purity_deviation_integral_le
#print axioms sqrt_error_integrable
#print axioms sqrt_error_expected_le
#print axioms trace_variance_integrable
#print axioms trace_variance_expected_le
end
end ReflectedEntropy.CanonicalSqrtComparison
