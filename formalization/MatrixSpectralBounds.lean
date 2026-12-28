import HermitianMomentTail
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Actual Euclidean operator-norm spectral bounds

The norm in this module is explicitly the Euclidean operator norm, using the
mathlib Matrix.L2OpNorm scope. These results connect genuine trace-moment
tails to operator flatness and scalar functional-calculus errors to actual
matrix approximation errors.
-/

namespace ReflectedEntropy.MatrixSpectralBounds

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.L2OpNorm

variable {A : Type*} [Fintype A] [DecidableEq A]

local instance : CStarAlgebra (Matrix A A ℂ) := {}

theorem eigenvalue_abs_le_operator_norm {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (a : A) : |hD.eigenvalues a| ≤ ‖D‖ := by
  simpa only [Real.norm_eq_abs] using IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) D
    (hD.eigenvalues_mem_spectrum_real a) hD

theorem operator_norm_le_of_eigenvalue_bounds {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ a, |hD.eigenvalues a| ≤ δ) : ‖D‖ ≤ δ := by
  have H := norm_cfc_le (p := IsSelfAdjoint) (a := D) (f := fun x : ℝ => x) hδ (by
    intro x hx
    rw [hD.eigenvalues_eq_spectrum_real] at hx
    obtain ⟨a, rfl⟩ := hx
    simpa only [Real.norm_eq_abs] using h a)
  simpa only [cfc_id' (p := IsSelfAdjoint) ℝ D hD] using H

theorem operator_norm_le_iff_eigenvalue_bounds {D : Matrix A A ℂ}
    (hD : D.IsHermitian) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖D‖ ≤ δ ↔ ∀ a, |hD.eigenvalues a| ≤ δ :=
  ⟨fun h a => (eigenvalue_abs_le_operator_norm hD a).trans h,
    operator_norm_le_of_eigenvalue_bounds hD δ hδ⟩

theorem cfc_operator_error_le {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f g : ℝ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ a, |f (hD.eigenvalues a) - g (hD.eigenvalues a)| ≤ ε) :
    ‖cfc f D - cfc g D‖ ≤ ε := by
  have hf : ContinuousOn f (spectrum ℝ D) := (Matrix.finite_real_spectrum (A := D)).continuousOn f
  have hg : ContinuousOn g (spectrum ℝ D) := (Matrix.finite_real_spectrum (A := D)).continuousOn g
  rw [← cfc_sub f g D hf hg]
  apply norm_cfc_le hε
  intro x hx
  rw [hD.eigenvalues_eq_spectrum_real] at hx
  obtain ⟨a, rfl⟩ := hx
  simpa only [Real.norm_eq_abs] using h a

variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]

theorem operator_bad_event_le_trace_moment (D : Ω → Matrix A A ℂ)
    (hD : ∀ ω, (D ω).IsHermitian) (ℓ : ℕ) (t : ℝ) (ht : 0 < t)
    (hint : Integrable (fun ω => (Matrix.trace (D ω ^ (2 * ℓ))).re) μ) :
    μ.real {ω | t < ‖D ω‖} ≤
      (∫ ω, (Matrix.trace (D ω ^ (2 * ℓ))).re ∂μ) / t ^ (2 * ℓ) := by
  apply (measureReal_mono (show {ω | t < ‖D ω‖} ⊆
    {ω | ∃ a, t < |(hD ω).eigenvalues a|} from ?_)).trans
    (HermitianMomentTail.spectral_bad_event_le_trace_moment μ D hD ℓ t ht hint)
  intro ω hω
  by_contra h
  change ¬ ∃ a, t < |(hD ω).eigenvalues a| at h
  push_neg at h
  exact (not_le_of_gt hω) (operator_norm_le_of_eigenvalue_bounds (hD ω) t ht.le h)

theorem operator_bad_event_le_polynomial_tail (D : Ω → Matrix A A ℂ)
    (hD : ∀ ω, (D ω).IsHermitian) (ℓ : ℕ) (χ C₀ g α β K : ℝ)
    (hχ : 1 ≤ χ) (hK : 0 ≤ K)
    (hint : Integrable (fun ω => (Matrix.trace (D ω ^ (2 * ℓ))).re) μ)
    (hbound : (∫ ω, (Matrix.trace (D ω ^ (2 * ℓ))).re ∂μ) ≤
      K * χ ^ (C₀ - (ℓ : ℝ) * g))
    (hexponent : C₀ - (ℓ : ℝ) * (g - 2 * α) ≤ -β) :
    μ.real {ω | χ ^ (-α) < ‖D ω‖} ≤ K * χ ^ (-β) := by
  apply (measureReal_mono (show {ω | χ ^ (-α) < ‖D ω‖} ⊆
    {ω | ∃ a, χ ^ (-α) < |(hD ω).eigenvalues a|} from ?_)).trans
    (HermitianMomentTail.spectral_bad_event_le_polynomial_tail
      μ D hD ℓ χ C₀ g α β K hχ hK hint hbound hexponent)
  intro ω hω
  by_contra h
  change ¬ ∃ a, χ ^ (-α) < |(hD ω).eigenvalues a| at h
  push_neg at h
  exact (not_le_of_gt hω) (operator_norm_le_of_eigenvalue_bounds (hD ω) _
    (Real.rpow_nonneg (zero_le_one.trans hχ) _) h)

end
end ReflectedEntropy.MatrixSpectralBounds

#print axioms ReflectedEntropy.MatrixSpectralBounds.eigenvalue_abs_le_operator_norm
#print axioms ReflectedEntropy.MatrixSpectralBounds.operator_norm_le_of_eigenvalue_bounds
#print axioms ReflectedEntropy.MatrixSpectralBounds.operator_norm_le_iff_eigenvalue_bounds
#print axioms ReflectedEntropy.MatrixSpectralBounds.cfc_operator_error_le
#print axioms ReflectedEntropy.MatrixSpectralBounds.operator_bad_event_le_trace_moment
#print axioms ReflectedEntropy.MatrixSpectralBounds.operator_bad_event_le_polynomial_tail
