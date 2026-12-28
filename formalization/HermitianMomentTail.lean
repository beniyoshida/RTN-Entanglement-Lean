import ReflectedState
import MomentTail

/-!
# From actual Hermitian trace moments to simultaneous spectral tails

The event controls every eigenvalue at once. Its bound uses the trace of an
actual even matrix power, with no extra cardinality factor and no assumed
operator-norm inequality. The random tensor contraction estimate for that
trace remains a separate input.
-/

namespace ReflectedEntropy.HermitianMomentTail

open Matrix MeasureTheory
open scoped BigOperators

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem trace_even_pow_nonneg {D : Matrix A A ℂ} (hD : D.IsHermitian) (ℓ : ℕ) :
    0 ≤ (Matrix.trace (D ^ (2 * ℓ))).re := by
  rw [ReflectedState.trace_pow_eq_sum_eigenvalues hD]
  simp only [Complex.ofReal_re]
  exact Finset.sum_nonneg fun a _ => (even_two_mul ℓ).pow_nonneg _

theorem eigenvalue_even_pow_le_trace {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (ℓ : ℕ) (a : A) :
    |hD.eigenvalues a| ^ (2 * ℓ) ≤ (Matrix.trace (D ^ (2 * ℓ))).re := by
  rw [ReflectedState.trace_pow_eq_sum_eigenvalues hD]
  simp only [Complex.ofReal_re, (even_two_mul ℓ).pow_abs]
  exact Finset.single_le_sum (fun a _ => (even_two_mul ℓ).pow_nonneg _)
    (Finset.mem_univ a)

variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]

/-- One Markov estimate controls all eigenvalues of the actual matrix. -/
theorem spectral_bad_event_le_trace_moment (D : Ω → Matrix A A ℂ)
    (hD : ∀ ω, (D ω).IsHermitian) (ℓ : ℕ) (t : ℝ) (ht : 0 < t)
    (hint : Integrable (fun ω => (Matrix.trace (D ω ^ (2 * ℓ))).re) μ) :
    μ.real {ω | ∃ a, t < |(hD ω).eigenvalues a|} ≤
      (∫ ω, (Matrix.trace (D ω ^ (2 * ℓ))).re ∂μ) / t ^ (2 * ℓ) := by
  let Y : Ω → ℝ := fun ω => (Matrix.trace (D ω ^ (2 * ℓ))).re
  have hsub : {ω | ∃ a, t < |(hD ω).eigenvalues a|} ⊆
      {ω | t ^ (2 * ℓ) ≤ Y ω} := by
    rintro ω ⟨a, ha⟩
    exact (pow_le_pow_left₀ ht.le ha.le _).trans
      (eigenvalue_even_pow_le_trace (hD ω) ℓ a)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => trace_even_pow_nonneg (hD ω) ℓ) hint
    (t ^ (2 * ℓ))
  apply (le_div_iff₀ (pow_pos ht _)).mpr
  calc
    _ ≤ μ.real {ω | t ^ (2 * ℓ) ≤ Y ω} * t ^ (2 * ℓ) :=
      mul_le_mul_of_nonneg_right (measureReal_mono hsub) (pow_nonneg ht.le _)
    _ ≤ _ := by simpa only [Y, mul_comm] using hMarkov

theorem spectral_bad_event_le_even_moment_bound (D : Ω → Matrix A A ℂ)
    (hD : ∀ ω, (D ω).IsHermitian) (ℓ : ℕ) (χ C₀ g α K : ℝ) (hχ : 0 < χ)
    (hint : Integrable (fun ω => (Matrix.trace (D ω ^ (2 * ℓ))).re) μ)
    (hbound : (∫ ω, (Matrix.trace (D ω ^ (2 * ℓ))).re ∂μ) ≤
      K * χ ^ (C₀ - (ℓ : ℝ) * g)) :
    μ.real {ω | ∃ a, χ ^ (-α) < |(hD ω).eigenvalues a|} ≤
      K * χ ^ (C₀ - (ℓ : ℝ) * (g - 2 * α)) := by
  have H := spectral_bad_event_le_trace_moment μ D hD ℓ (χ ^ (-α))
    (Real.rpow_pos_of_pos hχ _) hint
  calc
    _ ≤ (K * χ ^ (C₀ - (ℓ : ℝ) * g)) / (χ ^ (-α)) ^ (2 * ℓ) :=
      H.trans (div_le_div_of_nonneg_right hbound
        (pow_nonneg (Real.rpow_nonneg hχ.le _) _))
    _ = _ := by
      rw [← Real.rpow_mul_natCast hχ.le (-α) (2 * ℓ),
        mul_div_assoc, ← Real.rpow_sub hχ]
      congr 1
      congr 1
      push_cast
      ring

theorem spectral_bad_event_le_polynomial_tail (D : Ω → Matrix A A ℂ)
    (hD : ∀ ω, (D ω).IsHermitian) (ℓ : ℕ) (χ C₀ g α β K : ℝ)
    (hχ : 1 ≤ χ) (hK : 0 ≤ K)
    (hint : Integrable (fun ω => (Matrix.trace (D ω ^ (2 * ℓ))).re) μ)
    (hbound : (∫ ω, (Matrix.trace (D ω ^ (2 * ℓ))).re ∂μ) ≤
      K * χ ^ (C₀ - (ℓ : ℝ) * g))
    (hexponent : C₀ - (ℓ : ℝ) * (g - 2 * α) ≤ -β) :
    μ.real {ω | ∃ a, χ ^ (-α) < |(hD ω).eigenvalues a|} ≤ K * χ ^ (-β) := by
  exact (spectral_bad_event_le_even_moment_bound μ D hD ℓ χ C₀ g α K
    (zero_lt_one.trans_le hχ) hint hbound).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hχ hexponent) hK)

end ReflectedEntropy.HermitianMomentTail

#print axioms ReflectedEntropy.HermitianMomentTail.trace_even_pow_nonneg
#print axioms ReflectedEntropy.HermitianMomentTail.eigenvalue_even_pow_le_trace
#print axioms ReflectedEntropy.HermitianMomentTail.spectral_bad_event_le_trace_moment
#print axioms ReflectedEntropy.HermitianMomentTail.spectral_bad_event_le_even_moment_bound
#print axioms ReflectedEntropy.HermitianMomentTail.spectral_bad_event_le_polynomial_tail
