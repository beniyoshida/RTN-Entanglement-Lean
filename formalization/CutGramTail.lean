import CutGramMoment
import CutGramHermitian
import HermitianMomentTail

/-! # Actual cut-component Gaussian spectral tails

The trace moment estimate is instantiated on the genuine normalized matrix
components, including their proved Hermiticity and Gaussian integrability.
No random matrix moment or concentration estimate is assumed.
-/
namespace ReflectedEntropy.CutGramTail
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramHermitian FiniteCutGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem normalizedComponent_isHermitian (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (normalizedComponent ends d bulk selected cut x).IsHermitian := by
  have H := component_isHermitian ends d bulk selected cut x
  unfold Matrix.IsHermitian normalizedComponent
  rw [Matrix.conjTranspose_smul, H]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem normalizedComponent_trace_integrable (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) :
    Integrable (fun x => Matrix.trace (normalizedComponent ends d bulk selected cut x ^ (n + 1)))
      (tensorEnsemble (LocalIndex ends d)) := by
  unfold normalizedComponent
  simp_rw [smul_pow, Matrix.trace_smul]
  exact (component_trace_integrable n ends d bulk selected hsub cut).smul
    (((cutDimension ends d (baseCut bulk cut) / totalDimension d : ℝ) : ℂ) ^ (n + 1))

theorem normalizedComponent_even_trace_integrable (ℓ : ℕ) (hℓ : 0 < ℓ)
    (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (hsub : ∀ v, selected v = true → bulk v = true) (cut : Terminal bulk → Bool) :
    Integrable (fun x => Matrix.trace (normalizedComponent ends d bulk selected cut x ^ (2 * ℓ)))
      (tensorEnsemble (LocalIndex ends d)) := by
  have H := normalizedComponent_trace_integrable (2 * ℓ - 1) ends d bulk selected hsub cut
  have hn : 2 * ℓ - 1 + 1 = 2 * ℓ := by omega
  simpa only [hn] using H

/-- Actual even real trace moment, in the integral form used by Markov. -/
theorem normalizedComponent_even_real_moment_le (ℓ : ℕ) (hℓ : 0 < ℓ)
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 1 ≤ χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) (hw : ∀ e, 0 ≤ w e)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) (marked : V) (hmarked : selected marked = true)
    (gap : ℝ)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hgap : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c → c ≠ baseCut bulk cut →
      Triway.cutCost ends w (baseCut bulk cut) + gap ≤ Triway.cutCost ends w c) :
    (∫ x, (Matrix.trace (normalizedComponent ends d bulk selected cut x ^ (2 * ℓ))).re
      ∂tensorEnsemble (LocalIndex ends d)) ≤
      ((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
        cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap) := by
  have HI := normalizedComponent_even_trace_integrable ℓ hℓ ends d bulk selected hsub cut
  have HR := integral_re HI
  simp only [RCLike.re_eq_complex_re] at HR
  rw [HR]
  exact normalizedComponent_even_moment_le ℓ hℓ ends d w χ hχ hd hw bulk selected hsub cut
    marked hmarked gap hmin hgap

/-- Genuine component spectral bad events have the actual graph-derived
moment bound, simultaneously for every eigenvalue. -/
theorem normalizedComponent_spectral_tail (ℓ : ℕ) (hℓ : 0 < ℓ)
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 1 ≤ χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) (hw : ∀ e, 0 ≤ w e)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) (marked : V) (hmarked : selected marked = true)
    (gap : ℝ)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hgap : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c → c ≠ baseCut bulk cut →
      Triway.cutCost ends w (baseCut bulk cut) + gap ≤ Triway.cutCost ends w c)
    (t : ℝ) (ht : 0 < t) :
    (tensorEnsemble (LocalIndex ends d)).real
      {x | ∃ a, t < |(normalizedComponent_isHermitian ends d bulk selected cut x).eigenvalues a|} ≤
      (((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
        cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) / t ^ (2 * ℓ) := by
  have HI := normalizedComponent_even_trace_integrable ℓ hℓ ends d bulk selected hsub cut
  have HT := HermitianMomentTail.spectral_bad_event_le_trace_moment
    (tensorEnsemble (LocalIndex ends d))
    (normalizedComponent ends d bulk selected cut)
    (normalizedComponent_isHermitian ends d bulk selected cut) ℓ t ht HI.re
  exact HT.trans (div_le_div_of_nonneg_right
    (normalizedComponent_even_real_moment_le ℓ hℓ ends d w χ hχ hd hw bulk selected hsub cut
      marked hmarked gap hmin hgap) (pow_nonneg ht.le _))

#print axioms normalizedComponent_isHermitian
#print axioms normalizedComponent_trace_integrable
#print axioms normalizedComponent_even_trace_integrable
#print axioms normalizedComponent_even_real_moment_le
#print axioms normalizedComponent_spectral_tail
end
end ReflectedEntropy.CutGramTail
