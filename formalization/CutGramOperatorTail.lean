import CutGramTail
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Genuine operator norm tails for centered half-network components -/
namespace ReflectedEntropy.CutGramOperatorTail
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramTail FiniteCutGap
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- For an actual Hermitian matrix, controlling every eigenvalue controls
its operator norm, with no dimension factor. -/
theorem norm_le_of_eigenvalues_le {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {D : Matrix A A ℂ} (hD : D.IsHermitian) (t : ℝ)
    (hval : ∀ a, |hD.eigenvalues a| ≤ t) : ‖D‖ ≤ t := by
  letI : CStarAlgebra (Matrix A A ℂ) := {}
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := D) hD.isSelfAdjoint with H | H
  · obtain ⟨a, ha⟩ := hD.eigenvalues_eq_spectrum_real ▸ H
    have HV := hval a
    simpa only [ha, abs_of_nonneg (norm_nonneg D)] using HV
  · obtain ⟨a, ha⟩ := hD.eigenvalues_eq_spectrum_real ▸ H
    have HV := hval a
    simpa only [ha, abs_neg, abs_of_nonneg (norm_nonneg D)] using HV

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The actual normalized locally centered half-network component has an
operator norm tail supplied by its proved graph Wick moment estimate. -/
theorem normalizedComponent_operator_tail (ℓ : ℕ) (hℓ : 0 < ℓ)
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
      {x | t < ‖normalizedComponent ends d bulk selected cut x‖} ≤
      (((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
        cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) / t ^ (2 * ℓ) := by
  have hχ0 : 0 < χ := lt_of_lt_of_le zero_lt_one hχ
  have hdim : ∀ e, 0 < d e := by
    intro e
    have H : (0 : ℝ) < d e := by rw [hd]; exact Real.rpow_pos_of_pos hχ0 _
    exact_mod_cast H
  letI : Nonempty (Input cut (fun v => LocalIndex ends d v.val)) :=
    ⟨fun _ leg => ⟨0, hdim leg.val.1⟩⟩
  have Hsub : {x | t < ‖normalizedComponent ends d bulk selected cut x‖} ⊆
      {x | ∃ a, t < |(normalizedComponent_isHermitian ends d bulk selected cut x).eigenvalues a|} := by
    intro x hx
    by_contra H
    change ¬ ∃ a, t < |(normalizedComponent_isHermitian ends d bulk selected cut x).eigenvalues a| at H
    push_neg at H
    exact (not_le_of_gt hx) (norm_le_of_eigenvalues_le
      (normalizedComponent_isHermitian ends d bulk selected cut x) t H)
  exact (measureReal_mono Hsub).trans
    (normalizedComponent_spectral_tail ℓ hℓ ends d w χ hχ hd hw bulk selected hsub cut
      marked hmarked gap hmin hgap t ht)

#print axioms norm_le_of_eigenvalues_le
#print axioms normalizedComponent_operator_tail
end
end ReflectedEntropy.CutGramOperatorTail
