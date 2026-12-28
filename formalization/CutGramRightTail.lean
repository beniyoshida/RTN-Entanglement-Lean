import CutGramSumTail
import MatrixSpectralBounds

/-! # Actual transposed cut-Gram operator tails

The cut contraction uses the ket-bra convention whose transpose is the usual
right Gram. Even trace moments are unchanged by transpose, so the same graph
bound controls the physical right-Gram components directly.
-/
namespace ReflectedEntropy.CutGramRightTail
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramExpansion CutGramTail
  CutGramSumTail FiniteCutGap
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem trace_transpose_power {A : Type*} [Fintype A] [DecidableEq A]
    (D : Matrix A A ℂ) (n : ℕ) :
    Matrix.trace (Matrix.transpose D ^ n) = Matrix.trace (D ^ n) := by
  rw [← Matrix.transpose_pow, Matrix.trace_transpose]

theorem transposedComponent_operator_tail (ℓ : ℕ) (hℓ : 0 < ℓ)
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
      {x | t < ‖Matrix.transpose (normalizedComponent ends d bulk selected cut x)‖} ≤
      (((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
        cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) / t ^ (2 * ℓ) := by
  have HI := (normalizedComponent_even_trace_integrable ℓ hℓ ends d bulk selected hsub cut).re
  have HIT : Integrable (fun x => (Matrix.trace
      (Matrix.transpose (normalizedComponent ends d bulk selected cut x) ^ (2 * ℓ))).re)
      (tensorEnsemble (LocalIndex ends d)) := by
    simpa only [trace_transpose_power] using HI
  have HB := MatrixSpectralBounds.operator_bad_event_le_trace_moment
    (tensorEnsemble (LocalIndex ends d))
    (fun x => Matrix.transpose (normalizedComponent ends d bulk selected cut x))
    (fun x => (normalizedComponent_isHermitian ends d bulk selected cut x).transpose)
    ℓ t ht HIT
  apply HB.trans
  have HH := div_le_div_of_nonneg_right
    (normalizedComponent_even_real_moment_le ℓ hℓ ends d w χ hχ hd hw bulk selected hsub cut
      marked hmarked gap hmin hgap) (pow_nonneg ht.le (2 * ℓ))
  simpa only [trace_transpose_power] using HH

def transposedSum (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ∑ f : NonemptyFlags bulk,
    Matrix.transpose (normalizedComponent ends d bulk (selectedOf bulk f.val) cut x)

theorem transpose_componentSum (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.transpose (componentSum ends d bulk cut x) = transposedSum ends d bulk cut x := by
  unfold componentSum transposedSum
  simp only [Matrix.transpose_sum]

theorem transposedSum_operator_tail (ℓ : ℕ) (hℓ : 0 < ℓ)
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 1 ≤ χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) (hw : ∀ e, 0 ≤ w e)
    (bulk : V → Bool) (cut : Terminal bulk → Bool) (gap : ℝ)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hgap : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c → c ≠ baseCut bulk cut →
      Triway.cutCost ends w (baseCut bulk cut) + gap ≤ Triway.cutCost ends w c)
    (t : ℝ) (ht : 0 < t) :
    (tensorEnsemble (LocalIndex ends d)).real {x | t < ‖transposedSum ends d bulk cut x‖} ≤
      (Fintype.card (NonemptyFlags bulk) : ℝ) *
        ((((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
          cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) /
            (t / Fintype.card (NonemptyFlags bulk)) ^ (2 * ℓ)) := by
  have HB := sum_bad_measure_le (tensorEnsemble (LocalIndex ends d))
    (fun f : NonemptyFlags bulk => fun x => Matrix.transpose
      (normalizedComponent ends d bulk (selectedOf bulk f.val) cut x)) t ht
  refine HB.trans ?_
  have HS : ∀ f : NonemptyFlags bulk,
      (tensorEnsemble (LocalIndex ends d)).real
        {x | t / Fintype.card (NonemptyFlags bulk) <
          ‖Matrix.transpose (normalizedComponent ends d bulk (selectedOf bulk f.val) cut x)‖} ≤
      ((((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
          cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) /
            (t / Fintype.card (NonemptyFlags bulk)) ^ (2 * ℓ)) := by
    intro f
    obtain ⟨v, hv⟩ := NonemptyFlags.exists_true bulk f
    have hn : 0 < Fintype.card (NonemptyFlags bulk) := Fintype.card_pos_iff.mpr ⟨f⟩
    have hsel : selectedOf bulk f.val v.val = true := by
      simp only [selectedOf, v.property, dite_true, hv]
    exact transposedComponent_operator_tail ℓ hℓ ends d w χ hχ hd hw bulk
      (selectedOf bulk f.val) (selectedOf_sub bulk f.val) cut v.val hsel gap hmin hgap
      _ (div_pos ht (by exact_mod_cast hn))
  have HH := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => HS f)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using HH

#print axioms trace_transpose_power
#print axioms transposedComponent_operator_tail
#print axioms transpose_componentSum
#print axioms transposedSum_operator_tail
end
end ReflectedEntropy.CutGramRightTail
