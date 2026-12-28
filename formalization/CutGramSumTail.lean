import CutGramOperatorTail
import CutGramExpansion

/-! # Finite local-component sum tails

The bad event for the actual sum of locally centered cut-Gram components is
bounded by a union of genuine component operator-norm bad events. This is the
finite-subset step needed for global Gram flatness.
-/
namespace ReflectedEntropy.CutGramSumTail
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramExpansion
  CutGramOperatorTail FiniteCutGap
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- The norm of a finite sum can exceed a threshold only when some summand
exceeds the threshold divided by the actual number of summands. -/
theorem sum_bad_subset {Ω I M : Type*} [Fintype I] [SeminormedAddCommGroup M]
    (F : I → Ω → M) (t : ℝ) (ht : 0 < t) :
    {x | t < ‖∑ i, F i x‖} ⊆ ⋃ i, {x | t / Fintype.card I < ‖F i x‖} := by
  intro x hx
  by_contra H
  have HV : ∀ i, ‖F i x‖ ≤ t / Fintype.card I := by
    intro i
    by_contra hi
    exact H (Set.mem_iUnion.mpr ⟨i, lt_of_not_ge hi⟩)
  have HB := (norm_sum_le Finset.univ (fun i => F i x)).trans
    (Finset.sum_le_sum (fun i _ => HV i))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at HB
  by_cases hc : Fintype.card I = 0
  · simp only [hc, Nat.cast_zero, zero_mul] at HB
    exact (not_le_of_gt (lt_trans ht hx)) HB
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hc)] at HB
    exact (not_le_of_gt hx) HB

theorem sum_bad_measure_le {Ω I M : Type*} [MeasurableSpace Ω] [Fintype I]
    [SeminormedAddCommGroup M] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : I → Ω → M) (t : ℝ) (ht : 0 < t) :
    μ.real {x | t < ‖∑ i, F i x‖} ≤
      ∑ i, μ.real {x | t / Fintype.card I < ‖F i x‖} :=
  (measureReal_mono (sum_bad_subset F t ht)).trans
    (measureReal_iUnion_fintype_le _)

variable {V E : Type*} [Fintype V] [Fintype E]

abbrev NonemptyFlags (bulk : V → Bool) :=
  {flags : {v : V // bulk v = true} → Bool // flags ≠ fun _ => false}

theorem NonemptyFlags.exists_true (bulk : V → Bool) (f : NonemptyFlags bulk) :
    ∃ v, f.val v = true := by
  by_contra H
  push_neg at H
  apply f.property
  funext v
  cases hf : f.val v <;> simp_all

def componentSum (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ∑ f : NonemptyFlags bulk,
    normalizedComponent ends d bulk (selectedOf bulk f.val) cut x

def normalizedRaw (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((cutDimension ends d (baseCut bulk cut) / totalDimension d : ℝ) : ℂ) •
    cutMatrix ends d bulk cut (fun v i j => CenteredNetworkWick.gaussianDouble (x v.val) i j)

/-- The actual normalized raw cut Gram is the empty deterministic component
plus exactly the locally centered sum appearing in the proved tail estimate. -/
theorem normalizedRaw_eq_empty_add_components (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    normalizedRaw ends d bulk cut x =
      normalizedComponent ends d bulk (fun _ => false) cut x +
        componentSum ends d bulk cut x := by
  have H := congrArg
    (fun M => ((cutDimension ends d (baseCut bulk cut) / totalDimension d : ℝ) : ℂ) • M)
    (raw_cutMatrix_eq_sum_components ends d bulk cut x)
  dsimp only at H
  rw [Finset.smul_sum] at H
  change normalizedRaw ends d bulk cut x =
    ∑ flags : {v : V // bulk v = true} → Bool,
      normalizedComponent ends d bulk (selectedOf bulk flags) cut x at H
  have HS := Fintype.sum_eq_add_sum_subtype_ne
    (fun flags : {v : V // bulk v = true} → Bool =>
      normalizedComponent ends d bulk (selectedOf bulk flags) cut x) (fun _ => false)
  refine H.trans (HS.trans ?_)
  apply congrArg₂ (· + ·)
  · apply congrArg (fun selected => normalizedComponent ends d bulk selected cut x)
    funext v
    unfold selectedOf
    split_ifs <;> rfl
  · unfold componentSum
    apply Finset.sum_congr (by apply Finset.ext; intro f; simp only [Finset.mem_univ])
    intro f _
    rfl

theorem normalizedRaw_sub_empty (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    normalizedRaw ends d bulk cut x - normalizedComponent ends d bulk (fun _ => false) cut x =
      componentSum ends d bulk cut x := by
  rw [normalizedRaw_eq_empty_add_components]
  exact add_sub_cancel_left _ _

/-- The actual finite sum of locally centered normalized cut components has
an operator-norm tail with a graph-dependent finite multiplicity constant. -/
theorem componentSum_operator_tail (ℓ : ℕ) (hℓ : 0 < ℓ)
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 1 ≤ χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) (hw : ∀ e, 0 ≤ w e)
    (bulk : V → Bool) (cut : Terminal bulk → Bool) (gap : ℝ)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hgap : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c → c ≠ baseCut bulk cut →
      Triway.cutCost ends w (baseCut bulk cut) + gap ≤ Triway.cutCost ends w c)
    (t : ℝ) (ht : 0 < t) :
    (tensorEnsemble (LocalIndex ends d)).real {x | t < ‖componentSum ends d bulk cut x‖} ≤
      (Fintype.card (NonemptyFlags bulk) : ℝ) *
        ((((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
          cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) /
            (t / Fintype.card (NonemptyFlags bulk)) ^ (2 * ℓ)) := by
  have HB := sum_bad_measure_le (tensorEnsemble (LocalIndex ends d))
    (fun f : NonemptyFlags bulk => normalizedComponent ends d bulk (selectedOf bulk f.val) cut)
    t ht
  refine HB.trans ?_
  have HS : ∀ f : NonemptyFlags bulk,
      (tensorEnsemble (LocalIndex ends d)).real
        {x | t / Fintype.card (NonemptyFlags bulk) <
          ‖normalizedComponent ends d bulk (selectedOf bulk f.val) cut x‖} ≤
      ((((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
          cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) /
            (t / Fintype.card (NonemptyFlags bulk)) ^ (2 * ℓ)) := by
    intro f
    obtain ⟨v, hv⟩ := NonemptyFlags.exists_true bulk f
    have hn : 0 < Fintype.card (NonemptyFlags bulk) :=
      Fintype.card_pos_iff.mpr ⟨f⟩
    have hsel : selectedOf bulk f.val v.val = true := by
      simp only [selectedOf, v.property, dite_true, hv]
    exact normalizedComponent_operator_tail ℓ hℓ ends d w χ hχ hd hw bulk
      (selectedOf bulk f.val) (selectedOf_sub bulk f.val) cut v.val hsel gap hmin hgap
      _ (div_pos ht (by exact_mod_cast hn))
  have HH := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => HS f)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using HH

#print axioms sum_bad_subset
#print axioms sum_bad_measure_le
#print axioms NonemptyFlags.exists_true
#print axioms normalizedRaw_eq_empty_add_components
#print axioms normalizedRaw_sub_empty
#print axioms componentSum_operator_tail
end
end ReflectedEntropy.CutGramSumTail
