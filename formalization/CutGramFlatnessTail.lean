import CutGramFlatness

namespace ReflectedEntropy.CutGramFlatness
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramHermitian CutGramExpansion
  CutGramSumTail CutGramRightTail CutGramIdentity CutGramCutGraph FiniteCutGap
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Original unique-cut hypotheses supply one positive graph gap and the
actual physical normalized right-Gram tail at every even moment order. -/
theorem exists_half_rightGram_operator_tail (ends : E → V × V) (w : E → ℝ)
    (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ (ℓ : ℕ), 0 < ℓ → ∀ (d : E → ℕ) (χ : ℝ), 1 ≤ χ →
      (∀ e, (d e : ℝ) = χ ^ w e) → ∀ t : ℝ, 0 < t →
      (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
        {x | t < rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) x} ≤
        halfTailBound ends d bulk side ℓ χ gap t := by
  have HM := actual_half_minimum ends w bulk side hmin
  have HU := actual_half_unique ends w bulk side hunique
  obtain ⟨gap, hg, HG⟩ := exists_boolean_boundary_positive_gap
    (cutBoundary (halfBulk ends bulk side) (halfCut ends bulk side))
    (fun c => Triway.cutCost (halfEnds ends side) (fun e => w e.val) c)
    (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) HM HU
  refine ⟨gap, hg, ?_⟩
  intro ℓ hℓ d χ hχ hd t ht
  have hdim : ∀ e, 0 < d e := by
    intro e
    have H : (0 : ℝ) < d e := by
      rw [hd]
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hχ) _
    exact_mod_cast H
  have HB := transposedSum_operator_tail ℓ hℓ (halfEnds ends side) (fun e => d e.val)
    (fun e => w e.val) χ hχ (fun e => hd e.val) (fun e => hw e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) gap HM HG t ht
  have HR : 0 ≤ cutDimension (halfEnds ends side) (fun e => d e.val)
      (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) /
        totalDimension (fun e : HalfEdge ends side => d e.val) := by
    apply div_nonneg
    · exact Finset.prod_nonneg (fun e _ => by split_ifs <;> positivity)
    · exact Finset.prod_nonneg (fun e _ => Nat.cast_nonneg _)
  have HE₀ := normalizedComponent_empty_eq_one ends d hdim bulk side
  have HN := fun x => rightGramErrorNorm_eq (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) x HR (by
      refine (HE₀ x).trans ?_
      exact congrArg (fun dec : DecidableEq (Input (halfCut ends bulk side)
        (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) =>
          (@Matrix.one _ ℂ dec inferInstance inferInstance).one) (Subsingleton.elim _ _))
  have HP := congrArg (fun f => (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real {x | t < f x}) (funext HN)
  exact HP.trans_le HB

#print axioms exists_half_rightGram_operator_tail
end
end ReflectedEntropy.CutGramFlatness
