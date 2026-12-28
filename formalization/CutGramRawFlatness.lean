import CutGramFlatnessTail
import CutGramLaw

/-! # The ket-bra orientation of the genuine half-Gram tail -/
namespace ReflectedEntropy.CutGramRawFlatness
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramHermitian CutGramExpansion
  CutGramSumTail CutGramRightTail CutGramIdentity CutGramCutGraph FiniteCutGap
  CutGramFlatness CutGramLaw CutGramBoundaryCoordinates CutGramGaussianCoordinates GaussianHaarTensor
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem dimension_ratio_nonneg (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) : 0 ≤ cutDimension ends d (baseCut bulk cut) / totalDimension d := by
  apply div_nonneg
  · exact Finset.prod_nonneg (fun e _ => by split_ifs <;> positivity)
  · exact Finset.prod_nonneg (fun e _ => Nat.cast_nonneg _)

theorem normalizedRaw_eq_transpose_rightGram (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    normalizedRaw ends d bulk cut x = Matrix.transpose (normalizedRightGram ends d bulk cut x) := by
  have H := congrArg Matrix.transpose (normalizedCutMap_rightGram ends d bulk cut x
    (dimension_ratio_nonneg ends d bulk cut))
  exact (Matrix.transpose_transpose _).symm.trans H.symm

def rawErrorNorm (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℝ :=
  ‖normalizedRaw ends d bulk cut x - 1‖

theorem rawErrorNorm_continuous (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) : Continuous (rawErrorNorm ends d bulk cut) := by
  have HT := normalizedCutMap_continuous ends d bulk cut
  have HE : rawErrorNorm ends d bulk cut = fun x =>
      ‖Matrix.transpose (Matrix.conjTranspose (normalizedCutMap ends d bulk cut x) *
        normalizedCutMap ends d bulk cut x) - 1‖ := by
    funext x
    exact congrArg (fun M => ‖M - 1‖) (normalizedRaw_eq_transpose_rightGram ends d bulk cut x)
  rw [HE]
  fun_prop

theorem rawErrorNorm_congr_bulk (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    (x y : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (H : ∀ v, bulk v = true → x v = y v) :
    rawErrorNorm ends d bulk cut x = rawErrorNorm ends d bulk cut y := by
  have HC := cutMap_congr_bulk ends d bulk cut x y H
  have HG : normalizedRaw ends d bulk cut x = normalizedRaw ends d bulk cut y := by
    refine (normalizedRaw_eq_transpose_rightGram ends d bulk cut x).trans ?_
    refine Eq.trans ?_ (normalizedRaw_eq_transpose_rightGram ends d bulk cut y).symm
    unfold normalizedRightGram normalizedCutMap
    rw [HC]
  exact congrArg (fun M => ‖M - 1‖) HG

theorem rawErrorNorm_eq_componentSum (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (HE : normalizedComponent ends d bulk (fun _ => false) cut x = 1) :
    rawErrorNorm ends d bulk cut x = ‖componentSum ends d bulk cut x‖ := by
  have HS := normalizedRaw_sub_empty ends d bulk cut x
  exact congrArg norm ((congrArg (fun M => normalizedRaw ends d bulk cut x - M) HE.symm).trans HS)

theorem half_raw_error_eq_fill (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : HalfVertex ends side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ) :
    rawErrorNorm (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side) x =
      rawErrorNorm (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side)
        (fillHalf ends d side (fun v => x (Sum.inl v))) := by
  apply rawErrorNorm_congr_bulk
  intro v hv
  cases v with
  | inl v => rfl
  | inr e => simp [halfBulk] at hv

theorem half_raw_error_probability_eq (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (t : ℝ) :
    (tensorGaussian (LocalIndex ends d)).real
      {x | t < rawErrorNorm (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) (halfTensors ends d side x)} =
      (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
        {x | t < rawErrorNorm (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) x} := by
  let F := fun y => rawErrorNorm (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) (fillHalf ends d side y)
  have HF : Continuous F := (rawErrorNorm_continuous (halfEnds ends side)
    (fun e => d e.val) (halfBulk ends bulk side) (halfCut ends bulk side)).comp
      (fillHalf_continuous ends d side)
  have HS : MeasurableSet {y | t < F y} := measurableSet_lt measurable_const HF.measurable
  have HL := (side_measurePreserving ends d side).measureReal_preimage HS.nullMeasurableSet
  have HR := (half_side_measurePreserving ends d side).measureReal_preimage HS.nullMeasurableSet
  have HE : (fun x => F (fun v => x (Sum.inl v))) =
      rawErrorNorm (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) := by
    funext x
    exact (half_raw_error_eq_fill ends d bulk side x).symm
  have Hreal := congrArg (fun f => (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
    {x | t < f x}) HE
  have HM : tensorGaussian (LocalIndex (halfEnds ends side) (fun e => d e.val)) =
      graphEnsemble (halfEnds ends side) (fun e => d e.val) := by
    unfold graphEnsemble
    exact tensorLaw_fintype_irrel _ _ _
  have HM' := congrArg (fun μ => μ.real ((fun x v => x (Sum.inl v)) ⁻¹' {y | t < F y})) HM
  exact HL.trans (HR.symm.trans (HM'.trans Hreal))

theorem exists_half_raw_operator_tail (ends : E → V × V) (w : E → ℝ)
    (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ (ℓ : ℕ), 0 < ℓ → ∀ (d : E → ℕ) (χ : ℝ), 1 ≤ χ →
      (∀ e, (d e : ℝ) = χ ^ w e) → ∀ t : ℝ, 0 < t →
      (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
        {x | t < rawErrorNorm (halfEnds ends side) (fun e => d e.val)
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
  have HB := componentSum_operator_tail ℓ hℓ (halfEnds ends side) (fun e => d e.val)
    (fun e => w e.val) χ hχ (fun e => hd e.val) (fun e => hw e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) gap HM HG t ht
  have HE₀ := normalizedComponent_empty_eq_one ends d hdim bulk side
  have HN := fun x => rawErrorNorm_eq_componentSum (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) x (by
      refine (HE₀ x).trans ?_
      exact congrArg (fun dec : DecidableEq (Input (halfCut ends bulk side)
        (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) =>
          (@Matrix.one _ ℂ dec inferInstance inferInstance).one) (Subsingleton.elim _ _))
  have HP := congrArg (fun f => (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
    {x | t < f x}) (funext HN)
  exact HP.trans_le HB

#print axioms dimension_ratio_nonneg
#print axioms normalizedRaw_eq_transpose_rightGram
#print axioms rawErrorNorm_continuous
#print axioms rawErrorNorm_congr_bulk
#print axioms rawErrorNorm_eq_componentSum
#print axioms half_raw_error_eq_fill
#print axioms half_raw_error_probability_eq
#print axioms exists_half_raw_operator_tail
end
end ReflectedEntropy.CutGramRawFlatness
