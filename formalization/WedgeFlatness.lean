import WedgeMinimum

namespace ReflectedEntropy.WedgeFlatness
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramHermitian CutGramExpansion
  CutGramSumTail CutGramRightTail CutGramIdentity CutGramCutGraph FiniteCutGap
  CutGramFlatness CutGramFlatnessLimit CutGramLaw CutGramBoundaryCoordinates
  NetworkPolynomial CutGramEffectiveNetwork CutGramNormInstances CutGramGroupedEffective
  GaussianMoments GaussianHaarTensor WedgeMinimum RegionRestriction NetworkBoundaryReindex
  ThreeBoundarySewing Matrix Filter
open scoped BigOperators Matrix.L2OpNorm Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Every half-graph competitor extends to a subregion of U. No condition
is imposed on the minimum of the complementary half. -/
theorem inner_strict (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool)
    (hi : InsideGap ends w (physicalBoundary bulk side) side) :
    ∀ c, BooleanBoundaryFeasible (cutBoundary (halfBulk ends bulk side) (halfCut ends bulk side)) c →
      c ≠ baseCut (halfBulk ends bulk side) (halfCut ends bulk side) →
      Triway.cutCost (halfEnds ends side) (fun e => w e.val)
        (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) <
        Triway.cutCost (halfEnds ends side) (fun e => w e.val) c := by
  rw [half_cutBoundary, half_baseCut]
  intro c hc hne
  have hp := input_pins ends side _ c hc
  rw [← cutCost_extend ends w side c hp,
      ← cutCost_extend ends w side (halfBase ends side) (fun _ => rfl), extend_halfBase]
  apply hi _ (extend_feasible ends side _ (physicalBoundary_feasible bulk side) c hc)
  · intro v h
    by_contra hn
    simp [extendCut, hn] at h
  intro heq
  apply hne
  funext v
  cases v with
  | inl v =>
    have h := congrFun heq v.val
    simpa [extendCut, v.property, halfBase] using h
  | inr e => exact hp e

/-- The right-Gram estimate uses just the strict inside gap. -/
theorem inside_operator_tail (ends : E → V × V) (w : E → ℝ)
    (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (hi : InsideGap ends w (physicalBoundary bulk side) side) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ (ℓ : ℕ), 0 < ℓ → ∀ (d : E → ℕ) (χ : ℝ), 1 ≤ χ →
      (∀ e, (d e : ℝ) = χ ^ w e) → ∀ t : ℝ, 0 < t →
      (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
        {x | t < rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) x} ≤
        halfTailBound ends d bulk side ℓ χ gap t := by
  have hs := inner_strict ends w bulk side hi

  obtain ⟨gap, hg, HG⟩ := exists_boolean_boundary_positive_gap
    (cutBoundary (halfBulk ends bulk side) (halfCut ends bulk side))
    (fun c => Triway.cutCost (halfEnds ends side) (fun e => w e.val) c)
    (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) (by
      intro c hc
      by_cases he : c = baseCut (halfBulk ends bulk side) (halfCut ends bulk side)
      · subst c; exact le_rfl
      exact (hs c hc he).le) (by
        intro c hc heq
        by_contra hn
        exact (hs c hc hn).ne heq.symm)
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
    (halfBulk ends bulk side) (halfCut ends bulk side) gap (by
      intro c hc
      by_cases he : c = baseCut (halfBulk ends bulk side) (halfCut ends bulk side)
      · subst c; exact le_rfl
      exact (hs c hc he).le) HG t ht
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

def groupedMap (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (region : Terminal bulk → Triway.Region) (hs : ∀ t, side t.val = retainRegion region t)
    (y : ScalarIndex (LocalIndex ends d) → ℝ) :=
  (halfMap ends d bulk side (unflattenTensor y)).submatrix
    (outputGroupedEquiv ends d bulk side region hs) id

theorem inside_flat {I : Type*} (l : Filter I)
    (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (region : Terminal bulk → Triway.Region) (hs : ∀ t, side t.val = retainRegion region t)
    (d : I → E → ℕ) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    [∀ i, Fintype (HalfInput ends (d i) bulk side)]
    [∀ i, DecidableEq (HalfInput ends (d i) bulk side)]
    [∀ i, Fintype (HalfOutput ends (d i) bulk side)]
    (hi : InsideGap ends w (physicalBoundary bulk side) side) :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real
      {y | χ i ^ (-s) < gramError (groupedMap ends (d i) bulk side region hs y)}) l (𝓝 0) := by
  obtain ⟨gap, hg, HB⟩ := inside_operator_tail ends w bulk side hw hi
  let s := gap / 4
  have hp : 2 * s < gap := by unfold s; linarith
  refine ⟨s, by unfold s; linarith, ?_⟩
  apply component_tail_tendsto_zero l (halfEnds ends side) (fun e => w e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) (fun i e => d i e.val) χ _ gap s hp
    hχone hχ (fun i e => hd i e.val) (fun _ => measureReal_nonneg)
  intro ℓ hℓ i
  have hm : MeasurableSet {x | χ i ^ (-s) < gramError (halfMap ends (d i) bulk side x)} :=
    measurableSet_lt measurable_const (gramError_continuous.measurable.comp
      (halfMap_continuous ends (d i) bulk side).measurable)
  have hP := (unflattenTensor_measurePreserving (J := LocalIndex ends (d i))).measureReal_preimage
    hm.nullMeasurableSet
  have hM : tensorEnsemble (LocalIndex ends (d i)) = tensorGaussian (LocalIndex ends (d i)) :=
    (tensorLaw_fintype_irrel _ _ _).symm
  simp only [groupedMap, row_submatrix_gramError]
  refine hP.trans_le ?_
  rw [hM]
  simp only [halfMap_errorNorm]
  exact (half_error_probability_eq ends (d i) bulk side (χ i ^ (-s))).trans_le
    (HB ℓ hℓ (d i) (χ i) (hχone i).le (hd i) (χ i ^ (-s))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hχone i)) _))

#print axioms inner_strict
#print axioms inside_operator_tail
#print axioms inside_flat
end
end ReflectedEntropy.WedgeFlatness
