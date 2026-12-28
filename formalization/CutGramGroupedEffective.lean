import CutGramEffectiveTail
import NetworkBoundaryReindex
import NetworkReplicaDualEnsemble
import NetworkReplicaDualLimit

/-! # The actual grouped effective cut factor in independent scalar coordinates -/
namespace ReflectedEntropy.CutGramGroupedEffective
noncomputable section
open Matrix MeasureTheory Filter Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramCutGraph CutGramComplement CutGramBoundaryCoordinates CutGramFlatness
  CutGramLaw CutGramEffectiveNetwork CutGramNormInstances GaussianHaarTensor GaussianMoments
  NetworkPolynomial NetworkBoundaryReindex ThreeBoundarySewing FiniteCutGap
open scoped BigOperators Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Feasibility fixes the actual pin at every terminal of the bulk mask. -/
theorem physicalBoundary_bulk_eq (boundary : V → Option Bool) (base : V → Bool)
    (hbase : BooleanBoundaryFeasible boundary base) :
    physicalBoundary (NetworkReplicaDualEnsemble.bulk boundary) base = boundary := by
  funext v
  cases hb : boundary v with
  | none => simp [physicalBoundary, NetworkReplicaDualEnsemble.bulk, hb]
  | some b =>
    have H := hbase v b hb
    simp [physicalBoundary, NetworkReplicaDualEnsemble.bulk, hb, H]

theorem feasible_terminal_eq_retain (boundary : V → Option Bool) (base : V → Bool)
    (hbase : BooleanBoundaryFeasible boundary base)
    (t : Terminal (NetworkReplicaDualEnsemble.bulk boundary)) :
    base t.val = NetworkReplicaDualLimit.retain boundary t := by
  cases hb : boundary t.val with
  | none =>
    have H := t.property
    simp [NetworkReplicaDualEnsemble.bulk, hb] at H
  | some b =>
    have H := hbase t.val b hb
    simpa only [NetworkReplicaDualLimit.retain, hb, Option.getD_some] using H

theorem retained_terminal_match (boundary : V → Option Bool) (base : V → Bool)
    (hbase : BooleanBoundaryFeasible boundary base)
    (region : Terminal (NetworkReplicaDualEnsemble.bulk boundary) → Triway.Region)
    (hretain : retainRegion region = NetworkReplicaDualLimit.retain boundary)
    (t : Terminal (NetworkReplicaDualEnsemble.bulk boundary)) :
    base t.val = retainRegion region t :=
  (feasible_terminal_eq_retain boundary base hbase t).trans (congrFun hretain t).symm

def retainedSideEquiv (bulk side : V → Bool) (region : Terminal bulk → Triway.Region)
    (J : Terminal bulk → Type*) (hside : ∀ t, side t.val = retainRegion region t) :
    Input (retainRegion region) J ≃ ((t : {t : Terminal bulk // side t.val = true}) → J t.val) where
  toFun z t := z ⟨t.val, (hside t.val).symm.trans t.property⟩
  invFun z t := z ⟨t.val, (hside t.val).trans t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact A/B row grouping, including all actual terminal tensor legs. -/
def outputGroupedEquiv (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (region : Terminal bulk → Triway.Region) (hside : ∀ t, side t.val = retainRegion region t) :
    (AIndex region (fun t => LocalIndex ends d t.val) ×
      BIndex region (fun t => LocalIndex ends d t.val)) ≃ HalfOutput ends d bulk side :=
  (retainedEquiv region (fun t => LocalIndex ends d t.val)).trans
    ((retainedSideEquiv bulk side region (fun t => LocalIndex ends d t.val) hside).trans
      (outputEquiv ends d bulk side).symm)

section Rows
variable {O A B : Type*} [Fintype O] [Fintype A] [Fintype B] [DecidableEq B]

theorem row_submatrix_rightGram (e : A ≃ O) (T : Matrix O B ℂ) :
    (T.submatrix e id)ᴴ * T.submatrix e id = Tᴴ * T := by
  funext i j
  change (∑ a, star (T (e a) i) * T (e a) j) = ∑ o, star (T o i) * T o j
  exact Equiv.sum_comp e (fun o => star (T o i) * T o j)

theorem row_submatrix_gramError (e : A ≃ O) (T : Matrix O B ℂ) :
    gramError (T.submatrix e id) = gramError T :=
  congrArg (fun M => ‖M - 1‖) (row_submatrix_rightGram e T)

theorem gramError_continuous : Continuous (gramError (O := O) (I := B)) := by
  unfold gramError
  fun_prop
end Rows

variable (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (region : Terminal bulk → Triway.Region) (hside : ∀ t, side t.val = retainRegion region t)
variable [Fintype (HalfInput ends d bulk side)] [Fintype (HalfInput ends d bulk (complement side))]
    [DecidableEq (HalfInput ends d bulk side)] [DecidableEq (HalfInput ends d bulk (complement side))]
    [Fintype (HalfOutput ends d bulk side)] [Fintype (HalfOutput ends d bulk (complement side))]
    [Fintype (AIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val))]

def groupedFactor (y : ScalarIndex (LocalIndex ends d) → ℝ) :
    Matrix (AIndex region (fun t => LocalIndex ends d t.val) ×
      BIndex region (fun t => LocalIndex ends d t.val)) (HalfInput ends d bulk side) ℂ :=
  (factor ends d bulk side (unflattenTensor y)).submatrix
    (outputGroupedEquiv ends d bulk side region hside) id

theorem groupedFactor_measurable : Measurable (groupedFactor ends d bulk side region hside) := by
  have HT := (factor_measurable ends d bulk side).comp unflattenTensor_measurable
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).comp
    ((measurable_pi_apply (outputGroupedEquiv ends d bulk side region hside a)).comp HT)

theorem groupedFactor_gramError (y : ScalarIndex (LocalIndex ends d) → ℝ) :
    gramError (groupedFactor ends d bulk side region hside y) =
      gramError (factor ends d bulk side (unflattenTensor y)) :=
  row_submatrix_gramError _ _

theorem groupedFactor_error_probability (t : ℝ) :
    (productGaussian (ScalarIndex (LocalIndex ends d))).real
      {y | t < gramError (groupedFactor ends d bulk side region hside y)} =
      (tensorGaussian (LocalIndex ends d)).real
        {x | t < gramError (factor ends d bulk side x)} := by
  have HS : MeasurableSet {x | t < gramError (factor ends d bulk side x)} :=
    measurableSet_lt measurable_const (gramError_continuous.measurable.comp (factor_measurable ends d bulk side))
  have HP := (unflattenTensor_measurePreserving (J := LocalIndex ends d)).measureReal_preimage HS.nullMeasurableSet
  have HE := funext (groupedFactor_gramError ends d bulk side region hside)
  have HM : tensorEnsemble (LocalIndex ends d) = tensorGaussian (LocalIndex ends d) := by
    exact (tensorLaw_fintype_irrel _ _ _).symm
  have Hprob := congrArg (fun f => (productGaussian (ScalarIndex (LocalIndex ends d))).real
    {y | t < f y}) HE
  exact Hprob.trans (HP.trans (congrArg (fun μ => μ.real {x | t < gramError (factor ends d bulk side x)}) HM))

theorem groupedFactor_gram (y : ScalarIndex (LocalIndex ends d) → ℝ) :
    groupedFactor ends d bulk side region hside y *
      (groupedFactor ends d bulk side region hside y)ᴴ =
      (factor ends d bulk side (unflattenTensor y) * (factor ends d bulk side (unflattenTensor y))ᴴ).submatrix
        (outputGroupedEquiv ends d bulk side region hside) (outputGroupedEquiv ends d bulk side region hside) := by
  unfold groupedFactor
  rw [Matrix.conjTranspose_submatrix]
  exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _

end
end ReflectedEntropy.CutGramGroupedEffective

namespace ReflectedEntropy.CutGramGroupedEffective
noncomputable section
open Matrix MeasureTheory Filter TensorContractions NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramComplement CutGramFlatnessLimit CutGramEffectiveNetwork CutGramNormInstances
  GaussianMoments NetworkPolynomial ThreeBoundarySewing NetworkBoundaryReindex FiniteCutGap
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [Fintype E]

/-- The actual A/B-grouped effective factor is flat with a positive power,
under the genuine product of independent real standard Gaussian coordinates. -/
theorem exists_groupedFactor_flat_tail (l : Filter I) (ends : E → V × V) (w : E → ℝ)
    (bulk side : V → Bool) (region : Terminal bulk → Triway.Region)
    (hside : ∀ t, side t.val = retainRegion region t)
    (hw : ∀ e, 0 ≤ w e) (d : I → E → ℕ)
    [∀ i, Fintype (HalfInput ends (d i) bulk side)]
    [∀ i, Fintype (HalfInput ends (d i) bulk (complement side))]
    [∀ i, DecidableEq (HalfInput ends (d i) bulk side)]
    [∀ i, DecidableEq (HalfInput ends (d i) bulk (complement side))]
    [∀ i, Fintype (HalfOutput ends (d i) bulk side)]
    [∀ i, Fintype (HalfOutput ends (d i) bulk (complement side))]
    [∀ i, Fintype (AIndex region (fun t => LocalIndex ends (d i) t.val) ×
      BIndex region (fun t => LocalIndex ends (d i) t.val))]
    (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∃ α : ℝ, 0 < α ∧ Tendsto (fun i =>
      (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real
        {y | χ i ^ (-α) < gramError (groupedFactor ends (d i) bulk side region hside y)}) l (𝓝 0) := by
  obtain ⟨α, hα, H⟩ := CutGramEffectiveTail.exists_factor_flat_tail l ends w bulk side hw d χ hχone hχ hd hmin hunique
  have HE := funext (fun i => groupedFactor_error_probability ends (d i) bulk side region hside (χ i ^ (-α)))
  exact ⟨α, hα, HE.symm ▸ H⟩

#print axioms groupedFactor_gram
#print axioms exists_groupedFactor_flat_tail

#print axioms physicalBoundary_bulk_eq
#print axioms feasible_terminal_eq_retain
#print axioms retained_terminal_match
#print axioms retainedSideEquiv
#print axioms outputGroupedEquiv
#print axioms row_submatrix_rightGram
#print axioms row_submatrix_gramError
#print axioms gramError_continuous
#print axioms groupedFactor_measurable
#print axioms groupedFactor_gramError
#print axioms groupedFactor_error_probability
end
end ReflectedEntropy.CutGramGroupedEffective
