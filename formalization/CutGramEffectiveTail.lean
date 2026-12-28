import CutGramEffectiveNetwork

/-! # Actual effective-cut flatness from the original unique graph cut -/
namespace ReflectedEntropy.CutGramEffectiveTail
noncomputable section
open Matrix MeasureTheory Filter TensorContractions NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramComplement CutGramBoundaryCoordinates CutGramFlatnessLimit
  CutGramEffectiveNetwork CutGramNormInstances GaussianHaarTensor FiniteCutGap
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [Fintype E]

theorem exists_factor_flat_tail (l : Filter I) (ends : E → V × V) (w : E → ℝ)
    (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e) (d : I → E → ℕ)
    [∀ i, Fintype (HalfInput ends (d i) bulk side)]
    [∀ i, Fintype (HalfInput ends (d i) bulk (complement side))]
    [∀ i, DecidableEq (HalfInput ends (d i) bulk side)]
    [∀ i, DecidableEq (HalfInput ends (d i) bulk (complement side))]
    [∀ i, Fintype (HalfOutput ends (d i) bulk side)]
    [∀ i, Fintype (HalfOutput ends (d i) bulk (complement side))]
    (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∃ α : ℝ, 0 < α ∧ Tendsto (fun i => (tensorGaussian (LocalIndex ends (d i))).real
      {x | χ i ^ (-α) < gramError (factor ends (d i) bulk side x)}) l (𝓝 0) := by
  obtain ⟨α, hα, HL, HR⟩ := exists_two_half_error_tails l ends w bulk side hw d χ hχone hχ hd hmin hunique
  have hdim (i : I) (e : E) : 0 < d i e := by
    have H : (0 : ℝ) < d i e := by
      rw [hd]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans (hχone i)) _
    exact_mod_cast H
  letI : ∀ i, Nonempty (HalfInput ends (d i) bulk side) := fun i =>
    ⟨(CutGramCardinality.inputEquiv ends (d i) bulk side).symm
      (fun e => ⟨0, hdim i e.val⟩)⟩
  have HLeq : (fun i => (tensorGaussian (LocalIndex ends (d i))).real
      {x | χ i ^ (-(2 * α)) < gramError (halfMap ends (d i) bulk side x)}) =
      (fun i => originalHalfErrorProbability ends (d i) bulk side (χ i ^ (-(2 * α)))) := by
    funext i
    apply congrArg (fun S => (tensorGaussian (LocalIndex ends (d i))).real S)
    apply Set.ext
    intro x
    change _ < gramError _ ↔ _
    rw [halfMap_errorNorm]
    rfl
  have HReq : (fun i => (tensorGaussian (LocalIndex ends (d i))).real
      {x | χ i ^ (-(2 * α)) < squareError (density ends (d i) bulk side x)}) =
      (fun i => originalHalfRawErrorProbability ends (d i) bulk (complement side)
        (χ i ^ (-(2 * α)))) := by
    funext i
    apply congrArg (fun S => (tensorGaussian (LocalIndex ends (d i))).real S)
    apply Set.ext
    intro x
    change _ < squareError _ ↔ _
    rw [density_errorNorm]
    rfl
  have HL' := HLeq.symm ▸ HL
  have HR' := HReq.symm ▸ HR
  have H := EffectiveCutFlatness.weighted_right_gram_tail_tendsto_zero
    (fun i => tensorGaussian (LocalIndex ends (d i))) l χ
    (fun i => zero_lt_one.trans (hχone i)) hχ
    (fun i => halfMap ends (d i) bulk side) (fun i => density ends (d i) bulk side)
    (fun i => density_posSemidef ends (d i) bulk side) α hα HL' HR'
  exact ⟨α, hα, H⟩

#print axioms exists_factor_flat_tail
end
end ReflectedEntropy.CutGramEffectiveTail
