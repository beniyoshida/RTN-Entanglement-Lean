import CutGramRawFlatness
import CutGramComplement
import FiniteComponentTailLimit

/-! # Actual dimension-dependent half-Gram flatness in probability -/
namespace ReflectedEntropy.CutGramFlatnessLimit
noncomputable section
open MeasureTheory Filter TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramGap CutGramMoment CutGramCutGraph CutGramComplement
  CutGramFlatness CutGramLaw CutGramRawFlatness CutGramBoundaryCoordinates GaussianHaarTensor
  FiniteCutGap
open scoped Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem component_tail_tendsto_zero {I : Type*} (l : Filter I) (ends : E → V × V)
    (w : E → ℝ) (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (d : I → E → ℕ) (χ X : I → ℝ) (gap s : ℝ)
    (hgap : 2 * s < gap) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e) (hX : ∀ i, 0 ≤ X i)
    (HB : ∀ ℓ : ℕ, 0 < ℓ → ∀ i,
      X i ≤ componentTailBound ends (d i) bulk cut ℓ (χ i) gap (χ i ^ (-s))) :
    Tendsto X l (𝓝 0) := by
  apply FiniteComponentTailLimit.tail_bound_tendsto_zero l χ X
    (Fintype.card (CutGramSumTail.NonemptyFlags bulk))
    (fun ℓ => ((2 * ℓ).factorial : ℝ) ^ Fintype.card V)
    (fun ℓ => pow_nonneg (Nat.cast_nonneg _) _)
    (Triway.cutCost ends w (baseCut bulk cut)) gap s hgap hχone hχ hX
  intro ℓ hℓ i
  have HC := cutDimension_eq_rpow ends (d i) w (χ i) (zero_lt_one.trans (hχone i))
    (hd i) (baseCut bulk cut)
  simpa only [componentTailBound, HC] using HB ℓ hℓ i

def originalHalfErrorProbability (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (t : ℝ) : ℝ :=
  (tensorGaussian (LocalIndex ends d)).real
    {x | t < rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side) (halfTensors ends d side x)}

def originalHalfRawErrorProbability (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (t : ℝ) : ℝ :=
  (tensorGaussian (LocalIndex ends d)).real
    {x | t < rawErrorNorm (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side) (halfTensors ends d side x)}

theorem exists_half_error_tail_tendsto_zero {I : Type*} (l : Filter I)
    (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (d : I → E → ℕ) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ s : ℝ, 2 * s < gap →
      Tendsto (fun i => originalHalfErrorProbability ends (d i) bulk side (χ i ^ (-s))) l (𝓝 0) := by
  obtain ⟨gap, hg, HB⟩ := exists_half_rightGram_operator_tail ends w bulk side hw hmin hunique
  refine ⟨gap, hg, ?_⟩
  intro s hs
  apply component_tail_tendsto_zero l (halfEnds ends side) (fun e => w e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) (fun i e => d i e.val) χ _ gap s hs
    hχone hχ (fun i e => hd i e.val) (fun _ => measureReal_nonneg)
  intro ℓ hℓ i
  exact (half_error_probability_eq ends (d i) bulk side (χ i ^ (-s))).trans_le
    (HB ℓ hℓ (d i) (χ i) (hχone i).le (hd i) (χ i ^ (-s))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hχone i)) _))

theorem exists_half_raw_error_tail_tendsto_zero {I : Type*} (l : Filter I)
    (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (d : I → E → ℕ) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ s : ℝ, 2 * s < gap →
      Tendsto (fun i => originalHalfRawErrorProbability ends (d i) bulk side (χ i ^ (-s))) l (𝓝 0) := by
  obtain ⟨gap, hg, HB⟩ := exists_half_raw_operator_tail ends w bulk side hw hmin hunique
  refine ⟨gap, hg, ?_⟩
  intro s hs
  apply component_tail_tendsto_zero l (halfEnds ends side) (fun e => w e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) (fun i e => d i e.val) χ _ gap s hs
    hχone hχ (fun i e => hd i e.val) (fun _ => measureReal_nonneg)
  intro ℓ hℓ i
  exact (half_raw_error_probability_eq ends (d i) bulk side (χ i ^ (-s))).trans_le
    (HB ℓ hℓ (d i) (χ i) (hχone i).le (hd i) (χ i ^ (-s))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hχone i)) _))

/-- Both actual original-side Gaussian half-network errors vanish at one
common positive power. The raw orientation on the opposite side is the one
entering the effective weighted Gram factor. -/
theorem exists_two_half_error_tails {I : Type*} (l : Filter I)
    (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool) (hw : ∀ e, 0 ≤ w e)
    (d : I → E → ℕ) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∃ α : ℝ, 0 < α ∧
      Tendsto (fun i => originalHalfErrorProbability ends (d i) bulk side (χ i ^ (-(2 * α)))) l (𝓝 0) ∧
      Tendsto (fun i => originalHalfRawErrorProbability ends (d i) bulk (complement side)
        (χ i ^ (-(2 * α)))) l (𝓝 0) := by
  obtain ⟨gL, hgL, HL⟩ := exists_half_error_tail_tendsto_zero l ends w bulk side hw d χ hχone hχ hd hmin hunique
  obtain ⟨gR, hgR, HR⟩ := exists_half_raw_error_tail_tendsto_zero l ends w bulk (complement side) hw d χ
    hχone hχ hd (complement_minimum ends w bulk side hmin) (complement_unique ends w bulk side hunique)
  let α := min gL gR / 8
  have hα : 0 < α := div_pos (lt_min hgL hgR) (by norm_num)
  have hL : 2 * (2 * α) < gL := by dsimp [α]; nlinarith [min_le_left gL gR]
  have hR : 2 * (2 * α) < gR := by dsimp [α]; nlinarith [min_le_right gL gR]
  exact ⟨α, hα, HL (2 * α) hL, HR (2 * α) hR⟩

#print axioms component_tail_tendsto_zero
#print axioms exists_half_error_tail_tendsto_zero
#print axioms exists_half_raw_error_tail_tendsto_zero
#print axioms exists_two_half_error_tails
end
end ReflectedEntropy.CutGramFlatnessLimit
