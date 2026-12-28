import CutGramEffectiveAlgebra
import CutGramNormInstances
import CutGramPairAmplitude
import CutGramFlatnessLimit

/-! # Actual effective Gaussian cut factor -/
namespace ReflectedEntropy.CutGramEffectiveNetwork
noncomputable section
open Matrix MeasureTheory Filter Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramCutGraph CutGramCardinality CutGramHermitian CutGramGap CutGramMoment
  CutGramComplement CutGramAmplitudeCoordinates CutGramPairAmplitude CutGramBoundaryCoordinates
  CutGramFlatness CutGramRawFlatness CutGramLaw CutGramFlatnessLimit CutGramReindex
  CutGramEffectiveAlgebra CutGramNormInstances GaussianHaarTensor FiniteCutGap
open scoped BigOperators Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

abbrev HalfInput (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :=
  Input (halfCut ends bulk side)
    (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)

abbrev HalfOutput (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :=
  Output (halfCut ends bulk side)
    (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)

def halfMap (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (HalfOutput ends d bulk side) (HalfInput ends d bulk side) ℂ :=
  normalizedCutMap (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
    (halfCut ends bulk side) (halfTensors ends d side x)

def inputJoinEquiv (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :
    HalfInput ends d bulk (complement side) ≃ HalfInput ends d bulk side :=
  (cutIndexEquiv ends d bulk (complement side)).trans
    ((crossComplementEquiv ends d side).symm.trans (cutIndexEquiv ends d bulk side).symm)

variable (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
variable [Fintype (HalfInput ends d bulk side)] [Fintype (HalfInput ends d bulk (complement side))]
    [DecidableEq (HalfInput ends d bulk side)] [DecidableEq (HalfInput ends d bulk (complement side))]

def density (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (HalfInput ends d bulk side) (HalfInput ends d bulk side) ℂ :=
  squareEquiv (inputJoinEquiv ends d bulk side)
    (CutGramSumTail.normalizedRaw (halfEnds ends (complement side)) (fun e => d e.val)
      (halfBulk ends bulk (complement side)) (halfCut ends bulk (complement side))
      (halfTensors ends d (complement side) x))

variable [Fintype (HalfOutput ends d bulk (complement side))]

theorem density_eq_pairDensity (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    density ends d bulk side x = pairDensity (inputJoinEquiv ends d bulk side)
      (halfMap ends d bulk (complement side) x) := by
  apply congrArg (squareEquiv (inputJoinEquiv ends d bulk side))
  exact CutGramNormInstances.normalizedRaw_eq_transpose_rightGram
    (halfEnds ends (complement side)) (fun e => d e.val)
    (halfBulk ends bulk (complement side)) (halfCut ends bulk (complement side))
    (halfTensors ends d (complement side) x)

theorem density_posSemidef (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (density ends d bulk side x).PosSemidef := by
  rw [density_eq_pairDensity]
  exact pairDensity_posSemidef _ _

def factor (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (HalfOutput ends d bulk side) (HalfInput ends d bulk side) ℂ :=
  halfMap ends d bulk side x * (density_posSemidef ends d bulk side x).sqrt

variable [Fintype (HalfOutput ends d bulk side)]

theorem factor_gram (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    pairMatrix (inputJoinEquiv ends d bulk side) (halfMap ends d bulk side x)
      (halfMap ends d bulk (complement side) x) *
      (pairMatrix (inputJoinEquiv ends d bulk side) (halfMap ends d bulk side x)
        (halfMap ends d bulk (complement side) x))ᴴ =
      factor ends d bulk side x * (factor ends d bulk side x)ᴴ := by
  refine (pairMatrix_gram (inputJoinEquiv ends d bulk side) (halfMap ends d bulk side x)
    (halfMap ends d bulk (complement side) x)).trans ?_
  refine Eq.trans ?_ (GramPairFlatness.weighted_gram_factor
    (halfMap ends d bulk side x) (density_posSemidef ends d bulk side x))
  exact congrArg (fun M => halfMap ends d bulk side x * M * (halfMap ends d bulk side x)ᴴ)
    (density_eq_pairDensity ends d bulk side x).symm

theorem halfMap_errorNorm (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    gramError (halfMap ends d bulk side x) =
      rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) (halfTensors ends d side x) :=
  normalizedCutMap_error_eq _ _ _ _ _

theorem density_errorNorm (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    squareError (density ends d bulk side x) =
      rawErrorNorm (halfEnds ends (complement side)) (fun e => d e.val)
        (halfBulk ends bulk (complement side)) (halfCut ends bulk (complement side))
        (halfTensors ends d (complement side) x) := by
  refine (squareEquiv_sub_one_norm (inputJoinEquiv ends d bulk side) _).trans ?_
  exact normalizedRaw_error_eq _ _ _ _ _

omit [Fintype (HalfInput ends d bulk side)] [Fintype (HalfInput ends d bulk (complement side))]
    [DecidableEq (HalfInput ends d bulk side)] [DecidableEq (HalfInput ends d bulk (complement side))]
    [Fintype (HalfOutput ends d bulk side)] [Fintype (HalfOutput ends d bulk (complement side))] in
theorem halfTensors_continuous : Continuous (halfTensors ends d side) := by
  apply continuous_pi
  intro v
  cases v with
  | inr e => exact continuous_const
  | inl v =>
    apply continuous_pi
    intro j
    apply continuous_pi
    intro b
    change Continuous (fun x : (v : V) → LocalIndex ends d v → Bool → ℝ =>
      x v.val (CutGramCoordinates.halfLocalEquiv ends d side v j) b)
    exact (continuous_apply b).comp ((continuous_apply (CutGramCoordinates.halfLocalEquiv ends d side v j)).comp
      (continuous_apply v.val))

omit [Fintype (HalfInput ends d bulk side)] [Fintype (HalfInput ends d bulk (complement side))]
    [DecidableEq (HalfInput ends d bulk side)] [DecidableEq (HalfInput ends d bulk (complement side))]
    [Fintype (HalfOutput ends d bulk side)] [Fintype (HalfOutput ends d bulk (complement side))] in
theorem halfMap_continuous : Continuous (halfMap ends d bulk side) :=
  (normalizedCutMap_continuous _ _ _ _).comp (halfTensors_continuous ends d side)

theorem density_continuous : Continuous (density ends d bulk side) := by
  have HR := halfMap_continuous ends d bulk (complement side)
  have HG : Continuous (fun x =>
      (halfMap ends d bulk (complement side) x)ᴴ * halfMap ends d bulk (complement side) x) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x => ∑ o, star (halfMap ends d bulk (complement side) x o i) *
      halfMap ends d bulk (complement side) x o j)
    apply continuous_finset_sum
    intro o _
    exact (((continuous_apply i).comp ((continuous_apply o).comp HR)).star).mul
      ((continuous_apply j).comp ((continuous_apply o).comp HR))
  have HT : Continuous (fun x =>
      ((halfMap ends d bulk (complement side) x)ᴴ * halfMap ends d bulk (complement side) x)ᵀ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp ((continuous_apply j).comp HG)
  have HS : Continuous (squareEquiv (inputJoinEquiv ends d bulk side)) :=
    (AddMonoidHomClass.isometry_of_norm (squareEquiv (inputJoinEquiv ends d bulk side))
      (squareEquiv_norm (inputJoinEquiv ends d bulk side))).continuous
  have HE := funext (density_eq_pairDensity ends d bulk side)
  rw [HE]
  exact HS.comp HT

theorem factor_measurable : Measurable (factor ends d bulk side) :=
  EffectiveCutMeasurable.measurable_effective_factor (halfMap ends d bulk side)
    (density ends d bulk side) (density_posSemidef ends d bulk side)
    (halfMap_continuous ends d bulk side).measurable (density_continuous ends d bulk side).measurable

theorem input_card_eq_rpow (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (Fintype.card (HalfInput ends d bulk side) : ℝ) = χ ^ Triway.cutCost ends w side := by
  have HC₀ := input_card_eq_cutDimension ends d bulk side
  have HC : (Fintype.card (HalfInput ends d bulk side) : ℝ) =
      cutDimension (halfEnds ends side) (fun e => d e.val)
        (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) := by
    refine Eq.trans ?_ HC₀
    exact congrArg (fun F : Fintype (HalfInput ends d bulk side) =>
      ((@Fintype.card _ F : ℕ) : ℝ)) (Subsingleton.elim _ _)
  have Hcost := cutCost_extend ends w side (halfBase ends side) (fun _ => rfl)
  have Hcost' : Triway.cutCost (halfEnds ends side) (fun e => w e.val)
      (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) = Triway.cutCost ends w side := by
    exact (congrArg (Triway.cutCost (halfEnds ends side) (fun e => w e.val))
      (half_baseCut ends bulk side)).trans
      (Hcost.symm.trans (congrArg (Triway.cutCost ends w) (extend_halfBase ends side)))
  exact HC.trans ((cutDimension_eq_rpow (halfEnds ends side) (fun e => d e.val)
    (fun e => w e.val) χ hχ (fun e => hd e.val) _).trans (congrArg (fun c => χ ^ c) Hcost'))

#print axioms input_card_eq_rpow

#print axioms factor_gram
#print axioms halfMap_errorNorm
#print axioms density_errorNorm
#print axioms halfTensors_continuous
#print axioms halfMap_continuous
#print axioms density_continuous
#print axioms factor_measurable

#print axioms density_eq_pairDensity
#print axioms density_posSemidef
end
end ReflectedEntropy.CutGramEffectiveNetwork
