import CutGramFlatness
import CutGramGaussianCoordinates
import CutGramBoundaryCoordinates

/-! # Actual side-Gaussian law and half-network Gram errors -/
namespace ReflectedEntropy.CutGramLaw
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramCutGraph CutGramHermitian CutGramFlatness
  CutGramCoordinates CutGramGaussianCoordinates CutGramBoundaryCoordinates GaussianHaarTensor
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem tensorLaw_fintype_irrel {W : Type*} [Fintype W] (J : W → Type*)
    (F G : ∀ w, Fintype (J w)) :
    @tensorGaussian W inferInstance J F = @tensorEnsemble W inferInstance J G := by
  cases Subsingleton.elim F G
  rfl

theorem tensorEntry_continuous {J : V → Type*} (v : V) (j : J v) :
    Continuous (fun x : (v : V) → J v → Bool → ℝ => tensorEntry x v j) := by
  unfold tensorEntry ComplexGaussianWick.coordinate ComplexGaussianMoments.standardComplexCoordinate
  fun_prop

theorem openAmplitude_continuous (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (b : Boundary ends d bulk) :
    Continuous (fun x => openAmplitude ends d bulk x b) := by
  unfold openAmplitude
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul continuous_const
  apply continuous_finset_prod
  intro v _
  exact tensorEntry_continuous v.val _

theorem cutMap_continuous (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) : Continuous (cutMap ends d bulk cut) := by
  apply continuous_pi
  intro o
  apply continuous_pi
  intro k
  exact openAmplitude_continuous ends d bulk _

theorem normalizedCutMap_continuous (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) : Continuous (normalizedCutMap ends d bulk cut) := by
  unfold normalizedCutMap
  exact continuous_const.smul (cutMap_continuous ends d bulk cut)

theorem rightGramErrorNorm_continuous (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) : Continuous (rightGramErrorNorm ends d bulk cut) := by
  have HT := normalizedCutMap_continuous ends d bulk cut
  unfold rightGramErrorNorm normalizedRightGram
  fun_prop

theorem cutMap_congr_bulk (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    (x y : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (H : ∀ v, bulk v = true → x v = y v) :
    cutMap ends d bulk cut x = cutMap ends d bulk cut y := by
  funext o k
  unfold cutMap openAmplitude
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z => boundaryKernel ends d bulk (assemble cut k o) i * z)
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (fun z => ComplexGaussianWick.coordinate z
    (graphAssignment ends d v.val i)) (H v.val v.property)

theorem rightGramErrorNorm_congr_bulk (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    (x y : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (H : ∀ v, bulk v = true → x v = y v) :
    rightGramErrorNorm ends d bulk cut x = rightGramErrorNorm ends d bulk cut y := by
  have HC := cutMap_congr_bulk ends d bulk cut x y H
  unfold rightGramErrorNorm normalizedRightGram normalizedCutMap
  rw [HC]

def fillHalf (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (y : (v : SideVertex side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v) → Bool → ℝ) :
    (v : HalfVertex ends side) → LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ
  | Sum.inl v => y v
  | Sum.inr _ => fun _ _ => 0

theorem fillHalf_continuous (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    Continuous (fillHalf ends d side) := by
  apply continuous_pi
  intro v
  cases v with
  | inl v => exact continuous_apply v
  | inr _ => exact continuous_const

theorem half_error_eq_fill (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : HalfVertex ends side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ) :
    rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side) x =
      rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side)
        (fillHalf ends d side (fun v => x (Sum.inl v))) := by
  apply rightGramErrorNorm_congr_bulk
  intro v hv
  cases v with
  | inl v => rfl
  | inr e => simp [halfBulk] at hv

/-- The original tensors and independent half tensors have exactly the same
physical half-Gram error law, with the real Gaussian coordinates transported. -/
theorem half_error_probability_eq (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (t : ℝ) :
    (tensorGaussian (LocalIndex ends d)).real
      {x | t < rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) (halfTensors ends d side x)} =
      (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
        {x | t < rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) x} := by
  let F := fun y => rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) (fillHalf ends d side y)
  have HF : Continuous F := (rightGramErrorNorm_continuous (halfEnds ends side)
    (fun e => d e.val) (halfBulk ends bulk side) (halfCut ends bulk side)).comp
      (fillHalf_continuous ends d side)
  have HS : MeasurableSet {y | t < F y} := measurableSet_lt measurable_const HF.measurable
  have HL := (side_measurePreserving ends d side).measureReal_preimage HS.nullMeasurableSet
  have HR := (half_side_measurePreserving ends d side).measureReal_preimage HS.nullMeasurableSet
  have HE : (fun x => F (fun v => x (Sum.inl v))) =
      rightGramErrorNorm (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) := by
    funext x
    exact (half_error_eq_fill ends d bulk side x).symm
  have Hreal := congrArg (fun f => (graphEnsemble (halfEnds ends side) (fun e => d e.val)).real
    {x | t < f x}) HE
  have HM : tensorGaussian (LocalIndex (halfEnds ends side) (fun e => d e.val)) =
      graphEnsemble (halfEnds ends side) (fun e => d e.val) := by
    unfold graphEnsemble
    exact tensorLaw_fintype_irrel _ _ _
  have HM' := congrArg (fun μ => μ.real ((fun x v => x (Sum.inl v)) ⁻¹' {y | t < F y})) HM
  exact HL.trans (HR.symm.trans (HM'.trans Hreal))

#print axioms tensorLaw_fintype_irrel
#print axioms tensorEntry_continuous
#print axioms openAmplitude_continuous
#print axioms cutMap_continuous
#print axioms normalizedCutMap_continuous
#print axioms rightGramErrorNorm_continuous
#print axioms cutMap_congr_bulk
#print axioms rightGramErrorNorm_congr_bulk
#print axioms fillHalf_continuous
#print axioms half_error_eq_fill
#print axioms half_error_probability_eq
end
end ReflectedEntropy.CutGramLaw
