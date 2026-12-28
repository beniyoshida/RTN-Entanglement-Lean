import CutGramCoordinates
import GaussianHaarTensor

/-! # Actual independent Gaussian law of the transported half tensors -/
namespace ReflectedEntropy.CutGramGaussianCoordinates
noncomputable section
open MeasureTheory Equiv TensorContractions CutGramCutGraph CutGramCoordinates
open GaussianMoments ComplexGaussianWick GaussianHaarTensor TensorNetworkWick
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

section Restriction
variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, MeasurableSpace (J v)]

theorem pi_restriction_measurePreserving (μ : (v : V) → Measure (J v))
    [∀ v, IsProbabilityMeasure (μ v)] (p : V → Prop) [DecidablePred p] :
    MeasurePreserving (fun x (v : {v : V // p v}) => x v.val)
      (Measure.pi μ) (Measure.pi (fun v : {v : V // p v} => μ v.val)) := by
  let ν := Measure.pi (fun v : {v : V // ¬p v} => μ v.val)
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi (fun v : {v : V // p v} => μ v.val)).prod ν)
      (Measure.pi (fun v : {v : V // p v} => μ v.val)) := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact hfst.comp (measurePreserving_piEquivPiSubtypeProd μ p)
end Restriction

variable {V E : Type*} [Fintype V] [Fintype E]

def sideCoordinates (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (v : SideVertex side)
    (j : LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v)) (b : Bool) : ℝ :=
  x v.val (halfLocalEquiv ends d side v j) b

theorem local_reindex_measurePreserving (ends : E → V × V) (d : E → ℕ)
    (side : V → Bool) (v : SideVertex side) :
    MeasurePreserving
      (fun (x : LocalIndex ends d v.val → Bool → ℝ) j => x (halfLocalEquiv ends d side v j))
      (complexGaussianEnsemble (LocalIndex ends d v.val))
      (complexGaussianEnsemble
        (LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v))) := by
  have H := measurePreserving_piCongrLeft
    (fun _ : LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v) => productGaussian Bool)
    (halfLocalEquiv ends d side v).symm
  exact H

/-- Original independent vertex tensors restrict and reindex to independent
half-graph tensors with their genuine Gaussian product law. -/
theorem side_measurePreserving (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    MeasurePreserving (sideCoordinates ends d side)
      (tensorGaussian (LocalIndex ends d))
      (Measure.pi (fun v : SideVertex side => complexGaussianEnsemble
        (LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v)))) := by
  have H := pi_restriction_measurePreserving
    (J := fun v : V => LocalIndex ends d v → Bool → ℝ)
    (fun v : V => complexGaussianEnsemble (LocalIndex ends d v)) (fun v => side v = true)
  have Hlocal := measurePreserving_pi
    (α := fun v : SideVertex side => LocalIndex ends d v.val → Bool → ℝ)
    (β := fun v : SideVertex side =>
      LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v) → Bool → ℝ)
    (fun v : SideVertex side => complexGaussianEnsemble (LocalIndex ends d v.val))
    (fun v : SideVertex side => complexGaussianEnsemble
      (LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v)))
    (fun v => local_reindex_measurePreserving ends d side v)
  change MeasurePreserving
    ((fun (y : (v : SideVertex side) → LocalIndex ends d v.val → Bool → ℝ)
      (v : SideVertex side) j => y v (halfLocalEquiv ends d side v j)) ∘
      (fun (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
        (v : SideVertex side) => x v.val)) _ _
  exact MeasurePreserving.comp Hlocal H

theorem half_side_measurePreserving (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    MeasurePreserving (fun x (v : SideVertex side) => x (Sum.inl v))
      (tensorGaussian (LocalIndex (halfEnds ends side) (fun e => d e.val)))
      (Measure.pi (fun v : SideVertex side => complexGaussianEnsemble
        (LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v)))) := by
  let μ := fun v : HalfVertex ends side =>
    complexGaussianEnsemble (LocalIndex (halfEnds ends side) (fun e => d e.val) v)
  have H := measurePreserving_sumPiEquivProdPi μ
  have Hfst : MeasurePreserving Prod.fst
      ((Measure.pi (fun v : SideVertex side => μ (Sum.inl v))).prod
        (Measure.pi (fun e : CrossEdge ends side => μ (Sum.inr e))))
      (Measure.pi (fun v : SideVertex side => μ (Sum.inl v))) := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact Hfst.comp H

#print axioms pi_restriction_measurePreserving
#print axioms local_reindex_measurePreserving
#print axioms side_measurePreserving
#print axioms half_side_measurePreserving
end
end ReflectedEntropy.CutGramGaussianCoordinates
