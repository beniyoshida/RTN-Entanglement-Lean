import CutGramCutGraph
import NetworkPolynomial

/-! # Original and half-graph tensor coordinates

Every retained vertex keeps its actual endpoint legs, including parallel
edges and both legs of self-loops. Cutting the opposite endpoint changes
neither the local tensor coordinate space nor its independent Gaussian law.
-/
namespace ReflectedEntropy.CutGramCoordinates
noncomputable section
open Equiv TensorContractions CutGramCutGraph NetworkPolynomial
open MeasureTheory GaussianMoments TensorNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

variable {V E : Type*} [Fintype V] [Fintype E]

theorem halfTail_eq_inl_iff (ends : E → V × V) (side : V → Bool)
    (e : HalfEdge ends side) (v : SideVertex side) :
    halfTail ends side e = Sum.inl v ↔ (ends e.val).1 = v.val := by
  unfold halfTail
  split_ifs with h
  · constructor
    · intro H
      exact congrArg Subtype.val (Sum.inl.inj H)
    · intro H
      congr 1
      exact Subtype.ext H
  · constructor
    · intro H
      cases H
    · intro H
      exact False.elim (h (H.symm ▸ v.property))

theorem halfHead_eq_inl_iff (ends : E → V × V) (side : V → Bool)
    (e : HalfEdge ends side) (v : SideVertex side) :
    halfHead ends side e = Sum.inl v ↔ (ends e.val).2 = v.val := by
  unfold halfHead
  split_ifs with h
  · constructor
    · intro H
      exact congrArg Subtype.val (Sum.inl.inj H)
    · intro H
      congr 1
      exact Subtype.ext H
  · constructor
    · intro H
      cases H
    · intro H
      exact False.elim (h (H.symm ▸ v.property))

theorem half_endpoint_iff (ends : E → V × V) (side : V → Bool)
    (e : HalfEdge ends side) (v : SideVertex side) (b : Bool) :
    (match b with | true => (halfEnds ends side e).2 | false => (halfEnds ends side e).1) =
        Sum.inl v ↔
      (match b with | true => (ends e.val).2 | false => (ends e.val).1) = v.val := by
  cases b
  · exact halfTail_eq_inl_iff ends side e v
  · exact halfHead_eq_inl_iff ends side e v

def halfLegEquiv (ends : E → V × V) (side : V → Bool) (v : SideVertex side) :
    EndpointLeg (halfEnds ends side) (Sum.inl v) ≃ EndpointLeg ends v.val where
  toFun h := ⟨(h.val.1.val, h.val.2),
    (half_endpoint_iff ends side h.val.1 v h.val.2).mp h.property⟩
  invFun h :=
    let he : side (ends h.val.1).1 = true ∨ side (ends h.val.1).2 = true := by
      cases hb : h.val.2
      · left
        have hv : (ends h.val.1).1 = v.val := by simpa only [hb] using h.property
        rw [hv]
        exact v.property
      · right
        have hv : (ends h.val.1).2 = v.val := by simpa only [hb] using h.property
        rw [hv]
        exact v.property
    ⟨(⟨h.val.1, he⟩, h.val.2),
      (half_endpoint_iff ends side ⟨h.val.1, he⟩ v h.val.2).mpr h.property⟩
  left_inv h := by rfl
  right_inv h := by rfl

/-- The local dependent bond-index types are equivalent without changing
any bond dimension. -/
def halfLocalEquiv (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (v : SideVertex side) :
    LocalIndex (halfEnds ends side) (fun e => d e.val) (Sum.inl v) ≃ LocalIndex ends d v.val where
  toFun i h := i ((halfLegEquiv ends side v).symm h)
  invFun i h := i ((halfLegEquiv ends side v) h)
  left_inv i := by rfl
  right_inv i := by rfl

#print axioms halfTail_eq_inl_iff
#print axioms halfHead_eq_inl_iff
#print axioms half_endpoint_iff
#print axioms halfLegEquiv
#print axioms halfLocalEquiv
end
end ReflectedEntropy.CutGramCoordinates
