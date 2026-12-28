import NetworkReplicaDualSewing

/-! # Actual inactive-identity amputation in a centered network

An inactive local identity is a product of independent identity deltas on its
incident tensor legs. Multiplying and reindexing over actual graph endpoints
removes the inactive vertex and leaves one ket/bra delta on each incident edge.
-/
namespace ReflectedEntropy.CenteredNetworkAmputation
noncomputable section
open Equiv TensorContractions CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- An actual local identity matrix splits into the identities on each
individual incident tensor leg, including both legs of self-loops. -/
theorem local_identity_eq_leg_product (ends : E → V × V) (d : E → ℕ) (v : V)
    (i j : (e : E) → Fin (d e)) :
    delta (graphAssignment ends d v i) (graphAssignment ends d v j) =
      ∏ h : EndpointLeg ends v, delta (i h.val.1) (j h.val.1) := by
  unfold delta graphAssignment
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one]
  have HE : (fun h : EndpointLeg ends v => j h.val.1) =
      (fun h : EndpointLeg ends v => i h.val.1) ↔
      ∀ h : EndpointLeg ends v, j h.val.1 = i h.val.1 := funext_iff
  simp only [HE]

/-- The endpoint map retains the two distinct legs of every graph edge. -/
def endpointVertex (ends : E → V × V) (h : E × Bool) : V :=
  match h.2 with | true => (ends h.1).2 | false => (ends h.1).1

/-- Reindexing actual inactive identity factors by edge endpoints. -/
theorem inactive_identity_eq_endpoint_product (ends : E → V × V) (d : E → ℕ)
    (region : V → Bool) (i j : (e : E) → Fin (d e)) :
    (∏ v, if region v = true then (1 : ℂ) else
      delta (graphAssignment ends d v i) (graphAssignment ends d v j)) =
      ∏ h : E × Bool, if region (endpointVertex ends h) = true then (1 : ℂ)
        else delta (i h.1) (j h.1) := by
  classical
  have H := Fintype.prod_fiberwise (endpointVertex ends)
    (fun h : E × Bool => if region (endpointVertex ends h) = true then (1 : ℂ)
      else delta (i h.1) (j h.1))
  refine Eq.trans ?_ H
  apply Finset.prod_congr rfl
  intro v _
  by_cases hr : region v = true
  · rw [if_pos hr]
    symm
    apply Finset.prod_eq_one
    intro h _
    rw [h.property, if_pos hr]
  · rw [if_neg hr, local_identity_eq_leg_product]
    apply Finset.prod_congr (by ext; simp [EndpointLeg, endpointVertex])
    intro h _
    rw [show endpointVertex ends h.val = v from h.property, if_neg hr]

/-- Genuine inactive-vertex amputation: every edge touching an inactive
vertex receives exactly one ket/bra identity delta. There are no couplings
between distinct edges left at that inactive vertex. -/
theorem inactive_identity_eq_edge_product (ends : E → V × V) (d : E → ℕ)
    (region : V → Bool) (i j : (e : E) → Fin (d e)) :
    (∏ v, if region v = true then (1 : ℂ) else
      delta (graphAssignment ends d v i) (graphAssignment ends d v j)) =
      ∏ e, if region (ends e).1 = true ∧ region (ends e).2 = true then (1 : ℂ)
        else delta (i e) (j e) := by
  rw [inactive_identity_eq_endpoint_product, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro e _
  rw [Fintype.prod_bool]
  unfold endpointVertex
  cases h₁ : region (ends e).1 <;> cases h₂ : region (ends e).2 <;>
    by_cases he : j e = i e <;> simp [h₁, h₂, delta, he]

#print axioms local_identity_eq_leg_product
#print axioms inactive_identity_eq_endpoint_product
#print axioms inactive_identity_eq_edge_product
end
end ReflectedEntropy.CenteredNetworkAmputation
