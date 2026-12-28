import NetworkBoundaryReindex
import CenteredNetworkNormalization

/-! # Actual boundary dimensions and positivity

Boundary dimensions count every terminal tensor leg, including both ends of
a self-loop. No incidence simplification is assumed, so edges between
terminals and self-loops retain their correct multiplicities.
-/
namespace ReflectedEntropy.NetworkReplicaDimensions
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  CenteredNetworkPhysicalRank CenteredNetworkNormalization
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Twice the sum over all actual tensor legs at A terminals. A self-loop
has two distinct endpoint legs and is therefore counted twice. -/
def boundaryDimensionPower (ends : E → V × V) (w : E → ℝ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region) : ℝ :=
  2 * ∑ t : {t : Terminal bulk // region t = .A}, ∑ h : EndpointLeg ends t.val.val, w h.val.1

/-- Actual A×A density dimension is exactly its physical bond power. -/
theorem boundary_card_flat (ends : E → V × V) (d : E → ℕ) (w : E → ℝ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (Fintype.card (ARow ends d bulk region) : ℝ) =
      χ ^ boundaryDimensionPower ends w bulk region := by
  simp only [ARow, AIndex, LocalIndex, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  push_cast
  simp_rw [hd, ← Real.rpow_sum_of_pos hχ]
  rw [← Real.rpow_add hχ]
  unfold boundaryDimensionPower
  congr 1
  ring

theorem boundaryDimensionPower_nonneg (ends : E → V × V) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    0 ≤ boundaryDimensionPower ends w bulk region := by
  unfold boundaryDimensionPower
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun h _ => hw h.val.1))

/-- Positive physical power dimensions give positive actual bond cardinalities. -/
theorem bond_pos_of_flat (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) : ∀ e, 0 < d e := by
  intro e
  have H : (0 : ℝ) < d e := by rw [hd]; exact Real.rpow_pos_of_pos hχ _
  exact_mod_cast H

/-- Every actual terminal/local index is nonempty when the physical bonds
are positive, even in the presence of self-loops or parallel edges. -/
theorem localIndex_nonempty_of_flat (ends : E → V × V) (d : E → ℕ) (w : E → ℝ)
    (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) (v : V) :
    Nonempty (LocalIndex ends d v) :=
  ⟨fun h => ⟨0, bond_pos_of_flat d w χ hχ hd h.val.1⟩⟩

/-- The cut-cardinality power also directly supplies the nonempty cut
space required by the purification theorem. -/
theorem cutSpace_nonempty_of_flat {K : Type*} [Fintype K] (χ C₀ : ℝ) (hχ : 0 < χ)
    (hcard : (Fintype.card K : ℝ) = χ ^ C₀) : Nonempty K := by
  apply Fintype.card_pos_iff.mp
  have H : (0 : ℝ) < Fintype.card K := by rw [hcard]; exact Real.rpow_pos_of_pos hχ _
  exact_mod_cast H

#print axioms boundary_card_flat
#print axioms boundaryDimensionPower_nonneg
#print axioms bond_pos_of_flat
#print axioms localIndex_nonempty_of_flat
#print axioms cutSpace_nonempty_of_flat
end
end ReflectedEntropy.NetworkReplicaDimensions
