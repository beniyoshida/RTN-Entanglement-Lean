import MixedBlockConditional

/-! # Physical unequal power words after actual whole-factor conditioning -/
namespace ReflectedEntropy.PhysicalMixedConditional
noncomputable section
open Equiv Matrix MeasureTheory TensorNetworkWick TensorContractions NetworkReplicaGraph
open NetworkReplicaSewing GraphBoundarySewing ThreeBoundarySewing
open UnequalBoundary BoundaryPermutations UnequalMatrixSewing UnequalMatrixFamilySewing
open MatrixTwistConjugation GaussianBlockConditional GaussianBlockFamilyConditional
open MixedBlockConditional UnequalReplicaEnsemble ReflectedState
open UnequalReplicaMoment FlowExistence QuotientCut UnequalNetworkEnergy
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) := Classical.decEq _
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def familyTrace (ell : ℕ) (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B : Finset V)
    (x : Replica ell → (v : V) → LocalIndex ends dim v → Bool → ℝ) : ℂ :=
  alternatingTrace ell (fun d =>
    (partialTraceRight (Realignment.outer
      (groupedAmplitude ends dim active (terminalRegion active A B) (x d)))) ^ (k d + 1))

/-- Actual separate-factor physical matrix power words give the genuine graph
replica with the precise unequal sewn boundary twists. -/
theorem familyTrace_eq_graphReplica (ell : ℕ) (hell : 0 < ell) (k : Replica ell → ℕ)
    (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B : Finset V)
    (x : Replica ell → (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    familyTrace ell k ends dim active A B x =
      graphReplica ends dim active
        (fun r v i j => tensorEntry (x r.1) v.val i * star (tensorEntry (x r.1) v.val j))
        (vertexTwist A B (sewn k (gA ell)) (sewn k (gB ell)) 1) := by
  unfold familyTrace
  rw [alternatingTrace_family_eq_inverse_threeWord ell hell k _
    (fun d => outer_isHermitian _)]
  have he : (fun r : Label k => Realignment.outer
      (groupedAmplitude ends dim active (terminalRegion active A B) (x r.1))) =
      (fun r : Label k => groupedDouble ends dim active (terminalRegion active A B)
        (fun v i j => tensorEntry (x r.1) v.val i * star (tensorEntry (x r.1) v.val j))) := by
    funext r
    exact (groupedDouble_raw ends dim active _ (x r.1)).symm
  rw [he]
  have hm := grouped_threeWord_eq_matrixReplica ends dim active A B
    (fun r : Label k => fun v i j => tensorEntry (x r.1) v.val i * star (tensorEntry (x r.1) v.val j))
    (sewn k (gA ell)) (sewn k (gB ell)) 1
  simp only [inv_one] at hm
  exact hm.trans (matrixReplica_eq_graphReplica ends dim active _ _)

attribute [-instance] prodDecidableEq

/-- Actual Gaussian whole-factor conditioning and centering of the physical
power word equals the exact modeWord graph observable. -/
theorem conditional_familyTrace_eq_observable (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B W U : Finset V)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    multiCenteredAverage (bulkSet active W) (bulkSet active U)
      (familyTrace ell k ends dim active A B) (fun _ => x) =
      CenteredNetworkBlockReplica.observable ends dim active (centerMask U) (averageMask W U)
        Sigma.fst (vertexTwist A B (sewn k (gA ell)) (sewn k (gB ell)) 1) x := by
  have he := funext (fun y => familyTrace_eq_graphReplica ell hell k ends dim active A B y)
  rw [he]
  exact conditional_graphReplica_eq_observable ends dim active Sigma.fst _ W U x

/-- The physical factor-conditioned matrix word obeys the actual ensemble
upper bound, with explicit factorial prefactor and the min-cut exponent. -/
theorem conditional_physical_moment_upper {ell : ℕ} (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W U D : Finset V) (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ^weight e) :
    boundaryNormalization χ (cutCapacity ends weight W) (totalLabels k) ell *
      ((∫ x, multiCenteredAverage (bulkSet (bulkMask A B C) W) (bulkSet (bulkMask A B C) U)
        (familyTrace ell k ends dim (bulkMask A B C) A B) (fun _ => x)
        ∂tensorEnsemble (LocalIndex ends dim)) /
        ∏ e, (dim e : ℂ)^Fintype.card (Label k)).re ≤
      ((totalLabels k).factorial : ℝ)^Fintype.card V *
        χ^(-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  simp_rw [conditional_familyTrace_eq_observable ell hell]
  exact actual_ensemble_moment_upper hell k ends dim weight A B C W U D hgeo χ hχ hdim

#print axioms familyTrace_eq_graphReplica
#print axioms conditional_familyTrace_eq_observable
#print axioms conditional_physical_moment_upper
end
end ReflectedEntropy.PhysicalMixedConditional
