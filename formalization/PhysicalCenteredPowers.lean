import PhysicalMixedConditional
import MatrixBlockConditional
import NetworkReplicaRawPolynomial
import NetworkReplicaHermitian

/-! # Actual entrywise centered network powers and their mixed moment bound -/
namespace ReflectedEntropy.PhysicalCenteredPowers
noncomputable section
open Equiv Matrix MeasureTheory GaussianStein NetworkPolynomial NetworkPolynomialWitness
open TensorContractions TensorNetworkWick NetworkReplicaGraph NetworkReplicaDualMatrix
open NetworkReplicaDualSewing NetworkReplicaPhysicalCorrelation NetworkReplicaRawPolynomial
open NetworkBoundaryReindex ThreeBoundarySewing GraphBoundarySewing ReflectedState
open UnequalBoundary BoundaryPermutations UnequalMatrixSewing MatrixTwistConjugation
open GaussianBlockConditional GaussianBlockFamilyConditional MatrixBlockConditional
open MixedBlockConditional PhysicalMixedConditional UnequalReplicaEnsemble UnequalReplicaMoment
open FlowExistence QuotientCut UnequalNetworkEnergy
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem matrixPower_congr_fintype {I : Type*}
    (fi gi : Fintype I) (di ei : DecidableEq I) (M N : Matrix I I ℂ) (k : ℕ)
    (h : M = N) :
    (letI := fi; letI := di; M ^ k) = (letI := gi; letI := ei; N ^ k) := by
  cases Subsingleton.elim fi gi
  cases Subsingleton.elim di ei
  exact congrArg (fun P : Matrix I I ℂ => P ^ k) h

theorem partialTraceRight_congr_fintype {A' B' : Type*}
    (fb gb : Fintype B')
    (M N : Matrix (A' × B') (A' × B') ℂ) (h : M = N) :
    @partialTraceRight A' B' fb M = @partialTraceRight A' B' gb N := by
  cases Subsingleton.elim fb gb
  exact congrArg partialTraceRight h


theorem alternatingTrace_congr_fintype {A' B' : Type*}
    (fa ga : Fintype A') (fb gb : Fintype B') (ell : ℕ)
    (Y Z : BoundaryPermutations.Replica ell → Matrix (A' × B') (A' × B') ℂ)
    (h : Y = Z) :
    @alternatingTrace A' B' fa fb ell Y = @alternatingTrace A' B' ga gb ell Z := by
  cases Subsingleton.elim fa ga
  cases Subsingleton.elim fb gb
  exact congrArg (alternatingTrace ell) h


/-- Actual polynomial entries of the unnormalized grouped network Gram. -/
def rawGramPolynomial (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B : Finset V) :=
  (rawMatrixPolynomial ends dim active (retainRegion (terminalRegion active A B))).submatrix
    (retainedEquiv (terminalRegion active A B) (fun t => LocalIndex ends dim t.val))
    (retainedEquiv (terminalRegion active A B) (fun t => LocalIndex ends dim t.val))

theorem eval_rawGramPolynomial (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B : Finset V) (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (rawGramPolynomial ends dim active A B).map (fun p => evalReal p (flattenTensor x)) =
      rawPhysical ends dim active (terminalRegion active A B) x := by
  rw [rawPhysical_eq_submatrix]
  ext a b
  exact eval_rawMatrixPolynomial ends dim active _ x _ _

theorem rawPhysical_eq_outer_partialTrace (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B : Finset V)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    rawPhysical ends dim active (terminalRegion active A B) x =
      partialTraceRight (Realignment.outer
        (groupedAmplitude ends dim active (terminalRegion active A B) x)) := by
  unfold rawPhysical
  rw [← groupedDouble_raw]
  rfl

theorem rawPhysical_isHermitian (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (A B : Finset V) (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (rawPhysical ends dim active (terminalRegion active A B) x).IsHermitian := by
  rw [rawPhysical_eq_outer_partialTrace]
  exact partialTraceRight_isHermitian _ (outer_isHermitian _)

section FixedNetwork
variable (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B W U : Finset V)
local instance (priority := 3000) rowDecidableEq : DecidableEq
    (AIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val) ×
      BIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val)) := Classical.decEq _

/-- The actual whole-power conditional Hoeffding component. It centers only
bulk vertices and leaves Gaussian tensors outside W random. -/
def centeredRawPower (k : ℕ) (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :=
  centeredMatrix (bulkSet active W) (bulkSet active U)
    (fun y => rawPhysical ends dim active (terminalRegion active A B) y ^ (k + 1)) x

theorem centeredRawPower_isHermitian (k : ℕ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (centeredRawPower ends dim active A B W U k x).IsHermitian :=
  centeredMatrix_isHermitian _ _ _ (fun y => (rawPhysical_isHermitian ends dim active A B y).pow _) x

/-- The mixed word of actual entrywise centered powers is exactly the
genuine whole-block modeWord graph observable. -/
theorem mixed_centered_trace_eq_observable (ell : ℕ) (hell : 0 < ell) (k : Replica ell → ℕ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    alternatingTrace ell (fun d => centeredRawPower ends dim active A B W U (k d) x) =
      CenteredNetworkBlockReplica.observable ends dim active (centerMask U) (averageMask W U)
        Sigma.fst (vertexTwist A B (sewn k (gA ell)) (sewn k (gB ell)) 1) x := by
  have hev (d : Replica ell) (y : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
      ((rawGramPolynomial ends dim active A B) ^ (k d + 1)).map
        (fun p => evalReal p (flattenTensor y)) =
        rawPhysical ends dim active (terminalRegion active A B) y ^ (k d + 1) := by
    rw [eval_matrix_power, eval_rawGramPolynomial]
  have hc := conditional_alternatingTrace_polynomial ell hell
    (bulkSet active W) (bulkSet active U)
    (fun d => rawGramPolynomial ends dim active A B ^ (k d + 1))
    (fun d y => by rw [hev]; exact (rawPhysical_isHermitian ends dim active A B y).pow _) x
  have he : (fun y : Replica ell → (v : V) → LocalIndex ends dim v → Bool → ℝ =>
      alternatingTrace ell (fun d =>
        ((rawGramPolynomial ends dim active A B) ^ (k d + 1)).map
          (fun p => evalReal p (flattenTensor (y d))))) =
      familyTrace ell k ends dim active A B := by
    funext y
    unfold familyTrace
    apply alternatingTrace_congr_fintype
    funext d
    rw [hev]
    apply matrixPower_congr_fintype
    exact (rawPhysical_eq_outer_partialTrace ends dim active A B (y d)).trans
      (partialTraceRight_congr_fintype _ _ _ _ rfl)
  have hr : (fun d => centeredMatrix (bulkSet active W) (bulkSet active U)
      (fun y => ((rawGramPolynomial ends dim active A B) ^ (k d + 1)).map
        (fun p => evalReal p (flattenTensor y))) x) =
      (fun d => centeredRawPower ends dim active A B W U (k d) x) := by
    funext d
    unfold centeredRawPower
    apply congrArg (fun M => centeredMatrix (bulkSet active W) (bulkSet active U) M x)
    funext y
    exact hev d y
  have hl := congrArg (fun F => multiCenteredAverage (bulkSet active W) (bulkSet active U)
      F (fun _ : Replica ell => x)) he
  have ht := congrArg (alternatingTrace ell) hr
  exact ht.symm.trans (hc.symm.trans (hl.trans
    (conditional_familyTrace_eq_observable ell hell k ends dim active A B W U x)))
end FixedNetwork

/-- Actual mixed centered physical matrix words obey the genuine Wick-summed
cut bound. There is no modeWord or matrix/graph identity hypothesis. -/
theorem mixed_centered_moment_upper {ell : ℕ} (hell : 0 < ell) (k : Replica ell → ℕ)
    (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ) (A B C W U D : Finset V)
    (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ^weight e) :
    boundaryNormalization χ (cutCapacity ends weight W) (totalLabels k) ell *
      ((∫ x, alternatingTrace ell
        (fun d => centeredRawPower ends dim (bulkMask A B C) A B W U (k d) x)
        ∂tensorEnsemble (LocalIndex ends dim)) /
        ∏ e, (dim e : ℂ)^Fintype.card (Label k)).re ≤
      ((totalLabels k).factorial : ℝ)^Fintype.card V *
        χ^(-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  simp_rw [mixed_centered_trace_eq_observable ends dim (bulkMask A B C) A B W U ell hell]
  exact actual_ensemble_moment_upper hell k ends dim weight A B C W U D hgeo χ hχ hdim

#print axioms matrixPower_congr_fintype
#print axioms partialTraceRight_congr_fintype
#print axioms alternatingTrace_congr_fintype
#print axioms eval_rawGramPolynomial
#print axioms rawPhysical_eq_outer_partialTrace
#print axioms rawPhysical_isHermitian
#print axioms centeredRawPower_isHermitian
#print axioms mixed_centered_trace_eq_observable
#print axioms mixed_centered_moment_upper
end
end ReflectedEntropy.PhysicalCenteredPowers
