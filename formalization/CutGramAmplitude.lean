import CutGramIdentity
import CutGramBoundaryCoordinates
import CutGramFactorization
import CutGramHermitian

/-! # Actual half-amplitude finite fibers -/
namespace ReflectedEntropy.CutGramAmplitude
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramCardinality CutGramBond CutGramIdentity CutGramHermitian
  CutGramCoordinates CutGramBoundaryCoordinates
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

theorem finite_fiber_kernel_sum {I O R B : Type*}
    [Fintype I] [Fintype R] [Fintype B]
    (Φ : I × R ≃ B) (IA : B → I) (OA : B → O) (P : B → ℂ)
    (hΦ : ∀ p, IA (Φ p) = p.1) (k : I) (o : O) :
    (∑ b : B, ((if k = IA b then (1 : ℂ) else 0) *
      (if o = OA b then (1 : ℂ) else 0)) * P b) =
      ∑ r : R, (if o = OA (Φ (k, r)) then (1 : ℂ) else 0) * P (Φ (k, r)) := by
  have HE := Fintype.sum_equiv Φ
    (fun p => ((if k = p.1 then (1 : ℂ) else 0) *
      (if o = OA (Φ p) then (1 : ℂ) else 0)) * P (Φ p))
    (fun b => ((if k = IA b then (1 : ℂ) else 0) *
      (if o = OA b then (1 : ℂ) else 0)) * P b)
    (by intro p; dsimp only; rw [hΦ])
  refine HE.symm.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp only [if_true, one_mul]
  · intro i _ hi
    simp only [Ne.symm hi, if_false, zero_mul, Finset.sum_const_zero]
  · simp

variable {V E : Type*} [Fintype V] [Fintype E]

theorem cutMap_eq_fiber_sum (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) {R : Type*} [Fintype R]
    (Φ : Input cut (fun v => LocalIndex ends d v.val) × R ≃ ((e : E) → Fin (d e)))
    (hΦ : ∀ p, inputAssignment ends d bulk cut (Φ p) = p.1)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (k : Input cut (fun v => LocalIndex ends d v.val))
    (o : Output cut (fun v => LocalIndex ends d v.val)) :
    cutMap ends d bulk cut x o k =
      ∑ r : R, (if o = outputAssignment ends d bulk cut (Φ (k, r)) then (1 : ℂ) else 0) *
        ∏ v : {v // bulk v = true}, tensorEntry x v.val (graphAssignment ends d v.val (Φ (k, r))) := by
  unfold cutMap openAmplitude
  have HS : (∑ i : (e : E) → Fin (d e), boundaryKernel ends d bulk (assemble cut k o) i *
      ∏ v : {v // bulk v = true}, tensorEntry x v.val (graphAssignment ends d v.val i)) =
      ∑ i : (e : E) → Fin (d e),
        ((if k = inputAssignment ends d bulk cut i then (1 : ℂ) else 0) *
          (if o = outputAssignment ends d bulk cut i then (1 : ℂ) else 0)) *
        ∏ v : {v // bulk v = true}, tensorEntry x v.val (graphAssignment ends d v.val i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z => z *
      ∏ v : {v // bulk v = true}, tensorEntry x v.val (graphAssignment ends d v.val i))
      (boundaryKernel_assemble ends d bulk cut k o i)
  have HF := finite_fiber_kernel_sum Φ (inputAssignment ends d bulk cut)
    (outputAssignment ends d bulk cut)
    (fun i => ∏ v : {v // bulk v = true}, tensorEntry x v.val (graphAssignment ends d v.val i))
    hΦ k o
  refine HS.trans (Eq.trans ?_ (HF.trans ?_))
  · apply Finset.sum_congr (by apply Finset.ext; intro i; simp only [Finset.mem_univ])
    intro i _
    apply congrArg₂ (· * ·)
    · apply congrArg₂ (· * ·)
      · exact indicator_irrel _ _ _
      · exact indicator_irrel _ _ _
    · rfl
  · apply Finset.sum_congr (by apply Finset.ext; intro r; simp only [Finset.mem_univ])
    intro r _
    apply congrArg₂ (· * ·)
    · exact indicator_irrel _ _ _
    · rfl

/-- The genuine half cut map sums exactly its independent internal bonds;
the actual retained input is fixed by the boundary delta. -/
theorem half_cutMap_eq_internal_sum (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : HalfVertex ends side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ)
    (k : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val))
    (o : Output (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) :
    cutMap (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
      (halfCut ends bulk side) x o k =
      ∑ r : (e : InternalHalfEdge ends side) → Fin (d e.val.val),
        (if o = outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
          (halfCut ends bulk side) ((halfBondEquiv ends d bulk side).symm (k, r))
          then (1 : ℂ) else 0) *
        ∏ v : {v // halfBulk ends bulk side v = true},
          tensorEntry x v.val (graphAssignment (halfEnds ends side) (fun e => d e.val) v.val
            ((halfBondEquiv ends d bulk side).symm (k, r))) := by
  have H := cutMap_eq_fiber_sum (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) (halfBondEquiv ends d bulk side).symm
    (halfBondEquiv_symm_input ends d bulk side) x k o
  refine H.trans ?_
  apply Finset.sum_congr (by apply Finset.ext; intro r; simp only [Finset.mem_univ])
  intro r _
  apply congrArg₂ (· * ·)
  · exact indicator_irrel _ _ _
  · apply Finset.prod_congr (by apply Finset.ext; intro v; simp only [Finset.mem_univ])
    intro v _
    rfl

#print axioms finite_fiber_kernel_sum
#print axioms cutMap_eq_fiber_sum
#print axioms half_cutMap_eq_internal_sum
end
end ReflectedEntropy.CutGramAmplitude

