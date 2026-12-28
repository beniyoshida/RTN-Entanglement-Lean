import CutGramAmplitudeCoordinates
import CutGramComplement

/-! # The actual full amplitude is the contraction of its two cut maps -/
namespace ReflectedEntropy.CutGramPairAmplitude
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramCardinality CutGramBond CutGramIdentity CutGramHermitian
  CutGramCoordinates CutGramBoundaryCoordinates CutGramFactorization ThreeBoundarySewing
  CutGramComplement CutGramAmplitudeCoordinates
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem complement_A_iff (ends : E → V × V) (side : V → Bool) (e : E) :
    edgeRegion ends (complement side) e = .A ↔ edgeRegion ends side e = .B := by
  cases ht : side (ends e).1 <;> cases hh : side (ends e).2 <;>
    simp [edgeRegion, complement, ht, hh]

theorem complement_B_iff (ends : E → V × V) (side : V → Bool) (e : E) :
    edgeRegion ends (complement side) e = .B ↔ edgeRegion ends side e = .A := by
  cases ht : side (ends e).1 <;> cases hh : side (ends e).2 <;>
    simp [edgeRegion, complement, ht, hh]

theorem complement_C_iff (ends : E → V × V) (side : V → Bool) (e : E) :
    edgeRegion ends (complement side) e = .C ↔ edgeRegion ends side e = .C := by
  cases ht : side (ends e).1 <;> cases hh : side (ends e).2 <;>
    simp [edgeRegion, complement, ht, hh]

def rightIndexEquiv (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    BIndex (edgeRegion ends side) (fun e => Fin (d e)) ≃
      AIndex (edgeRegion ends (complement side)) (fun e => Fin (d e)) where
  toFun r e := r ⟨e.val, (complement_A_iff ends side e.val).mp e.property⟩
  invFun l e := l ⟨e.val, (complement_A_iff ends side e.val).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def crossComplementEquiv (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    CIndex (edgeRegion ends side) (fun e => Fin (d e)) ≃
      CIndex (edgeRegion ends (complement side)) (fun e => Fin (d e)) where
  toFun c e := c ⟨e.val, (complement_C_iff ends side e.val).mp e.property⟩
  invFun c e := c ⟨e.val, (complement_C_iff ends side e.val).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rightVertexEquiv (side : V → Bool) :
    {v : V // side v = false} ≃ SideVertex (complement side) where
  toFun v := ⟨v.val, by simp only [complement, v.property, Bool.not_false]⟩
  invFun v := ⟨v.val, by
    have H := v.property
    cases hv : side v.val <;> simp [complement, hv] at H ⊢⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rightLocal_eq_complement (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (v : {v : V // side v = false})
    (r : BIndex (edgeRegion ends side) (fun e => Fin (d e)))
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) :
    leftLocal ends d (complement side) (rightVertexEquiv side v)
      (rightIndexEquiv ends d side r) (crossComplementEquiv ends d side c) =
      rightLocal ends d side v r c := by
  funext h
  unfold leftLocal
  split <;> rename_i he
  · have ho := (complement_A_iff ends side h.val.1).mp he
    unfold rightLocal
    split <;> rename_i ho' <;> first | rfl | cases ho.symm.trans ho'
  · exact False.elim (right_leg_not_A ends side v h ((complement_B_iff ends side h.val.1).mp he))
  · have ho := (complement_C_iff ends side h.val.1).mp he
    unfold rightLocal
    split <;> rename_i ho' <;> first | rfl | cases ho.symm.trans ho'

theorem rightAmplitude_eq_leftComplement (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b : Boundary ends d bulk)
    (c : CIndex (edgeRegion ends side) (fun e => Fin (d e))) :
    rightAmplitude ends d bulk side x b c = leftAmplitude ends d bulk (complement side) x b
      (crossComplementEquiv ends d side c) := by
  unfold rightAmplitude leftAmplitude
  apply Fintype.sum_equiv (rightIndexEquiv ends d side)
  intro r
  apply Fintype.prod_equiv (rightVertexEquiv side)
  intro v
  exact congrArg (vertexFactor ends d bulk x b v.val)
    (rightLocal_eq_complement ends d side v r c).symm

/-- Both factors are actual Gaussian half-network cut maps on their genuine
input/output boundary types. -/
theorem openAmplitude_eq_half_cutMap_pair (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b : Boundary ends d bulk) :
    openAmplitude ends d bulk x b =
      ∑ c : CIndex (edgeRegion ends side) (fun e => Fin (d e)),
        cutMap (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
          (halfCut ends bulk side) (halfTensors ends d side x)
          ((outputEquiv ends d bulk side).symm (fun v => b v.val))
          ((cutIndexEquiv ends d bulk side).symm c) *
        cutMap (halfEnds ends (complement side)) (fun e => d e.val)
          (halfBulk ends bulk (complement side)) (halfCut ends bulk (complement side))
          (halfTensors ends d (complement side) x)
          ((outputEquiv ends d bulk (complement side)).symm (fun v => b v.val))
          ((cutIndexEquiv ends d bulk (complement side)).symm (crossComplementEquiv ends d side c)) := by
  refine (openAmplitude_cut_factorization ends d bulk side x b).trans ?_
  apply Finset.sum_congr (by apply Finset.ext; intro c; simp only [Finset.mem_univ])
  intro c _
  apply congrArg₂ (· * ·)
  · have H := half_cutMap_eq_leftAmplitude ends d bulk side x b ((cutIndexEquiv ends d bulk side).symm c)
    exact ((congrArg (leftAmplitude ends d bulk side x b)
      ((cutIndexEquiv ends d bulk side).apply_symm_apply c)).symm.trans H.symm)
  · refine (rightAmplitude_eq_leftComplement ends d bulk side x b c).trans ?_
    have H := half_cutMap_eq_leftAmplitude ends d bulk (complement side) x b
      ((cutIndexEquiv ends d bulk (complement side)).symm (crossComplementEquiv ends d side c))
    exact ((congrArg (leftAmplitude ends d bulk (complement side) x b)
      ((cutIndexEquiv ends d bulk (complement side)).apply_symm_apply _)).symm.trans H.symm)

#print axioms complement_A_iff
#print axioms complement_B_iff
#print axioms complement_C_iff
#print axioms rightIndexEquiv
#print axioms crossComplementEquiv
#print axioms rightVertexEquiv
#print axioms rightLocal_eq_complement
#print axioms rightAmplitude_eq_leftComplement
#print axioms openAmplitude_eq_half_cutMap_pair
end
end ReflectedEntropy.CutGramPairAmplitude
