import WedgeFlatness
/-! # Joining two copies of the open network along the same cut indices -/
namespace ReflectedEntropy.WedgeRank
noncomputable section
open Equiv Matrix TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramComplement CutGramBoundaryCoordinates CutGramFlatness
  CutGramHermitian CutGramEffectiveNetwork CutGramPhysicalEffective CutGramAmplitudeCoordinates
  CutGramGroupedEffective CutGramFactorization NetworkBoundaryReindex ThreeBoundarySewing
  GraphBoundarySewing NetworkReplicaPhysicalCorrelation CenteredNetworkPhysicalRank
  CenteredNetworkGraphRank CenteredNetworkWick NetworkPolynomial WedgeFlatness
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

variable (ends : E → V × V) (d : E → ℕ) (bulk U side : V → Bool)
    (region : Terminal bulk → Triway.Region)
local notation "rE" => CutGramFactorization.edgeRegion ends U
local notation "J" => fun e => Fin (d e)
local notation "T" => fun t => LocalIndex ends d (Subtype.val t)

def localAmplitude (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b : Boundary ends d bulk)
    (q : (e : E) → Fin (d e)) : ℂ :=
  ∏ v : {v : V // U v = true}, vertexFactor ends d bulk x b v.val
    (graphAssignment ends d v.val q)

theorem local_sum (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : Boundary ends d bulk) (r : BIndex rE J) (c : CIndex rE J) :
    ∑ l : AIndex rE J, localAmplitude ends d bulk U x b (assembleABC rE ((l,r),c)) =
      leftAmplitude ends d bulk U x b c := by
  simp only [localAmplitude, leftAmplitude, leftLocal_assemble]

theorem outside_delta (l l' : AIndex rE J) (r r' : BIndex rE J) (c c' : CIndex rE J) :
    (∏ e, edgeWeight ends d U e (assembleABC rE ((l,r),c) e,
      assembleABC rE ((l',r'),c') e)) = if r'=r ∧ c'=c then 1 else 0 := by
  classical
  have aux (e : E) (h : rE e ≠ .A) :
      edgeWeight ends d U e (assembleABC rE ((l,r),c) e, assembleABC rE ((l',r'),c') e)
        = if assembleABC rE ((l',r'),c') e = assembleABC rE ((l,r),c) e then 1 else 0 := by
    simp only [edgeWeight, ← edgeRegion_A_iff, if_neg h, delta]
  split_ifs with he
  · obtain ⟨rfl,rfl⟩ := he
    apply Finset.prod_eq_one
    intro e _
    by_cases h : rE e = .A
    · simp [edgeWeight, (edgeRegion_A_iff ends U e).mp h]
    rw [aux e h]
    unfold assembleABC
    split <;> simp_all
  · by_cases hr : r'=r
    · obtain ⟨e,he'⟩ := Function.ne_iff.mp (show c' ≠ c from fun hh => he ⟨hr,hh⟩)
      apply Finset.prod_eq_zero (Finset.mem_univ e.val)
      rw [aux e.val (by rw [e.property];decide)]
      apply if_neg
      unfold assembleABC
      split <;> rename_i h <;> first | exact he' | cases h.symm.trans e.property
    · obtain ⟨e,he'⟩ := Function.ne_iff.mp hr
      apply Finset.prod_eq_zero (Finset.mem_univ e.val)
      rw [aux e.val (by rw [e.property];decide)]
      apply if_neg
      unfold assembleABC
      split <;> rename_i h <;> first | exact he' | cases h.symm.trans e.property

theorem contract_bra (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : Boundary ends d bulk) (l : AIndex rE J) (r : BIndex rE J) (c : CIndex rE J) :
    (∑ q' : (e : E) → Fin (d e), star (localAmplitude ends d bulk U x b q') *
      ∏ e, edgeWeight ends d U e (assembleABC rE ((l,r),c) e, q' e)) =
      star (leftAmplitude ends d bulk U x b c) := by
  classical
  rw [← Equiv.sum_comp (boundaryEquiv rE J), Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [boundaryEquiv, Equiv.coe_fn_mk, outside_delta, mul_ite, mul_one, mul_zero,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [← local_sum ends d bulk U x b r c, star_sum]

theorem contract_pair (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (a b : Boundary ends d bulk) :
    (∑ q : (e : E) → EdgePair d e,
      localAmplitude ends d bulk U x a (fun e => (q e).1) *
      star (localAmplitude ends d bulk U x b (fun e => (q e).2)) *
      ∏ e, edgeWeight ends d U e (q e)) =
      (Fintype.card (BIndex rE J) : ℂ) *
        ∑ c, leftAmplitude ends d bulk U x a c * star (leftAmplitude ends d bulk U x b c) := by
  rw [← Equiv.sum_comp (pairedAssignmentEquiv d), Fintype.sum_prod_type]
  simp only [pairedAssignmentEquiv, Equiv.coe_fn_mk, mul_assoc, ← Finset.mul_sum]
  rw [← Equiv.sum_comp (boundaryEquiv rE J), Fintype.sum_prod_type]
  simp only [boundaryEquiv, Equiv.coe_fn_mk, contract_bra]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  apply Eq.trans _ (Finset.mul_sum _ _ _).symm
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, local_sum, Finset.sum_const, Finset.card_univ,nsmul_eq_mul, mul_assoc]

#print axioms local_sum
#print axioms outside_delta
#print axioms contract_bra
#print axioms contract_pair
end
end ReflectedEntropy.WedgeRank
