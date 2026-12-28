import UnequalMatrixFamilySewing
import GaussianBlockFamilyConditional
import UnequalReplicaEnsemble

/-! # Actual whole-factor Gaussian centering of physical mixed words

Raw separate-factor replica contractions are expanded into genuine finite
products of local whole-block words. Coordinate Gaussian averaging and Möbius
centering then derive the exact graph modeWord observable.
-/
namespace ReflectedEntropy.MixedBlockConditional
noncomputable section
open Equiv Matrix MeasureTheory ComplexGaussianWick TensorNetworkWick TensorContractions
open CenteredNetworkWick CenteredNetworkBlocks CenteredNetworkBlockReplica
open NetworkReplicaGraph NetworkReplicaSewing GraphBoundarySewing
open UnequalBoundary BoundaryPermutations UnequalMatrixSewing UnequalMatrixFamilySewing
open MatrixTwistConjugation GaussianBlockConditional GaussianBlockFamilyConditional
open UnequalReplicaEnsemble
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E α D : Type*} [Fintype V] [Fintype E] [Fintype α] [Fintype D]

abbrev Config (α : Type*) (dim : E → ℕ) :=
  (α → (e : E) → Fin (dim e)) × (α → (e : E) → Fin (dim e))

def terminalCoefficient (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (τ : V → Perm α) (p : Config α dim) : ℂ :=
  ∏ v : Terminal active, ∏ r,
    if graphAssignment ends dim v.val (p.2 (τ v.val r)) =
      graphAssignment ends dim v.val (p.1 r) then 1 else 0

def localBlock (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (tag : α → D) (p : Config α dim) (d : D) (v : V)
    (x : LocalIndex ends dim v → Bool → ℝ) : ℂ :=
  if active v = true then blockWord tag
    (fun r => graphAssignment ends dim v (p.1 r))
    (fun r => graphAssignment ends dim v (p.2 r)) d x else 1

def bulkSet (active : V → Bool) (U : Finset V) : Finset V :=
  U.filter (fun v => active v = true)

/-- Distinct tensor copies in distinct whole blocks are retained exactly. -/
theorem family_product_blockWord {ι : Type*} [Fintype ι]
    (tag : α → D) (a b : α → ι) (x : D → ι → Bool → ℝ) :
    (∏ d, blockWord tag a b d (x d)) =
      ∏ r, gaussianDouble (x (tag r)) (a r) (b r) := by
  rw [← Fintype.prod_fiberwise tag]
  apply Finset.prod_congr rfl
  intro d _
  unfold blockWord
  apply Finset.prod_congr (by ext; simp)
  intro r _
  rw [r.property]

theorem localBlock_integrable (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (tag : α → D) (p : Config α dim) (d : D) (v : V) :
    Integrable (localBlock ends dim active tag p d v)
      (complexGaussianEnsemble (LocalIndex ends dim v)) := by
  unfold localBlock
  by_cases h : active v = true
  · simp only [if_pos h]
    exact blockWord_integrable _ _ _ _
  · simp only [if_neg h]
    exact integrable_const _

theorem product_localBlock (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (tag : α → D) (p : Config α dim)
    (x : D → (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (∏ d, factorProduct (localBlock ends dim active tag p d) (x d)) =
      ∏ v : {v : V // active v = true}, ∏ r,
        tensorEntry (x (tag r)) v.val (graphAssignment ends dim v.val (p.1 r)) *
          star (tensorEntry (x (tag r)) v.val (graphAssignment ends dim v.val (p.2 r))) := by
  unfold factorProduct
  rw [Finset.prod_comm]
  have h : (∏ v, ∏ d, localBlock ends dim active tag p d v (x d v)) =
      ∏ v, if active v = true then ∏ d, blockWord tag
        (fun r => graphAssignment ends dim v (p.1 r))
        (fun r => graphAssignment ends dim v (p.2 r)) d (x d v) else 1 := by
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : active v = true <;> simp [localBlock, hv]
  rw [h, vertex_split]
  simp only [Finset.prod_const_one, mul_one]
  apply Finset.prod_congr (by ext; simp)
  intro v _
  exact family_product_blockWord _ _ _ _

/-- Actual raw graph replicas with separate whole-factor tensor copies are a
finite contraction of actual local whole-block Gaussian words. -/
theorem graphReplica_family_eq_contraction (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (tag : α → D) (τ : V → Perm α)
    (x : D → (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    graphReplica ends dim active
      (fun r v i j => tensorEntry (x (tag r)) v.val i * star (tensorEntry (x (tag r)) v.val j)) τ =
      ∑ p : Config α dim, terminalCoefficient ends dim active τ p *
        ∏ d, factorProduct (localBlock ends dim active tag p d) (x d) := by
  unfold graphReplica
  simp_rw [product_localBlock]
  unfold terminalCoefficient
  symm
  apply (Fintype.sum_prod_type _).trans
  apply Finset.sum_congr (by ext; simp)
  intro i _
  apply Finset.sum_congr (by ext; simp)
  intro j _
  rfl

/-- The actual local conditional means used by the operator are exactly the
whole-block Gaussian means appearing in the Wick rule. -/
theorem product_local_mode (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (tag : α → D) (p : Config α dim) (W U : Finset V) (v : V)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (∏ d, if v ∈ bulkSet active U then
        localBlock ends dim active tag p d v (x v) - localMean (localBlock ends dim active tag p d) v
      else if v ∈ bulkSet active W then localMean (localBlock ends dim active tag p d) v
      else localBlock ends dim active tag p d v (x v)) =
      if active v = true then modeWord (centerMask U v) (averageMask W U v) tag
        (fun r => graphAssignment ends dim v (p.1 r))
        (fun r => graphAssignment ends dim v (p.2 r)) (x v) else 1 := by
  classical
  by_cases ha : active v = true
  · have hm (d : D) : localMean (localBlock ends dim active tag p d) v =
        blockMean tag (fun r => graphAssignment ends dim v (p.1 r))
          (fun r => graphAssignment ends dim v (p.2 r)) d := by
      simp only [localMean, localBlock, if_pos ha, blockMean]
    simp only [bulkSet, Finset.mem_filter, ha, and_true, localBlock, if_pos ha, if_true, hm,
      modeWord, centerMask, averageMask]
    by_cases hu : v ∈ U
    · simp only [hu, if_true, if_pos rfl]
    · simp only [hu, if_false, Bool.false_eq_true, if_false, not_false_eq_true, and_true]
      by_cases hw : v ∈ W
      · simp only [hw, if_true, if_pos rfl]
      · simp only [hw, if_false, Bool.false_eq_true, if_false]
        rw [product_blockWord]
        simp only [gaussianDouble, Finset.prod_mul_distrib]
  · simp only [bulkSet, Finset.mem_filter, ha, and_false, if_false, localBlock,
      if_neg ha, Bool.false_eq_true, if_false, and_false, Finset.prod_const_one]

/-- Genuine independent factorwise Gaussian conditioning and vertex Möbius
centering derive the modeWord graph contraction, with no centering rule or
survival condition supplied as a hypothesis. -/
theorem conditional_graphReplica_eq_observable (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (tag : α → D) (τ : V → Perm α) (W U : Finset V)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    multiCenteredAverage (bulkSet active W) (bulkSet active U)
      (fun y : D → (v : V) → LocalIndex ends dim v → Bool → ℝ =>
        graphReplica ends dim active
          (fun r v i j => tensorEntry (y (tag r)) v.val i * star (tensorEntry (y (tag r)) v.val j)) τ)
      (fun _ => x) =
      observable ends dim active (centerMask U) (averageMask W U) tag τ x := by
  simp_rw [graphReplica_family_eq_contraction]
  rw [multiCenteredAverage_local_contraction _ _ _ _
    (fun p d v => localBlock_integrable ends dim active tag p d v)]
  unfold observable
  apply (Fintype.sum_prod_type _).trans
  apply Finset.sum_congr (by ext; simp)
  intro i _
  apply Finset.sum_congr (by ext; simp)
  intro j _
  symm
  rw [Finset.prod_comm]
  simp_rw [product_local_mode]
  unfold integrand terminalCoefficient
  have h := vertex_split active
    (fun v => modeWord (centerMask U v) (averageMask W U v) tag
      (fun r => graphAssignment ends dim v (i r)) (fun r => graphAssignment ends dim v (j r)) (x v))
    (fun v => ∏ r, if graphAssignment ends dim v (j (τ v r)) =
      graphAssignment ends dim v (i r) then (1 : ℂ) else 0)
  calc
    _ = (∏ v : {v : V // active v = true}, modeWord (centerMask U v.val) (averageMask W U v.val) tag
        (fun r => graphAssignment ends dim v.val (i r))
        (fun r => graphAssignment ends dim v.val (j r)) (x v.val)) *
        ∏ v : Terminal active, ∏ r, if graphAssignment ends dim v.val (j (τ v.val r)) =
          graphAssignment ends dim v.val (i r) then (1 : ℂ) else 0 := by
      apply Eq.trans ?_ h
      apply Finset.prod_congr rfl
      intro v _
      unfold CenteredNetworkBlockReplica.vertexFactor
      cases active v <;> simp only [Bool.false_eq_true, if_false, if_true]
    _ = _ := by
      rw [vertex_split]
      simp only [Finset.prod_const_one, mul_one]
      exact mul_comm _ _

#print axioms family_product_blockWord
#print axioms localBlock_integrable
#print axioms product_localBlock
#print axioms graphReplica_family_eq_contraction
#print axioms product_local_mode
#print axioms conditional_graphReplica_eq_observable
end
end ReflectedEntropy.MixedBlockConditional
