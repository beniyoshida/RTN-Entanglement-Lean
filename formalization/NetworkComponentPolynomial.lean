import NetworkReplicaDualMatrix
import NetworkPolynomialWitness

/-! # Actual centered graph component matrices as Gaussian polynomials

The finite bond contraction, C partial trace, and realignment are performed on
polynomial entries. Evaluation gives the actual centered component density and
the entry degree is at most twice the number of graph vertices.
-/
namespace ReflectedEntropy.NetworkComponentPolynomial
noncomputable section
open Equiv Matrix MvPolynomial GaussianStein NetworkPolynomialParts NetworkPolynomial
open TensorContractions TensorNetworkWick CenteredNetworkWick NetworkReplicaGraph
open NetworkReplicaDualSewing NetworkReplicaDualMatrix CutGramMatrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def localPolynomial (ends : E → V × V) (dim : E → ℕ) (selected : V → Bool)
    (v : V) (i j : LocalIndex ends dim v) : Poly (LocalIndex ends dim) :=
  if selected v = true then
    entryPolynomial v i * conjugate (entryPolynomial v j) - C (delta i j)
  else C (delta i j)

def openComponentPolynomial (ends : E → V × V) (dim : E → ℕ)
    (bulk selected : V → Bool) (b c : Boundary ends dim bulk) : Poly (LocalIndex ends dim) :=
  ∑ i : (e : E) → Fin (dim e), ∑ j : (e : E) → Fin (dim e),
    C (boundaryKernel ends dim bulk b i * boundaryKernel ends dim bulk c j) *
      ∏ v : {v : V // bulk v = true}, localPolynomial ends dim selected v.val
        (graphAssignment ends dim v.val i) (graphAssignment ends dim v.val j)

def componentMatrixPolynomial (ends : E → V × V) (dim : E → ℕ)
    (bulk selected : V → Bool) (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends dim v.val))] :
    Matrix (Input retain (fun v => LocalIndex ends dim v.val))
      (Input retain (fun v => LocalIndex ends dim v.val)) (Poly (LocalIndex ends dim)) :=
  fun a b => ∑ o : Output retain (fun v => LocalIndex ends dim v.val),
    openComponentPolynomial ends dim bulk selected (assemble retain a o) (assemble retain b o)

theorem eval_localPolynomial (ends : E → V × V) (dim : E → ℕ) (bulk selected : V → Bool)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ)
    (v : {v : V // bulk v = true}) (i j : LocalIndex ends dim v.val) :
    evalReal (localPolynomial ends dim selected v.val i j) (flattenTensor x) =
      componentLocal ends dim bulk selected x v i j := by
  unfold localPolynomial componentLocal
  split_ifs
  · simp only [evalReal, map_sub, map_mul, eval_C]
    change evalReal (entryPolynomial v.val i) (flattenTensor x) *
      evalReal (conjugate (entryPolynomial v.val j)) (flattenTensor x) - delta i j = _
    rw [eval_conjugate, eval_entryPolynomial, eval_entryPolynomial]
    rfl
  · simp only [evalReal, eval_C]

theorem eval_openComponentPolynomial (ends : E → V × V) (dim : E → ℕ)
    (bulk selected : V → Bool) (x : (v : V) → LocalIndex ends dim v → Bool → ℝ)
    (b c : Boundary ends dim bulk) :
    evalReal (openComponentPolynomial ends dim bulk selected b c) (flattenTensor x) =
      openDouble ends dim bulk (componentLocal ends dim bulk selected x) b c := by
  unfold openComponentPolynomial openDouble evalReal
  simp only [map_sum, map_mul, eval_C, map_prod]
  apply Finset.sum_congr (by ext; simp)
  intro i _
  apply Finset.sum_congr (by ext; simp)
  intro j _
  congr 1
  apply Finset.prod_congr (by ext; simp)
  intro v _
  exact eval_localPolynomial ends dim bulk selected x v _ _

theorem eval_componentMatrixPolynomial (ends : E → V × V) (dim : E → ℕ)
    (bulk selected : V → Bool) (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends dim v.val))]
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) (a b) :
    evalReal (componentMatrixPolynomial ends dim bulk selected retain a b) (flattenTensor x) =
      componentDensity ends dim bulk selected retain x a b := by
  unfold componentMatrixPolynomial componentDensity cutMatrix partialTrace evalReal
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun o _ => eval_openComponentPolynomial ends dim bulk selected x _ _)

theorem localPolynomial_totalDegree (ends : E → V × V) (dim : E → ℕ)
    (selected : V → Bool) (v : V) (i j : LocalIndex ends dim v) :
    (localPolynomial ends dim selected v i j).totalDegree ≤ 2 := by
  unfold localPolynomial
  split_ifs
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add
        (entryPolynomial_totalDegree v i)
        ((conjugate_totalDegree_le _).trans (entryPolynomial_totalDegree v j)))
    · simp
  · simp

theorem openComponentPolynomial_totalDegree (ends : E → V × V) (dim : E → ℕ)
    (bulk selected : V → Bool) (b c : Boundary ends dim bulk) :
    (openComponentPolynomial ends dim bulk selected b c).totalDegree ≤ 2 * Fintype.card V := by
  unfold openComponentPolynomial
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _ : {v : V // bulk v = true}, 2 := Finset.sum_le_sum (fun v _ =>
      localPolynomial_totalDegree ends dim selected v.val _ _)
    _ = 2 * Fintype.card {v : V // bulk v = true} := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)

theorem componentMatrixPolynomial_totalDegree (ends : E → V × V) (dim : E → ℕ)
    (bulk selected : V → Bool) (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends dim v.val))] (a b) :
    (componentMatrixPolynomial ends dim bulk selected retain a b).totalDegree ≤ 2 * Fintype.card V := by
  apply totalDegree_finsetSum_le
  intro o _
  exact openComponentPolynomial_totalDegree ends dim bulk selected _ _

#print axioms eval_localPolynomial
#print axioms eval_openComponentPolynomial
#print axioms eval_componentMatrixPolynomial
#print axioms localPolynomial_totalDegree
#print axioms openComponentPolynomial_totalDegree
#print axioms componentMatrixPolynomial_totalDegree
end
end ReflectedEntropy.NetworkComponentPolynomial
