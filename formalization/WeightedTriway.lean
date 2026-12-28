import triway.Triway
import FiniteCutGap
import PermutationCoarea

/-!
# The tension-weighted triway objective in Theorem 4

The three pair tensions are `2*(n-1), n, n`. Their cut decomposition
and attainment are finite graph theorems. A metric embedding lemma makes
the triway assignment an actual permutation assignment whenever the three
boundary permutation distances have been proved. The reverse optimization
inequality of Theorem 4 is not asserted here.
-/

namespace ReflectedEntropy.WeightedTriway

open Triway Triway.Region
open ReflectedEntropy.PermutationLength

instance regionFintype : Fintype Region :=
  ⟨{A, B, C}, by intro x; cases x <;> simp⟩

/-- Pair tensions from the reflected-replica triway problem. -/
def edgeReplicaCost (n w : ℝ) : Region → Region → ℝ
  | A, B | B, A => w * (2 * (n - 1))
  | A, C | C, A | B, C | C, B => w * n
  | _, _ => 0

theorem edge_replica_cost_decomposition (n w : ℝ) (x y : Region) :
    edgeReplicaCost n w x y =
      (n - 1) * edgeCutCost w (isolates A x) (isolates A y) +
      (n - 1) * edgeCutCost w (isolates B x) (isolates B y) +
      edgeCutCost w (isolates C x) (isolates C y) := by
  cases x <;> cases y <;> simp [edgeReplicaCost, edgeCutCost, isolates] <;> ring

theorem edge_replica_cost_nonnegative (n w : ℝ) (hn : 1 ≤ n) (hw : 0 ≤ w)
    (x y : Region) : 0 ≤ edgeReplicaCost n w x y := by
  cases x <;> cases y <;> simp only [edgeReplicaCost]
  all_goals first | positivity | exact mul_nonneg hw (by linarith)

section Graph

variable {V E : Type*} [Fintype E]

def replicaTriwayCost (ends : E → V × V) (weight : E → ℝ)
    (n : ℝ) (label : V → Region) : ℝ :=
  ∑ e, edgeReplicaCost n (weight e) (label (ends e).1) (label (ends e).2)

/-- Weighted triway cost is `(n-1)(cut A+cut B)+cut C`. -/
theorem replica_cost_decomposition (ends : E → V × V) (weight : E → ℝ)
    (n : ℝ) (label : V → Region) :
    replicaTriwayCost ends weight n label =
      (n - 1) * cutCost ends weight (isolates A ∘ label) +
      (n - 1) * cutCost ends weight (isolates B ∘ label) +
      cutCost ends weight (isolates C ∘ label) := by
  simp only [replicaTriwayCost, cutCost, Function.comp_apply,
    ← Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [edge_replica_cost_decomposition]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem replica_cost_nonnegative (ends : E → V × V) (weight : E → ℝ)
    (n : ℝ) (hn : 1 ≤ n) (hw : ∀ e, 0 ≤ weight e) (label : V → Region) :
    0 ≤ replicaTriwayCost ends weight n label :=
  Finset.sum_nonneg (fun e _ => edge_replica_cost_nonnegative n (weight e) hn (hw e) _ _)

theorem exists_triway_feasible (boundary : V → Option Region) :
    ∃ label, TriwayFeasible boundary label := by
  refine ⟨fun v => (boundary v).getD C, ?_⟩
  intro v i hi
  simp [hi]

/-- The weighted triway minimum is attained on every finite vertex set. -/
theorem exists_replica_triway_minimum [Fintype V]
    (ends : E → V × V) (weight : E → ℝ) (n : ℝ)
    (boundary : V → Option Region) :
    ∃ base, TriwayFeasible boundary base ∧
      ∀ label, TriwayFeasible boundary label →
        replicaTriwayCost ends weight n base ≤ replicaTriwayCost ends weight n label := by
  classical
  exact FiniteCutGap.exists_feasible_minimum _ _ (exists_triway_feasible boundary)

section Permutations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The actual boundary distances make a three-label graph configuration
have exactly the weighted triway energy. -/
theorem replica_cost_eq_permutation_energy
    (ends : E → V × V) (weight : E → ℝ) (n : ℝ)
    (g : Region → Equiv.Perm α) (label : V → Region)
    (hAB : (cayleyDistance (g A) (g B) : ℝ) = 2 * (n - 1))
    (hAC : (cayleyDistance (g A) (g C) : ℝ) = n)
    (hBC : (cayleyDistance (g B) (g C) : ℝ) = n) :
    replicaTriwayCost ends weight n label =
      PermutationCoarea.permutationEnergy ends weight (g ∘ label) := by
  unfold replicaTriwayCost PermutationCoarea.permutationEnergy
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply]
  have hBA : (cayleyDistance (g B) (g A) : ℝ) = 2 * (n - 1) := by
    rw [cayleyDistance_symm]; exact hAB
  have hCA : (cayleyDistance (g C) (g A) : ℝ) = n := by
    rw [cayleyDistance_symm]; exact hAC
  have hCB : (cayleyDistance (g C) (g B) : ℝ) = n := by
    rw [cayleyDistance_symm]; exact hBC
  cases label (ends e).1 <;> cases label (ends e).2 <;>
    simp only [edgeReplicaCost, hAB, hAC, hBC, hBA, hCA, hCB,
      cayleyDistance_self, Nat.cast_zero, mul_zero]

omit [Fintype α] [DecidableEq α] in
theorem permutation_assignment_feasible
    (boundary : V → Option Region) (label : V → Region) (g : Region → Equiv.Perm α)
    (hlabel : TriwayFeasible boundary label) :
    ∀ v i, boundary v = some i → (g ∘ label) v = g i := by
  intro v i hi
  simp only [Function.comp_apply, hlabel v i hi]

/-- The triway assignment proves the easy direction of the permutation
optimization, conditional only on the explicit boundary-distance identities. -/
theorem permutation_minimum_le_replica_triway_cost
    (ends : E → V × V) (weight : E → ℝ) (n M : ℝ)
    (boundary : V → Option Region) (g : Region → Equiv.Perm α) (label : V → Region)
    (hAB : (cayleyDistance (g A) (g B) : ℝ) = 2 * (n - 1))
    (hAC : (cayleyDistance (g A) (g C) : ℝ) = n)
    (hBC : (cayleyDistance (g B) (g C) : ℝ) = n)
    (hlabel : TriwayFeasible boundary label)
    (hmin : ∀ σ : V → Equiv.Perm α,
      (∀ v i, boundary v = some i → σ v = g i) →
      M ≤ PermutationCoarea.permutationEnergy ends weight σ) :
    M ≤ replicaTriwayCost ends weight n label := by
  rw [replica_cost_eq_permutation_energy ends weight n g label hAB hAC hBC]
  exact hmin _ (permutation_assignment_feasible boundary label g hlabel)

end Permutations
end Graph
end ReflectedEntropy.WeightedTriway

#print axioms ReflectedEntropy.WeightedTriway.edge_replica_cost_decomposition
#print axioms ReflectedEntropy.WeightedTriway.edge_replica_cost_nonnegative
#print axioms ReflectedEntropy.WeightedTriway.replica_cost_decomposition
#print axioms ReflectedEntropy.WeightedTriway.replica_cost_nonnegative
#print axioms ReflectedEntropy.WeightedTriway.exists_triway_feasible
#print axioms ReflectedEntropy.WeightedTriway.exists_replica_triway_minimum
#print axioms ReflectedEntropy.WeightedTriway.replica_cost_eq_permutation_energy
#print axioms ReflectedEntropy.WeightedTriway.permutation_assignment_feasible
#print axioms ReflectedEntropy.WeightedTriway.permutation_minimum_le_replica_triway_cost
