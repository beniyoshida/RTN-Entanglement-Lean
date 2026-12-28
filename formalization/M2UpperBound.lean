import WeightedTriway
import BoundaryPermutations

/-!
# The actual `m = 2` triway upper bound

The boundary permutations and their distances are proved, not supplied as
metric hypotheses. Every feasible triway labeling therefore yields a feasible
permutation assignment of exactly the tension-weighted cost. On a finite graph
the permutation minimum is attained and is at most every feasible triway cost.

This is the upper-bound direction in Theorem 4 for `m = 2`. It does not prove
the reverse optimization inequality, uniqueness, or random-state asymptotics.
-/

namespace ReflectedEntropy.M2UpperBound

open Triway Triway.Region
open ReflectedEntropy.PermutationLength
open ReflectedEntropy.BoundaryPermutations

def boundaryPermutation (n : ℕ) : Region → Equiv.Perm (Replica n)
  | A => gA n
  | B => gB n
  | C => 1

theorem actual_boundary_tensions (n : ℕ) (hn : 2 ≤ n) :
    (cayleyDistance (boundaryPermutation n A) (boundaryPermutation n B) : ℝ) =
      2 * ((n : ℝ) - 1) ∧
    (cayleyDistance (boundaryPermutation n A) (boundaryPermutation n C) : ℝ) = n ∧
    (cayleyDistance (boundaryPermutation n B) (boundaryPermutation n C) : ℝ) = n := by
  constructor
  · simp only [boundaryPermutation, distance_gA_gB n hn, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · rw [boundaryPermutation, boundaryPermutation, cayleyDistance_symm, distance_id_gA]
  · rw [boundaryPermutation, boundaryPermutation, cayleyDistance_symm, distance_id_gB]

section Graph

variable {V E : Type*} [Fintype E]

def PermutationFeasible (boundary : V → Option Region) (n : ℕ)
    (σ : V → Equiv.Perm (Replica n)) : Prop :=
  ∀ v i, boundary v = some i → σ v = boundaryPermutation n i

theorem exists_permutation_feasible (boundary : V → Option Region) (n : ℕ) :
    ∃ σ, PermutationFeasible boundary n σ := by
  refine ⟨fun v => boundaryPermutation n ((boundary v).getD C), ?_⟩
  intro v i hi
  simp [hi]

theorem actual_triway_assignment_energy
    (ends : E → V × V) (weight : E → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (label : V → Region) :
    WeightedTriway.replicaTriwayCost ends weight n label =
      PermutationCoarea.permutationEnergy ends weight (boundaryPermutation n ∘ label) := by
  obtain ⟨hAB, hAC, hBC⟩ := actual_boundary_tensions n hn
  exact WeightedTriway.replica_cost_eq_permutation_energy ends weight n
    (boundaryPermutation n) label hAB hAC hBC

theorem actual_triway_assignment_feasible
    (boundary : V → Option Region) (n : ℕ) (label : V → Region)
    (hlabel : TriwayFeasible boundary label) :
    PermutationFeasible boundary n (boundaryPermutation n ∘ label) :=
  WeightedTriway.permutation_assignment_feasible boundary label (boundaryPermutation n) hlabel

/-- An attained permutation optimizer has at most every feasible weighted
triway cost, with the paper's actual `m = 2` boundary permutations. -/
theorem exists_permutation_minimum_le_all_triway_costs [Fintype V]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Region) (n : ℕ) (hn : 2 ≤ n) :
    ∃ σ, PermutationFeasible boundary n σ ∧
      (∀ τ, PermutationFeasible boundary n τ →
        PermutationCoarea.permutationEnergy ends weight σ ≤
          PermutationCoarea.permutationEnergy ends weight τ) ∧
      (∀ label, TriwayFeasible boundary label →
        PermutationCoarea.permutationEnergy ends weight σ ≤
          WeightedTriway.replicaTriwayCost ends weight n label) := by
  classical
  obtain ⟨σ, hσ, hmin⟩ := FiniteCutGap.exists_feasible_minimum
    (PermutationCoarea.permutationEnergy ends weight) (PermutationFeasible boundary n)
    (exists_permutation_feasible boundary n)
  refine ⟨σ, hσ, hmin, ?_⟩
  intro label hlabel
  rw [actual_triway_assignment_energy ends weight n hn label]
  exact hmin _ (actual_triway_assignment_feasible boundary n label hlabel)

end Graph
end ReflectedEntropy.M2UpperBound

#print axioms ReflectedEntropy.M2UpperBound.actual_boundary_tensions
#print axioms ReflectedEntropy.M2UpperBound.exists_permutation_feasible
#print axioms ReflectedEntropy.M2UpperBound.actual_triway_assignment_energy
#print axioms ReflectedEntropy.M2UpperBound.actual_triway_assignment_feasible
#print axioms ReflectedEntropy.M2UpperBound.exists_permutation_minimum_le_all_triway_costs
