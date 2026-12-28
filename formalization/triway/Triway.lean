import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A first, finite triway-cut pilot

The edge type is an arbitrary finite collection of edges. Endpoints may repeat,
so this representation allows multigraphs and loops. Each edge occurs once in
the sum. We prove a counting identity and its elementary lower-bound consequence;
we do not assume any random-tensor-network or replica identity.
-/

namespace ReflectedEntropy.Triway

inductive Region where
  | A
  | B
  | C
  deriving DecidableEq

open Region

/-- Contribution of an edge to a Boolean cut. -/
def edgeCutCost (w : ℝ) (x y : Bool) : ℝ :=
  if x = y then 0 else w

/-- Contribution of an edge to an equal-tension triway cut. -/
def edgeTriwayCost (w : ℝ) (x y : Region) : ℝ :=
  if x = y then 0 else w

/-- The Boolean cut that isolates a chosen region. -/
def isolates (i : Region) (x : Region) : Bool := decide (x = i)

/-- An edge separating two regions contributes to exactly two isolating cuts. -/
theorem edge_isolating_sum (w : ℝ) (x y : Region) :
    edgeCutCost w (isolates A x) (isolates A y) +
      edgeCutCost w (isolates B x) (isolates B y) +
      edgeCutCost w (isolates C x) (isolates C y) =
        2 * edgeTriwayCost w x y := by
  cases x <;> cases y <;> simp [edgeCutCost, edgeTriwayCost, isolates] <;> ring

section FiniteGraph

variable {V E : Type*} [Fintype E]

/-- Cost on a finite edge collection, with each edge counted once. -/
def cutCost (ends : E → V × V) (weight : E → ℝ) (cut : V → Bool) : ℝ :=
  ∑ e, edgeCutCost (weight e) (cut (ends e).1) (cut (ends e).2)

/-- Equal-tension triway-cut cost. -/
def triwayCost (ends : E → V × V) (weight : E → ℝ) (label : V → Region) : ℝ :=
  ∑ e, edgeTriwayCost (weight e) (label (ends e).1) (label (ends e).2)

/-- The sum of the three isolating-cut costs is twice the triway-cut cost.
This identity holds for arbitrary real edge weights. -/
theorem isolating_sum_eq_twice_triway
    (ends : E → V × V) (weight : E → ℝ) (label : V → Region) :
    cutCost ends weight (isolates A ∘ label) +
      cutCost ends weight (isolates B ∘ label) +
      cutCost ends weight (isolates C ∘ label) =
        2 * triwayCost ends weight label := by
  simp only [cutCost, triwayCost, Function.comp_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact edge_isolating_sum (weight e) (label (ends e).1) (label (ends e).2)

/-- Conditional version suitable for bipartite minimum-cut values.
The hypotheses must be justified by feasibility of the isolating cuts and the
definition of each bipartite minimum. -/
theorem sum_bipartite_lower_bounds_le_twice_triway
    (ends : E → V × V) (weight : E → ℝ) (label : V → Region)
    (a b c : ℝ)
    (hA : a ≤ cutCost ends weight (isolates A ∘ label))
    (hB : b ≤ cutCost ends weight (isolates B ∘ label))
    (hC : c ≤ cutCost ends weight (isolates C ∘ label)) :
    a + b + c ≤ 2 * triwayCost ends weight label := by
  calc
    a + b + c ≤
        cutCost ends weight (isolates A ∘ label) +
          cutCost ends weight (isolates B ∘ label) +
          cutCost ends weight (isolates C ∘ label) := add_le_add (add_le_add hA hB) hC
    _ = 2 * triwayCost ends weight label :=
      isolating_sum_eq_twice_triway ends weight label

/-- `none` denotes an interior vertex; `some i` fixes a boundary vertex in region `i`. -/
def TriwayFeasible (boundary : V → Option Region) (label : V → Region) : Prop :=
  ∀ v i, boundary v = some i → label v = i

/-- A feasible Boolean cut separates boundary region `i` from the other two. -/
def IsolatingFeasible (boundary : V → Option Region) (i : Region)
    (cut : V → Bool) : Prop :=
  ∀ v j, boundary v = some j → cut v = isolates i j

/-- A feasible triway labeling supplies a feasible cut isolating each boundary region. -/
theorem isolating_feasible_of_triway_feasible
    (boundary : V → Option Region) (label : V → Region)
    (h : TriwayFeasible boundary label) (i : Region) :
    IsolatingFeasible boundary i (isolates i ∘ label) := by
  intro v j hv
  simp only [Function.comp_apply, h v j hv]

/-- A boundary-constrained bipartite minimum, including attainment and optimality.
Existence of a minimum is not asserted by this definition. -/
def IsBipartiteMinimum (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Region) (i : Region) (m : ℝ) : Prop :=
  (∃ cut, IsolatingFeasible boundary i cut ∧ cutCost ends weight cut = m) ∧
    ∀ cut, IsolatingFeasible boundary i cut → m ≤ cutCost ends weight cut

/-- Actual bipartite minimum values satisfy the bound for every feasible triway cut.
This theorem assumes the three minima exist; it does not prove their existence. -/
theorem sum_bipartite_minima_le_twice_feasible_triway
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Region) (label : V → Region)
    (hlabel : TriwayFeasible boundary label) (a b c : ℝ)
    (hA : IsBipartiteMinimum ends weight boundary A a)
    (hB : IsBipartiteMinimum ends weight boundary B b)
    (hC : IsBipartiteMinimum ends weight boundary C c) :
    a + b + c ≤ 2 * triwayCost ends weight label := by
  apply sum_bipartite_lower_bounds_le_twice_triway
  · exact hA.2 _ (isolating_feasible_of_triway_feasible boundary label hlabel A)
  · exact hB.2 _ (isolating_feasible_of_triway_feasible boundary label hlabel B)
  · exact hC.2 _ (isolating_feasible_of_triway_feasible boundary label hlabel C)

/-- An edgewise form of cut submodularity for a nonnegative edge weight. -/
theorem edge_cut_submodular (w : ℝ) (hw : 0 ≤ w) (x₁ x₂ y₁ y₂ : Bool) :
    edgeCutCost w (x₁ && y₁) (x₂ && y₂) +
      edgeCutCost w (x₁ || y₁) (x₂ || y₂) ≤
        edgeCutCost w x₁ x₂ + edgeCutCost w y₁ y₂ := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    simp [edgeCutCost] <;> linarith

/-- Weighted finite cuts are submodular when all edge weights are nonnegative. -/
theorem cut_submodular
    (ends : E → V × V) (weight : E → ℝ) (hw : ∀ e, 0 ≤ weight e)
    (s t : V → Bool) :
    cutCost ends weight (fun v => s v && t v) +
      cutCost ends weight (fun v => s v || t v) ≤
        cutCost ends weight s + cutCost ends weight t := by
  simp only [cutCost, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  exact edge_cut_submodular (weight e) (hw e)
    (s (ends e).1) (s (ends e).2) (t (ends e).1) (t (ends e).2)

end FiniteGraph

end ReflectedEntropy.Triway

#print axioms ReflectedEntropy.Triway.edge_isolating_sum
#print axioms ReflectedEntropy.Triway.isolating_sum_eq_twice_triway
#print axioms ReflectedEntropy.Triway.sum_bipartite_lower_bounds_le_twice_triway
#print axioms ReflectedEntropy.Triway.isolating_feasible_of_triway_feasible
#print axioms ReflectedEntropy.Triway.sum_bipartite_minima_le_twice_feasible_triway
#print axioms ReflectedEntropy.Triway.edge_cut_submodular
#print axioms ReflectedEntropy.Triway.cut_submodular
