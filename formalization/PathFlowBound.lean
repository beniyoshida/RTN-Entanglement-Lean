import PermutationLength
import PartitionContraction
import PermutationPartition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Walk energies and capacity-weighted path families

Walks are actual chains of graph edges with endpoint witnesses. Their edge
lists retain repeated occurrences. Scalar variation, permutation triangles,
and the path-family load identity therefore count multiplicity exactly.
Flow existence, max-flow/min-cut, and a saturated seam decomposition are
separate inputs; no such decomposition is postulated as a project axiom.
-/

namespace ReflectedEntropy.PathFlowBound

open scoped BigOperators

/-- An undirected graph walk with a witnessed orientation for each edge.
Repeated vertices and repeated edges are allowed. -/
inductive Walk {V E : Type*} (ends : E → V × V) : V → V → Type _
  | nil (v : V) : Walk ends v v
  | cons {u v w : V} (e : E)
      (incident : ends e = (u, v) ∨ ends e = (v, u))
      (tail : Walk ends v w) : Walk ends u w

namespace Walk

variable {V E : Type*} {ends : E → V × V} {u v w : V}

/-- The edge occurrence list; no conversion to a set is made. -/
def edges : {u v : V} → Walk ends u v → List E
  | _, _, .nil _ => []
  | _, _, .cons e _ tail => e :: tail.edges

/-- Sum of costs over edge occurrences, including repeated edges. -/
def cost (p : Walk ends u v) (edgeCost : E → ℝ) : ℝ :=
  (p.edges.map edgeCost).sum

@[simp] theorem cost_nil (v : V) (edgeCost : E → ℝ) :
    (Walk.nil (ends := ends) v).cost edgeCost = 0 := rfl

@[simp] theorem cost_cons (e : E) (h : ends e = (u, v) ∨ ends e = (v, u))
    (tail : Walk ends v w) (edgeCost : E → ℝ) :
    (Walk.cons e h tail).cost edgeCost = edgeCost e + tail.cost edgeCost := rfl

/-- Walk concatenation preserves the occurrence list. -/
def append : {u v w : V} → Walk ends u v → Walk ends v w → Walk ends u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h tail, q => .cons e h (tail.append q)

@[simp] theorem edges_append (p : Walk ends u v) (q : Walk ends v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons e h tail ih => simp only [append, edges, ih, List.cons_append]

@[simp] theorem cost_append (p : Walk ends u v) (q : Walk ends v w) (edgeCost : E → ℝ) :
    (p.append q).cost edgeCost = p.cost edgeCost + q.cost edgeCost := by
  simp [cost, List.map_append, List.sum_append]

/-- Pointwise comparison applies to every occurrence in a walk. -/
theorem cost_mono (p : Walk ends u v) (a b : E → ℝ) (hab : ∀ e, a e ≤ b e) :
    p.cost a ≤ p.cost b := by
  induction p with
  | nil => simp
  | cons e h tail ih =>
      simpa only [cost_cons] using add_le_add (hab e) ih

/-- The cost of a sum of edge functions is the sum of their walk costs. -/
theorem cost_add (p : Walk ends u v) (a b : E → ℝ) :
    p.cost (fun e => a e + b e) = p.cost a + p.cost b := by
  induction p with
  | nil => simp
  | cons e h tail ih => simp only [cost_cons, ih]; ring

/-- Scalar variation telescopes along the actual walk. -/
theorem scalar_variation (p : Walk ends u v) (height : V → ℝ) :
    |height u - height v| ≤
      p.cost (fun e => |height (ends e).1 - height (ends e).2|) := by
  induction p with
  | nil => simp
  | @cons u z v e h tail ih =>
      have hstep : |height u - height z| = |height (ends e).1 - height (ends e).2| := by
        rcases h with h | h
        · simp [h]
        · simp [h, abs_sub_comm]
      calc
        |height u - height v| ≤ |height u - height z| + |height z - height v| := abs_sub_le _ _ _
        _ ≤ |height (ends e).1 - height (ends e).2| +
            tail.cost (fun e => |height (ends e).1 - height (ends e).2|) := by
          rw [hstep]
          exact add_le_add_left ih _
        _ = _ := rfl

/-- A refined edge bound supplies the coarse walk cost plus the
endpoint variation, by summing every occurrence and then telescoping. -/
theorem refinement_with_variation (p : Walk ends u v) (height : V → ℝ)
    (coarse fine : E → ℝ)
    (hbound : ∀ e, coarse e + |height (ends e).1 - height (ends e).2| ≤ fine e) :
    p.cost coarse + |height u - height v| ≤ p.cost fine := by
  have hmono := p.cost_mono
    (fun e => coarse e + |height (ends e).1 - height (ends e).2|) fine hbound
  rw [cost_add] at hmono
  exact (add_le_add_left (p.scalar_variation height) _).trans hmono

/-- Actual permutation distance obeys the walk triangle inequality. -/
theorem permutation_triangle {α : Type*} [Fintype α] [DecidableEq α]
    (p : Walk ends u v) (label : V → Equiv.Perm α) :
    (ReflectedEntropy.PermutationLength.cayleyDistance (label u) (label v) : ℝ) ≤
      p.cost (fun e => (ReflectedEntropy.PermutationLength.cayleyDistance
        (label (ends e).1) (label (ends e).2) : ℝ)) := by
  open ReflectedEntropy.PermutationLength in
  induction p with
  | nil => simp [cayleyDistance_self]
  | @cons u z v e h tail ih =>
      have hstep : (cayleyDistance (label u) (label z) : ℝ) =
          (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
        rcases h with h | h
        · simp [h]
        · simp [h, cayleyDistance_symm]
      have htriangle : (cayleyDistance (label u) (label v) : ℝ) ≤
          (cayleyDistance (label u) (label z) : ℝ) +
            (cayleyDistance (label z) (label v) : ℝ) := by
        exact_mod_cast cayleyDistance_triangle (label u) (label z) (label v)
      calc
        _ ≤ (cayleyDistance (label u) (label z) : ℝ) +
            (cayleyDistance (label z) (label v) : ℝ) := htriangle
        _ ≤ (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) +
            tail.cost (fun e => (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ)) := by
          rw [hstep]
          exact add_le_add_left ih _
        _ = _ := rfl

/-- The occurrence sum equals the edge sum weighted by occurrence counts. -/
theorem cost_eq_sum_counts [Fintype E] [DecidableEq E]
    (p : Walk ends u v) (edgeCost : E → ℝ) :
    p.cost edgeCost = ∑ e, (p.edges.count e : ℝ) * edgeCost e := by
  have hlist : ∀ es : List E, (es.map edgeCost).sum =
      ∑ e, (es.count e : ℝ) * edgeCost e := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
        simp [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih, add_comm]
  exact hlist p.edges

end Walk

section Families

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P]
    {ends : E → V × V} {start finish : P → V}

/-- Edge load counts every occurrence of that edge in every weighted walk. -/
def edgeLoad (walks : (p : P) → Walk ends (start p) (finish p))
    (amount : P → ℝ) (e : E) : ℝ :=
  ∑ p, amount p * ((walks p).edges.count e : ℝ)

/-- Exact weighted accounting, including repeated occurrences. -/
theorem weighted_walk_cost_eq_load
    (walks : (p : P) → Walk ends (start p) (finish p))
    (amount : P → ℝ) (edgeCost : E → ℝ) :
    ∑ p, amount p * (walks p).cost edgeCost =
      ∑ e, edgeLoad walks amount e * edgeCost e := by
  simp only [Walk.cost_eq_sum_counts, edgeLoad, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Capacity feasibility gives a genuine weighted path energy bound.
Nonnegative edge costs preserve the capacity comparison. -/
theorem weighted_walk_cost_le_capacity
    (walks : (p : P) → Walk ends (start p) (finish p))
    (capacity edgeCost : E → ℝ)
    (pathAmount : P → ℝ)
    (hload : ∀ e, edgeLoad walks pathAmount e ≤ capacity e)
    (hcost : ∀ e, 0 ≤ edgeCost e) :
    ∑ p, pathAmount p * (walks p).cost edgeCost ≤ ∑ e, capacity e * edgeCost e := by
  rw [weighted_walk_cost_eq_load]
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hload e) (hcost e))

/-- Lower bounds proved separately on each actual walk can be summed under
capacity constraints. The load definition retains repeated occurrences. -/
theorem weighted_walk_lower_bound
    (walks : (p : P) → Walk ends (start p) (finish p))
    (amount : P → ℝ) (capacity edgeCost : E → ℝ) (lower : P → ℝ)
    (hamount : ∀ p, 0 ≤ amount p)
    (hload : ∀ e, edgeLoad walks amount e ≤ capacity e)
    (hcost : ∀ e, 0 ≤ edgeCost e)
    (hlower : ∀ p, lower p ≤ (walks p).cost edgeCost) :
    ∑ p, amount p * lower p ≤ ∑ e, capacity e * edgeCost e := by
  calc
    _ ≤ ∑ p, amount p * (walks p).cost edgeCost :=
      Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hlower p) (hamount p))
    _ = ∑ e, edgeLoad walks amount e * edgeCost e := weighted_walk_cost_eq_load walks amount edgeCost
    _ ≤ _ := Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hload e) (hcost e))

/-- Restricted edge accounting when all walk occurrences lie in a
specified edge family. The support assumption concerns list membership. -/
theorem weighted_walk_cost_eq_restricted_load
    (walks : (p : P) → Walk ends (start p) (finish p))
    (amount : P → ℝ) (edgeCost : E → ℝ) (support : Finset E)
    (hsupport : ∀ p e, e ∈ (walks p).edges → e ∈ support) :
    ∑ p, amount p * (walks p).cost edgeCost =
      ∑ e ∈ support, edgeLoad walks amount e * edgeCost e := by
  rw [weighted_walk_cost_eq_load]
  apply (Finset.sum_subset support.subset_univ ?_).symm
  intro e _ he
  have hcount : ∀ p, (walks p).edges.count e = 0 := by
    intro p
    apply List.count_eq_zero.mpr
    intro hm
    exact he (hsupport p e hm)
  simp [edgeLoad, hcount]

omit [Fintype E] in
/-- A seam met exactly once by each actual walk carries precisely the
sum of path amounts, including occurrence multiplicity in the definition. -/
theorem seam_load_sum
    (walks : (p : P) → Walk ends (start p) (finish p))
    (amount : P → ℝ) (seam : Finset E) (crossing : P → E)
    (hcross : ∀ p, crossing p ∈ seam)
    (hcount : ∀ p e, e ∈ seam →
      (walks p).edges.count e = if crossing p = e then 1 else 0) :
    ∑ e ∈ seam, edgeLoad walks amount e = ∑ p, amount p := by
  classical
  unfold edgeLoad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  calc
    (∑ e ∈ seam, amount p * ((walks p).edges.count e : ℝ)) =
        ∑ e ∈ seam, if crossing p = e then amount p else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hcount p e he]
      split_ifs <;> simp_all
    _ = amount p := by simp [hcross p]

omit [Fintype E] in
/-- Equality of total flow and cut capacity forces every seam edge to
saturate, under an actual once-crossing path decomposition. -/
theorem seam_saturated_of_full_value
    (walks : (p : P) → Walk ends (start p) (finish p))
    (amount : P → ℝ) (capacity : E → ℝ) (seam : Finset E) (crossing : P → E)
    (hcross : ∀ p, crossing p ∈ seam)
    (hcount : ∀ p e, e ∈ seam →
      (walks p).edges.count e = if crossing p = e then 1 else 0)
    (hload : ∀ e, edgeLoad walks amount e ≤ capacity e)
    (hvalue : ∑ e ∈ seam, capacity e = ∑ p, amount p) :
    ∀ e ∈ seam, edgeLoad walks amount e = capacity e := by
  have hsum : ∑ e ∈ seam, (capacity e - edgeLoad walks amount e) = 0 := by
    rw [Finset.sum_sub_distrib, seam_load_sum walks amount seam crossing hcross hcount, hvalue]
    ring
  have hnonneg : ∀ e ∈ seam, 0 ≤ capacity e - edgeLoad walks amount e :=
    fun e _ => sub_nonneg.mpr (hload e)
  intro e he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum e he
  linarith

omit [Fintype E] in
/-- Exact seam cost accounting for the once-crossing family. -/
theorem seam_weighted_cost
    (walks : (p : P) → Walk ends (start p) (finish p))
    (amount : P → ℝ) (seamCost : E → ℝ) (seam : Finset E) (crossing : P → E)
    (hcross : ∀ p, crossing p ∈ seam)
    (hcount : ∀ p e, e ∈ seam →
      (walks p).edges.count e = if crossing p = e then 1 else 0) :
    ∑ e ∈ seam, edgeLoad walks amount e * seamCost e =
      ∑ p, amount p * seamCost (crossing p) := by
  classical
  simp only [edgeLoad, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  calc
    (∑ e ∈ seam, amount p * ((walks p).edges.count e : ℝ) * seamCost e) =
        ∑ e ∈ seam, if crossing p = e then amount p * seamCost e else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hcount p e he]
      split_ifs <;> simp_all
    _ = _ := by simp [hcross p]

end Families

/-- Residual-capacity assembly: retain the full coarse cost on interior
edges, after a baseline and seam term have been paid by the loaded paths. -/
theorem capacity_residual_assembly {E : Type*} [Fintype E]
    (capacity load fine coarse : E → ℝ) (interior : Finset E) (baseline seamTerm : ℝ)
    (hload : ∀ e, load e ≤ capacity e) (hfine : ∀ e, 0 ≤ fine e)
    (hcoarse : ∀ e ∈ interior, coarse e ≤ fine e)
    (hpaths : baseline + (∑ e ∈ interior, load e * coarse e) + seamTerm ≤
      ∑ e, load e * fine e) :
    baseline + (∑ e ∈ interior, capacity e * coarse e) + seamTerm ≤
      ∑ e, capacity e * fine e := by
  have hdiff : ∀ e, 0 ≤ capacity e - load e := fun e => sub_nonneg.mpr (hload e)
  have hres : (∑ e ∈ interior, (capacity e - load e) * coarse e) ≤
      ∑ e, (capacity e - load e) * fine e := by
    calc
      _ ≤ ∑ e ∈ interior, (capacity e - load e) * fine e :=
        Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hcoarse e he) (hdiff e))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg interior.subset_univ
        (fun e _ _ => mul_nonneg (hdiff e) (hfine e))
  have hint : (∑ e ∈ interior, capacity e * coarse e) =
      (∑ e ∈ interior, load e * coarse e) +
        ∑ e ∈ interior, (capacity e - load e) * coarse e := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have htotal : (∑ e, capacity e * fine e) =
      (∑ e, load e * fine e) + ∑ e, (capacity e - load e) * fine e := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hint, htotal]
  linarith

section RankBaseline

open ReflectedEntropy.PartitionContraction

variable {V E L : Type*} [Lattice L] {ends : E → V × V}

/-- Rank-distance dominates absolute rank variation on every edge. -/
theorem rank_distance_dominates_variation (rank : L → ℝ) (hmono : Monotone rank)
    (p q : L) : |rank p - rank q| ≤ rankDistance rank p q := by
  have hp := hmono (show p ≤ p ⊔ q from le_sup_left)
  have hq := hmono (show q ≤ p ⊔ q from le_sup_right)
  unfold rankDistance
  apply abs_le.mpr
  constructor <;> linarith

/-- The seam distance above the fixed block partition is the extra rank. -/
theorem rank_distance_to_block_partition (rank : L → ℝ) (p x : L) :
    rankDistance rank (p ⊔ x) x = rank (p ⊔ x) - rank x := by
  unfold rankDistance
  rw [sup_assoc, sup_idem]
  ring

/-- The inside/outside path baseline of the unequal-block argument, proved
from the checked rank-contraction inequality and actual walk telescoping.
The inside boundary has no contraction defect; the outside boundary has
rank zero. Max-flow existence and seam saturation are not assumed here. -/
theorem inside_outside_rank_baseline
    (rank : L → ℝ) (hmono : Monotone rank) (hsub : RankSubmodular rank)
    (x : L) (label : V → L) {a seam c : V}
    (inside : Walk ends a seam) (outside : Walk ends seam c)
    (hin : contractionDefect rank x (label a) = 0)
    (hout : rank (label c) = 0) :
    rank x + inside.cost (fun e => rankDistance rank
        (label (ends e).1 ⊔ x) (label (ends e).2 ⊔ x)) +
      rankDistance rank (label seam ⊔ x) x ≤
    (inside.append outside).cost
      (fun e => rankDistance rank (label (ends e).1) (label (ends e).2)) := by
  let fine : E → ℝ := fun e => rankDistance rank (label (ends e).1) (label (ends e).2)
  let coarse : E → ℝ := fun e => rankDistance rank (label (ends e).1 ⊔ x) (label (ends e).2 ⊔ x)
  have hinside := inside.refinement_with_variation
    (fun v => contractionDefect rank x (label v)) coarse fine
    (fun e => rank_distance_contraction_with_defect rank hmono hsub x _ _)
  dsimp only at hinside
  have hdef : 0 ≤ contractionDefect rank x (label seam) :=
    contractionDefect_nonneg rank hmono x (label seam)
  rw [hin, zero_sub, abs_neg, abs_of_nonneg hdef] at hinside
  have houtside : rank (label seam) ≤ outside.cost fine := by
    have hscalar := outside.scalar_variation (fun v => rank (label v))
    rw [hout, sub_zero] at hscalar
    have hcost := outside.cost_mono
      (fun e => |rank (label (ends e).1) - rank (label (ends e).2)|) fine
      (fun e => rank_distance_dominates_variation rank hmono _ _)
    exact (le_abs_self _).trans (hscalar.trans hcost)
  rw [Walk.cost_append]
  have hseam := rank_distance_to_block_partition rank (label seam) x
  unfold contractionDefect at hinside
  change inside.cost coarse + (rank (label seam ⊔ x) - rank (label seam)) ≤
    inside.cost fine at hinside
  change rank x + inside.cost coarse + rankDistance rank (label seam ⊔ x) x ≤
    inside.cost fine + outside.cost fine
  linarith

end RankBaseline

section FinitePartitionBaseline

open ReflectedEntropy.PartitionContraction

variable {V E α : Type*} [Fintype α] {ends : E → V × V}

/-- The discrete finite partition has rank zero, proved from its full
space of class-constant functions. -/
theorem discrete_partition_rank : partitionRank (⊥ : Setoid α) = 0 := by
  have hclass : classFunctions (⊥ : Setoid α) = ⊤ := by
    apply top_unique
    intro f _
    intro a b hab
    change a = b at hab
    exact congrArg f hab
  unfold partitionRank partitionBlockCount
  rw [hclass, finrank_top, Module.finrank_pi]
  simp

/-- Concrete finite-partition form of the unequal-block path baseline.
Boundary cycles being unions of replica blocks means `blocks ≤ label a`;
the exterior identity permutation induces the discrete partition. -/
theorem finite_partition_inside_outside_baseline
    (blocks : Setoid α) (label : V → Setoid α) {a seam c : V}
    (inside : Walk ends a seam) (outside : Walk ends seam c)
    (hin : blocks ≤ label a) (hout : label c = ⊥) :
    partitionRank blocks + inside.cost (fun e => partitionDistance
        (label (ends e).1 ⊔ blocks) (label (ends e).2 ⊔ blocks)) +
      partitionDistance (label seam ⊔ blocks) blocks ≤
    (inside.append outside).cost
      (fun e => partitionDistance (label (ends e).1) (label (ends e).2)) := by
  have hdef : contractionDefect partitionRank blocks (label a) = 0 := by
    simp [contractionDefect, sup_eq_left.mpr hin]
  have hrank : partitionRank (label c) = 0 := by
    rw [hout]
    exact discrete_partition_rank
  simpa only [rankDistance_eq_partitionDistance] using
    inside_outside_rank_baseline partitionRank partitionRank_monotone
      partitionRank_submodular blocks label inside outside hdef hrank

end FinitePartitionBaseline

section PermutationBaseline

open ReflectedEntropy.PartitionContraction
open ReflectedEntropy.PermutationPartition
open ReflectedEntropy.PermutationLength

variable {V E α : Type*} [Fintype α] [DecidableEq α] {ends : E → V × V}

/-- The genuine unequal-block path baseline for actual permutation labels.
The fine edge energy is Cayley distance, not an assumed abstract metric. -/
theorem permutation_inside_outside_baseline
    (blocks : Setoid α) (label : V → Equiv.Perm α) {a seam c : V}
    (inside : Walk ends a seam) (outside : Walk ends seam c)
    (hin : blocks ≤ cyclePartition (label a)) (hout : label c = 1) :
    partitionRank blocks + inside.cost (fun e => partitionDistance
        (cyclePartition (label (ends e).1) ⊔ blocks) (cyclePartition (label (ends e).2) ⊔ blocks)) +
      partitionDistance (cyclePartition (label seam) ⊔ blocks) blocks ≤
    (inside.append outside).cost
      (fun e => (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ)) := by
  have hdef : contractionDefect partitionRank blocks (cyclePartition (label a)) = 0 := by
    simp [contractionDefect, sup_eq_left.mpr hin]
  have hrank : partitionRank (cyclePartition (label c)) = 0 := by
    rw [cyclePartition_rank, hout, cayleyLength_one]
    norm_num
  have hbase := inside_outside_rank_baseline partitionRank partitionRank_monotone
    partitionRank_submodular blocks (fun v => cyclePartition (label v)) inside outside hdef hrank
  simp only [rankDistance_eq_partitionDistance] at hbase
  exact hbase.trans ((inside.append outside).cost_mono _ _
    (fun e => cyclePartition_distance_le_cayley _ _))

/-- A capacity-feasible actual family supplies the weighted unequal-block
baseline. Existence of such a family remains a max-flow obligation. -/
theorem weighted_permutation_baseline
    {P : Type*} [Fintype P] [Fintype E] [DecidableEq E]
    (blocks : Setoid α) (label : V → Equiv.Perm α)
    (start seam finish : P → V)
    (inside : (p : P) → Walk ends (start p) (seam p))
    (outside : (p : P) → Walk ends (seam p) (finish p))
    (amount : P → ℝ) (capacity : E → ℝ)
    (hamount : ∀ p, 0 ≤ amount p)
    (hin : ∀ p, blocks ≤ cyclePartition (label (start p)))
    (hout : ∀ p, label (finish p) = 1)
    (hload : ∀ e, edgeLoad (fun p => (inside p).append (outside p)) amount e ≤ capacity e) :
    ∑ p, amount p * (partitionRank blocks +
      (inside p).cost (fun e => partitionDistance
        (cyclePartition (label (ends e).1) ⊔ blocks) (cyclePartition (label (ends e).2) ⊔ blocks)) +
      partitionDistance (cyclePartition (label (seam p)) ⊔ blocks) blocks) ≤
    ∑ e, capacity e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
  exact weighted_walk_lower_bound
    (fun p => (inside p).append (outside p)) amount capacity _ _ hamount hload
    (fun _ => Nat.cast_nonneg _) (fun p =>
      permutation_inside_outside_baseline blocks label (inside p) (outside p) (hin p) (hout p))

/-- Full deterministic unequal-block baseline under a supplied
capacity-feasible once-crossing walk family. The assumptions state actual
list supports/counts, equality of flow and cut capacity, and the matching
seam endpoint cost. Max-flow existence is a separate obligation. -/
theorem unequal_block_energy_of_saturated_walk_family
    {P : Type*} [Fintype P] [Fintype E] [DecidableEq E]
    (blocks : Setoid α) (label : V → Equiv.Perm α)
    (start seamVertex finish : P → V)
    (inside : (p : P) → Walk ends (start p) (seamVertex p))
    (outside : (p : P) → Walk ends (seamVertex p) (finish p))
    (amount : P → ℝ) (capacity seamCost : E → ℝ)
    (interior seamEdges : Finset E) (crossing : P → E)
    (hamount : ∀ p, 0 ≤ amount p)
    (hin : ∀ p, blocks ≤ cyclePartition (label (start p)))
    (hout : ∀ p, label (finish p) = 1)
    (hload : ∀ e, edgeLoad (fun p => (inside p).append (outside p)) amount e ≤ capacity e)
    (hsupport : ∀ p e, e ∈ (inside p).edges → e ∈ interior)
    (hinterior : ∀ p e, e ∈ interior →
      ((inside p).append (outside p)).edges.count e = (inside p).edges.count e)
    (hcross : ∀ p, crossing p ∈ seamEdges)
    (hcount : ∀ p e, e ∈ seamEdges →
      ((inside p).append (outside p)).edges.count e = if crossing p = e then 1 else 0)
    (hvalue : ∑ e ∈ seamEdges, capacity e = ∑ p, amount p)
    (hseam : ∀ p, seamCost (crossing p) =
      partitionDistance (cyclePartition (label (seamVertex p)) ⊔ blocks) blocks) :
    partitionRank blocks * (∑ p, amount p) +
      (∑ e ∈ interior, capacity e * partitionDistance
        (cyclePartition (label (ends e).1) ⊔ blocks)
        (cyclePartition (label (ends e).2) ⊔ blocks)) +
      (∑ e ∈ seamEdges, capacity e * seamCost e) ≤
      ∑ e, capacity e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
  let walks := fun p => (inside p).append (outside p)
  let load : E → ℝ := edgeLoad walks amount
  let fine : E → ℝ := fun e => (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ)
  let coarse : E → ℝ := fun e => partitionDistance
    (cyclePartition (label (ends e).1) ⊔ blocks) (cyclePartition (label (ends e).2) ⊔ blocks)
  have hsat : ∀ e ∈ seamEdges, load e = capacity e :=
    seam_saturated_of_full_value walks amount capacity seamEdges crossing hcross hcount hload hvalue
  have hinner : (∑ p, amount p * (inside p).cost coarse) =
      ∑ e ∈ interior, load e * coarse e := by
    rw [weighted_walk_cost_eq_restricted_load inside amount coarse interior hsupport]
    apply Finset.sum_congr rfl
    intro e he
    congr 1
    unfold edgeLoad load
    apply Finset.sum_congr rfl
    intro p _
    rw [hinterior p e he]
  have hseamAccount : (∑ p, amount p *
      partitionDistance (cyclePartition (label (seamVertex p)) ⊔ blocks) blocks) =
      ∑ e ∈ seamEdges, capacity e * seamCost e := by
    calc
      _ = ∑ p, amount p * seamCost (crossing p) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hseam p]
      _ = ∑ e ∈ seamEdges, load e * seamCost e :=
        (seam_weighted_cost walks amount seamCost seamEdges crossing hcross hcount).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [hsat e he]
  have hpath := weighted_permutation_baseline blocks label start seamVertex finish
    inside outside amount load hamount hin hout (fun _ => le_rfl)
  have hexpand : (∑ p, amount p * (partitionRank blocks + (inside p).cost coarse +
      partitionDistance (cyclePartition (label (seamVertex p)) ⊔ blocks) blocks)) =
      partitionRank blocks * (∑ p, amount p) +
        (∑ p, amount p * (inside p).cost coarse) +
        ∑ p, amount p * partitionDistance (cyclePartition (label (seamVertex p)) ⊔ blocks) blocks := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul]
    ring
  change (∑ p, amount p * (partitionRank blocks + (inside p).cost coarse +
    partitionDistance (cyclePartition (label (seamVertex p)) ⊔ blocks) blocks)) ≤
      ∑ e, load e * fine e at hpath
  rw [hexpand, hinner, hseamAccount] at hpath
  have hcoarse : ∀ e ∈ interior, coarse e ≤ fine e := by
    intro e _
    have hcontr := rank_distance_contraction partitionRank partitionRank_monotone
      partitionRank_submodular blocks (cyclePartition (label (ends e).1)) (cyclePartition (label (ends e).2))
    simp only [rankDistance_eq_partitionDistance] at hcontr
    exact hcontr.trans (cyclePartition_distance_le_cayley _ _)
  exact capacity_residual_assembly capacity load fine coarse interior
    (partitionRank blocks * (∑ p, amount p)) (∑ e ∈ seamEdges, capacity e * seamCost e)
    hload (fun _ => Nat.cast_nonneg _) hcoarse hpath

end PermutationBaseline

#print axioms Walk.cost_nil
#print axioms Walk.cost_cons
#print axioms Walk.edges_append
#print axioms Walk.cost_append
#print axioms Walk.cost_mono
#print axioms Walk.cost_add
#print axioms Walk.scalar_variation
#print axioms Walk.refinement_with_variation
#print axioms Walk.permutation_triangle
#print axioms Walk.cost_eq_sum_counts
#print axioms weighted_walk_cost_eq_load
#print axioms weighted_walk_cost_le_capacity
#print axioms weighted_walk_lower_bound
#print axioms weighted_walk_cost_eq_restricted_load
#print axioms seam_load_sum
#print axioms seam_saturated_of_full_value
#print axioms seam_weighted_cost
#print axioms capacity_residual_assembly
#print axioms rank_distance_dominates_variation
#print axioms rank_distance_to_block_partition
#print axioms inside_outside_rank_baseline
#print axioms discrete_partition_rank
#print axioms finite_partition_inside_outside_baseline
#print axioms permutation_inside_outside_baseline
#print axioms weighted_permutation_baseline
#print axioms unequal_block_energy_of_saturated_walk_family

end ReflectedEntropy.PathFlowBound
