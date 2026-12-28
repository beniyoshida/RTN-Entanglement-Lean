import TensorNetworkWick
import PermutationPartition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact tensor-network edge loop counts

The free index functions of a Wick edge are identified with functions on the
actual cycle partition of the relative permutation. This proves the dimension
power, including fixed-point loops, and its normalized Cayley-energy exponent.
-/

namespace ReflectedEntropy.TensorContractions

open MeasureTheory Equiv
open PermutationLength PermutationPartition
open scoped BigOperators

attribute [local instance 2000] Classical.propDecidable

variable {α β : Type*} [Fintype α]

/-- Functions invariant under a permutation are exactly functions on its
actual cycle quotient; every fixed point remains an independent index. -/
noncomputable def invariantFunctionEquiv (σ : Perm α) (β : Type*) :
    {f : α → β // ∀ a, f (σ a) = f a} ≃ (Quotient (cyclePartition σ) → β) :=
  (Equiv.subtypeEquivRight (fun f => by
    constructor
    · intro h
      apply (cyclePartition_le_iff σ (Setoid.ker f)).mpr
      intro a
      exact (h a).symm
    · intro h a
      exact ((cyclePartition_le_iff σ (Setoid.ker f)).mp h a).symm)).trans
    (Setoid.liftEquiv (cyclePartition σ))

/-- The exact number of invariant index functions is a dimension power. -/
theorem card_invariant_functions (σ : Perm α) (β : Type*) :
    Nat.card {f : α → β // ∀ a, f (σ a) = f a} =
      Nat.card β ^ fullCycleCount σ := by
  rw [Nat.card_congr (invariantFunctionEquiv σ β), Nat.card_fun, cyclePartition_card]

/-- Both endpoint Wick constraints on a bond. -/
def edgeConstraint (σ τ : Perm α) (p : (α → β) × (α → β)) : Prop :=
  ∀ a, p.2 (σ a) = p.1 a ∧ p.2 (τ a) = p.1 a

/-- Eliminating one side of a contracted bond leaves precisely invariance
under the relative endpoint permutation. Both maps are constructed explicitly. -/
noncomputable def edgePairInvariantEquiv (σ τ : Perm α) (β : Type*) :
    {p : (α → β) × (α → β) // edgeConstraint σ τ p} ≃
      {f : α → β // ∀ a, f ((τ * σ⁻¹) a) = f a} where
  toFun p := ⟨p.val.2, fun a => by
    have h₁ := (p.property (σ⁻¹ a)).1
    have h₂ := (p.property (σ⁻¹ a)).2
    simpa [Perm.mul_apply] using h₂.trans h₁.symm⟩
  invFun f := ⟨(fun a => f.val (σ a), f.val), fun a => ⟨rfl, by
    have H := f.property (σ a)
    simpa only [Perm.mul_apply, Perm.inv_apply_self] using H⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext a
      exact (p.property a).1
    · rfl
  right_inv f := rfl

/-- The exact two-sided bond contraction count. -/
theorem card_edge_constraints (σ τ : Perm α) (β : Type*) :
    Nat.card {p : (α → β) × (α → β) // edgeConstraint σ τ p} =
      Nat.card β ^ fullCycleCount (τ * σ⁻¹) := by
  rw [Nat.card_congr (edgePairInvariantEquiv σ τ β), card_invariant_functions]

/-- The product of actual endpoint Kronecker deltas is its constraint indicator. -/
theorem edge_delta_indicator [DecidableEq β] (σ τ : Perm α) (p : (α → β) × (α → β)) :
    (∏ a, ((if p.2 (σ a) = p.1 a then (1 : ℂ) else 0) *
      (if p.2 (τ a) = p.1 a then (1 : ℂ) else 0))) =
      if edgeConstraint σ τ p then 1 else 0 := by
  by_cases h : edgeConstraint σ τ p
  · simp [fun a => (h a).1, fun a => (h a).2, h]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    by_cases h₁ : p.2 (σ a) = p.1 a
    · have h₂ : p.2 (τ a) ≠ p.1 a := fun hh => ha ⟨h₁, hh⟩
      simp [h₂]
    · simp [h₁]

/-- A genuine finite sum of bond index contractions equals dimension to the
number of cycles of the relative endpoint permutation. -/
theorem edge_loop_sum (σ τ : Perm α) (d : ℕ) :
    (∑ p : (α → Fin d) × (α → Fin d),
      ∏ a, ((if p.2 (σ a) = p.1 a then (1 : ℂ) else 0) *
        (if p.2 (τ a) = p.1 a then (1 : ℂ) else 0))) =
      (d : ℂ) ^ fullCycleCount (τ * σ⁻¹) := by
  calc
    _ = ∑ p : (α → Fin d) × (α → Fin d),
        if edgeConstraint σ τ p then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl (fun p _ => edge_delta_indicator σ τ p)
    _ = (Fintype.card {p : (α → Fin d) × (α → Fin d) // edgeConstraint σ τ p} : ℂ) := by
      simp only [Finset.sum_boole, Fintype.card_subtype]
    _ = _ := by
      rw [← Nat.card_eq_fintype_card, card_edge_constraints]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_pow]

/-- Bond normalization converts the exact cycle power into Cayley length. -/
theorem normalized_loop_factor (σ : Perm α) {d : ℝ} (hd : 0 < d) :
    d ^ fullCycleCount σ / d ^ Fintype.card α = d ^ (-(cayleyLength σ : ℝ)) := by
  have hcount : (cayleyLength σ : ℝ) + (fullCycleCount σ : ℝ) = Fintype.card α := by
    exact_mod_cast cayleyLength_add_fullCycleCount σ
  have hexp : (fullCycleCount σ : ℝ) - Fintype.card α = -(cayleyLength σ : ℝ) := by
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hd, hexp]

section GraphEnergy

variable {V E : Type*} [Fintype E]

/-- The physical weighted Cayley energy for arbitrary finite graph endpoints. -/
noncomputable def graphEnergy (ends : E → V × V) (w : E → ℝ) (label : V → Perm α) : ℝ :=
  ∑ e, w e * (cayleyDistance (label (ends e).2) (label (ends e).1) : ℝ)

/-- Exact finite-dimensional normalized edge diagram. -/
noncomputable def normalizedEdgeDiagram (ends : E → V × V) (d : E → ℝ)
    (label : V → Perm α) : ℝ :=
  ∏ e, d e ^ fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) /
    d e ^ Fintype.card α

/-- Flat bond dimensions produce exactly chi to minus the graph energy.
The flat-dimension equality is physical input; the index loops and exponent
conversion are proved rather than assumed. -/
theorem normalizedEdgeDiagram_eq_energy (ends : E → V × V)
    (w d : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, d e = χ ^ w e) (label : V → Perm α) :
    normalizedEdgeDiagram ends d label = χ ^ (-graphEnergy ends w label) := by
  unfold normalizedEdgeDiagram graphEnergy
  calc
    _ = ∏ e, χ ^ (-(w e *
        (cayleyDistance (label (ends e).2) (label (ends e).1) : ℝ))) := by
      apply Finset.prod_congr rfl
      intro e _
      rw [normalized_loop_factor _ (by rw [hd e]; positivity), hd e,
        ← Real.rpow_mul hχ.le]
      congr 1
      simp only [cayleyDistance]
      ring
    _ = χ ^ (∑ e, -(w e *
        (cayleyDistance (label (ends e).2) (label (ends e).1) : ℝ))) :=
      (Real.rpow_sum_of_pos hχ _ _).symm
    _ = _ := by rw [Finset.sum_neg_distrib]

end GraphEnergy

section WickReorder

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Reorder the independent vertex Wick sums before summing bond assignments. -/
theorem wick_sum_reorder (F : V → Perm α → I → I → ℂ) :
    (∑ i : I, ∑ j : I, ∏ v, ∑ σ : Perm α, F v σ i j) =
      ∑ label : V → Perm α, ∑ i : I, ∑ j : I, ∏ v, F v (label v) i j := by
  calc
    _ = ∑ i : I, ∑ j : I, ∑ label : V → Perm α, ∏ v, F v (label v) i j := by
      exact Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => Fintype.prod_sum _))
    _ = ∑ i : I, ∑ label : V → Perm α, ∑ j : I, ∏ v, F v (label v) i j :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- Gaussian vertices are summed; terminal vertices are pinned to their
specified replica permutation. -/
noncomputable def boundaryWeight (active : V → Bool) (τ label : V → Perm α) : ℂ :=
  ∏ v, match active v with
    | true => 1
    | false => if label v = τ v then 1 else 0

/-- Deterministic terminal factors are exactly fixed-permutation Wick sums. -/
theorem masked_wick_sum (active : V → Bool) (τ : V → Perm α)
    (F : V → Perm α → ℂ) :
    (∏ v, match active v with
      | true => ∑ σ : Perm α, F v σ
      | false => F v (τ v)) =
      ∑ label : V → Perm α, boundaryWeight active τ label * ∏ v, F v (label v) := by
  let W : V → Perm α → ℂ := fun v σ => match active v with
    | true => 1
    | false => if σ = τ v then 1 else 0
  calc
    _ = ∏ v, ∑ σ : Perm α, W v σ * F v σ := by
      apply Finset.prod_congr rfl
      intro v _
      cases h : active v <;> simp [W, h]
    _ = ∑ label : V → Perm α, ∏ v, W v (label v) * F v (label v) := Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro label _
      rw [Finset.prod_mul_distrib]
      rfl

/-- The boundary multiplier is the indicator of the genuine terminal
permutation constraint. -/
theorem boundaryWeight_eq_indicator (active : V → Bool) (τ label : V → Perm α) :
    boundaryWeight active τ label =
      if (∀ v, active v = false → label v = τ v) then 1 else 0 := by
  by_cases h : ∀ v, active v = false → label v = τ v
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro v _
    cases hv : active v
    · simp [hv, h v hv]
    · rfl
  · rw [if_neg h]
    obtain ⟨v, hv⟩ := not_forall.mp h
    have ha : active v = false := by
      by_contra hne
      exact hv (fun heq => (hne heq).elim)
    have heq : label v ≠ τ v := fun heq => hv (fun _ => heq)
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [ha, heq]

/-- Weighted sums are exactly sums over the terminal-pinned configurations. -/
theorem boundaryWeight_sum_eq_subtype (active : V → Bool) (τ : V → Perm α)
    (G : (V → Perm α) → ℂ) :
    (∑ label : V → Perm α, boundaryWeight active τ label * G label) =
      ∑ label : {label : V → Perm α // ∀ v, active v = false → label v = τ v},
        G label.val := by
  simp only [boundaryWeight_eq_indicator, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

end WickReorder

section ActualGraph

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Both endpoints are separate tensor legs, also for a self-loop. -/
abbrev EndpointLeg (ends : E → V × V) (v : V) :=
  {h : E × Bool // (match h.2 with | true => (ends h.1).2 | false => (ends h.1).1) = v}

/-- All local tensor indices of an arbitrary finite multigraph. -/
abbrev LocalIndex (ends : E → V × V) (d : E → ℕ) (v : V) :=
  (h : EndpointLeg ends v) → Fin (d h.val.1)

/-- An internal bond assignment, with the same index on its two endpoint legs. -/
def graphAssignment (ends : E → V × V) (d : E → ℕ) (v : V)
    (i : (e : E) → Fin (d e)) : LocalIndex ends d v := fun h => i h.val.1

/-- Exact vertex Wick constraints on replicated internal bond assignments. -/
def graphConstraint (ends : E → V × V) (d : E → ℕ) (label : V → Perm α)
    (p : (α → (e : E) → Fin (d e)) × (α → (e : E) → Fin (d e))) : Prop :=
  ∀ v a, graphAssignment ends d v (p.2 (label v a)) = graphAssignment ends d v (p.1 a)

/-- Reordering actual replicated bond indices is an explicit equivalence. -/
def bondReindexEquiv (d : E → ℕ) :
    ((α → (e : E) → Fin (d e)) × (α → (e : E) → Fin (d e))) ≃
      ((e : E) → (α → Fin (d e)) × (α → Fin (d e))) where
  toFun p e := (fun a => p.1 a e, fun a => p.2 a e)
  invFun q := (fun a e => (q e).1 a, fun a e => (q e).2 a)
  left_inv p := rfl
  right_inv q := by funext e; exact Prod.eta (q e)

omit [Fintype α] [Fintype V] [Fintype E] in
/-- Local tensor-entry equality is equivalent to the two endpoint constraints
on every actual graph bond. Parallel edges and self-loops are retained. -/
theorem graphConstraint_iff_edges (ends : E → V × V) (d : E → ℕ)
    (label : V → Perm α)
    (p : (α → (e : E) → Fin (d e)) × (α → (e : E) → Fin (d e))) :
    graphConstraint ends d label p ↔
      ∀ e, edgeConstraint (label (ends e).1) (label (ends e).2) (bondReindexEquiv d p e) := by
  constructor
  · intro h e a
    constructor
    · exact congrFun (h (ends e).1 a) ⟨(e, false), rfl⟩
    · exact congrFun (h (ends e).2 a) ⟨(e, true), rfl⟩
  · intro h v a
    funext leg
    rcases leg with ⟨⟨e, side⟩, hv⟩
    cases side
    · change (ends e).1 = v at hv
      subst v
      exact (h e a).1
    · change (ends e).2 = v at hv
      subst v
      exact (h e a).2

/-- Vertex-consistent graph assignments are exactly independently admissible
edge index pairs; this is the full graph index-loop factorization bijection. -/
noncomputable def graphConstraintEquivEdges (ends : E → V × V) (d : E → ℕ)
    (label : V → Perm α) :
    {p : (α → (e : E) → Fin (d e)) × (α → (e : E) → Fin (d e)) //
      graphConstraint ends d label p} ≃
      ((e : E) → {q : (α → Fin (d e)) × (α → Fin (d e)) //
        edgeConstraint (label (ends e).1) (label (ends e).2) q}) :=
  ((bondReindexEquiv d).subtypeEquiv (graphConstraint_iff_edges ends d label)).trans
    Equiv.subtypePiEquivPi

omit [Fintype V] in
/-- The number of genuine graph index assignments is the product of its edge
cycle powers, proved by the explicit factorization and edge quotient maps. -/
theorem card_graph_constraints (ends : E → V × V) (d : E → ℕ)
    (label : V → Perm α) :
    Nat.card {p : (α → (e : E) → Fin (d e)) × (α → (e : E) → Fin (d e)) //
      graphConstraint ends d label p} =
      ∏ e, d e ^ fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) := by
  rw [Nat.card_congr (graphConstraintEquivEdges ends d label), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro e _
  rw [card_edge_constraints]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The actual product of vertex Wick deltas records graph admissibility. -/
theorem graph_delta_indicator (ends : E → V × V) (d : E → ℕ)
    (label : V → Perm α)
    (i j : α → (e : E) → Fin (d e)) :
    (∏ v, ∏ a, if graphAssignment ends d v (j (label v a)) =
      graphAssignment ends d v (i a) then (1 : ℂ) else 0) =
      if graphConstraint ends d label (i, j) then 1 else 0 := by
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one]
  split_ifs <;> simp_all [graphConstraint]

/-- Summing the genuine vertex Wick contractions over all internal replica
indices gives precisely the product of graph edge loop factors. -/
theorem graph_loop_sum (ends : E → V × V) (d : E → ℕ) (label : V → Perm α) :
    (∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
      ∏ v, ∏ a, if graphAssignment ends d v (j (label v a)) =
        graphAssignment ends d v (i a) then (1 : ℂ) else 0) =
      ∏ e, (d e : ℂ) ^ fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) := by
  calc
    _ = ∑ p : (α → (e : E) → Fin (d e)) × (α → (e : E) → Fin (d e)),
        if graphConstraint ends d label p then (1 : ℂ) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => graph_delta_indicator ends d label i j)
    _ = (Fintype.card {p : (α → (e : E) → Fin (d e)) × (α → (e : E) → Fin (d e)) //
        graphConstraint ends d label p} : ℂ) := by
      simp only [Finset.sum_boole, Fintype.card_subtype]
    _ = _ := by
      rw [← Nat.card_eq_fintype_card, card_graph_constraints]
      push_cast
      rfl

/-- The explicit contraction of independent Gaussian tensors on every vertex
of a finite multigraph, with one summed index on each bond. -/
noncomputable def closedAmplitude (ends : E → V × V) (d : E → ℕ)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℂ :=
  TensorNetworkWick.gaussianAmplitude (fun (_ : Unit) (_ : (e : E) → Fin (d e)) => 1)
    (graphAssignment ends d) x ()

/-- All actual closed graph replica moments are integrable. -/
theorem closedAmplitude_integrable (ends : E → V × V) (d : E → ℕ) :
    Integrable (fun x => (∏ _a : α, closedAmplitude ends d x) *
      ∏ _a : α, star (closedAmplitude ends d x))
      (TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) := by
  exact TensorNetworkWick.gaussianAmplitude_mixed_integrable
    (fun (_ : Unit) (_ : (e : E) → Fin (d e)) => 1)
    (graphAssignment ends d) (fun _ : α => ()) (fun _ : α => ())

set_option maxHeartbeats 600000 in
/-- The actual Gaussian moment of a graph contraction is its permutation
partition function. All bond index loops are derived from the tensor entries. -/
theorem closedAmplitude_wick (ends : E → V × V) (d : E → ℕ) :
    (∫ x, (∏ _a : α, closedAmplitude ends d x) *
      ∏ _a : α, star (closedAmplitude ends d x)
      ∂TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) =
      ∑ label : V → Perm α,
        ∏ e, (d e : ℂ) ^ fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) := by
  calc
    _ = ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
        ∏ v, ∑ σ : Perm α, ∏ a,
          if graphAssignment ends d v (j (σ a)) = graphAssignment ends d v (i a)
            then (1 : ℂ) else 0 := by
      exact TensorNetworkWick.gaussianAmplitude_unweighted_wick (graphAssignment ends d)
    _ = ∑ label : V → Perm α, ∑ i : α → (e : E) → Fin (d e),
        ∑ j : α → (e : E) → Fin (d e), ∏ v, ∏ a,
          if graphAssignment ends d v (j (label v a)) = graphAssignment ends d v (i a)
            then (1 : ℂ) else 0 := wick_sum_reorder _
    _ = _ := Finset.sum_congr rfl (fun label _ => graph_loop_sum ends d label)

/-- Maximally entangled bonds divide a replica moment by one dimension per
bond and replica. This exact normalized Gaussian moment has the normalized
permutation diagram weights. -/
theorem closedAmplitude_normalized_wick (ends : E → V × V) (d : E → ℕ) :
    (∫ x, (∏ _a : α, closedAmplitude ends d x) *
      ∏ _a : α, star (closedAmplitude ends d x)
      ∂TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) /
        (∏ e, (d e : ℂ) ^ Fintype.card α) =
      ∑ label : V → Perm α,
        (normalizedEdgeDiagram ends (fun e => (d e : ℝ)) label : ℂ) := by
  rw [closedAmplitude_wick, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro label _
  rw [← Finset.prod_div_distrib]
  simp only [normalizedEdgeDiagram, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- The actual normalized graph Gaussian replica integral equals the
weighted Cayley partition function at flat dimensions. -/
theorem closedAmplitude_flat_wick (ends : E → V × V) (d : E → ℕ)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, (∏ _a : α, closedAmplitude ends d x) *
      ∏ _a : α, star (closedAmplitude ends d x)
      ∂TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) /
        (∏ e, (d e : ℂ) ^ Fintype.card α) =
      ∑ label : V → Perm α, (χ ^ (-graphEnergy ends w label) : ℝ) := by
  rw [closedAmplitude_normalized_wick]
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun label _ =>
    congrArg Complex.ofReal (normalizedEdgeDiagram_eq_energy (α := α) ends w _ χ hχ hd label))

/-- The integrand for fixed internal ket and bra replica indices. -/
noncomputable def boundaryReplicaIntegrand (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e))
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℂ :=
  ∏ v, match active v with
      | true => (∏ a, TensorNetworkWick.tensorEntry x v (graphAssignment ends d v (i a))) *
          ∏ a, star (TensorNetworkWick.tensorEntry x v (graphAssignment ends d v (j a)))
      | false => ∏ a, if graphAssignment ends d v (j (τ v a)) =
          graphAssignment ends d v (i a) then 1 else 0

/-- The actual replicated tensor contraction with specified terminal wiring.
At Gaussian vertices it contains the tensor and its conjugate; terminal
vertices contract the ket and bra legs by their prescribed permutation. -/
noncomputable def boundaryReplicaObservable (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℂ :=
  ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
    boundaryReplicaIntegrand ends d active τ i j x

/-- Actual boundary-twisted graph replica contractions are integrable. -/
theorem boundaryReplicaObservable_integrable (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α) :
    Integrable (boundaryReplicaObservable ends d active τ)
      (TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact TensorNetworkWick.vertex_masked_replica_integrable active
    (fun v a => graphAssignment ends d v (i a))
    (fun v a => graphAssignment ends d v (j a))
    (fun v => ∏ a, if graphAssignment ends d v (j (τ v a)) =
      graphAssignment ends d v (i a) then 1 else 0)

set_option maxHeartbeats 600000 in
/-- Actual graph integration sums Gaussian vertex permutations and pins
each terminal to its prescribed twist. The edge cycle factors are derived. -/
theorem boundaryReplicaObservable_wick (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α) :
    (∫ x, boundaryReplicaObservable ends d active τ x
      ∂TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) =
      ∑ label : V → Perm α, boundaryWeight active τ label *
        ∏ e, (d e : ℂ) ^ fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) := by
  have hint (i j : α → (e : E) → Fin (d e)) :
      Integrable (boundaryReplicaIntegrand ends d active τ i j)
        (TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) :=
    TensorNetworkWick.vertex_masked_replica_integrable active
      (fun v a => graphAssignment ends d v (i a))
      (fun v a => graphAssignment ends d v (j a))
      (fun v => ∏ a, if graphAssignment ends d v (j (τ v a)) =
        graphAssignment ends d v (i a) then (1 : ℂ) else 0)
  calc
    _ = ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
        ∏ v, match active v with
          | true => ∑ σ : Perm α, ∏ a, if graphAssignment ends d v (j (σ a)) =
              graphAssignment ends d v (i a) then (1 : ℂ) else 0
          | false => ∏ a, if graphAssignment ends d v (j (τ v a)) =
              graphAssignment ends d v (i a) then 1 else 0 := by
      unfold boundaryReplicaObservable
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => hint i j)]
      exact Finset.sum_congr rfl (fun j _ =>
        TensorNetworkWick.vertex_masked_replica_wick active
          (fun v a => graphAssignment ends d v (i a))
          (fun v a => graphAssignment ends d v (j a)) _)
    _ = ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
        ∑ label : V → Perm α, boundaryWeight active τ label * ∏ v, ∏ a,
          if graphAssignment ends d v (j (label v a)) = graphAssignment ends d v (i a)
            then (1 : ℂ) else 0 := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        masked_wick_sum active τ (fun v σ => ∏ a,
          if graphAssignment ends d v (j (σ a)) = graphAssignment ends d v (i a)
            then (1 : ℂ) else 0)))
    _ = ∑ i : α → (e : E) → Fin (d e), ∑ label : V → Perm α,
        ∑ j : α → (e : E) → Fin (d e), boundaryWeight active τ label * ∏ v, ∏ a,
          if graphAssignment ends d v (j (label v a)) = graphAssignment ends d v (i a)
            then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ label : V → Perm α, ∑ i : α → (e : E) → Fin (d e),
        ∑ j : α → (e : E) → Fin (d e), boundaryWeight active τ label * ∏ v, ∏ a,
          if graphAssignment ends d v (j (label v a)) = graphAssignment ends d v (i a)
            then (1 : ℂ) else 0 := Finset.sum_comm
    _ = ∑ label : V → Perm α, boundaryWeight active τ label *
        (∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e), ∏ v, ∏ a,
          if graphAssignment ends d v (j (label v a)) = graphAssignment ends d v (i a)
            then (1 : ℂ) else 0) := by simp only [Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl (fun label _ =>
      congrArg (fun z => boundaryWeight active τ label * z) (graph_loop_sum ends d label))

/-- The genuine tensor contraction is a sum over configurations obeying the
terminal twists, with no boundary constraint left as an assumption. -/
theorem boundaryReplicaObservable_pinned_wick (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α) :
    (∫ x, boundaryReplicaObservable ends d active τ x
      ∂TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) =
      ∑ label : {label : V → Perm α // ∀ v, active v = false → label v = τ v},
        ∏ e, (d e : ℂ) ^ fullCycleCount (label.val (ends e).2 * (label.val (ends e).1)⁻¹) := by
  rw [boundaryReplicaObservable_wick]
  exact boundaryWeight_sum_eq_subtype active τ _

/-- Normalized boundary-twisted Gaussian contraction moments have the
normalized edge diagram weights. -/
theorem boundaryReplicaObservable_normalized_wick (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α) :
    (∫ x, boundaryReplicaObservable ends d active τ x
      ∂TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) /
        (∏ e, (d e : ℂ) ^ Fintype.card α) =
      ∑ label : V → Perm α, boundaryWeight active τ label *
        (normalizedEdgeDiagram ends (fun e => (d e : ℝ)) label : ℂ) := by
  rw [boundaryReplicaObservable_wick, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro label _
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  simp only [normalizedEdgeDiagram, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Actual normalized Gaussian replica graph integration equals chi to minus
the weighted Cayley energy, summed over precisely the terminal-pinned labels. -/
theorem boundaryReplicaObservable_flat_wick (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (τ : V → Perm α)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, boundaryReplicaObservable ends d active τ x
      ∂TensorNetworkWick.tensorEnsemble (LocalIndex ends d)) /
        (∏ e, (d e : ℂ) ^ Fintype.card α) =
      ∑ label : {label : V → Perm α // ∀ v, active v = false → label v = τ v},
        (χ ^ (-graphEnergy ends w label.val) : ℝ) := by
  rw [boundaryReplicaObservable_normalized_wick, boundaryWeight_sum_eq_subtype,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun label _ => congrArg Complex.ofReal
    (normalizedEdgeDiagram_eq_energy (α := α) ends w _ χ hχ hd label.val))

end ActualGraph

end ReflectedEntropy.TensorContractions

#print axioms ReflectedEntropy.TensorContractions.card_invariant_functions
#print axioms ReflectedEntropy.TensorContractions.card_edge_constraints
#print axioms ReflectedEntropy.TensorContractions.edge_delta_indicator
#print axioms ReflectedEntropy.TensorContractions.edge_loop_sum
#print axioms ReflectedEntropy.TensorContractions.normalized_loop_factor
#print axioms ReflectedEntropy.TensorContractions.normalizedEdgeDiagram_eq_energy
#print axioms ReflectedEntropy.TensorContractions.wick_sum_reorder
#print axioms ReflectedEntropy.TensorContractions.masked_wick_sum
#print axioms ReflectedEntropy.TensorContractions.boundaryWeight_eq_indicator
#print axioms ReflectedEntropy.TensorContractions.boundaryWeight_sum_eq_subtype
#print axioms ReflectedEntropy.TensorContractions.graphConstraint_iff_edges
#print axioms ReflectedEntropy.TensorContractions.card_graph_constraints
#print axioms ReflectedEntropy.TensorContractions.graph_delta_indicator
#print axioms ReflectedEntropy.TensorContractions.graph_loop_sum
#print axioms ReflectedEntropy.TensorContractions.closedAmplitude_integrable
#print axioms ReflectedEntropy.TensorContractions.closedAmplitude_wick
#print axioms ReflectedEntropy.TensorContractions.closedAmplitude_normalized_wick
#print axioms ReflectedEntropy.TensorContractions.closedAmplitude_flat_wick
#print axioms ReflectedEntropy.TensorContractions.boundaryReplicaObservable_integrable
#print axioms ReflectedEntropy.TensorContractions.boundaryReplicaObservable_wick
#print axioms ReflectedEntropy.TensorContractions.boundaryReplicaObservable_pinned_wick
#print axioms ReflectedEntropy.TensorContractions.boundaryReplicaObservable_normalized_wick
#print axioms ReflectedEntropy.TensorContractions.boundaryReplicaObservable_flat_wick
