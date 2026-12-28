import PathFlowBound
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Logic.Relation

/-!
# Finite real-capacity flows

An edge has an arbitrary orientation and carries a signed real flow.  The
capacity bound is the interval `[-capacity e, capacity e]`; thus one edge
models an undirected edge, without doubling its available capacity.

This file proves compactness and existence of an optimum, cut conservation,
weak duality, positive residual-chain augmentation, and max-flow/min-cut.
Every minimum cut is saturated edge by edge. `FlowDecomposition` constructs
the finite walk family and connects it to `PathFlowBound` for a source and sink.
-/

namespace ReflectedEntropy.FlowExistence

open scoped BigOperators

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Signed incidence, including cancellation at loops. -/
def incidence (ends : E → V × V) (v : V) (e : E) : ℝ :=
  (if (ends e).1 = v then 1 else 0) - (if (ends e).2 = v then 1 else 0)

/-- Net outgoing flow at a vertex. -/
def divergence (ends : E → V × V) (f : E → ℝ) (v : V) : ℝ :=
  ∑ e, incidence ends v e * f e

/-- Feasible undirected flow from `source` to `sink`. -/
def Feasible (ends : E → V × V) (capacity : E → ℝ) (source sink : V)
    (f : E → ℝ) : Prop :=
  (∀ e, -capacity e ≤ f e ∧ f e ≤ capacity e) ∧
    ∀ v, v ≠ source → v ≠ sink → divergence ends f v = 0

/-- Cut sign: `1` on outgoing edges, `-1` on incoming edges, and `0` elsewhere. -/
def cutSign (ends : E → V × V) (cut : Finset V) (e : E) : ℝ :=
  (if (ends e).1 ∈ cut then 1 else 0) - (if (ends e).2 ∈ cut then 1 else 0)

/-- Undirected capacity of a cut, counted once per original edge. -/
def cutCapacity (ends : E → V × V) (capacity : E → ℝ) (cut : Finset V) : ℝ :=
  ∑ e, |cutSign ends cut e| * capacity e

omit [Fintype V] in
theorem continuous_divergence (ends : E → V × V) (v : V) :
    Continuous (fun f : E → ℝ => divergence ends f v) := by
  unfold divergence
  exact continuous_finset_sum _ (fun e _ => continuous_const.mul (continuous_apply e))

omit [Fintype V] in
/-- Conservation imposes closed linear equalities; capacities form a compact box. -/
theorem feasible_isCompact (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) :
    IsCompact {f : E → ℝ | Feasible ends capacity source sink f} := by
  let conserved : Set (E → ℝ) :=
    {f | ∀ v, v ≠ source → v ≠ sink → divergence ends f v = 0}
  have hclosed : IsClosed conserved := by
    unfold conserved
    simp only [Set.setOf_forall]
    exact isClosed_iInter (fun v => isClosed_iInter (fun _ =>
      isClosed_iInter (fun _ => isClosed_eq (continuous_divergence ends v) continuous_const)))
  have heq : {f : E → ℝ | Feasible ends capacity source sink f} =
      Set.Icc (fun e => -capacity e) capacity ∩ conserved := by
    ext f
    simp only [Feasible, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc,
      Pi.le_def, conserved]
    exact ⟨fun h => ⟨⟨fun e => (h.1 e).1, fun e => (h.1 e).2⟩, h.2⟩,
      fun h => ⟨fun e => ⟨h.1.1 e, h.1.2 e⟩, h.2⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right hclosed

omit [Fintype V] in
theorem zero_feasible (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (hcapacity : ∀ e, 0 ≤ capacity e) :
    Feasible ends capacity source sink (fun _ => 0) := by
  refine ⟨fun e => ⟨neg_nonpos.mpr (hcapacity e), hcapacity e⟩, ?_⟩
  intro v _ _
  simp [divergence]

omit [Fintype V] in
/-- An actual maximizing real-valued flow exists for arbitrary finite capacities.
No rationality or integrality hypothesis is used. -/
theorem exists_maximizing_flow (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (hcapacity : ∀ e, 0 ≤ capacity e) :
    ∃ f : E → ℝ, Feasible ends capacity source sink f ∧
      ∀ g : E → ℝ, Feasible ends capacity source sink g →
        divergence ends g source ≤ divergence ends f source := by
  obtain ⟨f, hf, hmax⟩ := (feasible_isCompact ends capacity source sink).exists_isMaxOn
    ⟨fun _ => 0, zero_feasible ends capacity source sink hcapacity⟩
    (continuous_divergence ends source).continuousOn
  exact ⟨f, hf, fun g hg => hmax hg⟩

omit [Fintype V] [Fintype E] in
/-- Sum of vertex incidence over a cut is its signed edge indicator. -/
theorem sum_incidence_cut (ends : E → V × V) (cut : Finset V) (e : E) :
    ∑ v ∈ cut, incidence ends v e = cutSign ends cut e := by
  unfold incidence cutSign
  rw [Finset.sum_sub_distrib]
  simp [eq_comm]

omit [Fintype V] in
/-- Finite divergence theorem for this actual edge flow. -/
theorem cut_divergence (ends : E → V × V) (cut : Finset V) (f : E → ℝ) :
    ∑ v ∈ cut, divergence ends f v = ∑ e, cutSign ends cut e * f e := by
  unfold divergence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul, sum_incidence_cut]

omit [Fintype V] in
/-- Conservation identifies a separating cut's flux with the source value. -/
theorem separating_cut_value (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (f : E → ℝ) (hf : Feasible ends capacity source sink f)
    (cut : Finset V) (hsource : source ∈ cut) (hsink : sink ∉ cut) :
    divergence ends f source = ∑ e, cutSign ends cut e * f e := by
  rw [← cut_divergence]
  symm
  apply Finset.sum_eq_single source
  · intro v hv hvs
    exact hf.2 v hvs (fun h => hsink (h ▸ hv))
  · exact fun h => (h hsource).elim

omit [Fintype V] [Fintype E] in
theorem cut_edge_bound (ends : E → V × V) (capacity : E → ℝ)
    (f : E → ℝ) (hbound : ∀ e, -capacity e ≤ f e ∧ f e ≤ capacity e)
    (cut : Finset V) (e : E) :
    cutSign ends cut e * f e ≤ |cutSign ends cut e| * capacity e := by
  unfold cutSign
  split_ifs <;> norm_num <;> linarith [(hbound e).1, (hbound e).2]

omit [Fintype V] in
/-- Weak max-flow/min-cut duality, for arbitrary real undirected capacities. -/
theorem flow_value_le_cut (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (f : E → ℝ) (hf : Feasible ends capacity source sink f)
    (cut : Finset V) (hsource : source ∈ cut) (hsink : sink ∉ cut) :
    divergence ends f source ≤ cutCapacity ends capacity cut := by
  rw [separating_cut_value ends capacity source sink f hf cut hsource hsink]
  exact Finset.sum_le_sum (fun e _ => cut_edge_bound ends capacity f hf.1 cut e)

/-- A residual edge permits an increase in its witnessed direction. -/
def ResidualStep (ends : E → V × V) (capacity f : E → ℝ) (u v : V) : Prop :=
  ∃ e, (ends e = (u, v) ∧ f e < capacity e) ∨
    (ends e = (v, u) ∧ -capacity e < f e)

/-- The source-reachable residual set, defined by actual finite chains. -/
noncomputable def reachableCut (ends : E → V × V) (capacity f : E → ℝ)
    (source : V) : Finset V := by
  classical
  exact Finset.univ.filter (Relation.ReflTransGen (ResidualStep ends capacity f) source)

omit [DecidableEq V] [Fintype E] in
@[simp] theorem mem_reachableCut (ends : E → V × V) (capacity f : E → ℝ)
    (source v : V) :
    v ∈ reachableCut ends capacity f source ↔
      Relation.ReflTransGen (ResidualStep ends capacity f) source v := by
  classical
  simp [reachableCut]

omit [DecidableEq V] [Fintype E] in
/-- Every residual edge starting in the reachable set also ends there. -/
theorem reachableCut_closed (ends : E → V × V) (capacity f : E → ℝ)
    (source u v : V) (hu : u ∈ reachableCut ends capacity f source)
    (huv : ResidualStep ends capacity f u v) :
    v ∈ reachableCut ends capacity f source := by
  rw [mem_reachableCut] at hu ⊢
  exact hu.tail huv

omit [Fintype V] [Fintype E] in
/-- A residual-closed cut saturates every crossing edge in the outward direction. -/
theorem residual_closed_edge_saturation (ends : E → V × V) (capacity f : E → ℝ)
    (hbound : ∀ e, -capacity e ≤ f e ∧ f e ≤ capacity e)
    (cut : Finset V)
    (hclosed : ∀ u ∈ cut, ∀ v, ResidualStep ends capacity f u v → v ∈ cut)
    (e : E) :
    cutSign ends cut e * f e = |cutSign ends cut e| * capacity e := by
  have hforward : (ends e).1 ∈ cut → (ends e).2 ∉ cut → f e = capacity e := by
    intro hu hv
    apply le_antisymm (hbound e).2
    by_contra h
    have hr : ResidualStep ends capacity f (ends e).1 (ends e).2 :=
      ⟨e, Or.inl ⟨Prod.eta _, lt_of_not_ge h⟩⟩
    exact hv (hclosed _ hu _ hr)
  have hbackward : (ends e).1 ∉ cut → (ends e).2 ∈ cut → f e = -capacity e := by
    intro hu hv
    apply le_antisymm _ (hbound e).1
    by_contra h
    have hr : ResidualStep ends capacity f (ends e).2 (ends e).1 :=
      ⟨e, Or.inr ⟨Prod.eta _, lt_of_not_ge h⟩⟩
    exact hu (hclosed _ hv _ hr)
  unfold cutSign
  split_ifs with hu hv hv <;> simp_all

/-- No residual source-to-sink chain supplies a saturated cut certificate. -/
theorem residual_cut_value (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (f : E → ℝ) (hf : Feasible ends capacity source sink f)
    (hno : ¬Relation.ReflTransGen (ResidualStep ends capacity f) source sink) :
    source ∈ reachableCut ends capacity f source ∧
      sink ∉ reachableCut ends capacity f source ∧
      divergence ends f source = cutCapacity ends capacity (reachableCut ends capacity f source) := by
  have hs : source ∈ reachableCut ends capacity f source :=
    (mem_reachableCut ..).mpr .refl
  have ht : sink ∉ reachableCut ends capacity f source := by simpa using hno
  refine ⟨hs, ht, ?_⟩
  rw [separating_cut_value ends capacity source sink f hf _ hs ht]
  apply Finset.sum_congr rfl
  intro e _
  exact residual_closed_edge_saturation ends capacity f hf.1 _
    (fun u hu v huv => reachableCut_closed ends capacity f source u v hu huv) e

/-- The saturated residual cut proves global optimality against every feasible flow. -/
theorem optimal_of_no_residual_chain (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (f : E → ℝ) (hf : Feasible ends capacity source sink f)
    (hno : ¬Relation.ReflTransGen (ResidualStep ends capacity f) source sink) :
    ∀ g : E → ℝ, Feasible ends capacity source sink g →
      divergence ends g source ≤ divergence ends f source := by
  obtain ⟨hs, ht, heq⟩ := residual_cut_value ends capacity source sink f hf hno
  intro g hg
  rw [heq]
  exact flow_value_le_cut ends capacity source sink g hg _ hs ht

omit [Fintype V] in
theorem divergence_add (ends : E → V × V) (f g : E → ℝ) (v : V) :
    divergence ends (fun e => f e + g e) v = divergence ends f v + divergence ends g v := by
  simp [divergence, mul_add, Finset.sum_add_distrib]

omit [Fintype V] in
theorem divergence_smul (ends : E → V × V) (f : E → ℝ) (a : ℝ) (v : V) :
    divergence ends (fun e => a * f e) v = a * divergence ends f v := by
  simp only [divergence, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- A single-edge signed increment. -/
noncomputable def singleFlow (edge : E) (a : ℝ) : E → ℝ := by
  classical
  exact fun e => if e = edge then a else 0

omit [Fintype V] in
theorem divergence_singleFlow (ends : E → V × V) (edge : E) (a : ℝ) (v : V) :
    divergence ends (singleFlow edge a) v = incidence ends v edge * a := by
  classical
  simp [divergence, singleFlow]

omit [Fintype V] in
/-- A residual chain produces an actual signed edge direction. Repeated uses
of an edge are added algebraically, and opposite uses can cancel. -/
theorem residual_chain_direction (ends : E → V × V) (capacity f : E → ℝ)
    {u v : V} (hchain : Relation.ReflTransGen (ResidualStep ends capacity f) u v) :
    ∃ d : E → ℝ,
      (∀ w, divergence ends d w =
        (if u = w then 1 else 0) - (if v = w then 1 else 0)) ∧
      (∀ e, 0 < d e → f e < capacity e) ∧
      (∀ e, d e < 0 → -capacity e < f e) := by
  classical
  induction hchain with
  | refl =>
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro w; simp [divergence]
      · intro e h; exact (lt_irrefl _ h).elim
      · intro e h; exact (lt_irrefl _ h).elim
  | @tail v w hpath hstep ih =>
      obtain ⟨d, hdiv, hpos, hneg⟩ := ih
      obtain ⟨edge, hstep | hstep⟩ := hstep
      · refine ⟨fun e => d e + singleFlow edge 1 e, ?_, ?_, ?_⟩
        · intro z
          rw [divergence_add, hdiv, divergence_singleFlow]
          simp only [incidence, hstep.1]
          ring
        · intro e he
          by_cases heq : e = edge
          · simpa [heq] using hstep.2
          · apply hpos e
            simpa [singleFlow, heq] using he
        · intro e he
          apply hneg e
          by_cases heq : e = edge
          · subst e
            simp [singleFlow] at he
            linarith
          · simpa [singleFlow, heq] using he
      · refine ⟨fun e => d e + singleFlow edge (-1) e, ?_, ?_, ?_⟩
        · intro z
          rw [divergence_add, hdiv, divergence_singleFlow]
          simp only [incidence, hstep.1]
          ring
        · intro e he
          apply hpos e
          by_cases heq : e = edge
          · subst e
            simp [singleFlow] at he
            linarith
          · simpa [singleFlow, heq] using he
        · intro e he
          by_cases heq : e = edge
          · simpa [heq] using hstep.2
          · apply hneg e
            simpa [singleFlow, heq] using he

omit [Fintype V] [DecidableEq V] in
/-- A finite family of positive bounds has a common positive lower bound,
also when the index type is empty. -/
theorem exists_uniform_positive (r : E → ℝ) (hr : ∀ e, 0 < r e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e, δ ≤ r e := by
  classical
  let extended : Option E → ℝ := fun x => match x with
    | none => 1
    | some e => r e
  have hne : (Finset.univ : Finset (Option E)).Nonempty := ⟨none, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne extended, ?_, ?_⟩
  · apply (Finset.lt_inf'_iff _).mpr
    intro e _
    cases e with
    | none => norm_num [extended]
    | some e => exact hr e
  · intro e
    exact Finset.inf'_le extended (Finset.mem_univ (some e))

omit [Fintype V] [DecidableEq V] in
/-- A direction strictly pointing into each relevant capacity face admits a
common positive step. The proof takes a finite minimum of actual margins. -/
theorem direction_feasible_step (capacity f d : E → ℝ)
    (hbound : ∀ e, -capacity e ≤ f e ∧ f e ≤ capacity e)
    (hpos : ∀ e, 0 < d e → f e < capacity e)
    (hneg : ∀ e, d e < 0 → -capacity e < f e) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ e, -capacity e ≤ f e + δ * d e ∧ f e + δ * d e ≤ capacity e := by
  let r : E → ℝ := fun e =>
    if 0 < d e then (capacity e - f e) / (d e + 1)
    else if d e < 0 then (f e + capacity e) / (-d e + 1) else 1
  have hr : ∀ e, 0 < r e := by
    intro e
    dsimp only [r]
    split_ifs with hp hn
    · exact div_pos (sub_pos.mpr (hpos e hp)) (by linarith)
    · exact div_pos (by linarith [hneg e hn]) (by linarith)
    · norm_num
  obtain ⟨δ, hδ, hδbound⟩ := exists_uniform_positive r hr
  refine ⟨δ, hδ, fun e => ?_⟩
  by_cases hp : 0 < d e
  · have he := hδbound e
    simp only [r, if_pos hp] at he
    have hproduct := (le_div_iff₀ (show 0 < d e + 1 by linarith)).mp he
    have hnonneg := mul_nonneg hδ.le hp.le
    constructor <;> nlinarith [(hbound e).1]
  · by_cases hn : d e < 0
    · have he := hδbound e
      simp only [r, if_neg hp, if_pos hn] at he
      have hproduct := (le_div_iff₀ (show 0 < -d e + 1 by linarith)).mp he
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos hδ.le hn.le
      constructor <;> nlinarith [(hbound e).2]
    · have hz : d e = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      simpa [hz] using hbound e

omit [Fintype V] in
/-- Any finite residual chain genuinely improves the flow value. No simple
path hypothesis is needed: signed repeated occurrences are accounted for. -/
theorem residual_chain_augments (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (hst : source ≠ sink) (f : E → ℝ)
    (hf : Feasible ends capacity source sink f)
    (hchain : Relation.ReflTransGen (ResidualStep ends capacity f) source sink) :
    ∃ g : E → ℝ, Feasible ends capacity source sink g ∧
      divergence ends f source < divergence ends g source := by
  obtain ⟨d, hdiv, hpos, hneg⟩ := residual_chain_direction ends capacity f hchain
  obtain ⟨δ, hδ, hb⟩ := direction_feasible_step capacity f d hf.1 hpos hneg
  refine ⟨fun e => f e + δ * d e, ⟨hb, ?_⟩, ?_⟩
  · intro v hvs hvt
    rw [divergence_add, divergence_smul, hf.2 v hvs hvt, hdiv]
    simp [Ne.symm hvs, Ne.symm hvt]
  · rw [divergence_add, divergence_smul, hdiv]
    simp only [ite_true, if_neg (Ne.symm hst), sub_zero, mul_one]
    linarith

omit [Fintype V] in
/-- An attained maximum has no residual source-to-sink chain. -/
theorem maximizing_flow_no_residual_chain (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (hst : source ≠ sink) (f : E → ℝ)
    (hf : Feasible ends capacity source sink f)
    (hmax : ∀ g : E → ℝ, Feasible ends capacity source sink g →
      divergence ends g source ≤ divergence ends f source) :
    ¬Relation.ReflTransGen (ResidualStep ends capacity f) source sink := by
  intro hchain
  obtain ⟨g, hg, hgt⟩ := residual_chain_augments ends capacity source sink hst f hf hchain
  exact (not_lt_of_ge (hmax g hg)) hgt

/-- Max-flow/min-cut for finite undirected multigraphs and arbitrary
nonnegative real capacities, including parallel edges and loops. -/
theorem exists_flow_eq_cut (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (hst : source ≠ sink) (hcapacity : ∀ e, 0 ≤ capacity e) :
    ∃ (f : E → ℝ) (cut : Finset V),
      Feasible ends capacity source sink f ∧ source ∈ cut ∧ sink ∉ cut ∧
      divergence ends f source = cutCapacity ends capacity cut ∧
      (∀ g : E → ℝ, Feasible ends capacity source sink g →
        divergence ends g source ≤ divergence ends f source) ∧
      (∀ other : Finset V, source ∈ other → sink ∉ other →
        cutCapacity ends capacity cut ≤ cutCapacity ends capacity other) := by
  obtain ⟨f, hf, hmax⟩ := exists_maximizing_flow ends capacity source sink hcapacity
  have hno := maximizing_flow_no_residual_chain ends capacity source sink hst f hf hmax
  obtain ⟨hs, ht, heq⟩ := residual_cut_value ends capacity source sink f hf hno
  refine ⟨f, reachableCut ends capacity f source, hf, hs, ht, heq, hmax, ?_⟩
  intro other hos hot
  rw [← heq]
  exact flow_value_le_cut ends capacity source sink f hf other hos hot

omit [Fintype V] in
/-- Every separating cut attaining the flow value is saturated edge by edge,
not merely the particular cut constructed by residual reachability. -/
theorem equal_value_cut_saturated (ends : E → V × V) (capacity : E → ℝ)
    (source sink : V) (f : E → ℝ) (hf : Feasible ends capacity source sink f)
    (cut : Finset V) (hs : source ∈ cut) (ht : sink ∉ cut)
    (heq : divergence ends f source = cutCapacity ends capacity cut) :
    ∀ e, cutSign ends cut e * f e = |cutSign ends cut e| * capacity e := by
  have hnonneg : ∀ e, 0 ≤ |cutSign ends cut e| * capacity e - cutSign ends cut e * f e :=
    fun e => sub_nonneg.mpr (cut_edge_bound ends capacity f hf.1 cut e)
  have hsum : ∑ e, (|cutSign ends cut e| * capacity e - cutSign ends cut e * f e) = 0 := by
    rw [Finset.sum_sub_distrib, ← separating_cut_value ends capacity source sink f hf cut hs ht,
      heq]
    simp [cutCapacity]
  intro e
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hnonneg e)).mp hsum e (Finset.mem_univ _)
  linarith

#print axioms continuous_divergence
#print axioms feasible_isCompact
#print axioms zero_feasible
#print axioms exists_maximizing_flow
#print axioms sum_incidence_cut
#print axioms cut_divergence
#print axioms separating_cut_value
#print axioms cut_edge_bound
#print axioms flow_value_le_cut
#print axioms mem_reachableCut
#print axioms reachableCut_closed
#print axioms residual_closed_edge_saturation
#print axioms residual_cut_value
#print axioms optimal_of_no_residual_chain
#print axioms divergence_add
#print axioms divergence_smul
#print axioms divergence_singleFlow
#print axioms residual_chain_direction
#print axioms exists_uniform_positive
#print axioms direction_feasible_step
#print axioms residual_chain_augments
#print axioms maximizing_flow_no_residual_chain
#print axioms exists_flow_eq_cut
#print axioms equal_value_cut_saturated

end ReflectedEntropy.FlowExistence
