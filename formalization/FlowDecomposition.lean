import FlowExistence

/-!
# Positive-flow walks

These walks use the original edge type and keep repeated occurrences.
Compatibility means every traversal follows the sign of the actual flow.
-/

namespace ReflectedEntropy.FlowDecomposition

open scoped BigOperators
open ReflectedEntropy.PathFlowBound ReflectedEntropy.FlowExistence

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → V × V}

/-- A positive-flow step follows the sign of a signed undirected edge flow. -/
def PositiveStep (ends : E → V × V) (f : E → ℝ) (u v : V) : Prop :=
  ∃ e, (ends e = (u, v) ∧ 0 < f e) ∨ (ends e = (v, u) ∧ f e < 0)

/-- Every step of an actual walk follows the flow direction. -/
def Compatible (f : E → ℝ) : {u v : V} → Walk ends u v → Prop
  | _, _, .nil _ => True
  | _, _, @Walk.cons _ _ _ u z _ e _ tail =>
      ((ends e = (u, z) ∧ 0 < f e) ∨ (ends e = (z, u) ∧ f e < 0)) ∧
        Compatible f tail

/-- The sign used for signed edge accounting; zero-flow edges cannot occur
in a compatible walk. -/
noncomputable def flowSign (f : E → ℝ) (e : E) : ℝ := if 0 < f e then 1 else -1

/-- Signed occurrence counts of the actual walk. -/
noncomputable def walkDirection {u v : V} (f : E → ℝ) (p : Walk ends u v) (e : E) : ℝ :=
  flowSign f e * (p.edges.count e : ℝ)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Extract a genuine edge walk from a finite positive-flow chain. -/
theorem positive_chain_walk (f : E → ℝ) {u v : V}
    (hchain : Relation.ReflTransGen (PositiveStep ends f) u v) :
    ∃ p : Walk ends u v, Compatible f p := by
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _, trivial⟩
  | @head u z hstep hpath ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨e, h | h⟩ := hstep
      · exact ⟨.cons e (Or.inl h.1) p, Or.inl h, hp⟩
      · exact ⟨.cons e (Or.inr h.1) p, Or.inr h, hp⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A residual-closed positive-flow cut has nonpositive outgoing flux. -/
theorem positive_closed_edge_nonpos (f : E → ℝ) (cut : Finset V)
    (hclosed : ∀ u ∈ cut, ∀ v, PositiveStep ends f u v → v ∈ cut) (e : E) :
    cutSign ends cut e * f e ≤ 0 := by
  have hfwd : (ends e).1 ∈ cut → (ends e).2 ∉ cut → f e ≤ 0 := by
    intro hu hv
    by_contra h
    exact hv (hclosed _ hu _ ⟨e, Or.inl ⟨Prod.eta _, lt_of_not_ge h⟩⟩)
  have hbwd : (ends e).1 ∉ cut → (ends e).2 ∈ cut → 0 ≤ f e := by
    intro hu hv
    by_contra h
    exact hu (hclosed _ hv _ ⟨e, Or.inr ⟨Prod.eta _, lt_of_not_ge h⟩⟩)
  unfold cutSign
  split_ifs with hu hv hv <;> simp_all

omit [DecidableEq E] in
/-- Positive source value forces an actual source-to-sink positive-flow chain. -/
theorem positive_flow_chain (capacity f : E → ℝ) (source sink : V)
    (hf : Feasible ends capacity source sink f) (hvalue : 0 < divergence ends f source) :
    Relation.ReflTransGen (PositiveStep ends f) source sink := by
  classical
  let cut : Finset V := Finset.univ.filter (Relation.ReflTransGen (PositiveStep ends f) source)
  have hmem : ∀ v, v ∈ cut ↔ Relation.ReflTransGen (PositiveStep ends f) source v := by
    intro v; simp [cut]
  by_contra hno
  have hs : source ∈ cut := (hmem _).mpr .refl
  have ht : sink ∉ cut := by simpa only [hmem] using hno
  have hclosed : ∀ u ∈ cut, ∀ v, PositiveStep ends f u v → v ∈ cut := by
    intro u hu v huv
    exact (hmem _).mpr (((hmem _).mp hu).tail huv)
  have hnonpos : divergence ends f source ≤ 0 := by
    rw [separating_cut_value ends capacity source sink f hf cut hs ht]
    exact Finset.sum_nonpos (fun e _ => positive_closed_edge_nonpos f cut hclosed e)
  exact (not_lt_of_ge hnonpos) hvalue

omit [DecidableEq E] in
/-- Positive source value therefore supplies a genuine compatible walk. -/
theorem positive_flow_walk (capacity f : E → ℝ) (source sink : V)
    (hf : Feasible ends capacity source sink f) (hvalue : 0 < divergence ends f source) :
    ∃ p : Walk ends source sink, Compatible f p :=
  positive_chain_walk f (positive_flow_chain capacity f source sink hf hvalue)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem compatible_nonzero_on_edges (f : E → ℝ) {u v : V}
    (p : Walk ends u v) (hp : Compatible f p) (e : E) (he : e ∈ p.edges) :
    f e ≠ 0 := by
  induction p with
  | nil => simp [Walk.edges] at he
  | cons edge h tail ih =>
      rcases hp with ⟨hstep, htail⟩
      simp only [Walk.edges, List.mem_cons] at he
      rcases he with rfl | he
      · rcases hstep with hstep | hstep
        · exact ne_of_gt hstep.2
        · exact ne_of_lt hstep.2
      · exact ih htail he

omit [Fintype V] in
/-- The signed multiplicity direction obeys conservation at every interior
vertex, even for walks with repeated edges and vertices. -/
theorem compatible_walk_divergence (f : E → ℝ) {u v : V}
    (p : Walk ends u v) (hp : Compatible f p) (w : V) :
    divergence ends (walkDirection f p) w =
      (if u = w then 1 else 0) - (if v = w then 1 else 0) := by
  classical
  induction p with
  | nil => simp [walkDirection, Walk.edges, divergence]
  | @cons u z v edge h tail ih =>
      rcases hp with ⟨hstep, htail⟩
      have hdir : walkDirection f (.cons edge h tail) =
          fun e => walkDirection f tail e + singleFlow edge (flowSign f edge) e := by
        funext e
        by_cases heq : e = edge
        · subst e
          simp [walkDirection, Walk.edges, List.count_cons, singleFlow, Nat.cast_add]
          ring
        · simp [walkDirection, Walk.edges, List.count_cons, singleFlow, heq, Ne.symm heq]
      rw [hdir, divergence_add, ih htail, divergence_singleFlow]
      rcases hstep with hstep | hstep
      · simp only [flowSign, if_pos hstep.2, incidence, hstep.1]
        ring
      · have hn : ¬0 < f edge := not_lt_of_ge hstep.2.le
        simp only [flowSign, if_neg hn, incidence, hstep.1]
        ring

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem abs_walkDirection (f : E → ℝ) {u v : V} (p : Walk ends u v) (e : E) :
    |walkDirection f p e| = (p.edges.count e : ℝ) := by
  unfold walkDirection flowSign
  split_ifs <;> simp

omit [Fintype V] in
theorem compatible_walk_edges_nonempty (f : E → ℝ) {u v : V}
    (p : Walk ends u v) (hp : Compatible f p) (huv : u ≠ v) : p.edges ≠ [] := by
  intro hempty
  have hdiv := compatible_walk_divergence f p hp u
  have hzero : walkDirection f p = fun _ => 0 := by
    funext e
    simp [walkDirection, hempty]
  rw [hzero] at hdiv
  simp [divergence, Ne.symm huv] at hdiv

omit [Fintype V] in
/-- A nonempty compatible walk has a positive bottleneck. All occurrence
loads fit, and at least one used edge attains capacity exactly. -/
theorem compatible_walk_bottleneck (f : E → ℝ) {u v : V}
    (p : Walk ends u v) (hp : Compatible f p) (huv : u ≠ v) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ e, δ * (p.edges.count e : ℝ) ≤ |f e|) ∧
      ∃ edge, f edge ≠ 0 ∧ δ * (p.edges.count edge : ℝ) = |f edge| := by
  classical
  let used := p.edges.toFinset
  have hused : used.Nonempty := by
    exact (List.toFinset_nonempty_iff _).mpr (compatible_walk_edges_nonempty f p hp huv)
  let ratio : E → ℝ := fun e => |f e| / (p.edges.count e : ℝ)
  have hpos : ∀ e ∈ used, 0 < ratio e := by
    intro e he
    have hemem : e ∈ p.edges := by simpa [used] using he
    exact div_pos (abs_pos.mpr (compatible_nonzero_on_edges f p hp e hemem))
      (by exact_mod_cast List.count_pos_iff.mpr hemem)
  let δ := used.inf' hused ratio
  have hδ : 0 < δ := (Finset.lt_inf'_iff hused).mpr hpos
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ used
    · have hcount : 0 < (p.edges.count e : ℝ) := by
        exact_mod_cast List.count_pos_iff.mpr (show e ∈ p.edges by simpa [used] using he)
      exact (le_div_iff₀ hcount).mp (Finset.inf'_le ratio he)
    · have hcount : p.edges.count e = 0 :=
        List.count_eq_zero.mpr (by simpa [used] using he)
      simp [hcount]
  · obtain ⟨edge, he, heq⟩ := Finset.exists_mem_eq_inf' hused ratio
    have hemem : edge ∈ p.edges := by simpa [used] using he
    refine ⟨edge, compatible_nonzero_on_edges f p hp edge hemem, ?_⟩
    have hcount : 0 < (p.edges.count edge : ℝ) := by exact_mod_cast List.count_pos_iff.mpr hemem
    change δ * (p.edges.count edge : ℝ) = |f edge|
    rw [show δ = ratio edge from heq]
    exact div_mul_cancel₀ _ (ne_of_gt hcount)

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Subtraction of a compatible walk leaves exactly the unused absolute
edge flow, without a hidden cancellation or multiplicity loss. -/
theorem subtract_walk_abs (f : E → ℝ) {u v : V} (p : Walk ends u v)
    (δ : ℝ)
    (hload : ∀ e, δ * (p.edges.count e : ℝ) ≤ |f e|) (e : E) :
    |f e - δ * walkDirection f p e| = |f e| - δ * (p.edges.count e : ℝ) := by
  unfold walkDirection flowSign
  by_cases hf : 0 < f e
  · rw [if_pos hf, one_mul, abs_of_pos hf]
    rw [abs_of_nonneg (by linarith [hload e, abs_of_pos hf])]
  · rw [if_neg hf, neg_one_mul, abs_of_nonpos (le_of_not_gt hf)]
    rw [abs_of_nonpos (by linarith [hload e, abs_of_nonpos (le_of_not_gt hf)])]
    ring

/-- The actual finite support of a flow. -/
noncomputable def flowSupport (f : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => f e ≠ 0)

omit [Fintype V] [DecidableEq E] in
theorem divergence_sub (f g : E → ℝ) (w : V) :
    divergence ends (fun e => f e - g e) w = divergence ends f w - divergence ends g w := by
  simp [divergence, mul_sub, Finset.sum_sub_distrib]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem subtract_walk_sign (f : E → ℝ) {u v : V} (p : Walk ends u v)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hload : ∀ e, δ * (p.edges.count e : ℝ) ≤ |f e|) (e : E) :
    (0 < f e - δ * walkDirection f p e → 0 < f e) ∧
      (f e - δ * walkDirection f p e < 0 → f e < 0) := by
  unfold walkDirection flowSign
  by_cases hf : 0 < f e
  · rw [if_pos hf, one_mul]
    refine ⟨fun _ => hf, ?_⟩
    intro hnegative
    have hle := hload e
    rw [abs_of_pos hf] at hle
    linarith
  · rw [if_neg hf, neg_one_mul]
    have hle := hload e
    rw [abs_of_nonpos (le_of_not_gt hf)] at hle
    have hnonneg := mul_nonneg hδ (Nat.cast_nonneg (p.edges.count e))
    constructor <;> intro h <;> linarith

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Every walk following a smaller flow also follows the original flow
when the smaller flow preserves nonzero edge signs. -/
theorem compatible_of_sign_preserved (f g : E → ℝ)
    (hsign : ∀ e, (0 < g e → 0 < f e) ∧ (g e < 0 → f e < 0))
    {u v : V} (p : Walk ends u v) (hp : Compatible g p) : Compatible f p := by
  induction p with
  | nil => trivial
  | cons edge h tail ih =>
      refine ⟨?_, ih hp.2⟩
      rcases hp.1 with hstep | hstep
      · exact Or.inl ⟨hstep.1, (hsign edge).1 hstep.2⟩
      · exact Or.inr ⟨hstep.1, (hsign edge).2 hstep.2⟩

/-- Strip a positive walk until either all source value is removed or an
actual nonzero edge disappears. This is the termination step for finite
real-capacity flow decomposition. -/
theorem strip_positive_walk (capacity f : E → ℝ) (source sink : V)
    (hst : source ≠ sink) (hf : Feasible ends capacity source sink f)
    (hvalue : 0 < divergence ends f source) :
    ∃ (p : Walk ends source sink) (δ : ℝ) (g : E → ℝ),
      Compatible f p ∧ 0 < δ ∧ δ ≤ divergence ends f source ∧
      Feasible ends capacity source sink g ∧
      divergence ends g source = divergence ends f source - δ ∧
      (∀ e, |g e| = |f e| - δ * (p.edges.count e : ℝ)) ∧
      (∀ e, (0 < g e → 0 < f e) ∧ (g e < 0 → f e < 0)) ∧
      (δ = divergence ends f source ∨ (flowSupport g).card < (flowSupport f).card) := by
  classical
  obtain ⟨p, hp⟩ := positive_flow_walk capacity f source sink hf hvalue
  obtain ⟨b, hb, hload, edge, hedge, hsat⟩ := compatible_walk_bottleneck f p hp hst
  let δ := min b (divergence ends f source)
  let g : E → ℝ := fun e => f e - δ * walkDirection f p e
  have hδ : 0 < δ := lt_min hb hvalue
  have hδb : δ ≤ b := min_le_left _ _
  have hδval : δ ≤ divergence ends f source := min_le_right _ _
  have hδload : ∀ e, δ * (p.edges.count e : ℝ) ≤ |f e| := by
    intro e
    exact (mul_le_mul_of_nonneg_right hδb (Nat.cast_nonneg _)).trans (hload e)
  have habs : ∀ e, |g e| = |f e| - δ * (p.edges.count e : ℝ) :=
    fun e => subtract_walk_abs f p δ hδload e
  have habsle : ∀ e, |g e| ≤ |f e| := by
    intro e
    rw [habs]
    exact sub_le_self _ (mul_nonneg hδ.le (Nat.cast_nonneg _))
  have hgdiv : ∀ w, divergence ends g w = divergence ends f w - δ *
      ((if source = w then 1 else 0) - (if sink = w then 1 else 0)) := by
    intro w
    dsimp only [g]
    rw [divergence_sub, divergence_smul, compatible_walk_divergence f p hp]
  have hg : Feasible ends capacity source sink g := by
    refine ⟨?_, ?_⟩
    · intro e
      exact abs_le.mp ((habsle e).trans (abs_le.mpr (hf.1 e)))
    · intro w hws hwt
      rw [hgdiv, hf.2 w hws hwt]
      simp [Ne.symm hws, Ne.symm hwt]
  refine ⟨p, δ, g, hp, hδ, hδval, hg, ?_, habs,
    fun e => subtract_walk_sign f p δ hδ.le hδload e, ?_⟩
  · rw [hgdiv]
    simp [Ne.symm hst]
  · by_cases hdone : δ = divergence ends f source
    · exact Or.inl hdone
    · right
      have hδeq : δ = b := by
        by_cases hbval : b ≤ divergence ends f source
        · exact min_eq_left hbval
        · exact (hdone (min_eq_right (le_of_lt (lt_of_not_ge hbval)))).elim
      have hgedge : g edge = 0 := by
        apply abs_eq_zero.mp
        rw [habs, hδeq, hsat, sub_self]
      have hsub : flowSupport g ⊆ flowSupport f := by
        intro e he
        simp only [flowSupport, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        intro hfe
        have hle := habsle e
        rw [hfe, abs_zero] at hle
        exact he (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub, ?_⟩
      intro heq
      have he : edge ∈ flowSupport f := by simp [flowSupport, hedge]
      rw [← heq] at he
      simp [flowSupport, hgedge] at he

/-- A finite family of actual weighted source-to-sink walks, with total
amount equal to the net source flow and occurrence loads bounded by `|f|`.
Unused circulation is allowed and does not affect the source value. -/
def HasWalkDecomposition (f : E → ℝ) (source sink : V) : Prop :=
  ∃ (n : ℕ) (walks : Fin n → Walk ends source sink) (amount : Fin n → ℝ),
    (∀ i, Compatible f (walks i)) ∧ (∀ i, 0 ≤ amount i) ∧
    (∑ i, amount i) = divergence ends f source ∧
    ∀ e, edgeLoad walks amount e ≤ |f e|

omit [Fintype V] in
theorem zero_value_decomposition (f : E → ℝ) (source sink : V)
    (hvalue : divergence ends f source = 0) : HasWalkDecomposition (ends := ends) f source sink := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · simpa using hvalue.symm
  · intro e; simp [edgeLoad]

/-- Finite walk decomposition for arbitrary real-capacity undirected flows.
Termination uses the number of nonzero original edges, not integral capacities. -/
theorem exists_walk_decomposition (capacity f : E → ℝ) (source sink : V)
    (hst : source ≠ sink) (hf : Feasible ends capacity source sink f)
    (hvalue : 0 ≤ divergence ends f source) : HasWalkDecomposition (ends := ends) f source sink := by
  classical
  have main : ∀ n : ℕ, ∀ f : E → ℝ, (flowSupport f).card = n →
      Feasible ends capacity source sink f → 0 ≤ divergence ends f source →
        HasWalkDecomposition (ends := ends) f source sink := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro f hcard hf hvalue
        by_cases hz : divergence ends f source = 0
        · exact zero_value_decomposition f source sink hz
        have hpos : 0 < divergence ends f source := lt_of_le_of_ne hvalue (Ne.symm hz)
        obtain ⟨p, δ, g, hp, hδ, hδvalue, hg, hgvalue, habs, hsign, hprogress⟩ :=
          strip_positive_walk capacity f source sink hst hf hpos
        have hrec : HasWalkDecomposition (ends := ends) g source sink := by
          rcases hprogress with hdone | hsmaller
          · apply zero_value_decomposition g source sink
            rw [hgvalue, hdone, sub_self]
          · exact ih (flowSupport g).card (by simpa [hcard] using hsmaller)
              g rfl hg (by rw [hgvalue]; exact sub_nonneg.mpr hδvalue)
        obtain ⟨k, walks, amount, hcompat, hamount, hsum, hload⟩ := hrec
        refine ⟨k + 1, Fin.cons p walks, Fin.cons δ amount, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases hp (fun j => ?_) i
          exact compatible_of_sign_preserved f g hsign (walks j) (hcompat j)
        · intro i
          exact Fin.cases hδ.le hamount i
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hsum, hgvalue]
          ring
        · intro e
          simp only [edgeLoad, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have he := hload e
          unfold edgeLoad at he
          rw [habs e] at he
          linarith
  exact main (flowSupport f).card f rfl hf hvalue

/-- The original edge set crossing a vertex cut. -/
noncomputable def seamEdges (cut : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => cutSign ends cut e ≠ 0)

omit [Fintype V] in
/-- A compatible walk through a saturated cut uses exactly one seam edge
occurrence. Its sign conservation proves this for arbitrary repeated walks. -/
theorem saturated_walk_seam_count (capacity f : E → ℝ) (source sink : V)
    (hcapacity : ∀ e, 0 ≤ capacity e)
    (hf : Feasible ends capacity source sink f) (cut : Finset V)
    (hs : source ∈ cut) (ht : sink ∉ cut)
    (heq : divergence ends f source = cutCapacity ends capacity cut)
    (p : Walk ends source sink) (hp : Compatible f p) :
    ∑ e ∈ seamEdges (ends := ends) cut, p.edges.count e = 1 := by
  classical
  have hsat := equal_value_cut_saturated ends capacity source sink f hf cut hs ht heq
  have hcoeff : ∀ e, cutSign ends cut e * walkDirection f p e =
      |cutSign ends cut e| * (p.edges.count e : ℝ) := by
    intro e
    by_cases hc : p.edges.count e = 0
    · simp [walkDirection, hc]
    have hnonzero := compatible_nonzero_on_edges f p hp e (List.count_pos_iff.mp (Nat.pos_of_ne_zero hc))
    have hsate := hsat e
    by_cases hu : (ends e).1 ∈ cut
    · by_cases hv : (ends e).2 ∈ cut
      · simp [cutSign, hu, hv]
      · have hfe : f e = capacity e := by simpa [cutSign, hu, hv] using hsate
        have hpos : 0 < f e := lt_of_le_of_ne (by rw [hfe]; exact hcapacity e) (Ne.symm hnonzero)
        simp [cutSign, walkDirection, flowSign, hu, hv, hpos]
    · by_cases hv : (ends e).2 ∈ cut
      · have hfe : -f e = capacity e := by simpa [cutSign, hu, hv] using hsate
        have hneg : ¬0 < f e := by linarith [hcapacity e]
        simp [cutSign, walkDirection, flowSign, hu, hv, hneg]
      · simp [cutSign, hu, hv]
  have hdiv : (∑ e, |cutSign ends cut e| * (p.edges.count e : ℝ)) = 1 := by
    simp only [← hcoeff]
    rw [← cut_divergence]
    simp_rw [compatible_walk_divergence f p hp]
    rw [Finset.sum_sub_distrib]
    simp [eq_comm, hs, ht]
  have hrewrite : (∑ e, |cutSign ends cut e| * (p.edges.count e : ℝ)) =
      ((∑ e ∈ seamEdges (ends := ends) cut, p.edges.count e : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    unfold seamEdges
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    unfold cutSign
    split_ifs <;> norm_num at *
  rw [hrewrite] at hdiv
  exact_mod_cast hdiv

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- A natural occurrence sum of one identifies a unique once-used edge. -/
theorem sum_counts_one_unique (seam : Finset E) (count : E → ℕ)
    (hsum : ∑ e ∈ seam, count e = 1) :
    ∃ crossing ∈ seam, ∀ e ∈ seam, count e = if crossing = e then 1 else 0 := by
  classical
  obtain ⟨crossing, hcross, hnonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ e ∈ seam, count e) ≠ 0 by omega)
  have hle : count crossing ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun e _ => Nat.zero_le (count e)) hcross
  have hcount : count crossing = 1 := by omega
  have hremaining : ∑ e ∈ seam.erase crossing, count e = 0 := by
    have hsplit := Finset.add_sum_erase seam count hcross
    rw [hsum, hcount] at hsplit
    omega
  refine ⟨crossing, hcross, fun e he => ?_⟩
  by_cases heq : crossing = e
  · simpa [heq] using hcount
  · rw [if_neg heq]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => Nat.zero_le (count e))).mp
      hremaining e (Finset.mem_erase.mpr ⟨Ne.symm heq, he⟩)

omit [Fintype V] in
/-- The exact once-crossing condition consumed by `PathFlowBound`. -/
theorem saturated_walk_once_crossing (capacity f : E → ℝ) (source sink : V)
    (hcapacity : ∀ e, 0 ≤ capacity e)
    (hf : Feasible ends capacity source sink f) (cut : Finset V)
    (hs : source ∈ cut) (ht : sink ∉ cut)
    (heq : divergence ends f source = cutCapacity ends capacity cut)
    (p : Walk ends source sink) (hp : Compatible f p) :
    ∃ crossing ∈ seamEdges (ends := ends) cut, ∀ e ∈ seamEdges (ends := ends) cut,
      p.edges.count e = if crossing = e then 1 else 0 :=
  sum_counts_one_unique _ _ (saturated_walk_seam_count capacity f source sink hcapacity hf cut hs ht heq p hp)

omit [Fintype V] [DecidableEq E] in
theorem cut_capacity_eq_seam_sum (capacity : E → ℝ) (cut : Finset V) :
    cutCapacity ends capacity cut = ∑ e ∈ seamEdges (ends := ends) cut, capacity e := by
  classical
  unfold cutCapacity seamEdges
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  unfold cutSign
  split_ifs <;> norm_num at *

/-- An arbitrary prescribed minimum cut has a capacity-feasible finite walk
family of full cut value. Each actual walk crosses the prescribed seam once.
Thus max-flow and this part of the seam decomposition are conclusions. -/
theorem exists_minimum_cut_walk_family (capacity : E → ℝ) (source sink : V)
    (hst : source ≠ sink) (hcapacity : ∀ e, 0 ≤ capacity e)
    (cut : Finset V) (hs : source ∈ cut) (ht : sink ∉ cut)
    (hminimum : ∀ other : Finset V, source ∈ other → sink ∉ other →
      cutCapacity ends capacity cut ≤ cutCapacity ends capacity other) :
    ∃ (n : ℕ) (walks : Fin n → Walk ends source sink) (amount : Fin n → ℝ)
      (crossing : Fin n → E),
      (∀ i, 0 ≤ amount i) ∧
      (∀ e, edgeLoad walks amount e ≤ capacity e) ∧
      (∑ e ∈ seamEdges (ends := ends) cut, capacity e) = ∑ i, amount i ∧
      (∀ i, crossing i ∈ seamEdges (ends := ends) cut) ∧
      (∀ i e, e ∈ seamEdges (ends := ends) cut →
        (walks i).edges.count e = if crossing i = e then 1 else 0) := by
  classical
  obtain ⟨f, mincut, hf, hms, hmt, hvalue, hmax, _⟩ :=
    exists_flow_eq_cut ends capacity source sink hst hcapacity
  have heq : divergence ends f source = cutCapacity ends capacity cut := by
    apply le_antisymm (flow_value_le_cut ends capacity source sink f hf cut hs ht)
    rw [hvalue]
    exact hminimum mincut hms hmt
  have hnonneg : 0 ≤ divergence ends f source := by
    have hz := hmax (fun _ => 0) (zero_feasible ends capacity source sink hcapacity)
    simpa [divergence] using hz
  obtain ⟨n, walks, amount, hcompat, hamount, hsum, hload⟩ :=
    exists_walk_decomposition capacity f source sink hst hf hnonneg
  have hcross : ∀ i, ∃ crossing ∈ seamEdges (ends := ends) cut,
      ∀ e ∈ seamEdges (ends := ends) cut, (walks i).edges.count e = if crossing = e then 1 else 0 :=
    fun i => saturated_walk_once_crossing capacity f source sink hcapacity hf cut hs ht heq
      (walks i) (hcompat i)
  choose crossing hcrossing hcounts using hcross
  refine ⟨n, walks, amount, crossing, hamount, ?_, ?_, hcrossing, hcounts⟩
  · intro e
    exact (hload e).trans (abs_le.mpr (hf.1 e))
  · rw [← cut_capacity_eq_seam_sum, ← heq, hsum]

/-- Edges whose two endpoints lie inside the cut. -/
noncomputable def interiorEdges (cut : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => (ends e).1 ∈ cut ∧ (ends e).2 ∈ cut)

/-- The inside endpoint of a crossing edge. -/
noncomputable def insideEndpoint (cut : Finset V) (e : E) : V :=
  if (ends e).1 ∈ cut then (ends e).1 else (ends e).2

omit [Fintype V] [DecidableEq E] in
theorem nonseam_step_membership (cut : Finset V) {u v : V} (e : E)
    (hstep : ends e = (u, v) ∨ ends e = (v, u))
    (hno : e ∉ seamEdges (ends := ends) cut) : (u ∈ cut ↔ v ∈ cut) := by
  classical
  rcases hstep with hstep | hstep <;>
    simp only [seamEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
      cutSign, hstep] at hno
  · by_cases hu : u ∈ cut <;> by_cases hv : v ∈ cut <;> simp_all
  · by_cases hu : u ∈ cut <;> by_cases hv : v ∈ cut <;> simp_all

omit [Fintype V] [DecidableEq E] in
/-- A walk starting outside and meeting no seam stays outside. In
particular none of its edge occurrences can be an interior edge. -/
theorem outside_walk_without_seam (cut : Finset V) {u v : V}
    (p : Walk ends u v) (hu : u ∉ cut)
    (hno : ∀ e ∈ p.edges, e ∉ seamEdges (ends := ends) cut) :
    v ∉ cut ∧ ∀ e ∈ p.edges, e ∉ interiorEdges (ends := ends) cut := by
  classical
  induction p with
  | nil => exact ⟨hu, by simp [Walk.edges]⟩
  | @cons u z v edge h tail ih =>
      have hzen : z ∉ cut := fun hz => hu ((nonseam_step_membership cut edge h
        (hno edge (by simp [Walk.edges]))).mpr hz)
      have htailno : ∀ e ∈ tail.edges, e ∉ seamEdges (ends := ends) cut :=
        fun e he => hno e (by simp [Walk.edges, he])
      obtain ⟨hvend, htail⟩ := ih hzen htailno
      refine ⟨hvend, ?_⟩
      intro e he
      simp only [Walk.edges, List.mem_cons] at he
      rcases he with rfl | he
      · rcases h with h | h <;> simp [interiorEdges, h, hu, hzen]
      · exact htail e he

omit [Fintype V] in
/-- Split an actual once-crossing walk immediately before its seam edge.
The inside part uses only interior edges; the outside part uses none. -/
theorem split_once_crossing_walk (cut : Finset V) {u v : V}
    (p : Walk ends u v) (hu : u ∈ cut) (hv : v ∉ cut) (crossing : E)
    (hcount : ∀ e ∈ seamEdges (ends := ends) cut,
      p.edges.count e = if crossing = e then 1 else 0) :
    ∃ (seam : V) (inside : Walk ends u seam) (outside : Walk ends seam v),
      p = inside.append outside ∧ seam = insideEndpoint (ends := ends) cut crossing ∧
      (∀ e ∈ inside.edges, e ∈ interiorEdges (ends := ends) cut) ∧
      (∀ e ∈ outside.edges, e ∉ interiorEdges (ends := ends) cut) := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons u z v edge h tail ih =>
      by_cases hz : z ∈ cut
      · have hedgeinner : edge ∈ interiorEdges (ends := ends) cut := by
          rcases h with h | h <;> simp [interiorEdges, h, hu, hz]
        have hedgeno : edge ∉ seamEdges (ends := ends) cut := by
          rcases h with h | h <;> simp [seamEdges, cutSign, h, hu, hz]
        have htailcount : ∀ e ∈ seamEdges (ends := ends) cut,
            tail.edges.count e = if crossing = e then 1 else 0 := by
          intro e he
          have hne : edge ≠ e := fun heq => hedgeno (heq ▸ he)
          simpa [Walk.edges, List.count_cons, hne] using hcount e he
        obtain ⟨seam, inside, outside, heq, hend, hinner, houter⟩ := ih hz hv htailcount
        refine ⟨seam, .cons edge h inside, outside, ?_, hend, ?_, houter⟩
        · rw [heq]; rfl
        · intro e he
          simp only [Walk.edges, List.mem_cons] at he
          rcases he with rfl | he
          · exact hedgeinner
          · exact hinner e he
      · have hedgeseam : edge ∈ seamEdges (ends := ends) cut := by
          rcases h with h | h <;> simp [seamEdges, cutSign, h, hu, hz]
        have hedgecross : crossing = edge := by
          have hc := hcount edge hedgeseam
          by_contra hne
          simp [Walk.edges, List.count_cons, hne] at hc
        have htailno : ∀ e ∈ tail.edges, e ∉ seamEdges (ends := ends) cut := by
          intro e he heseam
          have hc := hcount e heseam
          have hpos := List.count_pos_iff.mpr he
          by_cases heq : e = edge
          · subst e
            simp [Walk.edges, List.count_cons, hedgecross] at hc
            omega
          · simp [Walk.edges, List.count_cons, Ne.symm heq, hedgecross, heq] at hc
            omega
        have htailouter := (outside_walk_without_seam cut tail hz htailno).2
        refine ⟨u, .nil u, .cons edge h tail, rfl, ?_, ?_, ?_⟩
        · rw [hedgecross]
          rcases h with h | h <;> simp [insideEndpoint, h, hu, hz]
        · simp [Walk.edges]
        · intro e he
          simp only [Walk.edges, List.mem_cons] at he
          rcases he with rfl | he
          · rcases h with h | h <;> simp [interiorEdges, h, hu, hz]
          · exact htailouter e he

open ReflectedEntropy.PartitionContraction ReflectedEntropy.PermutationPartition
  ReflectedEntropy.PermutationLength in
/-- The unequal-block energy bound obtained from an actual finite min-cut.
For a graph with a single source and sink, the flow family and seam split
are now constructed, so this result has no supplied-flow hypothesis. -/
theorem unequal_block_energy_of_minimum_cut {α : Type*} [Fintype α] [DecidableEq α]
    (blocks : Setoid α) (label : V → Equiv.Perm α)
    (capacity : E → ℝ) (hcapacity : ∀ e, 0 ≤ capacity e)
    (source sink : V) (cut : Finset V) (hs : source ∈ cut) (ht : sink ∉ cut)
    (hminimum : ∀ other : Finset V, source ∈ other → sink ∉ other →
      cutCapacity ends capacity cut ≤ cutCapacity ends capacity other)
    (hin : blocks ≤ cyclePartition (label source)) (hout : label sink = 1) :
    partitionRank blocks * cutCapacity ends capacity cut +
      (∑ e ∈ interiorEdges (ends := ends) cut, capacity e * partitionDistance
        (cyclePartition (label (ends e).1) ⊔ blocks)
        (cyclePartition (label (ends e).2) ⊔ blocks)) +
      (∑ e ∈ seamEdges (ends := ends) cut, capacity e * partitionDistance
        (cyclePartition (label (insideEndpoint (ends := ends) cut e)) ⊔ blocks) blocks) ≤
      ∑ e, capacity e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
  classical
  have hst : source ≠ sink := fun h => ht (h ▸ hs)
  obtain ⟨n, walks, amount, crossing, hamount, hload, hvalue, hcross, hcount⟩ :=
    exists_minimum_cut_walk_family capacity source sink hst hcapacity cut hs ht hminimum
  have hsplits : ∀ i : Fin n, ∃ (seam : V) (inside : Walk ends source seam)
      (outside : Walk ends seam sink),
      walks i = inside.append outside ∧ seam = insideEndpoint (ends := ends) cut (crossing i) ∧
      (∀ e ∈ inside.edges, e ∈ interiorEdges (ends := ends) cut) ∧
      (∀ e ∈ outside.edges, e ∉ interiorEdges (ends := ends) cut) :=
    fun i => split_once_crossing_walk cut (walks i) hs ht (crossing i) (hcount i)
  choose seam inside outside heq hend hinner houter using hsplits
  have hload' : ∀ e, edgeLoad (fun i => (inside i).append (outside i)) amount e ≤ capacity e := by
    simpa only [← heq] using hload
  have hinterior : ∀ i e, e ∈ interiorEdges (ends := ends) cut →
      ((inside i).append (outside i)).edges.count e = (inside i).edges.count e := by
    intro i e he
    rw [Walk.edges_append, List.count_append]
    have hno : e ∉ (outside i).edges := fun hm => houter i e hm he
    rw [List.count_eq_zero.mpr hno, Nat.add_zero]
  have hcount' : ∀ i e, e ∈ seamEdges (ends := ends) cut →
      ((inside i).append (outside i)).edges.count e = if crossing i = e then 1 else 0 := by
    simpa only [← heq] using hcount
  have hcost := unequal_block_energy_of_saturated_walk_family blocks label
    (fun _ : Fin n => source) seam (fun _ => sink) inside outside amount capacity
    (fun e => partitionDistance (cyclePartition (label (insideEndpoint (ends := ends) cut e)) ⊔ blocks) blocks)
    (interiorEdges (ends := ends) cut) (seamEdges (ends := ends) cut) crossing hamount
    (fun _ => hin) (fun _ => hout) hload' hinner hinterior hcross hcount' hvalue
    (fun i => by rw [hend i])
  rw [← hvalue, ← cut_capacity_eq_seam_sum] at hcost
  exact hcost

#print axioms positive_chain_walk
#print axioms positive_closed_edge_nonpos
#print axioms positive_flow_chain
#print axioms positive_flow_walk
#print axioms compatible_nonzero_on_edges
#print axioms compatible_walk_divergence
#print axioms abs_walkDirection
#print axioms compatible_walk_edges_nonempty
#print axioms compatible_walk_bottleneck
#print axioms subtract_walk_abs
#print axioms divergence_sub
#print axioms subtract_walk_sign
#print axioms compatible_of_sign_preserved
#print axioms strip_positive_walk
#print axioms zero_value_decomposition
#print axioms exists_walk_decomposition
#print axioms saturated_walk_seam_count
#print axioms sum_counts_one_unique
#print axioms saturated_walk_once_crossing
#print axioms cut_capacity_eq_seam_sum
#print axioms exists_minimum_cut_walk_family
#print axioms nonseam_step_membership
#print axioms outside_walk_without_seam
#print axioms split_once_crossing_walk
#print axioms unequal_block_energy_of_minimum_cut

end ReflectedEntropy.FlowDecomposition
