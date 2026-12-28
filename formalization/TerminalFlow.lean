import FlowDecomposition

/-! # Actual walks and minimum cuts for multiple boundary terminals

Terminal contraction retains the original edge type and capacities. Contracted
walks are lifted to original walks between genuine boundary vertices, with edge
lists that are sublists of the contracted lists. Thus artificial identifications
cannot create extra original-edge capacity.
-/

namespace ReflectedEntropy.TerminalFlow
noncomputable section
open PathFlowBound FlowExistence FlowDecomposition
open scoped BigOperators

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Collapse each boundary terminal set to its chosen representative. -/
def contract (S T : Finset V) (s t : V) (v : V) : V :=
  if v ∈ S then s else if v ∈ T then t else v

/-- Edges keep their identities and orientations under terminal contraction. -/
def contractedEnds (ends : E → V × V) (S T : Finset V) (s t : V) (e : E) : V × V :=
  (contract S T s t (ends e).1, contract S T s t (ends e).2)

omit [Fintype V] [DecidableEq V] in
theorem representatives_ne (S T : Finset V) (hST : Disjoint S T) {s t : V}
    (hs : s ∈ S) (ht : t ∈ T) : s ≠ t := by
  intro h
  exact Finset.disjoint_left.mp hST hs (h ▸ ht)

omit [Fintype V] in
theorem contract_eq_source (S T : Finset V) (hST : Disjoint S T) {s t : V}
    (hs : s ∈ S) (ht : t ∈ T) (v : V) : contract S T s t v = s ↔ v ∈ S := by
  have hst := representatives_ne S T hST hs ht
  by_cases hvS : v ∈ S
  · simp [contract, hvS]
  · by_cases hvT : v ∈ T
    · simp [contract, hvS, hvT, Ne.symm hst]
    · simp only [contract, hvS, hvT, ↓reduceIte, iff_false]
      intro h
      exact hvS (h ▸ hs)

omit [Fintype V] in
theorem contract_eq_sink (S T : Finset V) (hST : Disjoint S T) {s t : V}
    (hs : s ∈ S) (ht : t ∈ T) (v : V) : contract S T s t v = t ↔ v ∈ T := by
  have hst := representatives_ne S T hST hs ht
  by_cases hvS : v ∈ S
  · have hvT : v ∉ T := Finset.disjoint_left.mp hST hvS
    simp [contract, hvS, hvT, hst]
  · by_cases hvT : v ∈ T
    · simp [contract, hvS, hvT]
    · simp only [contract, hvS, hvT, ↓reduceIte, iff_false]
      intro h
      exact hvT (h ▸ ht)

omit [Fintype V] in
theorem contract_outside (S T : Finset V) (s t v : V) (hvS : v ∉ S) (hvT : v ∉ T) :
    contract S T s t v = v := by simp [contract, hvS, hvT]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A contracted boundary-to-boundary walk contains a genuine original boundary
walk; each retained edge occurs no more often than in the original list. -/
theorem lift_contracted_walk (ends : E → V × V) (S T : Finset V)
    (hST : Disjoint S T) {s t : V} (hs : s ∈ S) (ht : t ∈ T)
    (p : Walk (contractedEnds ends S T s t) s t) :
    ∃ (a b : V) (q : Walk ends a b), a ∈ S ∧ b ∈ T ∧ q.edges.Sublist p.edges := by
  let c := contract S T s t
  have hcS : ∀ v, c v = s ↔ v ∈ S := contract_eq_source S T hST hs ht
  have hcT : ∀ v, c v = t ↔ v ∈ T := contract_eq_sink S T hST hs ht
  have aux : ∀ {u v : V} (p : Walk (contractedEnds ends S T s t) u v), v = t →
      ∃ (a b : V) (q : Walk ends a b), (a ∈ S ∨ c a = u) ∧ b ∈ T ∧
        q.edges.Sublist p.edges := by
    intro u v p
    induction p with
    | nil u =>
      intro hut
      subst u
      exact ⟨t, t, .nil t, Or.inr ((hcT t).2 ht), ht, List.Sublist.refl _⟩
    | @cons u v w e hedge tail ih =>
      intro hwt
      obtain ⟨a, b, q, ha, hb, hsub⟩ := ih hwt
      by_cases haS : a ∈ S
      · exact ⟨a, b, q, Or.inl haS, hb, hsub.cons e⟩
      have hca : c a = v := ha.resolve_left haS
      have he : ∃ x y : V, (ends e = (x, y) ∨ ends e = (y, x)) ∧ c x = u ∧ c y = v := by
        rcases hedge with h | h
        · exact ⟨(ends e).1, (ends e).2, Or.inl (Prod.eta _), congrArg Prod.fst h, congrArg Prod.snd h⟩
        · exact ⟨(ends e).2, (ends e).1, Or.inr (Prod.eta _), congrArg Prod.snd h, congrArg Prod.fst h⟩
      obtain ⟨x, y, he, hx, hy⟩ := he
      by_cases hyT : y ∈ T
      · exact ⟨x, y, .cons e he (.nil y), Or.inr hx, hyT,
          (List.nil_sublist _).cons₂ e⟩
      by_cases hyS : y ∈ S
      · have haS' : a ∈ S := (hcS a).1 (hca.trans (hy.symm.trans ((hcS y).2 hyS)))
        exact ⟨a, b, q, Or.inl haS', hb, hsub.cons e⟩
      have haT : a ∉ T := by
        intro haT
        exact hyT ((hcT y).1 (hy.trans (hca.symm.trans ((hcT a).2 haT))))
      have hya : y = a := by
        have hcy := contract_outside S T s t y hyS hyT
        have hcoa := contract_outside S T s t a haS haT
        exact hcy.symm.trans (hy.trans (hca.symm.trans hcoa))
      subst y
      exact ⟨x, b, .cons e he q, Or.inr hx, hb, hsub.cons₂ e⟩
  obtain ⟨a, b, q, ha, hb, hsub⟩ := aux p rfl
  exact ⟨a, b, q, ha.elim id ((hcS a).1), hb, hsub⟩

omit [Fintype V] in
/-- Contraction preserves every edge's membership across a terminal-separating cut. -/
theorem contract_mem_cut (S T W : Finset V) {s t : V} (hs : s ∈ S) (ht : t ∈ T)
    (hSW : S ⊆ W) (hTW : Disjoint T W) (v : V) :
    contract S T s t v ∈ W ↔ v ∈ W := by
  by_cases hvS : v ∈ S
  · simp [contract, hvS, hSW hs, hSW hvS]
  · by_cases hvT : v ∈ T
    · have htW : t ∉ W := Finset.disjoint_left.mp hTW ht
      have hvW : v ∉ W := Finset.disjoint_left.mp hTW hvT
      simp [contract, hvS, hvT, htW, hvW]
    · simp [contract, hvS, hvT]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem contracted_cutSign (ends : E → V × V) (S T W : Finset V) {s t : V}
    (hs : s ∈ S) (ht : t ∈ T) (hSW : S ⊆ W) (hTW : Disjoint T W) (e : E) :
    cutSign (contractedEnds ends S T s t) W e = cutSign ends W e := by
  simp only [cutSign, contractedEnds, contract_mem_cut S T W hs ht hSW hTW]

omit [Fintype V] [DecidableEq E] in
theorem contracted_cutCapacity (ends : E → V × V) (capacity : E → ℝ)
    (S T W : Finset V) {s t : V} (hs : s ∈ S) (ht : t ∈ T)
    (hSW : S ⊆ W) (hTW : Disjoint T W) :
    cutCapacity (contractedEnds ends S T s t) capacity W = cutCapacity ends capacity W := by
  simp only [cutCapacity, contracted_cutSign ends S T W hs ht hSW hTW]

/-- Pullback of any contracted cut is an actual cut separating all boundary terminals. -/
def pullbackCut (S T : Finset V) (s t : V) (W : Finset V) : Finset V :=
  Finset.univ.filter (fun v => contract S T s t v ∈ W)

omit [DecidableEq E] in
theorem cutCapacity_pullback (ends : E → V × V) (capacity : E → ℝ)
    (S T W : Finset V) (s t : V) :
    cutCapacity ends capacity (pullbackCut S T s t W) =
      cutCapacity (contractedEnds ends S T s t) capacity W := by
  simp only [cutCapacity, cutSign, pullbackCut, contractedEnds, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq E] in
theorem minimum_cut_contracts (ends : E → V × V) (capacity : E → ℝ)
    (S T W : Finset V) (hST : Disjoint S T) {s t : V} (hs : s ∈ S) (ht : t ∈ T)
    (hSW : S ⊆ W) (hTW : Disjoint T W)
    (hmin : ∀ Z : Finset V, S ⊆ Z → Disjoint T Z →
      cutCapacity ends capacity W ≤ cutCapacity ends capacity Z) :
    ∀ Z : Finset V, s ∈ Z → t ∉ Z →
      cutCapacity (contractedEnds ends S T s t) capacity W ≤
        cutCapacity (contractedEnds ends S T s t) capacity Z := by
  intro Z hsZ htZ
  rw [contracted_cutCapacity ends capacity S T W hs ht hSW hTW]
  rw [← cutCapacity_pullback ends capacity S T Z s t]
  apply hmin
  · intro v hv
    simp only [pullbackCut, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [contract, hv, ↓reduceIte] using hsZ
  · apply Finset.disjoint_left.mpr
    intro v hvT hvZ
    have hvS : v ∉ S := fun hvS => Finset.disjoint_left.mp hST hvS hvT
    simp only [pullbackCut, Finset.mem_filter, Finset.mem_univ, true_and,
      contract, hvS, hvT, ↓reduceIte] at hvZ
    exact htZ hvZ


omit [Fintype V] [DecidableEq E] in
/-- Every actual walk across a cut contains an actual crossing edge. -/
theorem walk_contains_seam (ends : E → V × V) (W : Finset V) {a b : V}
    (p : Walk ends a b) (ha : a ∈ W) (hb : b ∉ W) :
    ∃ e, e ∈ p.edges ∧ e ∈ seamEdges (ends := ends) W := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b e h tail ih =>
    by_cases hc : c ∈ W
    · obtain ⟨k, hk, hseam⟩ := ih hc hb
      exact ⟨k, List.mem_cons_of_mem _ hk, hseam⟩
    · refine ⟨e, by simp [Walk.edges], ?_⟩
      rcases h with h | h <;> simp [seamEdges, cutSign, h, ha, hc]

omit [Fintype V] in
/-- A retained crossing subwalk keeps the unique crossing edge and its exact multiplicity. -/
theorem sublist_once_crossing {W' : Type*} {ends' : E → W' × W'}
    (ends : E → V × V) (W : Finset V) {a b : V} {s t : W'}
    (p : Walk ends' s t) (q : Walk ends a b) (ha : a ∈ W) (hb : b ∉ W)
    (hsub : q.edges.Sublist p.edges) (crossing : E)
    (hcount : ∀ e ∈ seamEdges (ends := ends) W,
      p.edges.count e = if crossing = e then 1 else 0) :
    ∀ e ∈ seamEdges (ends := ends) W,
      q.edges.count e = if crossing = e then 1 else 0 := by
  obtain ⟨k, hk, hkseam⟩ := walk_contains_seam ends W q ha hb
  have hkpos : 0 < q.edges.count k := List.count_pos_iff.mpr hk
  have hkle := List.Sublist.count_le k hsub
  rw [hcount k hkseam] at hkle
  have hkc : crossing = k := by
    by_contra hne
    simp only [if_neg hne] at hkle
    omega
  have hcpos : 0 < q.edges.count crossing := hkc.symm ▸ hkpos
  intro e he
  have hle := List.Sublist.count_le e hsub
  rw [hcount e he] at hle
  by_cases hc : crossing = e
  · subst e
    simp only [ite_true] at hle ⊢
    omega
  · simp only [if_neg hc] at hle ⊢
    omega

omit [Fintype V] [DecidableEq E] in
theorem contracted_seamEdges (ends : E → V × V) (S T W : Finset V) {s t : V}
    (hs : s ∈ S) (ht : t ∈ T) (hSW : S ⊆ W) (hTW : Disjoint T W) :
    seamEdges (ends := contractedEnds ends S T s t) W = seamEdges (ends := ends) W := by
  simp only [seamEdges, contracted_cutSign ends S T W hs ht hSW hTW]

/-- Actual capacity-feasible paths between possibly many distinct boundary terminals,
with exact saturation at every edge of the chosen minimum cut. -/
theorem exists_terminal_minimum_cut_walk_family (ends : E → V × V)
    (capacity : E → ℝ) (hcapacity : ∀ e, 0 ≤ capacity e)
    (S T W : Finset V) (hST : Disjoint S T) {s t : V} (hs : s ∈ S) (ht : t ∈ T)
    (hSW : S ⊆ W) (hTW : Disjoint T W)
    (hmin : ∀ Z : Finset V, S ⊆ Z → Disjoint T Z →
      cutCapacity ends capacity W ≤ cutCapacity ends capacity Z) :
    ∃ (n : ℕ) (start finish : Fin n → V)
      (walks : (i : Fin n) → Walk ends (start i) (finish i))
      (amount : Fin n → ℝ) (crossing : Fin n → E),
      (∀ i, start i ∈ S) ∧ (∀ i, finish i ∈ T) ∧ (∀ i, 0 ≤ amount i) ∧
      (∀ e, edgeLoad walks amount e ≤ capacity e) ∧
      (∑ e ∈ seamEdges (ends := ends) W, capacity e) = ∑ i, amount i ∧
      (∀ i, crossing i ∈ seamEdges (ends := ends) W) ∧
      (∀ i e, e ∈ seamEdges (ends := ends) W →
        (walks i).edges.count e = if crossing i = e then 1 else 0) := by
  obtain ⟨n, p, amount, crossing, hamount, hload, hvalue, hcross, hcount⟩ :=
    exists_minimum_cut_walk_family (ends := contractedEnds ends S T s t)
      capacity s t (representatives_ne S T hST hs ht) hcapacity W (hSW hs)
      (Finset.disjoint_left.mp hTW ht)
      (minimum_cut_contracts ends capacity S T W hST hs ht hSW hTW hmin)
  have hlifts := fun i : Fin n => lift_contracted_walk ends S T hST hs ht (p i)
  choose start finish walks hstart hfinish hsub using hlifts
  have hseam := contracted_seamEdges ends S T W hs ht hSW hTW
  rw [hseam] at hvalue hcross hcount
  refine ⟨n, start, finish, walks, amount, crossing, hstart, hfinish, hamount, ?_, hvalue, hcross, ?_⟩
  · intro e
    apply le_trans _ (hload e)
    unfold edgeLoad
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (List.Sublist.count_le e (hsub i))) (hamount i)
  · intro i
    exact sublist_once_crossing ends W (p i) (walks i) (hSW (hstart i))
      (Finset.disjoint_left.mp hTW (hfinish i)) (hsub i) (crossing i) (hcount i)

open PartitionContraction PermutationPartition PermutationLength in
/-- The unequal-block network energy bound with arbitrarily many genuine boundary
terminals. Distinct inside terminal permutations need only contain the fixed blocks. -/
theorem terminal_unequal_block_energy_of_minimum_cut {α : Type*} [Fintype α] [DecidableEq α]
    (ends : E → V × V) (blocks : Setoid α) (label : V → Equiv.Perm α)
    (capacity : E → ℝ) (hcapacity : ∀ e, 0 ≤ capacity e)
    (S T W : Finset V) (hST : Disjoint S T) {s t : V} (hs : s ∈ S) (ht : t ∈ T)
    (hSW : S ⊆ W) (hTW : Disjoint T W)
    (hmin : ∀ Z : Finset V, S ⊆ Z → Disjoint T Z →
      cutCapacity ends capacity W ≤ cutCapacity ends capacity Z)
    (hin : ∀ a ∈ S, blocks ≤ cyclePartition (label a))
    (hout : ∀ b ∈ T, label b = 1) :
    partitionRank blocks * cutCapacity ends capacity W +
      (∑ e ∈ interiorEdges (ends := ends) W, capacity e * partitionDistance
        (cyclePartition (label (ends e).1) ⊔ blocks)
        (cyclePartition (label (ends e).2) ⊔ blocks)) +
      (∑ e ∈ seamEdges (ends := ends) W, capacity e * partitionDistance
        (cyclePartition (label (insideEndpoint (ends := ends) W e)) ⊔ blocks) blocks) ≤
      ∑ e, capacity e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
  obtain ⟨n, start, finish, walks, amount, crossing, hstart, hfinish,
      hamount, hload, hvalue, hcross, hcount⟩ :=
    exists_terminal_minimum_cut_walk_family ends capacity hcapacity S T W hST hs ht hSW hTW hmin
  have hsplits : ∀ i : Fin n, ∃ (seam : V) (inside : Walk ends (start i) seam)
      (outside : Walk ends seam (finish i)),
      walks i = inside.append outside ∧ seam = insideEndpoint (ends := ends) W (crossing i) ∧
      (∀ e ∈ inside.edges, e ∈ interiorEdges (ends := ends) W) ∧
      (∀ e ∈ outside.edges, e ∉ interiorEdges (ends := ends) W) :=
    fun i => split_once_crossing_walk W (walks i) (hSW (hstart i))
      (Finset.disjoint_left.mp hTW (hfinish i)) (crossing i) (hcount i)
  choose seam inside outside heq hend hinner houter using hsplits
  have hload' : ∀ e, edgeLoad (fun i => (inside i).append (outside i)) amount e ≤ capacity e := by
    simpa only [← heq] using hload
  have hinterior : ∀ i e, e ∈ interiorEdges (ends := ends) W →
      ((inside i).append (outside i)).edges.count e = (inside i).edges.count e := by
    intro i e he
    rw [Walk.edges_append, List.count_append]
    have hno : e ∉ (outside i).edges := fun hm => houter i e hm he
    rw [List.count_eq_zero.mpr hno, Nat.add_zero]
  have hcount' : ∀ i e, e ∈ seamEdges (ends := ends) W →
      ((inside i).append (outside i)).edges.count e = if crossing i = e then 1 else 0 := by
    simpa only [← heq] using hcount
  have hcost := unequal_block_energy_of_saturated_walk_family blocks label
    start seam finish inside outside amount capacity
    (fun e => partitionDistance (cyclePartition (label (insideEndpoint (ends := ends) W e)) ⊔ blocks) blocks)
    (interiorEdges (ends := ends) W) (seamEdges (ends := ends) W) crossing hamount
    (fun i => hin _ (hstart i)) (fun i => hout _ (hfinish i)) hload' hinner hinterior
    hcross hcount' hvalue (fun i => by rw [hend i])
  rw [← hvalue, ← cut_capacity_eq_seam_sum] at hcost
  exact hcost

#print axioms walk_contains_seam
#print axioms sublist_once_crossing
#print axioms contracted_seamEdges
#print axioms exists_terminal_minimum_cut_walk_family
#print axioms terminal_unequal_block_energy_of_minimum_cut

#print axioms representatives_ne
#print axioms contract_eq_source
#print axioms contract_eq_sink
#print axioms contract_outside
#print axioms lift_contracted_walk
#print axioms contract_mem_cut
#print axioms contracted_cutSign
#print axioms contracted_cutCapacity
#print axioms cutCapacity_pullback
#print axioms minimum_cut_contracts

end
end ReflectedEntropy.TerminalFlow
