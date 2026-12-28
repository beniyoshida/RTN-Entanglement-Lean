import TerminalFlow

/-! # Quotient perimeter and internal-flow charges

The amputated wedge labels are actual finite partitions. Its perimeter charge
uses the local active/inactive partition facts; its internal charge uses an
actual multi-terminal minimum-cut walk family on the original graph restricted
to the active set. The two edge charges are proved disjoint edge by edge.
-/

namespace ReflectedEntropy.QuotientCut
noncomputable section
open PathFlowBound FlowExistence FlowDecomposition TerminalFlow
open PartitionContraction PermutationPartition PermutationLength
open scoped BigOperators

variable {V E α : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype α]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype α] in
theorem partitionDistance_symm (p q : Setoid α) : partitionDistance p q = partitionDistance q p := by
  unfold partitionDistance
  rw [sup_comm p q]
  ring

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem partitionDistance_nonneg (p q : Setoid α) : 0 ≤ partitionDistance p q := by
  rw [← rankDistance_eq_partitionDistance]
  exact rankDistance_nonneg _ partitionRank_monotone p q

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The actual partition distance telescopes along every original-edge walk. -/
theorem walk_partition_triangle (ends : E → V × V) (label : V → Setoid α)
    {a b : V} (p : Walk ends a b) :
    partitionDistance (label a) (label b) ≤
      p.cost (fun e => partitionDistance (label (ends e).1) (label (ends e).2)) := by
  induction p with
  | nil => simp [partitionDistance_self]
  | @cons a c b e h tail ih =>
    have he : partitionDistance (label a) (label c) =
        partitionDistance (label (ends e).1) (label (ends e).2) := by
      rcases h with h | h <;> simp [h, partitionDistance_symm]
    exact (partitionDistance_triangle (label a) (label c) (label b)).trans
      (by simpa only [Walk.cost_cons, he] using add_le_add_left ih (partitionDistance (label a) (label c)))

/-- A genuine multi-terminal minimum cut pays the distance between fixed boundary partitions. -/
theorem partition_energy_ge_terminal_cut (ends : E → V × V) (capacity : E → ℝ)
    (hcapacity : ∀ e, 0 ≤ capacity e) (label : V → Setoid α) (qA qB : Setoid α)
    (A B D : Finset V) (hAB : Disjoint A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hAD : A ⊆ D) (hBD : Disjoint B D)
    (hmin : ∀ Z : Finset V, A ⊆ Z → Disjoint B Z →
      cutCapacity ends capacity D ≤ cutCapacity ends capacity Z)
    (hA : ∀ v ∈ A, label v = qA) (hB : ∀ v ∈ B, label v = qB) :
    partitionDistance qA qB * cutCapacity ends capacity D ≤
      ∑ e, capacity e * partitionDistance (label (ends e).1) (label (ends e).2) := by
  obtain ⟨n, start, finish, walks, amount, crossing, hstart, hfinish,
      hamount, hload, hvalue, _, _⟩ :=
    exists_terminal_minimum_cut_walk_family ends capacity hcapacity A B D hAB ha hb hAD hBD hmin
  have hpaths : ∀ i : Fin n, partitionDistance qA qB ≤
      (walks i).cost (fun e => partitionDistance (label (ends e).1) (label (ends e).2)) := by
    intro i
    have h := walk_partition_triangle ends label (walks i)
    rwa [hA _ (hstart i), hB _ (hfinish i)] at h
  have h := weighted_walk_lower_bound walks amount capacity
    (fun e => partitionDistance (label (ends e).1) (label (ends e).2))
    (fun _ => partitionDistance qA qB) hamount hload (fun e => partitionDistance_nonneg _ _) hpaths
  rw [← Finset.sum_mul, mul_comm, ← hvalue, ← cut_capacity_eq_seam_sum] at h
  exact h

/-- Outside the wedge the quotient partition is replaced by the fixed block partition. -/
def amputated (W : Finset V) (blocks : Setoid α) (q : V → Setoid α) (v : V) : Setoid α :=
  if v ∈ W then q v else blocks

/-- Original capacities restricted to edges with both endpoints in the active set. -/
def internalCapacity (ends : E → V × V) (capacity : E → ℝ) (U : Finset V) (e : E) : ℝ :=
  if (ends e).1 ∈ U ∧ (ends e).2 ∈ U then capacity e else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem internalCapacity_nonneg (ends : E → V × V) (capacity : E → ℝ) (U : Finset V)
    (hcapacity : ∀ e, 0 ≤ capacity e) (e : E) : 0 ≤ internalCapacity ends capacity U e := by
  unfold internalCapacity
  split_ifs
  · exact hcapacity e
  · exact le_rfl

omit [Fintype V] [DecidableEq E] [Fintype α] in
/-- Exact accounting of amputated energy as inside energy plus full seam energy. -/
theorem amputated_energy_eq (ends : E → V × V) (capacity : E → ℝ) (W : Finset V)
    (blocks : Setoid α) (q : V → Setoid α) :
    (∑ e, capacity e * partitionDistance
      (amputated W blocks q (ends e).1) (amputated W blocks q (ends e).2)) =
    (∑ e ∈ interiorEdges (ends := ends) W, capacity e * partitionDistance (q (ends e).1) (q (ends e).2)) +
      ∑ e ∈ seamEdges (ends := ends) W, capacity e * partitionDistance
        (q (insideEndpoint (ends := ends) W e)) blocks := by
  simp only [interiorEdges, seamEdges, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : (ends e).1 ∈ W <;> by_cases hv : (ends e).2 ∈ W <;>
    simp [amputated, insideEndpoint, cutSign, hu, hv, partitionDistance_self, partitionDistance_symm]

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype α] in
/-- The perimeter and internal edge charges have disjoint support, proved directly
for every original graph edge. -/
theorem perimeter_internal_pointwise (ends : E → V × V) (capacity : E → ℝ)
    (hcapacity : ∀ e, 0 ≤ capacity e) (U : Finset V) (blocks : Setoid α)
    (q : V → Setoid α) (H : ℝ)
    (hactive : ∀ v ∈ U, H ≤ partitionDistance (q v) blocks)
    (hinactive : ∀ v, v ∉ U → q v = blocks) (e : E) :
    H * (|cutSign ends U e| * capacity e) +
      internalCapacity ends capacity U e * partitionDistance (q (ends e).1) (q (ends e).2) ≤
      capacity e * partitionDistance (q (ends e).1) (q (ends e).2) := by
  by_cases hu : (ends e).1 ∈ U
  · by_cases hv : (ends e).2 ∈ U
    · simp [cutSign, internalCapacity, hu, hv]
    · have h := mul_le_mul_of_nonneg_left (hactive _ hu) (hcapacity e)
      simpa [cutSign, internalCapacity, hu, hv, hinactive _ hv, mul_comm] using h
  · by_cases hv : (ends e).2 ∈ U
    · have h := mul_le_mul_of_nonneg_left (hactive _ hv) (hcapacity e)
      simpa [cutSign, internalCapacity, hu, hv, hinactive _ hu, partitionDistance_symm, mul_comm] using h
    · simp [cutSign, internalCapacity, hu, hv, hinactive _ hu, hinactive _ hv, partitionDistance_self]

omit [Fintype V] [DecidableEq E] [Fintype α] in
/-- The full quotient energy pays its perimeter and the unrestricted remaining internal energy. -/
theorem quotient_energy_ge_perimeter_internal (ends : E → V × V) (capacity : E → ℝ)
    (hcapacity : ∀ e, 0 ≤ capacity e) (U : Finset V) (blocks : Setoid α)
    (q : V → Setoid α) (H : ℝ)
    (hactive : ∀ v ∈ U, H ≤ partitionDistance (q v) blocks)
    (hinactive : ∀ v, v ∉ U → q v = blocks) :
    H * cutCapacity ends capacity U +
      (∑ e, internalCapacity ends capacity U e * partitionDistance (q (ends e).1) (q (ends e).2)) ≤
      ∑ e, capacity e * partitionDistance (q (ends e).1) (q (ends e).2) := by
  unfold cutCapacity
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun e _ => perimeter_internal_pointwise ends capacity hcapacity U blocks q H
    hactive hinactive e)

/-- The quotient energy pays both the perimeter and an actual internal multi-terminal mincut. -/
theorem quotient_energy_ge_perimeter_cut (ends : E → V × V) (capacity : E → ℝ)
    (hcapacity : ∀ e, 0 ≤ capacity e) (U : Finset V) (blocks : Setoid α)
    (q : V → Setoid α) (H : ℝ)
    (hactive : ∀ v ∈ U, H ≤ partitionDistance (q v) blocks)
    (hinactive : ∀ v, v ∉ U → q v = blocks)
    (qA qB : Setoid α) (A B D : Finset V) (hAB : Disjoint A B) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hAD : A ⊆ D) (hBD : Disjoint B D)
    (hmin : ∀ Z : Finset V, A ⊆ Z → Disjoint B Z →
      cutCapacity ends (internalCapacity ends capacity U) D ≤ cutCapacity ends (internalCapacity ends capacity U) Z)
    (hA : ∀ v ∈ A, q v = qA) (hB : ∀ v ∈ B, q v = qB) :
    H * cutCapacity ends capacity U +
      partitionDistance qA qB * cutCapacity ends (internalCapacity ends capacity U) D ≤
      ∑ e, capacity e * partitionDistance (q (ends e).1) (q (ends e).2) := by
  have hflow := partition_energy_ge_terminal_cut ends (internalCapacity ends capacity U)
    (internalCapacity_nonneg ends capacity U hcapacity) q qA qB A B D hAB ha hb hAD hBD hmin hA hB
  exact (add_le_add_left hflow _).trans
    (quotient_energy_ge_perimeter_internal ends capacity hcapacity U blocks q H hactive hinactive)


/-- Actual unequal-block network energy pays the outer wedge baseline, the active
perimeter, and the internal `A:B` cut. The local quotient facts remain explicit. -/
theorem unequal_block_network_energy_ge_three_charges [DecidableEq α]
    (ends : E → V × V) (capacity : E → ℝ) (hcapacity : ∀ e, 0 ≤ capacity e)
    (blocks : Setoid α) (label : V → Equiv.Perm α)
    (A B C W U D : Finset V) (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hUW : U ⊆ W) (hCW : Disjoint C W)
    (hminW : ∀ Z : Finset V, A ∪ B ⊆ Z → Disjoint C Z →
      cutCapacity ends capacity W ≤ cutCapacity ends capacity Z)
    (hboundary : ∀ v ∈ A ∪ B, blocks ≤ cyclePartition (label v))
    (hC : ∀ v ∈ C, label v = 1)
    (H : ℝ) (hactive : ∀ v ∈ U,
      H ≤ partitionDistance (cyclePartition (label v) ⊔ blocks) blocks)
    (hinactive : ∀ v ∈ W, v ∉ U → cyclePartition (label v) ⊔ blocks = blocks)
    (qA qB : Setoid α)
    (hA : ∀ v ∈ A, cyclePartition (label v) ⊔ blocks = qA)
    (hB : ∀ v ∈ B, cyclePartition (label v) ⊔ blocks = qB)
    (hAD : A ⊆ D) (hBD : Disjoint B D)
    (hminD : ∀ Z : Finset V, A ⊆ Z → Disjoint B Z →
      cutCapacity ends (internalCapacity ends capacity U) D ≤
        cutCapacity ends (internalCapacity ends capacity U) Z) :
    partitionRank blocks * cutCapacity ends capacity W + H * cutCapacity ends capacity U +
      partitionDistance qA qB * cutCapacity ends (internalCapacity ends capacity U) D ≤
      ∑ e, capacity e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
  let q : V → Setoid α := fun v => cyclePartition (label v) ⊔ blocks
  let q' := amputated W blocks q
  have hSW : A ∪ B ⊆ W := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hUW (hAU hv)
    · exact hUW (hBU hv)
  have hbase := terminal_unequal_block_energy_of_minimum_cut ends blocks label capacity hcapacity
    (A ∪ B) C W hABC (Finset.mem_union_left _ ha) hc hSW hCW hminW hboundary hC
  have hactive' : ∀ v ∈ U, H ≤ partitionDistance (q' v) blocks := by
    intro v hv
    simpa only [q', amputated, if_pos (hUW hv), q] using hactive v hv
  have hinactive' : ∀ v, v ∉ U → q' v = blocks := by
    intro v hv
    by_cases hw : v ∈ W
    · exact (if_pos hw).trans (hinactive v hw hv)
    · exact if_neg hw
  have hA' : ∀ v ∈ A, q' v = qA := by
    intro v hv
    exact (if_pos (hUW (hAU hv))).trans (hA v hv)
  have hB' : ∀ v ∈ B, q' v = qB := by
    intro v hv
    exact (if_pos (hUW (hBU hv))).trans (hB v hv)
  have hcharge := quotient_energy_ge_perimeter_cut ends capacity hcapacity U blocks q' H
    hactive' hinactive' qA qB A B D hAB ha hb hAD hBD hminD hA' hB'
  have heq := amputated_energy_eq ends capacity W blocks q
  change (∑ e, capacity e * partitionDistance (q' (ends e).1) (q' (ends e).2)) = _ at heq
  rw [heq] at hcharge
  dsimp only [q] at hcharge
  linarith

/-- Numerical specialization used for the mixed word: no equality of replica block
lengths occurs among the graph hypotheses. -/
theorem unequal_block_network_energy_ge_replica_charges [DecidableEq α]
    (ends : E → V × V) (capacity : E → ℝ) (hcapacity : ∀ e, 0 ≤ capacity e)
    (blocks : Setoid α) (label : V → Equiv.Perm α)
    (A B C W U D : Finset V) (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hUW : U ⊆ W) (hCW : Disjoint C W)
    (hminW : ∀ Z : Finset V, A ∪ B ⊆ Z → Disjoint C Z →
      cutCapacity ends capacity W ≤ cutCapacity ends capacity Z)
    (hboundary : ∀ v ∈ A ∪ B, blocks ≤ cyclePartition (label v))
    (hC : ∀ v ∈ C, label v = 1)
    (ell M : ℕ) (hRank : partitionRank blocks = (M : ℝ) - 2 * ell)
    (hactive : ∀ v ∈ U, (ell : ℝ) ≤ partitionDistance (cyclePartition (label v) ⊔ blocks) blocks)
    (hinactive : ∀ v ∈ W, v ∉ U → cyclePartition (label v) ⊔ blocks = blocks)
    (qA qB : Setoid α) (hDistance : partitionDistance qA qB = 2 * ((ell : ℝ) - 1))
    (hA : ∀ v ∈ A, cyclePartition (label v) ⊔ blocks = qA)
    (hB : ∀ v ∈ B, cyclePartition (label v) ⊔ blocks = qB)
    (hAD : A ⊆ D) (hBD : Disjoint B D)
    (hminD : ∀ Z : Finset V, A ⊆ Z → Disjoint B Z →
      cutCapacity ends (internalCapacity ends capacity U) D ≤
        cutCapacity ends (internalCapacity ends capacity U) Z) :
    ((M : ℝ) - 2 * ell) * cutCapacity ends capacity W + ell * cutCapacity ends capacity U +
      (2 * ((ell : ℝ) - 1)) * cutCapacity ends (internalCapacity ends capacity U) D ≤
      ∑ e, capacity e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
  simpa only [hRank, hDistance] using unequal_block_network_energy_ge_three_charges ends capacity
    hcapacity blocks label A B C W U D hAB hABC ha hb hc hAU hBU hUW hCW hminW hboundary hC
    ell hactive hinactive qA qB hA hB hAD hBD hminD

#print axioms unequal_block_network_energy_ge_three_charges
#print axioms unequal_block_network_energy_ge_replica_charges

#print axioms partitionDistance_symm
#print axioms partitionDistance_nonneg
#print axioms walk_partition_triangle
#print axioms partition_energy_ge_terminal_cut
#print axioms internalCapacity_nonneg
#print axioms amputated_energy_eq
#print axioms perimeter_internal_pointwise
#print axioms quotient_energy_ge_perimeter_internal
#print axioms quotient_energy_ge_perimeter_cut

end
end ReflectedEntropy.QuotientCut
