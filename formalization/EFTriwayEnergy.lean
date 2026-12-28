import EFPermutationRounding
import NetworkTriwayEnvelope

/-! A graph energy bound from slotwise triway cuts and the coarea of signed height. -/
namespace EntanglementOfFormation
noncomputable section
open Equiv ReflectedEntropy
open Triway WeightedTriway NetworkTriwayEnvelope NetworkComponentGeometry
  FiniteCutGap PermutationLength PermutationCoarea Coarea CutGapCoarea
attribute [local instance] Classical.propDecidable

abbrev Slot (r : ℕ) := Fin r × Fin 2
def block {r : ℕ} (i : Slot r) : ℕ := i.1.val

def swapPairs (r : ℕ) : Perm (Slot r) := prodCongr (Equiv.refl _) (swap 0 1)
def advance (r : ℕ) : Perm (Slot r) := prodCongr (finRotate r) (Equiv.refl _)

variable {r : ℕ}

theorem label_swapPairs (i : Slot r) : L block (swapPairs r) i = Region.A := by
  obtain ⟨j,k⟩ := i
  fin_cases k <;> simp [L, swapPairs, block]

theorem label_one (i : Slot r) : L block 1 i = Region.B := by simp [L]

theorem label_advance (hr : 2 ≤ r) (i : Slot r) :
    L block (advance r) i = Region.C := by
  have hn : block (advance r i) ≠ block i := by
    change (finRotate r i.1).val ≠ i.1.val
    cases r with
    | zero => omega
    | succ n =>
      rw [coe_finRotate]
      split
      · next h => rw [h, Fin.val_last]; omega
      · omega
  have hm : advance r i ≠ i := fun e => hn (congrArg block e)
  simp [L, hm, hn]

theorem height_swapPairs (r : ℕ) : H block (swapPairs r) = 0 := by
  simp [H, s, block, swapPairs]

theorem height_one (r : ℕ) : H block (1 : Perm (Slot r)) = 0 := by
  simp [H, s]

/-- Each copy gives r-1 forward steps and one backward step. -/
theorem height_advance (hr : 2 ≤ r) :
    H block (advance r) = (2 * (r - 2 : ℕ) : ℤ) := by
  cases r with
  | zero => omega
  | succ n =>
    have hs (j : Fin (n+1)) (k : Fin 2) :
        s (block (j,k)) (block (advance (n+1) (j,k))) =
          1 - 2 * (if j = Fin.last n then 1 else 0 : ℤ) := by
      change s j.val (finRotate (n+1) j).val = _
      rw [coe_finRotate]
      by_cases h : j = Fin.last n
      · subst j
        simp [s, show 0 < n by omega]
      · simp [h, s]
    rw [H, Fintype.sum_prod_type]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega

/-- Truncate before converting the signed height to a natural coarea potential. -/
def clamp (m : ℕ) (z : ℤ) : ℕ := min m z.toNat

theorem clamp_variation (m : ℕ) (x y : ℤ) :
    |(clamp m x : ℤ) - clamp m y| ≤ |x-y| := by
  unfold clamp
  rw [abs_le]
  have hx := le_abs_self (x-y)
  have hy := neg_le_abs (x-y)
  omega

variable {V E : Type*} [Fintype E] (ends : E → V × V) (w : E → ℝ)

/-- At replica parameter two every unequal pair has cost twice its edge weight. -/
theorem replica_two (label : V → Region) :
    replicaTriwayCost ends w 2 label = 2 * triwayCost ends w label := by
  unfold replicaTriwayCost triwayCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases label (ends e).1 <;> cases label (ends e).2 <;>
    simp [edgeReplicaCost, edgeTriwayCost, reduceCtorEq] <;> ring

/-- Pointwise boundary constraints, without any restriction at bulk vertices. -/
def Pins (A B C : Finset V) (σ : V → Perm (Slot r)) : Prop :=
  (∀ v ∈ A, σ v = swapPairs r) ∧ (∀ v ∈ B, σ v = 1) ∧ (∀ v ∈ C, σ v = advance r)

variable {A B C : Finset V} {σ : V → Perm (Slot r)}

theorem slot_feasible (hr : 2 ≤ r) (hp : Pins A B C σ) (i : Slot r) :
    TriwayFeasible (triwayBoundary A B C) (fun v => L block (σ v) i) := by
  intro v t ht
  change L block (σ v) i = t
  by_cases ha : v ∈ A
  · rw [hp.1 v ha, label_swapPairs]
    simpa [triwayBoundary, ha] using ht
  by_cases hb : v ∈ B
  · rw [hp.2.1 v hb, label_one]
    simpa [triwayBoundary, ha, hb] using ht
  by_cases hc : v ∈ C
  · rw [hp.2.2 v hc, label_advance hr]
    simpa [triwayBoundary, ha, hb, hc] using ht
  simp [triwayBoundary, ha, hb, hc] at ht

def potential (σ : V → Perm (Slot r)) (v : V) : ℕ :=
  clamp (2 * (r - 2)) (H block (σ v))

theorem potential_pins (hr : 2 ≤ r) (hp : Pins A B C σ) :
    ∀ v t, outerBoundary A B C v = some t →
      potential σ v = if t then 0 else 2 * (r - 2) := by
  intro v t ht
  by_cases h : v ∈ A ∪ B
  · simp only [outerBoundary, if_pos h, Option.some.injEq] at ht
    subst t
    rcases Finset.mem_union.mp h with ha | hb
    · simp [potential, hp.1 v ha, height_swapPairs, clamp]
    · simp [potential, hp.2.1 v hb, height_one, clamp]
  by_cases hc : v ∈ C
  · simp only [outerBoundary, if_neg h, if_pos hc, Option.some.injEq] at ht
    subst t
    unfold potential
    rw [hp.2.2 v hc, height_advance hr]
    simp only [clamp, Bool.false_eq_true, if_false]
    omega
  simp [outerBoundary, h, hc] at ht

private theorem slot_count (p q : Perm (Slot r)) (a : ℝ) :
    (∑ i, edgeTriwayCost a (L block p i) (L block q i)) =
      a * (M block p q : ℝ) := by
  unfold M
  rw [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : L block p i = L block q i <;> simp [edgeTriwayCost, h]

/-- Sum the single-edge estimate, with the signed variation contracted by clamping. -/
theorem rounding_energy (hw : ∀ e, 0 ≤ w e) (σ : V → Perm (Slot r)) :
    (∑ i, triwayCost ends w (fun v => L block (σ v) i)) +
      heightEnergy ends w (potential σ) ≤ 2 * permutationEnergy ends w σ := by
  unfold triwayCost heightEnergy permutationEnergy
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  let p := σ (ends e).1
  let q := σ (ends e).2
  have hd := clamp_variation (2 * (r-2)) (H block p) (H block q)
  have h := (add_le_add_left hd (M block p q : ℤ)).trans (permutation_rounding block p q)
  have hreal : (M block p q : ℝ) +
      |(potential σ (ends e).1 : ℝ) - potential σ (ends e).2| ≤
      2 * (cayleyDistance p q : ℝ) := by
    unfold potential
    exact_mod_cast h
  rw [slot_count, ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hreal (hw e)


/-- Each threshold cut has cost at least any common lower bound on feasible cuts.
For r = 2 the range of thresholds is empty. -/
theorem potential_energy (hr : 2 ≤ r) (hp : Pins A B C σ) (c : ℝ)
    (hc : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U → c ≤ cutCost ends w U) :
    2 * ((r : ℝ) - 2) * c ≤ heightEnergy ends w (potential σ) := by
  let m := 2 * (r - 2)
  have hm : ∀ v, potential σ v ≤ m := fun _ => min_le_left _ _
  have he : (m : ℝ) = 2 * ((r : ℝ) - 2) := by
    simp [m, Nat.cast_sub hr]
  rw [weighted_discrete_coarea ends w _ m hm, ← he]
  calc
    (m : ℝ) * c = ∑ _k ∈ Finset.range m, c := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [threshold_cost_eq_low_cut_cost]
      exact hc _ (low_cut_boundary_feasible _ _ m k (Finset.mem_range.mp hk)
        (potential_pins hr hp))

variable [Fintype V]

/-- The equal-tension minimum is attained by the replica-two minimizer. -/
def equalMinimum (A B C : Finset V) : ℝ :=
  triwayCost ends w (minimizingTriway ends w A B C 2)

theorem triway_two (A B C : Finset V) :
    triwayMinimum ends w A B C 2 = 2 * equalMinimum ends w A B C :=
  replica_two ends w _

theorem equalMinimum_spec (A B C : Finset V) :
    IsLeast (triwayCost ends w '' {f | TriwayFeasible (triwayBoundary A B C) f})
      (equalMinimum ends w A B C) := by
  obtain ⟨hf, hmin⟩ := triwayMinimum_spec ends w A B C 2
  refine ⟨⟨_, hf, rfl⟩, ?_⟩
  rintro _ ⟨f, h, rfl⟩
  have hle := hmin f h
  rw [triway_two, replica_two] at hle
  linarith

theorem slot_energy (hr : 2 ≤ r) (hp : Pins A B C σ) :
    (r : ℝ) * triwayMinimum ends w A B C 2 ≤
      ∑ i, triwayCost ends w (fun v => L block (σ v) i) := by
  calc
    _ = ∑ _i : Slot r, equalMinimum ends w A B C := by
      rw [triway_two]
      simp [Slot, Fintype.card_prod]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact (equalMinimum_spec ends w A B C).2 ⟨_, slot_feasible hr hp i, rfl⟩

/-- Direct form for use with a supplied minimum cut value or lower bound. -/
theorem triway_energy_of_cut_bound (hr : 2 ≤ r) (hw : ∀ e, 0 ≤ w e)
    (hp : Pins A B C σ) (c : ℝ)
    (hc : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U → c ≤ cutCost ends w U) :
    (r : ℝ) * triwayMinimum ends w A B C 2 + 2 * ((r : ℝ) - 2) * c ≤
      2 * permutationEnergy ends w σ :=
  (add_le_add (slot_energy ends w hr hp) (potential_energy ends w hr hp c hc)).trans
    (rounding_energy ends w hw σ)


/-- AB versus C minimum, with no choice of a distinguished wedge required. -/
def abCutMinimum (A B C : Finset V) : ℝ :=
  cutCost ends w (Classical.choose
    (exists_boolean_boundary_minimum (outerBoundary A B C) (cutCost ends w)))

theorem abCutMinimum_spec (A B C : Finset V) :
    IsLeast (cutCost ends w '' {U | BooleanBoundaryFeasible (outerBoundary A B C) U})
      (abCutMinimum ends w A B C) := by
  obtain ⟨hf, hmin⟩ := Classical.choose_spec
    (exists_boolean_boundary_minimum (outerBoundary A B C) (cutCost ends w))
  refine ⟨⟨_, hf, rfl⟩, ?_⟩
  rintro _ ⟨U, h, rfl⟩
  exact hmin U h

/-- Graph bound in the normalization of NetworkTriwayEnvelope. -/
theorem triway_energy (hr : 2 ≤ r) (hw : ∀ e, 0 ≤ w e) (hp : Pins A B C σ) :
    (r : ℝ) * triwayMinimum ends w A B C 2 +
      2 * ((r : ℝ) - 2) * abCutMinimum ends w A B C ≤
      2 * permutationEnergy ends w σ := by
  apply triway_energy_of_cut_bound ends w hr hw hp
  intro U hU
  exact (abCutMinimum_spec ends w A B C).2 ⟨U, hU, rfl⟩

/-- Equal tension: each crossing contributes its weight once. -/
theorem equal_triway_energy (hr : 2 ≤ r) (hw : ∀ e, 0 ≤ w e) (hp : Pins A B C σ) :
    (r : ℝ) * equalMinimum ends w A B C +
      ((r : ℝ) - 2) * abCutMinimum ends w A B C ≤ permutationEnergy ends w σ := by
  have h := triway_energy ends w hr hw hp
  rw [triway_two] at h
  linarith

end
end EntanglementOfFormation

#print axioms EntanglementOfFormation.triway_energy_of_cut_bound
#print axioms EntanglementOfFormation.triway_energy
#print axioms EntanglementOfFormation.equal_triway_energy
