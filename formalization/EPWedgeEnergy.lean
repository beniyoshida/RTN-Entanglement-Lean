import EPPartialReplica

/-! Quantitative energy for ordinary replicas on the cut-open wedge.
The one omitted bulk vertex witnesses strict difference at every level. -/
namespace EntanglementOfPurification.Lemma4
noncomputable section
open Equiv ReflectedEntropy
open TensorContractions PermutationLength PermutationCoarea FiniteCutGap
  CutGapCoarea CutGramCutGraph NetworkReplicaDualEnsemble NetworkReplicaDualLimit
  NetworkReplicaGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The trace twist has maximal height, including the one-letter case. -/
theorem inverse_cycle_height (n : ℕ) (hn : 0 < n) :
    cayleyDistance ((finRotate n)⁻¹) 1 = n - 1 := by
  by_cases h : n = 1
  · subst n
    rw [show (finRotate 1)⁻¹ = 1 from Subsingleton.elim _ _, cayleyDistance_self]
  have h₂ : 2 ≤ n := by omega
  simp only [cayleyDistance, inv_one, mul_one, cayleyLength_inv]
  have hc := cayleyLength_full_cycle (finRotate n) (isCycle_finRotate_of_le h₂)
    (fun r => Perm.mem_support.mp (by rw [support_finRotate_of_le h₂]; exact Finset.mem_univ _))
  simpa only [Fintype.card_fin] using hc

section Heights
variable {n : ℕ} {b : V → Option Bool} {J : Finset V} (σ : V → Perm (Fin n))

theorem height_bounds (v : V) : 0 ≤ potentialHeight σ 1 v ∧ potentialHeight σ 1 v ≤ n - 1 :=
  ⟨Nat.zero_le _, by simpa only [Fintype.card_fin] using potential_height_bound σ 1 v⟩

theorem averaged_height (hσ : Allowed b J n σ) (v : V) (hs : v ∈ S b) (hj : v ∉ J) :
    potentialHeight σ 1 v = 0 := by
  rw [potentialHeight, (allowed_vertex b J n v _).mp (hσ v) hj, pins_bulk b n v hs,
    cayleyDistance_self]

theorem terminal_height (hn : 0 < n) (hJ : J ⊆ S b) (hσ : Allowed b J n σ)
    (t : Terminal (bulk b)) :
    potentialHeight σ 1 t.val = if retain b t then n - 1 else 0 := by
  have hp := ((allowed_iff b J n hJ σ).mp hσ).2 t
  rw [potentialHeight, hp]
  cases retain b t <;> simp [inverse_cycle_height n hn, cayleyDistance_self]

/-- This is exactly the orientation required by high_cut_boundary_feasible. -/
theorem boundary_heights (hn : 0 < n) (hJ : J ⊆ S b) (hσ : Allowed b J n σ) :
    ∀ v c, b v = some c → potentialHeight σ 1 v = if c then n - 1 else 0 := by
  intro v c hv
  have ht : bulk b v ≠ true := by simp [bulk, hv]
  simpa only [retain, hv, Option.getD_some] using terminal_height σ hn hJ hσ ⟨v, ht⟩

/-- The edge orientation in graphEnergy is the reverse of permutationEnergy. -/
theorem level_sum_le_graphEnergy (a : E → V × V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ k ∈ Finset.range (n - 1), Triway.cutCost a w (highCut (potentialHeight σ 1) k)) ≤
      graphEnergy a w σ := by
  simp_rw [← threshold_cost_eq_high_cut_cost]
  rw [← Coarea.weighted_discrete_coarea a w _ (n - 1) (fun v => (height_bounds σ v).2)]
  refine (height_energy_le_permutation_energy a w σ 1 hw).trans_eq ?_
  unfold graphEnergy permutationEnergy
  apply Finset.sum_congr rfl
  intro e _
  apply congrArg (fun k : ℕ => w e * (k : ℝ))
  refine (cayleyDistance_symm (σ (a e).1) (σ (a e).2)).trans ?_
  exact congrArg (fun dec : DecidableEq (Fin n) =>
    @cayleyDistance (Fin n) inferInstance dec (σ (a e).2) (σ (a e).1)) (Subsingleton.elim _ _)
end Heights

section Wedge
variable (a : E → V × V) (w : E → ℝ) (b : V → Option Bool) (W : V → Bool)
  {J : Finset (HalfVertex a W)} {n : ℕ} {σ : HalfVertex a W → Perm (Fin n)}

/-- On the half graph the retained terminals are the original physical outputs.
The new cut inputs are traced and have height zero. -/
theorem wedge_terminal_height (hW : BooleanBoundaryFeasible b W)
    (hn : 0 < n) (hJ : J ⊆ S (halfBoundary a W b))
    (hσ : Allowed (halfBoundary a W b) J n σ)
    (t : Terminal (bulk (halfBoundary a W b))) :
    potentialHeight σ 1 t.val =
      if halfCut a (bulk b) W ⟨t.val, by rw [← wedge_bulk]; exact t.property⟩
      then 0 else n - 1 := by
  rw [terminal_height σ hn hJ hσ t, wedge_retain a b W hW]
  cases halfCut a (bulk b) W ⟨t.val, by rw [← wedge_bulk]; exact t.property⟩ <;> rfl

/-- A single original bulk vertex in W is missing from every extended level. -/
theorem omitted_vertex (hJ : J ⊂ S (halfBoundary a W b))
    (hσ : Allowed (halfBoundary a W b) J n σ) :
    ∃ v : SideVertex W, bulk b v.val = true ∧ Sum.inl v ∉ J ∧
      ∀ k, extendCut a W (highCut (potentialHeight σ 1) k) v.val = false := by
  obtain ⟨z, hs, hj⟩ := Finset.exists_of_ssubset hJ
  cases z with
  | inr e => exact (exposed_not_mem a b W e hs).elim
  | inl v =>
    have hz := averaged_height σ hσ (Sum.inl v) hs hj
    refine ⟨v, (side_mem a b W v).mp hs, hj, fun k => ?_⟩
    rw [extendCut, dif_pos v.property]
    simp [highCut, hz]

/-- Extend each high cut by false outside W. The cost is unchanged, so the
original quantitative gap applies at the very same level. -/
theorem level_competitor (hW : BooleanBoundaryFeasible b W)
    (g : ℝ) (hgap : ∀ T, BooleanBoundaryFeasible b T → T ≠ W →
      Triway.cutCost a w W + g ≤ Triway.cutCost a w T)
    (hn : 0 < n) (hJ : J ⊂ S (halfBoundary a W b))
    (hσ : Allowed (halfBoundary a W b) J n σ) (k : ℕ) (hk : k < n - 1) :
    let C := highCut (potentialHeight σ 1) k
    let T := extendCut a W C
    BooleanBoundaryFeasible (halfBoundary a W b) C ∧
    BooleanBoundaryFeasible b T ∧ T ≠ W ∧
    Triway.cutCost a w T = Triway.cutCost (halfEnds a W) (fun e => w e.val) C ∧
    Triway.cutCost a w W + g ≤ Triway.cutCost (halfEnds a W) (fun e => w e.val) C := by
  let C := highCut (potentialHeight σ 1) k
  have hc : BooleanBoundaryFeasible (halfBoundary a W b) C :=
    high_cut_boundary_feasible _ _ (n - 1) k hk (boundary_heights σ hn hJ.1 hσ)
  have ht := extend_feasible a W b hW C hc
  have hne : extendCut a W C ≠ W := by
    obtain ⟨v, _, _, hv⟩ := omitted_vertex a b W hJ hσ
    intro he
    have h : extendCut a W C v.val = false := hv k
    rw [he, v.property] at h
    contradiction
  have heq := cutCost_extend a w W C (input_pins a W b C hc)
  exact ⟨hc, ht, hne, heq, (hgap _ ht hne).trans_eq heq⟩

/-- All n-1 levels receive the full original gap. For n=1 both the level
sum and the lower bound vanish. This is the energy in partial_replica_energy. -/
theorem partial_energy (hw : ∀ e, 0 < w e) (hW : BooleanBoundaryFeasible b W)
    (g : ℝ) (hg : 0 < g)
    (hgap : ∀ T, BooleanBoundaryFeasible b T → T ≠ W →
      Triway.cutCost a w W + g ≤ Triway.cutCost a w T)
    (hn : 0 < n) (hJ : J ⊂ S (halfBoundary a W b))
    (hσ : Allowed (halfBoundary a W b) J n σ) :
    ((n - 1 : ℕ) : ℝ) * (Triway.cutCost a w W + g) ≤
      graphEnergy (halfEnds a W) (fun e => w e.val) σ := by
  let cost := fun k => Triway.cutCost (halfEnds a W) (fun e => w e.val)
    (highCut (potentialHeight σ 1) k)
  have hlevel : ∀ k < n - 1, Triway.cutCost a w W + g ≤ cost k :=
    fun k hk => (level_competitor a w b W hW g hgap hn hJ hσ k hk).2.2.2.2
  rw [mul_add]
  exact (Coarea.level_sum_gap_lower_bound cost (n - 1) (n - 1)
    (Triway.cutCost a w W) g le_rfl
    (fun k hk => (le_add_of_nonneg_right hg.le).trans (hlevel k hk)) hlevel).trans
    (level_sum_le_graphEnergy σ (halfEnds a W) (fun e => w e.val) (fun e => (hw e.val).le))

end Wedge

/-- Direct check of the degenerate replica order. -/
theorem graphEnergy_one (a : E → V × V) (w : E → ℝ) (σ : V → Perm (Fin 1)) :
    graphEnergy a w σ = 0 := by
  have he : ∀ v, σ v = 1 := fun _ => Subsingleton.elim _ _
  simp [graphEnergy, he, cayleyDistance_self]

end
end EntanglementOfPurification.Lemma4
