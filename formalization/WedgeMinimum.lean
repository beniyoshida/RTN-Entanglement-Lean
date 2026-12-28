import NetworkTriwayEnvelope

/-! # The one-sided gap of a minimizing wedge and stability at one -/
namespace ReflectedEntropy.WedgeMinimum
noncomputable section
open FiniteCutGap RegionRestriction NetworkComponentGeometry NetworkFiniteOptimization
  NetworkTriwayEnvelope OrdinaryNetworkEntropy Triway
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def InsideGap (ends : E → V × V) (w : E → ℝ) (boundary : V → Option Bool)
    (U : V → Bool) : Prop :=
  ∀ T, BooleanBoundaryFeasible boundary T → RegionLE T U → T ≠ U →
    cutCost ends w U < cutCost ends w T

/-- Break ties only by vertex count. The gap is for strict subregions,
and does not assert that the entire triway minimizer is unique. -/
theorem exists_inner_minimizer (ends : E → V × V) (w : E → ℝ)
    (A B C : Finset V) (W : V → Bool) (n : ℝ) (hn : 1 < n)
    (hw : ∀ e, 0 < w e)
    (hb : BooleanBoundaryFeasible (outerBoundary A B C) W)
    (hmin : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w W ≤ cutCost ends w U)
    (hunique : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w U = cutCost ends w W → U = W) :
    ∃ U, DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C) (internalBoundary A B)
      U W (internalMinimum ends w A B) n ∧ RegionLE U W ∧
      InsideGap ends w (outerBoundary A B C) U := by
  classical
  let a := internalMinimum ends w A B
  let F := fun U => replicaCost n (cutCost ends w U - cutCost ends w W) (a U)
  let best := minimizingRegion ends w A B C W n
  obtain ⟨hf, hm⟩ := minimizingRegion_spec ends w A B C W n
  let S := Finset.univ.filter (fun U =>
    BooleanBoundaryFeasible (outerBoundary A B C) U ∧ F U = F best)
  have hS : S.Nonempty := ⟨best, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, rfl⟩⟩
  obtain ⟨U, hU, hcard⟩ := S.exists_min_image (fun T => (regionSet T).card) hS
  obtain ⟨hfeas, heq⟩ := (Finset.mem_filter.mp hU).2
  have H : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → F U ≤ F T :=
    fun T ht => heq.le.trans (hm T ht)
  have h0 : ∀ e, 0 ≤ w e := fun e => (hw e).le
  have ha := internalMinimum_spec ends w A B
  refine ⟨U, ⟨hw, hfeas, hb, hmin, hunique, ha, hn, H⟩,
    replica_minimizer_subset ends w h0 _ _ U W hfeas hb hmin hunique a ha n hn H, ?_⟩
  intro T ht hsub hne
  by_contra! hcost
  have hi : a T ≤ a U := internal_minimum_mono ends w h0 _ T U hsub _ _ (ha T) (ha U)
  have he : F T ≤ F U := by
    unfold F replicaCost
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hcost _) (by linarith))
      (mul_le_mul_of_nonneg_left hi (by linarith))
  have htS : T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht,
    (le_antisymm he (H T ht)).trans heq⟩
  have hs : regionSet T ⊂ regionSet U := by
    have htU : regionSet T ⊆ regionSet U :=
      fun v hv => (mem_regionSet _ _).mpr (hsub v ((mem_regionSet _ _).mp hv))
    refine ⟨htU, fun h => hne ?_⟩
    simpa only [setRegion_regionSet] using congrArg setRegion (Finset.Subset.antisymm htU h)
  exact (not_lt_of_ge (hcard T htS)) (Finset.card_lt_card hs)

theorem internal_nonnegative (ends : E → V × V) (w : E → ℝ)
    (A B : Finset V) (hw : ∀ e, 0 < w e) (U : V → Bool) :
    0 ≤ internalMinimum ends w A B U := by
  obtain ⟨P, _, he⟩ := (internalMinimum_spec ends w A B U).1
  rw [← he, NetworkTerminalGeometry.internalCutCost_eq_seam_sum]
  exact Finset.sum_nonneg (fun e _ => (hw e).le)

/-- The physical triway coefficient is constant on a nonempty right interval. -/
theorem interval (ends : E → V × V) (w : E → ℝ)
    (A B C : Finset V)
    (W : V → Bool) (hw : ∀ e, 0 < w e)
    (hb : BooleanBoundaryFeasible (outerBoundary A B C) W)
    (hmin : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w W ≤ cutCost ends w U)
    (hunique : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w U = cutCost ends w W → U = W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℝ, 1 < n → n < 1 + δ →
      (triwayMinimum ends w A B C n - n * cutCost ends w W) / (n - 1) =
      2 * internalMinimum ends w A B W := by
  obtain ⟨g, hg, H⟩ := exists_boolean_boundary_positive_gap _ _ _ hmin hunique
  have hi := internal_nonnegative ends w A B hw
  refine ⟨g / (2 * internalMinimum ends w A B W + 1),
    div_pos hg (by have := hi W; linarith), ?_⟩
  intro n hn hδ
  rw [← entropyCoefficient_eq_triwayMinimum ends w A B C W n hn.le]
  obtain ⟨hf, hm⟩ := minimizingRegion_spec ends w A B C W n
  have he : minimizingRegion ends w A B C W n = W := by
    by_contra h
    have ht := explicit_interval_excludes_competitor n g _ _ _ hn hg
      (le_sub_iff_add_le'.mpr (H _ hf h)) (hi (minimizingRegion ends w A B C W n)) (hi W) (by linarith)
    have hle := hm W hb
    rw [sub_self] at hle
    exact (not_lt_of_ge hle) ht
  unfold entropyCoefficient
  rw [he, sub_self, stable_branch_coefficient _ _ hn.ne']

#print axioms exists_inner_minimizer
#print axioms internal_nonnegative
#print axioms interval
end
end ReflectedEntropy.WedgeMinimum
