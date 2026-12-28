import PermutationLength
import PermutationCoarea
import Mathlib.Tactic.Ring

/-!
# The distinguished singleton permutation metric

The flag records whether a distinguished letter is moved. Removing that
letter from its cycle lowers numerical Cayley length by exactly one.
This supplies the genuine refined metric used by the mixed dual witness.
-/

namespace ReflectedEntropy.SingletonMetric

open Equiv ReflectedEntropy.PermutationLength

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Remove one letter from its permutation cycle, fixing that letter. -/
def deleteLetter (σ : Perm α) (a : α) : Perm α :=
  swap a (σ a) * σ

omit [Fintype α] in
theorem deleteLetter_fixes (σ : Perm α) (a : α) : deleteLetter σ a a = a := by
  simp [deleteLetter, Perm.mul_apply]

omit [Fintype α] in
theorem deleteLetter_of_fixed (σ : Perm α) (a : α) (ha : σ a = a) :
    deleteLetter σ a = σ := by
  simp [deleteLetter, ha]

theorem deleteLetter_support_subset (σ : Perm α) (a : α) :
    (deleteLetter σ a).support ⊆ σ.support := by
  intro x hx
  exact (Perm.mem_support_swap_mul_imp_mem_support_ne hx).1

theorem deleteLetter_cycle_length (σ : Perm α) (hσ : σ.IsCycle) (a : α)
    (ha : σ a ≠ a) :
    cayleyLength (deleteLetter σ a) + 1 = cayleyLength σ := by
  by_cases htwo : σ (σ a) = a
  · have heq := hσ.eq_swap_of_apply_apply_eq_self ha htwo
    have hswap : σ.IsSwap := Perm.card_support_eq_two.mp (by
      rw [heq]
      exact Perm.card_support_swap ha.symm)
    have hd : deleteLetter σ a = 1 := by
      rw [deleteLetter, heq]
      simp
    rw [hd, cayleyLength_one, cayleyLength_of_isSwap σ hswap]
  · have hdel : (deleteLetter σ a).IsCycle := hσ.swap_mul ha htwo
    have hsupport : (deleteLetter σ a).support = σ.support.erase a := by
      simpa only [deleteLetter, Finset.sdiff_singleton_eq_erase] using
        Perm.support_swap_mul_eq σ a htwo
    have hcard : (deleteLetter σ a).support.card + 1 = σ.support.card := by
      rw [hsupport, Finset.card_erase_add_one (Perm.mem_support.mpr ha)]
    have h₁ := cycle_length_add_one σ hσ
    have h₂ := cycle_length_add_one (deleteLetter σ a) hdel
    omega

/-- Deleting a moved letter lowers the numerical Cayley length by one. -/
theorem deleteLetter_length_add_one (σ : Perm α) (a : α) (ha : σ a ≠ a) :
    cayleyLength (deleteLetter σ a) + 1 = cayleyLength σ := by
  induction σ using Perm.cycle_induction_on generalizing a with
  | base_one => exact False.elim (ha rfl)
  | base_cycles σ hσ => exact deleteLetter_cycle_length σ hσ a ha
  | induction_disjoint σ π hdis _ hσ hπ =>
    by_cases hsa : σ a = a
    · have hpa : π a ≠ a := by
        intro h
        exact ha (by simp [Perm.mul_apply, h, hsa])
      have hsπa : σ (π a) = π a := by
        rcases hdis (π a) with h | h
        · exact h
        · exact False.elim (hpa (π.injective h))
      have hswapdis : σ.Disjoint (swap a (π a)) := by
        intro x
        by_cases hxa : x = a
        · exact Or.inl (hxa ▸ hsa)
        by_cases hxpa : x = π a
        · exact Or.inl (hxpa ▸ hsπa)
        · exact Or.inr (swap_apply_of_ne_of_ne hxa hxpa)
      have heq : deleteLetter (σ * π) a = σ * deleteLetter π a := by
        simp only [deleteLetter, Perm.mul_apply, hsπa]
        rw [← mul_assoc, ← hswapdis.commute.eq, mul_assoc]
      have hd : σ.Disjoint (deleteLetter π a) :=
        hdis.mono (by intro x hx; exact hx) (deleteLetter_support_subset π a)
      rw [heq, cayleyLength_disjoint_mul σ _ hd,
        cayleyLength_disjoint_mul σ π hdis]
      have hp := hπ a hpa
      omega
    · have hpa : π a = a := (hdis a).resolve_left hsa
      have heq : deleteLetter (σ * π) a = deleteLetter σ a * π := by
        simp only [deleteLetter, Perm.mul_apply, hpa, mul_assoc]
      have hd : (deleteLetter σ a).Disjoint π :=
        hdis.mono (deleteLetter_support_subset σ a) (by intro x hx; exact hx)
      rw [heq, cayleyLength_disjoint_mul _ π hd,
        cayleyLength_disjoint_mul σ π hdis]
      have hs := hσ a hsa
      omega

/-- The scalar flag used by the mixed dual correlation. -/
def movedFlag (σ : Perm α) (a : α) : ℕ := if σ a = a then 0 else 1

/-- The scalar height after removing the distinguished letter's move. -/
def singletonHeight (σ : Perm α) (a : α) : ℕ :=
  cayleyLength σ - movedFlag σ a

theorem movedFlag_le_length (σ : Perm α) (a : α) :
    movedFlag σ a ≤ cayleyLength σ := by
  by_cases ha : σ a = a
  · simp [movedFlag, ha]
  · have hn : cayleyLength σ ≠ 0 := by
      intro h
      have heq := (cayleyLength_eq_zero_iff σ).mp h
      exact ha (by simp [heq])
    simp only [movedFlag, if_neg ha]
    omega

theorem singletonHeight_add_flag (σ : Perm α) (a : α) :
    singletonHeight σ a + movedFlag σ a = cayleyLength σ := by
  exact Nat.sub_add_cancel (movedFlag_le_length σ a)

theorem singletonHeight_eq_delete_length (σ : Perm α) (a : α) :
    singletonHeight σ a = cayleyLength (deleteLetter σ a) := by
  by_cases ha : σ a = a
  · simp [singletonHeight, movedFlag, ha, deleteLetter_of_fixed σ a ha]
  · have h := deleteLetter_length_add_one σ a ha
    simp only [singletonHeight, movedFlag, if_neg ha]
    omega

/-- If the first permutation fixes the letter and the second moves it,
deletion saves exactly one unit of their distance. -/
theorem distance_delete_add_one_of_fixed (σ τ : Perm α) (a : α)
    (hσ : σ a = a) (hτ : τ a ≠ a) :
    cayleyDistance σ (deleteLetter τ a) + 1 = cayleyDistance σ τ := by
  have hσinv : σ⁻¹ a = a := by
    apply σ.injective
    simp only [Perm.apply_inv_self, hσ]
  have hmove : (τ * σ⁻¹) a ≠ a := by
    simpa only [Perm.mul_apply, hσinv] using hτ
  have hdel : deleteLetter (τ * σ⁻¹) a = deleteLetter τ a * σ⁻¹ := by
    simp only [deleteLetter, Perm.mul_apply, hσinv, mul_assoc]
  have h := deleteLetter_length_add_one (τ * σ⁻¹) a hmove
  rw [hdel] at h
  change cayleyDistance (deleteLetter τ a) σ + 1 = cayleyDistance τ σ at h
  rw [cayleyDistance_symm (deleteLetter τ a) σ, cayleyDistance_symm τ σ] at h
  exact h

/-- The ordinary triangle inequality improves by two when an intermediate
permutation moves a letter fixed by the target. -/
theorem refined_length_triangle (σ τ : Perm α) (a : α)
    (hσ : σ a = a) (hτ : τ a ≠ a) :
    cayleyLength σ + 2 ≤ cayleyDistance σ τ + cayleyLength τ := by
  have hd := distance_delete_add_one_of_fixed σ τ a hσ hτ
  have hl := deleteLetter_length_add_one τ a hτ
  have ht := cayleyLength_le_mul_inv_add σ (deleteLetter τ a)
  change cayleyLength σ ≤ cayleyDistance σ (deleteLetter τ a) +
    cayleyLength (deleteLetter τ a) at ht
  omega

theorem singletonHeight_cast (σ : Perm α) (a : α) :
    (singletonHeight σ a : ℝ) = (cayleyLength σ : ℝ) - movedFlag σ a := by
  have h := singletonHeight_add_flag σ a
  have hr : (singletonHeight σ a : ℝ) + movedFlag σ a = cayleyLength σ := by
    exact_mod_cast h
  linarith

theorem singleton_metric_of_fixed_moved (σ τ : Perm α) (a : α)
    (hσ : σ a = a) (hτ : τ a ≠ a) :
    |(singletonHeight σ a : ℝ) - singletonHeight τ a| +
      |(movedFlag σ a : ℝ) - movedFlag τ a| ≤ cayleyDistance σ τ := by
  have href := refined_length_triangle σ τ a hσ hτ
  have htri := cayleyLength_le_mul_inv_add τ σ
  change cayleyLength τ ≤ cayleyDistance τ σ + cayleyLength σ at htri
  rw [cayleyDistance_symm τ σ] at htri
  have hrefr : (cayleyLength σ : ℝ) + 2 ≤
      cayleyDistance σ τ + cayleyLength τ := by exact_mod_cast href
  have htrir : (cayleyLength τ : ℝ) ≤
      cayleyDistance σ τ + cayleyLength σ := by exact_mod_cast htri
  have hs := singletonHeight_cast σ a
  have ht := singletonHeight_cast τ a
  simp only [movedFlag, if_pos hσ, if_neg hτ, Nat.cast_zero, Nat.cast_one] at hs ht ⊢
  have hbound : |(singletonHeight σ a : ℝ) - singletonHeight τ a| ≤
      (cayleyDistance σ τ : ℝ) - 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  norm_num only [zero_sub, abs_neg, abs_one]
  linarith

/-- The genuine two-coordinate metric estimate, with no metric
domination hypothesis. It is the draft's singleton metric inequality. -/
theorem singleton_metric (σ τ : Perm α) (a : α) :
    |(singletonHeight σ a : ℝ) - singletonHeight τ a| +
      |(movedFlag σ a : ℝ) - movedFlag τ a| ≤ cayleyDistance σ τ := by
  by_cases hσ : σ a = a
  · by_cases hτ : τ a = a
    · rw [singletonHeight_cast, singletonHeight_cast]
      simpa only [movedFlag, if_pos hσ, if_pos hτ, Nat.cast_zero,
        sub_zero, sub_self, abs_zero, add_zero] using cayleyLength_abs_sub_le σ τ
    · exact singleton_metric_of_fixed_moved σ τ a hσ hτ
  · by_cases hτ : τ a = a
    · have h := singleton_metric_of_fixed_moved τ σ a hτ hσ
      rw [abs_sub_comm (singletonHeight τ a : ℝ),
        abs_sub_comm (movedFlag τ a : ℝ), cayleyDistance_symm τ σ] at h
      exact h
    · rw [singletonHeight_cast, singletonHeight_cast]
      simp only [movedFlag, if_neg hσ, if_neg hτ, Nat.cast_one,
        sub_self, abs_zero, add_zero]
      have heq : ((cayleyLength σ : ℝ) - 1) - (cayleyLength τ - 1) =
          (cayleyLength σ : ℝ) - cayleyLength τ := by ring
      rw [heq]
      exact cayleyLength_abs_sub_le σ τ

/-- Fixing a specified letter improves the uniform length bound by two. -/
theorem fixed_length_le_card_sub_two (σ : Perm α) (a : α) (ha : σ a = a) :
    cayleyLength σ ≤ Fintype.card α - 2 := by
  classical
  by_cases hσ : σ = 1
  · simp [hσ, cayleyLength_one]
  · have hcycles : 1 ≤ σ.cycleFactorsFinset.card := by
      apply Finset.card_pos.mpr
      exact Finset.nonempty_iff_ne_empty.mpr (by
        intro h
        exact hσ (Perm.cycleFactorsFinset_eq_empty_iff.mp h))
    have hsupport : σ.support.card + 1 ≤ Fintype.card α := by
      have haout : a ∉ σ.support := Perm.not_mem_support.mpr ha
      have h := Finset.card_le_univ (insert a σ.support)
      simpa only [Finset.card_insert_of_not_mem haout] using h
    have hcyclesle := cycle_count_le_support σ
    unfold cayleyLength
    omega

/-- The scalar height has precisely the finite range needed for coarea. -/
theorem singletonHeight_le_card_sub_two (σ : Perm α) (a : α) :
    singletonHeight σ a ≤ Fintype.card α - 2 := by
  rw [singletonHeight_eq_delete_length]
  exact fixed_length_le_card_sub_two (deleteLetter σ a) a (deleteLetter_fixes σ a)

/-- The form on `k+1` replicas used in the mixed dual moment. -/
theorem singletonHeight_fin_bound (k : ℕ) (σ : Perm (Fin (k+1))) (a : Fin (k+1)) :
    singletonHeight σ a ≤ k-1 := by
  have h := singletonHeight_le_card_sub_two σ a
  simpa only [Fintype.card_fin, Nat.add_sub_add_right] using h

/-- A full replica cycle has the maximum scalar height. -/
theorem singletonHeight_full_cycle (σ : Perm α) (a : α)
    (hcycle : σ.IsCycle) (hmoves : ∀ x, σ x ≠ x) :
    singletonHeight σ a = Fintype.card α - 2 := by
  have hl := ReflectedEntropy.PermutationCoarea.cayleyLength_full_cycle σ hcycle hmoves
  have hs := singletonHeight_add_flag σ a
  simp only [movedFlag, if_neg (hmoves a)] at hs
  omega

/-- The active sector selected by a distinguished singleton. -/
def activeCut {V : Type*} (label : V → Perm α) (a : α) : V → Bool :=
  fun v => decide (label v a ≠ a)

omit [Fintype α] in
theorem flag_edge_cost (w : ℝ) (σ τ : Perm α) (a : α) :
    w * |(movedFlag σ a : ℝ) - movedFlag τ a| =
      Triway.edgeCutCost w (decide (σ a ≠ a)) (decide (τ a ≠ a)) := by
  by_cases hσ : σ a = a <;> by_cases hτ : τ a = a <;>
    simp [movedFlag, Triway.edgeCutCost, hσ, hτ]

/-- The refined metric retains both scalar height energy and the exact
perimeter of the active Wick sector. -/
theorem singleton_height_energy_add_active_cut_le
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (label : V → Perm α) (a : α)
    (hw : ∀ e, 0 ≤ weight e) :
    Coarea.heightEnergy ends weight (fun v => singletonHeight (label v) a) +
      Triway.cutCost ends weight (activeCut label a) ≤
      ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label := by
  unfold Coarea.heightEnergy Triway.cutCost
    ReflectedEntropy.PermutationCoarea.permutationEnergy activeCut
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [← flag_edge_cost]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (singleton_metric (label (ends e).1) (label (ends e).2) a) (hw e)

/-- The general dual correlation cost bound. The only optimization
hypothesis is an ordinary feasible cut minimum; the permutation metric
and the active-sector perimeter are proved above. -/
theorem singleton_dual_cost_lower_bound
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ)
    (hw : ∀ e, 0 ≤ weight e)
    (hH : ∀ v, singletonHeight (label v) a ≤ H)
    (hpins : ∀ v b, boundary v = some b →
      singletonHeight (label v) a = if b then H else 0)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut) :
    (H : ℝ) * Triway.cutCost ends weight base +
      Triway.cutCost ends weight (activeCut label a) ≤
      ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label := by
  have hheight : (H : ℝ) * Triway.cutCost ends weight base ≤
      Coarea.heightEnergy ends weight (fun v => singletonHeight (label v) a) := by
    rw [Coarea.weighted_discrete_coarea ends weight _ H hH]
    calc
      (H : ℝ) * Triway.cutCost ends weight base =
          ∑ _k ∈ Finset.range H, Triway.cutCost ends weight base := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range H,
          Coarea.thresholdCutCost ends weight (fun v => singletonHeight (label v) a) k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [ReflectedEntropy.CutGapCoarea.threshold_cost_eq_high_cut_cost]
        exact hmin _ (ReflectedEntropy.CutGapCoarea.high_cut_boundary_feasible
          boundary _ H k (Finset.mem_range.mp hk) hpins)
  exact le_trans (add_le_add_right hheight _)
    (singleton_height_energy_add_active_cut_le ends weight label a hw)

/-- The `(k,1)` mixed moment has cost at least `(k−1)C₀+b_U`. -/
theorem singleton_dual_fin_cost_lower_bound
    {V E : Type*} [Fintype E]
    (k : ℕ) (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (label : V → Perm (Fin (k+1))) (a : Fin (k+1))
    (hw : ∀ e, 0 ≤ weight e)
    (hpins : ∀ v b, boundary v = some b →
      singletonHeight (label v) a = if b then k-1 else 0)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut) :
    ((k-1 : ℕ) : ℝ) * Triway.cutCost ends weight base +
      Triway.cutCost ends weight (activeCut label a) ≤
      ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label :=
  singleton_dual_cost_lower_bound ends weight boundary base label a (k-1) hw
    (fun v => singletonHeight_fin_bound k (label v) a) hpins hmin

/-- Equality in the scalar coarea bound forces every level to be the
strictly unique feasible cut minimum. -/
theorem scalar_levels_eq_unique_minimum
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (height : V → ℕ) (H : ℕ)
    (hH : ∀ v, height v ≤ H)
    (hpins : ∀ v b, boundary v = some b → height v = if b then H else 0)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base)
    (heq : Coarea.heightEnergy ends weight height =
      (H : ℝ) * Triway.cutCost ends weight base) :
    ∀ k < H, ReflectedEntropy.CutGapCoarea.highCut height k = base := by
  have hbase : ∀ k ∈ Finset.range H, Triway.cutCost ends weight base ≤
      Coarea.thresholdCutCost ends weight height k := by
    intro k hk
    rw [ReflectedEntropy.CutGapCoarea.threshold_cost_eq_high_cut_cost]
    exact hmin _ (ReflectedEntropy.CutGapCoarea.high_cut_boundary_feasible
      boundary height H k (Finset.mem_range.mp hk) hpins)
  have hsum : (∑ _k ∈ Finset.range H, Triway.cutCost ends weight base) =
      ∑ k ∈ Finset.range H, Coarea.thresholdCutCost ends weight height k := by
    rw [← Coarea.weighted_discrete_coarea ends weight height H hH, heq]
    simp [nsmul_eq_mul]
  have hlevels := (Finset.sum_eq_sum_iff_of_le hbase).mp hsum
  intro k hk
  apply hunique _ (ReflectedEntropy.CutGapCoarea.high_cut_boundary_feasible
    boundary height H k hk hpins)
  have hcost := hlevels k (Finset.mem_range.mpr hk)
  rw [ReflectedEntropy.CutGapCoarea.threshold_cost_eq_high_cut_cost] at hcost
  exact hcost.symm

/-- If all scalar levels are one Boolean cut, the height is its full
height indicator. This also includes the zero-height case. -/
theorem height_eq_indicator_of_levels_eq
    {V : Type*} (height : V → ℕ) (H : ℕ) (base : V → Bool)
    (hH : ∀ v, height v ≤ H)
    (hlevels : ∀ k < H, ReflectedEntropy.CutGapCoarea.highCut height k = base) :
    ∀ v, height v = if base v then H else 0 := by
  intro v
  cases hb : base v with
  | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_contra hn
      have hpos : 0 < height v := Nat.pos_of_ne_zero hn
      have h0 : 0 < H := lt_of_lt_of_le hpos (hH v)
      have h := congrFun (hlevels 0 h0) v
      simp [ReflectedEntropy.CutGapCoarea.highCut, hpos, hb] at h
  | true =>
      simp only [hb, ↓reduceIte]
      by_contra hn
      have hlt : height v < H := lt_of_le_of_ne (hH v) hn
      have h := congrFun (hlevels (height v) hlt) v
      simp [ReflectedEntropy.CutGapCoarea.highCut, hb] at h

/-- Equality in the singleton graph cost bound forces the scalar height
to be H on the unique outer wedge and zero on its complement. -/
theorem singleton_height_eq_wedge_of_energy_eq
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ)
    (hw : ∀ e, 0 ≤ weight e)
    (hH : ∀ v, singletonHeight (label v) a ≤ H)
    (hpins : ∀ v b, boundary v = some b →
      singletonHeight (label v) a = if b then H else 0)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base)
    (heq : ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label =
      (H : ℝ) * Triway.cutCost ends weight base +
        Triway.cutCost ends weight (activeCut label a)) :
    ∀ v, singletonHeight (label v) a = if base v then H else 0 := by
  have hupper := singleton_height_energy_add_active_cut_le ends weight label a hw
  have hlower : (H : ℝ) * Triway.cutCost ends weight base ≤
      Coarea.heightEnergy ends weight (fun v => singletonHeight (label v) a) := by
    rw [Coarea.weighted_discrete_coarea ends weight _ H hH]
    calc
      (H : ℝ) * Triway.cutCost ends weight base =
          ∑ _k ∈ Finset.range H, Triway.cutCost ends weight base := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range H,
          Coarea.thresholdCutCost ends weight (fun v => singletonHeight (label v) a) k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [ReflectedEntropy.CutGapCoarea.threshold_cost_eq_high_cut_cost]
        exact hmin _ (ReflectedEntropy.CutGapCoarea.high_cut_boundary_feasible
          boundary _ H k (Finset.mem_range.mp hk) hpins)
  have hheight : Coarea.heightEnergy ends weight (fun v => singletonHeight (label v) a) =
      (H : ℝ) * Triway.cutCost ends weight base := by
    rw [heq] at hupper
    linarith
  apply height_eq_indicator_of_levels_eq _ H base hH
  exact scalar_levels_eq_unique_minimum ends weight boundary base _ H hH hpins hmin
    hunique hheight

end ReflectedEntropy.SingletonMetric

#print axioms ReflectedEntropy.SingletonMetric.deleteLetter_fixes
#print axioms ReflectedEntropy.SingletonMetric.deleteLetter_of_fixed
#print axioms ReflectedEntropy.SingletonMetric.deleteLetter_support_subset
#print axioms ReflectedEntropy.SingletonMetric.deleteLetter_cycle_length
#print axioms ReflectedEntropy.SingletonMetric.deleteLetter_length_add_one
#print axioms ReflectedEntropy.SingletonMetric.movedFlag_le_length
#print axioms ReflectedEntropy.SingletonMetric.singletonHeight_add_flag
#print axioms ReflectedEntropy.SingletonMetric.singletonHeight_eq_delete_length
#print axioms ReflectedEntropy.SingletonMetric.distance_delete_add_one_of_fixed
#print axioms ReflectedEntropy.SingletonMetric.refined_length_triangle
#print axioms ReflectedEntropy.SingletonMetric.singletonHeight_cast
#print axioms ReflectedEntropy.SingletonMetric.singleton_metric_of_fixed_moved
#print axioms ReflectedEntropy.SingletonMetric.singleton_metric
#print axioms ReflectedEntropy.SingletonMetric.fixed_length_le_card_sub_two
#print axioms ReflectedEntropy.SingletonMetric.singletonHeight_le_card_sub_two
#print axioms ReflectedEntropy.SingletonMetric.singletonHeight_fin_bound
#print axioms ReflectedEntropy.SingletonMetric.singletonHeight_full_cycle
#print axioms ReflectedEntropy.SingletonMetric.flag_edge_cost
#print axioms ReflectedEntropy.SingletonMetric.singleton_height_energy_add_active_cut_le
#print axioms ReflectedEntropy.SingletonMetric.singleton_dual_cost_lower_bound
#print axioms ReflectedEntropy.SingletonMetric.singleton_dual_fin_cost_lower_bound
#print axioms ReflectedEntropy.SingletonMetric.scalar_levels_eq_unique_minimum
#print axioms ReflectedEntropy.SingletonMetric.height_eq_indicator_of_levels_eq
#print axioms ReflectedEntropy.SingletonMetric.singleton_height_eq_wedge_of_energy_eq
