import SingletonMetric
import Mathlib.Logic.Relation

/-!
# Uniqueness of the anchored singleton permutation lift

The singleton metric is proved in `SingletonMetric`. This module derives
edgewise saturation from equality of total energy, propagates permutation
labels along sector paths, and identifies the unique deletion lift.
Active graph anchoring is explicit. Inactive-component attachment is
derived from ordinary unique cut minimality. The Gaussian Wick realization
is not assumed as an axiom.
-/

namespace ReflectedEntropy.AnchoredDualLift

open Equiv ReflectedEntropy.PermutationLength ReflectedEntropy.SingletonMetric

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- There is a unique fixing permutation one unit from a moving one. -/
theorem fixed_distance_one_eq_delete (σ τ : Perm α) (a : α)
    (hσ : σ a = a) (hτ : τ a ≠ a) (hd : cayleyDistance σ τ = 1) :
    σ = deleteLetter τ a := by
  have h := distance_delete_add_one_of_fixed σ τ a hσ hτ
  rw [hd] at h
  have hz : cayleyDistance σ (deleteLetter τ a) = 0 := by omega
  exact (cayleyDistance_eq_zero_iff _ _).mp hz

omit [Fintype α] in
theorem activeCut_false_iff {V : Type*} (label : V → Perm α) (a : α) (v : V) :
    activeCut label a v = false ↔ label v a = a := by
  simp [activeCut]

omit [Fintype α] in
theorem activeCut_true_iff {V : Type*} (label : V → Perm α) (a : α) (v : V) :
    activeCut label a v = true ↔ label v a ≠ a := by
  simp [activeCut]

omit [Fintype α] in
theorem flag_eq_of_active_eq {V : Type*} (label : V → Perm α) (a : α) (u v : V)
    (h : activeCut label a u = activeCut label a v) :
    movedFlag (label u) a = movedFlag (label v) a := by
  by_cases hu : label u a = a <;> by_cases hv : label v a = a <;>
    simp_all [activeCut, movedFlag]

/-- Every edge must attain its coordinate lower bound when the total
energy attains it and all edge weights are strictly positive. -/
theorem edge_saturation_of_energy_eq
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (label : V → Perm α) (a : α)
    (hw : ∀ e, 0 < weight e)
    (heq : ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label =
      Coarea.heightEnergy ends weight (fun v => singletonHeight (label v) a) +
        Triway.cutCost ends weight (activeCut label a)) :
    ∀ e, (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) =
      |(singletonHeight (label (ends e).1) a : ℝ) - singletonHeight (label (ends e).2) a| +
      |(movedFlag (label (ends e).1) a : ℝ) - movedFlag (label (ends e).2) a| := by
  let coord : E → ℝ := fun e =>
    |(singletonHeight (label (ends e).1) a : ℝ) - singletonHeight (label (ends e).2) a| +
    |(movedFlag (label (ends e).1) a : ℝ) - movedFlag (label (ends e).2) a|
  have hle : ∀ e ∈ Finset.univ, weight e * coord e ≤
      weight e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
    intro e _
    exact mul_le_mul_of_nonneg_left (singleton_metric _ _ a) (hw e).le
  have hsum : (∑ e, weight e * coord e) =
      ∑ e, weight e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) := by
    change (∑ e, weight e * coord e) =
      ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label
    rw [heq]
    unfold coord Coarea.heightEnergy Triway.cutCost activeCut
    simp only [mul_add, Finset.sum_add_distrib, flag_edge_cost]
  have hterms := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  intro e
  have h := hterms e (Finset.mem_univ e)
  have hp := hw e
  change weight e * _ = weight e * _ at h
  dsimp only [coord] at h
  nlinarith

/-- Undirected adjacency for an arbitrary finite edge collection. -/
def adjacent {V E : Type*} (ends : E → V × V) (u v : V) : Prop :=
  ∃ e, ends e = (u,v) ∨ ends e = (v,u)

theorem adjacent_symm {V E : Type*} (ends : E → V × V) {u v : V}
    (h : adjacent ends u v) : adjacent ends v u := by
  obtain ⟨e, h | h⟩ := h
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

theorem adjacent_saturation
    {V E : Type*} (ends : E → V × V) (label : V → Perm α) (a : α)
    (hsat : ∀ e, (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) =
      |(singletonHeight (label (ends e).1) a : ℝ) - singletonHeight (label (ends e).2) a| +
      |(movedFlag (label (ends e).1) a : ℝ) - movedFlag (label (ends e).2) a|)
    {u v : V} (huv : adjacent ends u v) :
    (cayleyDistance (label u) (label v) : ℝ) =
      |(singletonHeight (label u) a : ℝ) - singletonHeight (label v) a| +
      |(movedFlag (label u) a : ℝ) - movedFlag (label v) a| := by
  obtain ⟨e, he | he⟩ := huv
  · simpa only [he] using hsat e
  · have h := hsat e
    simp only [he] at h
    rw [cayleyDistance_symm (label v) (label u),
      abs_sub_comm (singletonHeight (label v) a : ℝ),
      abs_sub_comm (movedFlag (label v) a : ℝ)] at h
    exact h

/-- A path step inside one Boolean sector of the outer wedge. -/
def sectorStep {V E : Type*} (ends : E → V × V) (base active : V → Bool)
    (sector : Bool) (u v : V) : Prop :=
  base u = true ∧ base v = true ∧ active u = sector ∧ active v = sector ∧
    adjacent ends u v

theorem sectorStep_symm {V E : Type*} (ends : E → V × V) (base active : V → Bool)
    (sector : Bool) {u v : V} (h : sectorStep ends base active sector u v) :
    sectorStep ends base active sector v u :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, adjacent_symm ends h.2.2.2.2⟩

theorem same_sector_edge_label_eq
    {V E : Type*} (ends : E → V × V) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ)
    (hheight : ∀ v, singletonHeight (label v) a = if base v then H else 0)
    (hsat : ∀ e, (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) =
      |(singletonHeight (label (ends e).1) a : ℝ) - singletonHeight (label (ends e).2) a| +
      |(movedFlag (label (ends e).1) a : ℝ) - movedFlag (label (ends e).2) a|)
    (sector : Bool) {u v : V}
    (huv : sectorStep ends base (activeCut label a) sector u v) :
    label u = label v := by
  have hh : singletonHeight (label u) a = singletonHeight (label v) a := by
    rw [hheight u, hheight v, huv.1, huv.2.1]
  have hf : movedFlag (label u) a = movedFlag (label v) a :=
    flag_eq_of_active_eq label a u v (huv.2.2.1.trans huv.2.2.2.1.symm)
  have h := adjacent_saturation ends label a hsat huv.2.2.2.2
  rw [hh, hf, sub_self, sub_self, abs_zero, zero_add] at h
  apply (cayleyDistance_eq_zero_iff _ _).mp
  exact_mod_cast h

theorem same_sector_path_label_eq
    {V E : Type*} (ends : E → V × V) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ)
    (hheight : ∀ v, singletonHeight (label v) a = if base v then H else 0)
    (hsat : ∀ e, (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) =
      |(singletonHeight (label (ends e).1) a : ℝ) - singletonHeight (label (ends e).2) a| +
      |(movedFlag (label (ends e).1) a : ℝ) - movedFlag (label (ends e).2) a|)
    (sector : Bool) {u v : V}
    (huv : Relation.ReflTransGen (sectorStep ends base (activeCut label a) sector) u v) :
    label u = label v := by
  induction huv with
  | refl => rfl
  | @tail v w hpath hstep ih =>
      exact ih.trans (same_sector_edge_label_eq ends base label a H hheight hsat sector hstep)

theorem inactive_active_edge_distance_one
    {V E : Type*} (ends : E → V × V) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ)
    (hheight : ∀ v, singletonHeight (label v) a = if base v then H else 0)
    (hsat : ∀ e, (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) =
      |(singletonHeight (label (ends e).1) a : ℝ) - singletonHeight (label (ends e).2) a| +
      |(movedFlag (label (ends e).1) a : ℝ) - movedFlag (label (ends e).2) a|)
    {u v : V} (hbu : base u = true) (hbv : base v = true)
    (hu : activeCut label a u = false) (hv : activeCut label a v = true)
    (huv : adjacent ends u v) : cayleyDistance (label u) (label v) = 1 := by
  have hh : singletonHeight (label u) a = singletonHeight (label v) a := by
    rw [hheight u, hheight v, hbu, hbv]
  have hfix := (activeCut_false_iff label a u).mp hu
  have hmove := (activeCut_true_iff label a v).mp hv
  have h := adjacent_saturation ends label a hsat huv
  simp only [hh, sub_self, abs_zero, zero_add, movedFlag, if_pos hfix,
    if_neg hmove, Nat.cast_zero, Nat.cast_one, zero_sub, abs_neg, abs_one] at h
  exact_mod_cast h

theorem outside_inactive_label_one
    {V : Type*} (base : V → Bool) (label : V → Perm α) (a : α) (H : ℕ)
    (hheight : ∀ v, singletonHeight (label v) a = if base v then H else 0)
    {v : V} (hb : base v = false) (ha : activeCut label a v = false) :
    label v = 1 := by
  have hf := (activeCut_false_iff label a v).mp ha
  have hh := hheight v
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hh
  have hl := singletonHeight_add_flag (label v) a
  simp only [hh, movedFlag, if_pos hf, zero_add] at hl
  exact (cayleyLength_eq_zero_iff _).mp hl.symm

/-- Sector paths anchored at the prescribed moving boundary permutation
and attached inactive components determine the entire permutation lift. -/
theorem unique_lift_of_sector_paths
    {V E : Type*} (ends : E → V × V) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ) (full : Perm α)
    (hfull : full a ≠ a)
    (hheight : ∀ v, singletonHeight (label v) a = if base v then H else 0)
    (hinside : ∀ v, activeCut label a v = true → base v = true)
    (hsat : ∀ e, (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ) =
      |(singletonHeight (label (ends e).1) a : ℝ) - singletonHeight (label (ends e).2) a| +
      |(movedFlag (label (ends e).1) a : ℝ) - movedFlag (label (ends e).2) a|)
    (hanchor : ∀ v, activeCut label a v = true →
      ∃ b, label b = full ∧
        Relation.ReflTransGen (sectorStep ends base (activeCut label a) true) v b)
    (hattach : ∀ v, base v = true → activeCut label a v = false →
      ∃ x y, Relation.ReflTransGen (sectorStep ends base (activeCut label a) false) v x ∧
        base x = true ∧ activeCut label a x = false ∧
        base y = true ∧ activeCut label a y = true ∧ adjacent ends x y) :
    ∀ v, label v = if base v then
      (if activeCut label a v then full else deleteLetter full a) else 1 := by
  have hactive : ∀ v, activeCut label a v = true → label v = full := by
    intro v hv
    obtain ⟨b, hb, hpath⟩ := hanchor v hv
    exact (same_sector_path_label_eq ends base label a H hheight hsat true hpath).trans hb
  intro v
  cases ha : activeCut label a v with
  | true =>
      have hb := hinside v ha
      simpa only [ha, hb, ↓reduceIte] using hactive v ha
  | false =>
      cases hb : base v with
      | false =>
          simpa only [ha, hb, Bool.false_eq_true, ↓reduceIte] using
            outside_inactive_label_one base label a H hheight hb ha
      | true =>
          obtain ⟨x, y, hpath, hbx, hax, hby, hay, hxy⟩ := hattach v hb ha
          have hvx := same_sector_path_label_eq ends base label a H hheight hsat false hpath
          have hy := hactive y hay
          have hd := inactive_active_edge_distance_one ends base label a H hheight hsat
            hbx hby hax hay hxy
          have hfix := (activeCut_false_iff label a x).mp hax
          rw [hy] at hd
          have hx := fixed_distance_one_eq_delete (label x) full a hfix hfull hd
          simpa only [ha, hb, Bool.false_eq_true, ↓reduceIte] using hvx.trans hx

/-- The height energy of a full-height Boolean indicator is exactly H
times its cut cost, including H=0. -/
theorem height_energy_indicator
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (base : V → Bool) (H : ℕ)
    (height : V → ℕ) (hheight : ∀ v, height v = if base v then H else 0) :
    Coarea.heightEnergy ends weight height = (H : ℝ) * Triway.cutCost ends weight base := by
  unfold Coarea.heightEnergy Triway.cutCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [hheight (ends e).1, hheight (ends e).2]
  cases hb₁ : base (ends e).1 <;> cases hb₂ : base (ends e).2 <;>
    simp [Triway.edgeCutCost,
      abs_of_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H), mul_comm]

/-- A minimum-energy assignment has the unique anchored permutation
lift. The graph's ordinary cut minimum and its uniqueness are explicit;
the metric, scalar rigidity, and edge saturation are derived. -/
theorem unique_lift_of_minimum_energy
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ) (full : Perm α)
    (hfull : full a ≠ a)
    (hw : ∀ e, 0 < weight e)
    (hH : ∀ v, singletonHeight (label v) a ≤ H)
    (hpins : ∀ v b, boundary v = some b →
      singletonHeight (label v) a = if b then H else 0)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base)
    (hinside : ∀ v, activeCut label a v = true → base v = true)
    (hanchor : ∀ v, activeCut label a v = true →
      ∃ b, label b = full ∧
        Relation.ReflTransGen (sectorStep ends base (activeCut label a) true) v b)
    (hattach : ∀ v, base v = true → activeCut label a v = false →
      ∃ x y, Relation.ReflTransGen (sectorStep ends base (activeCut label a) false) v x ∧
        base x = true ∧ activeCut label a x = false ∧
        base y = true ∧ activeCut label a y = true ∧ adjacent ends x y)
    (heq : ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label =
      (H : ℝ) * Triway.cutCost ends weight base +
        Triway.cutCost ends weight (activeCut label a)) :
    ∀ v, label v = if base v then
      (if activeCut label a v then full else deleteLetter full a) else 1 := by
  have hheight := singleton_height_eq_wedge_of_energy_eq ends weight boundary base label a H
    (fun e => (hw e).le) hH hpins hmin hunique heq
  have hcoord : ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label =
      Coarea.heightEnergy ends weight (fun v => singletonHeight (label v) a) +
        Triway.cutCost ends weight (activeCut label a) := by
    rw [height_energy_indicator ends weight base H _ hheight]
    exact heq
  exact unique_lift_of_sector_paths ends base label a H full hfull hheight hinside
    (edge_saturation_of_energy_eq ends weight label a hw hcoord) hanchor hattach

/-- Remove a Boolean subset from a Boolean cut. -/
def removeSubset {V : Type*} (base subset : V → Bool) : V → Bool :=
  fun v => base v && !(subset v)

theorem removeSubset_boundary_feasible
    {V : Type*} (boundary : V → Option Bool) (base subset : V → Bool)
    (hbase : ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (hfree : ∀ v b, boundary v = some b → subset v = false) :
    ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary (removeSubset base subset) := by
  intro v b hb
  have h := hbase v b hb
  simp [removeSubset, hfree v b hb, h]

/-- Removing a subset with no edge to the rest of the true region
cannot increase a nonnegatively weighted outer cut. -/
theorem removeSubset_cost_le_of_closed
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (base subset : V → Bool)
    (hw : ∀ e, 0 ≤ weight e)
    (hsub : ∀ v, subset v = true → base v = true)
    (hclosed : ∀ u v, subset u = true → base v = true → adjacent ends u v →
      subset v = true) :
    Triway.cutCost ends weight (removeSubset base subset) ≤ Triway.cutCost ends weight base := by
  unfold Triway.cutCost
  apply Finset.sum_le_sum
  intro e _
  have hsub₁ := hsub (ends e).1
  have hsub₂ := hsub (ends e).2
  have hclosed₁ : subset (ends e).1 = true → base (ends e).2 = true →
      subset (ends e).2 = true := fun hu hv => hclosed (ends e).1 (ends e).2 hu hv
        ⟨e, Or.inl (Prod.eta (ends e)).symm⟩
  have hclosed₂ : subset (ends e).2 = true → base (ends e).1 = true →
      subset (ends e).1 = true := fun hu hv => hclosed (ends e).2 (ends e).1 hu hv
        ⟨e, Or.inr (Prod.eta (ends e)).symm⟩
  have hweight := hw e
  cases hb₁ : base (ends e).1 <;> cases hb₂ : base (ends e).2 <;>
    cases hs₁ : subset (ends e).1 <;> cases hs₂ : subset (ends e).2 <;>
    simp_all [removeSubset, Triway.edgeCutCost]

/-- Every nonempty boundary-free subset of a unique outer minimum has
an edge to the rest of the true region. -/
theorem boundary_free_subset_has_exit
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base subset : V → Bool)
    (hw : ∀ e, 0 ≤ weight e)
    (hbase : ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (hsub : ∀ v, subset v = true → base v = true)
    (hne : ∃ v, subset v = true)
    (hfree : ∀ v b, boundary v = some b → subset v = false)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base) :
    ∃ u v, subset u = true ∧ base v = true ∧ subset v = false ∧ adjacent ends u v := by
  by_contra hno
  have hclosed : ∀ u v, subset u = true → base v = true → adjacent ends u v →
      subset v = true := by
    intro u v hu hv huv
    cases hsv : subset v with
    | true => rfl
    | false => exact False.elim (hno ⟨u, v, hu, hv, hsv, huv⟩)
  have hfeas := removeSubset_boundary_feasible boundary base subset hbase hfree
  have hcost := removeSubset_cost_le_of_closed ends weight base subset hw hsub hclosed
  have heq := le_antisymm hcost (hmin _ hfeas)
  have hcut := hunique _ hfeas heq
  obtain ⟨v, hv⟩ := hne
  have h := congrFun hcut v
  have hb := hsub v hv
  simp [removeSubset, hv, hb] at h

theorem sector_path_target
    {V E : Type*} (ends : E → V × V) (base active : V → Bool) (sector : Bool)
    {u v : V} (hbu : base u = true) (hau : active u = sector)
    (hpath : Relation.ReflTransGen (sectorStep ends base active sector) u v) :
    base v = true ∧ active v = sector := by
  induction hpath with
  | refl => exact ⟨hbu, hau⟩
  | tail _ hstep _ => exact ⟨hstep.2.1, hstep.2.2.2.1⟩

/-- The inactive-component attachment used in the dual proof follows
from unique cut minimality and activity of all true boundary terminals. -/
theorem inactive_component_attaches_of_unique_minimum
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base active : V → Bool)
    (hw : ∀ e, 0 ≤ weight e)
    (hbase : ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (hterm : ∀ v, boundary v = some true → active v = true)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base) :
    ∀ v, base v = true → active v = false →
      ∃ x y, Relation.ReflTransGen (sectorStep ends base active false) v x ∧
        base x = true ∧ active x = false ∧
        base y = true ∧ active y = true ∧ adjacent ends x y := by
  classical
  intro v hbv hav
  let component : V → Bool := fun x =>
    decide (Relation.ReflTransGen (sectorStep ends base active false) v x)
  have htarget : ∀ x, component x = true → base x = true ∧ active x = false := by
    intro x hx
    have hpath : Relation.ReflTransGen (sectorStep ends base active false) v x := by
      simpa only [component, decide_eq_true_eq] using hx
    exact sector_path_target ends base active false hbv hav hpath
  have hne : ∃ x, component x = true := by
    refine ⟨v, ?_⟩
    simp only [component, decide_eq_true_eq]
    exact Relation.ReflTransGen.refl
  have hfree : ∀ x b, boundary x = some b → component x = false := by
    intro x b hx
    cases hc : component x with
    | false => rfl
    | true =>
        have ht := htarget x hc
        cases b with
        | false =>
            have hb := hbase x false hx
            simp [hb] at ht
        | true =>
            have ha := hterm x hx
            simp [ha] at ht
  obtain ⟨x, y, hcx, hby, hcny, hxy⟩ := boundary_free_subset_has_exit ends weight
    boundary base component hw hbase (fun x hx => (htarget x hx).1) hne hfree hmin hunique
  have hpath : Relation.ReflTransGen (sectorStep ends base active false) v x := by
    simpa only [component, decide_eq_true_eq] using hcx
  have htx := htarget x hcx
  have hay : active y = true := by
    cases hy : active y with
    | true => rfl
    | false =>
        have hstep : sectorStep ends base active false x y :=
          ⟨htx.1, hby, htx.2, hy, hxy⟩
        have hreach := Relation.ReflTransGen.tail hpath hstep
        have hcy : component y = true := by
          simpa only [component, decide_eq_true_eq] using hreach
        simp [hcny] at hcy
  exact ⟨x, y, hpath, htx.1, htx.2, hby, hay, hxy⟩

/-- The complete anchored combinatorial uniqueness statement. The
inactive attachment is proved from the unique minimum, rather than
assumed. Active components have explicit paths to true boundary pins. -/
theorem unique_lift_of_unique_cut_and_boundary_anchors
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool)
    (label : V → Perm α) (a : α) (H : ℕ) (full : Perm α)
    (hfull : full a ≠ a)
    (hw : ∀ e, 0 < weight e)
    (hbase : ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (hH : ∀ v, singletonHeight (label v) a ≤ H)
    (hpins : ∀ v b, boundary v = some b →
      singletonHeight (label v) a = if b then H else 0)
    (hboundary : ∀ v, boundary v = some true → label v = full)
    (hmin : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight base ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight base → cut = base)
    (hinside : ∀ v, activeCut label a v = true → base v = true)
    (hanchor : ∀ v, activeCut label a v = true →
      ∃ b, boundary b = some true ∧
        Relation.ReflTransGen (sectorStep ends base (activeCut label a) true) v b)
    (heq : ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label =
      (H : ℝ) * Triway.cutCost ends weight base +
        Triway.cutCost ends weight (activeCut label a)) :
    ∀ v, label v = if base v then
      (if activeCut label a v then full else deleteLetter full a) else 1 := by
  have hterm : ∀ v, boundary v = some true → activeCut label a v = true := by
    intro v hv
    apply (activeCut_true_iff label a v).mpr
    rw [hboundary v hv]
    exact hfull
  apply unique_lift_of_minimum_energy ends weight boundary base label a H full hfull hw
    hH hpins hmin hunique hinside
  · intro v hv
    obtain ⟨b, hb, hpath⟩ := hanchor v hv
    exact ⟨b, hboundary b hb, hpath⟩
  · exact inactive_component_attaches_of_unique_minimum ends weight boundary base
      (activeCut label a) (fun e => (hw e).le) hbase hterm hmin hunique
  · exact heq

/-- The canonical singleton assignment on an outer wedge and active set. -/
def canonicalLabel {V : Type*} (base active : V → Bool) (full : Perm α) (a : α) :
    V → Perm α :=
  fun v => if base v then (if active v then full else deleteLetter full a) else 1

theorem delete_distance_one (full : Perm α) (a : α) (hfull : full a ≠ a) :
    cayleyDistance full (deleteLetter full a) = 1 := by
  have h := distance_delete_add_one_of_fixed (deleteLetter full a) full a
    (deleteLetter_fixes full a) hfull
  rw [cayleyDistance_self, zero_add, cayleyDistance_symm (deleteLetter full a) full] at h
  exact h.symm

theorem cayleyDistance_one_right (σ : Perm α) : cayleyDistance σ 1 = cayleyLength σ := by
  simp [cayleyDistance]

theorem cayleyDistance_one_left (σ : Perm α) : cayleyDistance 1 σ = cayleyLength σ := by
  rw [cayleyDistance_symm, cayleyDistance_one_right]

omit [Fintype α] in
theorem canonical_activeCut
    {V : Type*} (base active : V → Bool) (full : Perm α) (a : α)
    (hfull : full a ≠ a) (hinside : ∀ v, active v = true → base v = true) :
    activeCut (canonicalLabel base active full a) a = active := by
  funext v
  have hi := hinside v
  cases hb : base v <;> cases ha : active v <;>
    simp_all [activeCut, canonicalLabel, deleteLetter_fixes, hfull]

/-- The canonical assignment attains exactly the mixed singleton
baseline and active perimeter. No anchoring is needed for existence. -/
theorem canonical_energy
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (base active : V → Bool)
    (full : Perm α) (a : α) (H : ℕ)
    (hfull : full a ≠ a) (hheight : singletonHeight full a = H)
    (hinside : ∀ v, active v = true → base v = true) :
    ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight
        (canonicalLabel base active full a) =
      (H : ℝ) * Triway.cutCost ends weight base + Triway.cutCost ends weight active := by
  have hfull_len : cayleyLength full = H+1 := by
    have h := singletonHeight_add_flag full a
    simpa only [hheight, movedFlag, if_neg hfull] using h.symm
  have hdel_len : cayleyLength (deleteLetter full a) = H := by
    rw [← singletonHeight_eq_delete_length, hheight]
  have hdf := delete_distance_one full a hfull
  have hfd : cayleyDistance (deleteLetter full a) full = 1 := by
    rw [cayleyDistance_symm]
    exact hdf
  unfold ReflectedEntropy.PermutationCoarea.permutationEnergy Triway.cutCost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hi₁ := hinside (ends e).1
  have hi₂ := hinside (ends e).2
  cases hb₁ : base (ends e).1 <;> cases hb₂ : base (ends e).2 <;>
    cases ha₁ : active (ends e).1 <;> cases ha₂ : active (ends e).2 <;>
    simp_all [canonicalLabel, Triway.edgeCutCost, cayleyDistance_self,
      cayleyDistance_one_left, cayleyDistance_one_right, Nat.cast_add, Nat.cast_one] <;> ring

end ReflectedEntropy.AnchoredDualLift

#print axioms ReflectedEntropy.AnchoredDualLift.fixed_distance_one_eq_delete
#print axioms ReflectedEntropy.AnchoredDualLift.activeCut_false_iff
#print axioms ReflectedEntropy.AnchoredDualLift.activeCut_true_iff
#print axioms ReflectedEntropy.AnchoredDualLift.flag_eq_of_active_eq
#print axioms ReflectedEntropy.AnchoredDualLift.edge_saturation_of_energy_eq
#print axioms ReflectedEntropy.AnchoredDualLift.adjacent_symm
#print axioms ReflectedEntropy.AnchoredDualLift.adjacent_saturation
#print axioms ReflectedEntropy.AnchoredDualLift.sectorStep_symm
#print axioms ReflectedEntropy.AnchoredDualLift.same_sector_edge_label_eq
#print axioms ReflectedEntropy.AnchoredDualLift.same_sector_path_label_eq
#print axioms ReflectedEntropy.AnchoredDualLift.inactive_active_edge_distance_one
#print axioms ReflectedEntropy.AnchoredDualLift.outside_inactive_label_one
#print axioms ReflectedEntropy.AnchoredDualLift.unique_lift_of_sector_paths
#print axioms ReflectedEntropy.AnchoredDualLift.height_energy_indicator
#print axioms ReflectedEntropy.AnchoredDualLift.unique_lift_of_minimum_energy
#print axioms ReflectedEntropy.AnchoredDualLift.removeSubset_boundary_feasible
#print axioms ReflectedEntropy.AnchoredDualLift.removeSubset_cost_le_of_closed
#print axioms ReflectedEntropy.AnchoredDualLift.boundary_free_subset_has_exit
#print axioms ReflectedEntropy.AnchoredDualLift.sector_path_target
#print axioms ReflectedEntropy.AnchoredDualLift.inactive_component_attaches_of_unique_minimum
#print axioms ReflectedEntropy.AnchoredDualLift.unique_lift_of_unique_cut_and_boundary_anchors
#print axioms ReflectedEntropy.AnchoredDualLift.delete_distance_one
#print axioms ReflectedEntropy.AnchoredDualLift.cayleyDistance_one_right
#print axioms ReflectedEntropy.AnchoredDualLift.cayleyDistance_one_left
#print axioms ReflectedEntropy.AnchoredDualLift.canonical_activeCut
#print axioms ReflectedEntropy.AnchoredDualLift.canonical_energy
