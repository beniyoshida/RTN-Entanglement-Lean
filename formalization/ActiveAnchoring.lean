import RegionRestriction
import AnchoredDualLift

/-!
# Active component anchoring from the actual replica optimization

Removing an unanchored component lowers outer perimeter by its positive
boundary cost and cannot increase its internal A:B minimum. Therefore an
optimizing real-index region has paths from every vertex to an AB pin.
The paths use exactly the sector relation of `AnchoredDualLift`.
-/

namespace ReflectedEntropy.ActiveAnchoring

open ReflectedEntropy.Triway ReflectedEntropy.RegionRestriction
open ReflectedEntropy.FiniteCutGap ReflectedEntropy.AnchoredDualLift

theorem removeSubset_subset {V : Type*} (region subset : V → Bool) :
    RegionLE (removeSubset region subset) region := by
  intro v hv
  cases hr : region v <;> simp_all [removeSubset]

/-- Removing a union of internal connected components removes exactly
their outer perimeter. The identity allows arbitrary real weights. -/
theorem cutCost_remove_component_identity
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (region subset : V → Bool)
    (hsub : RegionLE subset region)
    (hclosed : ∀ u v, subset u = true → region v = true → adjacent ends u v →
      subset v = true) :
    cutCost ends weight (removeSubset region subset) + cutCost ends weight subset =
      cutCost ends weight region := by
  unfold cutCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hsub₁ := hsub (ends e).1
  have hsub₂ := hsub (ends e).2
  have hclosed₁ : subset (ends e).1 = true → region (ends e).2 = true →
      subset (ends e).2 = true := fun hu hv => hclosed (ends e).1 (ends e).2 hu hv
        ⟨e, Or.inl (Prod.eta (ends e)).symm⟩
  have hclosed₂ : subset (ends e).2 = true → region (ends e).1 = true →
      subset (ends e).1 = true := fun hu hv => hclosed (ends e).2 (ends e).1 hu hv
        ⟨e, Or.inr (Prod.eta (ends e)).symm⟩
  cases hr₁ : region (ends e).1 <;> cases hr₂ : region (ends e).2 <;>
    cases hs₁ : subset (ends e).1 <;> cases hs₂ : subset (ends e).2 <;>
    simp_all [removeSubset, edgeCutCost]

theorem cutCost_pos_of_crossing_edge
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ) (cut : V → Bool)
    (hw : ∀ e, 0 < weight e) (e : E)
    (hcross : cut (ends e).1 ≠ cut (ends e).2) :
    0 < cutCost ends weight cut := by
  have hle : edgeCutCost (weight e) (cut (ends e).1) (cut (ends e).2) ≤
      cutCost ends weight cut :=
    Finset.single_le_sum (fun i _ => edgeCutCost_nonneg (weight i) (hw i).le
      (cut (ends i).1) (cut (ends i).2))
      (Finset.mem_univ e)
  rw [edgeCutCost, if_neg hcross] at hle
  exact lt_of_lt_of_le (hw e) hle

/-- A nonempty boundary-free subset of a unique minimizing wedge has
positive perimeter; strict positivity follows from an actual crossing edge. -/
theorem boundary_free_subset_perimeter_pos
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (base subset : V → Bool)
    (hw : ∀ e, 0 < weight e)
    (hbase : BooleanBoundaryFeasible boundary base)
    (hsub : RegionLE subset base)
    (hne : ∃ v, subset v = true)
    (hfree : ∀ v b, boundary v = some b → subset v = false)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible boundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base) :
    0 < cutCost ends weight subset := by
  obtain ⟨u, v, hu, _, hv, e, he | he⟩ := boundary_free_subset_has_exit ends weight
    boundary base subset (fun e => (hw e).le) hbase hsub hne hfree hmin hunique
  · apply cutCost_pos_of_crossing_edge ends weight subset hw e
    simp [he, hu, hv]
  · apply cutCost_pos_of_crossing_edge ends weight subset hw e
    simp [he, hu, hv]

/-- Actual component deletion strictly improves the real replica objective.
Both the outer perimeter identity and internal-minimum comparison are proved. -/
theorem replicaCost_remove_unanchored_component_lt
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (outerBoundary internalBoundary : V → Option Bool)
    (region base subset : V → Bool)
    (hw : ∀ e, 0 < weight e)
    (hbase : BooleanBoundaryFeasible outerBoundary base)
    (hsub : RegionLE subset region) (hregion : RegionLE region base)
    (hne : ∃ v, subset v = true)
    (hfree : ∀ v b, outerBoundary v = some b → subset v = false)
    (hclosed : ∀ u v, subset u = true → region v = true → adjacent ends u v →
      subset v = true)
    (hmin : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base)
    (aRemoved aOriginal n : ℝ) (hn : 1 < n)
    (haRemoved : IsInternalMinimum ends weight internalBoundary
      (removeSubset region subset) aRemoved)
    (haOriginal : IsInternalMinimum ends weight internalBoundary region aOriginal) :
    replicaCost n (cutCost ends weight (removeSubset region subset) - cutCost ends weight base)
      aRemoved < replicaCost n (cutCost ends weight region - cutCost ends weight base) aOriginal := by
  have hsubbase : RegionLE subset base := fun v hv => hregion v (hsub v hv)
  have hpositive := boundary_free_subset_perimeter_pos ends weight outerBoundary base subset
    hw hbase hsubbase hne hfree hmin hunique
  have houter := cutCost_remove_component_identity ends weight region subset hsub hclosed
  have hinner := internal_minimum_mono ends weight (fun e => (hw e).le) internalBoundary
    (removeSubset region subset) region (removeSubset_subset region subset)
    aRemoved aOriginal haRemoved haOriginal
  unfold replicaCost
  nlinarith

/-- An optimizing replica region has no nonempty boundary-free component
closed under adjacency within that region. -/
theorem replica_minimizer_no_unanchored_component
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (outerBoundary internalBoundary : V → Option Bool)
    (region base subset : V → Bool)
    (hw : ∀ e, 0 < weight e)
    (hregionFeasible : BooleanBoundaryFeasible outerBoundary region)
    (hbase : BooleanBoundaryFeasible outerBoundary base)
    (hsub : RegionLE subset region) (hregion : RegionLE region base)
    (hne : ∃ v, subset v = true)
    (hfree : ∀ v b, outerBoundary v = some b → subset v = false)
    (hclosed : ∀ u v, subset u = true → region v = true → adjacent ends u v →
      subset v = true)
    (hmin : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base)
    (a : (V → Bool) → ℝ)
    (ha : ∀ s, IsInternalMinimum ends weight internalBoundary s (a s))
    (n : ℝ) (hn : 1 < n)
    (hopt : ∀ s, BooleanBoundaryFeasible outerBoundary s →
      replicaCost n (cutCost ends weight region - cutCost ends weight base) (a region) ≤
      replicaCost n (cutCost ends weight s - cutCost ends weight base) (a s)) : False := by
  have hstrict := replicaCost_remove_unanchored_component_lt ends weight outerBoundary
    internalBoundary region base subset hw hbase hsub hregion hne hfree hclosed hmin hunique
    (a (removeSubset region subset)) (a region) n hn (ha _) (ha region)
  have hfeas := removeSubset_boundary_feasible outerBoundary region subset hregionFeasible hfree
  exact (not_lt_of_ge (hopt _ hfeas)) hstrict

/-- Every vertex in an actual optimizing real-index region has a path
inside that active region to an AB boundary terminal. The outer wedge
containment is derived from the optimization as well. -/
theorem replica_minimizer_anchored
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (outerBoundary internalBoundary : V → Option Bool) (region base : V → Bool)
    (hw : ∀ e, 0 < weight e)
    (hregionFeasible : BooleanBoundaryFeasible outerBoundary region)
    (hbase : BooleanBoundaryFeasible outerBoundary base)
    (hmin : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base)
    (a : (V → Bool) → ℝ)
    (ha : ∀ s, IsInternalMinimum ends weight internalBoundary s (a s))
    (n : ℝ) (hn : 1 < n)
    (hopt : ∀ s, BooleanBoundaryFeasible outerBoundary s →
      replicaCost n (cutCost ends weight region - cutCost ends weight base) (a region) ≤
      replicaCost n (cutCost ends weight s - cutCost ends weight base) (a s)) :
    ∀ v, region v = true → ∃ b, outerBoundary b = some true ∧
      Relation.ReflTransGen (sectorStep ends base region true) v b := by
  classical
  have hregion := replica_minimizer_subset ends weight (fun e => (hw e).le)
    outerBoundary internalBoundary region base hregionFeasible hbase hmin hunique a ha n hn hopt
  intro v hv
  by_contra hno
  let component : V → Bool := fun x =>
    decide (Relation.ReflTransGen (sectorStep ends base region true) v x)
  have htarget : ∀ x, component x = true → base x = true ∧ region x = true := by
    intro x hx
    have hpath : Relation.ReflTransGen (sectorStep ends base region true) v x := by
      simpa only [component, decide_eq_true_eq] using hx
    exact sector_path_target ends base region true (hregion v hv) hv hpath
  have hne : ∃ x, component x = true := by
    refine ⟨v, ?_⟩
    simp only [component, decide_eq_true_eq]
    exact Relation.ReflTransGen.refl
  have hfree : ∀ x b, outerBoundary x = some b → component x = false := by
    intro x b hx
    cases hc : component x with
    | false => rfl
    | true =>
        have ht := htarget x hc
        cases b with
        | false =>
            have hf := hregionFeasible x false hx
            simp [hf] at ht
        | true =>
            have hpath : Relation.ReflTransGen (sectorStep ends base region true) v x := by
              simpa only [component, decide_eq_true_eq] using hc
            exact False.elim (hno ⟨x, hx, hpath⟩)
  have hclosed : ∀ x y, component x = true → region y = true → adjacent ends x y →
      component y = true := by
    intro x y hx hy hxy
    have htx := htarget x hx
    have hpath : Relation.ReflTransGen (sectorStep ends base region true) v x := by
      simpa only [component, decide_eq_true_eq] using hx
    have hstep : sectorStep ends base region true x y :=
      ⟨htx.1, hregion y hy, htx.2, hy, hxy⟩
    have hreach := Relation.ReflTransGen.tail hpath hstep
    simpa only [component, decide_eq_true_eq] using hreach
  exact replica_minimizer_no_unanchored_component ends weight outerBoundary internalBoundary
    region base component hw hregionFeasible hbase (fun x hx => (htarget x hx).2) hregion
    hne hfree hclosed hmin hunique a ha n hn hopt

section Permutations

open Equiv ReflectedEntropy.PermutationLength ReflectedEntropy.SingletonMetric

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Actual real-index optimization supplies the anchoring needed for
unique mixed singleton permutation attainment. No anchoring or inactive
attachment hypothesis is retained. -/
theorem optimal_region_unique_dual_lift
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (weight : E → ℝ)
    (outerBoundary internalBoundary : V → Option Bool) (region base : V → Bool)
    (label : V → Perm α) (point : α) (H : ℕ) (full : Perm α)
    (hfull : full point ≠ point)
    (hw : ∀ e, 0 < weight e)
    (hregionFeasible : BooleanBoundaryFeasible outerBoundary region)
    (hbase : BooleanBoundaryFeasible outerBoundary base)
    (hmin : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight base ≤ cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible outerBoundary cut →
      cutCost ends weight cut = cutCost ends weight base → cut = base)
    (a : (V → Bool) → ℝ)
    (ha : ∀ s, IsInternalMinimum ends weight internalBoundary s (a s))
    (n : ℝ) (hn : 1 < n)
    (hopt : ∀ s, BooleanBoundaryFeasible outerBoundary s →
      replicaCost n (cutCost ends weight region - cutCost ends weight base) (a region) ≤
      replicaCost n (cutCost ends weight s - cutCost ends weight base) (a s))
    (hflags : activeCut label point = region)
    (hH : ∀ v, singletonHeight (label v) point ≤ H)
    (hpins : ∀ v b, outerBoundary v = some b →
      singletonHeight (label v) point = if b then H else 0)
    (hboundary : ∀ v, outerBoundary v = some true → label v = full)
    (heq : ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label =
      (H : ℝ) * cutCost ends weight base + cutCost ends weight region) :
    label = canonicalLabel base region full point := by
  have hregion := replica_minimizer_subset ends weight (fun e => (hw e).le)
    outerBoundary internalBoundary region base hregionFeasible hbase hmin hunique a ha n hn hopt
  have hanchor := replica_minimizer_anchored ends weight outerBoundary internalBoundary
    region base hw hregionFeasible hbase hmin hunique a ha n hn hopt
  have hinside : ∀ v, activeCut label point v = true → base v = true := by
    simpa only [hflags] using hregion
  have hanchored : ∀ v, activeCut label point v = true →
      ∃ b, outerBoundary b = some true ∧
        Relation.ReflTransGen (sectorStep ends base (activeCut label point) true) v b := by
    simpa only [hflags] using hanchor
  have henergy : ReflectedEntropy.PermutationCoarea.permutationEnergy ends weight label =
      (H : ℝ) * cutCost ends weight base + cutCost ends weight (activeCut label point) := by
    simpa only [hflags] using heq
  have hlift := unique_lift_of_unique_cut_and_boundary_anchors ends weight outerBoundary base
    label point H full hfull hw hbase hH hpins hboundary hmin hunique hinside hanchored henergy
  funext v
  simpa only [hflags, canonicalLabel] using hlift v

end Permutations

end ReflectedEntropy.ActiveAnchoring

#print axioms ReflectedEntropy.ActiveAnchoring.removeSubset_subset
#print axioms ReflectedEntropy.ActiveAnchoring.cutCost_remove_component_identity
#print axioms ReflectedEntropy.ActiveAnchoring.cutCost_pos_of_crossing_edge
#print axioms ReflectedEntropy.ActiveAnchoring.boundary_free_subset_perimeter_pos
#print axioms ReflectedEntropy.ActiveAnchoring.replicaCost_remove_unanchored_component_lt
#print axioms ReflectedEntropy.ActiveAnchoring.replica_minimizer_no_unanchored_component
#print axioms ReflectedEntropy.ActiveAnchoring.replica_minimizer_anchored
#print axioms ReflectedEntropy.ActiveAnchoring.optimal_region_unique_dual_lift
