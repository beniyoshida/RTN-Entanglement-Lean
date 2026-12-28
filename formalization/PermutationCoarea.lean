import PermutationLength
import CutGapCoarea

/-!
# Permutation-valued graph energy and the cut-gap coarea bound

Permutation distance, defined with all cycles including fixed points,
dominates the change of a distance potential on each edge.  Nonnegative
weights therefore make permutation energy dominate height energy.  The
proved finite coarea and boundary-cut gap theorems then give the desired
`H*C₀ + ℓ*gap` lower bound.

For permutations on `2*ℓ` letters, an active derangement supplies the
marked-height condition, while every permutation height is at most
`2*ℓ-1`.  Boundary values and the unique graph minimum are explicit
hypotheses.  No Wick integration, concentration theorem, or identification
of a random-tensor moment with this graph energy is asserted here.
-/

namespace ReflectedEntropy.PermutationCoarea

open Equiv
open ReflectedEntropy.PermutationLength
open ReflectedEntropy.FiniteCutGap

section Permutations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a nonempty type, every permutation has at least one cycle when
fixed points are included. -/
theorem fullCycleCount_pos [Nonempty α] (σ : Perm α) : 0 < fullCycleCount σ := by
  by_cases hσ : σ = 1
  · subst σ
    simpa only [fullCycleCount, Perm.support_one, Finset.card_empty,
      Nat.sub_zero, Perm.cycleFactorsFinset_one, Nat.add_zero] using
      (Fintype.card_pos : 0 < Fintype.card α)
  · have h := Perm.card_cycleType_pos.mpr hσ
    rw [cycleType_card] at h
    unfold fullCycleCount
    omega

/-- The sharp uniform height bound, including the empty-type case. -/
theorem cayleyLength_le_card_sub_one (σ : Perm α) :
    cayleyLength σ ≤ Fintype.card α - 1 := by
  by_cases hα : Fintype.card α = 0
  · have h := cayleyLength_le_card σ
    omega
  · haveI : Nonempty α := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hα)
    have hc := fullCycleCount_pos σ
    have hs := cayleyLength_add_fullCycleCount σ
    omega

theorem cayleyDistance_le_card_sub_one (σ τ : Perm α) :
    cayleyDistance σ τ ≤ Fintype.card α - 1 := cayleyLength_le_card_sub_one _

/-- A single cycle moving every letter has the maximum possible length. -/
theorem cayleyLength_full_cycle (σ : Perm α)
    (hcycle : σ.IsCycle) (hmoves : ∀ x, σ x ≠ x) :
    cayleyLength σ = Fintype.card α - 1 := by
  have h := cycle_length_add_one σ hcycle
  rw [derangement_support_card σ hmoves] at h
  omega

end Permutations

/-- A centered replica derangement gives a distance height at least `ℓ`.
The derangement is the shifted permutation when the base is nonidentity. -/
theorem derangement_distance_lower_bound (ℓ : ℕ)
    (base σ : Perm (Fin (2 * ℓ)))
    (hσ : ∀ x, (σ * base⁻¹) x ≠ x) :
    ℓ ≤ cayleyDistance σ base :=
  derangement_length_lower_bound ℓ (σ * base⁻¹) hσ

section FiniteGraph

variable {V E α : Type*} [Fintype E] [Fintype α] [DecidableEq α]

/-- The graph energy with permutation-distance edge costs. -/
def permutationEnergy (ends : E → V × V) (weight : E → ℝ)
    (label : V → Perm α) : ℝ :=
  ∑ e, weight e * (cayleyDistance (label (ends e).1) (label (ends e).2) : ℝ)

/-- Integer height given by distance to a fixed permutation. -/
def potentialHeight (label : V → Perm α) (base : Perm α) : V → ℕ :=
  fun v => cayleyDistance (label v) base

/-- The scalar triangle inequality bounds each height difference by the
permutation edge distance. Nonnegative edge weights preserve this bound. -/
theorem height_energy_le_permutation_energy
    (ends : E → V × V) (weight : E → ℝ) (label : V → Perm α) (base : Perm α)
    (hw : ∀ e, 0 ≤ weight e) :
    Coarea.heightEnergy ends weight (potentialHeight label base) ≤
      permutationEnergy ends weight label := by
  unfold Coarea.heightEnergy permutationEnergy potentialHeight
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left
    (distance_potential_lipschitz base (label (ends e).1) (label (ends e).2)) (hw e)

theorem potential_height_bound (label : V → Perm α) (base : Perm α) :
    ∀ v, potentialHeight label base v ≤ Fintype.card α - 1 := by
  intro v
  exact cayleyDistance_le_card_sub_one (label v) base

/-- Concrete low-side boundary labels give the height pins required
by the low-cut coarea theorem. -/
theorem low_boundary_pins_of_labels
    (boundary : V → Option Bool) (label : V → Perm α) (base far : Perm α) (H : ℕ)
    (hfar : cayleyDistance far base = H)
    (hpins : ∀ v b, boundary v = some b → label v = if b then base else far) :
    ∀ v b, boundary v = some b →
      potentialHeight label base v = if b then 0 else H := by
  intro v b hb
  cases b with
  | false => simpa only [potentialHeight, Bool.false_eq_true, if_false, hpins v false hb]
      using hfar
  | true => simp only [potentialHeight, hpins v true hb, if_true, cayleyDistance_self]

/-- Concrete high-side boundary labels give the opposite height pins. -/
theorem high_boundary_pins_of_labels
    (boundary : V → Option Bool) (label : V → Perm α) (base far : Perm α) (H : ℕ)
    (hfar : cayleyDistance far base = H)
    (hpins : ∀ v b, boundary v = some b → label v = if b then far else base) :
    ∀ v b, boundary v = some b →
      potentialHeight label base v = if b then H else 0 := by
  intro v b hb
  cases b with
  | false => simp only [potentialHeight, hpins v false hb, Bool.false_eq_true, if_false,
      cayleyDistance_self]
  | true => simpa only [potentialHeight, hpins v true hb, if_true] using hfar

/-- Left-oriented permutation-energy lower bound from actual boundary
feasibility and graph-cut optimality/gap hypotheses. -/
theorem low_cut_permutation_energy_gap
    (ends : E → V × V) (weight : E → ℝ) (label : V → Perm α) (basePerm : Perm α)
    (boundary : V → Option Bool) (baseCut : V → Bool)
    (H ℓ : ℕ) (gap : ℝ) (marked : V)
    (hw : ∀ e, 0 ≤ weight e)
    (hH : ∀ v, potentialHeight label basePerm v ≤ H) (hℓH : ℓ ≤ H)
    (hpins : ∀ v b, boundary v = some b →
      potentialHeight label basePerm v = if b then 0 else H)
    (hmarked : baseCut marked = true) (hheight : ℓ ≤ potentialHeight label basePerm marked)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight baseCut ≤ Triway.cutCost ends weight cut)
    (hgap : ∀ cut, BooleanBoundaryFeasible boundary cut → cut ≠ baseCut →
      Triway.cutCost ends weight baseCut + gap ≤ Triway.cutCost ends weight cut) :
    (H : ℝ) * Triway.cutCost ends weight baseCut + (ℓ : ℝ) * gap ≤
      permutationEnergy ends weight label := by
  exact (CutGapCoarea.low_cut_height_energy_gap ends weight boundary baseCut
    (potentialHeight label basePerm) H ℓ gap marked hH hℓH hpins hmarked hheight hmin hgap).trans
    (height_energy_le_permutation_energy ends weight label basePerm hw)

/-- Right-oriented permutation-energy lower bound, with the high cut
on the true side of the boundary labels. -/
theorem high_cut_permutation_energy_gap
    (ends : E → V × V) (weight : E → ℝ) (label : V → Perm α) (basePerm : Perm α)
    (boundary : V → Option Bool) (baseCut : V → Bool)
    (H ℓ : ℕ) (gap : ℝ) (marked : V)
    (hw : ∀ e, 0 ≤ weight e)
    (hH : ∀ v, potentialHeight label basePerm v ≤ H) (hℓH : ℓ ≤ H)
    (hpins : ∀ v b, boundary v = some b →
      potentialHeight label basePerm v = if b then H else 0)
    (hmarked : baseCut marked = false) (hheight : ℓ ≤ potentialHeight label basePerm marked)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight baseCut ≤ Triway.cutCost ends weight cut)
    (hgap : ∀ cut, BooleanBoundaryFeasible boundary cut → cut ≠ baseCut →
      Triway.cutCost ends weight baseCut + gap ≤ Triway.cutCost ends weight cut) :
    (H : ℝ) * Triway.cutCost ends weight baseCut + (ℓ : ℝ) * gap ≤
      permutationEnergy ends weight label := by
  exact (CutGapCoarea.high_cut_height_energy_gap ends weight boundary baseCut
    (potentialHeight label basePerm) H ℓ gap marked hH hℓH hpins hmarked hheight hmin hgap).trans
    (height_energy_le_permutation_energy ends weight label basePerm hw)

end FiniteGraph

section ActiveDerangement

variable {V E : Type*} [Fintype E]

/-- For `2*ℓ` replicas the active derangement and sharp uniform height
bound automatically supply both numerical hypotheses of the low-cut bound. -/
theorem active_derangement_low_cut_energy_gap
    (ℓ : ℕ) (ends : E → V × V) (weight : E → ℝ)
    (label : V → Perm (Fin (2 * ℓ))) (basePerm : Perm (Fin (2 * ℓ)))
    (boundary : V → Option Bool) (baseCut : V → Bool) (gap : ℝ) (marked : V)
    (hw : ∀ e, 0 ≤ weight e)
    (hpins : ∀ v b, boundary v = some b →
      potentialHeight label basePerm v = if b then 0 else 2 * ℓ - 1)
    (hmarked : baseCut marked = true)
    (hactive : ∀ x, (label marked * basePerm⁻¹) x ≠ x)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight baseCut ≤ Triway.cutCost ends weight cut)
    (hgap : ∀ cut, BooleanBoundaryFeasible boundary cut → cut ≠ baseCut →
      Triway.cutCost ends weight baseCut + gap ≤ Triway.cutCost ends weight cut) :
    ((2 * ℓ - 1 : ℕ) : ℝ) * Triway.cutCost ends weight baseCut + (ℓ : ℝ) * gap ≤
      permutationEnergy ends weight label := by
  have hH : ∀ v, potentialHeight label basePerm v ≤ 2 * ℓ - 1 := by
    simpa only [Fintype.card_fin] using potential_height_bound label basePerm
  have hheight := derangement_distance_lower_bound ℓ basePerm (label marked) hactive
  exact low_cut_permutation_energy_gap ends weight label basePerm boundary baseCut
    (2 * ℓ - 1) ℓ gap marked hw hH (hheight.trans (hH marked))
    hpins hmarked hheight hmin hgap

/-- The corresponding active-derangement bound in the high-cut orientation. -/
theorem active_derangement_high_cut_energy_gap
    (ℓ : ℕ) (ends : E → V × V) (weight : E → ℝ)
    (label : V → Perm (Fin (2 * ℓ))) (basePerm : Perm (Fin (2 * ℓ)))
    (boundary : V → Option Bool) (baseCut : V → Bool) (gap : ℝ) (marked : V)
    (hw : ∀ e, 0 ≤ weight e)
    (hpins : ∀ v b, boundary v = some b →
      potentialHeight label basePerm v = if b then 2 * ℓ - 1 else 0)
    (hmarked : baseCut marked = false)
    (hactive : ∀ x, (label marked * basePerm⁻¹) x ≠ x)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight baseCut ≤ Triway.cutCost ends weight cut)
    (hgap : ∀ cut, BooleanBoundaryFeasible boundary cut → cut ≠ baseCut →
      Triway.cutCost ends weight baseCut + gap ≤ Triway.cutCost ends weight cut) :
    ((2 * ℓ - 1 : ℕ) : ℝ) * Triway.cutCost ends weight baseCut + (ℓ : ℝ) * gap ≤
      permutationEnergy ends weight label := by
  have hH : ∀ v, potentialHeight label basePerm v ≤ 2 * ℓ - 1 := by
    simpa only [Fintype.card_fin] using potential_height_bound label basePerm
  have hheight := derangement_distance_lower_bound ℓ basePerm (label marked) hactive
  exact high_cut_permutation_energy_gap ends weight label basePerm boundary baseCut
    (2 * ℓ - 1) ℓ gap marked hw hH (hheight.trans (hH marked))
    hpins hmarked hheight hmin hgap

end ActiveDerangement

section UniformGraphGap

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Strict uniqueness of the finite graph minimum supplies one positive
gap working uniformly for every replica number, label assignment, base
permutation, and marked active vertex, in the low-cut orientation. -/
theorem exists_uniform_gap_low_permutation_energy
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (baseCut : V → Bool)
    (hw : ∀ e, 0 ≤ weight e)
    (_hbase : BooleanBoundaryFeasible boundary baseCut)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight baseCut ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight baseCut → cut = baseCut) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ (ℓ : ℕ) (label : V → Perm (Fin (2 * ℓ)))
        (basePerm : Perm (Fin (2 * ℓ))) (marked : V),
        (∀ v b, boundary v = some b →
          potentialHeight label basePerm v = if b then 0 else 2 * ℓ - 1) →
        baseCut marked = true →
        (∀ x, (label marked * basePerm⁻¹) x ≠ x) →
        ((2 * ℓ - 1 : ℕ) : ℝ) * Triway.cutCost ends weight baseCut + (ℓ : ℝ) * gap ≤
          permutationEnergy ends weight label := by
  obtain ⟨gap, hpos, hgap⟩ := exists_boolean_boundary_positive_gap boundary
    (Triway.cutCost ends weight) baseCut hmin hunique
  refine ⟨gap, hpos, ?_⟩
  intro ℓ label basePerm marked hpins hmarked hactive
  exact active_derangement_low_cut_energy_gap ℓ ends weight label basePerm boundary baseCut
    gap marked hw hpins hmarked hactive hmin hgap

/-- The uniform positive gap furnished by the same unique graph minimum
also gives the high-cut orientation of the active permutation bound. -/
theorem exists_uniform_gap_high_permutation_energy
    (ends : E → V × V) (weight : E → ℝ)
    (boundary : V → Option Bool) (baseCut : V → Bool)
    (hw : ∀ e, 0 ≤ weight e)
    (_hbase : BooleanBoundaryFeasible boundary baseCut)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight baseCut ≤ Triway.cutCost ends weight cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible boundary cut →
      Triway.cutCost ends weight cut = Triway.cutCost ends weight baseCut → cut = baseCut) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ (ℓ : ℕ) (label : V → Perm (Fin (2 * ℓ)))
        (basePerm : Perm (Fin (2 * ℓ))) (marked : V),
        (∀ v b, boundary v = some b →
          potentialHeight label basePerm v = if b then 2 * ℓ - 1 else 0) →
        baseCut marked = false →
        (∀ x, (label marked * basePerm⁻¹) x ≠ x) →
        ((2 * ℓ - 1 : ℕ) : ℝ) * Triway.cutCost ends weight baseCut + (ℓ : ℝ) * gap ≤
          permutationEnergy ends weight label := by
  obtain ⟨gap, hpos, hgap⟩ := exists_boolean_boundary_positive_gap boundary
    (Triway.cutCost ends weight) baseCut hmin hunique
  refine ⟨gap, hpos, ?_⟩
  intro ℓ label basePerm marked hpins hmarked hactive
  exact active_derangement_high_cut_energy_gap ℓ ends weight label basePerm boundary baseCut
    gap marked hw hpins hmarked hactive hmin hgap

end UniformGraphGap

end ReflectedEntropy.PermutationCoarea

#print axioms ReflectedEntropy.PermutationCoarea.fullCycleCount_pos
#print axioms ReflectedEntropy.PermutationCoarea.cayleyLength_le_card_sub_one
#print axioms ReflectedEntropy.PermutationCoarea.cayleyDistance_le_card_sub_one
#print axioms ReflectedEntropy.PermutationCoarea.cayleyLength_full_cycle
#print axioms ReflectedEntropy.PermutationCoarea.derangement_distance_lower_bound
#print axioms ReflectedEntropy.PermutationCoarea.height_energy_le_permutation_energy
#print axioms ReflectedEntropy.PermutationCoarea.potential_height_bound
#print axioms ReflectedEntropy.PermutationCoarea.low_boundary_pins_of_labels
#print axioms ReflectedEntropy.PermutationCoarea.high_boundary_pins_of_labels
#print axioms ReflectedEntropy.PermutationCoarea.low_cut_permutation_energy_gap
#print axioms ReflectedEntropy.PermutationCoarea.high_cut_permutation_energy_gap
#print axioms ReflectedEntropy.PermutationCoarea.active_derangement_low_cut_energy_gap
#print axioms ReflectedEntropy.PermutationCoarea.active_derangement_high_cut_energy_gap
#print axioms ReflectedEntropy.PermutationCoarea.exists_uniform_gap_low_permutation_energy
#print axioms ReflectedEntropy.PermutationCoarea.exists_uniform_gap_high_permutation_energy
