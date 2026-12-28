import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Attained finite minima and positive gaps

A strictly unique minimum in a finite family has a uniform positive gap.
The singleton case is included: any positive gap works when there are no
competitors. We also specialize finite minimization to Boolean cuts with
prescribed boundary values. The cost function can be a graph cut cost;
these results do not require nonnegative edge weights.

No tensor-network concentration or asymptotic entropy theorem is asserted.
-/

namespace ReflectedEntropy.FiniteCutGap

/-- A strict minimum in a finite family has a positive gap to every
competitor. There is no nonempty-competitor hypothesis. -/
theorem exists_positive_gap_of_strict_minimum {I : Type*}
    (s : Finset I) (cost : I → ℝ) (base : I)
    (hstrict : ∀ i ∈ s, i ≠ base → cost base < cost i) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ i ∈ s, i ≠ base → cost base + gap ≤ cost i := by
  classical
  let competitors := s.filter (fun i => i ≠ base)
  by_cases hn : competitors.Nonempty
  · obtain ⟨j, hj, hmin⟩ := competitors.exists_min_image cost hn
    have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
    have hjb : j ≠ base := (Finset.mem_filter.mp hj).2
    refine ⟨cost j - cost base, sub_pos.mpr (hstrict j hjs hjb), ?_⟩
    intro i hi hib
    have hle := hmin i (Finset.mem_filter.mpr ⟨hi, hib⟩)
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro i hi hib
    exact False.elim (hn ⟨i, Finset.mem_filter.mpr ⟨hi, hib⟩⟩)

/-- Attainment, minimality, and uniqueness imply the strict hypothesis
of the finite-gap theorem. -/
theorem exists_positive_gap_of_unique_minimum {I : Type*}
    (s : Finset I) (cost : I → ℝ) (base : I)
    (hmin : ∀ i ∈ s, cost base ≤ cost i)
    (hunique : ∀ i ∈ s, cost i = cost base → i = base) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ i ∈ s, i ≠ base → cost base + gap ≤ cost i := by
  apply exists_positive_gap_of_strict_minimum s cost base
  intro i hi hib
  exact lt_of_le_of_ne (hmin i hi) (fun heq => hib (hunique i hi heq.symm))

/-- Every nonempty feasible family in a finite type has an attained
minimum. -/
theorem exists_feasible_minimum {I : Type*} [Fintype I]
    (cost : I → ℝ) (feasible : I → Prop)
    (hne : ∃ i, feasible i) :
    ∃ base, feasible base ∧ ∀ i, feasible i → cost base ≤ cost i := by
  classical
  let s := Finset.univ.filter feasible
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨base, hb, hmin⟩ := s.exists_min_image cost hs
  refine ⟨base, (Finset.mem_filter.mp hb).2, ?_⟩
  intro i hi
  exact hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- A unique feasible minimum in a finite type has a positive gap to
every distinct feasible competitor. -/
theorem exists_feasible_positive_gap {I : Type*} [Fintype I]
    (cost : I → ℝ) (feasible : I → Prop) (base : I)
    (hmin : ∀ i, feasible i → cost base ≤ cost i)
    (hunique : ∀ i, feasible i → cost i = cost base → i = base) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ i, feasible i → i ≠ base → cost base + gap ≤ cost i := by
  classical
  obtain ⟨gap, hg, hgap⟩ := exists_positive_gap_of_unique_minimum
    (Finset.univ.filter feasible) cost base
    (fun i hi => hmin i (Finset.mem_filter.mp hi).2)
    (fun i hi => hunique i (Finset.mem_filter.mp hi).2)
  exact ⟨gap, hg, fun i hi =>
    hgap i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Boundary values `some b` prescribe the side of a Boolean cut;
`none` marks an unconstrained vertex. -/
def BooleanBoundaryFeasible {V : Type*}
    (boundary : V → Option Bool) (cut : V → Bool) : Prop :=
  ∀ v b, boundary v = some b → cut v = b

/-- Boundary constraints of this form always admit a Boolean cut. -/
theorem exists_boolean_boundary_feasible {V : Type*}
    (boundary : V → Option Bool) :
    ∃ cut, BooleanBoundaryFeasible boundary cut := by
  refine ⟨fun v => (boundary v).getD false, ?_⟩
  intro v b hb
  simp [hb]

/-- On a finite vertex set, a Boolean cut of minimum cost exists for
every choice of prescribed boundary values. -/
theorem exists_boolean_boundary_minimum {V : Type*} [Fintype V]
    (boundary : V → Option Bool) (cost : (V → Bool) → ℝ) :
    ∃ base, BooleanBoundaryFeasible boundary base ∧
      ∀ cut, BooleanBoundaryFeasible boundary cut → cost base ≤ cost cut := by
  classical
  exact exists_feasible_minimum cost (BooleanBoundaryFeasible boundary)
    (exists_boolean_boundary_feasible boundary)

/-- Strict uniqueness of a minimum Boolean cut supplies the positive
gap used by the spectral-flatness repair of Lemma 32. -/
theorem exists_boolean_boundary_positive_gap {V : Type*} [Fintype V]
    (boundary : V → Option Bool) (cost : (V → Bool) → ℝ) (base : V → Bool)
    (hmin : ∀ cut, BooleanBoundaryFeasible boundary cut → cost base ≤ cost cut)
    (hunique : ∀ cut, BooleanBoundaryFeasible boundary cut →
      cost cut = cost base → cut = base) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ cut, BooleanBoundaryFeasible boundary cut →
      cut ≠ base → cost base + gap ≤ cost cut := by
  classical
  exact exists_feasible_positive_gap cost (BooleanBoundaryFeasible boundary)
    base hmin hunique

end ReflectedEntropy.FiniteCutGap

#print axioms ReflectedEntropy.FiniteCutGap.exists_positive_gap_of_strict_minimum
#print axioms ReflectedEntropy.FiniteCutGap.exists_positive_gap_of_unique_minimum
#print axioms ReflectedEntropy.FiniteCutGap.exists_feasible_minimum
#print axioms ReflectedEntropy.FiniteCutGap.exists_feasible_positive_gap
#print axioms ReflectedEntropy.FiniteCutGap.exists_boolean_boundary_feasible
#print axioms ReflectedEntropy.FiniteCutGap.exists_boolean_boundary_minimum
#print axioms ReflectedEntropy.FiniteCutGap.exists_boolean_boundary_positive_gap
