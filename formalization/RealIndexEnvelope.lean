import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stability of the geometric replica envelope near one

This is a scalar ingredient for equation (1.8) of arXiv:2409.17218v2.
For an outer region U, `outerGap` represents b_U - C₀ and `internal`
represents its minimum internal A:B cut. The theorem assumes the outer
gap estimate; it does not construct a graph minimum or prove an entropy
asymptotic. In particular it does not continue integer replica data.
-/

namespace ReflectedEntropy

def replicaCost (n outerGap internal : ℝ) : ℝ :=
  n * outerGap + 2 * (n - 1) * internal

/-- A competitor with a positive outer-cut gap cannot win sufficiently
close to n = 1 from above. -/
theorem outer_gap_excludes_competitor
    (n gap outerGap internal baseInternal : ℝ)
    (hn : 1 < n) (hgap : 0 < gap) (houter : gap ≤ outerGap)
    (hinternal : 0 ≤ internal)
    (hnear : 2 * (n - 1) * baseInternal < gap) :
    replicaCost n 0 baseInternal < replicaCost n outerGap internal := by
  have houter0 : 0 ≤ outerGap := le_trans (le_of_lt hgap) houter
  have hprod : 0 ≤ (n - 1) * outerGap :=
    mul_nonneg (by linarith) houter0
  have hintprod : 0 ≤ (n - 1) * internal :=
    mul_nonneg (by linarith) hinternal
  unfold replicaCost
  nlinarith

/-- An explicit interval for the preceding exclusion. The `+1` keeps
the interval meaningful even when the base internal cut has zero cost. -/
theorem explicit_interval_excludes_competitor
    (n gap outerGap internal baseInternal : ℝ)
    (hn : 1 < n) (hgap : 0 < gap) (houter : gap ≤ outerGap)
    (hinternal : 0 ≤ internal) (hbase : 0 ≤ baseInternal)
    (hnear : n - 1 < gap / (2 * baseInternal + 1)) :
    replicaCost n 0 baseInternal < replicaCost n outerGap internal := by
  have hdenom : 0 < 2 * baseInternal + 1 := by linarith
  have hmul : (n - 1) * (2 * baseInternal + 1) < gap :=
    (lt_div_iff₀ hdenom).mp hnear
  apply outer_gap_excludes_competitor n gap outerGap internal baseInternal
    hn hgap houter hinternal
  nlinarith

/-- A uniformly gapped outer-cut family has a stable minimizing branch
on an explicit right neighborhood of one. In the finite-graph application,
the existence of the uniform gap and identification of these scalar costs
with cuts remain separate obligations. -/
theorem stable_minimizer_interval {I : Type*}
    (outerGap internal : I → ℝ) (base : I) (gap : ℝ)
    (hgap : 0 < gap) (hzero : outerGap base = 0)
    (hinternal : ∀ i, 0 ≤ internal i)
    (houter : ∀ i, i ≠ base → gap ≤ outerGap i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℝ, 1 < n → n < 1 + δ →
      IsLeast (Set.range (fun i => replicaCost n (outerGap i) (internal i)))
        (2 * (n - 1) * internal base) := by
  refine ⟨gap / (2 * internal base + 1),
    div_pos hgap (by have := hinternal base; linarith), ?_⟩
  intro n hn hnear
  constructor
  · exact ⟨base, by simp [replicaCost, hzero]⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = base
    · subst i
      simp [replicaCost, hzero]
    · have hlt := explicit_interval_excludes_competitor n gap
        (outerGap i) (internal i) (internal base)
        hn hgap (houter i hi) (hinternal i) (hinternal base) (by linarith)
      simpa [replicaCost] using le_of_lt hlt

/-- The stable branch has geometric entropy coefficient twice its
internal cut. This identity alone says nothing about physical moments. -/
theorem stable_branch_coefficient (n internal : ℝ) (hn : n ≠ 1) :
    replicaCost n 0 internal / (n - 1) = 2 * internal := by
  have hne : n - 1 ≠ 0 := sub_ne_zero.mpr hn
  unfold replicaCost
  field_simp
  ring

#print axioms outer_gap_excludes_competitor
#print axioms explicit_interval_excludes_competitor
#print axioms stable_minimizer_interval
#print axioms stable_branch_coefficient

end ReflectedEntropy
