import CutGramCutGraph

/-! # Complement-side transport of the original unique cut

The right half uses the complement of the original minimizer. Complementing
both terminal pins and a competing cut preserves every edge cost, so the
same original minimum and uniqueness give the right-half hypotheses.
-/
namespace ReflectedEntropy.CutGramComplement
noncomputable section
open FiniteCutGap CutGramCutGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def complement (c : V → Bool) : V → Bool := fun v => !(c v)

theorem complement_involutive (c : V → Bool) : complement (complement c) = c := by
  funext v
  exact Bool.not_not _

theorem cutCost_complement (ends : E → V × V) (w : E → ℝ) (c : V → Bool) :
    Triway.cutCost ends w (complement c) = Triway.cutCost ends w c := by
  unfold Triway.cutCost
  apply Finset.sum_congr rfl
  intro e _
  cases ht : c (ends e).1 <;> cases hh : c (ends e).2 <;>
    simp [Triway.edgeCutCost, complement, ht, hh]

theorem feasible_iff (bulk side c : V → Bool) :
    BooleanBoundaryFeasible (physicalBoundary bulk side) c ↔
      ∀ v, bulk v = false → c v = side v := by
  constructor
  · intro H v hv
    exact H v (side v) (by simp [physicalBoundary, hv])
  · intro H v b hb
    cases hv : bulk v
    · have hb' : side v = b := by simpa [physicalBoundary, hv] using hb
      exact (H v hv).trans hb'
    · simp [physicalBoundary, hv] at hb

theorem feasible_complement_iff (bulk side c : V → Bool) :
    BooleanBoundaryFeasible (physicalBoundary bulk (complement side)) c ↔
      BooleanBoundaryFeasible (physicalBoundary bulk side) (complement c) := by
  rw [feasible_iff, feasible_iff]
  constructor
  · intro H v hv
    have h := congrArg Bool.not (H v hv)
    simpa [complement] using h
  · intro H v hv
    have h := congrArg Bool.not (H v hv)
    simpa [complement] using h

/-- The complement is an actual graph minimum for the complementary pins. -/
theorem complement_minimum (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool)
    (hmin : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w side ≤ Triway.cutCost ends w c) :
    ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk (complement side)) c →
      Triway.cutCost ends w (complement side) ≤ Triway.cutCost ends w c := by
  intro c hc
  have H := hmin (complement c) ((feasible_complement_iff bulk side c).mp hc)
  simpa only [cutCost_complement] using H

/-- Strict original uniqueness also holds on the complement side. -/
theorem complement_unique (ends : E → V × V) (w : E → ℝ) (bulk side : V → Bool)
    (hunique : ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk side) c →
      Triway.cutCost ends w c = Triway.cutCost ends w side → c = side) :
    ∀ c, BooleanBoundaryFeasible (physicalBoundary bulk (complement side)) c →
      Triway.cutCost ends w c = Triway.cutCost ends w (complement side) → c = complement side := by
  intro c hc heq
  have Hcost : Triway.cutCost ends w (complement c) = Triway.cutCost ends w side := by
    simpa only [cutCost_complement] using heq
  have H := hunique (complement c) ((feasible_complement_iff bulk side c).mp hc) Hcost
  have HH := congrArg complement H
  simpa only [complement_involutive] using HH

#print axioms complement_involutive
#print axioms cutCost_complement
#print axioms feasible_iff
#print axioms feasible_complement_iff
#print axioms complement_minimum
#print axioms complement_unique
end
end ReflectedEntropy.CutGramComplement
