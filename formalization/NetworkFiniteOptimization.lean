import NetworkComponentGeometry

/-! # Actual finite graph optimization supplies the geometric parameters -/
namespace ReflectedEntropy.NetworkFiniteOptimization
noncomputable section
open FiniteCutGap RegionRestriction NetworkComponentGeometry Triway
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def internalMinimum (ends : E → V × V) (w : E → ℝ) (A B : Finset V)
    (U : V → Bool) : ℝ :=
  Classical.choose (exists_internal_minimum ends w (internalBoundary A B) U)

theorem internalMinimum_spec (ends : E → V × V) (w : E → ℝ) (A B : Finset V)
    (U : V → Bool) :
    IsInternalMinimum ends w (internalBoundary A B) U (internalMinimum ends w A B U) :=
  Classical.choose_spec (exists_internal_minimum ends w (internalBoundary A B) U)

def minimizingRegion (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (base : V → Bool) (n : ℝ) : V → Bool :=
  Classical.choose (exists_boolean_boundary_minimum (outerBoundary A B C)
    (fun U => replicaCost n (cutCost ends w U - cutCost ends w base)
      (internalMinimum ends w A B U)))

theorem minimizingRegion_spec (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (base : V → Bool) (n : ℝ) :
    BooleanBoundaryFeasible (outerBoundary A B C) (minimizingRegion ends w A B C base n) ∧
      ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
        replicaCost n (cutCost ends w (minimizingRegion ends w A B C base n) - cutCost ends w base)
          (internalMinimum ends w A B (minimizingRegion ends w A B C base n)) ≤
        replicaCost n (cutCost ends w U - cutCost ends w base) (internalMinimum ends w A B U) :=
  Classical.choose_spec (exists_boolean_boundary_minimum (outerBoundary A B C)
    (fun U => replicaCost n (cutCost ends w U - cutCost ends w base)
      (internalMinimum ends w A B U)))

/-- All optimization fields in the dual/moment theorem are actual attained
finite graph minima. Only the original strictly unique outer cut is assumed. -/
theorem minimizingRegion_geometry (ends : E → V × V) (w : E → ℝ)
    (A B C : Finset V) (base : V → Bool) (n : ℝ) (hn : 1 < n)
    (hw : ∀ e, 0 < w e)
    (hb : BooleanBoundaryFeasible (outerBoundary A B C) base)
    (hmin : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w base ≤ cutCost ends w U)
    (hunique : ∀ U, BooleanBoundaryFeasible (outerBoundary A B C) U →
      cutCost ends w U = cutCost ends w base → U = base) :
    DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C) (internalBoundary A B)
      (minimizingRegion ends w A B C base n) base (internalMinimum ends w A B) n := by
  obtain ⟨hf, hm⟩ := minimizingRegion_spec ends w A B C base n
  exact ⟨hw, hf, hb, hmin, hunique, internalMinimum_spec ends w A B, hn, hm⟩

#print axioms internalMinimum_spec
#print axioms minimizingRegion_spec
#print axioms minimizingRegion_geometry
end
end ReflectedEntropy.NetworkFiniteOptimization
