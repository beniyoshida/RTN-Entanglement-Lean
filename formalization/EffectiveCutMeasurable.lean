import GramPairFlatness
import MatrixCFCMeasurable

/-! # Measurability of the genuine effective cut factor -/
namespace ReflectedEntropy.EffectiveCutMeasurable
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm ComplexOrder
variable {A B Ω : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [MeasurableSpace Ω]
local instance : CStarAlgebra (Matrix B B ℂ) := {}

theorem sqrt_eq_cfc {S : Matrix B B ℂ} (hS : S.PosSemidef) :
    hS.sqrt = cfc Real.sqrt S := by
  rw [hS.isHermitian.cfc_eq]
  rfl

theorem measurable_sqrt (S : Ω → Matrix B B ℂ) (hS : ∀ x, (S x).PosSemidef)
    (hSm : Measurable S) : Measurable (fun x => (hS x).sqrt) := by
  have h := (MatrixCFCMeasurable.measurable_cfc Real.sqrt Real.continuous_sqrt).comp hSm
  change Measurable (fun x => cfc Real.sqrt (S x)) at h
  have heq : (fun x => (hS x).sqrt) = fun x => cfc Real.sqrt (S x) :=
    funext (fun x => sqrt_eq_cfc (hS x))
  rwa [heq]

omit [Fintype A] in
theorem measurable_effective_factor (L : Ω → Matrix A B ℂ)
    (S : Ω → Matrix B B ℂ) (hS : ∀ x, (S x).PosSemidef)
    (hL : Measurable L) (hSm : Measurable S) :
    Measurable (fun x => L x * (hS x).sqrt) := by
  have hs := measurable_sqrt S hS hSm
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact Finset.measurable_sum _ (fun k _ =>
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hL)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hs)))

#print axioms sqrt_eq_cfc
#print axioms measurable_sqrt
#print axioms measurable_effective_factor
end
end ReflectedEntropy.EffectiveCutMeasurable
