import PhysicalCenteredMomentScaling

/-! # Actual finite Taylor-component moments from the graph cut bound -/
namespace ReflectedEntropy.PhysicalTaylorMoment
noncomputable section
open Equiv Matrix MeasureTheory TensorContractions TensorNetworkWick
open GaussianBlockConditional GaussianBlockFamilyConditional MatrixBlockConditional
open UnequalMatrixSewing BoundaryPermutations PhysicalCenteredPowers PhysicalCenteredMomentScaling
open UnequalReplicaMoment UnequalReplicaEnsemble CenteredNetworkNormalization
open GraphBoundarySewing ThreeBoundarySewing NetworkReplicaPhysicalCorrelation
open FlowExistence QuotientCut UnequalNetworkEnergy MatrixWordExpansion SingularValueMoments
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) squareDecidableEq (X : Type*) : DecidableEq (X × X) := Classical.decEq _
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The actual finite positive-power Taylor component, centered at the whole
matrix-power level before realignment. -/
def taylorComponent (p : Polynomial ℝ) (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B W U : Finset V) (χ C0 : ℝ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :=
  ∑ k : Fin p.natDegree, p.coeff (k.val + 1) •
    scaledCenteredPower ends dim active A B W U χ C0 k.val x

/-- Explicit finite constant, depending on Taylor coefficients, degree, replica
order and the fixed graph vertex count; it has no bond-dimension dependence. -/
def taylorMomentConstant (p : Polynomial ℝ) (ell vertices : ℕ) : ℝ :=
  ∑ k : Replica ell → Fin p.natDegree,
    |∏ d, p.coeff ((k d).val + 1)| *
      ((totalLabels (fun d => (k d).val)).factorial : ℝ)^vertices

theorem taylorMomentConstant_nonneg (p : Polynomial ℝ) (ell vertices : ℕ) :
    0 ≤ taylorMomentConstant p ell vertices := by
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (by positivity))

theorem taylorComponent_isHermitian (p : Polynomial ℝ) (ends : E → V × V)
    (dim : E → ℕ) (active : V → Bool) (A B W U : Finset V) (χ C0 : ℝ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (taylorComponent p ends dim active A B W U χ C0 x).IsHermitian :=
  hermitian_sum_real_smul _ _
    (fun k => scaledCenteredPower_isHermitian ends dim active A B W U χ C0 k.val x)

/-- Identical factors in the actual alternating word are exactly the integer
singular-value moment of the realigned matrix. -/
theorem singularMoment_realign_eq_alternatingTrace {A B : Type*}
    [Fintype A] [Fintype B]
    (ell : ℕ) (hell : 0 < ell) (R : Matrix (A × B) (A × B) ℂ) :
    singularMoment (Realignment.realign R) (2 * (ell : ℝ)) =
      (alternatingTrace ell (fun _ => R)).re := by
  rw [singularMoment_nat_eq_trace_pow _ ell hell]
  simp only [alternatingTrace, List.ofFn_const]
  rw [List.prod_replicate]

/-- A genuine integer Schatten moment of the actual centered Taylor component
obeys the cut estimate. All mixed signs are controlled after exact integration. -/
theorem taylor_integer_moment_upper {ell : ℕ} (hell : 0 < ell)
    (p : Polynomial ℝ) (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W U D : Finset V) (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B W U
        χ (cutCapacity ends weight W) x)) (2 * (ell : ℝ))
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      taylorMomentConstant p ell (Fintype.card V) *
        χ^(-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  simp_rw [singularMoment_realign_eq_alternatingTrace ell hell]
  unfold taylorComponent
  have hi : ∀ k : Replica ell → Fin p.natDegree,
      Integrable (fun x => (alternatingTrace ell (fun d =>
        scaledCenteredPower ends dim (bulkMask A B C) A B W U
          χ (cutCapacity ends weight W) (k d).val x)).re)
        (tensorEnsemble (LocalIndex ends dim)) :=
    fun k => (scaled_mixed_trace_integrable hell (fun d => (k d).val) ends dim
      (bulkMask A B C) A B W U χ _).re
  have H := abs_integral_alternatingTrace_sum_re_le
    (tensorEnsemble (LocalIndex ends dim)) ell hell
    (fun (_ : Replica ell) (k : Fin p.natDegree) => p.coeff (k.val + 1))
    (fun _ k x => scaledCenteredPower ends dim (bulkMask A B C) A B W U
      χ (cutCapacity ends weight W) k.val x)
    (fun _ k x => scaledCenteredPower_isHermitian ends dim (bulkMask A B C)
      A B W U χ _ k.val x) hi
    (fun k => ((totalLabels (fun d => (k d).val)).factorial : ℝ)^Fintype.card V *
      χ^(-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
        (cutCapacity ends (internalCapacity ends weight U) D)))
    (fun k => abs_scaled_mixed_moment_upper hell (fun d => (k d).val)
      ends dim weight A B C W U D hgeo χ hχ hdim)
  refine (le_abs_self _).trans (H.trans_eq ?_)
  unfold taylorMomentConstant
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms taylorMomentConstant_nonneg
#print axioms taylorComponent_isHermitian
#print axioms singularMoment_realign_eq_alternatingTrace
#print axioms taylor_integer_moment_upper
end
end ReflectedEntropy.PhysicalTaylorMoment
