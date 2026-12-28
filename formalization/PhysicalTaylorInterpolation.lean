import PhysicalTaylorPolynomial
import RealMomentInterpolation

/-! # Real-index actual Taylor-component bounds from adjacent integer Wick moments -/
namespace ReflectedEntropy.PhysicalTaylorInterpolation
noncomputable section
open Equiv Matrix MeasureTheory GaussianStein GaussianMoments NetworkPolynomial TensorContractions TensorNetworkWick
open NetworkPolynomialIntegrable SchattenEnsembleInterpolation SingularValueMoments
open PhysicalTaylorMoment PhysicalTaylorPolynomial PhysicalCenteredMomentScaling
open UnequalReplicaMoment UnequalReplicaEnsemble CenteredNetworkNormalization
open FlowExistence QuotientCut UnequalNetworkEnergy
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) squareDecidableEq (X : Type*) : DecidableEq (X × X) := Classical.decEq _
set_option maxHeartbeats 100000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem integral_taylorComponent_eq_polynomial (p : Polynomial ℝ)
    (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B W U : Finset V)
    (χ C0 q : ℝ) :
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim active A B W U χ C0 x)) q
      ∂tensorEnsemble (LocalIndex ends dim)) =
    (∫ y : ScalarIndex (LocalIndex ends dim) → ℝ,
      singularMoment ((taylorComponentPolynomial ends dim active A B W U p χ C0).map
        (fun r => evalReal r y)) q ∂productGaussian (ScalarIndex (LocalIndex ends dim))) := by
  let P := taylorComponentPolynomial ends dim active A B W U p χ C0
  have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends dim)) _ _ from
    flattenTensor_measurePreserving).integral_comp'
      (fun y => singularMoment (P.map (fun r => evalReal r y)) q)
  refine Eq.trans ?_ H
  apply integral_congr_ae
  exact ae_of_all _ (fun x => (congrArg (fun M => singularMoment M q)
    (eval_taylorComponentPolynomial ends dim active A B W U p χ C0 x)).symm)

theorem taylorComponent_integral_interpolation (p : Polynomial ℝ)
    (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B W U : Finset V)
    (χ C0 a b θ : ℝ) (ha : 1 < a) (hb : 1 < b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim active A B W U χ C0 x)) ((1 - θ) * a + θ * b)
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim active A B W U χ C0 x)) a
      ∂tensorEnsemble (LocalIndex ends dim)) ^ (1 - θ) *
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim active A B W U χ C0 x)) b
      ∂tensorEnsemble (LocalIndex ends dim)) ^ θ := by
  rw [integral_taylorComponent_eq_polynomial p ends dim active A B W U χ C0,
    integral_taylorComponent_eq_polynomial p ends dim active A B W U χ C0,
    integral_taylorComponent_eq_polynomial p ends dim active A B W U χ C0]
  exact polynomial_integral_singularMoment_interpolation _ a b θ ha hb hθ₀ hθ₁

def realTaylorMomentConstant (p : Polynomial ℝ) (ell : ℕ) (n : ℝ) (vertices : ℕ) : ℝ :=
  (taylorMomentConstant p ell vertices) ^ ((ell : ℝ) + 1 - n) *
    (taylorMomentConstant p (ell + 1) vertices) ^ (n - ell)

theorem realTaylorMomentConstant_nonneg (p : Polynomial ℝ) (ell : ℕ) (n : ℝ) (vertices : ℕ) :
    0 ≤ realTaylorMomentConstant p ell n vertices := by
  exact mul_nonneg (Real.rpow_nonneg (taylorMomentConstant_nonneg _ _ _) _)
    (Real.rpow_nonneg (taylorMomentConstant_nonneg _ _ _) _)

/-- Dimension-independent real-index upper bound on the actual centered
Taylor component. Both endpoint moments were proved from actual Wick sums. -/
theorem taylor_adjacent_moment_upper (ell : ℕ) (hell : 0 < ell) (n : ℝ)
    (hn₀ : (ell : ℝ) ≤ n) (hn₁ : n ≤ (ell : ℝ) + 1)
    (p : Polynomial ℝ) (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W U D : Finset V) (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B W U
        χ (cutCapacity ends weight W) x)) (2 * n)
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      realTaylorMomentConstant p ell n (Fintype.card V) *
        χ^(-replicaCost n (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  have he : 1 ≤ (ell : ℝ) := by exact_mod_cast hell
  have ht₀ : 0 ≤ n - ell := sub_nonneg.mpr hn₀
  have ht₁ : n - ell ≤ 1 := by linarith
  have hpos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ
  have H := taylorComponent_integral_interpolation p ends dim (bulkMask A B C) A B W U
    χ (cutCapacity ends weight W) (2 * ell) (2 * ((ell : ℝ) + 1)) (n - ell)
    (by linarith) (by linarith) ht₀ ht₁
  have hindex : (1 - (n - ell)) * (2 * ell) + (n - ell) * (2 * ((ell : ℝ) + 1)) = 2 * n := by ring
  rw [hindex] at H
  have h₀ := taylor_integer_moment_upper hell p ends dim weight A B C W U D hgeo χ hχ hdim
  have h₁ := taylor_integer_moment_upper (Nat.succ_pos ell) p ends dim weight A B C W U D hgeo χ hχ hdim
  simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] at h₁
  have hm₀ : 0 ≤ ∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B W U χ (cutCapacity ends weight W) x))
      (2 * (ell : ℝ)) ∂tensorEnsemble (LocalIndex ends dim) :=
    integral_nonneg (fun x => singularMoment_nonneg _ _)
  have hm₁ : 0 ≤ ∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B W U χ (cutCapacity ends weight W) x))
      (2 * ((ell : ℝ) + 1)) ∂tensorEnsemble (LocalIndex ends dim) :=
    integral_nonneg (fun x => singularMoment_nonneg _ _)
  have hr₀ := Real.rpow_le_rpow hm₀ h₀ (show 0 ≤ 1 - (n - ell) by linarith)
  have hr₁ := Real.rpow_le_rpow hm₁ h₁ ht₀
  have hright₀ : 0 ≤ (taylorMomentConstant p ell (Fintype.card V) *
      χ ^ (-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
        (cutCapacity ends (internalCapacity ends weight U) D))) ^ (1 - (n - ell)) :=
    Real.rpow_nonneg (mul_nonneg (taylorMomentConstant_nonneg p ell (Fintype.card V))
      (Real.rpow_nonneg hpos.le _)) _
  have Hend := mul_le_mul hr₀ hr₁ (Real.rpow_nonneg hm₁ (n - ell)) hright₀
  apply (H.trans Hend).trans_eq
  rw [Real.mul_rpow (taylorMomentConstant_nonneg _ _ _) (Real.rpow_nonneg hpos.le _),
    Real.mul_rpow (taylorMomentConstant_nonneg _ _ _) (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le]
  unfold realTaylorMomentConstant
  have hexp : (-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
      (cutCapacity ends (internalCapacity ends weight U) D)) * (1 - (n - ell)) +
    (-replicaCost ((ell : ℝ) + 1) (cutCapacity ends weight U - cutCapacity ends weight W)
      (cutCapacity ends (internalCapacity ends weight U) D)) * (n - ell) =
    -replicaCost n (cutCapacity ends weight U - cutCapacity ends weight W)
      (cutCapacity ends (internalCapacity ends weight U) D) := by
    unfold replicaCost
    ring
  calc
    _ = (taylorMomentConstant p ell (Fintype.card V)) ^ (1 - (n - ell)) *
      (taylorMomentConstant p (ell + 1) (Fintype.card V)) ^ (n - ell) *
      (χ ^ ((-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
        (cutCapacity ends (internalCapacity ends weight U) D)) * (1 - (n - ell))) *
      χ ^ ((-replicaCost ((ell : ℝ) + 1) (cutCapacity ends weight U - cutCapacity ends weight W)
        (cutCapacity ends (internalCapacity ends weight U) D)) * (n - ell))) := by ring
    _ = _ := by rw [← Real.rpow_add hpos, hexp, show 1 - (n - ell) = (ell : ℝ) + 1 - n by ring]

/-- The genuine centered-component bound holds at every real index n≥1. -/
theorem taylor_real_moment_upper (n : ℝ) (hn : 1 ≤ n)
    (p : Polynomial ℝ) (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W U D : Finset V) (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B W U
        χ (cutCapacity ends weight W) x)) (2 * n)
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      realTaylorMomentConstant p (Nat.floor n) n (Fintype.card V) *
        χ^(-replicaCost n (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  exact taylor_adjacent_moment_upper (Nat.floor n)
    (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ n by simpa using hn))) n
    (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one n).le
    p ends dim weight A B C W U D hgeo χ hχ hdim

#print axioms integral_taylorComponent_eq_polynomial
#print axioms taylorComponent_integral_interpolation
#print axioms realTaylorMomentConstant_nonneg
#print axioms taylor_adjacent_moment_upper
#print axioms taylor_real_moment_upper
end
end ReflectedEntropy.PhysicalTaylorInterpolation
