import GaussianPolynomialConditional
import GaussianBlockFamilyConditional
import UnequalMatrixSewing

/-! # Actual whole-factor Gaussian centering commutes with matrix trace words -/
namespace ReflectedEntropy.MatrixBlockConditional
noncomputable section
open Equiv Matrix MeasureTheory GaussianStein NetworkPolynomial GaussianBlockConditional
open GaussianBlockFamilyConditional GaussianPolynomialConditional
open UnequalMatrixSewing BoundaryPermutations
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) := Classical.decEq _
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B]
variable {ι : V → Type*} [∀ v, Fintype (ι v)]

def centeredMatrix (W U : Finset V) (M : TensorSample ι → Matrix A B ℂ)
    (x : TensorSample ι) : Matrix A B ℂ :=
  fun a b => centeredAverage W U (fun y => M y a b) x

theorem conditionalAverage_star (S : Finset V) (f : TensorSample ι → ℂ) (x : TensorSample ι) :
    conditionalAverage S (fun y => star (f y)) x = star (conditionalAverage S f x) := by
  exact integral_conj

theorem centeredAverage_star (W U : Finset V) (f : TensorSample ι → ℂ) (x : TensorSample ι) :
    centeredAverage W U (fun y => star (f y)) x = star (centeredAverage W U f x) := by
  unfold centeredAverage
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [StarMul.star_mul, star_pow, star_neg, star_one, conditionalAverage_star]
  ring

theorem centeredMatrix_isHermitian (W U : Finset V) (M : TensorSample ι → Matrix A A ℂ)
    (hM : ∀ y, (M y).IsHermitian) (x : TensorSample ι) :
    (centeredMatrix W U M x).IsHermitian := by
  ext a b
  change star (centeredAverage W U (fun y => M y b a) x) = _
  rw [← centeredAverage_star]
  have he : (fun y => star (M y b a)) = (fun y => M y a b) := funext (fun y => (hM y).apply a b)
  rw [he]
  rfl

/-- Actual polynomial-entry matrix words commute with independent whole-factor
Gaussian conditioning and vertex Möbius centering. Conditional integrability
is derived for every entry, rather than required as an additional assumption. -/
theorem conditional_alternatingTrace_polynomial (ell : ℕ) (hell : 0 < ell)
    (W U : Finset V) (M : Replica ell → Matrix (A × B) (A × B) (Poly ι))
    (hM : ∀ d y, ((M d).map (fun p => evalReal p (flattenTensor y))).IsHermitian)
    (x : TensorSample ι) :
    multiCenteredAverage W U
      (fun y : Replica ell → TensorSample ι => alternatingTrace ell
        (fun d => (M d).map (fun p => evalReal p (flattenTensor (y d))))) (fun _ => x) =
      alternatingTrace ell (fun d => centeredMatrix W U
        (fun y => (M d).map (fun p => evalReal p (flattenTensor y))) x) := by
  have he := funext (fun y : Replica ell → TensorSample ι =>
    alternatingTrace_eq_matchings ell hell
      (fun d => (M d).map (fun p => evalReal p (flattenTensor (y d))))
      (fun d => hM d (y d)))
  rw [he]
  have h := multiCenteredAverage_contraction W U (fun _ : Replica ell → A × B => (1 : ℂ))
    (fun z d y => evalReal (M d (z d) ((z (gA ell d)).1, (z (gB ell d)).2)) (flattenTensor y))
    (fun _ => x) (fun s z d => polynomial_merge_integrable _ x _)
  simp only [one_mul] at h
  rw [alternatingTrace_eq_matchings ell hell _
    (fun d => centeredMatrix_isHermitian W U _ (hM d) x)]
  exact h

#print axioms conditionalAverage_star
#print axioms centeredAverage_star
#print axioms centeredMatrix_isHermitian
#print axioms conditional_alternatingTrace_polynomial
end
end ReflectedEntropy.MatrixBlockConditional
