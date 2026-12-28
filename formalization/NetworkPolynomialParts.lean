import GaussianStein
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Complex.BigOperators

/-! # Real coefficient witnesses from complex coordinate polynomials -/

namespace ReflectedEntropy.NetworkPolynomialParts
noncomputable section
open MvPolynomial GaussianStein
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι]

/-- Take real parts of coefficients, retaining the actual real input variables. -/
def realPart (p : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ d ∈ p.support, monomial d (p.coeff d).re

/-- Take imaginary parts of coefficients, retaining the actual real input variables. -/
def imagPart (p : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ d ∈ p.support, monomial d (p.coeff d).im

theorem eval_realPart (p : MvPolynomial ι ℂ) (x : ι → ℝ) :
    MvPolynomial.eval x (realPart p) = (evalReal p x).re := by
  unfold realPart
  rw [map_sum]
  simp only [eval_monomial, Finsupp.prod_pow]
  rw [evalReal, eval_eq', Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_prod, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem eval_imagPart (p : MvPolynomial ι ℂ) (x : ι → ℝ) :
    MvPolynomial.eval x (imagPart p) = (evalReal p x).im := by
  unfold imagPart
  rw [map_sum]
  simp only [eval_monomial, Finsupp.prod_pow]
  rw [evalReal, eval_eq', Complex.im_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_prod, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

theorem realPart_totalDegree_le (p : MvPolynomial ι ℂ) :
    (realPart p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)

theorem imagPart_totalDegree_le (p : MvPolynomial ι ℂ) :
    (imagPart p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)

/-- Conjugating the complex coefficients gives the conjugated value on real inputs. -/
def conjugate (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  MvPolynomial.map (starRingEnd ℂ) p

theorem eval_conjugate (p : MvPolynomial ι ℂ) (x : ι → ℝ) :
    evalReal (conjugate p) x = star (evalReal p x) := by
  change MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) p) =
    (starRingEnd ℂ) (MvPolynomial.eval (fun i => (x i : ℂ)) p)
  rw [eval_map, eval₂_comp]
  congr 1
  funext i
  simp

theorem conjugate_totalDegree_le (p : MvPolynomial ι ℂ) :
    (conjugate p).totalDegree ≤ p.totalDegree := by
  exact Finset.sup_mono (support_map_subset _ _)

#print axioms eval_realPart
#print axioms eval_imagPart
#print axioms realPart_totalDegree_le
#print axioms imagPart_totalDegree_le
#print axioms eval_conjugate
#print axioms conjugate_totalDegree_le

end
end ReflectedEntropy.NetworkPolynomialParts
