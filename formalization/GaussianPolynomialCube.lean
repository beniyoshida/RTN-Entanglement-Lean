import GaussianDifferenceBlocks
import PolynomialGaussianDifference
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Actual polynomial Gaussian cube reduction

The independent-choice finite difference is identified with the actual polynomial
cube. A degree bound removes the random basepoint; exact Gaussian difference laws
then give an unconditional reduction to independent Gaussian direction blocks.
-/

namespace ReflectedEntropy.GaussianPolynomialCube
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianDifferenceCubeFin
open GaussianDifferenceBlocks PolynomialGaussianDifference
open scoped BigOperators NNReal

/-- False choices are precisely the deleted directions in the powerset convention. -/
def falseChoicesEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun b := Finset.univ.filter (fun i => b i = false)
  invFun T := fun i => if i ∈ T then false else true
  left_inv b := by
    funext i
    cases h : b i <;> simp [h]
  right_inv T := by
    ext i
    simp

theorem finCornerSign_falseChoices (n : ℕ) (T : Finset (Fin n)) :
    finCornerSign ((falseChoicesEquiv n).symm T) = (-1 : ℝ) ^ T.card := by
  have heq : (fun i => if ((falseChoicesEquiv n).symm T) i then (1 : ℝ) else -1) =
      fun i => if i ∈ T then -1 else 1 := by
    funext i
    by_cases h : i ∈ T <;> simp [falseChoicesEquiv, h]
  unfold finCornerSign
  rw [heq, Fintype.prod_ite_mem]
  simp only [Finset.prod_const]

/-- Every cube argument is its basepoint plus the selected pair differences. -/
theorem sum_finCorner_falseChoices {ι : Type*} [Fintype ι] (n : ℕ)
    (z : Fin n → (ι → ℝ) × (ι → ℝ)) (T : Finset (Fin n)) :
    (∑ j, finCorner z ((falseChoicesEquiv n).symm T) j) =
      fun i => (∑ j, (z j).2 i) + ∑ j ∈ Finset.univ \ T, ((z j).1 i - (z j).2 i) := by
  funext i
  simp only [Finset.sum_apply]
  rw [Finset.sdiff_eq_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ T <;> simp [finCorner, falseChoicesEquiv, h]

/-- Exact equality between the independent-choice difference and the polynomial cube. -/
theorem finDifference_eval_eq_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (p : MvPolynomial ι ℝ) (z : Fin n → (ι → ℝ) × (ι → ℝ)) :
    finDifference (fun x => MvPolynomial.eval (∑ j, x j) p) z =
      cube p (fun i => ∑ j, (z j).2 i) (fun j i => (z j).1 i - (z j).2 i) := by
  unfold finDifference cube
  rw [Finset.powerset_univ, ← (falseChoicesEquiv n).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro T _
  rw [finCornerSign_falseChoices]
  dsimp only
  rw [sum_finCorner_falseChoices]

/-- A polynomial of degree at most the number of direction blocks loses its basepoint. -/
theorem finDifference_eval_eq_cube_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ n)
    (z : Fin n → (ι → ℝ) × (ι → ℝ)) :
    finDifference (fun x => MvPolynomial.eval (∑ j, x j) p) z =
      cube p 0 (fun j i => (z j).1 i - (z j).2 i) := by
  rw [finDifference_eval_eq_cube]
  apply cube_independent_basepoint
  simpa only [Fintype.card_fin] using hp


/-- Measurability is proved for the actual evaluated polynomial cube. -/
theorem measurable_polynomialCube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    Measurable (fun y : Fin n → ι → ℝ => cube p x y) := by
  unfold cube
  apply Finset.measurable_sum
  intro T _
  exact measurable_const.mul (p.continuous_eval.measurable.comp (by fun_prop))

/-- Unconditional reduction from any degree-at-most-`n` Gaussian polynomial to its
actual mixed cube on independent Gaussian direction blocks of variance `2/n`. -/
theorem gaussian_polynomial_sublevel_pow_le_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : 0 < n) (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ n) (ε : ℝ) :
    (productGaussian ι).real {x | |MvPolynomial.eval x p| ≤ ε} ^ (2 ^ n) ≤
      (Measure.pi (fun _ : Fin n => gaussianVector ι (2 / (n : ℝ≥0)))).real
        {y | |cube p (0 : ι → ℝ) y| ≤ (2 : ℝ) ^ n * ε} := by
  have h := gaussian_sublevel_pow_le_difference n hn p.continuous_eval.measurable ε
  simp_rw [finDifference_eval_eq_cube_zero n p hp] at h
  have hs : MeasurableSet
      {y : Fin n → ι → ℝ | |cube p (0 : ι → ℝ) y| ≤ (2 : ℝ) ^ n * ε} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_polynomialCube n p 0)) measurable_const
  have hm := normalized_difference_event_probability n hs
  change (Measure.pi (fun _ : Fin n =>
      (gaussianVector ι (n : ℝ≥0)⁻¹).prod (gaussianVector ι (n : ℝ≥0)⁻¹))).real
      {z | |cube p (0 : ι → ℝ) (fun j i => (z j).1 i - (z j).2 i)| ≤ (2 : ℝ) ^ n * ε} = _ at hm
  rw [hm] at h
  exact h

#print axioms measurable_polynomialCube
#print axioms gaussian_polynomial_sublevel_pow_le_cube

#print axioms finCornerSign_falseChoices
#print axioms sum_finCorner_falseChoices
#print axioms finDifference_eval_eq_cube
#print axioms finDifference_eval_eq_cube_zero

end
end ReflectedEntropy.GaussianPolynomialCube
