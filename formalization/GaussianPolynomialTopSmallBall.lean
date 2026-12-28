import GaussianPolynomialInduction
import GaussianPolynomialCube
import GaussianMultilinearFin
import GaussianDifferenceNorm

/-!
# Genuine uniform Gaussian polynomial top-component small balls

The finite-difference reduction is combined with the actual coefficient-mass
bound and all-degree multilinear Gaussian estimate. The resulting modulus is
uniform in input dimension, coefficients, and interval center.
-/

namespace ReflectedEntropy.GaussianPolynomialTopSmallBall
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianHermiteTensor
open GaussianPolynomialInduction GaussianPolynomialCube PolynomialGaussianDifference
open GaussianMultilinearSmallBall GaussianMultilinearFin GaussianDifferenceNorm
open scoped BigOperators NNReal
set_option linter.unusedSectionVars false

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subtracting an interval center leaves every positive-order mixed cube
unchanged, so the actual cube reduction applies uniformly to all centers. -/
theorem cube_sub_const (n : ℕ) (hn : 0 < n) (p : MvPolynomial ι ℝ)
    (z : ℝ) (y : Fin n → ι → ℝ) :
    cube (p - MvPolynomial.C z) (0 : ι → ℝ) y = cube p 0 y := by
  have heq : p - MvPolynomial.C z = p + MvPolynomial.C (-z) := by
    simp only [map_neg, sub_eq_add_neg]
  rw [heq, cube_add]
  have hz := cube_eq_zero_of_totalDegree_lt (D := Fin n) (MvPolynomial.C (-z))
    (0 : ι → ℝ) y (by simpa only [MvPolynomial.totalDegree_C, Fintype.card_fin] using hn)
  rw [hz, add_zero]

/-- Centered polynomial sublevels are reduced to an actual homogeneous
multilinear polynomial on independent Gaussian direction blocks. -/
theorem gaussian_polynomial_centered_pow_le_multilinear (n : ℕ) (hn : 0 < n)
    (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ n) (z r : ℝ) :
    (productGaussian ι).real {x | |MvPolynomial.eval x p - z| ≤ r} ^ (2 ^ n) ≤
      (blockGaussian n (2 / (n : ℝ≥0)) ι).real {y |
        |finEval (multilinearCoefficient (D := Fin n) p) y| ≤ (2 : ℝ) ^ n * r} := by
  have hq : (p - MvPolynomial.C z).totalDegree ≤ n :=
    (MvPolynomial.totalDegree_sub_C_le p z).trans hp
  have H := gaussian_polynomial_sublevel_pow_le_cube n hn (p - MvPolynomial.C z) hq r
  simp only [map_sub, MvPolynomial.eval_C, cube_sub_const n hn] at H
  simp_rw [cube_eq_multilinear (D := Fin n) p (0 : ι → ℝ) _
    (by simpa only [Fintype.card_fin] using hp)] at H
  exact H

/-- A positive lower bound for the actual top Hermite mass gives a
dimension-independent power estimate after the Gaussian cube reduction. -/
theorem gaussian_polynomial_top_power (d : ℕ) (p : MvPolynomial ι ℝ)
    (hp : p.totalDegree ≤ d + 1) (δ : ℝ) (hδ : 0 < δ)
    (hmass : δ ≤ topMass p (d + 1)) (z η : ℝ) (hη : 0 < η) :
    (productGaussian ι).real {x | |MvPolynomial.eval x p - z| ≤
      η * Real.sqrt ((2 / (d + 1 : ℝ≥0) : ℝ)) ^ (d + 1) * Real.sqrt δ /
        (2 : ℝ) ^ (d + 1)} ^ (2 ^ (d + 1)) ≤
      degreeConstant d * η ^ (((2 : ℝ) ^ d)⁻¹) := by
  let c : (Fin (d + 1) → ι) → ℝ := multilinearCoefficient p
  have hMc : δ ≤ finCoefficientSq c := hmass.trans (by
    simpa only [Fintype.card_fin, finCoefficientSq] using
      coefficient_mass_lower (D := Fin (d + 1)) p
        (by simpa only [Fintype.card_fin] using hp))
  have Hml := gaussian_multilinear_massLower_smallBall d c δ hδ hMc
    (2 / (d + 1 : ℝ≥0)) (by positivity) 0 η hη
  simp only [sub_zero] at Hml
  have Hred := gaussian_polynomial_centered_pow_le_multilinear (d + 1) (by omega)
    p hp z (η * Real.sqrt ((2 / (d + 1 : ℝ≥0) : ℝ)) ^ (d + 1) * Real.sqrt δ /
      (2 : ℝ) ^ (d + 1))
  have heq : (2 : ℝ) ^ (d + 1) *
      (η * Real.sqrt ((2 / (d + 1 : ℝ≥0) : ℝ)) ^ (d + 1) * Real.sqrt δ /
        (2 : ℝ) ^ (d + 1)) =
      η * Real.sqrt ((2 / (d + 1 : ℝ≥0) : ℝ)) ^ (d + 1) * Real.sqrt δ := by
    rw [mul_comm ((2 : ℝ) ^ (d + 1)), div_mul_cancel₀ _ (by positivity)]
  rw [heq] at Hred
  simp only [Nat.cast_add, Nat.cast_one, NNReal.coe_div, NNReal.coe_add,
    NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one, c] at Hred Hml ⊢
  exact Hred.trans Hml

/-- Every positive power tends to zero; the selected radius depends on the
degree and requested error alone. -/
theorem exists_positive_multilinear_radius (d : ℕ) (E : ℝ) (hE : 0 < E) :
    ∃ η : ℝ, 0 < η ∧ degreeConstant d * η ^ (((2 : ℝ) ^ d)⁻¹) ≤ E := by
  have hpow : 0 < (((2 : ℝ) ^ d)⁻¹) := by positivity
  have hc : Continuous (fun η : ℝ => degreeConstant d * η ^ (((2 : ℝ) ^ d)⁻¹)) :=
    continuous_const.mul (Real.continuous_rpow_const hpow.le)
  have hz : degreeConstant d * (0 : ℝ) ^ (((2 : ℝ) ^ d)⁻¹) = 0 := by
    rw [Real.zero_rpow hpow.ne', mul_zero]
  have he := hc.continuousAt.tendsto.eventually_lt_const
    (show degreeConstant d * (0 : ℝ) ^ (((2 : ℝ) ^ d)⁻¹) < E by rwa [hz])
  obtain ⟨a, ha, H⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨a / 2, by positivity, (H ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < a / 2)]
  linarith

/-- Unconditional dimension-free uniform top-component anti-concentration
for every positive degree, proved from actual Gaussian integrals and laws. -/
theorem uniformTopSmallBall (d : ℕ) (hd : 0 < d) : UniformTopSmallBall.{u} d := by
  cases d with
  | zero => omega
  | succ d =>
    intro δ hδ ε hε
    obtain ⟨η, hη, Hη⟩ := exists_positive_multilinear_radius d (ε ^ (2 ^ (d + 1)))
      (pow_pos hε _)
    let t : ℝ := η * Real.sqrt ((2 / (d + 1 : ℝ≥0) : ℝ)) ^ (d + 1) * Real.sqrt δ /
      (2 : ℝ) ^ (d + 1)
    have ht : 0 < t := by
      dsimp [t]
      have hv : (0 : ℝ) < ((2 / (d + 1 : ℝ≥0) : ℝ)) := by positivity
      exact div_pos (mul_pos (mul_pos hη (pow_pos (Real.sqrt_pos.2 hv) _))
        (Real.sqrt_pos.2 hδ)) (by positivity)
    refine ⟨t, ht, ?_⟩
    intro ι _ _ p hp hmass z
    have H := (gaussian_polynomial_top_power d p hp δ hδ hmass z η hη).trans Hη
    exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ (d + 1) ≠ 0) hε.le H

/-- The Hermite truncation induction now has its genuine Gaussian top
modulus, so uniform scalar polynomial anti-concentration follows in all
finite dimensions and every degree. -/
theorem gaussian_uniformSmallBall (d : ℕ) : UniformSmallBall.{u} d :=
  uniformSmallBall_of_top uniformTopSmallBall d

#print axioms cube_sub_const
#print axioms gaussian_polynomial_centered_pow_le_multilinear
#print axioms gaussian_polynomial_top_power
#print axioms exists_positive_multilinear_radius
#print axioms uniformTopSmallBall
#print axioms gaussian_uniformSmallBall

end
end ReflectedEntropy.GaussianPolynomialTopSmallBall
