import GaussianPolynomialInduction
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Mean normalization of a dimension-uniform Gaussian small-ball modulus

This adapter uses the explicitly supplied centered, second-moment-normalized
modulus. All means, variances, and probabilities below are actual finite-product
Gaussian integrals. The adapter is separate from the proof of that uniform input.
-/

namespace ReflectedEntropy.GaussianPolynomialMeanSmallBall
noncomputable section
open MeasureTheory ProbabilityTheory Filter GaussianMoments GaussianHermiteTensor
open GaussianPolynomialVariance GaussianPolynomialInduction
open scoped BigOperators Topology

universe u v

/-- The actual Gaussian mean of the polynomial. -/
def polynomialMean {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) : ℝ :=
  ∫ x, MvPolynomial.eval x p ∂productGaussian ι

/-- The actual centered Gaussian second moment. -/
def polynomialVariance {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) : ℝ :=
  ∫ x, (MvPolynomial.eval x p - polynomialMean p) ^ 2 ∂productGaussian ι

theorem polynomialVariance_nonneg {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    0 ≤ polynomialVariance p := integral_nonneg (fun _ => sq_nonneg _)

theorem polynomial_centered_square_integrable {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) :
    Integrable (fun x => (MvPolynomial.eval x p - polynomialMean p) ^ 2) (productGaussian ι) := by
  have heq : (fun x : ι → ℝ => MvPolynomial.eval x
      ((p - MvPolynomial.C (polynomialMean p)) ^ 2)) =
      (fun x => (MvPolynomial.eval x p - polynomialMean p) ^ 2) := by
    funext x
    rw [MvPolynomial.eval_pow, (MvPolynomial.eval x).map_sub, MvPolynomial.eval_C]
  rw [← heq]
  exact mvPolynomial_integrable _

/-- Low variance controls a mean-relative small ball by an actual squared-error tail. -/
theorem mean_sublevel_le_variance {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hm : polynomialMean p ≠ 0) (t : ℝ) (ht : t ≤ 1 / 2) :
    (productGaussian ι).real {x | |MvPolynomial.eval x p| ≤ t * |polynomialMean p|} ≤
      polynomialVariance p / (|polynomialMean p| / 2) ^ 2 := by
  have hmpos : 0 < |polynomialMean p| := abs_pos.mpr hm
  refine (measureReal_mono (fun x hx => ?_)).trans
    (squared_error_tail (productGaussian ι) (fun x => MvPolynomial.eval x p - polynomialMean p)
      (polynomial_centered_square_integrable p) (|polynomialMean p| / 2) (by positivity))
  change |polynomialMean p| / 2 ≤ |MvPolynomial.eval x p - polynomialMean p|
  have habs : |polynomialMean p| ≤
      |MvPolynomial.eval x p| + |MvPolynomial.eval x p - polynomialMean p| := by
    calc
      _ = |MvPolynomial.eval x p - (MvPolynomial.eval x p - polynomialMean p)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have ht' := mul_le_mul_of_nonneg_right ht (abs_nonneg (polynomialMean p))
  change |MvPolynomial.eval x p| ≤ t * |polynomialMean p| at hx
  linarith

/-- Mean-relative small-ball uniformity includes all finite input dimensions. -/
def UniformMeanSmallBall (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
    ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ),
      p.totalDegree ≤ d → polynomialMean p ≠ 0 →
      (productGaussian ι).real {x | |MvPolynomial.eval x p| ≤ t * |polynomialMean p|} ≤ ε

/-- A genuine centered uniform modulus yields the mean-relative modulus needed in the paper. -/
theorem uniformMeanSmallBall_of_uniformSmallBall (d : ℕ) (hU : UniformSmallBall.{u} d) :
    UniformMeanSmallBall.{u} d := by
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨r, hr, hsmall⟩ := hU ε hε
  let t : ℝ := min (1 / 2) (r * Real.sqrt δ)
  have ht : 0 < t := lt_min (by norm_num) (mul_pos hr (Real.sqrt_pos.2 hδ))
  refine ⟨t, ht, ?_⟩
  intro ι _ _ p hp hm
  let m := polynomialMean p
  let V := polynomialVariance p
  have hm0 : m ≠ 0 := hm
  have hmpos : 0 < |m| := abs_pos.mpr hm0
  have hV0 : 0 ≤ V := polynomialVariance_nonneg p
  by_cases hlow : V ≤ δ * m ^ 2
  · apply (mean_sublevel_le_variance p hm t (min_le_left _ _)).trans
    apply (div_le_iff₀ (sq_pos_of_pos (show 0 < |polynomialMean p| / 2 by positivity))).mpr
    change V ≤ ε * (|m| / 2) ^ 2
    rw [div_pow, sq_abs]
    dsimp [δ] at hlow
    nlinarith
  · have hlarge : δ * m ^ 2 < V := lt_of_not_ge hlow
    have hV : 0 < V := lt_of_le_of_lt (mul_nonneg hδ.le (sq_nonneg m)) hlarge
    let s := Real.sqrt V
    have hs : 0 < s := Real.sqrt_pos.2 hV
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hsq : s ^ 2 = V := Real.sq_sqrt hV.le
    let q : MvPolynomial ι ℝ := MvPolynomial.C s⁻¹ * (p - MvPolynomial.C m)
    have hqeval (x : ι → ℝ) : MvPolynomial.eval x q = s⁻¹ * (MvPolynomial.eval x p - m) := by
      simp only [q, map_mul, map_sub, MvPolynomial.eval_C]
    have hqdegree : q.totalDegree ≤ d := by
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simpa only [MvPolynomial.totalDegree_C, zero_add] using
        (MvPolynomial.totalDegree_sub_C_le p m).trans hp
    have hqmean : (∫ x, MvPolynomial.eval x q ∂productGaussian ι) = 0 := by
      simp_rw [hqeval]
      rw [integral_const_mul]
      have hc := centered_integral p
      simp only [map_sub, MvPolynomial.eval_C] at hc
      exact congrArg (fun a : ℝ => s⁻¹ * a) hc |>.trans (mul_zero _)
    have hqnorm : (∫ x, MvPolynomial.eval x q ^ 2 ∂productGaussian ι) = 1 := by
      simp_rw [hqeval, mul_pow]
      rw [integral_const_mul]
      change s⁻¹ ^ 2 * V = 1
      rw [← hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs0)]
    have hwindow := hsmall ι q hqdegree hqmean hqnorm.ge (-m / s)
    have hscale : Real.sqrt δ * |m| ≤ s := by
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hs.le).mp
      rw [mul_pow, Real.sq_sqrt hδ.le, sq_abs, hsq]
      exact hlarge.le
    apply (measureReal_mono (fun x hx => ?_)).trans hwindow
    change |MvPolynomial.eval x q - (-m / s)| ≤ r
    rw [hqeval]
    have heq : s⁻¹ * (MvPolynomial.eval x p - m) - (-m / s) = MvPolynomial.eval x p / s := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [heq, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    have htbound : t ≤ r * Real.sqrt δ := min_le_right _ _
    have hprod := mul_le_mul_of_nonneg_right htbound hmpos.le
    have hprod' := mul_le_mul_of_nonneg_left hscale hr.le
    change |MvPolynomial.eval x p| ≤ t * |m| at hx
    nlinarith

/-- Varying numbers of coordinates and varying coefficients are allowed: the degree
alone is fixed, so any mean-relative threshold tending to zero gives vanishing probability. -/
theorem varying_dimension_mean_sublevel_tendsto_zero (d : ℕ)
    (hU : UniformSmallBall.{u} d) {κ : Type v} (l : Filter κ)
    (ι : κ → Type u) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (p : ∀ k, MvPolynomial (ι k) ℝ) (hp : ∀ k, (p k).totalDegree ≤ d)
    (hm : ∀ k, polynomialMean (p k) ≠ 0) (a : κ → ℝ)
    (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun k => (productGaussian (ι k)).real
      {x | |MvPolynomial.eval x (p k)| ≤ a k * |polynomialMean (p k)|}) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall (fun k => hb.trans_le measureReal_nonneg)
  · intro ε hε
    obtain ⟨t, ht, hsmall⟩ := uniformMeanSmallBall_of_uniformSmallBall d hU (ε / 2) (by positivity)
    have hat : ∀ᶠ k in l, a k < t := (tendsto_order.mp ha).2 t ht
    filter_upwards [hat] with k hk
    have hmono : (productGaussian (ι k)).real
        {x | |MvPolynomial.eval x (p k)| ≤ a k * |polynomialMean (p k)|} ≤
        (productGaussian (ι k)).real
          {x | |MvPolynomial.eval x (p k)| ≤ t * |polynomialMean (p k)|} := by
      exact measureReal_mono (fun x hx => hx.trans
        (mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)))
    exact lt_of_le_of_lt (hmono.trans (hsmall (ι k) (p k) (hp k) (hm k))) (by linarith)

#print axioms polynomialVariance_nonneg
#print axioms polynomial_centered_square_integrable
#print axioms mean_sublevel_le_variance
#print axioms uniformMeanSmallBall_of_uniformSmallBall
#print axioms varying_dimension_mean_sublevel_tendsto_zero

end
end ReflectedEntropy.GaussianPolynomialMeanSmallBall
