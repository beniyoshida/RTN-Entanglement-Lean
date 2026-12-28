import GaussianPolynomialVariance

/-!
# The Hermite truncation induction for uniform small-ball bounds

This module isolates the analytic induction from the separately proved
finite-difference estimate. Its input is explicitly the uniform estimate
for polynomials with a non-negligible top Hermite component. It is not by
itself a proof of general Gaussian polynomial anti-concentration.
-/

namespace ReflectedEntropy.GaussianPolynomialInduction
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianHermiteTensor
open GaussianPolynomialVariance

universe u

/-- Uniformity includes the number of independent Gaussian coordinates. -/
def UniformSmallBall (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
    ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ),
      p.totalDegree ≤ d →
      (∫ x, MvPolynomial.eval x p ∂productGaussian ι) = 0 →
      1 ≤ (∫ x, MvPolynomial.eval x p ^ 2 ∂productGaussian ι) →
      ∀ z : ℝ, (productGaussian ι).real {x | |MvPolynomial.eval x p - z| ≤ t} ≤ ε

/-- The finite-difference estimate supplies this degree-only uniformity. -/
def UniformTopSmallBall (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
    ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ),
      p.totalDegree ≤ d → δ ≤ topMass p d →
      ∀ z : ℝ, (productGaussian ι).real {x | |MvPolynomial.eval x p - z| ≤ t} ≤ ε

theorem uniformSmallBall_zero : UniformSmallBall.{u} 0 := by
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro ι _ _ p hp hm hn z
  have hz := degree_zero_centered_squared_norm p (Nat.eq_zero_of_le_zero hp) hm
  rw [hz] at hn
  norm_num at hn

/-- Removing a small top component and applying the lower-degree bound
proves the induction step. All approximation errors are actual Gaussian
integrals and probabilities. -/
theorem uniformSmallBall_succ (d : ℕ)
    (ih : UniformSmallBall.{u} d) (htop : UniformTopSmallBall.{u} (d + 1)) :
    UniformSmallBall.{u} (d + 1) := by
  intro ε hε
  obtain ⟨a, ha, hprev⟩ := ih (ε / 2) (by positivity)
  let r : ℝ := a / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let δ : ℝ := min (1 / 4) (ε * r ^ 2 / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδsmall : δ ≤ 1 / 4 := min_le_left _ _
  have hδerror : δ ≤ ε * r ^ 2 / 2 := min_le_right _ _
  obtain ⟨b, hb, hlarge⟩ := htop δ hδ ε hε
  refine ⟨min r b, lt_min hr hb, ?_⟩
  intro ι _ _ p hp hm hn z
  by_cases hmass : δ ≤ topMass p (d + 1)
  · apply (measureReal_mono (fun x hx => hx.trans (min_le_right r b))).trans
    exact hlarge ι p hp hmass z
  · have hmass' : topMass p (d + 1) < δ := lt_of_not_ge hmass
    let q := truncate p d
    have hqdegree : q.totalDegree ≤ d := truncate_totalDegree p d
    have hqmean : (∫ x, MvPolynomial.eval x q ∂productGaussian ι) = 0 := by
      exact (truncate_mean p d).trans hm
    have hqnorm : (∫ x, MvPolynomial.eval x q ^ 2 ∂productGaussian ι) =
        (∫ x, MvPolynomial.eval x p ^ 2 ∂productGaussian ι) - topMass p (d + 1) := by
      simpa only [Nat.add_sub_cancel] using
        truncate_squared_norm_eq_full_sub_top p (d + 1) (by omega) hp
    have hqnormlower : 1 ≤ 4 * (∫ x, MvPolynomial.eval x q ^ 2 ∂productGaussian ι) := by
      rw [hqnorm]
      linarith
    let q' := MvPolynomial.C (2 : ℝ) * q
    have hq'eval (x : ι → ℝ) : MvPolynomial.eval x q' = 2 * MvPolynomial.eval x q := by
      simp [q']
    have hq'degree : q'.totalDegree ≤ d := by
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simpa only [MvPolynomial.totalDegree_C, zero_add] using hqdegree)
    have hq'mean : (∫ x, MvPolynomial.eval x q' ∂productGaussian ι) = 0 := by
      simp_rw [hq'eval]
      rw [integral_const_mul, hqmean, mul_zero]
    have hq'norm : 1 ≤ (∫ x, MvPolynomial.eval x q' ^ 2 ∂productGaussian ι) := by
      simp_rw [hq'eval, mul_pow]
      rw [integral_const_mul]
      norm_num
      exact hqnormlower
    have hlow := hprev ι q' hq'degree hq'mean hq'norm (2 * z)
    have hqprob : (productGaussian ι).real
        {x | |MvPolynomial.eval x q - z| ≤ min r b + r} ≤ ε / 2 := by
      apply (measureReal_mono (fun x hx => ?_)).trans hlow
      change |MvPolynomial.eval x q' - 2 * z| ≤ a
      rw [hq'eval]
      have hx' : |MvPolynomial.eval x q - z| ≤ min r b + r := hx
      have heq : |2 * MvPolynomial.eval x q - 2 * z| =
          2 * |MvPolynomial.eval x q - z| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [heq]
      have hmin := min_le_left r b
      dsimp [r] at *
      linarith
    have herror : (∫ x, (MvPolynomial.eval x p - MvPolynomial.eval x q) ^ 2
        ∂productGaussian ι) = topMass p (d + 1) := by
      simpa only [Nat.add_sub_cancel] using
        truncate_error_squared_norm_top p (d + 1) (by omega) hp
    have hierror : Integrable
        (fun x => (MvPolynomial.eval x p - MvPolynomial.eval x q) ^ 2)
          (productGaussian ι) := by
      have heval : (fun x => MvPolynomial.eval x ((p - q)^2)) =
          (fun x => (MvPolynomial.eval x p - MvPolynomial.eval x q)^2) := by
        funext x
        simp only [map_pow, map_sub]
      rw [← heval]
      exact mvPolynomial_integrable ((p - q)^2)
    have htransfer := window_transfer (productGaussian ι)
      (fun x => MvPolynomial.eval x p) (fun x => MvPolynomial.eval x q)
      hierror z (min r b) r hr
    rw [herror] at htransfer
    apply htransfer.trans
    have herr : topMass p (d + 1) / r ^ 2 ≤ ε / 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      linarith
    linarith

theorem uniformSmallBall_of_top (htop : ∀ d : ℕ, 0 < d → UniformTopSmallBall.{u} d)
    (d : ℕ) : UniformSmallBall.{u} d := by
  induction d with
  | zero => exact uniformSmallBall_zero
  | succ d ih => exact uniformSmallBall_succ d ih (htop (d + 1) (by omega))

#print axioms uniformSmallBall_zero
#print axioms uniformSmallBall_succ
#print axioms uniformSmallBall_of_top

end
end ReflectedEntropy.GaussianPolynomialInduction
