import GaussianSmallBall
import MomentTail

/-!
# Polynomial sublevel bounds relative to a bounded witness

These are uniform over all coefficients of a one-variable complex polynomial.
The normalization is its value at an actual witness, not its leading
coefficient. They are a root-factor ingredient for a Gaussian rotation
approach to the multivariate problem; they do not assert that a bounded
witness comparable to the Gaussian moment exists in arbitrary dimension.
-/

namespace ReflectedEntropy.GaussianPolynomialSublevel

open MeasureTheory Set
open GaussianMoments GaussianSmallBall
open scoped BigOperators

theorem relative_factor_near_witness (x a : ℝ) (z : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hx : |x - a| ≤ R)
    (hfactor : ‖(x : ℂ) - z‖ ≤ r * ‖(a : ℂ) - z‖) :
    ‖(x : ℂ) - z‖ ≤ 2 * r * R := by
  have htriangle : ‖(a : ℂ) - z‖ ≤ |x - a| + ‖(x : ℂ) - z‖ := by
    have h := norm_add_le ((a : ℂ) - x) ((x : ℂ) - z)
    rw [sub_add_sub_cancel] at h
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm a x] using h
  have hle : ‖(x : ℂ) - z‖ ≤ r * (R + ‖(x : ℂ) - z‖) :=
    hfactor.trans (mul_le_mul_of_nonneg_left (htriangle.trans (by linarith)) hr)
  have hnonneg : 0 ≤ ‖(x : ℂ) - z‖ := norm_nonneg _
  nlinarith

theorem factored_sublevel_subset {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) (a : ℝ) (r R : ℝ) (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hR : 0 ≤ R) :
    {x : ℝ | (∏ i, ‖(x : ℂ) - z i‖) ≤
      r ^ Fintype.card ι * ∏ i, ‖(a : ℂ) - z i‖} ⊆
      {x : ℝ | R < |x - a|} ∪
        ⋃ i, {x : ℝ | ‖(x : ℂ) - z i‖ ≤ 2 * r * R} := by
  classical
  intro x hx
  by_cases hfar : R < |x - a|
  · exact Or.inl hfar
  right
  by_cases hz : ∃ i, (a : ℂ) - z i = 0
  · obtain ⟨i, hi⟩ := hz
    have hpzero : (∏ j, ‖(a : ℂ) - z j‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero])
    rw [hpzero, mul_zero] at hx
    have hxzero : (∏ j, ‖(x : ℂ) - z j‖) = 0 :=
      le_antisymm hx (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hxzero
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change ‖(x : ℂ) - z j‖ ≤ 2 * r * R
    rw [hj]
    positivity
  · push_neg at hz
    have hprodpos : 0 < ∏ i, ‖(a : ℂ) - z i‖ :=
      Finset.prod_pos (fun i _ => norm_pos_iff.mpr (hz i))
    have hratio : (∏ i, ‖(x : ℂ) - z i‖ / ‖(a : ℂ) - z i‖) ≤
        r ^ Fintype.card ι := by
      rw [Finset.prod_div_distrib]
      exact (div_le_iff₀ hprodpos).mpr (by simpa only [mul_comm] using hx)
    obtain ⟨i, hi⟩ := exists_small_factor
      (fun i => ‖(x : ℂ) - z i‖ / ‖(a : ℂ) - z i‖) r hr hratio
    have hfactor := (div_le_iff₀ (norm_pos_iff.mpr (hz i))).mp hi
    exact mem_iUnion.mpr ⟨i, relative_factor_near_witness x a (z i) r R
      hr.le hrhalf (le_of_not_gt hfar) hfactor⟩

theorem gaussian_squared_distance_integrable (a : ℝ) :
    Integrable (fun x : ℝ => |x - a| ^ 2) standardGaussian := by
  have heq : (fun x : ℝ => |x - a| ^ 2) =
      fun x : ℝ => x ^ 2 - (2 * a) * x + a ^ 2 := by
    funext x
    rw [sq_abs]
    ring
  rw [heq]
  have hlinear : Integrable (fun x : ℝ => (2 * a) * x) standardGaussian := by
    simpa only [pow_one] using (standardGaussian_integrable_pow 1).const_mul (2 * a)
  exact ((standardGaussian_integrable_pow 2).sub hlinear).add (integrable_const _)

theorem gaussian_squared_distance_integral (a : ℝ) :
    (∫ x : ℝ, |x - a| ^ 2 ∂standardGaussian) = 1 + a ^ 2 := by
  have heq : (fun x : ℝ => |x - a| ^ 2) =
      fun x : ℝ => x ^ 2 - (2 * a) * x + a ^ 2 := by
    funext x
    rw [sq_abs]
    ring
  have hlinear : Integrable (fun x : ℝ => (2 * a) * x) standardGaussian := by
    simpa only [pow_one] using (standardGaussian_integrable_pow 1).const_mul (2 * a)
  rw [heq, integral_add (f := fun x : ℝ => x ^ 2 - (2 * a) * x)
    (g := fun _ : ℝ => a ^ 2) ((standardGaussian_integrable_pow 2).sub hlinear)
    (integrable_const _), integral_sub (f := fun x : ℝ => x ^ 2)
      (g := fun x : ℝ => (2 * a) * x) (standardGaussian_integrable_pow 2)
      hlinear, integral_const_mul]
  have hsecond : (∫ x : ℝ, x ^ 2 ∂standardGaussian) = 1 := by
    simpa using standardGaussian_moment_even 1
  simp only [hsecond, show (∫ x : ℝ, x ∂standardGaussian) = 0 by
    simpa only [pow_one] using standardGaussian_moment_one,
    mul_zero, sub_zero, integral_const, measureReal_univ_eq_one, one_smul]

theorem gaussian_distance_tail (a R : ℝ) (hR : 0 < R) :
    standardGaussian.real {x : ℝ | R < |x - a|} ≤ (1 + a ^ 2) / R ^ 2 := by
  simpa only [gaussian_squared_distance_integral] using
    MomentTail.measure_gt_le_moment_div standardGaussian
      (fun x : ℝ => |x - a|) 2 R (fun _ => abs_nonneg _)
      (gaussian_squared_distance_integrable a) hR

/-- The coefficient dependence disappears when the polynomial is
normalized by its value at a witness. The radius is left free for
optimization in the intended rotation application. -/
theorem gaussian_factored_witness_sublevel {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) (c : ℂ) (hc : c ≠ 0) (a r R : ℝ) (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hR : 0 < R) :
    standardGaussian.real {x : ℝ | ‖c * ∏ i, ((x : ℂ) - z i)‖ ≤
      r ^ Fintype.card ι * ‖c * ∏ i, ((a : ℂ) - z i)‖} ≤
      (1 + a ^ 2) / R ^ 2 + (Fintype.card ι : ℝ) * (4 * gaussianPeak * r * R) := by
  have hsub : {x : ℝ | ‖c * ∏ i, ((x : ℂ) - z i)‖ ≤
      r ^ Fintype.card ι * ‖c * ∏ i, ((a : ℂ) - z i)‖} ⊆
      {x : ℝ | R < |x - a|} ∪
        ⋃ i, {x : ℝ | ‖(x : ℂ) - z i‖ ≤ 2 * r * R} := by
    intro x hx
    apply factored_sublevel_subset z a r R hr hrhalf hR.le
    simp only [mem_setOf_eq, norm_mul, norm_prod] at hx ⊢
    exact (mul_le_mul_left (norm_pos_iff.mpr hc)).mp
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hx)
  calc
    _ ≤ standardGaussian.real ({x : ℝ | R < |x - a|} ∪
        ⋃ i, {x : ℝ | ‖(x : ℂ) - z i‖ ≤ 2 * r * R}) := measureReal_mono hsub
    _ ≤ standardGaussian.real {x : ℝ | R < |x - a|} +
        standardGaussian.real (⋃ i, {x : ℝ | ‖(x : ℂ) - z i‖ ≤ 2 * r * R}) :=
      measureReal_union_le _ _
    _ ≤ (1 + a ^ 2) / R ^ 2 +
        ∑ i, standardGaussian.real {x : ℝ | ‖(x : ℂ) - z i‖ ≤ 2 * r * R} :=
      add_le_add (gaussian_distance_tail a R hR) (measureReal_iUnion_fintype_le _)
    _ ≤ (1 + a ^ 2) / R ^ 2 + ∑ _i : ι, 2 * gaussianPeak * (2 * r * R) :=
      add_le_add_left (Finset.sum_le_sum (fun i _ =>
        standardGaussian_complex_factor (z i) (2 * r * R) (by positivity))) _
    _ = _ := by simp; ring

/-- A genuinely uniform estimate for every nonzero univariate polynomial,
with its actual evaluation at the witness as normalization. -/
theorem gaussian_polynomial_witness_sublevel (p : Polynomial ℂ)
    (hp : p ≠ 0) (hd : p.natDegree ≠ 0) (a r R : ℝ) (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hR : 0 < R) :
    standardGaussian.real {x : ℝ | ‖p.eval (x : ℂ)‖ ≤
      r ^ p.natDegree * ‖p.eval (a : ℂ)‖} ≤
      (1 + a ^ 2) / R ^ 2 + (p.natDegree : ℝ) * (4 * gaussianPeak * r * R) := by
  let roots : List ℂ := p.roots.toList
  have hcard : roots.length = p.natDegree := by
    simpa only [roots, Multiset.length_toList, Polynomial.map_id] using
      (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  letI : Nonempty (Fin roots.length) := Fin.pos_iff_nonempty.mp
    (by rw [hcard]; exact Nat.pos_of_ne_zero hd)
  have heval (x : ℝ) : p.eval (x : ℂ) = p.leadingCoeff *
      ∏ i : Fin roots.length, ((x : ℂ) - roots[i.val]) := by
    rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p),
      Fin.prod_univ_fun_getElem]
    congr 1
    change (p.roots.map (fun a => (x : ℂ) - a)).prod =
      (roots.map (fun a => (x : ℂ) - a)).prod
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have h := gaussian_factored_witness_sublevel
    (fun i : Fin roots.length => roots[i.val]) p.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hp) a r R hr hrhalf hR
  simpa only [← heval, Fintype.card_fin, hcard] using h

/-- Optimizing the truncation radius gives a positive power estimate
uniform over the roots and coefficients. It does not normalize by an Lp
moment: the value at the specified witness remains explicit. -/
theorem gaussian_polynomial_witness_power_sublevel (p : Polynomial ℂ)
    (hp : p ≠ 0) (hd : p.natDegree ≠ 0) (a u : ℝ)
    (hu : 0 < u) (huhalf : u ≤ 1 / 2) :
    standardGaussian.real {x : ℝ | ‖p.eval (x : ℂ)‖ ≤
      u ^ (2 * p.natDegree) * ‖p.eval (a : ℂ)‖} ≤
      (1 + a ^ 2 + 4 * p.natDegree * gaussianPeak) * u := by
  have huone : u ≤ 1 := by linarith
  have hrhalf : u ^ 2 ≤ 1 / 2 := by nlinarith
  have h := gaussian_polynomial_witness_sublevel p hp hd a (u ^ 2) (u⁻¹)
    (sq_pos_of_pos hu) hrhalf (inv_pos.mpr hu)
  have hpow : (u ^ 2) ^ p.natDegree = u ^ (2 * p.natDegree) :=
    (pow_mul u 2 p.natDegree).symm
  rw [hpow] at h
  have hformula : (1 + a ^ 2) / (u⁻¹) ^ 2 +
      (p.natDegree : ℝ) * (4 * gaussianPeak * u ^ 2 * u⁻¹) =
      (1 + a ^ 2) * u ^ 2 + 4 * p.natDegree * gaussianPeak * u := by
    field_simp
    ring
  rw [hformula] at h
  apply h.trans
  have hsquare : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ 1 + a ^ 2)]

#print axioms relative_factor_near_witness
#print axioms factored_sublevel_subset
#print axioms gaussian_squared_distance_integrable
#print axioms gaussian_squared_distance_integral
#print axioms gaussian_distance_tail
#print axioms gaussian_factored_witness_sublevel
#print axioms gaussian_polynomial_witness_sublevel
#print axioms gaussian_polynomial_witness_power_sublevel

end ReflectedEntropy.GaussianPolynomialSublevel
