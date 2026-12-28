import GaussianMoments
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Gaussian sublevel estimates in one variable

The measure here is the actual standard Gaussian. Its density bound gives
sublevel estimates for affine functions, powers, and finite products of
complex linear factors evaluated on the real line. These are proved estimates,
but they are not the multivariate, dimension-independent Carbery--Wright
theorem required for the full tensor-network continuation.
-/

namespace ReflectedEntropy.GaussianSmallBall

open MeasureTheory ProbabilityTheory Set
open GaussianMoments
open scoped BigOperators

noncomputable def gaussianPeak : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

theorem gaussianPeak_pos : 0 < gaussianPeak := by
  unfold gaussianPeak
  positivity

theorem standardGaussian_density_le (x : ℝ) :
    gaussianPDF 0 1 x ≤ ENNReal.ofReal gaussianPeak := by
  apply ENNReal.ofReal_le_ofReal
  change (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ *
      Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ))) ≤ gaussianPeak
  simp only [mul_one, sub_zero]
  exact mul_le_of_le_one_right (le_of_lt gaussianPeak_pos)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))

theorem standardGaussian_le_peak_volume :
    standardGaussian ≤ ENNReal.ofReal gaussianPeak • volume := by
  rw [standardGaussian, gaussianReal_of_var_ne_zero 0 (one_ne_zero),
    ← withDensity_const]
  exact withDensity_mono (ae_of_all _ standardGaussian_density_le)

theorem standardGaussian_interval (a r : ℝ) (hr : 0 ≤ r) :
    standardGaussian.real (Icc (a - r) (a + r)) ≤ 2 * gaussianPeak * r := by
  have h := standardGaussian_le_peak_volume (Icc (a - r) (a + r))
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Icc,
    show (a + r) - (a - r) = 2 * r by ring] at h
  have hreal := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_of_lt gaussianPeak_pos),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr)] at hreal
  simpa only [measureReal_def, mul_assoc, mul_comm, mul_left_comm] using hreal

theorem standardGaussian_abs_sub_le (a r : ℝ) (hr : 0 ≤ r) :
    standardGaussian.real {x | |x - a| ≤ r} ≤ 2 * gaussianPeak * r := by
  have hs : {x : ℝ | |x - a| ≤ r} = Icc (a - r) (a + r) := by
    ext x
    simp only [mem_setOf_eq, mem_Icc, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hs]
  exact standardGaussian_interval a r hr

theorem standardGaussian_affine (a b r : ℝ) (ha : a ≠ 0) (hr : 0 ≤ r) :
    standardGaussian.real {x | |a * x + b| ≤ r} ≤
      2 * gaussianPeak * (r / |a|) := by
  have hs : {x : ℝ | |a * x + b| ≤ r} =
      {x : ℝ | |x - (-b / a)| ≤ r / |a|} := by
    ext x
    have heq : a * x + b = a * (x - (-b / a)) := by
      field_simp
      ring
    simp only [mem_setOf_eq, heq, abs_mul]
    simpa only [mul_comm] using
      (le_div_iff₀ (abs_pos.mpr ha) :
        |x - (-b / a)| ≤ r / |a| ↔ |x - (-b / a)| * |a| ≤ r).symm
  rw [hs]
  exact standardGaussian_abs_sub_le _ _ (div_nonneg hr (abs_nonneg a))

theorem standardGaussian_complex_factor (z : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    standardGaussian.real {x : ℝ | ‖(x : ℂ) - z‖ ≤ r} ≤
      2 * gaussianPeak * r := by
  apply (measureReal_mono (s₂ := {x : ℝ | |x - z.re| ≤ r}) ?_).trans
    (standardGaussian_abs_sub_le z.re r hr)
  intro x hx
  have hre := Complex.abs_re_le_norm ((x : ℂ) - z)
  have hre' : |x - z.re| ≤ ‖(x : ℂ) - z‖ := by simpa using hre
  exact hre'.trans hx

theorem exists_small_factor {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (hprod : (∏ i, f i) ≤ r ^ Fintype.card ι) : ∃ i, f i ≤ r := by
  classical
  by_contra h
  push_neg at h
  have hstrict : (∏ _i : ι, r) < ∏ i, f i :=
    Finset.prod_lt_prod_of_nonempty (fun _ _ => hr) (fun i _ => h i)
      Finset.univ_nonempty
  simp only [Finset.prod_const, Finset.card_univ] at hstrict
  exact (not_lt_of_ge hprod) hstrict

/-- A genuine Gaussian polynomial sublevel estimate, expressed through its
finite complex linear factors. The bound depends on the degree and leading
coefficient, and is uniform over the roots. -/
theorem standardGaussian_factored_polynomial {ι : Type*} [Fintype ι]
    [Nonempty ι] (z : ι → ℂ) (a : ℂ) (ha : a ≠ 0) (r : ℝ) (hr : 0 < r) :
    standardGaussian.real {x : ℝ |
      ‖a * ∏ i, ((x : ℂ) - z i)‖ ≤ ‖a‖ * r ^ Fintype.card ι} ≤
      (Fintype.card ι : ℝ) * (2 * gaussianPeak * r) := by
  classical
  have hsub : {x : ℝ |
      ‖a * ∏ i, ((x : ℂ) - z i)‖ ≤ ‖a‖ * r ^ Fintype.card ι} ⊆
      ⋃ i, {x : ℝ | ‖(x : ℂ) - z i‖ ≤ r} := by
    intro x hx
    change ‖a * ∏ i, ((x : ℂ) - z i)‖ ≤ ‖a‖ * r ^ Fintype.card ι at hx
    rw [norm_mul, norm_prod] at hx
    have hp := (mul_le_mul_left (norm_pos_iff.mpr ha)).mp hx
    obtain ⟨i, hi⟩ := exists_small_factor (fun i => ‖(x : ℂ) - z i‖) r hr hp
    exact mem_iUnion.mpr ⟨i, hi⟩
  calc
    _ ≤ standardGaussian.real (⋃ i, {x : ℝ | ‖(x : ℂ) - z i‖ ≤ r}) :=
      measureReal_mono hsub
    _ ≤ ∑ i, standardGaussian.real {x : ℝ | ‖(x : ℂ) - z i‖ ≤ r} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * gaussianPeak * r :=
      Finset.sum_le_sum (fun i _ => standardGaussian_complex_factor (z i) r hr.le)
    _ = _ := by simp

theorem standardGaussian_power (d : ℕ) (hd : d ≠ 0) (t : ℝ) (ht : 0 < t) :
    standardGaussian.real {x : ℝ | |x ^ d| ≤ t} ≤
      2 * gaussianPeak * t ^ ((d : ℝ)⁻¹) := by
  let r : ℝ := t ^ ((d : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have heq : r ^ d = t := Real.rpow_inv_natCast_pow ht.le hd
  have hs : {x : ℝ | |x ^ d| ≤ t} = {x : ℝ | |x - 0| ≤ r} := by
    ext x
    simp only [mem_setOf_eq, sub_zero, abs_pow, ← heq]
    exact pow_le_pow_iff_left₀ (abs_nonneg x) hr.le hd
  rw [hs]
  exact standardGaussian_abs_sub_le 0 r hr.le

theorem standardGaussian_factored_sublevel {ι : Type*} [Fintype ι]
    [Nonempty ι] (z : ι → ℂ) (a : ℂ) (ha : a ≠ 0) (α : ℝ) (hα : 0 < α) :
    standardGaussian.real {x : ℝ | ‖a * ∏ i, ((x : ℂ) - z i)‖ ≤ α} ≤
      (Fintype.card ι : ℝ) * (2 * gaussianPeak *
        (α / ‖a‖) ^ ((Fintype.card ι : ℝ)⁻¹)) := by
  have hdeg : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hbase : 0 < α / ‖a‖ := div_pos hα (norm_pos_iff.mpr ha)
  have heq : ‖a‖ * ((α / ‖a‖) ^ ((Fintype.card ι : ℝ)⁻¹)) ^
      Fintype.card ι = α := by
    rw [Real.rpow_inv_natCast_pow hbase.le hdeg]
    exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr ha)
  simpa only [heq] using standardGaussian_factored_polynomial z a ha
    ((α / ‖a‖) ^ ((Fintype.card ι : ℝ)⁻¹)) (Real.rpow_pos_of_pos hbase _)

noncomputable def powerSecondMoment (d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, (2 * j + 1 : ℝ)

theorem powerSecondMoment_pos (d : ℕ) : 0 < powerSecondMoment d := by
  unfold powerSecondMoment
  apply Finset.prod_pos
  intro j _
  positivity

theorem power_second_moment (d : ℕ) :
    (∫ x : ℝ, |x ^ d| ^ 2 ∂standardGaussian) = powerSecondMoment d := by
  have heq : (fun x : ℝ => |x ^ d| ^ 2) = fun x : ℝ => x ^ (2 * d) := by
    funext x
    rw [sq_abs, ← pow_mul, Nat.mul_comm]
  rw [heq, standardGaussian_moment_even]
  rfl

/-- Carbery--Wright form for the genuine scalar Gaussian monomial `x^d`,
normalized by its actual L2 moment. This is a special case, not a general
multivariate or Banach-valued Carbery--Wright result. -/
theorem gaussian_monomial_L2_smallBall (d : ℕ) (hd : d ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    standardGaussian.real {x : ℝ | |x ^ d| ≤
      t * Real.sqrt (∫ z : ℝ, |z ^ d| ^ 2 ∂standardGaussian)} ≤
      (2 * gaussianPeak * (Real.sqrt (powerSecondMoment d)) ^ ((d : ℝ)⁻¹)) *
        t ^ ((d : ℝ)⁻¹) := by
  rw [power_second_moment]
  have hs : 0 < Real.sqrt (powerSecondMoment d) :=
    Real.sqrt_pos.mpr (powerSecondMoment_pos d)
  have h := standardGaussian_power d hd (t * Real.sqrt (powerSecondMoment d))
    (mul_pos ht hs)
  rw [Real.mul_rpow ht.le hs.le] at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

instance : NoAtoms standardGaussian where
  measure_singleton x := by
    exact gaussianReal_absolutelyContinuous 0 (one_ne_zero) (by simp)

/-- The finite-root argument removes zero events for every nonzero
one-variable complex polynomial evaluated on real Gaussian samples. -/
theorem polynomial_eval_ne_zero_ae (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∀ᵐ x : ℝ ∂standardGaussian, p.eval (x : ℂ) ≠ 0 := by
  have hfinite : {x : ℝ | p.eval (x : ℂ) = 0}.Finite := by
    exact (Polynomial.finite_setOf_isRoot hp).preimage
      (Complex.ofReal_injective.injOn)
  simpa only [ae_iff, not_ne_iff] using hfinite.measure_zero (μ := standardGaussian)

/-- The factorization is supplied by the proved fundamental theorem of
algebra, rather than required from the caller. This bound is normalized by
the leading coefficient, not the full polynomial's Lp moment. -/
theorem gaussian_polynomial_leadingCoeff_smallBall (p : Polynomial ℂ)
    (hp : p ≠ 0) (hd : p.natDegree ≠ 0) (α : ℝ) (hα : 0 < α) :
    standardGaussian.real {x : ℝ | ‖p.eval (x : ℂ)‖ ≤ α} ≤
      (p.natDegree : ℝ) * (2 * gaussianPeak *
        (α / ‖p.leadingCoeff‖) ^ ((p.natDegree : ℝ)⁻¹)) := by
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
  have h := standardGaussian_factored_sublevel
    (fun i : Fin roots.length => roots[i.val]) p.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hp) α hα
  simpa only [← heval, Fintype.card_fin, hcard] using h

theorem one_le_powerSecondMoment (d : ℕ) : 1 ≤ powerSecondMoment d := by
  have h := Finset.prod_le_prod (s := Finset.range d)
    (f := fun _ => (1 : ℝ)) (g := fun j : ℕ => (2 * j + 1 : ℝ))
    (fun _ _ => by norm_num) (fun j _ => by
      change (1 : ℝ) ≤ 2 * (j : ℝ) + 1
      nlinarith [Nat.cast_nonneg (α := ℝ) j])
  simpa only [Finset.prod_const_one, powerSecondMoment] using h

theorem powerSecondMoment_le (d : ℕ) :
    powerSecondMoment d ≤ (2 * (d : ℝ)) ^ d := by
  unfold powerSecondMoment
  have h := Finset.prod_le_prod (s := Finset.range d)
    (f := fun j : ℕ => (2 * j + 1 : ℝ)) (g := fun _ => 2 * (d : ℝ))
    (fun _ _ => by positivity)
    (fun j hj => by
      have hjd : (j : ℝ) + 1 ≤ d := by exact_mod_cast Finset.mem_range.mp hj
      change 2 * (j : ℝ) + 1 ≤ 2 * (d : ℝ)
      linarith)
  simpa only [Finset.prod_const, Finset.card_range] using h

theorem powerSecondMoment_root_le (d : ℕ) (hd : d ≠ 0) :
    (Real.sqrt (powerSecondMoment d)) ^ ((d : ℝ)⁻¹) ≤ 2 * d := by
  have hM := one_le_powerSecondMoment d
  have hs : Real.sqrt (powerSecondMoment d) ≤ powerSecondMoment d := by
    apply (Real.sqrt_le_left (le_trans (by norm_num) hM)).mpr
    nlinarith
  have h := Real.rpow_le_rpow (Real.sqrt_nonneg _)
    (hs.trans (powerSecondMoment_le d)) (inv_nonneg.mpr (Nat.cast_nonneg d))
  rwa [Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 2 * d) hd] at h

/-- The monomial special case has one numerical constant for every positive
degree, and uses the actual Gaussian L2 norm. The general polynomial and
Banach-valued Carbery--Wright theorem is still separate. -/
theorem gaussian_monomial_carberyWright (d : ℕ) (hd : d ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    standardGaussian.real {x : ℝ | |x ^ d| ≤
      t * Real.sqrt (∫ z : ℝ, |z ^ d| ^ 2 ∂standardGaussian)} ≤
      4 * gaussianPeak * d * t ^ ((d : ℝ)⁻¹) := by
  apply (gaussian_monomial_L2_smallBall d hd t ht).trans
  calc
    _ ≤ (2 * gaussianPeak * (2 * (d : ℝ))) * t ^ ((d : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (powerSecondMoment_root_le d hd)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) gaussianPeak_pos.le))
        (Real.rpow_nonneg ht.le _)
    _ = _ := by ring

/-- A dimension-independent Banach-valued special case, for polynomials
whose values lie on one fixed vector ray. This does not include general
Banach-valued coordinate polynomials. -/
theorem gaussian_banach_monomial_carberyWright
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (ha : a ≠ 0) (d : ℕ) (hd : d ≠ 0) (t : ℝ) (ht : 0 < t) :
    standardGaussian.real {x : ℝ | ‖x ^ d • a‖ ≤
      t * Real.sqrt (∫ z : ℝ, ‖z ^ d • a‖ ^ 2 ∂standardGaussian)} ≤
      4 * gaussianPeak * d * t ^ ((d : ℝ)⁻¹) := by
  have hint : (∫ z : ℝ, ‖z ^ d • a‖ ^ 2 ∂standardGaussian) =
      ‖a‖ ^ 2 * powerSecondMoment d := by
    calc
      _ = ∫ z : ℝ, ‖a‖ ^ 2 * |z ^ d| ^ 2 ∂standardGaussian := by
        apply integral_congr_ae
        apply ae_of_all
        intro z
        change ‖z ^ d • a‖ ^ 2 = ‖a‖ ^ 2 * |z ^ d| ^ 2
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        ring
      _ = _ := by rw [integral_const_mul, power_second_moment]
  have hsqrt : Real.sqrt (‖a‖ ^ 2 * powerSecondMoment d) =
      ‖a‖ * Real.sqrt (powerSecondMoment d) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hset : {x : ℝ | ‖x ^ d • a‖ ≤
      t * Real.sqrt (∫ z : ℝ, ‖z ^ d • a‖ ^ 2 ∂standardGaussian)} =
      {x : ℝ | |x ^ d| ≤ t * Real.sqrt (powerSecondMoment d)} := by
    ext x
    rw [hint, hsqrt]
    simp only [Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs]
    rw [show t * (‖a‖ * Real.sqrt (powerSecondMoment d)) =
      (t * Real.sqrt (powerSecondMoment d)) * ‖a‖ by ring]
    exact mul_le_mul_right (norm_pos_iff.mpr ha)
  rw [hset]
  simpa only [power_second_moment] using gaussian_monomial_carberyWright d hd t ht

#print axioms gaussianPeak_pos
#print axioms standardGaussian_density_le
#print axioms standardGaussian_le_peak_volume
#print axioms standardGaussian_interval
#print axioms standardGaussian_abs_sub_le
#print axioms standardGaussian_affine
#print axioms standardGaussian_complex_factor
#print axioms exists_small_factor
#print axioms standardGaussian_factored_polynomial
#print axioms standardGaussian_power
#print axioms standardGaussian_factored_sublevel
#print axioms powerSecondMoment_pos
#print axioms power_second_moment
#print axioms gaussian_monomial_L2_smallBall
#print axioms polynomial_eval_ne_zero_ae
#print axioms gaussian_polynomial_leadingCoeff_smallBall
#print axioms one_le_powerSecondMoment
#print axioms powerSecondMoment_le
#print axioms powerSecondMoment_root_le
#print axioms gaussian_monomial_carberyWright
#print axioms gaussian_banach_monomial_carberyWright

end ReflectedEntropy.GaussianSmallBall
