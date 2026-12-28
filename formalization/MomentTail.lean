import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Actual measure bounds from nonnegative moments

These statements apply Markov's inequality to integrable powers of a
nonnegative random variable. The measure is finite, and can in particular
be a probability measure. Integrability of the power includes its almost
everywhere measurability; no tail inequality is assumed.

The real-power specialization tracks the dimension factor and threshold
in the centered cut-Gram proof. The moment order is a fixed natural
number chosen before taking a large-dimension limit. A finite-family
version also supplies the union/triangle step for centered components.
The final statements transfer good-event bounds to actual integrals,
including convergence across varying probability spaces.
-/

namespace ReflectedEntropy.MomentTail

open MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Markov's inequality for an integrable natural-number moment of a
nonnegative variable, stated for the strict upper-tail event. -/
theorem measure_gt_le_moment_div (X : Ω → ℝ) (p : ℕ) (t : ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (hint : Integrable (fun ω => X ω ^ p) μ)
    (ht : 0 < t) :
    μ.real {ω | t < X ω} ≤ (∫ ω, X ω ^ p ∂μ) / t ^ p := by
  have hsub : {ω | t < X ω} ⊆ {ω | t ^ p ≤ X ω ^ p} := by
    intro ω hω
    exact pow_le_pow_left₀ (le_of_lt ht) (le_of_lt hω) p
  have hmono := measureReal_mono (μ := μ) hsub
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => pow_nonneg (hX ω) p)) hint (t ^ p)
  apply (le_div_iff₀ (pow_pos ht p)).mpr
  calc
    μ.real {ω | t < X ω} * t ^ p ≤
        μ.real {ω | t ^ p ≤ X ω ^ p} * t ^ p :=
      mul_le_mul_of_nonneg_right hmono (le_of_lt (pow_pos ht p))
    _ ≤ ∫ ω, X ω ^ p ∂μ := by simpa only [mul_comm] using hmark

/-- A supplied upper bound for a genuine moment yields the corresponding
tail bound. -/
theorem measure_gt_le_bound_div (X : Ω → ℝ) (p : ℕ) (t M : ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (hint : Integrable (fun ω => X ω ^ p) μ)
    (ht : 0 < t) (hbound : (∫ ω, X ω ^ p ∂μ) ≤ M) :
    μ.real {ω | t < X ω} ≤ M / t ^ p := by
  exact (measure_gt_le_moment_div μ X p t hX hint ht).trans
    (div_le_div_of_nonneg_right hbound (le_of_lt (pow_pos ht p)))

/-- The exact real-power exponent produced by the even-moment Gram
bound and threshold `χ ^ (-α)`. -/
theorem measure_gt_rpow_le_even_moment_bound
    (X : Ω → ℝ) (ℓ : ℕ) (χ C₀ g α K : ℝ)
    (hX : ∀ ω, 0 ≤ X ω)
    (hint : Integrable (fun ω => X ω ^ (2 * ℓ)) μ)
    (hχ : 0 < χ)
    (hbound : (∫ ω, X ω ^ (2 * ℓ) ∂μ) ≤
      K * χ ^ (C₀ - (ℓ : ℝ) * g)) :
    μ.real {ω | χ ^ (-α) < X ω} ≤
      K * χ ^ (C₀ - (ℓ : ℝ) * (g - 2 * α)) := by
  have htail := measure_gt_le_bound_div μ X (2 * ℓ) (χ ^ (-α))
    (K * χ ^ (C₀ - (ℓ : ℝ) * g)) hX hint (Real.rpow_pos_of_pos hχ _) hbound
  calc
    μ.real {ω | χ ^ (-α) < X ω} ≤
        (K * χ ^ (C₀ - (ℓ : ℝ) * g)) / (χ ^ (-α)) ^ (2 * ℓ) := htail
    _ = K * χ ^ (C₀ - (ℓ : ℝ) * (g - 2 * α)) := by
      rw [← Real.rpow_mul_natCast (le_of_lt hχ) (-α) (2 * ℓ)]
      rw [mul_div_assoc, ← Real.rpow_sub hχ]
      congr 1
      congr 1
      push_cast
      ring

/-- Once the fixed moment order beats the dimension factor, its actual
upper-tail probability is bounded by the desired inverse power. -/
theorem measure_gt_rpow_le_polynomial_tail
    (X : Ω → ℝ) (ℓ : ℕ) (χ C₀ g α β K : ℝ)
    (hX : ∀ ω, 0 ≤ X ω)
    (hint : Integrable (fun ω => X ω ^ (2 * ℓ)) μ)
    (hχ : 1 ≤ χ) (hK : 0 ≤ K)
    (hbound : (∫ ω, X ω ^ (2 * ℓ) ∂μ) ≤
      K * χ ^ (C₀ - (ℓ : ℝ) * g))
    (hexponent : C₀ - (ℓ : ℝ) * (g - 2 * α) ≤ -β) :
    μ.real {ω | χ ^ (-α) < X ω} ≤ K * χ ^ (-β) := by
  exact (measure_gt_rpow_le_even_moment_bound μ X ℓ χ C₀ g α K hX hint
    (lt_of_lt_of_le zero_lt_one hχ) hbound).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hχ hexponent) hK)

/-- A fixed positive even-moment order can beat any requested polynomial
tail exponent when `2 * α < g`. It does not depend on `χ`. -/
theorem exists_fixed_moment_order (C₀ g α β : ℝ) (hα : 2 * α < g) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ C₀ - (ℓ : ℝ) * (g - 2 * α) ≤ -β := by
  have hden : 0 < g - 2 * α := sub_pos.mpr hα
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max 0 ((C₀ + β) / (g - 2 * α)))
  have hℓpos : (0 : ℝ) < ℓ := lt_of_le_of_lt (le_max_left _ _) hℓ
  have hquot : (C₀ + β) / (g - 2 * α) < ℓ :=
    lt_of_le_of_lt (le_max_right _ _) hℓ
  have hmul : C₀ + β < (ℓ : ℝ) * (g - 2 * α) :=
    (div_lt_iff₀ hden).mp hquot
  exact ⟨ℓ, by exact_mod_cast hℓpos, by linarith⟩

/-- Finite union/triangle step. If a sum exceeds the sum of the chosen
positive thresholds, at least one summand exceeds its own threshold. -/
theorem measure_sum_gt_le_sum_moment_bounds {I : Type*} [Fintype I]
    (X : I → Ω → ℝ) (p : ℕ) (t M : I → ℝ)
    (hX : ∀ i ω, 0 ≤ X i ω)
    (hint : ∀ i, Integrable (fun ω => X i ω ^ p) μ)
    (ht : ∀ i, 0 < t i)
    (hbound : ∀ i, (∫ ω, X i ω ^ p ∂μ) ≤ M i) :
    μ.real {ω | (∑ i, t i) < ∑ i, X i ω} ≤ ∑ i, M i / t i ^ p := by
  classical
  have hsub : {ω | (∑ i, t i) < ∑ i, X i ω} ⊆ ⋃ i, {ω | t i < X i ω} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    by_contra hnone
    push_neg at hnone
    have hsum : (∑ i, X i ω) ≤ ∑ i, t i :=
      Finset.sum_le_sum (fun i _ => hnone i)
    exact not_lt_of_ge hsum hω
  calc
    μ.real {ω | (∑ i, t i) < ∑ i, X i ω} ≤
        μ.real (⋃ i, {ω | t i < X i ω}) := measureReal_mono hsub
    _ ≤ ∑ i, μ.real {ω | t i < X i ω} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, M i / t i ^ p := by
      apply Finset.sum_le_sum
      intro i _
      exact measure_gt_le_bound_div μ (X i) p (t i) (M i)
        (hX i) (hint i) (ht i) (hbound i)

/-- A small error on a good event and a global upper bound give an
actual expectation bound. The error need not be nonnegative for this
upper estimate. The bad event is explicitly measurable. -/
theorem integral_le_good_bound_add_bad_measure
    (error : Ω → ℝ) (bad : Set Ω) (a B : ℝ)
    (hbad : MeasurableSet bad) (hint : Integrable error μ) (ha : 0 ≤ a)
    (hgood : ∀ ω, ω ∉ bad → error ω ≤ a)
    (hglobal : ∀ ω, error ω ≤ B) :
    (∫ ω, error ω ∂μ) ≤ a * μ.real Set.univ + B * μ.real bad := by
  classical
  have hc : Integrable (fun _ : Ω => a) μ := integrable_const a
  have hi : Integrable (bad.indicator (fun _ : Ω => B)) μ :=
    (integrable_const B).indicator hbad
  calc
    (∫ ω, error ω ∂μ) ≤
        ∫ ω, a + bad.indicator (fun _ : Ω => B) ω ∂μ := by
      apply integral_mono_ae hint (hc.add hi)
      apply Filter.Eventually.of_forall
      intro ω
      change error ω ≤ a + bad.indicator (fun _ : Ω => B) ω
      by_cases hω : ω ∈ bad
      · simp only [Set.indicator_of_mem hω]
        linarith [hglobal ω]
      · simpa only [Set.indicator_of_not_mem hω, add_zero] using hgood ω hω
    _ = a * μ.real Set.univ + B * μ.real bad := by
      rw [integral_add hc hi, integral_const, integral_indicator_const _ hbad]
      simp only [smul_eq_mul, mul_comm]

/-- Probability-measure specialization of the good-event integral
bound: the total-mass factor is exactly one. -/
theorem integral_le_good_bound_add_bad_probability [IsProbabilityMeasure μ]
    (error : Ω → ℝ) (bad : Set Ω) (a B : ℝ)
    (hbad : MeasurableSet bad) (hint : Integrable error μ) (ha : 0 ≤ a)
    (hgood : ∀ ω, ω ∉ bad → error ω ≤ a)
    (hglobal : ∀ ω, error ω ≤ B) :
    (∫ ω, error ω ∂μ) ≤ a + B * μ.real bad := by
  simpa using integral_le_good_bound_add_bad_measure μ error bad a B
    hbad hint ha hgood hglobal

/-- A genuine upper bound on the bad-event probability can be inserted
into the actual integral estimate. -/
theorem integral_le_good_bound_add_bad_bound [IsProbabilityMeasure μ]
    (error : Ω → ℝ) (bad : Set Ω) (a B p : ℝ)
    (hbad : MeasurableSet bad) (hint : Integrable error μ)
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hgood : ∀ ω, ω ∉ bad → error ω ≤ a)
    (hglobal : ∀ ω, error ω ≤ B) (hp : μ.real bad ≤ p) :
    (∫ ω, error ω ∂μ) ≤ a + B * p := by
  exact (integral_le_good_bound_add_bad_probability μ error bad a B
    hbad hint ha hgood hglobal).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hp hB) a)

/-- Mean convergence from good-event bounds, even when the probability
space changes with the index. This is an abstract error estimate, with
all integrability and event-measurability assumptions explicit. -/
theorem tendsto_integral_zero_of_good_event_bounds
    {I : Type*} {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)]
    (ν : (i : I) → Measure (Ω' i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (error : (i : I) → Ω' i → ℝ)
    (bad : (i : I) → Set (Ω' i)) (a B : I → ℝ)
    (hbad : ∀ i, MeasurableSet (bad i))
    (hint : ∀ i, Integrable (error i) (ν i))
    (hnonneg : ∀ i ω, 0 ≤ error i ω) (ha : ∀ i, 0 ≤ a i)
    (hgood : ∀ i ω, ω ∉ bad i → error i ω ≤ a i)
    (hglobal : ∀ i ω, error i ω ≤ B i)
    (ha_limit : Filter.Tendsto a l (nhds 0))
    (hbad_limit : Filter.Tendsto (fun i => B i * (ν i).real (bad i)) l (nhds 0)) :
    Filter.Tendsto (fun i => ∫ ω, error i ω ∂ν i) l (nhds 0) := by
  apply squeeze_zero
    (fun i => integral_nonneg (hnonneg i))
    (fun i => integral_le_good_bound_add_bad_probability (ν i) (error i) (bad i)
      (a i) (B i) (hbad i) (hint i) (ha i) (hgood i) (hglobal i))
  simpa only [zero_add] using ha_limit.add hbad_limit

end ReflectedEntropy.MomentTail

#print axioms ReflectedEntropy.MomentTail.measure_gt_le_moment_div
#print axioms ReflectedEntropy.MomentTail.measure_gt_le_bound_div
#print axioms ReflectedEntropy.MomentTail.measure_gt_rpow_le_even_moment_bound
#print axioms ReflectedEntropy.MomentTail.measure_gt_rpow_le_polynomial_tail
#print axioms ReflectedEntropy.MomentTail.exists_fixed_moment_order
#print axioms ReflectedEntropy.MomentTail.measure_sum_gt_le_sum_moment_bounds
#print axioms ReflectedEntropy.MomentTail.integral_le_good_bound_add_bad_measure
#print axioms ReflectedEntropy.MomentTail.integral_le_good_bound_add_bad_probability
#print axioms ReflectedEntropy.MomentTail.integral_le_good_bound_add_bad_bound
#print axioms ReflectedEntropy.MomentTail.tendsto_integral_zero_of_good_event_bounds
