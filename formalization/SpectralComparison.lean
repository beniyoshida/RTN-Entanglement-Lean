import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Positive spectral coefficients and square-root moments

This is a finite scalar ingredient for repairing Lemma 32 of
arXiv:2409.17218v2.  For a positive atomic measure supported in `[a,b]`,
its square-root moment is bounded by its first moment divided by
`sqrt b` and `sqrt a`, respectively.  The measure need not be normalized.

The hypotheses include a strictly positive lower spectral bound.  No
trace-norm estimate, random-matrix concentration theorem, or operator
flatness statement is asserted here.  Application to the paper requires
proving these hypotheses for its actual spectral measure.
-/

namespace ReflectedEntropy.SpectralComparison

/-- A positive spectral atom is bounded below by its first moment
divided by the square root of an upper support bound. -/
theorem first_over_sqrt_upper_le_sqrt (x b : ℝ)
    (hx : 0 ≤ x) (hb : 0 < b) (hxb : x ≤ b) :
    x / Real.sqrt b ≤ Real.sqrt x := by
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
  calc
    x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
    _ ≤ Real.sqrt x * Real.sqrt b :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxb) (Real.sqrt_nonneg x)

/-- A positive spectral atom is bounded above by its first moment
divided by the square root of a positive lower support bound. -/
theorem sqrt_le_first_over_sqrt_lower (x a : ℝ)
    (ha : 0 < a) (hax : a ≤ x) :
    Real.sqrt x ≤ x / Real.sqrt a := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr
  calc
    Real.sqrt x * Real.sqrt a ≤ Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hax) (Real.sqrt_nonneg x)
    _ = x := Real.mul_self_sqrt (le_trans (le_of_lt ha) hax)

/-- Comparison of square-root and first moments for any nonnegative
finite atomic measure with support in a strictly positive interval. -/
theorem weighted_sqrt_comparison {I : Type*}
    (s : Finset I) (c x : I → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b) :
    (∑ i ∈ s, c i * x i) / Real.sqrt b ≤ ∑ i ∈ s, c i * Real.sqrt (x i) ∧
      (∑ i ∈ s, c i * Real.sqrt (x i)) ≤
        (∑ i ∈ s, c i * x i) / Real.sqrt a := by
  constructor
  · simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left
      (first_over_sqrt_upper_le_sqrt (x i) b
        (le_trans (le_of_lt ha) (hx i hi).1) (lt_of_lt_of_le ha hab) (hx i hi).2)
      (hc i hi)
  · simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left
      (sqrt_le_first_over_sqrt_lower (x i) a ha (hx i hi).1) (hc i hi)

/-- Dividing by a positive first moment gives a dimension-independent
relative comparison. Positivity of that moment is an explicit assumption. -/
theorem weighted_sqrt_ratio_comparison {I : Type*}
    (s : Finset I) (c x : I → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b)
    (hm : 0 < ∑ i ∈ s, c i * x i) :
    1 / Real.sqrt b ≤
        (∑ i ∈ s, c i * Real.sqrt (x i)) / (∑ i ∈ s, c i * x i) ∧
      (∑ i ∈ s, c i * Real.sqrt (x i)) / (∑ i ∈ s, c i * x i) ≤
        1 / Real.sqrt a := by
  have h := weighted_sqrt_comparison s c x a b ha hab hc hx
  constructor
  · apply (le_div_iff₀ hm).mpr
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h.1
  · apply (div_le_iff₀ hm).mpr
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h.2

/-- If square roots of the atoms are within `ε` of one, the absolute
difference of the two moments is at most `ε` times the square-root moment.
The first moment cannot replace the square-root moment with this constant. -/
theorem weighted_sqrt_relative_error {I : Type*}
    (s : Finset I) (c x : I → ℝ) (ε : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx0 : ∀ i ∈ s, 0 ≤ x i)
    (hx : ∀ i ∈ s, 1 - ε ≤ Real.sqrt (x i) ∧ Real.sqrt (x i) ≤ 1 + ε) :
    |(∑ i ∈ s, c i * Real.sqrt (x i)) - (∑ i ∈ s, c i * x i)| ≤
      ε * (∑ i ∈ s, c i * Real.sqrt (x i)) := by
  have hlo : (1 - ε) * (∑ i ∈ s, c i * Real.sqrt (x i)) ≤
      ∑ i ∈ s, c i * x i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hs : (1 - ε) * Real.sqrt (x i) ≤ x i := by
      have h := mul_le_mul_of_nonneg_right (hx i hi).1 (Real.sqrt_nonneg (x i))
      simpa only [Real.mul_self_sqrt (hx0 i hi)] using h
    simpa only [mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hs (hc i hi)
  have hhi : (∑ i ∈ s, c i * x i) ≤
      (1 + ε) * (∑ i ∈ s, c i * Real.sqrt (x i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hs : x i ≤ (1 + ε) * Real.sqrt (x i) := by
      have h := mul_le_mul_of_nonneg_right (hx i hi).2 (Real.sqrt_nonneg (x i))
      simpa only [Real.mul_self_sqrt (hx0 i hi)] using h
    simpa only [mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hs (hc i hi)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Products of atoms in `[a,b]` lie in `[a^q,b^q]`, where `q` is the
number of factors.  This includes the empty product. -/
theorem product_support_bounds {J : Type*}
    (t : Finset J) (x : J → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hx : ∀ j ∈ t, a ≤ x j ∧ x j ≤ b) :
    a ^ t.card ≤ ∏ j ∈ t, x j ∧ (∏ j ∈ t, x j) ≤ b ^ t.card := by
  constructor
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => ha) (fun j hj => (hx j hj).1)
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun j hj => le_trans ha (hx j hj).1) (fun j hj => (hx j hj).2)

/-- The moment comparison applies to products of uniformly bounded
positive eigenvalues, with the number of factors explicit. -/
theorem weighted_sqrt_product_comparison {I J : Type*}
    (s : Finset I) (t : Finset J) (c : I → ℝ) (x : I → J → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, ∀ j ∈ t, a ≤ x i j ∧ x i j ≤ b) :
    (∑ i ∈ s, c i * ∏ j ∈ t, x i j) / Real.sqrt (b ^ t.card) ≤
        ∑ i ∈ s, c i * Real.sqrt (∏ j ∈ t, x i j) ∧
      (∑ i ∈ s, c i * Real.sqrt (∏ j ∈ t, x i j)) ≤
        (∑ i ∈ s, c i * ∏ j ∈ t, x i j) / Real.sqrt (a ^ t.card) := by
  apply weighted_sqrt_comparison s c (fun i => ∏ j ∈ t, x i j)
    (a ^ t.card) (b ^ t.card) (pow_pos ha _)
  · exact pow_le_pow_left₀ (le_of_lt ha) hab _
  · exact hc
  · intro i hi
    exact product_support_bounds t (x i) a b (le_of_lt ha) (hx i hi)

/-- A specialization for `q` eigenvalues each in `[1-ε,1+ε]`, with
`0 ≤ ε < 1`. It assumes relative spectral flatness and does not establish it. -/
theorem relatively_flat_weighted_sqrt_comparison {I J : Type*}
    (s : Finset I) (t : Finset J) (c : I → ℝ) (x : I → J → ℝ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, ∀ j ∈ t, 1 - ε ≤ x i j ∧ x i j ≤ 1 + ε) :
    (∑ i ∈ s, c i * ∏ j ∈ t, x i j) / Real.sqrt ((1 + ε) ^ t.card) ≤
        ∑ i ∈ s, c i * Real.sqrt (∏ j ∈ t, x i j) ∧
      (∑ i ∈ s, c i * Real.sqrt (∏ j ∈ t, x i j)) ≤
        (∑ i ∈ s, c i * ∏ j ∈ t, x i j) / Real.sqrt ((1 - ε) ^ t.card) := by
  exact weighted_sqrt_product_comparison s t c x (1 - ε) (1 + ε)
    (sub_pos.mpr hε1)
    (le_trans (sub_le_self 1 hε0) (le_add_of_nonneg_right hε0)) hc hx

end ReflectedEntropy.SpectralComparison

#print axioms ReflectedEntropy.SpectralComparison.first_over_sqrt_upper_le_sqrt
#print axioms ReflectedEntropy.SpectralComparison.sqrt_le_first_over_sqrt_lower
#print axioms ReflectedEntropy.SpectralComparison.weighted_sqrt_comparison
#print axioms ReflectedEntropy.SpectralComparison.weighted_sqrt_ratio_comparison
#print axioms ReflectedEntropy.SpectralComparison.weighted_sqrt_relative_error
#print axioms ReflectedEntropy.SpectralComparison.product_support_bounds
#print axioms ReflectedEntropy.SpectralComparison.weighted_sqrt_product_comparison
#print axioms ReflectedEntropy.SpectralComparison.relatively_flat_weighted_sqrt_comparison
