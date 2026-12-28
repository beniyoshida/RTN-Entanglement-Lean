import SpectralComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Deterministic normalized-replica comparison

This checks the finite scalar comparison in the repair note. The positive
atomic expansion and support-flatness hypotheses are explicit: this file
does not assert Gaussian concentration or the RTN entropy theorem.
-/

namespace ReflectedEntropy.NormalizedReplica

open ReflectedEntropy.SpectralComparison

/-- The square root of an even power on the nonnegative real axis. -/
theorem sqrt_even_power (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ (2 * n)) = a ^ n := by
  rw [mul_comm 2 n, pow_mul]
  exact Real.sqrt_sq (pow_nonneg ha n)

/-- A normalized density matrix's rescaled second trace moment has no
linear error when all its rescaled eigenvalues are within δ of one. -/
theorem normalized_second_moment_bounds {I : Type*}
    (s : Finset I) (x : I → ℝ) (δ : ℝ)
    (hs : 0 < (s.card : ℝ))
    (hmean : ∑ i ∈ s, x i = s.card)
    (hx : ∀ i ∈ s, |x i - 1| ≤ δ) :
    1 ≤ (∑ i ∈ s, x i ^ 2) / s.card ∧
      (∑ i ∈ s, x i ^ 2) / s.card ≤ 1 + δ ^ 2 := by
  have hid : (∑ i ∈ s, x i ^ 2) =
      s.card + ∑ i ∈ s, (x i - 1) ^ 2 := by
    have hpoly : (∑ i ∈ s, (x i - 1) ^ 2) =
        (∑ i ∈ s, x i ^ 2) - 2 * (∑ i ∈ s, x i) + s.card := by
      simp_rw [sub_sq]
      simp only [one_pow, mul_one, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hmean] at hpoly
    linarith
  have hlo : 0 ≤ ∑ i ∈ s, (x i - 1) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (x i - 1))
  have hhi : (∑ i ∈ s, (x i - 1) ^ 2) ≤ s.card * δ ^ 2 := by
    calc
      (∑ i ∈ s, (x i - 1) ^ 2) ≤ ∑ _ ∈ s, δ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := abs_le.mp (hx i hi)
        nlinarith
      _ = s.card * δ ^ 2 := by simp [nsmul_eq_mul]
  constructor
  · apply (le_div_iff₀ hs).mpr
    rw [hid]
    linarith
  · apply (div_le_iff₀ hs).mpr
    rw [hid]
    nlinarith

/-- Positive atomic moments, with their exact normalization retained,
satisfy the relative bounds in the mathematical replacement for Lemma 32. -/
theorem normalized_replica_ratio_bounds {I : Type*}
    (s : Finset I) (c z : I → ℝ) (δ r T : ℝ) (n : ℕ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hr : 0 < r)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hz : ∀ i ∈ s, (1 - δ) ^ (2 * n) ≤ z i ∧
      z i ≤ (1 + δ) ^ (2 * n))
    (hfirst : 0 < ∑ i ∈ s, c i * z i)
    (hTlo : 1 ≤ T) (hThi : T ≤ 1 + δ ^ 2) :
    ((1 + δ) ^ n)⁻¹ ≤
        ((∑ i ∈ s, c i * Real.sqrt (z i)) / r ^ n) /
          ((∑ i ∈ s, c i * z i) / (r ^ n * T ^ n)) ∧
      ((∑ i ∈ s, c i * Real.sqrt (z i)) / r ^ n) /
          ((∑ i ∈ s, c i * z i) / (r ^ n * T ^ n)) ≤
        ((1 - δ) ^ n)⁻¹ * (1 + δ ^ 2) ^ n := by
  have ha : 0 < 1 - δ := sub_pos.mpr hδ1
  have hb : 0 < 1 + δ := by linarith
  have hab : (1 - δ) ^ (2 * n) ≤ (1 + δ) ^ (2 * n) :=
    pow_le_pow_left₀ (le_of_lt ha) (by linarith) _
  have hcmp := weighted_sqrt_ratio_comparison s c z
    ((1 - δ) ^ (2 * n)) ((1 + δ) ^ (2 * n))
    (pow_pos ha _) hab hc hz hfirst
  rw [sqrt_even_power _ (le_of_lt hb), sqrt_even_power _ (le_of_lt ha)] at hcmp
  simp only [one_div] at hcmp
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hTlo
  have hTnlo : 1 ≤ T ^ n := one_le_pow₀ hTlo
  have hTnhi : T ^ n ≤ (1 + δ ^ 2) ^ n :=
    pow_le_pow_left₀ (le_of_lt hTpos) hThi _
  have hrn : r ^ n ≠ 0 := ne_of_gt (pow_pos hr _)
  have hTn : T ^ n ≠ 0 := ne_of_gt (pow_pos hTpos _)
  have hidentity :
      ((∑ i ∈ s, c i * Real.sqrt (z i)) / r ^ n) /
          ((∑ i ∈ s, c i * z i) / (r ^ n * T ^ n)) =
        ((∑ i ∈ s, c i * Real.sqrt (z i)) /
          (∑ i ∈ s, c i * z i)) * T ^ n := by
    field_simp
    ring
  rw [hidentity]
  have hratio0 : 0 ≤ (∑ i ∈ s, c i * Real.sqrt (z i)) /
      (∑ i ∈ s, c i * z i) :=
    le_trans (by positivity : 0 ≤ ((1 + δ) ^ n)⁻¹) hcmp.1
  constructor
  · exact le_trans hcmp.1 (le_mul_of_one_le_right hratio0 hTnlo)
  · exact mul_le_mul hcmp.2 hTnhi (le_of_lt (pow_pos hTpos _))
      (by positivity)

end ReflectedEntropy.NormalizedReplica

#print axioms ReflectedEntropy.NormalizedReplica.sqrt_even_power
#print axioms ReflectedEntropy.NormalizedReplica.normalized_second_moment_bounds
#print axioms ReflectedEntropy.NormalizedReplica.normalized_replica_ratio_bounds
