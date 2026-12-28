import RealMomentInterpolation

/-!
# Rank/Frobenius control of real moments below two

On an actual singular-value counting measure, its total mass is the expected
rank and its second moment is the expected squared Frobenius norm. Genuine
measure interpolation therefore yields the rank/Frobenius bound used by the
dual witness, including the exact affine replica exponent.

The measure and its rank and second-moment bounds are explicit inputs. This
module does not assume the desired lower moment bound or assert an RTN rank
factorization without constructing it.
-/

namespace ReflectedEntropy.RankMomentBound

open MeasureTheory
open scoped ENNReal

/-- The rank/Frobenius inequality is interpolation between the actual
zeroth and second moments, with all measure hypotheses retained. -/
theorem counting_measure_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ℝ≥0∞) (hx : AEMeasurable x μ)
    (q R M : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hmass : μ Set.univ ≤ ENNReal.ofReal R)
    (hsecond : (∫⁻ ω, (x ω) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal M) :
    (∫⁻ ω, (x ω) ^ q ∂μ) ≤ ENNReal.ofReal
      (R ^ (1 - q / 2) * M ^ (q / 2)) := by
  have hθ0 : 0 ≤ q / 2 := by linarith
  have hθ1 : q / 2 ≤ 1 := by linarith
  have H := lintegral_moment_interpolation μ x hx 0 2 (q / 2)
    le_rfl (by norm_num) hθ0 hθ1
  have hind : (1 - q / 2) * 0 + q / 2 * 2 = q := by ring
  rw [hind] at H
  simp only [ENNReal.rpow_zero, lintegral_const, one_mul] at H
  have HB := mul_le_mul'
    (ENNReal.rpow_le_rpow hmass (show 0 ≤ 1 - q / 2 by linarith))
    (ENNReal.rpow_le_rpow hsecond hθ0)
  apply (H.trans HB).trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg hR (by linarith),
    ENNReal.ofReal_rpow_of_nonneg hM hθ0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR _)]

/-- The actual expected-rank and Frobenius estimates give exactly
the component exponent F_U(q/2), for every real q in [0,2]. -/
theorem counting_measure_replica_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ℝ≥0∞) (hx : AEMeasurable x μ)
    (q χ gap internal : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (hχ : 0 < χ)
    (hmass : μ Set.univ ≤ ENNReal.ofReal (χ ^ (2 * internal)))
    (hsecond : (∫⁻ ω, (x ω) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (χ ^ (-gap))) :
    (∫⁻ ω, (x ω) ^ q ∂μ) ≤
      ENNReal.ofReal (χ ^ (-replicaCost (q / 2) gap internal)) := by
  have H := counting_measure_moment_bound μ x hx q
    (χ ^ (2 * internal)) (χ ^ (-gap)) hq0 hq2
    (Real.rpow_nonneg hχ.le _) (Real.rpow_nonneg hχ.le _) hmass hsecond
  apply H.trans_eq
  rw [← Real.rpow_mul hχ.le, ← Real.rpow_mul hχ.le, ← Real.rpow_add hχ]
  congr 2
  unfold replicaCost
  ring

end ReflectedEntropy.RankMomentBound

#print axioms ReflectedEntropy.RankMomentBound.counting_measure_moment_bound
#print axioms ReflectedEntropy.RankMomentBound.counting_measure_replica_bound
