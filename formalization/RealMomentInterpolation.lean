import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities
import RealIndexEnvelope

/-!
# Real-index interpolation before geometric minimization

This module verifies the Hölder step in the October 2026 continuation note.
The input is an actual finite nonnegative weighted counting measure, not a
choice of analytic interpolation of integer data. The component exponent
`replicaCost` is interpolated before taking a minimum over components.

Both finite weighted sums and arbitrary nonnegative measure integrals are
covered. The tensor-network integer endpoint estimates and construction and
measurability of its ensemble singular-value measure are separate results.
-/

namespace ReflectedEntropy

open scoped BigOperators ENNReal
noncomputable section

/-- Finite-measure Hölder log-convexity, including both endpoints. -/
theorem finite_holder_interpolation {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (∑ i ∈ s, (f i) ^ (1 - θ) * (g i) ^ θ) ≤
      (∑ i ∈ s, f i) ^ (1 - θ) * (∑ i ∈ s, g i) ^ θ := by
  by_cases hz : θ = 0
  · simp [hz]
  by_cases ho : θ = 1
  · simp [ho]
  have ht : 0 < θ := lt_of_le_of_ne hθ₀ (Ne.symm hz)
  have ht' : θ < 1 := lt_of_le_of_ne hθ₁ ho
  have hm : 1 - θ ≠ 0 := ne_of_gt (sub_pos.mpr ht')
  have hc : (1 - θ)⁻¹.HolderConjugate θ⁻¹ :=
    Real.HolderConjugate.one_sub_inv_inv ht ht'
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun i => (f i) ^ (1 - θ)) (g := fun i => (g i) ^ θ) hc
    (fun i hi => Real.rpow_nonneg (hf i hi) _)
    (fun i hi => Real.rpow_nonneg (hg i hi) _)
  simp only [one_div, inv_inv] at H
  have Hf : (∑ i ∈ s, ((f i) ^ (1 - θ)) ^ (1 - θ)⁻¹) = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hf i hi), mul_inv_cancel₀ hm, Real.rpow_one]
  have Hg : (∑ i ∈ s, ((g i) ^ θ) ^ θ⁻¹) = ∑ i ∈ s, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hg i hi), mul_inv_cancel₀ hz, Real.rpow_one]
  simpa only [Hf, Hg] using H

/-- Real moments of a nonnegative weighted finite counting measure. -/
def weightedRealMoment {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (x i) ^ p

theorem weightedRealMoment_nonneg {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (p : ℝ) : 0 ≤ weightedRealMoment s w x p := by
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi) _))

/-- Hölder gives the actual moment between two exponents, with zero singular
values and zero weights allowed. -/
theorem weighted_moment_interpolation {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    weightedRealMoment s w x ((1 - θ) * a + θ * b) ≤
      (weightedRealMoment s w x a) ^ (1 - θ) *
        (weightedRealMoment s w x b) ^ θ := by
  have H := finite_holder_interpolation s
    (fun i => w i * (x i) ^ a) (fun i => w i * (x i) ^ b)
    (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi) _))
    (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi) _))
    θ hθ₀ hθ₁
  change _ ≤ (weightedRealMoment s w x a) ^ (1 - θ) *
    (weightedRealMoment s w x b) ^ θ at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.mul_rpow (hw i hi) (Real.rpow_nonneg (hx i hi) _),
    Real.mul_rpow (hw i hi) (Real.rpow_nonneg (hx i hi) _)]
  rw [← Real.rpow_mul (hx i hi), ← Real.rpow_mul (hx i hi)]
  rw [show (1 - θ) * a + θ * b = a * (1 - θ) + b * θ by ring]
  rw [Real.rpow_add_of_nonneg (hx i hi)
    (mul_nonneg ha (sub_nonneg.mpr hθ₁)) (mul_nonneg hb hθ₀)]
  have hweight : (w i) ^ (1 - θ) * (w i) ^ θ = w i := by
    rw [← Real.rpow_add_of_nonneg (hw i hi) (sub_nonneg.mpr hθ₁) hθ₀]
    simp
  calc
    w i * ((x i) ^ (a * (1 - θ)) * (x i) ^ (b * θ)) =
        ((w i) ^ (1 - θ) * (w i) ^ θ) *
          ((x i) ^ (a * (1 - θ)) * (x i) ^ (b * θ)) := by rw [hweight]
    _ = _ := by ring

/-- The geometric cost of one fixed outer region is affine in the index. -/
theorem replicaCost_affine_interpolation (a b θ outerGap internal : ℝ) :
    (1 - θ) * replicaCost a outerGap internal +
      θ * replicaCost b outerGap internal =
        replicaCost ((1 - θ) * a + θ * b) outerGap internal := by
  unfold replicaCost
  ring

/-- Hölder interpolation of adjacent even singular-value moments gives the
real-index power bound for one fixed component. Integer Wick estimates are
inputs at the endpoints, while the real moment inequality is proved here. -/
theorem adjacent_component_moment_bound {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ℓ n χ C₀ C₁ outerGap internal : ℝ)
    (hℓ : 0 ≤ ℓ) (hn₀ : ℓ ≤ n) (hn₁ : n ≤ ℓ + 1)
    (hχ : 0 < χ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : weightedRealMoment s w x (2 * ℓ) ≤
      C₀ * χ ^ (-replicaCost ℓ outerGap internal))
    (h₁ : weightedRealMoment s w x (2 * (ℓ + 1)) ≤
      C₁ * χ ^ (-replicaCost (ℓ + 1) outerGap internal)) :
    weightedRealMoment s w x (2 * n) ≤
      C₀ ^ (ℓ + 1 - n) * C₁ ^ (n - ℓ) *
        χ ^ (-replicaCost n outerGap internal) := by
  have ht₀ : 0 ≤ n - ℓ := sub_nonneg.mpr hn₀
  have ht₁ : n - ℓ ≤ 1 := by linarith
  have hm₀ := weightedRealMoment_nonneg s w x hw hx (2 * ℓ)
  have hm₁ := weightedRealMoment_nonneg s w x hw hx (2 * (ℓ + 1))
  have H := weighted_moment_interpolation s w x hw hx
    (2 * ℓ) (2 * (ℓ + 1)) (n - ℓ) (by linarith) (by linarith) ht₀ ht₁
  have hindex : (1 - (n - ℓ)) * (2 * ℓ) + (n - ℓ) * (2 * (ℓ + 1)) = 2 * n := by ring
  rw [hindex] at H
  have Hend :
      (weightedRealMoment s w x (2 * ℓ)) ^ (1 - (n - ℓ)) *
        (weightedRealMoment s w x (2 * (ℓ + 1))) ^ (n - ℓ) ≤
      (C₀ * χ ^ (-replicaCost ℓ outerGap internal)) ^ (1 - (n - ℓ)) *
        (C₁ * χ ^ (-replicaCost (ℓ + 1) outerGap internal)) ^ (n - ℓ) :=
    mul_le_mul
      (Real.rpow_le_rpow hm₀ h₀ (by linarith))
      (Real.rpow_le_rpow hm₁ h₁ ht₀)
      (Real.rpow_nonneg hm₁ _) (Real.rpow_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hχ.le _)) _)
  apply (le_trans H Hend).trans_eq
  rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hχ.le _),
    Real.mul_rpow hC₁ (Real.rpow_nonneg hχ.le _)]
  rw [← Real.rpow_mul hχ.le, ← Real.rpow_mul hχ.le]
  have hexp : (-replicaCost ℓ outerGap internal) * (1 - (n - ℓ)) +
      (-replicaCost (ℓ + 1) outerGap internal) * (n - ℓ) =
        -replicaCost n outerGap internal := by
    unfold replicaCost
    ring
  calc
    _ = C₀ ^ (1 - (n - ℓ)) * C₁ ^ (n - ℓ) *
        (χ ^ ((-replicaCost ℓ outerGap internal) * (1 - (n - ℓ))) *
          χ ^ ((-replicaCost (ℓ + 1) outerGap internal) * (n - ℓ))) := by ring
    _ = _ := by rw [← Real.rpow_add hχ, hexp, show 1 - (n - ℓ) = ℓ + 1 - n by ring]

#print axioms finite_holder_interpolation
#print axioms weightedRealMoment_nonneg
#print axioms weighted_moment_interpolation
#print axioms replicaCost_affine_interpolation
#print axioms adjacent_component_moment_bound

/-- The same interpolation for a genuine measure, hence also for the ensemble
singular-value counting measure. Extended nonnegative integrals avoid hidden
integrability assumptions and allow infinite endpoint moments. -/
theorem lintegral_moment_interpolation {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (x : Ω → ℝ≥0∞)
    (hx : AEMeasurable x μ)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (∫⁻ ω, (x ω) ^ ((1 - θ) * a + θ * b) ∂μ) ≤
      (∫⁻ ω, (x ω) ^ a ∂μ) ^ (1 - θ) *
        (∫⁻ ω, (x ω) ^ b ∂μ) ^ θ := by
  by_cases hz : θ = 0
  · simp [hz]
  by_cases ho : θ = 1
  · simp [ho]
  have ht : 0 < θ := lt_of_le_of_ne hθ₀ (Ne.symm hz)
  have ht' : θ < 1 := lt_of_le_of_ne hθ₁ ho
  have hm : 1 - θ ≠ 0 := ne_of_gt (sub_pos.mpr ht')
  have hc : (1 - θ)⁻¹.HolderConjugate θ⁻¹ :=
    Real.HolderConjugate.one_sub_inv_inv ht ht'
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (f := fun ω => ((x ω) ^ a) ^ (1 - θ))
    (g := fun ω => ((x ω) ^ b) ^ θ)
    ((hx.pow_const a).pow_const (1 - θ)) ((hx.pow_const b).pow_const θ)
  simp only [one_div, inv_inv, Pi.mul_apply] at H
  simp only [ENNReal.rpow_rpow_inv hm, ENNReal.rpow_rpow_inv hz] at H
  simp_rw [← ENNReal.rpow_mul] at H
  convert H using 1
  apply MeasureTheory.lintegral_congr
  intro ω
  rw [show (1 - θ) * a + θ * b = a * (1 - θ) + b * θ by ring]
  exact ENNReal.rpow_add_of_nonneg _ _
    (mul_nonneg ha (sub_nonneg.mpr hθ₁)) (mul_nonneg hb hθ₀)

#print axioms lintegral_moment_interpolation

/-- Exact interpolation of the component constants and affine exponent. -/
theorem adjacent_component_power_identity
    (ℓ n χ C₀ C₁ outerGap internal : ℝ)
    (hχ : 0 < χ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    (C₀ * χ ^ (-replicaCost ℓ outerGap internal)) ^ (1 - (n - ℓ)) *
      (C₁ * χ ^ (-replicaCost (ℓ + 1) outerGap internal)) ^ (n - ℓ) =
      C₀ ^ (ℓ + 1 - n) * C₁ ^ (n - ℓ) * χ ^ (-replicaCost n outerGap internal) := by
  rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hχ.le _),
    Real.mul_rpow hC₁ (Real.rpow_nonneg hχ.le _)]
  rw [← Real.rpow_mul hχ.le, ← Real.rpow_mul hχ.le]
  have hexp : (-replicaCost ℓ outerGap internal) * (1 - (n - ℓ)) +
      (-replicaCost (ℓ + 1) outerGap internal) * (n - ℓ) =
        -replicaCost n outerGap internal := by unfold replicaCost; ring
  calc
    _ = C₀ ^ (1 - (n - ℓ)) * C₁ ^ (n - ℓ) *
        (χ ^ ((-replicaCost ℓ outerGap internal) * (1 - (n - ℓ))) *
          χ ^ ((-replicaCost (ℓ + 1) outerGap internal) * (n - ℓ))) := by ring
    _ = _ := by rw [← Real.rpow_add hχ, hexp, show 1 - (n - ℓ) = ℓ + 1 - n by ring]

/-- Adjacent integer endpoint estimates imply the real-index component bound
for the actual ensemble counting measure. The measure need not be finite or
discrete; the finite endpoint bounds in the hypotheses suffice. -/
theorem lintegral_adjacent_component_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (x : Ω → ℝ≥0∞) (hx : AEMeasurable x μ)
    (ℓ n χ C₀ C₁ outerGap internal : ℝ)
    (hℓ : 0 ≤ ℓ) (hn₀ : ℓ ≤ n) (hn₁ : n ≤ ℓ + 1)
    (hχ : 0 < χ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : (∫⁻ ω, (x ω) ^ (2 * ℓ) ∂μ) ≤
      ENNReal.ofReal (C₀ * χ ^ (-replicaCost ℓ outerGap internal)))
    (h₁ : (∫⁻ ω, (x ω) ^ (2 * (ℓ + 1)) ∂μ) ≤
      ENNReal.ofReal (C₁ * χ ^ (-replicaCost (ℓ + 1) outerGap internal))) :
    (∫⁻ ω, (x ω) ^ (2 * n) ∂μ) ≤
      ENNReal.ofReal (C₀ ^ (ℓ + 1 - n) * C₁ ^ (n - ℓ) *
        χ ^ (-replicaCost n outerGap internal)) := by
  have ht₀ : 0 ≤ n - ℓ := sub_nonneg.mpr hn₀
  have ht₁ : n - ℓ ≤ 1 := by linarith
  have H := lintegral_moment_interpolation μ x hx
    (2 * ℓ) (2 * (ℓ + 1)) (n - ℓ) (by linarith) (by linarith) ht₀ ht₁
  have hindex : (1 - (n - ℓ)) * (2 * ℓ) + (n - ℓ) * (2 * (ℓ + 1)) = 2 * n := by ring
  rw [hindex] at H
  have Hend := mul_le_mul'
    (ENNReal.rpow_le_rpow h₀ (show 0 ≤ 1 - (n - ℓ) by linarith))
    (ENNReal.rpow_le_rpow h₁ ht₀)
  apply (H.trans Hend).trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hχ.le _)) (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg hχ.le _)) ht₀,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hχ.le _)) _),
    adjacent_component_power_identity ℓ n χ C₀ C₁ outerGap internal hχ hC₀ hC₁]

#print axioms adjacent_component_power_identity
#print axioms lintegral_adjacent_component_bound

end
end ReflectedEntropy
