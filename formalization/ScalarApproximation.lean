import RandomApproximation

/-! # Scalar norm exponent transfer with almost-sure comparison positivity -/
namespace ReflectedEntropy.ScalarApproximation
noncomputable section
open MeasureTheory Filter
open scoped Topology

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]

theorem power_approximation_logarithmic_exponent
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ) (X Y : (i : I) → Ω i → ℝ)
    (hX : ∀ i ω, 0 ≤ X i ω) (hY : ∀ i ω, 0 ≤ Y i ω)
    (hYpos : ∀ᶠ i in l, ∀ᵐ ω ∂ν i, 0 < Y i ω)
    (F β ε : ℝ) (hβ : F < β) (hε : 0 < ε)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hraw : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real
      {ω | δ < |-Real.log (Y i ω) / Real.log (χ i) - F|}) l (𝓝 0))
    (htight : RandomApproximation.PowerTight ν l χ (fun i ω => |X i ω - Y i ω|) β) :
    Tendsto (fun i => (ν i).real {ω |
      ε < |-Real.log (X i ω) / Real.log (χ i) - F|}) l (𝓝 0) := by
  classical
  let Y' : (i : I) → Ω i → ℝ := fun i ω => if Y i ω = 0 then 1 else Y i ω
  have hY' : ∀ i ω, 0 < ‖Y' i ω‖ := by
    intro i ω
    by_cases hz : Y i ω = 0
    · simp [Y', hz]
    · have hp : 0 < Y i ω := lt_of_le_of_ne (hY i ω) (Ne.symm hz)
      simpa only [Y', if_neg hz, Real.norm_of_nonneg hp.le] using hp
  have heq : ∀ᶠ i in l, Y' i =ᵐ[ν i] Y i := by
    filter_upwards [hYpos] with i hi
    filter_upwards [hi] with ω hω
    exact if_neg hω.ne'
  have hraw' : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real
      {ω | δ < |-Real.log ‖Y' i ω‖ / Real.log (χ i) - F|}) l (𝓝 0) := by
    intro δ hδ
    have H : (fun i => (ν i).real {ω | δ < |-Real.log ‖Y' i ω‖ / Real.log (χ i) - F|}) =ᶠ[l]
        (fun i => (ν i).real {ω | δ < |-Real.log (Y i ω) / Real.log (χ i) - F|}) := by
      filter_upwards [heq] with i hi
      apply measureReal_congr
      filter_upwards [hi] with ω hω
      change (δ < |-Real.log ‖Y' i ω‖ / Real.log (χ i) - F|) =
        (δ < |-Real.log (Y i ω) / Real.log (χ i) - F|)
      rw [hω, Real.norm_of_nonneg (hY i ω)]
    exact (Filter.tendsto_congr' H).mpr (hraw δ hδ)
  have htight' : RandomApproximation.PowerTight ν l χ (fun i ω => ‖X i ω - Y' i ω‖) β := by
    intro δ hδ
    obtain ⟨C, hC, HC⟩ := htight δ hδ
    refine ⟨C, hC, ?_⟩
    filter_upwards [HC, heq] with i hi heqi
    have H : (ν i).real {ω | C * χ i ^ (-β) < ‖X i ω - Y' i ω‖} =
        (ν i).real {ω | C * χ i ^ (-β) < |X i ω - Y i ω|} := by
      apply measureReal_congr
      filter_upwards [heqi] with ω hω
      change (C * χ i ^ (-β) < ‖X i ω - Y' i ω‖) =
        (C * χ i ^ (-β) < |X i ω - Y i ω|)
      rw [hω, Real.norm_eq_abs]
    rwa [H]
  have H := RandomApproximation.power_approximation_exponent_tendsto_probability_zero
    ν l χ X Y' F β ε hβ hε hY' hχone hχ hraw' htight'
  convert H using 1
  funext i
  congr 1
  ext ω
  change (ε < |-Real.log (X i ω) / Real.log (χ i) - F|) ↔
    (ε < |-Real.log ‖X i ω‖ / Real.log (χ i) - F|)
  rw [Real.norm_of_nonneg (hX i ω)]

#print axioms power_approximation_logarithmic_exponent
end
end ReflectedEntropy.ScalarApproximation
