import GramTraceDistance
import VonNeumannMatrix
import PhysicalNormalization

/-! # Entropy continuity with genuine null exceptional sets

The comparison coefficient matrices need be nonzero only almost surely.
Trace-distance and entropy event inclusions hold outside those null sets;
no sample modification and no everywhere nonvanishing premise is needed.
The mean transfer uses actual finite-dimensional entropy bounds, including
the zero-matrix convention on exceptional samples.
-/
namespace ReflectedEntropy.AlmostSureEntropyTransfer
noncomputable section
open Matrix MeasureTheory Filter ReflectedState SchattenInequalities EntropyContinuity
  GramTraceDistance DensityEntropy VonNeumannMatrix
open scoped BigOperators Topology ComplexOrder
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I : Type*} {Ω : I → Type*} {A B : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)]
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (C D : (i : I) → Ω i → Matrix (A i) (B i) ℂ)

theorem marginal_traceNorm_probability_zero (δ : ℝ) (hδ : 0 < δ)
    (hC : ∀ i, ∀ᵐ x ∂μ i, C i x ≠ 0) (hD : ∀ i, ∀ᵐ x ∂μ i, D i x ≠ 0)
    (hrelative : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real
      {x | ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)}) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x |
      δ < hermitianTraceNorm (marginal (C i x) - marginal (D i x))}) l (𝓝 0) := by
  have hbound : ∀ i, (μ i).real {x |
      δ < hermitianTraceNorm (marginal (C i x) - marginal (D i x))} ≤
      (μ i).real {x | δ / 4 < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)} := by
    intro i
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hC i, hD i] with x hxC hxD
    intro hx
    have H := marginal_traceNorm_sub_le_relative (C i x) (D i x) hxC hxD
    change δ < _ at hx
    change δ / 4 < _
    rw [mul_div_assoc] at H
    linarith
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound (hrelative (δ / 4) (by positivity))

omit [∀ i, Fintype (B i)] in
/-- Genuine density-matrix entropy continuity only needs trace one almost
everywhere. Positive semidefiniteness remains an actual matrix property. -/
theorem density_entropy_probability_zero [∀ i, Nonempty (A i)]
    (R S : (i : I) → Ω i → Matrix (A i) (A i) ℂ)
    (χ : I → ℝ) (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hR : ∀ i x, (R i x).PosSemidef) (hS : ∀ i x, (S i x).PosSemidef)
    (htR : ∀ i, ∀ᵐ x ∂μ i, Matrix.trace (R i x) = 1)
    (htS : ∀ i, ∀ᵐ x ∂μ i, Matrix.trace (S i x) = 1)
    (hχ : Tendsto χ l atTop) (hdim : ∀ i, (Fintype.card (A i) : ℝ) ≤ χ i ^ c)
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => (μ i).real {x | δ < hermitianTraceNorm (R i x - S i x)}) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x | ε <
      |(vonNeumannEntropy (R i x) - vonNeumannEntropy (S i x)) / Real.log (χ i)|}) l (𝓝 0) := by
  let K : ℝ := 3 * (c + 4)
  have hK : 0 < K := by dsimp [K]; linarith
  let q : ℝ := ε / K
  have hq : 0 < q := div_pos hε hK
  let δ : ℝ := min 1 (q ^ 2)
  have hδ : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos hq)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδsq : δ ≤ q ^ 2 := min_le_right _ _
  have hlarge : ∀ᶠ i in l, Real.exp 1 ≤ χ i := hχ.eventually (eventually_ge_atTop _)
  have hbound : ∀ᶠ i in l,
      (μ i).real {x | ε < |(vonNeumannEntropy (R i x) - vonNeumannEntropy (S i x)) / Real.log (χ i)|} ≤
      (μ i).real {x | δ < hermitianTraceNorm (R i x - S i x)} := by
    filter_upwards [hlarge] with i hi
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [htR i, htS i] with x hxR hxS
    intro hx
    by_contra hn
    have hnear : hermitianTraceNorm (R i x - S i x) ≤ δ := le_of_not_gt hn
    have hs := entropy_continuity_scaled (hR i x) (hS i x) hxR hxS
      (hnear.trans hδone) (χ i) c hi (hdim i)
    have hsqrt : Real.sqrt (hermitianTraceNorm (R i x - S i x)) ≤ q := by
      calc
        _ ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt (hnear.trans hδsq)
        _ = q := Real.sqrt_sq hq.le
    have hm := mul_le_mul_of_nonneg_left hsqrt hK.le
    have heq : K * q = ε := mul_div_cancel₀ ε hK.ne'
    rw [heq] at hm
    exact (not_lt_of_ge (hs.trans hm)) hx
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound (hdist δ hδ)

theorem marginal_entropy_probability_zero [∀ i, Nonempty (A i)]
    (χ : I → ℝ) (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hC : ∀ i, ∀ᵐ x ∂μ i, C i x ≠ 0) (hD : ∀ i, ∀ᵐ x ∂μ i, D i x ≠ 0)
    (hχ : Tendsto χ l atTop) (hdim : ∀ i, (Fintype.card (A i) : ℝ) ≤ χ i ^ c)
    (hrelative : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real
      {x | ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)}) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x | ε <
      |(vonNeumannEntropy (marginal (C i x)) - vonNeumannEntropy (marginal (D i x))) /
        Real.log (χ i)|}) l (𝓝 0) := by
  apply density_entropy_probability_zero μ l (fun i x => marginal (C i x))
    (fun i x => marginal (D i x)) χ c ε hc hε
    (fun i x => marginal_posSemidef (C i x)) (fun i x => marginal_posSemidef (D i x))
  · intro i
    filter_upwards [hC i] with x hx
    exact marginal_trace_one (C i x) hx
  · intro i
    filter_upwards [hD i] with x hx
    exact marginal_trace_one (D i x) hx
  · exact hχ
  · exact hdim
  · exact fun δ hδ => marginal_traceNorm_probability_zero μ l C D δ hδ hC hD hrelative

/-- Mean transfer uses genuine measurable entropy and the actual dimension
bound; zero samples satisfy the same bound by the zero-entropy convention. -/
theorem marginal_entropy_mean_absolute_error [∀ i, Nonempty (A i)]
    (χ : I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hmeasC : ∀ i, Measurable (C i)) (hmeasD : ∀ i, Measurable (D i))
    (hC : ∀ i, ∀ᵐ x ∂μ i, C i x ≠ 0) (hD : ∀ i, ∀ᵐ x ∂μ i, D i x ≠ 0)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hdim : ∀ i, (Fintype.card (A i) : ℝ) ≤ χ i ^ c)
    (hrelative : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real
      {x | ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)}) l (𝓝 0)) :
    Tendsto (fun i => ∫ x,
      |(vonNeumannEntropy (marginal (C i x)) - vonNeumannEntropy (marginal (D i x))) /
        Real.log (χ i)| ∂μ i) l (𝓝 0) := by
  let Y := fun i x => (DensityEntropy.vonNeumann (C i x) - DensityEntropy.vonNeumann (D i x)) / Real.log (χ i)
  have hbound (M : (i : I) → Ω i → Matrix (A i) (B i) ℂ) (i : I) (x : Ω i) :
      |DensityEntropy.vonNeumann (M i x) / Real.log (χ i)| ≤ c := by
    by_cases hz : M i x = 0
    · simpa only [hz, vonNeumann_zero, zero_div, abs_zero] using hc
    · exact marginal_vonNeumann_coefficient_bound (M i x) hz (χ i) c (hχone i) (hdim i)
  have HY : ∀ i, Measurable (Y i) := fun i =>
    (((measurable_vonNeumann (A := A i) (B := B i)).comp (hmeasC i)).sub
      ((measurable_vonNeumann (A := A i) (B := B i)).comp (hmeasD i))).div_const _
  have Hbound : ∀ i x, |Y i x| ≤ 2 * c := by
    intro i x
    dsimp only [Y]
    rw [sub_div]
    exact (abs_sub _ _).trans (by linarith [hbound C i x, hbound D i x])
  have Hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x | ε < |Y i x - 0|}) l (𝓝 0) := by
    intro ε hε
    have H := marginal_entropy_probability_zero μ l C D χ c ε hc hε hC hD hχ hdim hrelative
    simpa only [Y, sub_zero, vonNeumannEntropy_marginal, DensityEntropy.vonNeumann] using H
  have H := PhysicalNormalization.bounded_probability_limit_tendsto_mean_absolute_error μ l Y 0 (2 * c) HY Hbound Hprob
  simpa only [Y, sub_zero, vonNeumannEntropy_marginal, DensityEntropy.vonNeumann] using H

#print axioms marginal_traceNorm_probability_zero
#print axioms density_entropy_probability_zero
#print axioms marginal_entropy_probability_zero
#print axioms marginal_entropy_mean_absolute_error
end
end ReflectedEntropy.AlmostSureEntropyTransfer
