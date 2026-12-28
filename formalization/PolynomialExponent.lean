import MomentTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Typical logarithmic exponents from real moments and small-ball bounds

The moments and event measures below are actual integrals and measures.
Markov's inequality is proved for arbitrary positive real moment order.
The lower tail assumes an explicit dimension-free small-ball estimate for the
actual moment root; Carbery--Wright itself is not proved or added as an axiom.
Together these inputs give a quantitative probability bound for logarithmic
exponents and a convergence theorem, including varying probability spaces.
-/

namespace ReflectedEntropy.PolynomialExponent

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Markov's inequality for a genuine positive real-order moment. -/
theorem measure_gt_le_real_moment_div (X : Ω → ℝ) (p t : ℝ)
    (hp : 0 < p) (hX : ∀ ω, 0 ≤ X ω)
    (hint : Integrable (fun ω => X ω ^ p) μ) (ht : 0 < t) :
    μ.real {ω | t < X ω} ≤ (∫ ω, X ω ^ p ∂μ) / t ^ p := by
  have hsub : {ω | t < X ω} ⊆ {ω | t ^ p ≤ X ω ^ p} := by
    intro ω hω
    exact Real.rpow_le_rpow (le_of_lt ht) (le_of_lt hω) (le_of_lt hp)
  have hmono := measureReal_mono (μ := μ) hsub
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => Real.rpow_nonneg (hX ω) p)) hint (t ^ p)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht p)).mpr
  calc
    μ.real {ω | t < X ω} * t ^ p ≤
        μ.real {ω | t ^ p ≤ X ω ^ p} * t ^ p :=
      mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.rpow_pos_of_pos ht p))
    _ ≤ ∫ ω, X ω ^ p ∂μ := by simpa only [mul_comm] using hmark

/-- An actual upper moment estimate yields the upper power tail. -/
theorem upper_power_tail (X : Ω → ℝ) (χ p F ε K : ℝ)
    (hχ : 0 < χ) (hp : 0 < p) (hX : ∀ ω, 0 ≤ X ω)
    (hint : Integrable (fun ω => X ω ^ p) μ)
    (hupper : (∫ ω, X ω ^ p ∂μ) ≤ K * χ ^ (-F)) :
    μ.real {ω | χ ^ (-F / p + ε) < X ω} ≤ K * χ ^ (-p * ε) := by
  have htail := measure_gt_le_real_moment_div μ X p (χ ^ (-F / p + ε))
    hp hX hint (Real.rpow_pos_of_pos hχ _)
  calc
    μ.real {ω | χ ^ (-F / p + ε) < X ω} ≤
        (K * χ ^ (-F)) / (χ ^ (-F / p + ε)) ^ p :=
      htail.trans (div_le_div_of_nonneg_right hupper
        (Real.rpow_nonneg (le_of_lt (Real.rpow_pos_of_pos hχ _)) _))
    _ = K * χ ^ (-p * ε) := by
      rw [← Real.rpow_mul (le_of_lt hχ), mul_div_assoc, ← Real.rpow_sub hχ]
      congr 1
      congr 1
      field_simp
      ring

omit [IsFiniteMeasure μ] in
/-- The actual lower moment estimate supplies the lower bound on its root. -/
theorem moment_root_lower (X : Ω → ℝ) (χ p F c : ℝ)
    (hχ : 0 < χ) (hp : 0 < p) (hc : 0 < c)
    (hlower : c * χ ^ (-F) ≤ ∫ ω, X ω ^ p ∂μ) :
    c ^ (1 / p) * χ ^ (-F / p) ≤ (∫ ω, X ω ^ p ∂μ) ^ (1 / p) := by
  have h := Real.rpow_le_rpow
    (mul_nonneg (le_of_lt hc) (Real.rpow_nonneg (le_of_lt hχ) _)) hlower
    (le_of_lt (one_div_pos.mpr hp))
  rw [Real.mul_rpow (le_of_lt hc) (Real.rpow_nonneg (le_of_lt hχ) _),
    ← Real.rpow_mul (le_of_lt hχ)] at h
  simpa only [mul_one_div] using h

/-- Lower power tail from the explicit small-ball estimate at the true
moment root. The small-ball estimate is the analytic input, not an axiom. -/
theorem lower_power_tail (X : Ω → ℝ) (χ p F ε c C D : ℝ)
    (hχ : 0 < χ) (hp : 0 < p) (hc : 0 < c)
    (hlower : c * χ ^ (-F) ≤ ∫ ω, X ω ^ p ∂μ)
    (hsmallball : ∀ t : ℝ, 0 < t →
      μ.real {ω | X ω ≤ t * (∫ z, X z ^ p ∂μ) ^ (1 / p)} ≤ C * t ^ (1 / D)) :
    μ.real {ω | X ω ≤ χ ^ (-F / p - ε)} ≤
      C * c ^ (-1 / p * (1 / D)) * χ ^ (-ε / D) := by
  let t : ℝ := c ^ (-1 / p) * χ ^ (-ε)
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hχ _)
  have hroot := moment_root_lower μ X χ p F c hχ hp hc hlower
  have hid : t * (c ^ (1 / p) * χ ^ (-F / p)) = χ ^ (-F / p - ε) := by
    dsimp [t]
    calc
      _ = (c ^ (-1 / p) * c ^ (1 / p)) * (χ ^ (-ε) * χ ^ (-F / p)) := by ring
      _ = c ^ (-1 / p + 1 / p) * χ ^ (-ε + -F / p) := by
        rw [Real.rpow_add hc, Real.rpow_add hχ]
      _ = _ := by
        have hc0 : -1 / p + 1 / p = 0 := by ring
        rw [hc0, Real.rpow_zero, one_mul]
        congr 1
        ring
  have hthresh : χ ^ (-F / p - ε) ≤ t * (∫ z, X z ^ p ∂μ) ^ (1 / p) := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hroot (le_of_lt ht)
  have hsub : {ω | X ω ≤ χ ^ (-F / p - ε)} ⊆
      {ω | X ω ≤ t * (∫ z, X z ^ p ∂μ) ^ (1 / p)} := by
    intro ω hω
    exact hω.trans hthresh
  calc
    μ.real {ω | X ω ≤ χ ^ (-F / p - ε)} ≤
        μ.real {ω | X ω ≤ t * (∫ z, X z ^ p ∂μ) ^ (1 / p)} :=
      measureReal_mono hsub
    _ ≤ C * t ^ (1 / D) := hsmallball t ht
    _ = C * c ^ (-1 / p * (1 / D)) * χ ^ (-ε / D) := by
      dsimp [t]
      rw [Real.mul_rpow
        (Real.rpow_nonneg (le_of_lt hc) _) (Real.rpow_nonneg (le_of_lt hχ) _),
        ← Real.rpow_mul (le_of_lt hc), ← Real.rpow_mul (le_of_lt hχ)]
      simp only [mul_one_div]
      ring

omit [MeasurableSpace Ω] in
/-- Leaving the logarithmic-exponent window requires leaving the power
window. A zero value of X is contained in the lower-tail event. -/
theorem log_bad_subset_power_tails (X : Ω → ℝ) (χ p F ε : ℝ)
    (hχ : 1 < χ) :
    {ω | ε < |-Real.log (X ω) / Real.log χ - F / p|} ⊆
      {ω | X ω ≤ χ ^ (-F / p - ε)} ∪ {ω | χ ^ (-F / p + ε) < X ω} := by
  intro ω hω
  by_cases hlo : X ω ≤ χ ^ (-F / p - ε)
  · exact Or.inl hlo
  by_cases hhi : χ ^ (-F / p + ε) < X ω
  · exact Or.inr hhi
  have hχ0 : 0 < χ := by linarith
  have hlogχ : 0 < Real.log χ := Real.log_pos hχ
  have hxlo : χ ^ (-F / p - ε) < X ω := lt_of_not_ge hlo
  have hx0 : 0 < X ω := lt_trans (Real.rpow_pos_of_pos hχ0 _) hxlo
  have hxhi : X ω ≤ χ ^ (-F / p + ε) := le_of_not_gt hhi
  have hloglo := Real.log_lt_log (Real.rpow_pos_of_pos hχ0 _) hxlo
  have hloghi := Real.log_le_log hx0 hxhi
  rw [Real.log_rpow hχ0] at hloglo hloghi
  simp only [neg_div] at hloglo hloghi
  have hexplo : F / p - ε ≤ -Real.log (X ω) / Real.log χ := by
    apply (le_div_iff₀ hlogχ).mpr
    nlinarith
  have hexphi : -Real.log (X ω) / Real.log χ < F / p + ε := by
    apply (div_lt_iff₀ hlogχ).mpr
    nlinarith
  have habs : |-Real.log (X ω) / Real.log χ - F / p| ≤ ε :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact False.elim (not_lt_of_ge habs hω)

/-- Full abstract probability criterion for a typical real logarithmic
exponent. Its assumptions concern genuine moments and a genuine sublevel
probability bound. It applies to any finite measure, including probabilities. -/
theorem logarithmic_exponent_probability_bound
    (X : Ω → ℝ) (χ p F ε c K C D : ℝ)
    (hχ : 1 < χ) (hp : 0 < p) (hc : 0 < c)
    (hX : ∀ ω, 0 ≤ X ω) (hint : Integrable (fun ω => X ω ^ p) μ)
    (hlower : c * χ ^ (-F) ≤ ∫ ω, X ω ^ p ∂μ)
    (hupper : (∫ ω, X ω ^ p ∂μ) ≤ K * χ ^ (-F))
    (hsmallball : ∀ t : ℝ, 0 < t →
      μ.real {ω | X ω ≤ t * (∫ z, X z ^ p ∂μ) ^ (1 / p)} ≤ C * t ^ (1 / D)) :
    μ.real {ω | ε < |-Real.log (X ω) / Real.log χ - F / p|} ≤
      C * c ^ (-1 / p * (1 / D)) * χ ^ (-ε / D) + K * χ ^ (-p * ε) := by
  have hχ0 : 0 < χ := by linarith
  calc
    μ.real {ω | ε < |-Real.log (X ω) / Real.log χ - F / p|} ≤
        μ.real ({ω | X ω ≤ χ ^ (-F / p - ε)} ∪ {ω | χ ^ (-F / p + ε) < X ω}) :=
      measureReal_mono (log_bad_subset_power_tails X χ p F ε hχ)
    _ ≤ μ.real {ω | X ω ≤ χ ^ (-F / p - ε)} +
        μ.real {ω | χ ^ (-F / p + ε) < X ω} := measureReal_union_le _ _
    _ ≤ C * c ^ (-1 / p * (1 / D)) * χ ^ (-ε / D) + K * χ ^ (-p * ε) :=
      add_le_add (lower_power_tail μ X χ p F ε c C D hχ0 hp hc hlower hsmallball)
        (upper_power_tail μ X χ p F ε K hχ0 hp hX hint hupper)

/-- Uniform real-moment and small-ball estimates imply convergence of the
actual logarithmic-exponent bad-event probabilities to zero. The underlying
finite measure spaces may vary with the large-dimension index. -/
theorem logarithmic_exponent_tendsto_probability_zero
    {I : Type*} {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)]
    (ν : (i : I) → Measure (Ω' i)) [∀ i, IsFiniteMeasure (ν i)]
    (l : Filter I) (X : (i : I) → Ω' i → ℝ) (χ : I → ℝ)
    (p F ε c K C D : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hc : 0 < c) (hD : 0 < D)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i ω, 0 ≤ X i ω)
    (hint : ∀ i, Integrable (fun ω => X i ω ^ p) (ν i))
    (hlower : ∀ i, c * χ i ^ (-F) ≤ ∫ ω, X i ω ^ p ∂ν i)
    (hupper : ∀ i, (∫ ω, X i ω ^ p ∂ν i) ≤ K * χ i ^ (-F))
    (hsmallball : ∀ i t, 0 < t →
      (ν i).real {ω | X i ω ≤ t * (∫ z, X i z ^ p ∂ν i) ^ (1 / p)} ≤
        C * t ^ (1 / D)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |-Real.log (X i ω) / Real.log (χ i) - F / p|}) l (𝓝 0) := by
  have hlo : Tendsto
      (fun i => C * c ^ (-1 / p * (1 / D)) * χ i ^ (-ε / D)) l (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (((tendsto_rpow_neg_atTop (div_pos hε hD)).comp hχ).const_mul
        (C * c ^ (-1 / p * (1 / D))))
  have hhi : Tendsto (fun i => K * χ i ^ (-p * ε)) l (𝓝 0) := by
    simpa only [neg_mul, mul_zero] using
      (((tendsto_rpow_neg_atTop (mul_pos hp hε)).comp hχ).const_mul K)
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun i =>
    logarithmic_exponent_probability_bound (ν i) (X i) (χ i) p F ε c K C D
      (hχone i) hp hc (hX i) (hint i) (hlower i) (hupper i) (hsmallball i))
  simpa using hlo.add hhi

#print axioms measure_gt_le_real_moment_div
#print axioms upper_power_tail
#print axioms moment_root_lower
#print axioms lower_power_tail
#print axioms log_bad_subset_power_tails
#print axioms logarithmic_exponent_probability_bound
#print axioms logarithmic_exponent_tendsto_probability_zero

end ReflectedEntropy.PolynomialExponent
