import PhysicalNormalization

/-!
# Random norm approximations preserve logarithmic exponents

The approximation error is genuinely O_P(χ^(-β)): its rescaled upper tails
are uniformly tight eventually. This is used to derive vanishing tails at
every slightly weaker power. A typical logarithmic exponent F for the
comparison norm, with β>F, then forces relative error to zero in probability.
The reverse triangle inequality transfers the exponent to the actual norm.

Both the probability spaces and the normed groups may vary with χ. The
comparison norm is assumed strictly positive pointwise; handling an actual
network's null zero set remains separate. Positivity of the approximating
norm is not assumed: its zero-event probability is proved to vanish.
-/

namespace ReflectedEntropy.RandomApproximation

open MeasureTheory Filter Topology

noncomputable section

/-- Standard eventual tightness formulation of error = O_P(χ^(-β)). -/
def PowerTight {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (ν : (i : I) → Measure (Ω i)) (l : Filter I) (χ : I → ℝ)
    (error : (i : I) → Ω i → ℝ) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ i in l, (ν i).real {ω | C * χ i ^ (-β) < error i ω} ≤ ε

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ)

/-- Genuine O_P tightness implies a vanishing tail at each weaker power. -/
theorem power_tight_tail_tendsto_zero (error : (i : I) → Ω i → ℝ)
    (β δ : ℝ) (hδ : 0 < δ) (hχone : ∀ i, 1 < χ i)
    (hχ : Tendsto χ l atTop) (htight : PowerTight ν l χ error β) :
    Tendsto (fun i => (ν i).real {ω | χ i ^ (-β + δ) < error i ω}) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => lt_of_lt_of_le ha measureReal_nonneg)
  · intro ε hε
    obtain ⟨C, _hC, htail⟩ := htight (ε / 2) (half_pos hε)
    have hlarge : ∀ᶠ i in l, C ≤ χ i ^ δ :=
      ((tendsto_rpow_atTop hδ).comp hχ).eventually (eventually_ge_atTop C)
    filter_upwards [hlarge, htail] with i hi htaili
    have hthreshold : C * χ i ^ (-β) ≤ χ i ^ (-β + δ) := by
      rw [Real.rpow_add (by linarith [hχone i] : 0 < χ i)]
      nlinarith [Real.rpow_nonneg (by linarith [hχone i] : 0 ≤ χ i) (-β)]
    have hsub : {ω | χ i ^ (-β + δ) < error i ω} ⊆
        {ω | C * χ i ^ (-β) < error i ω} := by
      intro ω hω
      exact lt_of_le_of_lt hthreshold hω
    exact lt_of_le_of_lt ((measureReal_mono hsub).trans htaili) (by linarith)

section Deterministic

variable {E : Type*} [NormedAddCommGroup E]

/-- The upper side of a logarithmic exponent window supplies a lower norm. -/
theorem norm_lower_of_log_exponent_upper (p : E) (χ F δ : ℝ)
    (hp : 0 < ‖p‖) (hχ : 1 < χ)
    (hupper : -Real.log ‖p‖ / Real.log χ ≤ F + δ) :
    χ ^ (-F - δ) ≤ ‖p‖ := by
  have hχpos : 0 < χ := by linarith
  have hlogχ : 0 < Real.log χ := Real.log_pos hχ
  have hmul := (div_le_iff₀ hlogχ).mp hupper
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hχpos _) hp).mp
  rw [Real.log_rpow hχpos]
  nlinarith

/-- A good exponent window and a good error window give an actual relative
error bound by a strictly decaying power. -/
theorem relative_error_le_power (v p : E) (χ F β δ : ℝ)
    (hp : 0 < ‖p‖) (hχ : 1 < χ)
    (hupper : -Real.log ‖p‖ / Real.log χ ≤ F + δ)
    (herror : ‖v - p‖ ≤ χ ^ (-β + δ)) :
    ‖v - p‖ / ‖p‖ ≤ χ ^ (-(β - F - 2 * δ)) := by
  have hχpos : 0 < χ := by linarith
  have hnorm := norm_lower_of_log_exponent_upper p χ F δ hp hχ hupper
  calc
    ‖v - p‖ / ‖p‖ ≤ χ ^ (-β + δ) / ‖p‖ :=
      div_le_div_of_nonneg_right herror hp.le
    _ ≤ χ ^ (-β + δ) / χ ^ (-F - δ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hχpos.le _)
        (Real.rpow_pos_of_pos hχpos _) hnorm
    _ = χ ^ (-(β - F - 2 * δ)) := by
      rw [← Real.rpow_sub hχpos]
      congr 1
      ring

/-- A relative error at most one half forces a positive actual norm and
bounds the difference of logarithmic exponents. -/
theorem log_exponent_difference_le (v p : E) (χ : ℝ)
    (hp : 0 < ‖p‖) (hχ : 1 < χ)
    (hsmall : ‖v - p‖ / ‖p‖ ≤ 1 / 2) :
    0 < ‖v‖ ∧
      |-Real.log ‖v‖ / Real.log χ - (-Real.log ‖p‖ / Real.log χ)| ≤
        1 / Real.log χ := by
  have hratio := ApproximationTransfer.norm_ratio_bounds v p ‖v - p‖ hp le_rfl
  have hratio_near : |‖v‖ / ‖p‖ - 1| ≤ (1 / 2 : ℝ) :=
    abs_le.mpr ⟨by linarith [hratio.1], by linarith [hratio.2]⟩
  have hratio_pos : 0 < ‖v‖ / ‖p‖ := by linarith [hratio.1]
  have hv : 0 < ‖v‖ := by
    simpa using (lt_div_iff₀ hp).mp hratio_pos
  refine ⟨hv, ?_⟩
  have hlog := PhysicalNormalization.abs_log_le_one_of_near_one (‖v‖ / ‖p‖) hratio_near
  have hlogχ : 0 < Real.log χ := Real.log_pos hχ
  have hid : -Real.log ‖v‖ / Real.log χ - (-Real.log ‖p‖ / Real.log χ) =
      -Real.log (‖v‖ / ‖p‖) / Real.log χ := by
    rw [Real.log_div (ne_of_gt hv) (ne_of_gt hp)]
    ring
  rw [hid, abs_div, abs_neg, abs_of_pos hlogχ]
  exact div_le_div_of_nonneg_right hlog hlogχ.le

end Deterministic

variable {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    (V P : (i : I) → Ω i → E i)

/-- A faster O_P approximation error is negligible relative to the actual
comparison norm, using only its supplied probability exponent. -/
theorem relative_error_tendsto_probability_zero (F β ε : ℝ)
    (hβ : F < β) (hε : 0 < ε)
    (hP : ∀ i ω, 0 < ‖P i ω‖)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hraw : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real
        {ω | δ < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|}) l (𝓝 0))
    (htight : PowerTight ν l χ (fun i ω => ‖V i ω - P i ω‖) β) :
    Tendsto (fun i => (ν i).real {ω | ε < ‖V i ω - P i ω‖ / ‖P i ω‖})
      l (𝓝 0) := by
  let δ : ℝ := (β - F) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdecay : 0 < β - F - 2 * δ := by dsimp [δ]; linarith
  have hpower : Tendsto (fun i => χ i ^ (-(β - F - 2 * δ))) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop hdecay).comp hχ
  have hlarge : ∀ᶠ i in l, χ i ^ (-(β - F - 2 * δ)) < ε :=
    hpower.eventually (eventually_lt_nhds hε)
  have herr := power_tight_tail_tendsto_zero ν l χ
    (fun i ω => ‖V i ω - P i ω‖) β δ hδ hχone hχ htight
  have hbound : ∀ᶠ i in l,
      (ν i).real {ω | ε < ‖V i ω - P i ω‖ / ‖P i ω‖} ≤
      (ν i).real {ω | δ < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|} +
      (ν i).real {ω | χ i ^ (-β + δ) < ‖V i ω - P i ω‖} := by
    filter_upwards [hlarge] with i hi
    have hsub : {ω | ε < ‖V i ω - P i ω‖ / ‖P i ω‖} ⊆
        {ω | δ < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|} ∪
        {ω | χ i ^ (-β + δ) < ‖V i ω - P i ω‖} := by
      intro ω hω
      by_cases hpbad : δ < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|
      · exact Or.inl hpbad
      by_cases hebad : χ i ^ (-β + δ) < ‖V i ω - P i ω‖
      · exact Or.inr hebad
      have hpwindow := abs_le.mp (le_of_not_gt hpbad)
      have hpupper : -Real.log ‖P i ω‖ / Real.log (χ i) ≤ F + δ := by linarith
      have hrel := relative_error_le_power (V i ω) (P i ω) (χ i) F β δ
        (hP i ω) (hχone i) hpupper (le_of_not_gt hebad)
      exact False.elim ((not_lt_of_ge hrel) (hi.trans hω))
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound
    (by simpa using (hraw δ hδ).add herr)

/-- Relative approximation error tending to zero in probability transfers
the comparison norm's logarithmic exponent to the actual norm. -/
theorem log_exponent_tendsto_probability_zero (F ε : ℝ) (hε : 0 < ε)
    (hP : ∀ i ω, 0 < ‖P i ω‖)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hraw : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real
        {ω | δ < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|}) l (𝓝 0))
    (hrelative : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real {ω | δ < ‖V i ω - P i ω‖ / ‖P i ω‖})
        l (𝓝 0)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |-Real.log ‖V i ω‖ / Real.log (χ i) - F|}) l (𝓝 0) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have hscale : Tendsto (fun i => 1 / Real.log (χ i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hχ)
  have hlarge : ∀ᶠ i in l, 1 / Real.log (χ i) < ε / 2 :=
    hscale.eventually (eventually_lt_nhds hhalf)
  have hbound : ∀ᶠ i in l,
      (ν i).real {ω | ε < |-Real.log ‖V i ω‖ / Real.log (χ i) - F|} ≤
      (ν i).real {ω | ε / 2 < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|} +
      (ν i).real {ω | (1 / 2 : ℝ) < ‖V i ω - P i ω‖ / ‖P i ω‖} := by
    filter_upwards [hlarge] with i hi
    have hsub : {ω | ε < |-Real.log ‖V i ω‖ / Real.log (χ i) - F|} ⊆
        {ω | ε / 2 < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|} ∪
        {ω | (1 / 2 : ℝ) < ‖V i ω - P i ω‖ / ‖P i ω‖} := by
      intro ω hω
      by_cases hpbad : ε / 2 < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|
      · exact Or.inl hpbad
      by_cases hebad : (1 / 2 : ℝ) < ‖V i ω - P i ω‖ / ‖P i ω‖
      · exact Or.inr hebad
      have hdiff := (log_exponent_difference_le (V i ω) (P i ω) (χ i)
        (hP i ω) (hχone i) (le_of_not_gt hebad)).2
      have hid : -Real.log ‖V i ω‖ / Real.log (χ i) - F =
          (-Real.log ‖V i ω‖ / Real.log (χ i) -
            (-Real.log ‖P i ω‖ / Real.log (χ i))) +
          (-Real.log ‖P i ω‖ / Real.log (χ i) - F) := by ring
      change ε < |-Real.log ‖V i ω‖ / Real.log (χ i) - F| at hω
      rw [hid] at hω
      have htriangle := abs_add
        (-Real.log ‖V i ω‖ / Real.log (χ i) - (-Real.log ‖P i ω‖ / Real.log (χ i)))
        (-Real.log ‖P i ω‖ / Real.log (χ i) - F)
      exact False.elim (by linarith [le_of_not_gt hpbad])
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound
    (by simpa using (hraw (ε / 2) hhalf).add (hrelative (1 / 2) (by norm_num)))

/-- A strictly faster genuine O_P error preserves the logarithmic exponent
of actual random vectors, with no desired exponent for V assumed. -/
theorem power_approximation_exponent_tendsto_probability_zero (F β ε : ℝ)
    (hβ : F < β) (hε : 0 < ε)
    (hP : ∀ i ω, 0 < ‖P i ω‖)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hraw : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real
        {ω | δ < |-Real.log ‖P i ω‖ / Real.log (χ i) - F|}) l (𝓝 0))
    (htight : PowerTight ν l χ (fun i ω => ‖V i ω - P i ω‖) β) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |-Real.log ‖V i ω‖ / Real.log (χ i) - F|}) l (𝓝 0) := by
  apply log_exponent_tendsto_probability_zero ν l χ V P F ε hε hP hχone hχ hraw
  intro δ hδ
  exact relative_error_tendsto_probability_zero ν l χ V P F β δ hβ hδ hP
    hχone hχ hraw htight

/-- The approximation is genuinely nonzero with probability tending to one;
the logarithmic exponent does not rely on assigning a value to log zero. -/
theorem approximating_norm_zero_probability_tendsto_zero
    (hP : ∀ i ω, 0 < ‖P i ω‖)
    (hrelative : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real {ω | δ < ‖V i ω - P i ω‖ / ‖P i ω‖})
        l (𝓝 0)) :
    Tendsto (fun i => (ν i).real {ω | ‖V i ω‖ = 0}) l (𝓝 0) := by
  have hbound : ∀ i, (ν i).real {ω | ‖V i ω‖ = 0} ≤
      (ν i).real {ω | (1 / 2 : ℝ) < ‖V i ω - P i ω‖ / ‖P i ω‖} := by
    intro i
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have hv : V i ω = 0 := norm_eq_zero.mp hω
    simp only [Set.mem_setOf_eq, hv, zero_sub, norm_neg, div_self (ne_of_gt (hP i ω))]
    norm_num
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound
    (hrelative (1 / 2) (by norm_num))

#print axioms power_tight_tail_tendsto_zero
#print axioms norm_lower_of_log_exponent_upper
#print axioms relative_error_le_power
#print axioms log_exponent_difference_le
#print axioms relative_error_tendsto_probability_zero
#print axioms log_exponent_tendsto_probability_zero
#print axioms power_approximation_exponent_tendsto_probability_zero
#print axioms approximating_norm_zero_probability_tendsto_zero

end

end ReflectedEntropy.RandomApproximation
