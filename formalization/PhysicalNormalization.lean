import RealReplicaLimit
import ApproximationTransfer

/-!
# The physical normalization denominator

This module treats the actual scalar quotient X^(2n)/T^n. It proves that a
positive normalization T tending to one in probability contributes no
logarithmic exponent, and transfers the raw entropy coefficient's probability
limit to this normalized quotient. A uniform bound on the normalized entropy
coefficient supplies convergence in mean absolute error.

All observables, measures, positivity, moment estimates, and small-ball bounds
are explicit inputs. No Gaussian tensor identity, Schatten theorem, or
Carbery--Wright theorem is assumed as a project axiom.
-/

namespace ReflectedEntropy.PhysicalNormalization

open MeasureTheory Filter Topology

noncomputable section

/-- The exact coefficient of the entropy of the normalized moment quotient. -/
def normalizedEntropyCoefficient (n x t χ : ℝ) : ℝ :=
  -Real.log (x ^ (2 * n) / t ^ n) / ((n - 1) * Real.log χ)

/-- The normalization contributes precisely n log T / ((n-1) log χ). -/
theorem normalized_entropy_eq_raw_add_correction (n x t χ : ℝ)
    (hn : 1 < n) (hx : 0 < x) (ht : 0 < t) (hχ : 1 < χ) :
    normalizedEntropyCoefficient n x t χ =
      RealReplicaLimit.entropyCoefficient n x χ +
        (n / (n - 1)) * (Real.log t / Real.log χ) := by
  have hnne : n - 1 ≠ 0 := ne_of_gt (by linarith : 0 < n - 1)
  have hlogne : Real.log χ ≠ 0 := ne_of_gt (Real.log_pos hχ)
  unfold normalizedEntropyCoefficient RealReplicaLimit.entropyCoefficient
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx _))
    (ne_of_gt (Real.rpow_pos_of_pos ht _)), Real.log_rpow hx, Real.log_rpow ht]
  field_simp [hnne, hlogne]
  ring

/-- A normalization within one half of one has a uniformly bounded logarithm. -/
theorem abs_log_le_one_of_near_one (t : ℝ) (ht : |t - 1| ≤ 1 / 2) :
    |Real.log t| ≤ 1 := by
  have hb := abs_le.mp ht
  have htlower : (1 / 2 : ℝ) ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hinv : t⁻¹ ≤ 2 := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) htlower
    simpa only [one_div, inv_div, inv_one, inv_inv] using hi
  have hlo := Real.one_sub_inv_le_log_of_pos htpos
  have hhi := Real.log_le_sub_one_of_pos htpos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (X T : (i : I) → Ω i → ℝ) (χ : I → ℝ)

/-- Convergence T→1 in probability makes its normalized logarithmic
correction negligible, even on varying probability spaces. -/
theorem normalization_correction_tendsto_probability_zero (a ε : ℝ)
    (hε : 0 < ε) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hT : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real {ω | δ < |T i ω - 1|}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |a * (Real.log (T i ω) / Real.log (χ i))|}) l (𝓝 0) := by
  have hscale : Tendsto (fun i => |a| / Real.log (χ i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hχ)
  have hlarge : ∀ᶠ i in l, |a| / Real.log (χ i) < ε :=
    hscale.eventually (eventually_lt_nhds hε)
  have hbound : ∀ᶠ i in l,
      (ν i).real {ω | ε < |a * (Real.log (T i ω) / Real.log (χ i))|} ≤
        (ν i).real {ω | (1 / 2 : ℝ) < |T i ω - 1|} := by
    filter_upwards [hlarge] with i hi
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_contra hnot
    have ht : |T i ω - 1| ≤ (1 / 2 : ℝ) := le_of_not_gt hnot
    have hlog := abs_log_le_one_of_near_one (T i ω) ht
    have hlogχ : 0 < Real.log (χ i) := Real.log_pos (hχone i)
    have habs : |a * (Real.log (T i ω) / Real.log (χ i))| ≤
        |a| / Real.log (χ i) := by
      rw [abs_mul, abs_div, abs_of_pos hlogχ]
      calc
        |a| * (|Real.log (T i ω)| / Real.log (χ i)) ≤
            |a| * (1 / Real.log (χ i)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (le_of_lt hlogχ))
            (abs_nonneg a)
        _ = _ := by ring
    exact (not_lt_of_ge habs) (hi.trans hω)
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound
    (hT (1 / 2) (by norm_num))

/-- Exact physical normalization preserves a supplied raw coefficient limit
in probability. This does not require a bound on unnormalized moments. -/
theorem normalized_entropy_tendsto_probability_zero (n A ε : ℝ)
    (hn : 1 < n) (hε : 0 < ε)
    (hX : ∀ i ω, 0 < X i ω) (hTpos : ∀ i ω, 0 < T i ω)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hraw : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real
        {ω | δ < |RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) - A|})
        l (𝓝 0))
    (hT : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real {ω | δ < |T i ω - 1|}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i) - A|})
      l (𝓝 0) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have hc := normalization_correction_tendsto_probability_zero ν l T χ
    (n / (n - 1)) (ε / 2) hhalf hχone hχ hT
  have hbound : ∀ i,
      (ν i).real
        {ω | ε < |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i) - A|} ≤
      (ν i).real
        {ω | ε / 2 < |RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) - A|} +
      (ν i).real
        {ω | ε / 2 < |(n / (n - 1)) * (Real.log (T i ω) / Real.log (χ i))|} := by
    intro i
    have hsub :
        {ω | ε < |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i) - A|} ⊆
        {ω | ε / 2 < |RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) - A|} ∪
        {ω | ε / 2 < |(n / (n - 1)) * (Real.log (T i ω) / Real.log (χ i))|} := by
      intro ω hω
      change ε < |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i) - A| at hω
      by_cases hr : ε / 2 < |RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) - A|
      · exact Or.inl hr
      by_cases ht : ε / 2 < |(n / (n - 1)) * (Real.log (T i ω) / Real.log (χ i))|
      · exact Or.inr ht
      have hrle := le_of_not_gt hr
      have htle := le_of_not_gt ht
      rw [normalized_entropy_eq_raw_add_correction n (X i ω) (T i ω) (χ i)
        hn (hX i ω) (hTpos i ω) (hχone i)] at hω
      have he : RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) +
          (n / (n - 1)) * (Real.log (T i ω) / Real.log (χ i)) - A =
          (RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) - A) +
          (n / (n - 1)) * (Real.log (T i ω) / Real.log (χ i)) := by ring
      rw [he] at hω
      have htriangle := abs_add
        (RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) - A)
        ((n / (n - 1)) * (Real.log (T i ω) / Real.log (χ i)))
      exact False.elim (by linarith)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound (by
    simpa using (hraw (ε / 2) hhalf).add hc)

/-- Uniformly bounded measurable observables converging in probability
converge in mean absolute error on actual varying probability spaces. -/
theorem bounded_probability_limit_tendsto_mean_absolute_error
    (Y : (i : I) → Ω i → ℝ) (A B : ℝ)
    (hY : ∀ i, Measurable (Y i)) (hbound : ∀ i ω, |Y i ω| ≤ B)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (ν i).real {ω | ε < |Y i ω - A|}) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, |Y i ω - A| ∂ν i) l (𝓝 0) := by
  let error : (i : I) → Ω i → ℝ := fun i ω => |Y i ω - A|
  let bound : ℝ := B + |A|
  have herror : ∀ i ω, error i ω ≤ bound := by
    intro i ω
    exact (abs_sub _ _).trans (add_le_add_right (hbound i ω) _)
  have hmeas : ∀ i, Measurable (error i) := by
    intro i
    simpa only [Real.norm_eq_abs] using
      ((hY i).sub (measurable_const : Measurable (fun _ : Ω i => A))).norm
  have hint : ∀ i, Integrable (error i) (ν i) := by
    intro i
    apply (integrable_const bound).mono' (hmeas i).aestronglyMeasurable
    exact Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact herror i ω)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun i =>
      lt_of_lt_of_le ha (integral_nonneg (fun ω => abs_nonneg _)))
  · intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have htail : Tendsto (fun i => bound * (ν i).real {ω | ε / 2 < error i ω})
        l (𝓝 0) := by
      simpa using (hprob (ε / 2) hhalf).const_mul bound
    have hevent := htail.eventually (eventually_lt_nhds hhalf)
    filter_upwards [hevent] with i hi
    have hbad : MeasurableSet {ω | ε / 2 < error i ω} :=
      measurableSet_lt measurable_const (hmeas i)
    have hgood : ∀ ω, ω ∉ {ω | ε / 2 < error i ω} → error i ω ≤ ε / 2 := by
      intro ω hω
      exact le_of_not_gt hω
    have hestimate := MomentTail.integral_le_good_bound_add_bad_probability
      (ν i) (error i) {ω | ε / 2 < error i ω} (ε / 2) bound
      hbad (hint i) (le_of_lt hhalf) hgood (herror i)
    change (∫ ω, error i ω ∂ν i) < ε
    linarith

/-- The physical quotient's uniform entropy bound upgrades its normalized
probability limit to convergence in mean absolute error. -/
theorem normalized_entropy_tendsto_mean_absolute_error (n A B : ℝ)
    (hn : 1 < n)
    (hX : ∀ i ω, 0 < X i ω) (hTpos : ∀ i ω, 0 < T i ω)
    (hXmeas : ∀ i, Measurable (X i)) (hTmeas : ∀ i, Measurable (T i))
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hraw : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real
        {ω | δ < |RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) - A|})
        l (𝓝 0))
    (hT : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real {ω | δ < |T i ω - 1|}) l (𝓝 0))
    (hbounded : ∀ i ω, |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i)| ≤ B) :
    Tendsto (fun i => ∫ ω,
      |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i) - A| ∂ν i)
      l (𝓝 0) := by
  apply bounded_probability_limit_tendsto_mean_absolute_error ν l
    (fun i ω => normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i)) A B
  · intro i
    have hid : (fun ω => normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i)) =
        (fun ω => RealReplicaLimit.entropyCoefficient n (X i ω) (χ i) +
          (n / (n - 1)) * (Real.log (T i ω) / Real.log (χ i))) := by
      funext ω
      exact normalized_entropy_eq_raw_add_correction n (X i ω) (T i ω) (χ i)
        hn (hX i ω) (hTpos i ω) (hχone i)
    rw [hid]
    unfold RealReplicaLimit.entropyCoefficient
    exact ((measurable_const.mul
      ((Real.measurable_log.comp (hXmeas i)).neg.div_const _)).div_const _).add
        (measurable_const.mul ((Real.measurable_log.comp (hTmeas i)).div_const _))
  · exact hbounded
  · intro ε hε
    exact normalized_entropy_tendsto_probability_zero ν l X T χ n A ε hn hε
      hX hTpos hχone hχ hraw hT

/-- Genuine two-sided moments and a genuine small-ball bound, followed by
T→1 in probability, give the coefficient of the actual normalized quotient. -/
theorem normalized_entropy_of_moments_tendsto_probability_zero
    (n F ε c K C D : ℝ) (hn : 1 < n) (hε : 0 < ε)
    (hc : 0 < c) (hD : 0 < D)
    (hX : ∀ i ω, 0 < X i ω) (hTpos : ∀ i ω, 0 < T i ω)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hint : ∀ i, Integrable (fun ω => X i ω ^ (2 * n)) (ν i))
    (hlower : ∀ i, c * χ i ^ (-F) ≤ ∫ ω, X i ω ^ (2 * n) ∂ν i)
    (hupper : ∀ i, (∫ ω, X i ω ^ (2 * n) ∂ν i) ≤ K * χ i ^ (-F))
    (hsmallball : ∀ i t, 0 < t →
      (ν i).real {ω | X i ω ≤ t * (∫ z, X i z ^ (2 * n) ∂ν i) ^ (1 / (2 * n))} ≤
        C * t ^ (1 / D))
    (hT : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real {ω | δ < |T i ω - 1|}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i) - F / (n - 1)|})
      l (𝓝 0) := by
  apply normalized_entropy_tendsto_probability_zero ν l X T χ
    n (F / (n - 1)) ε hn hε hX hTpos hχone hχ
  · intro δ hδ
    exact RealReplicaLimit.entropy_coefficient_tendsto_probability_zero
      ν l X χ n F δ c K C D hn hδ hc hD hχone hχ
      (fun i ω => le_of_lt (hX i ω)) hint hlower hupper hsmallball
  · exact hT

/-- The normalized entropy's uniform bound yields its mean limit from the
same explicit moment, small-ball and normalization inputs. -/
theorem normalized_entropy_of_moments_tendsto_mean_absolute_error
    (n F c K C D B : ℝ) (hn : 1 < n) (hc : 0 < c) (hD : 0 < D)
    (hX : ∀ i ω, 0 < X i ω) (hTpos : ∀ i ω, 0 < T i ω)
    (hXmeas : ∀ i, Measurable (X i)) (hTmeas : ∀ i, Measurable (T i))
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hint : ∀ i, Integrable (fun ω => X i ω ^ (2 * n)) (ν i))
    (hlower : ∀ i, c * χ i ^ (-F) ≤ ∫ ω, X i ω ^ (2 * n) ∂ν i)
    (hupper : ∀ i, (∫ ω, X i ω ^ (2 * n) ∂ν i) ≤ K * χ i ^ (-F))
    (hsmallball : ∀ i t, 0 < t →
      (ν i).real {ω | X i ω ≤ t * (∫ z, X i z ^ (2 * n) ∂ν i) ^ (1 / (2 * n))} ≤
        C * t ^ (1 / D))
    (hT : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real {ω | δ < |T i ω - 1|}) l (𝓝 0))
    (hbounded : ∀ i ω,
      |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i)| ≤ B) :
    Tendsto (fun i => ∫ ω,
      |normalizedEntropyCoefficient n (X i ω) (T i ω) (χ i) - F / (n - 1)| ∂ν i)
      l (𝓝 0) := by
  apply normalized_entropy_tendsto_mean_absolute_error ν l X T χ
    n (F / (n - 1)) B hn hX hTpos hXmeas hTmeas hχone hχ
  · intro δ hδ
    exact RealReplicaLimit.entropy_coefficient_tendsto_probability_zero
      ν l X χ n F δ c K C D hn hδ hc hD hχone hχ
      (fun i ω => le_of_lt (hX i ω)) hint hlower hupper hsmallball
  · exact hT
  · exact hbounded

section Deterministic

variable {J : Type*} {l' : Filter J} {x t χ' : J → ℝ}

/-- Deterministic scalar normalization is also compatible with arbitrary
filter limits; only eventual positivity is needed. -/
theorem normalized_entropy_tendsto (n A : ℝ) (hn : 1 < n)
    (hx : ∀ᶠ j in l', 0 < x j) (ht : ∀ᶠ j in l', 0 < t j)
    (hχ : Tendsto χ' l' atTop) (hT : Tendsto t l' (𝓝 1))
    (hraw : Tendsto (fun j => RealReplicaLimit.entropyCoefficient n (x j) (χ' j))
      l' (𝓝 A)) :
    Tendsto (fun j => normalizedEntropyCoefficient n (x j) (t j) (χ' j))
      l' (𝓝 A) := by
  have hlogT : Tendsto (fun j => Real.log (t j)) l' (𝓝 0) := by
    simpa using hT.log one_ne_zero
  have hc : Tendsto (fun j => (n / (n - 1)) *
      (Real.log (t j) / Real.log (χ' j))) l' (𝓝 0) := by
    simpa using (hlogT.div_atTop (Real.tendsto_log_atTop.comp hχ)).const_mul
      (n / (n - 1))
  have hsum : Tendsto (fun j => RealReplicaLimit.entropyCoefficient n (x j) (χ' j) +
      (n / (n - 1)) * (Real.log (t j) / Real.log (χ' j))) l' (𝓝 A) := by
    simpa using hraw.add hc
  have hid : ∀ᶠ j in l', normalizedEntropyCoefficient n (x j) (t j) (χ' j) =
      RealReplicaLimit.entropyCoefficient n (x j) (χ' j) +
      (n / (n - 1)) * (Real.log (t j) / Real.log (χ' j)) := by
    filter_upwards [hx, ht, hχ.eventually (eventually_gt_atTop 1)] with j hjx hjt hjχ
    exact normalized_entropy_eq_raw_add_correction n (x j) (t j) (χ' j)
      hn hjx hjt hjχ
  exact (tendsto_congr' hid).mpr hsum

/-- A norm approximation with a strictly faster power error, followed by
the exact physical normalization, preserves the target entropy exponent.
This assembles the actual reverse-triangle approximation theorem with the
normalization calculation, without assuming a relative-error conclusion. -/
theorem approximated_normalized_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] {V P : J → E}
    (n F β C : ℝ) (hn : 1 < n) (hC : 0 ≤ C) (hβ : F < β)
    (hP : ∀ᶠ j in l', 0 < ‖P j‖)
    (hχ : Tendsto χ' l' atTop) (hT : Tendsto t l' (𝓝 1))
    (herror : ∀ᶠ j in l', ‖V j - P j‖ ≤ C * χ' j ^ (-β))
    (hF : Tendsto (fun j => -Real.log ‖P j‖ / Real.log (χ' j)) l' (𝓝 F)) :
    Tendsto (fun j => normalizedEntropyCoefficient n ‖V j‖ (t j) (χ' j))
      l' (𝓝 ((2 * n) * F / (n - 1))) := by
  have hsmall := ApproximationTransfer.power_error_relative_tendsto_zero
    χ' F β C hC hβ hP hχ herror hF
  have hV := ApproximationTransfer.approximating_norm_eventually_pos hP
    (Eventually.of_forall (fun _ => le_rfl)) hsmall
  have hVF := ApproximationTransfer.power_approximation_exponent_transfer
    χ' F β C hC hβ hP hχ herror hF
  apply normalized_entropy_tendsto n ((2 * n) * F / (n - 1)) hn hV
    (hT.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))) hχ hT
  simpa only [RealReplicaLimit.entropyCoefficient] using
    (hVF.const_mul (2 * n)).div_const (n - 1)

end Deterministic

#print axioms normalized_entropy_eq_raw_add_correction
#print axioms abs_log_le_one_of_near_one
#print axioms normalization_correction_tendsto_probability_zero
#print axioms normalized_entropy_tendsto_probability_zero
#print axioms bounded_probability_limit_tendsto_mean_absolute_error
#print axioms normalized_entropy_tendsto_mean_absolute_error
#print axioms normalized_entropy_of_moments_tendsto_probability_zero
#print axioms normalized_entropy_of_moments_tendsto_mean_absolute_error
#print axioms normalized_entropy_tendsto
#print axioms approximated_normalized_entropy_tendsto

end

end ReflectedEntropy.PhysicalNormalization
