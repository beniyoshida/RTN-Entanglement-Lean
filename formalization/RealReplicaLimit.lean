import PolynomialExponent
import ReplicaEnvelope
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Real-replica entropy limits from explicit analytic inputs

This assembles the real moment, small-ball, and entropy-scaling steps on
actual varying probability spaces. For each fixed real n>1, genuine
χ^(-F) two-sided moments at p=2n and a genuine small-ball bound imply
convergence in probability of the reflected-style entropy coefficient to
F/(n-1). An actual uniform bound yields convergence in mean absolute error.

The RTN moment identities and bounds, the network's identification with
these observables, and Carbery--Wright remain explicit analytic inputs.
No unconditional tensor-network theorem or new axiom is asserted here.
-/

namespace ReflectedEntropy.RealReplicaLimit

open MeasureTheory Filter Topology

noncomputable section

/-- The entropy coefficient obtained from a Schatten p=2n norm.
The denominator corresponding to state normalization is a separate input. -/
def entropyCoefficient (n x χ : ℝ) : ℝ :=
  (2 * n) * (-Real.log x / Real.log χ) / (n - 1)

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (X : (i : I) → Ω i → ℝ) (χ : I → ℝ)

/-- End-to-end convergence in probability for each fixed real replica
index, from genuine moments and a small-ball bound on the norm observable. -/
theorem entropy_coefficient_tendsto_probability_zero
    (n F ε c K C D : ℝ) (hn : 1 < n) (hε : 0 < ε)
    (hc : 0 < c) (hD : 0 < D)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i ω, 0 ≤ X i ω)
    (hint : ∀ i, Integrable (fun ω => X i ω ^ (2 * n)) (ν i))
    (hlower : ∀ i, c * χ i ^ (-F) ≤ ∫ ω, X i ω ^ (2 * n) ∂ν i)
    (hupper : ∀ i, (∫ ω, X i ω ^ (2 * n) ∂ν i) ≤ K * χ i ^ (-F))
    (hsmallball : ∀ i t, 0 < t →
      (ν i).real {ω | X i ω ≤ t * (∫ z, X i z ^ (2 * n) ∂ν i) ^ (1 / (2 * n))} ≤
        C * t ^ (1 / D)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |entropyCoefficient n (X i ω) (χ i) - F / (n - 1)|}) l (𝓝 0) := by
  have hn0 : 0 < n - 1 := by linarith
  have hp : 0 < 2 * n := by linarith
  let a : ℝ := (2 * n) / (n - 1)
  have ha : 0 < a := div_pos hp hn0
  have hprob := ReflectedEntropy.PolynomialExponent.logarithmic_exponent_tendsto_probability_zero
    ν l X χ (2 * n) F (ε / a) c K C D hp (div_pos hε ha) hc hD
    hχone hχ hX hint hlower hupper hsmallball
  have hid : (fun i => (ν i).real
      {ω | ε < |entropyCoefficient n (X i ω) (χ i) - F / (n - 1)|}) =
      (fun i => (ν i).real
      {ω | ε / a < |-Real.log (X i ω) / Real.log (χ i) - F / (2 * n)|}) := by
    funext i
    congr 1
    ext ω
    have hscale : entropyCoefficient n (X i ω) (χ i) - F / (n - 1) =
        a * (-Real.log (X i ω) / Real.log (χ i) - F / (2 * n)) := by
      have hnne : n - 1 ≠ 0 := ne_of_gt hn0
      have hpne : 2 * n ≠ 0 := ne_of_gt hp
      have hlogne : Real.log (χ i) ≠ 0 := ne_of_gt (Real.log_pos (hχone i))
      dsimp [entropyCoefficient, a]
      field_simp [hnne, hpne, hlogne]
      ring
    simp only [Set.mem_setOf_eq, hscale, abs_mul, abs_of_pos ha]
    rw [mul_comm a _]
    exact (div_lt_iff₀ ha).symm
  rwa [hid]

/-- Uniformly bounded actual entropy coefficients upgrade the preceding
probability convergence to convergence in mean absolute error. -/
theorem entropy_coefficient_tendsto_mean_absolute_error
    (n F c K C D B : ℝ) (hn : 1 < n) (hc : 0 < c) (hD : 0 < D)
    (_hB : 0 ≤ B) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i ω, 0 ≤ X i ω) (hXmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (fun ω => X i ω ^ (2 * n)) (ν i))
    (hlower : ∀ i, c * χ i ^ (-F) ≤ ∫ ω, X i ω ^ (2 * n) ∂ν i)
    (hupper : ∀ i, (∫ ω, X i ω ^ (2 * n) ∂ν i) ≤ K * χ i ^ (-F))
    (hsmallball : ∀ i t, 0 < t →
      (ν i).real {ω | X i ω ≤ t * (∫ z, X i z ^ (2 * n) ∂ν i) ^ (1 / (2 * n))} ≤
        C * t ^ (1 / D))
    (hbounded : ∀ i ω, |entropyCoefficient n (X i ω) (χ i)| ≤ B) :
    Tendsto (fun i => ∫ ω,
      |entropyCoefficient n (X i ω) (χ i) - F / (n - 1)| ∂ν i) l (𝓝 0) := by
  let target : ℝ := F / (n - 1)
  let error : (i : I) → Ω i → ℝ :=
    fun i ω => |entropyCoefficient n (X i ω) (χ i) - target|
  let bound : ℝ := B + |target|
  have hbound : ∀ i ω, error i ω ≤ bound := by
    intro i ω
    exact (abs_sub _ _).trans (add_le_add_right (hbounded i ω) _)
  have herror_meas : ∀ i, Measurable (error i) := by
    intro i
    have hs : Measurable (fun ω => entropyCoefficient n (X i ω) (χ i)) := by
      dsimp [entropyCoefficient]
      exact (measurable_const.mul ((Real.measurable_log.comp (hXmeas i)).neg.div_const _)).div_const _
    simpa only [Real.norm_eq_abs] using
      (hs.sub (measurable_const : Measurable (fun _ : Ω i => target))).norm
  have herror_int : ∀ i, Integrable (error i) (ν i) := by
    intro i
    apply (integrable_const bound).mono' (herror_meas i).aestronglyMeasurable
    exact Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact hbound i ω)
  have hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (ν i).real {ω | ε < error i ω}) l (𝓝 0) := by
    intro ε hε
    exact entropy_coefficient_tendsto_probability_zero ν l X χ n F ε c K C D hn hε hc hD
      hχone hχ hX hint hlower hupper hsmallball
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
    have hevent : ∀ᶠ i in l, bound * (ν i).real {ω | ε / 2 < error i ω} < ε / 2 :=
      htail.eventually (eventually_lt_nhds hhalf)
    filter_upwards [hevent] with i hi
    have hbad : MeasurableSet {ω | ε / 2 < error i ω} :=
      measurableSet_lt measurable_const (herror_meas i)
    have hgood : ∀ ω, ω ∉ {ω | ε / 2 < error i ω} → error i ω ≤ ε / 2 := by
      intro ω hω
      exact le_of_not_gt hω
    have hestimate := ReflectedEntropy.MomentTail.integral_le_good_bound_add_bad_probability
      (ν i) (error i) {ω | ε / 2 < error i ω} (ε / 2) bound
      hbad (herror_int i) (le_of_lt hhalf) hgood (hbound i)
    change (∫ ω, error i ω ∂ν i) < ε
    linarith

#print axioms entropy_coefficient_tendsto_probability_zero
#print axioms entropy_coefficient_tendsto_mean_absolute_error

end

end ReflectedEntropy.RealReplicaLimit
