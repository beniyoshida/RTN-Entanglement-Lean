import PolynomialExponent
import RealIndexDual

/-!
# Lower norm exponents from a real scalar dual witness

For actual random variables with |Y| ≤ X Z, the lower tail of X follows
from a scalar sublevel estimate for Y and an upper moment for Z. The
sublevel estimate may be normalized by |E Y|; its usual E|Y| formulation
implies this because |E Y| ≤ E|Y|. Thus the continuation argument does not
need a Banach-valued polynomial small-ball theorem or a noninteger norm
moment as the small-ball scale.

The scalar sublevel bound remains an explicit analytic input. This file
proves its consequences and does not assert Gaussian Carbery--Wright,
polynomiality of network witnesses, Schatten duality, or network moments.
The variables and all moments and event measures below are actual ones.
-/

namespace ReflectedEntropy.ScalarWitnessExponent

open MeasureTheory Filter Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A sublevel estimate at the actual absolute first moment also holds at
the absolute value of the actual mean. -/
theorem smallBall_at_mean_of_absolute_moment (Y : Ω → ℝ) (C D : ℝ)
    (hsmall : ∀ t : ℝ, 0 < t →
      μ.real {ω | |Y ω| ≤ t*(∫ z, |Y z| ∂μ)} ≤ C*t^(1/D)) :
    ∀ t : ℝ, 0 < t →
      μ.real {ω | |Y ω| ≤ t*|∫ z, Y z ∂μ|} ≤ C*t^(1/D) := by
  intro t ht
  apply (measureReal_mono (fun ω hω => hω.trans
    (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ht.le))).trans
  exact hsmall t ht

omit [IsFiniteMeasure μ] in
/-- Nonzero actual mean in particular rules out the undefined-integral
convention; integrability is a consequence of the mean lower bound. -/
theorem integrable_of_mean_lower (Y : Ω → ℝ) (χ a c : ℝ)
    (hχ : 0 < χ) (hc : 0 < c) (hmean : c*χ^(-a) ≤ |∫ z, Y z ∂μ|) : Integrable Y μ := by
  by_contra hnot
  rw [integral_undef hnot, abs_zero] at hmean
  exact (not_le_of_gt (mul_pos hc (Real.rpow_pos_of_pos hχ _))) hmean

omit [IsFiniteMeasure μ] [MeasurableSpace Ω] in
/-- The deterministic event decomposition behind the scalar-witness
argument. It is valid even at X=0 or Z=0. -/
theorem primal_lower_subset (X Z Y : Ω → ℝ) (L W S : ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (hpair : ∀ ω, |Y ω| ≤ X ω*Z ω) (hLW : L*W ≤ S) :
    {ω | X ω ≤ L} ⊆ {ω | |Y ω| ≤ S} ∪ {ω | W < Z ω} := by
  intro ω hω
  by_cases hbad : W < Z ω
  · exact Or.inr hbad
  · exact Or.inl ((hpair ω).trans ((mul_le_mul hω (le_of_not_gt hbad)
      (hZ ω) ((hX ω).trans hω)).trans hLW))

/-- Exact finite-scale lower power tail. The coefficient c in the mean
lower bound is retained in the primal threshold. -/
theorem lower_power_tail_with_constant (X Z Y : Ω → ℝ) (χ a b η c q K C D : ℝ)
    (hχ : 0 < χ) (_hc : 0 < c) (hq : 0 < q)
    (hX : ∀ ω, 0 ≤ X ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (hpair : ∀ ω, |Y ω| ≤ X ω*Z ω)
    (hintZ : Integrable (fun ω => Z ω^q) μ)
    (hupperZ : (∫ ω, Z ω^q ∂μ) ≤ K*χ^(q*b))
    (hmean : c*χ^(-a) ≤ |∫ z, Y z ∂μ|)
    (hsmall : ∀ t : ℝ, 0 < t →
      μ.real {ω | |Y ω| ≤ t*|∫ z, Y z ∂μ|} ≤ C*t^(1/D)) :
    μ.real {ω | X ω ≤ c*χ^(-(a+b)-2*η)} ≤
      C*χ^(-η/D)+K*χ^(-q*η) := by
  have hscale : c*χ^(-(a+b)-2*η)*χ^(b+η) = χ^(-η)*(c*χ^(-a)) := by
    rw [mul_assoc, ← Real.rpow_add hχ, mul_left_comm (χ^(-η)) c,
      ← Real.rpow_add hχ]
    congr 2
    ring
  have hLW : c*χ^(-(a+b)-2*η)*χ^(b+η) ≤ χ^(-η)*|∫ z, Y z ∂μ| := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hχ.le _)
  have hsubset := primal_lower_subset X Z Y _ _ _ hX hZ hpair hLW
  have hmark := PolynomialExponent.upper_power_tail μ Z χ q (-q*b) η K hχ hq hZ hintZ
    (by simpa only [neg_mul, neg_neg] using hupperZ)
  have hexp : -(-q*b)/q+η = b+η := by field_simp
  rw [hexp] at hmark
  have hcw := hsmall (χ^(-η)) (Real.rpow_pos_of_pos hχ _)
  rw [← Real.rpow_mul hχ.le] at hcw
  have hpow : -η*(1/D) = -η/D := by ring
  rw [hpow] at hcw
  exact (measureReal_mono hsubset).trans ((measureReal_union_le _ _).trans (add_le_add hcw hmark))

/-- Unit-coefficient power threshold, using one third of ε for each of
the scalar lower tail, the witness upper tail, and absorption of c. -/
theorem lower_power_tail (X Z Y : Ω → ℝ) (χ a b ε c q K C D : ℝ)
    (hχ : 0 < χ) (hc : 0 < c) (hq : 0 < q) (habsorb : χ^(-ε/3) ≤ c)
    (hX : ∀ ω, 0 ≤ X ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (hpair : ∀ ω, |Y ω| ≤ X ω*Z ω)
    (hintZ : Integrable (fun ω => Z ω^q) μ)
    (hupperZ : (∫ ω, Z ω^q ∂μ) ≤ K*χ^(q*b))
    (hmean : c*χ^(-a) ≤ |∫ z, Y z ∂μ|)
    (hsmall : ∀ t : ℝ, 0 < t →
      μ.real {ω | |Y ω| ≤ t*|∫ z, Y z ∂μ|} ≤ C*t^(1/D)) :
    μ.real {ω | X ω ≤ χ^(-(a+b)-ε)} ≤
      C*χ^(-(ε/3)/D)+K*χ^(-q*(ε/3)) := by
  have hthresh : χ^(-(a+b)-ε) ≤ c*χ^(-(a+b)-2*(ε/3)) := by
    calc
      _ = χ^(-ε/3)*χ^(-(a+b)-2*(ε/3)) := by
        rw [← Real.rpow_add hχ]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right habsorb (Real.rpow_nonneg hχ.le _)
  exact (measureReal_mono (fun _ hω => hω.trans hthresh)).trans
    (lower_power_tail_with_constant μ X Z Y χ a b (ε/3) c q K C D
      hχ hc hq hX hZ hpair hintZ hupperZ hmean hsmall)

/-- The scalar-witness exponent is exactly the geometric branch exponent
used in the continuation draft, for every real p>1. -/
theorem replica_witness_exponent (p gap internal : ℝ) (hp : 1 < p) :
    gap+RealIndexDual.dualExponent p gap internal =
      replicaCost (p/2) gap internal / p := by
  have h := RealIndexDual.correlation_minus_dual p gap internal hp
  rw [neg_div] at h
  linarith

section VaryingMeasures

variable {I : Type*} {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)]
    (ν : (i : I) → Measure (Ω' i)) [∀ i, IsFiniteMeasure (ν i)]
    (l : Filter I) (X Z Y : (i : I) → Ω' i → ℝ) (χ : I → ℝ)

/-- Scalar sublevel control and witness moments imply the lower-tail limit
on varying probability spaces, with no lower moment assumption on X. -/
theorem lower_power_tail_tendsto_zero (a b ε c q K C D : ℝ)
    (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q) (hD : 0 < D)
    (hχpos : ∀ i, 0 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i ω, 0 ≤ X i ω) (hZ : ∀ i ω, 0 ≤ Z i ω)
    (hpair : ∀ i ω, |Y i ω| ≤ X i ω*Z i ω)
    (hintZ : ∀ i, Integrable (fun ω => Z i ω^q) (ν i))
    (hupperZ : ∀ i, (∫ ω, Z i ω^q ∂ν i) ≤ K*χ i^(q*b))
    (hmean : ∀ i, c*χ i^(-a) ≤ |∫ z, Y i z ∂ν i|)
    (hsmall : ∀ i t, 0 < t →
      (ν i).real {ω | |Y i ω| ≤ t*|∫ z, Y i z ∂ν i|} ≤ C*t^(1/D)) :
    Tendsto (fun i => (ν i).real {ω | X i ω ≤ χ i^(-(a+b)-ε)}) l (𝓝 0) := by
  have hεthird : 0 < ε/3 := by positivity
  have habsorb : ∀ᶠ i in l, χ i^(-ε/3) ≤ c := by
    have h := (tendsto_rpow_neg_atTop hεthird).comp hχ
    have he := h.eventually (eventually_le_nhds hc)
    simpa only [neg_div] using he
  have hlo : Tendsto (fun i => C*χ i^(-(ε/3)/D)) l (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (((tendsto_rpow_neg_atTop (div_pos hεthird hD)).comp hχ).const_mul C)
  have hhi : Tendsto (fun i => K*χ i^(-q*(ε/3))) l (𝓝 0) := by
    simpa only [neg_mul, mul_zero] using
      (((tendsto_rpow_neg_atTop (mul_pos hq hεthird)).comp hχ).const_mul K)
  have hbound : ∀ᶠ i in l, (ν i).real {ω | X i ω ≤ χ i^(-(a+b)-ε)} ≤
      C*χ i^(-(ε/3)/D)+K*χ i^(-q*(ε/3)) := by
    filter_upwards [habsorb] with i hi
    exact lower_power_tail (ν i) (X i) (Z i) (Y i) (χ i) a b ε c q K C D
      (hχpos i) hc hq hi (hX i) (hZ i) (hpair i) (hintZ i) (hupperZ i) (hmean i) (hsmall i)
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound
    (by simpa using hlo.add hhi)

/-- The upper moment of X and the scalar-witness lower tail together
prove the full logarithmic exponent, without assuming a lower moment of
X or any small-ball estimate for a Banach-valued norm. -/
theorem logarithmic_exponent_tendsto_probability_zero (a b p ε c q KX KZ C D : ℝ)
    (hp : 0 < p) (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q) (hD : 0 < D)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i ω, 0 ≤ X i ω) (hZ : ∀ i ω, 0 ≤ Z i ω)
    (hpair : ∀ i ω, |Y i ω| ≤ X i ω*Z i ω)
    (hintX : ∀ i, Integrable (fun ω => X i ω^p) (ν i))
    (hupperX : ∀ i, (∫ ω, X i ω^p ∂ν i) ≤ KX*χ i^(-p*(a+b)))
    (hintZ : ∀ i, Integrable (fun ω => Z i ω^q) (ν i))
    (hupperZ : ∀ i, (∫ ω, Z i ω^q ∂ν i) ≤ KZ*χ i^(q*b))
    (hmean : ∀ i, c*χ i^(-a) ≤ |∫ z, Y i z ∂ν i|)
    (hsmall : ∀ i t, 0 < t →
      (ν i).real {ω | |Y i ω| ≤ t*|∫ z, Y i z ∂ν i|} ≤ C*t^(1/D)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |-Real.log (X i ω)/Real.log (χ i)-(a+b)|}) l (𝓝 0) := by
  have hχpos : ∀ i, 0 < χ i := fun i => lt_trans zero_lt_one (hχone i)
  have hlo := lower_power_tail_tendsto_zero ν l X Z Y χ a b ε c q KZ C D
    hε hc hq hD hχpos hχ hX hZ hpair hintZ hupperZ hmean hsmall
  have hupper : ∀ i, (ν i).real {ω | χ i^(-(a+b)+ε) < X i ω} ≤ KX*χ i^(-p*ε) := by
    intro i
    have h := PolynomialExponent.upper_power_tail (ν i) (X i) (χ i) p (p*(a+b)) ε KX
      (hχpos i) hp (hX i) (hintX i) (by simpa only [neg_mul] using hupperX i)
    have he : -(p*(a+b))/p+ε = -(a+b)+ε := by
      field_simp
      ring
    rwa [he] at h
  have hhi : Tendsto (fun i => (ν i).real {ω | χ i^(-(a+b)+ε) < X i ω}) l (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg) hupper
    simpa only [neg_mul, mul_zero] using
      (((tendsto_rpow_neg_atTop (mul_pos hp hε)).comp hχ).const_mul KX)
  have hbound : ∀ i, (ν i).real
      {ω | ε < |-Real.log (X i ω)/Real.log (χ i)-(a+b)|} ≤
      (ν i).real {ω | X i ω ≤ χ i^(-(a+b)-ε)}+
        (ν i).real {ω | χ i^(-(a+b)+ε) < X i ω} := by
    intro i
    have hs := PolynomialExponent.log_bad_subset_power_tails (X i) (χ i) 1 (a+b) ε (hχone i)
    simp only [div_one] at hs
    exact (measureReal_mono hs).trans (measureReal_union_le _ _)
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound (by simpa using hlo.add hhi)

end VaryingMeasures



#print axioms smallBall_at_mean_of_absolute_moment
#print axioms integrable_of_mean_lower
#print axioms primal_lower_subset
#print axioms lower_power_tail_with_constant
#print axioms lower_power_tail
#print axioms replica_witness_exponent
#print axioms lower_power_tail_tendsto_zero
#print axioms logarithmic_exponent_tendsto_probability_zero

end
end ReflectedEntropy.ScalarWitnessExponent
