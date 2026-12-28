import ScalarWitnessExponent

/-!
# Scalar witness exponents from uniform vanishing small-ball probabilities

The logarithmic limit only needs a vanishing mean-normalized scalar lower
tail. A quantitative Carbery--Wright power is unnecessary. The moment and
pairing hypotheses here remain explicit; this module does not assert their
network-specific proofs.
-/

namespace ReflectedEntropy.ScalarWitnessQualitative
noncomputable section
open MeasureTheory Filter Topology ScalarWitnessExponent

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem lower_tail_bound (X Z Y : Ω → ℝ) (χ a b η c q K : ℝ)
    (hχ : 0 < χ) (hq : 0 < q)
    (hX : ∀ ω, 0 ≤ X ω) (hZ : ∀ ω, 0 ≤ Z ω)
    (hpair : ∀ ω, |Y ω| ≤ X ω * Z ω)
    (hintZ : Integrable (fun ω => Z ω ^ q) μ)
    (hupperZ : (∫ ω, Z ω ^ q ∂μ) ≤ K * χ ^ (q * b))
    (hmean : c * χ ^ (-a) ≤ |∫ z, Y z ∂μ|) :
    μ.real {ω | X ω ≤ c * χ ^ (-(a + b) - 2 * η)} ≤
      μ.real {ω | |Y ω| ≤ χ ^ (-η) * |∫ z, Y z ∂μ|} + K * χ ^ (-q * η) := by
  have hscale : c * χ ^ (-(a+b)-2*η) * χ ^ (b+η) = χ ^ (-η) * (c * χ ^ (-a)) := by
    rw [mul_assoc, ← Real.rpow_add hχ, mul_left_comm (χ^(-η)) c,
      ← Real.rpow_add hχ]
    congr 2
    ring
  have hLW : c * χ ^ (-(a+b)-2*η) * χ ^ (b+η) ≤ χ ^ (-η) * |∫ z, Y z ∂μ| := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hχ.le _)
  have hs := primal_lower_subset X Z Y _ _ _ hX hZ hpair hLW
  have hmark := PolynomialExponent.upper_power_tail μ Z χ q (-q*b) η K hχ hq hZ hintZ
    (by simpa only [neg_mul, neg_neg] using hupperZ)
  have hexp : -(-q*b)/q+η = b+η := by field_simp
  rw [hexp] at hmark
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add_left hmark _))

section VaryingMeasures
variable {I : Type*} {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)]
    (ν : (i : I) → Measure (Ω' i)) [∀ i, IsFiniteMeasure (ν i)]
    (l : Filter I) (X Z Y : (i : I) → Ω' i → ℝ) (χ : I → ℝ)

theorem lower_power_tail_tendsto_zero (a b ε c q K : ℝ)
    (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q)
    (hχpos : ∀ i, 0 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i ω, 0 ≤ X i ω) (hZ : ∀ i ω, 0 ≤ Z i ω)
    (hpair : ∀ i ω, |Y i ω| ≤ X i ω * Z i ω)
    (hintZ : ∀ i, Integrable (fun ω => Z i ω ^ q) (ν i))
    (hupperZ : ∀ᶠ i in l, (∫ ω, Z i ω ^ q ∂ν i) ≤ K * χ i ^ (q*b))
    (hmean : ∀ᶠ i in l, c * χ i ^ (-a) ≤ |∫ z, Y i z ∂ν i|)
    (hsmall : Tendsto (fun i => (ν i).real
      {ω | |Y i ω| ≤ χ i ^ (-ε/3) * |∫ z, Y i z ∂ν i|}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real {ω | X i ω ≤ χ i ^ (-(a+b)-ε)}) l (𝓝 0) := by
  have hεthird : 0 < ε/3 := by positivity
  have habsorb : ∀ᶠ i in l, χ i ^ (-ε/3) ≤ c := by
    have h := (tendsto_rpow_neg_atTop hεthird).comp hχ
    simpa only [neg_div] using h.eventually (eventually_le_nhds hc)
  have hhi : Tendsto (fun i => K * χ i ^ (-q*(ε/3))) l (𝓝 0) := by
    simpa only [neg_mul, mul_zero] using
      (((tendsto_rpow_neg_atTop (mul_pos hq hεthird)).comp hχ).const_mul K)
  have hbound : ∀ᶠ i in l, (ν i).real {ω | X i ω ≤ χ i ^ (-(a+b)-ε)} ≤
      (ν i).real {ω | |Y i ω| ≤ χ i ^ (-ε/3) * |∫ z, Y i z ∂ν i|} +
        K * χ i ^ (-q*(ε/3)) := by
    filter_upwards [habsorb, hupperZ, hmean] with i hi hiZ himean
    have hthresh : χ i ^ (-(a+b)-ε) ≤ c * χ i ^ (-(a+b)-2*(ε/3)) := by
      calc
        _ = χ i ^ (-ε/3) * χ i ^ (-(a+b)-2*(ε/3)) := by
          rw [← Real.rpow_add (hχpos i)]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg (hχpos i).le _)
    exact (measureReal_mono (fun _ hω => hω.trans hthresh)).trans
      (by simpa only [neg_div] using (lower_tail_bound (ν i) (X i) (Z i) (Y i)
            (χ i) a b (ε/3) c q K (hχpos i) hq (hX i) (hZ i) (hpair i)
            (hintZ i) hiZ himean))
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound
    (by simpa using hsmall.add hhi)

theorem logarithmic_exponent_tendsto_probability_zero (a b p ε c q KX KZ : ℝ)
    (hp : 0 < p) (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hX : ∀ i ω, 0 ≤ X i ω) (hZ : ∀ i ω, 0 ≤ Z i ω)
    (hpair : ∀ i ω, |Y i ω| ≤ X i ω * Z i ω)
    (hintX : ∀ i, Integrable (fun ω => X i ω ^ p) (ν i))
    (hupperX : ∀ᶠ i in l, (∫ ω, X i ω ^ p ∂ν i) ≤ KX * χ i ^ (-p*(a+b)))
    (hintZ : ∀ i, Integrable (fun ω => Z i ω ^ q) (ν i))
    (hupperZ : ∀ᶠ i in l, (∫ ω, Z i ω ^ q ∂ν i) ≤ KZ * χ i ^ (q*b))
    (hmean : ∀ᶠ i in l, c * χ i ^ (-a) ≤ |∫ z, Y i z ∂ν i|)
    (hsmall : Tendsto (fun i => (ν i).real
      {ω | |Y i ω| ≤ χ i ^ (-ε/3) * |∫ z, Y i z ∂ν i|}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |-Real.log (X i ω)/Real.log (χ i)-(a+b)|}) l (𝓝 0) := by
  have hχpos : ∀ i, 0 < χ i := fun i => lt_trans zero_lt_one (hχone i)
  have hlo := lower_power_tail_tendsto_zero ν l X Z Y χ a b ε c q KZ
    hε hc hq hχpos hχ hX hZ hpair hintZ hupperZ hmean hsmall
  have hupper : ∀ᶠ i in l, (ν i).real {ω | χ i ^ (-(a+b)+ε) < X i ω} ≤ KX * χ i ^ (-p*ε) := by
    filter_upwards [hupperX] with i hi
    have h := PolynomialExponent.upper_power_tail (ν i) (X i) (χ i) p (p*(a+b)) ε KX
      (hχpos i) hp (hX i) (hintX i) (by simpa only [neg_mul] using hi)
    have he : -(p*(a+b))/p+ε = -(a+b)+ε := by field_simp; ring
    rwa [he] at h
  have hhi : Tendsto (fun i => (ν i).real {ω | χ i ^ (-(a+b)+ε) < X i ω}) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hupper
    simpa only [neg_mul, mul_zero] using
      (((tendsto_rpow_neg_atTop (mul_pos hp hε)).comp hχ).const_mul KX)
  have hbound : ∀ i, (ν i).real
      {ω | ε < |-Real.log (X i ω)/Real.log (χ i)-(a+b)|} ≤
      (ν i).real {ω | X i ω ≤ χ i ^ (-(a+b)-ε)} +
        (ν i).real {ω | χ i ^ (-(a+b)+ε) < X i ω} := by
    intro i
    have hs := PolynomialExponent.log_bad_subset_power_tails (X i) (χ i) 1 (a+b) ε (hχone i)
    simp only [div_one] at hs
    exact (measureReal_mono hs).trans (measureReal_union_le _ _)
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound (by simpa using hlo.add hhi)

end VaryingMeasures

#print axioms lower_tail_bound
#print axioms lower_power_tail_tendsto_zero
#print axioms logarithmic_exponent_tendsto_probability_zero

end
end ReflectedEntropy.ScalarWitnessQualitative
