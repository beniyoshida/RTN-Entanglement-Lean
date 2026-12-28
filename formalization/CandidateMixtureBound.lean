import CandidateEffectiveDescription
import MomentTail

/-! # Quantitative mean trace distance from a mean-square purification error

This estimate applies in particular to the block-column positive mixture.
It includes zero coefficients and needs no inverse norm moment.
-/
namespace ReflectedEntropy.CandidateMixtureBound
noncomputable section
open Matrix MeasureTheory ReflectedState SchattenInequalities GramTraceDistance
  EntropyContinuity CandidateEffectiveDescription
open scoped BigOperators ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {A B : Type*} [Fintype A] [Fintype B]

theorem normalized_norm_le_one (C : Matrix A B ℂ) :
    frobeniusNorm (GramTraceDistance.normalizedCoefficient C)≤1 := by
  by_cases h : C=0
  · simp [GramTraceDistance.normalizedCoefficient, h, frobeniusNorm, frobeniusSq]
  · exact (normalizedCoefficient_frobeniusNorm C h).le

theorem marginal_distance_le_four (C D : Matrix A B ℂ) :
    hermitianTraceNorm (marginal C-marginal D)≤4 := by
  rw [← normalizedCoefficient_gram C, ← normalizedCoefficient_gram D]
  have H := gram_traceNorm_sub_le (GramTraceDistance.normalizedCoefficient C)
    (GramTraceDistance.normalizedCoefficient D)
  have ht : frobeniusNorm (GramTraceDistance.normalizedCoefficient C-
      GramTraceDistance.normalizedCoefficient D)≤2 := by
    have Ht := norm_sub_le (coefficientVector (GramTraceDistance.normalizedCoefficient C))
      (coefficientVector (GramTraceDistance.normalizedCoefficient D))
    rw [frobeniusNorm_eq_norm]
    apply Ht.trans
    rw [← frobeniusNorm_eq_norm, ← frobeniusNorm_eq_norm]
    have := add_le_add (normalized_norm_le_one C) (normalized_norm_le_one D)
    linarith
  have hs := add_le_add (normalized_norm_le_one C) (normalized_norm_le_one D)
  exact H.trans ((mul_le_mul hs ht (frobeniusNorm_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem marginal_relative_with_zero (C D : Matrix A B ℂ) (hD : D≠0) :
    hermitianTraceNorm (marginal C-marginal D)≤4*frobeniusNorm (C-D)/frobeniusNorm D := by
  by_cases hC : C=0
  · have hp : 0<frobeniusNorm D := Real.sqrt_pos.mpr ((frobeniusSq_pos_iff D).mpr hD)
    have he : frobeniusNorm (C-D)=frobeniusNorm D := by
      simp [hC, frobeniusNorm, frobeniusSq]
    rw [he, mul_div_cancel_right₀ _ hp.ne']
    exact marginal_distance_le_four C D
  · exact marginal_traceNorm_sub_le_relative C D hC hD

theorem measurable_traceNorm : Measurable (hermitianTraceNorm : Matrix A A ℂ → ℝ) := by
  have hc := MatrixCFCMeasurable.measurable_cfc (A:=A) (fun x : ℝ => |x|) continuous_abs
  change Measurable (fun D : Matrix A A ℂ => (∑ i, cfc (fun x : ℝ => |x|) D i i).re)
  exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ (fun i _ =>
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hc)))

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integral_sqrt_le (q : Ω → ℝ) (hq : Integrable q μ) (hn : ∀ x, 0≤q x) :
    (∫ x, Real.sqrt (q x) ∂μ)≤Real.sqrt (∫ x, q x ∂μ) := by
  have hs : Integrable (fun x => Real.sqrt (q x)) μ := by
    apply ((integrable_const (1 : ℝ)).add hq).mono'
      hq.aemeasurable.sqrt.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (q x)≤1+q x
    nlinarith [Real.sq_sqrt (hn x), sq_nonneg (Real.sqrt (q x)-1)]
  let m := ∫ x, Real.sqrt (q x) ∂μ
  have hi : Integrable (fun x => q x-2*m*Real.sqrt (q x)+m^2) μ :=
    (hq.sub (hs.const_mul (2*m))).add (integrable_const _)
  have hp : 0≤∫ x, q x-2*m*Real.sqrt (q x)+m^2 ∂μ := by
    apply integral_nonneg
    intro x
    change (0 : ℝ)≤q x-2*m*Real.sqrt (q x)+m^2
    nlinarith [Real.sq_sqrt (hn x), sq_nonneg (Real.sqrt (q x)-m)]
  have he := integral_add (f:=fun x => q x-2*m*Real.sqrt (q x))
    (g:=fun _ : Ω => m^2) (hq.sub (hs.const_mul (2*m))) (integrable_const (m^2))
  have he' := integral_sub (f:=q) (g:=fun x => 2*m*Real.sqrt (q x))
    hq (hs.const_mul (2*m))
  rw [he, he', integral_const_mul] at hp
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hp
  have hm : 0≤m := integral_nonneg (fun _ => Real.sqrt_nonneg _)
  have hQ : 0≤∫ x, q x ∂μ := integral_nonneg hn
  apply (Real.le_sqrt hm hQ).mpr
  dsimp only [m] at hp ⊢
  nlinarith

theorem mean_trace_distance (C D : Ω → Matrix A B ℂ)
    (hC : Measurable C) (hD : Measurable D)
    (hQ : Integrable (fun x => frobeniusSq (C x-D x)) μ)
    (hV : Integrable (fun x => (frobeniusSq (D x)-1)^2) μ) :
    (∫ x, hermitianTraceNorm (marginal (C x)-marginal (D x)) ∂μ)≤
      8*Real.sqrt (∫ x, frobeniusSq (C x-D x) ∂μ)+
        16*(∫ x, (frobeniusSq (D x)-1)^2 ∂μ) := by
  let q := fun x => frobeniusSq (C x-D x)
  let bad := {x | frobeniusSq (D x)<1/2}
  let t := fun x => hermitianTraceNorm (marginal (C x)-marginal (D x))
  have hsub : Measurable (fun x => marginal (C x)-marginal (D x)) := by
    apply measurable_pi_lambda
    intro a
    apply measurable_pi_lambda
    intro b
    exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (VonNeumannMatrix.measurable_marginal.comp hC))).sub
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        (VonNeumannMatrix.measurable_marginal.comp hD)))
  have hmT : Measurable t := measurable_traceNorm.comp hsub
  have ht0 (x) : 0≤t x := by
    dsimp only [t]
    rw [hermitianTraceNorm_eq_sum ((marginal_posSemidef (C x)).isHermitian.sub
      (marginal_posSemidef (D x)).isHermitian)]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hti : Integrable t μ := (integrable_const (4 : ℝ)).mono' hmT.aestronglyMeasurable
    (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ht0 x)]
      exact marginal_distance_le_four _ _))
  have hb : MeasurableSet bad := measurableSet_lt
    (PhysicalMatrixEntropy.measurable_frobeniusSq.comp hD) measurable_const
  have hs : Integrable (fun x => Real.sqrt (q x)) μ := by
    apply ((integrable_const (1 : ℝ)).add hQ).mono'
      hQ.aemeasurable.sqrt.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (q x)≤1+q x
    have he := Real.sq_sqrt (frobeniusSq_nonneg (C x-D x))
    change (Real.sqrt (q x))^2=q x at he
    nlinarith [sq_nonneg (Real.sqrt (q x)-1)]
  have hmajor : Integrable (fun x => 8*Real.sqrt (q x)+bad.indicator (fun _ => (4 : ℝ)) x) μ :=
    (hs.const_mul 8).add ((integrable_const _).indicator hb)
  have hpoint (x) : t x≤8*Real.sqrt (q x)+bad.indicator (fun _ => (4 : ℝ)) x := by
    by_cases hx : x∈bad
    · rw [Set.indicator_of_mem hx]
      have H := marginal_distance_le_four (C x) (D x)
      have hs0 := Real.sqrt_nonneg (q x)
      dsimp only [t]
      linarith
    · rw [Set.indicator_of_not_mem hx, add_zero]
      have hd : (1/2 : ℝ)≤frobeniusSq (D x) := le_of_not_gt hx
      have hnorm : (1/2 : ℝ)≤frobeniusNorm (D x) := by
        unfold frobeniusNorm
        nlinarith [Real.sqrt_nonneg (frobeniusSq (D x)), Real.sq_sqrt (frobeniusSq_nonneg (D x))]
      have hne : D x≠0 := (frobeniusSq_pos_iff _).mp (lt_of_lt_of_le (by norm_num) hd)
      exact (marginal_relative_with_zero (C x) (D x) hne).trans
        ((div_le_iff₀ (lt_of_lt_of_le (by norm_num) hnorm)).mpr (by
          change 4*Real.sqrt (q x)≤8*Real.sqrt (q x)*frobeniusNorm (D x)
          nlinarith [Real.sqrt_nonneg (q x)]))
  have hp := MomentTail.measure_gt_le_moment_div μ
    (fun x => |frobeniusSq (D x)-1|) 2 (1/2) (fun _ => abs_nonneg _)
    (by simpa only [sq_abs] using hV) (by norm_num)
  have hsubset : bad⊆{x | (1/2 : ℝ) < |frobeniusSq (D x)-1|} := by
    intro x hx
    change (1/2 : ℝ) < |frobeniusSq (D x)-1|
    change frobeniusSq (D x)<1/2 at hx
    rw [abs_of_neg (by linarith)]
    linarith
  have hbad : μ.real bad≤4*(∫ x, (frobeniusSq (D x)-1)^2 ∂μ) := by
    norm_num only [sq_abs, one_div, inv_pow, inv_inv, OfNat.ofNat_ne_zero,
      div_pow, one_pow] at hp
    apply (measureReal_mono (μ:=μ) hsubset (measure_ne_top _ _)).trans
    convert hp using 1
    ring
  calc
    _ ≤ ∫ x, 8*Real.sqrt (q x)+bad.indicator (fun _ => (4 : ℝ)) x ∂μ :=
      integral_mono hti hmajor hpoint
    _ = 8*(∫ x, Real.sqrt (q x) ∂μ)+4*μ.real bad := by
      rw [integral_add (hs.const_mul 8) ((integrable_const _).indicator hb), integral_const_mul,
        integral_indicator hb]
      simp [integral_const, Measure.real, mul_comm]
    _ ≤ _ := by
      have H := integral_sqrt_le μ q hQ (fun _ => frobeniusSq_nonneg _)
      nlinarith

#print axioms normalized_norm_le_one
#print axioms marginal_distance_le_four
#print axioms marginal_relative_with_zero
#print axioms measurable_traceNorm
#print axioms integral_sqrt_le
#print axioms mean_trace_distance
end
end ReflectedEntropy.CandidateMixtureBound
