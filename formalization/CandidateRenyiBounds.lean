import PurityEntropyAssembly
import RealMomentInterpolation

/-! # All positive Renyi orders for a normalized coefficient matrix

Finite Holder interpolation gives monotonicity on both sides of one.
The order-one value is the actual von Neumann entropy. No flat-spectrum
assumption is used in these deterministic comparisons.
-/
namespace ReflectedEntropy.CandidateRenyiBounds
noncomputable section
open Matrix MeasureTheory Filter FiniteRealReplica DensityEntropy ReflectedState
  VonNeumannMatrix VonNeumannEntropyAssembly
open scoped BigOperators Topology ComplexOrder
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {I : Type*} (s : Finset I) (eig : I → ℝ)

theorem moment_interpolation (he : ∀ i ∈ s, 0 < eig i)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    realMoment s eig ((1-θ)*a+θ*b) ≤
      realMoment s eig a ^ (1-θ) * realMoment s eig b ^ θ := by
  have H := weighted_moment_interpolation s (fun _ => 1) eig
    (fun _ _ => zero_le_one) (fun i hi => (he i hi).le) a b θ ha hb hθ hθ'
  simpa only [weightedRealMoment, one_mul, realMoment_eq_power_sum s eig _ he] using H

theorem renyi_mono_above_one (he : ∀ i ∈ s, 0 < eig i)
    (hs : ∑ i ∈ s, eig i = 1) (n k : ℝ) (hn : 1 < n) (hnk : n ≤ k) :
    renyiEntropy s eig k ≤ renyiEntropy s eig n := by
  have hk : 1 < k := hn.trans_le hnk
  have hne : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hs
  let θ := (n-1)/(k-1)
  have ht : 0 ≤ θ := (div_pos (sub_pos.mpr hn) (sub_pos.mpr hk)).le
  have ht' : θ ≤ 1 := (div_le_one (sub_pos.mpr hk)).mpr (by linarith)
  have hi : (1-θ)*1+θ*k=n := by
    dsimp [θ]
    field_simp [(sub_pos.mpr hk).ne']
    ring
  have H := moment_interpolation s eig he 1 k θ (by norm_num) (by linarith) ht ht'
  rw [hi, realMoment_one s eig he, hs, Real.one_rpow, one_mul] at H
  have HL := Real.log_le_log (realMoment_pos s eig n hne) H
  rw [Real.log_rpow (realMoment_pos s eig k hne)] at HL
  unfold renyiEntropy
  calc
    Real.log (realMoment s eig k)/(1-k) =
        (θ*Real.log (realMoment s eig k))/(1-n) := by
      dsimp [θ]
      field_simp [(sub_pos.mpr hk).ne', (sub_pos.mpr hn).ne',
        (sub_neg.mpr hk).ne, (sub_neg.mpr hn).ne]
      ring
    _ ≤ _ := div_le_div_of_nonpos_of_le (by linarith) HL

theorem renyi_mono_below_one (he : ∀ i ∈ s, 0 < eig i)
    (hs : ∑ i ∈ s, eig i = 1) (n k : ℝ) (hn : 0 < n) (hn' : n < 1) (hk : 1 < k) :
    renyiEntropy s eig k ≤ renyiEntropy s eig n := by
  have hne : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hs
  let θ := (1-n)/(k-n)
  have hkn : 0 < k-n := by linarith
  have ht : 0 ≤ θ := (div_pos (sub_pos.mpr hn') hkn).le
  have ht' : θ ≤ 1 := (div_le_one hkn).mpr (by linarith)
  have hi : (1-θ)*n+θ*k=1 := by dsimp [θ]; field_simp; ring
  have H := moment_interpolation s eig he n k θ hn.le (by linarith) ht ht'
  rw [hi, realMoment_one s eig he, hs] at H
  have HL := Real.log_le_log (by norm_num : (0 : ℝ)<1) H
  rw [Real.log_one, Real.log_mul
    (Real.rpow_pos_of_pos (realMoment_pos s eig n hne) _).ne'
    (Real.rpow_pos_of_pos (realMoment_pos s eig k hne) _).ne',
    Real.log_rpow (realMoment_pos s eig n hne),
    Real.log_rpow (realMoment_pos s eig k hne)] at HL
  have HM : 0 ≤ (k-1)*Real.log (realMoment s eig n)+
      (1-n)*Real.log (realMoment s eig k) := by
    have HM := mul_nonneg HL hkn.le
    have hid : ((1-θ)*Real.log (realMoment s eig n)+
        θ*Real.log (realMoment s eig k))*(k-n) =
        (k-1)*Real.log (realMoment s eig n)+(1-n)*Real.log (realMoment s eig k) := by
      dsimp [θ]
      field_simp
    rwa [hid] at HM
  unfold renyiEntropy
  apply (le_div_iff₀ (sub_pos.mpr hn')).mpr
  apply (mul_le_mul_left (sub_pos.mpr hk)).mp
  have hid : (k-1)*(Real.log (realMoment s eig k)/(1-k)*(1-n)) =
      -(1-n)*Real.log (realMoment s eig k) := by
    field_simp [(sub_neg.mpr hk).ne]
    ring
  rw [hid]
  linarith

theorem renyi_bounds_below_one (he : ∀ i ∈ s, 0 < eig i)
    (hs : ∑ i ∈ s, eig i = 1) (n : ℝ) (hn : 0 < n) (hn' : n < 1) :
    0 ≤ renyiEntropy s eig n ∧ renyiEntropy s eig n ≤ Real.log (s.card : ℝ) := by
  have hne : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hs
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hne.card_pos
  have H := moment_interpolation s eig he 0 1 n (by norm_num) (by norm_num) hn.le hn'.le
  have hi : (1-n)*0+n*1=n := by ring
  have hz : realMoment s eig 0=(s.card : ℝ) := by simp [realMoment]
  rw [hi, hz, realMoment_one s eig he, hs, Real.one_rpow, mul_one] at H
  have HL := Real.log_le_log (realMoment_pos s eig n hne) H
  rw [Real.log_rpow hc] at HL
  have Hone : 1 ≤ realMoment s eig n := by
    rw [realMoment_eq_power_sum s eig n he, ← hs]
    apply Finset.sum_le_sum
    intro i hi
    exact Real.self_le_rpow_of_le_one (he i hi).le
      (eigenvalue_le_one s eig (fun j hj => (he j hj).le) hs i hi) hn'.le
  unfold renyiEntropy
  exact ⟨div_nonneg (Real.log_nonneg Hone) (sub_pos.mpr hn').le,
    (div_le_iff₀ (sub_pos.mpr hn')).mpr (by nlinarith)⟩

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- The actual entropy, including the separately defined order-one value. -/
def entropy (C : Matrix A B ℂ) (n : ℝ) : ℝ :=
  if n=1 then DensityEntropy.vonNeumann C else DensityEntropy.renyi C n

theorem entropy_zero (n : ℝ) (hn : 0<n) : entropy (0 : Matrix A B ℂ) n=0 := by
  simp [entropy, vonNeumann_zero, PhysicalMatrixEntropy.renyi_zero n hn]

theorem entropy_nonneg (C : Matrix A B ℂ) (n : ℝ) (hn : 0<n) : 0≤entropy C n := by
  by_cases hC : C=0
  · simp [hC, entropy_zero n hn]
  by_cases hn1 : n=1
  · simp only [entropy, if_pos hn1]
    exact (marginal_vonNeumann_bounds C hC).1
  · simp only [entropy, if_neg hn1]
    rcases lt_or_gt_of_ne hn1 with h | h
    · exact (renyi_bounds_below_one _ _ (positiveSpectrum_pos C)
        (positiveSpectrum_sum C hC) n hn h).1
    · exact (marginal_renyi_bounds C hC n h).1

theorem entropy_le_log_rank (C : Matrix A B ℂ) (hC : C≠0) (n : ℝ) (hn : 0<n) :
    entropy C n ≤ Real.log ((marginal C).rank : ℝ) := by
  by_cases hn1 : n=1
  · simp only [entropy, if_pos hn1]
    exact marginal_vonNeumann_le_log_rank C hC
  · simp only [entropy, if_neg hn1]
    rcases lt_or_gt_of_ne hn1 with h | h
    · rw [← positiveSpectrum_card_eq_rank C]
      exact (renyi_bounds_below_one _ _ (positiveSpectrum_pos C)
        (positiveSpectrum_sum C hC) n hn h).2
    · exact marginal_renyi_le_log_rank C hC n h

theorem integer_entropy_lower (C : Matrix A B ℂ) (n k : ℝ)
    (hn : 0<n) (hk : 2≤k) (hnk : n≤k) :
    DensityEntropy.renyi C k ≤ entropy C n := by
  by_cases hC : C=0
  · simp [hC, entropy_zero n hn, PhysicalMatrixEntropy.renyi_zero k (by linarith)]
  by_cases hn1 : n=1
  · simp only [entropy, if_pos hn1]
    exact (renyi_mono_above_one _ _ (positiveSpectrum_pos C)
      (positiveSpectrum_sum C hC) 2 k (by norm_num) hk).trans (renyi_two_le_vonNeumann C hC)
  · simp only [entropy, if_neg hn1, DensityEntropy.renyi]
    rcases lt_or_gt_of_ne hn1 with h | h
    · exact renyi_mono_below_one _ _ (positiveSpectrum_pos C)
        (positiveSpectrum_sum C hC) n k hn h (by linarith)
    · exact renyi_mono_above_one _ _ (positiveSpectrum_pos C)
        (positiveSpectrum_sum C hC) n k h hnk

theorem measurable_entropy (n : ℝ) (hn : 0<n) :
    Measurable (fun C : Matrix A B ℂ => entropy C n) := by
  by_cases hn1 : n=1
  · simp only [entropy, if_pos hn1]
    exact measurable_vonNeumann
  · simp only [entropy, if_neg hn1]
    have H := MatrixCFCMeasurable.measurable_purification_power
      (marginal : Matrix A B ℂ → Matrix A A ℂ) measurable_marginal
      (fun C => (marginal_posSemidef C).isHermitian) n hn.le
    have HT : Measurable (fun C : Matrix A B ℂ =>
        (Matrix.trace (cfc (fun x : ℝ => x^n) (marginal C))).re) := by
      exact Complex.continuous_re.measurable.comp
        (Finset.measurable_sum _ (fun i _ =>
          (measurable_pi_apply i).comp ((measurable_pi_apply i).comp H)))
    have HE (C : Matrix A B ℂ) : DensityEntropy.renyi C n =
        Real.log ((Matrix.trace (cfc (fun x : ℝ => x^n) (marginal C))).re)/(1-n) := by
      rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace C n hn]
    simp_rw [HE]
    exact HT.log.div_const _

theorem entropy_coefficient_bounds (C : Matrix A B ℂ) (n χ d : ℝ)
    (hn : 0<n) (hχ : 1<χ) (hd : 0≤d) (hrank : (C.rank : ℝ)≤χ^d) :
    0≤entropy C n/Real.log χ ∧ entropy C n/Real.log χ≤d := by
  refine ⟨div_nonneg (entropy_nonneg C n hn) (Real.log_pos hχ).le, ?_⟩
  by_cases hC : C=0
  · simpa [hC, entropy_zero n hn] using hd
  have hp : (0 : ℝ)<(marginal C).rank := by
    rw [← positiveSpectrum_card_eq_rank C]
    exact_mod_cast (positiveSpectrum_nonempty C hC).card_pos
  have hmr : ((marginal C).rank : ℝ) ≤ (C.rank : ℝ) := by
    exact_mod_cast marginal_rank_le C
  have hr : ((marginal C).rank : ℝ) ≤ χ^d := hmr.trans hrank
  apply (div_le_iff₀ (Real.log_pos hχ)).mpr
  exact (entropy_le_log_rank C hC n hn).trans
    ((Real.log_le_log hp hr).trans_eq (Real.log_rpow (zero_lt_one.trans hχ) d))

#print axioms moment_interpolation
#print axioms renyi_mono_above_one
#print axioms renyi_mono_below_one
#print axioms renyi_bounds_below_one
#print axioms entropy_zero
#print axioms entropy_nonneg
#print axioms entropy_le_log_rank
#print axioms integer_entropy_lower
#print axioms measurable_entropy
#print axioms entropy_coefficient_bounds
end
end ReflectedEntropy.CandidateRenyiBounds
