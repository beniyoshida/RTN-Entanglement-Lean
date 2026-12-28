import EPEntropyLowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace EntanglementOfPurification.Lower
noncomputable section
open Filter Real Overlap
open scoped Topology
set_option maxHeartbeats 800000

def trunc (D q : ℝ) := ⌊D ^ q⌋₊

theorem trunc_log (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun D : ℝ => log ((trunc D q : ℝ) + 1) / log D) atTop (𝓝 q) := by
  have hu : Tendsto (fun D : ℝ => q + log 2 / log D) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add
      ((tendsto_const_nhds (x := log 2)).div_atTop Real.tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
    have hd := zero_lt_one.trans hD
    rw [le_div_iff₀ (log_pos hD), ← Real.log_rpow hd]
    exact Real.log_le_log (rpow_pos_of_pos hd _) (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
    have hd := zero_lt_one.trans hD
    have hk : (trunc D q : ℝ) ≤ D ^ q := Nat.floor_le (by positivity)
    have hx : (trunc D q : ℝ) + 1 ≤ D ^ q * 2 := by linarith [one_le_rpow hD.le hq]
    rw [div_le_iff₀ (log_pos hD), add_mul, div_mul_cancel₀ _ (log_pos hD).ne',
      ← Real.log_rpow hd, ← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) hx

theorem log_sq_decay (a : ℝ) (ha : 0 < a) :
    Tendsto (fun D : ℝ => log D ^ 2 * D ^ (-a)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (half_pos ha)).tendsto_div_nhds_zero.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hd
  rw [div_pow, ← Real.rpow_mul_natCast hd.le, Real.rpow_neg hd.le, div_eq_mul_inv]
  norm_num

def coeff (p q : ℝ) := 1 + (p+q) / log 2

theorem blocks (D p q : ℝ) (hd : 1 < D) (hl : 1 ≤ log D) (hq : 0 ≤ q)
    (m : ℕ) (hm : (m : ℝ) = D ^ p) :
    (L (m * trunc D q) : ℝ) ≤ coeff p q * log D := by
  have hp := zero_lt_one.trans hd
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  let k := trunc D q
  by_cases hz : m * k = 0
  · change (Nat.clog 2 (m*k+1) : ℝ) ≤ _
    rw [hz, zero_add, Nat.clog_one_right, Nat.cast_zero]
    have hpp : 0 ≤ p := by
      have h : (0 : ℝ) < m := hm.symm ▸ rpow_pos_of_pos hp _
      have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by exact_mod_cast h)
      rw [hm] at hm'
      by_contra! hn
      exact (not_lt_of_ge hm') (Real.rpow_lt_one_of_one_lt_of_neg hd hn)
    unfold coeff
    exact mul_nonneg (by positivity) (log_pos hd).le
  have hpow : (2 : ℝ) ^ (L (m*k) - 1) ≤ D ^ (p+q) := by
    have h : 2 ^ (L (m*k) - 1) ≤ m*k :=
      Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self (by decide) (by omega))
    rw [Real.rpow_add hp, ← hm]
    exact (show (2 : ℝ) ^ (L (m*k)-1) ≤ (m:ℝ)*k by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_rpow hp] at h
  have hu : (L (m*k) : ℝ) ≤ ((L (m*k)-1 : ℕ) : ℝ) + (1:ℝ) := by exact_mod_cast (show L (m*k) ≤ L (m*k)-1+1 by omega)
  change (L (m*k) : ℝ) ≤ _
  rw [coeff, add_mul, one_mul, div_mul_eq_mul_div]
  linarith [(le_div_iff₀ h2).mpr h]

theorem scaled_term (D Γ ε c t h : ℝ) (hd : 1 < D) (hc : 0 < c)
    (_ht : 0 ≤ t) (ht' : t ≤ 1/2) (hh : h ≤ √c * D ^ (-Γ + ε/2)) :
    (trunc D (Γ-ε) : ℝ) * h * √((1+t)^2 / (c*(1-t)^2)) ≤ 3 * D ^ (-(ε/2)) := by
  have hp := zero_lt_one.trans hd
  have hs : √c * √((1+t)^2 / (c*(1-t)^2)) ≤ 3 := by
    rw [← Real.sqrt_mul hc.le, ← mul_div_assoc, mul_div_mul_left _ _ hc.ne',
      Real.sqrt_le_iff]
    refine ⟨by norm_num, (div_le_iff₀ (pow_pos (by linarith : 0 < 1-t) 2)).mpr ?_⟩
    nlinarith [sq_nonneg (1/2-t)]
  have hk : (trunc D (Γ-ε) : ℝ) ≤ D ^ (Γ-ε) := Nat.floor_le (by positivity)
  calc
    _ ≤ D ^ (Γ-ε) * (√c * D ^ (-Γ + ε/2)) * √((1+t)^2 / (c*(1-t)^2)) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
        (mul_le_mul_of_nonneg_right hk (by positivity))) (by positivity)
    _ = (√c * √((1+t)^2 / (c*(1-t)^2))) * (D ^ (Γ-ε) * D ^ (-Γ+ε/2)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp, show Γ-ε + (-Γ+ε/2) = -(ε/2) by ring]
      exact mul_le_mul_of_nonneg_right hs (by positivity)


def envelope (p r q α δ ζ n D : ℝ) :=
  coeff p q * coeff r q * (log D ^ 2 * D ^ (-α) +
    n * (log D ^ 2 * D ^ (-δ)) + 27 * (log D ^ 2 * D ^ (-ζ)))

theorem envelope_limit (p r q α δ ζ n : ℝ) (ha : 0 < α) (hd : 0 < δ) (hz : 0 < ζ) :
    Tendsto (envelope p r q α δ ζ n) atTop (𝓝 0) := by
  simpa only [mul_zero, add_zero] using
    (((log_sq_decay α ha).add ((log_sq_decay δ hd).const_mul n)).add
      ((log_sq_decay ζ hz).const_mul 27)).const_mul (coeff p q * coeff r q)

theorem loss_le (D p r Γ ε α δ n c h : ℝ) (m b : ℕ)
    (hd : 1 < D) (hl : 1 ≤ log D) (hq : ε ≤ Γ)
    (hm : (m : ℝ) = D ^ p) (hb : (b : ℝ) = D ^ r)
    (hn : 0 ≤ n) (hc : 0 < c) (ht : D ^ (-α) ≤ 1/2)
    (hh : h ≤ √c * D ^ (-Γ + ε/2)) :
    let k := trunc D (Γ-ε)
    let t := D ^ (-α)
    (L (m*k) : ℝ) * L (b*k) * (t + n * D ^ (-δ) +
      9 * (k : ℝ) * h * √((1+t)^2 / (c*(1-t)^2))) ≤
      envelope p r (Γ-ε) α δ (ε/2) n D := by
  have hp := zero_lt_one.trans hd
  have ha := blocks D p (Γ-ε) hd hl (sub_nonneg.mpr hq) m hm
  have hr := blocks D r (Γ-ε) hd hl (sub_nonneg.mpr hq) b hb
  have hs := scaled_term D Γ ε c (D ^ (-α)) h hd hc (by positivity) ht hh
  dsimp only
  refine (mul_le_mul_of_nonneg_left
    (show _ ≤ D ^ (-α) + n * D ^ (-δ) + 27 * D ^ (-(ε/2)) from
      add_le_add le_rfl (by linarith only [hs])) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul ha hr (by positivity)
    (le_trans (by positivity) ha)) (by positivity)).trans_eq ?_
  unfold envelope
  ring

theorem eventual_lower (p r Γ ε α δ n η : ℝ) (ha : 0 < α) (hd : 0 < δ)
    (he : 0 < ε) (hq : ε ≤ Γ) (hη : ε < η) :
    ∀ᶠ D : ℝ in atTop, 1 ≤ log D ∧ D ^ (-α) ≤ 1/2 ∧
      (Γ-η) * log D ≤ (1-envelope p r (Γ-ε) α δ (ε/2) n D) *
        log ((trunc D (Γ-ε) : ℝ)+1) := by
  have h : Tendsto (fun D : ℝ => (1-envelope p r (Γ-ε) α δ (ε/2) n D) *
      (log ((trunc D (Γ-ε) : ℝ)+1) / log D)) atTop (𝓝 (Γ-ε)) := by
    simpa using ((envelope_limit p r (Γ-ε) α δ (ε/2) n ha hd
      (half_pos he)).const_sub 1).mul (trunc_log (Γ-ε) (sub_nonneg.mpr hq))
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_neg_atTop ha).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    h.eventually (le_mem_nhds (by linarith : Γ-η < Γ-ε))] with D hl ht hu
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < log D)] at hu
  exact ⟨hl,ht,hu⟩
end
end EntanglementOfPurification.Lower

