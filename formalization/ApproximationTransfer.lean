import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring norm exponents through a smaller approximation error

For actual functions into a normed additive group, the reverse triangle
inequality controls their norm ratio. An error that is negligible relative
to the comparison norm forces the ratio to one, and therefore transfers
negative logarithmic exponents. These are deterministic filter theorems;
convergence in probability and the RTN error estimate remain separate inputs.
-/

namespace ReflectedEntropy.ApproximationTransfer

open Filter Topology

variable {J E : Type*} [NormedAddCommGroup E] {l : Filter J}
    {X Y : J → E} {error scale : J → ℝ}

/-- The reverse triangle inequality gives relative upper and lower bounds
for the actual norms, using only an upper bound on the approximation error. -/
theorem norm_ratio_bounds (x y : E) (error : ℝ)
    (hy : 0 < ‖y‖) (herror : ‖x - y‖ ≤ error) :
    1 - error / ‖y‖ ≤ ‖x‖ / ‖y‖ ∧
      ‖x‖ / ‖y‖ ≤ 1 + error / ‖y‖ := by
  have hdiff := (abs_le.mp ((abs_norm_sub_norm_le x y).trans herror))
  constructor
  · rw [le_div_iff₀ hy, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hy)]
    linarith [hdiff.1]
  · rw [div_le_iff₀ hy, add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hy)]
    linarith [hdiff.2]

/-- Relative approximation error tending to zero forces the norm ratio to one. -/
theorem norm_ratio_tendsto_one
    (hY : ∀ᶠ k in l, 0 < ‖Y k‖)
    (herror : ∀ᶠ k in l, ‖X k - Y k‖ ≤ error k)
    (hsmall : Tendsto (fun k => error k / ‖Y k‖) l (𝓝 0)) :
    Tendsto (fun k => ‖X k‖ / ‖Y k‖) l (𝓝 1) := by
  have hlo : ∀ᶠ k in l, 1 - error k / ‖Y k‖ ≤ ‖X k‖ / ‖Y k‖ := by
    filter_upwards [hY, herror] with k hk he
    exact (norm_ratio_bounds (X k) (Y k) (error k) hk he).1
  have hhi : ∀ᶠ k in l, ‖X k‖ / ‖Y k‖ ≤ 1 + error k / ‖Y k‖ := by
    filter_upwards [hY, herror] with k hk he
    exact (norm_ratio_bounds (X k) (Y k) (error k) hk he).2
  have hlow : Tendsto (fun k => 1 - error k / ‖Y k‖) l (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hsmall
  have hhigh : Tendsto (fun k => 1 + error k / ‖Y k‖) l (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hsmall
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh hlo hhi

/-- The approximating norm is eventually positive as well. -/
theorem approximating_norm_eventually_pos
    (hY : ∀ᶠ k in l, 0 < ‖Y k‖)
    (herror : ∀ᶠ k in l, ‖X k - Y k‖ ≤ error k)
    (hsmall : Tendsto (fun k => error k / ‖Y k‖) l (𝓝 0)) :
    ∀ᶠ k in l, 0 < ‖X k‖ := by
  have hratio := norm_ratio_tendsto_one hY herror hsmall
  have hpos : ∀ᶠ k in l, 0 < ‖X k‖ / ‖Y k‖ :=
    hratio.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hY, hpos] with k hy hr
  simpa using (lt_div_iff₀ hy).mp hr

/-- The logarithmic norms differ by a quantity tending to zero. -/
theorem log_norm_difference_tendsto_zero
    (hY : ∀ᶠ k in l, 0 < ‖Y k‖)
    (herror : ∀ᶠ k in l, ‖X k - Y k‖ ≤ error k)
    (hsmall : Tendsto (fun k => error k / ‖Y k‖) l (𝓝 0)) :
    Tendsto (fun k => Real.log ‖X k‖ - Real.log ‖Y k‖) l (𝓝 0) := by
  have hratio := norm_ratio_tendsto_one hY herror hsmall
  have hX := approximating_norm_eventually_pos hY herror hsmall
  have hlog : Tendsto (fun k => Real.log (‖X k‖ / ‖Y k‖)) l (𝓝 0) := by
    simpa using hratio.log one_ne_zero
  have hid : ∀ᶠ k in l,
      Real.log (‖X k‖ / ‖Y k‖) = Real.log ‖X k‖ - Real.log ‖Y k‖ := by
    filter_upwards [hX, hY] with k hx hy
    exact Real.log_div (ne_of_gt hx) (ne_of_gt hy)
  exact (tendsto_congr' hid).mp hlog

/-- A smaller norm approximation error preserves the negative logarithmic
exponent under any divergent positive scale. -/
theorem log_exponent_transfer (F : ℝ)
    (hY : ∀ᶠ k in l, 0 < ‖Y k‖)
    (herror : ∀ᶠ k in l, ‖X k - Y k‖ ≤ error k)
    (hsmall : Tendsto (fun k => error k / ‖Y k‖) l (𝓝 0))
    (hscale : Tendsto scale l atTop)
    (hF : Tendsto (fun k => -Real.log ‖Y k‖ / scale k) l (𝓝 F)) :
    Tendsto (fun k => -Real.log ‖X k‖ / scale k) l (𝓝 F) := by
  have hdiff := (log_norm_difference_tendsto_zero hY herror hsmall).neg
  have hcorr : Tendsto
      (fun k => -(Real.log ‖X k‖ - Real.log ‖Y k‖) / scale k) l (𝓝 0) :=
    hdiff.div_atTop hscale
  have hsum : Tendsto
      (fun k => -Real.log ‖Y k‖ / scale k +
        -(Real.log ‖X k‖ - Real.log ‖Y k‖) / scale k) l (𝓝 F) := by
    simpa using hF.add hcorr
  have hid : (fun k => -Real.log ‖Y k‖ / scale k +
      -(Real.log ‖X k‖ - Real.log ‖Y k‖) / scale k) =
      (fun k => -Real.log ‖X k‖ / scale k) := by
    funext k
    ring
  rwa [hid] at hsum

/-- Specialization to the tensor-network scale log χ. -/
theorem logarithmic_base_exponent_transfer (χ : J → ℝ) (F : ℝ)
    (hY : ∀ᶠ k in l, 0 < ‖Y k‖)
    (herror : ∀ᶠ k in l, ‖X k - Y k‖ ≤ error k)
    (hsmall : Tendsto (fun k => error k / ‖Y k‖) l (𝓝 0))
    (hχ : Tendsto χ l atTop)
    (hF : Tendsto (fun k => -Real.log ‖Y k‖ / Real.log (χ k)) l (𝓝 F)) :
    Tendsto (fun k => -Real.log ‖X k‖ / Real.log (χ k)) l (𝓝 F) := by
  exact log_exponent_transfer F hY herror hsmall
    (Real.tendsto_log_atTop.comp hχ) hF

/-- An error decaying with a strictly larger power than the known target
norm exponent is negligible relative to that norm. This checks the choice of
polynomial approximation degree used by the continuation argument. -/
theorem power_error_relative_tendsto_zero (χ : J → ℝ) (F β C : ℝ)
    (hC : 0 ≤ C) (hβ : F < β)
    (hY : ∀ᶠ k in l, 0 < ‖Y k‖)
    (hχ : Tendsto χ l atTop)
    (herror : ∀ᶠ k in l, ‖X k - Y k‖ ≤ C * χ k ^ (-β))
    (hF : Tendsto (fun k => -Real.log ‖Y k‖ / Real.log (χ k)) l (𝓝 F)) :
    Tendsto (fun k => ‖X k - Y k‖ / ‖Y k‖) l (𝓝 0) := by
  let mid : ℝ := (F + β) / 2
  have hmid : F < mid := by dsimp [mid]; linarith
  have hdecay : 0 < β - mid := by dsimp [mid]; linarith
  have hχone : ∀ᶠ k in l, 1 < χ k := hχ.eventually (eventually_gt_atTop 1)
  have hnormlower : ∀ᶠ k in l, χ k ^ (-mid) ≤ ‖Y k‖ := by
    filter_upwards [hY, hχone, hF.eventually (eventually_lt_nhds hmid)] with k hy hx hf
    have hx0 : 0 < χ k := by linarith
    have hlogx : 0 < Real.log (χ k) := Real.log_pos hx
    have hf' := (div_lt_iff₀ hlogx).mp hf
    have hlogs : Real.log (χ k ^ (-mid)) < Real.log ‖Y k‖ := by
      rw [Real.log_rpow hx0]
      nlinarith
    exact le_of_lt ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 _) hy).mp hlogs)
  have hupper : ∀ᶠ k in l,
      ‖X k - Y k‖ / ‖Y k‖ ≤ C * χ k ^ (-(β - mid)) := by
    filter_upwards [hY, hχone, hnormlower, herror] with k hy hx hlower he
    have hx0 : 0 < χ k := by linarith
    have hpower : 0 < χ k ^ (-mid) := Real.rpow_pos_of_pos hx0 _
    calc
      ‖X k - Y k‖ / ‖Y k‖ ≤ (C * χ k ^ (-β)) / ‖Y k‖ :=
        div_le_div_of_nonneg_right he (le_of_lt hy)
      _ ≤ (C * χ k ^ (-β)) / (χ k ^ (-mid)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hx0) _)) hpower hlower
      _ = C * χ k ^ (-β - (-mid)) := by
        rw [Real.rpow_sub hx0]
        ring
      _ = C * χ k ^ (-(β - mid)) := by
        congr 2
        ring
  have hpower : Tendsto (fun k => C * χ k ^ (-(β - mid))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hdecay).comp hχ)
  exact squeeze_zero' (Eventually.of_forall (fun k => div_nonneg (norm_nonneg _) (norm_nonneg _)))
    hupper hpower

/-- A strictly faster power-law approximation error preserves the target
norm exponent, without assuming the relative-error conclusion separately. -/
theorem power_approximation_exponent_transfer (χ : J → ℝ) (F β C : ℝ)
    (hC : 0 ≤ C) (hβ : F < β)
    (hY : ∀ᶠ k in l, 0 < ‖Y k‖)
    (hχ : Tendsto χ l atTop)
    (herror : ∀ᶠ k in l, ‖X k - Y k‖ ≤ C * χ k ^ (-β))
    (hF : Tendsto (fun k => -Real.log ‖Y k‖ / Real.log (χ k)) l (𝓝 F)) :
    Tendsto (fun k => -Real.log ‖X k‖ / Real.log (χ k)) l (𝓝 F) := by
  have hsmall := power_error_relative_tendsto_zero χ F β C hC hβ hY hχ herror hF
  exact logarithmic_base_exponent_transfer χ F hY
    (Eventually.of_forall (fun _ => le_rfl)) hsmall hχ hF

#print axioms norm_ratio_bounds
#print axioms norm_ratio_tendsto_one
#print axioms approximating_norm_eventually_pos
#print axioms log_norm_difference_tendsto_zero
#print axioms log_exponent_transfer
#print axioms logarithmic_base_exponent_transfer
#print axioms power_error_relative_tendsto_zero
#print axioms power_approximation_exponent_transfer

end ReflectedEntropy.ApproximationTransfer
