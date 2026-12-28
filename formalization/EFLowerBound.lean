import EFDeterministic

/-! Combine the deterministic convex-roof bound with raw norm estimates. -/
namespace EntanglementOfFormation
noncomputable section
open Matrix ReflectedEntropy ReflectedState
open scoped ComplexOrder Matrix.L2OpNorm
set_option maxHeartbeats 800000

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  (X : Matrix (A × B) C ℂ)

/-- A positive-weight ensemble member witnesses positive purity and a
strictly positive contribution to the mean squared preimage norm. -/
theorem K_rank_positive (hx : X ≠ 0) :
    0 < ‖K X‖ ∧ 0 < (X.rank : ℝ) / frobeniusSq X := by
  obtain ⟨_,hp,ht⟩ := gram_state hx
  obtain ⟨_,m,p,F,h,_⟩ := achievable_nonempty hp ht
  obtain ⟨z,hz,hm⟩ := ensemble_preimages h
  have hex : ∃ i, 0 < p i := by
    by_contra! he
    have hs : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (he i) (h.nonneg i)
    exact zero_ne_one (hs.symm.trans h.total)
  obtain ⟨i,hi⟩ := hex
  have hn : frobeniusSq (coeff X (z i)) = 1 := by rw [hz i hi, h.unit]
  have hk := (purity_pos hn).trans_le (purity_le_opNorm X (z i))
  have ht' : 0 < ‖(EuclideanSpace.equiv C ℂ).symm (z i)‖ := by
    apply (norm_nonneg _).lt_of_ne
    intro he
    rw [← he, zero_pow (by decide : 4 ≠ 0), mul_zero] at hk
    exact lt_irrefl _ hk
  refine ⟨pos_of_mul_pos_left hk (by positivity), ?_⟩
  rw [← hm]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h.nonneg j) (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos hi (pow_pos ht' _)⟩

theorem EF_raw_lower (D q T γ ξ : ℝ) (r : ℕ) (hD : 1 < D) (hq : 0 < q)
    (hz : q / 4 ≤ frobeniusSq X) (hr : (X.rank : ℝ) ≤ D ^ γ)
    (hk : ‖K X‖ ≤ q ^ 2 * D ^ (-(T + γ) + 2 * γ / (r : ℝ) + ξ)) :
    (T - γ - 2 * γ / (r : ℝ) - ξ) * Real.log D - 2 * Real.log 4 ≤
      EF (marginal X) := by
  have hd := zero_lt_one.trans hD
  have hz' := lt_of_lt_of_le (by positivity : 0 < q / 4) hz
  have hx := (frobeniusSq_pos_iff X).mp hz'
  obtain ⟨hp,ha⟩ := K_rank_positive X hx
  have h1 := Real.log_le_log hp hk
  have h2 := Real.log_le_log ha (div_le_div₀ (Real.rpow_nonneg hd.le _) hr (by positivity) hz)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hd] at h1
  rw [Real.log_div (Real.rpow_pos_of_pos hd γ).ne' (by positivity), Real.log_rpow hd,
    Real.log_div hq.ne' (by norm_num)] at h2
  refine le_trans ?_ (EF_lower_bound X hx)
  norm_num at h1
  linarith only [h1,h2]

end
end EntanglementOfFormation
