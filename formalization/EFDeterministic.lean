import EFPreimage

/-! Deterministic entanglement-of-formation bound for a normalized Gram state. -/
namespace EntanglementOfFormation
noncomputable section
open Matrix ReflectedEntropy ReflectedState
open scoped ComplexOrder Matrix.L2OpNorm
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι]

/-- Tangent bound at the weighted mean, used only on the positive support. -/
private theorem average_bound (p t f : ι → ℝ) (k : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, p i = 1)
    (h : ∀ i, 0 < p i → 0 < k * (t i)^2 ∧ -Real.log (k * (t i)^2) ≤ f i) :
    -Real.log k - 2 * Real.log (∑ i, p i * t i) ≤ ∑ i, p i * f i := by
  let a := ∑ i, p i * t i
  have hpos (i : ι) (hi : 0 < p i) : 0 < t i := by
    refine (ht i).lt_of_ne ?_
    intro he
    have hb := (h i hi).1
    rw [← he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hb
    exact lt_irrefl _ hb
  have ha : 0 < a := by
    have hex : ∃ i, 0 < p i := by
      by_contra! he
      have hz : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (he i) (hp i))
      exact zero_ne_one (hz.symm.trans hs)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (ht j))
      ⟨i, Finset.mem_univ i, mul_pos hi (hpos i hi)⟩
  let b := -Real.log k - 2 * Real.log a
  calc
    _ = ∑ i, p i * ((b + 2) - 2 * (t i / a)) := by
      change b = _
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hs, one_mul]
      have he : ∑ i, p i * (2 * (t i / a)) = 2 := by
        calc
          _ = 2 * ((∑ i, p i * t i) / a) := by
            rw [Finset.sum_div, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = 2 := by rw [show ∑ i, p i * t i = a from rfl, div_self ha.ne', mul_one]
      rw [he, add_sub_cancel_right]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hp i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      obtain ⟨hk, hf⟩ := h i hi
      have ht' := hpos i hi
      have hk' : k ≠ 0 := left_ne_zero_of_mul hk.ne'
      rw [Real.log_mul hk' (pow_ne_zero _ ht'.ne'), Real.log_pow] at hf
      have hl := Real.log_le_sub_one_of_pos (div_pos ht' ha)
      rw [Real.log_div ht'.ne' ha.ne'] at hl
      dsimp [b]
      norm_num at hf
      linarith

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  (X : Matrix (A × B) C ℂ)

/-- Every finite ensemble satisfies the same rank-dependent lower bound. -/
theorem ensemble_entropy_bound {p : ι → ℝ} {F : ι → Matrix A B ℂ}
    (h : IsEnsemble (marginal X) p F) :
    -Real.log ‖K X‖ - 2 * Real.log ((X.rank : ℝ) / frobeniusSq X) ≤
      ∑ i, p i * pureEntropy (F i) := by
  obtain ⟨z, hz, hmean⟩ := ensemble_preimages h
  rw [← hmean]
  refine average_bound p (fun i => ‖(EuclideanSpace.equiv C ℂ).symm (z i)‖ ^ 2)
    (fun i => pureEntropy (F i)) ‖K X‖ h.nonneg (fun _ => sq_nonneg _) h.total ?_
  intro i hi
  have hn : frobeniusSq (coeff X (z i)) = 1 := by rw [hz i hi, h.unit]
  dsimp only
  rw [← hz i hi, ← pow_mul]
  exact ⟨lt_of_lt_of_le (purity_pos hn) (purity_le_opNorm X (z i)),
    entropy_of_unit_output X (z i) hn⟩

/-- No rank, flatness or probabilistic hypotheses. The marginal uses the
squared Frobenius norm of the original unnormalized amplitude. -/
theorem EF_lower_bound (hx : X ≠ 0) :
    -Real.log ‖K X‖ - 2 * Real.log ((X.rank : ℝ) / frobeniusSq X) ≤
      EF ((frobeniusSq X)⁻¹ • (X * Xᴴ)) := by
  obtain ⟨_, hp, ht⟩ := gram_state hx
  exact le_EF hp ht (fun _ _ _ h => ensemble_entropy_bound X h)

end
end EntanglementOfFormation

#print axioms EntanglementOfFormation.ensemble_entropy_bound
#print axioms EntanglementOfFormation.EF_lower_bound
