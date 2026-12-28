import EPSchmidtTruncation
import EntropyContinuity

/-! # Deterministic purification entropy lower bound (Lemma 7)

The entropy and final logarithm use natural logs. Divide both sides by
Real.log 2 to measure entropy in bits. The integer block counts L stay unchanged.
-/
namespace EntanglementOfPurification.Schmidt
noncomputable section
open Matrix Finset ReflectedEntropy.ReflectedState ReflectedEntropy.SchattenInequalities
open ReflectedEntropy.SingularValueMoments ReflectedEntropy.SchattenBasis
open ReflectedEntropy.Realignment
open EntanglementOfPurification.Realignment EntanglementOfPurification.AncillarySupport
open EntanglementOfPurification.Overlap
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.L2OpNorm

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  {M : Matrix (A × B) (A' × B') ℂ}
open ReflectedEntropy.FiniteRealReplica ReflectedEntropy.EntropyContinuity

section Scalar
variable {n : ℕ} {s : Fin n → ℝ}

/-- An entry outside the first k is bounded by the reciprocal of k+1. -/
theorem tail_entry (hs : ∀ i, 0 ≤ s i) (hd : Antitone s) (hn : ∑ i, s i = 1)
    {k : ℕ} {i : Fin n} (hi : k ≤ i.val) :
    s i ≤ ((k : ℝ) + 1)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ ((i.val : ℝ) + 1) * s i :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hi 1) (hs i)
    _ = ∑ _j ∈ Iic i, s i := by
      rw [sum_const, nsmul_eq_mul, Fin.card_Iic, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ j ∈ Iic i, s j := sum_le_sum fun j hj => hd (mem_Iic.mp hj)
    _ ≤ 1 := (sum_le_univ_sum_of_nonneg hs).trans_eq hn

/-- The project convention gives zero contribution at zero. -/
theorem scalar_entropy (hs : ∀ i, 0 ≤ s i) (hd : Antitone s) (hn : ∑ i, s i = 1)
    (k : ℕ) :
    (1 - mass s k) * Real.log ((k : ℝ) + 1) ≤ spectralEntropy univ s := by
  let T := univ.filter (fun i : Fin n => ¬ i.val < k)
  have ht : 1 - mass s k = ∑ i ∈ T, s i := by
    have he : mass s k + ∑ i ∈ T, s i = 1 :=
      (sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k) s).trans hn
    linarith
  rw [ht, Finset.sum_mul, spectralEntropy, ← sum_neg_distrib]
  calc
    _ ≤ ∑ i ∈ T, -(s i * Real.log (s i)) := by
      refine sum_le_sum fun i hi => ?_
      rcases (hs i).eq_or_lt with hz | hp
      · simp [← hz]
      have he := Real.log_le_log hp (tail_entry hs hd hn (le_of_not_gt (mem_filter.mp hi).2))
      rw [Real.log_inv] at he
      linarith [mul_le_mul_of_nonneg_left he hp.le]
    _ ≤ _ := by
      apply sum_le_univ_sum_of_nonneg
      intro i
      have hi : s i ≤ 1 := (single_le_sum (fun j _ => hs j) (mem_univ i)).trans_eq hn
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hs i) (Real.log_nonpos (hs i) hi))

end Scalar

variable [DecidableEq A] [DecidableEq A']

/-- The entropy is computed on the AA' Gram matrix across the regrouped cut. -/
theorem entropy_eq (M : Matrix (A × B) (A' × B') ℂ) :
    vonNeumannEntropy (aaMarginal M) = spectralEntropy univ (prob M) := by
  rw [vonNeumannEntropy, aaMarginal, trace_cfc_eq_sum_eigenvalues
    (posSemidef_self_mul_conjTranspose (cutMatrix M)).isHermitian, Complex.ofReal_re,
    spectralEntropy, spectral_sum M (fun x => x * Real.log x) (by simp)]
  rfl

theorem entropy_tail (hn : frobeniusSq M = 1) (k : ℕ) :
    (1 - w M k) * Real.log ((k : ℝ) + 1) ≤ vonNeumannEntropy (aaMarginal M) := by
  rw [entropy_eq]
  exact scalar_entropy (fun i => (prob_pos M i).le) (prob_antitone M) (prob_sum hn) k

variable [DecidableEq B] [DecidableEq B']
  {P H R : Matrix (A × B) (A × B) ℂ} {μ ε h : ℝ}

/-- Lemma 7 for an arbitrary normalized purification and arbitrary finite ancillas. -/
theorem purification_entropy (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hr : (μ • (1 : Matrix (A × B) (A × B) ℂ) - M * Mᴴ).PosSemidef)
    (he : P = H + R) (herr : ‖R‖ ≤ ε) (hh : ‖realign H‖ ≤ h) (k : ℕ) :
    (1 - (L (Fintype.card A * k) : ℝ) * L (Fintype.card B * k) *
        (ε + 9 * (k : ℝ) * h * Real.sqrt μ)) * Real.log ((k : ℝ) + 1) ≤
      vonNeumannEntropy (aaMarginal M) := by
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (w_bound hn hp hs hμ hr he herr hh k) 1)
    (Real.log_nonneg (by simp))).trans (entropy_tail hn k)

#print axioms tail_entry
#print axioms scalar_entropy
#print axioms entropy_eq
#print axioms entropy_tail
#print axioms purification_entropy

end
end EntanglementOfPurification.Schmidt
