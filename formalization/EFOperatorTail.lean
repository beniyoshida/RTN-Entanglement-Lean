import EFGaussianMoment
import HermitianMomentTail
import CutGramOperatorTail
import CutGramLaw

/-! Even moments and the Euclidean operator norm of the partial swap. -/
namespace EntanglementOfFormation
noncomputable section
open Matrix MeasureTheory ReflectedEntropy TensorContractions TensorNetworkWick
  GraphBoundarySewing CutGramPhysicalEffective UnequalReplicaEnsemble HermitianMomentTail
open scoped Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 100000

variable {ℓ : ℕ}

section Matrix
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] (X : Matrix (A × B) C ℂ)

theorem trace_K_even_nonneg (ℓ : ℕ) :
    0 ≤ (trace (K X ^ (2 * ℓ))).re :=
  trace_even_pow_nonneg (K_hermitian X) ℓ

theorem norm_K_even_le_trace (hℓ : 0 < ℓ) :
    ‖K X‖ ^ (2 * ℓ) ≤ (trace (K X ^ (2 * ℓ))).re := by
  cases isEmpty_or_nonempty (C × C) with
  | inl he =>
    have hz : K X = 0 := by ext i; exact isEmptyElim i
    simp [hz, zero_pow (by omega : 2 * ℓ ≠ 0)]
  | inr he =>
    let h := K_hermitian X
    obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ
      (fun j => |h.eigenvalues j|) Finset.univ_nonempty
    have hb := CutGramOperatorTail.norm_le_of_eigenvalues_le h _
      (fun j => hm j (Finset.mem_univ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb _).trans
      (eigenvalue_even_pow_le_trace h ℓ i)

end Matrix

variable {V E : Type*} [Fintype V] [Fintype E] (ends : E → V × V) (d : E → ℕ)
  (A B C : Finset V)

theorem continuous_rawK : Continuous (rawK ends d A B C) := by
  apply continuous_matrix
  intro i j
  simp_rw [rawK, K_entry]
  apply continuous_finset_sum
  intro a _
  apply continuous_finset_sum
  intro b _
  apply continuous_finset_sum
  intro c _
  apply continuous_finset_sum
  intro u _
  apply Continuous.mul
  · apply Continuous.star
    apply Continuous.mul <;> exact CutGramLaw.openAmplitude_continuous _ _ _ _
  · apply Continuous.mul <;> exact CutGramLaw.openAmplitude_continuous _ _ _ _

theorem measurable_K_event (t : ℝ) :
    MeasurableSet {x | t < ‖rawK ends d A B C x‖} :=
  measurableSet_lt measurable_const (continuous_rawK ends d A B C).norm.measurable

theorem K_markov (hℓ : 0 < ℓ) (t : ℝ) (ht : 0 < t) :
    (tensorEnsemble (LocalIndex ends d)).real {x | t < ‖rawK ends d A B C x‖} ≤
      (∫ x, (trace (rawK ends d A B C x ^ (2 * ℓ))).re
        ∂tensorEnsemble (LocalIndex ends d)) / t ^ (2 * ℓ) := by
  let Y := fun x => (trace (rawK ends d A B C x ^ (2 * ℓ))).re
  have hn : 0 < 2 * ℓ := by omega
  have hs : {x | t < ‖rawK ends d A B C x‖} ⊆ {x | t ^ (2 * ℓ) < Y x} := by
    intro x hx
    exact (pow_lt_pow_left₀ hx ht.le hn.ne').trans_le (norm_K_even_le_trace _ hℓ)
  have hi := trace_K_re_integrable ends d A B C hn
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => show 0 ≤ Y x from trace_K_even_nonneg _ ℓ))
    hi (t ^ (2 * ℓ))
  apply (le_div_iff₀ (pow_pos ht _)).mpr
  rw [mul_comm]
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_pos ht _).le
  apply measureReal_mono
  intro x hx
  have h : t ^ (2 * ℓ) < Y x := hs hx
  exact h.le
  exact measure_ne_top _ _

private theorem tail_scale (r : ℕ) (hr : 0 < r) (q χ T c ξ I L : ℝ) (hχ : 0 < χ)
    (hi : I / q ^ (2 * r) ≤ L * χ ^ (-(r : ℝ) * T - ((r : ℝ) - 2) * c)) :
    I / (q ^ 2 * χ ^ (-(T + c) + 2 * c / (r : ℝ) + ξ)) ^ r ≤
      L * χ ^ (-(r : ℝ) * ξ) := by
  have hn : (r : ℝ) ≠ 0 := by positivity
  rw [mul_pow, ← pow_mul, div_mul_eq_div_div] -- split the denominator
  refine (div_le_div_of_nonneg_right hi (pow_nonneg (Real.rpow_nonneg hχ.le _) r)).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_mul_natCast hχ.le, ← Real.rpow_sub hχ]
  congr 2
  field_simp
  ring

/-- Explicit Markov bound for the raw amplitude at order r = 2ℓ. -/
theorem gaussian_K_tail (w : E → ℝ) (hℓ : 0 < ℓ) (hab : Disjoint A B)
    (habc : Disjoint (A ∪ B) C) (hw : ∀ e, 0 ≤ w e)
    (χ : ℝ) (hχ : 1 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) (ξ : ℝ) :
    (tensorEnsemble (LocalIndex ends d)).real
      {x | Q d ^ 2 * χ ^ (-(equalMinimum ends w A B C + abCutMinimum ends w A B C)
        + 2 * abCutMinimum ends w A B C / ((2 * ℓ : ℕ) : ℝ) + ξ) <
          ‖rawK ends d A B C x‖} ≤
      ((2 * (2 * ℓ)).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-((2 * ℓ : ℕ) : ℝ) * ξ) := by
  have hp : 0 < χ := zero_lt_one.trans hχ
  have hq : 0 < Q d := Finset.prod_pos fun e _ => by
    rw [hd]
    exact Real.rpow_pos_of_pos hp _
  refine (K_markov ends d A B C hℓ _ (by positivity)).trans ?_
  exact tail_scale (2 * ℓ) (by omega) _ _ _ _ ξ _ _ hp
    (gaussian_moment_upper ends d A B C w (by omega : 2 ≤ 2 * ℓ) hab habc hw χ hχ hd)

end
end EntanglementOfFormation
