import ReflectedState
import Mathlib.Analysis.MeanInequalities

/-!
# Deterministic entropy bounds for an actual reflected marginal

These dimension bounds are independent of the Gaussian ensemble. They supply
the uniform physical entropy bound used when passing from probability to mean.
-/

namespace ReflectedEntropy.DensityEntropy

open scoped BigOperators
open FiniteRealReplica

variable {I : Type*} (s : Finset I) (eig : I → ℝ)

theorem eigenvalue_le_one (heig : ∀ i ∈ s, 0 ≤ eig i) (hsum : ∑ i ∈ s, eig i = 1)
    (i : I) (hi : i ∈ s) : eig i ≤ 1 := by
  rw [← hsum]
  exact Finset.single_le_sum heig hi

theorem realMoment_le_one (heig : ∀ i ∈ s, 0 < eig i) (hsum : ∑ i ∈ s, eig i = 1)
    (n : ℝ) (hn : 1 ≤ n) : realMoment s eig n ≤ 1 := by
  rw [realMoment_eq_power_sum s eig n heig, ← hsum]
  exact Finset.sum_le_sum fun i hi => Real.rpow_le_self_of_le_one
    (heig i hi).le (eigenvalue_le_one s eig (fun j hj => (heig j hj).le) hsum i hi) hn

theorem renyiEntropy_nonneg (heig : ∀ i ∈ s, 0 < eig i)
    (hsum : ∑ i ∈ s, eig i = 1) (n : ℝ) (hn : 1 < n) :
    0 ≤ renyiEntropy s eig n := by
  unfold renyiEntropy
  exact div_nonneg_of_nonpos (Real.log_nonpos
    (by exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (realMoment_le_one s eig heig hsum n hn.le)) (by linarith)

theorem realMoment_dimension_lower (heig : ∀ i ∈ s, 0 < eig i)
    (hsum : ∑ i ∈ s, eig i = 1) (n : ℝ) (hn : 1 ≤ n) :
    (s.card : ℝ) ^ (1 - n) ≤ realMoment s eig n := by
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have H := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (f := eig) hn
    (fun i hi => (heig i hi).le)
  rw [hsum, Real.one_rpow, ← realMoment_eq_power_sum s eig n heig] at H
  have hp : 0 < (s.card : ℝ) ^ (n - 1) := Real.rpow_pos_of_pos hc _
  have heq : (s.card : ℝ) ^ (1 - n) = 1 / (s.card : ℝ) ^ (n - 1) := by
    rw [show 1 - n = -(n - 1) by ring, Real.rpow_neg hc.le, one_div]
  rw [heq]
  exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using H)

theorem renyiEntropy_le_log_card (heig : ∀ i ∈ s, 0 < eig i)
    (hsum : ∑ i ∈ s, eig i = 1) (n : ℝ) (hn : 1 < n) :
    renyiEntropy s eig n ≤ Real.log (s.card : ℝ) := by
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have H := Real.log_le_log (Real.rpow_pos_of_pos hc (1-n))
    (realMoment_dimension_lower s eig heig hsum n hn.le)
  rw [Real.log_rpow hc] at H
  unfold renyiEntropy
  exact (div_le_iff_of_neg (by linarith : 1 - n < 0)).mpr (by nlinarith)

theorem spectralEntropy_nonneg (heig : ∀ i ∈ s, 0 < eig i)
    (hsum : ∑ i ∈ s, eig i = 1) : 0 ≤ spectralEntropy s eig := by
  unfold spectralEntropy
  apply neg_nonneg.mpr
  exact Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (heig i hi).le
    (Real.log_nonpos (heig i hi).le
      (eigenvalue_le_one s eig (fun j hj => (heig j hj).le) hsum i hi))

theorem spectralEntropy_le_log_card (heig : ∀ i ∈ s, 0 < eig i)
    (hsum : ∑ i ∈ s, eig i = 1) :
    spectralEntropy s eig ≤ Real.log (s.card : ℝ) := by
  have H := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := s) (w := eig) (p := fun i => (eig i)⁻¹)
    (fun i hi => (heig i hi).le) hsum (fun i hi => inv_pos.mpr (heig i hi))
  have hsumInv : ∑ i ∈ s, eig i * (eig i)⁻¹ = (s.card : ℝ) := by
    calc
      _ = ∑ _i ∈ s, (1 : ℝ) := Finset.sum_congr rfl
        (fun i hi => mul_inv_cancel₀ (heig i hi).ne')
      _ = _ := by simp
  simpa only [smul_eq_mul, Real.log_inv, mul_neg, Finset.sum_neg_distrib,
    hsumInv, spectralEntropy] using H

/-- Jensen's inequality gives the purity lower bound without differentiating
any replica limit. -/
theorem neg_log_purity_le_spectralEntropy (heig : ∀ i ∈ s, 0 < eig i)
    (hsum : ∑ i ∈ s, eig i = 1) :
    -Real.log (∑ i ∈ s, eig i ^ 2) ≤ spectralEntropy s eig := by
  have H := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := s) (w := eig) (p := eig)
    (fun i hi => (heig i hi).le) hsum heig
  simpa only [spectralEntropy, smul_eq_mul, ← pow_two] using neg_le_neg H

section Matrix

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

noncomputable def renyi (C : Matrix A B ℂ) (n : ℝ) : ℝ :=
  renyiEntropy (ReflectedState.positiveSpectrum C) (ReflectedState.eigenvalues C) n

noncomputable def vonNeumann (C : Matrix A B ℂ) : ℝ :=
  spectralEntropy (ReflectedState.positiveSpectrum C) (ReflectedState.eigenvalues C)

theorem marginal_renyi_le_log_rank (C : Matrix A B ℂ) (hC : C ≠ 0)
    (n : ℝ) (hn : 1 < n) :
    renyi C n ≤ Real.log ((ReflectedState.marginal C).rank : ℝ) := by
  rw [← ReflectedState.positiveSpectrum_card_eq_rank C]
  exact renyiEntropy_le_log_card _ _ (ReflectedState.positiveSpectrum_pos C)
    (ReflectedState.positiveSpectrum_sum C hC) n hn

theorem marginal_vonNeumann_le_log_rank (C : Matrix A B ℂ) (hC : C ≠ 0) :
    vonNeumann C ≤ Real.log ((ReflectedState.marginal C).rank : ℝ) := by
  rw [← ReflectedState.positiveSpectrum_card_eq_rank C]
  exact spectralEntropy_le_log_card _ _ (ReflectedState.positiveSpectrum_pos C)
    (ReflectedState.positiveSpectrum_sum C hC)

theorem marginal_neg_log_purity_le_vonNeumann (C : Matrix A B ℂ) (hC : C ≠ 0) :
    -Real.log ((Matrix.trace (ReflectedState.marginal C ^ 2)).re) ≤ vonNeumann C := by
  have H := neg_log_purity_le_spectralEntropy _ _
    (ReflectedState.positiveSpectrum_pos C) (ReflectedState.positiveSpectrum_sum C hC)
  have heq := ReflectedState.complexMoment_nat_eq_trace_pow C 2 (by norm_num)
  norm_num only [Nat.cast_ofNat] at heq
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    FiniteRealReplica.complexMoment_ofReal,
    FiniteRealReplica.realMoment_eq_power_sum _ _ _ (ReflectedState.positiveSpectrum_pos C)] at heq
  have heq' : (∑ a ∈ ReflectedState.positiveSpectrum C, ReflectedState.eigenvalues C a ^ 2) =
      (Matrix.trace (ReflectedState.marginal C ^ 2)).re := by
    have hre := congrArg Complex.re heq
    simpa only [Complex.ofReal_re, Real.rpow_two] using hre
  simpa only [heq', vonNeumann] using H

theorem marginal_renyi_bounds (C : Matrix A B ℂ) (hC : C ≠ 0) (n : ℝ) (hn : 1 < n) :
    0 ≤ renyi C n ∧ renyi C n ≤ Real.log (Fintype.card A : ℝ) := by
  have hs := ReflectedState.positiveSpectrum_nonempty C hC
  have hc : 0 < ((ReflectedState.positiveSpectrum C).card : ℝ) := by
    exact_mod_cast hs.card_pos
  have hcard : ((ReflectedState.positiveSpectrum C).card : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_univ (ReflectedState.positiveSpectrum C))
  exact ⟨renyiEntropy_nonneg _ _ (ReflectedState.positiveSpectrum_pos C)
      (ReflectedState.positiveSpectrum_sum C hC) n hn,
    (renyiEntropy_le_log_card _ _ (ReflectedState.positiveSpectrum_pos C)
      (ReflectedState.positiveSpectrum_sum C hC) n hn).trans (Real.log_le_log hc hcard)⟩

theorem marginal_vonNeumann_bounds (C : Matrix A B ℂ) (hC : C ≠ 0) :
    0 ≤ vonNeumann C ∧ vonNeumann C ≤ Real.log (Fintype.card A : ℝ) := by
  have hs := ReflectedState.positiveSpectrum_nonempty C hC
  have hc : 0 < ((ReflectedState.positiveSpectrum C).card : ℝ) := by
    exact_mod_cast hs.card_pos
  have hcard : ((ReflectedState.positiveSpectrum C).card : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_univ (ReflectedState.positiveSpectrum C))
  exact ⟨spectralEntropy_nonneg _ _ (ReflectedState.positiveSpectrum_pos C)
      (ReflectedState.positiveSpectrum_sum C hC),
    (spectralEntropy_le_log_card _ _ (ReflectedState.positiveSpectrum_pos C)
      (ReflectedState.positiveSpectrum_sum C hC)).trans (Real.log_le_log hc hcard)⟩

omit [DecidableEq A] in
theorem entropy_coefficient_bound (H χ c : ℝ) (hH : 0 ≤ H)
    (hHdim : H ≤ Real.log (Fintype.card A : ℝ)) (hχ : 1 < χ)
    (hdim : (Fintype.card A : ℝ) ≤ χ ^ c) (hcard : 0 < (Fintype.card A : ℝ)) :
    |H / Real.log χ| ≤ c := by
  rw [abs_of_nonneg (div_nonneg hH (Real.log_pos hχ).le)]
  apply (div_le_iff₀ (Real.log_pos hχ)).mpr
  have hlog := Real.log_le_log hcard hdim
  rw [Real.log_rpow (by linarith : 0 < χ) c] at hlog
  exact hHdim.trans hlog

theorem marginal_renyi_coefficient_bound (C : Matrix A B ℂ) (hC : C ≠ 0)
    (n χ c : ℝ) (hn : 1 < n) (hχ : 1 < χ)
    (hdim : (Fintype.card A : ℝ) ≤ χ ^ c) : |renyi C n / Real.log χ| ≤ c := by
  have hcard : 0 < (Fintype.card A : ℝ) := by
    have hs := ReflectedState.positiveSpectrum_nonempty C hC
    have hle := Finset.card_le_card (Finset.subset_univ (ReflectedState.positiveSpectrum C))
    exact_mod_cast lt_of_lt_of_le hs.card_pos hle
  exact entropy_coefficient_bound (A := A) _ _ _
    (marginal_renyi_bounds C hC n hn).1 (marginal_renyi_bounds C hC n hn).2 hχ hdim hcard

theorem marginal_vonNeumann_coefficient_bound (C : Matrix A B ℂ) (hC : C ≠ 0)
    (χ c : ℝ) (hχ : 1 < χ) (hdim : (Fintype.card A : ℝ) ≤ χ ^ c) :
    |vonNeumann C / Real.log χ| ≤ c := by
  have hcard : 0 < (Fintype.card A : ℝ) := by
    have hs := ReflectedState.positiveSpectrum_nonempty C hC
    have hle := Finset.card_le_card (Finset.subset_univ (ReflectedState.positiveSpectrum C))
    exact_mod_cast lt_of_lt_of_le hs.card_pos hle
  exact entropy_coefficient_bound (A := A) _ _ _
    (marginal_vonNeumann_bounds C hC).1 (marginal_vonNeumann_bounds C hC).2 hχ hdim hcard

end Matrix

end ReflectedEntropy.DensityEntropy

#print axioms ReflectedEntropy.DensityEntropy.eigenvalue_le_one
#print axioms ReflectedEntropy.DensityEntropy.realMoment_le_one
#print axioms ReflectedEntropy.DensityEntropy.renyiEntropy_nonneg
#print axioms ReflectedEntropy.DensityEntropy.realMoment_dimension_lower
#print axioms ReflectedEntropy.DensityEntropy.renyiEntropy_le_log_card
#print axioms ReflectedEntropy.DensityEntropy.spectralEntropy_nonneg
#print axioms ReflectedEntropy.DensityEntropy.spectralEntropy_le_log_card
#print axioms ReflectedEntropy.DensityEntropy.neg_log_purity_le_spectralEntropy
#print axioms ReflectedEntropy.DensityEntropy.marginal_renyi_le_log_rank
#print axioms ReflectedEntropy.DensityEntropy.marginal_vonNeumann_le_log_rank
#print axioms ReflectedEntropy.DensityEntropy.marginal_neg_log_purity_le_vonNeumann
#print axioms ReflectedEntropy.DensityEntropy.marginal_renyi_bounds
#print axioms ReflectedEntropy.DensityEntropy.marginal_vonNeumann_bounds
#print axioms ReflectedEntropy.DensityEntropy.entropy_coefficient_bound
#print axioms ReflectedEntropy.DensityEntropy.marginal_renyi_coefficient_bound
#print axioms ReflectedEntropy.DensityEntropy.marginal_vonNeumann_coefficient_bound
