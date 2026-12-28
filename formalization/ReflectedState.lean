import Realignment
import TensorScaling
import ComplexReplicaBranch
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.HermitianFunctionalCalculus
import Mathlib.Tactic.Positivity

/-!
# The actual normalized reflected marginal

For a coefficient matrix C, the left marginal of its normalized vector state
is C Cᴴ / ‖C‖²_F. Realignment is an isometry for this squared norm. The
eigenvalues below belong to this actual positive, trace-one matrix; they are
not independent scalar input. Its entire spectral moment agrees with actual
positive-integer matrix-power traces and positive-real functional-calculus
traces. The two-sided n=1 endpoint is the actual −Tr(D log D) entropy, and
the positive spectral support has cardinality equal to the matrix rank.
Random-network estimates are separate.
-/

namespace ReflectedEntropy.ReflectedState

noncomputable section

open scoped BigOperators ComplexOrder
open Matrix

variable {A B : Type*} [Fintype A] [Fintype B]

def frobeniusSq (C : Matrix A B ℂ) : ℝ := ∑ a, ∑ b, Complex.normSq (C a b)

theorem frobeniusSq_nonneg (C : Matrix A B ℂ) : 0 ≤ frobeniusSq C := by
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _

theorem frobeniusSq_eq_zero_iff (C : Matrix A B ℂ) : frobeniusSq C = 0 ↔ C = 0 := by
  simp only [frobeniusSq, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero]
  exact ⟨fun h => funext fun a => funext fun b => h a b,
    fun h a b => congrFun (congrFun h a) b⟩

theorem frobeniusSq_pos_iff (C : Matrix A B ℂ) : 0 < frobeniusSq C ↔ C ≠ 0 := by
  exact (frobeniusSq_nonneg C).lt_iff_ne.trans
    (not_congr (eq_comm.trans (frobeniusSq_eq_zero_iff C)))

theorem frobeniusSq_realign (X : Matrix (A × B) (A × B) ℂ) :
    frobeniusSq (Realignment.realign X) = frobeniusSq X := by
  simp only [frobeniusSq, Realignment.realign, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem trace_gram (C : Matrix A B ℂ) :
    Matrix.trace (C * Cᴴ) = (frobeniusSq C : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobeniusSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact Complex.mul_conj _

/-- Partial trace over the column index of a matrix on the tensor product. -/
def partialTraceRight (D : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b, D (a, b) (a', b)

omit [Fintype A] in
theorem partialTrace_outer (C : Matrix A B ℂ) :
    partialTraceRight (Realignment.outer (fun p : A × B => C p.1 p.2)) = C * Cᴴ := by
  ext a a'
  rfl

noncomputable def marginal (C : Matrix A B ℂ) : Matrix A A ℂ :=
  (frobeniusSq C)⁻¹ • (C * Cᴴ)

theorem marginal_eq_partialTrace (C : Matrix A B ℂ) :
    marginal C = partialTraceRight
      (TensorScaling.normalizedBoundaryDensity (fun p : A × B => C p.1 p.2)) := by
  ext a a'
  simp only [marginal, partialTraceRight, TensorScaling.normalizedBoundaryDensity,
    TensorScaling.boundaryNormSq, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    RCLike.real_smul_eq_coe_mul, frobeniusSq, div_eq_mul_inv, Complex.ofReal_inv,
    Finset.sum_mul]
  simp only [← Finset.sum_mul, Complex.ofReal_inv]
  change (((∑ a, ∑ b, Complex.normSq (C a b))⁻¹ : ℝ) : ℂ) *
      (∑ x, C a x * star (C a' x)) =
    (∑ x, C a x * star (C a' x)) * (↑(∑ a, ∑ b, Complex.normSq (C a b)) : ℂ)⁻¹
  rw [Complex.ofReal_inv]
  exact mul_comm _ _

theorem marginal_trace_one (C : Matrix A B ℂ) (hC : C ≠ 0) :
    Matrix.trace (marginal C) = 1 := by
  have h : frobeniusSq C ≠ 0 := (frobeniusSq_pos_iff C).mpr hC |>.ne'
  rw [marginal, Matrix.trace_smul, trace_gram]
  simp [RCLike.real_smul_eq_coe_mul, h]

theorem posSemidef_real_smul {D : Matrix A A ℂ} (hD : D.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : (r • D).PosSemidef := by
  constructor
  · change (r • D)ᴴ = r • D
    simp [Matrix.conjTranspose_smul, hD.isHermitian.eq]
  · intro x
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, RCLike.real_smul_eq_coe_mul]
    exact mul_nonneg (RCLike.nonneg_iff.mpr ⟨hr, by simp⟩) (hD.2 x)

theorem marginal_posSemidef (C : Matrix A B ℂ) : (marginal C).PosSemidef := by
  exact posSemidef_real_smul (Matrix.posSemidef_self_mul_conjTranspose C)
    (inv_nonneg.mpr (frobeniusSq_nonneg C))

variable [DecidableEq A]

theorem trace_eq_sum_eigenvalues {D : Matrix A A ℂ} (hD : D.IsHermitian) :
    Matrix.trace D = (∑ a, hD.eigenvalues a : ℝ) := by
  conv_lhs => rw [hD.spectral_theorem, Matrix.trace_mul_cycle]
  simp [unitary.coe_star_mul_self, Function.comp_def, Matrix.trace, Matrix.diag]

/-- The eigenvalues of the actual reflected marginal, including zeros. -/
def eigenvalues (C : Matrix A B ℂ) : A → ℝ :=
  (marginal_posSemidef C).isHermitian.eigenvalues

theorem eigenvalues_nonneg (C : Matrix A B ℂ) (a : A) : 0 ≤ eigenvalues C a :=
  (marginal_posSemidef C).eigenvalues_nonneg a

theorem eigenvalues_sum (C : Matrix A B ℂ) (hC : C ≠ 0) :
    ∑ a, eigenvalues C a = 1 := by
  have h := trace_eq_sum_eigenvalues (marginal_posSemidef C).isHermitian
  rw [marginal_trace_one C hC] at h
  exact_mod_cast h.symm

def positiveSpectrum (C : Matrix A B ℂ) : Finset A :=
  Finset.univ.filter (fun a => 0 < eigenvalues C a)

theorem positiveSpectrum_pos (C : Matrix A B ℂ) (a : A)
    (ha : a ∈ positiveSpectrum C) : 0 < eigenvalues C a := by
  simpa [positiveSpectrum] using ha

theorem positiveSpectrum_sum (C : Matrix A B ℂ) (hC : C ≠ 0) :
    ∑ a ∈ positiveSpectrum C, eigenvalues C a = 1 := by
  rw [← eigenvalues_sum C hC]
  exact Finset.sum_subset (Finset.filter_subset _ _) (by
    intro a _ ha
    have : ¬ 0 < eigenvalues C a := by simpa [positiveSpectrum] using ha
    exact le_antisymm (not_lt.mp this) (eigenvalues_nonneg C a))

theorem positiveSpectrum_nonempty (C : Matrix A B ℂ) (hC : C ≠ 0) :
    (positiveSpectrum C).Nonempty := by
  by_contra h
  have hz : positiveSpectrum C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hs := positiveSpectrum_sum C hC
  rw [hz, Finset.sum_empty] at hs
  exact zero_ne_one hs

/-- Exact finite-complex continuation for the actual marginal spectrum. -/
theorem complexMoment_entire (C : Matrix A B ℂ) :
    Differentiable ℂ (FiniteRealReplica.complexMoment (positiveSpectrum C) (eigenvalues C)) :=
  FiniteRealReplica.complexMoment_entire _ _

theorem complexMoment_real_power (C : Matrix A B ℂ) (n : ℝ) :
    FiniteRealReplica.complexMoment (positiveSpectrum C) (eigenvalues C) (n : ℂ) =
      ((∑ a ∈ positiveSpectrum C, eigenvalues C a ^ n : ℝ) : ℂ) := by
  rw [FiniteRealReplica.complexMoment_ofReal,
    FiniteRealReplica.realMoment_eq_power_sum _ _ _ (positiveSpectrum_pos C)]

theorem renyi_tendsto_spectralEntropy (C : Matrix A B ℂ) (hC : C ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ => FiniteRealReplica.renyiEntropy (positiveSpectrum C) (eigenvalues C) (1+t))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (FiniteRealReplica.spectralEntropy (positiveSpectrum C) (eigenvalues C))) :=
  FiniteRealReplica.renyi_tendsto_spectralEntropy _ _
    (positiveSpectrum_pos C) (positiveSpectrum_sum C hC)

/-- Functional calculus is evaluated on the eigenvalues of the actual
Hermitian matrix. All functions are continuous on its finite spectrum. -/
theorem trace_cfc_eq_sum_eigenvalues {D : Matrix A A ℂ}
    (hD : D.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (cfc f D) = ((∑ a, f (hD.eigenvalues a) : ℝ) : ℂ) := by
  rw [hD.cfc_eq, Matrix.IsHermitian.cfc, Matrix.trace_mul_cycle]
  simp [unitary.coe_star_mul_self, Function.comp_def, Matrix.trace, Matrix.diag]

/-- Integer powers of a Hermitian matrix have the actual spectral trace. -/
theorem trace_pow_eq_sum_eigenvalues {D : Matrix A A ℂ}
    (hD : D.IsHermitian) (k : ℕ) :
    Matrix.trace (D ^ k) = ((∑ a, hD.eigenvalues a ^ k : ℝ) : ℂ) := by
  rw [← cfc_pow_id (R := ℝ) (p := IsSelfAdjoint) D k hD]
  exact trace_cfc_eq_sum_eigenvalues hD (fun x : ℝ => x ^ k)

/-- Removing the zero eigenspaces does not change any spectral sum whose
scalar function vanishes at zero. -/
theorem positiveSpectrum_sum_apply (C : Matrix A B ℂ) (f : ℝ → ℝ)
    (hf : f 0 = 0) :
    ∑ a ∈ positiveSpectrum C, f (eigenvalues C a) = ∑ a, f (eigenvalues C a) := by
  exact Finset.sum_subset (Finset.filter_subset _ _) (by
    intro a _ ha
    have hnpos : ¬ 0 < eigenvalues C a := by simpa [positiveSpectrum] using ha
    have hz : eigenvalues C a = 0 :=
      le_antisymm (not_lt.mp hnpos) (eigenvalues_nonneg C a)
    rw [hz, hf])

/-- The number of strictly positive eigenvalues is the actual matrix rank. -/
theorem positiveSpectrum_card_eq_rank (C : Matrix A B ℂ) :
    (positiveSpectrum C).card = (marginal C).rank := by
  rw [(marginal_posSemidef C).isHermitian.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  congr 1
  ext a
  simp only [positiveSpectrum, Finset.mem_filter, Finset.mem_univ, true_and]
  change (0 < eigenvalues C a) ↔ eigenvalues C a ≠ 0
  exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (eigenvalues_nonneg C a) h.symm⟩

/-- For positive real order, the entire spectral moment is the trace of
the actual marginal's continuous-functional-calculus power. -/
theorem complexMoment_eq_trace_cfc_rpow (C : Matrix A B ℂ) (n : ℝ) (hn : 0 < n) :
    FiniteRealReplica.complexMoment (positiveSpectrum C) (eigenvalues C) (n : ℂ) =
      Matrix.trace (cfc (fun x : ℝ => x ^ n) (marginal C)) := by
  rw [complexMoment_real_power,
    positiveSpectrum_sum_apply C (fun x : ℝ => x ^ n) (Real.zero_rpow (ne_of_gt hn)),
    trace_cfc_eq_sum_eigenvalues (marginal_posSemidef C).isHermitian]
  rfl

/-- The positive real-order matrix trace is exactly the real moment used
in the checked Rényi entropy and its n=1 limit. -/
theorem realMoment_eq_trace_cfc_rpow_re (C : Matrix A B ℂ) (n : ℝ) (hn : 0 < n) :
    FiniteRealReplica.realMoment (positiveSpectrum C) (eigenvalues C) n =
      (Matrix.trace (cfc (fun x : ℝ => x ^ n) (marginal C))).re := by
  have h := complexMoment_eq_trace_cfc_rpow C n hn
  rw [FiniteRealReplica.complexMoment_ofReal] at h
  exact congrArg Complex.re h

/-- At every positive integer, the entire moment agrees with the ordinary
matrix-power trace, with no spectral identity supplied as a hypothesis. -/
theorem complexMoment_nat_eq_trace_pow (C : Matrix A B ℂ) (k : ℕ) (hk : 0 < k) :
    FiniteRealReplica.complexMoment (positiveSpectrum C) (eigenvalues C) (k : ℂ) =
      Matrix.trace (marginal C ^ k) := by
  have hreal : (0 : ℝ) < k := by exact_mod_cast hk
  have h := complexMoment_eq_trace_cfc_rpow C (k : ℝ) hreal
  simpa only [Complex.ofReal_natCast, Real.rpow_natCast,
    cfc_pow_id (R := ℝ) (p := IsSelfAdjoint)
      (marginal C) k (marginal_posSemidef C).isHermitian] using h

/-- The finite spectral entropy is the von Neumann functional-calculus
trace of the actual marginal, including its zero eigenspaces correctly. -/
theorem spectralEntropy_eq_neg_trace_cfc (C : Matrix A B ℂ) :
    FiniteRealReplica.spectralEntropy (positiveSpectrum C) (eigenvalues C) =
      -(Matrix.trace (cfc (fun x : ℝ => x * Real.log x) (marginal C))).re := by
  rw [FiniteRealReplica.spectralEntropy,
    positiveSpectrum_sum_apply C (fun x : ℝ => x * Real.log x) (by simp),
    trace_cfc_eq_sum_eigenvalues (marginal_posSemidef C).isHermitian]
  simp only [Complex.ofReal_re, eigenvalues]

/-- The scalar x log x functional calculus is the actual matrix product
with its functional-calculus logarithm. Its kernel contribution is zero. -/
theorem cfc_mul_log_eq {D : Matrix A A ℂ} (hD : D.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) D = D * cfc Real.log D := by
  rw [cfc_mul (R := ℝ) (p := IsSelfAdjoint) (fun x : ℝ => x) Real.log D
      continuous_id.continuousOn
        ((Matrix.finite_real_spectrum (A := D)).continuousOn Real.log),
    cfc_id' (p := IsSelfAdjoint) ℝ D hD]

/-- The actual marginal's spectral entropy is −Tr(D log D). -/
theorem spectralEntropy_eq_neg_trace_mul_log (C : Matrix A B ℂ) :
    FiniteRealReplica.spectralEntropy (positiveSpectrum C) (eigenvalues C) =
      -(Matrix.trace (marginal C * cfc Real.log (marginal C))).re := by
  rw [spectralEntropy_eq_neg_trace_cfc,
    cfc_mul_log_eq (marginal_posSemidef C).isHermitian]

/-- The existing Rényi quantity is the matrix real-power trace expression. -/
theorem renyiEntropy_eq_matrix_trace (C : Matrix A B ℂ) (n : ℝ) (hn : 0 < n) :
    FiniteRealReplica.renyiEntropy (positiveSpectrum C) (eigenvalues C) n =
      Real.log ((Matrix.trace (cfc (fun x : ℝ => x ^ n) (marginal C))).re) / (1 - n) := by
  rw [FiniteRealReplica.renyiEntropy, realMoment_eq_trace_cfc_rpow_re C n hn]

/-- The logarithm in the actual matrix Rényi expression has a strictly
positive real argument whenever the underlying vector state is nonzero. -/
theorem trace_cfc_rpow_re_pos (C : Matrix A B ℂ) (hC : C ≠ 0)
    (n : ℝ) (hn : 0 < n) :
    0 < (Matrix.trace (cfc (fun x : ℝ => x ^ n) (marginal C))).re := by
  rw [← realMoment_eq_trace_cfc_rpow_re C n hn]
  exact FiniteRealReplica.realMoment_pos _ _ n (positiveSpectrum_nonempty C hC)

/-- The endpoint of the actual marginal's spectral Rényi entropy is its
von Neumann matrix functional-calculus entropy. -/
theorem renyi_tendsto_vonNeumann_trace (C : Matrix A B ℂ) (hC : C ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ => FiniteRealReplica.renyiEntropy (positiveSpectrum C) (eigenvalues C) (1+t))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (-(Matrix.trace (cfc (fun x : ℝ => x * Real.log x) (marginal C))).re)) := by
  rw [← spectralEntropy_eq_neg_trace_cfc C]
  exact renyi_tendsto_spectralEntropy C hC

/-- The genuine matrix real-power Rényi expression has the two-sided n=1
endpoint equal to the actual marginal's von Neumann entropy. -/
theorem matrix_renyi_tendsto_vonNeumann_trace (C : Matrix A B ℂ) (hC : C ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ => Real.log
        ((Matrix.trace (cfc (fun x : ℝ => x ^ (1+t)) (marginal C))).re) / (1 - (1+t)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (-(Matrix.trace (cfc (fun x : ℝ => x * Real.log x) (marginal C))).re)) := by
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, 0 < 1 + t := by
    have ht : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, -1 < t :=
      (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht] with t ht
    linarith
  have hid : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      FiniteRealReplica.renyiEntropy (positiveSpectrum C) (eigenvalues C) (1+t) =
      Real.log ((Matrix.trace (cfc (fun x : ℝ => x ^ (1+t)) (marginal C))).re) /
        (1 - (1+t)) := by
    filter_upwards [hpos] with t ht
    exact renyiEntropy_eq_matrix_trace C (1+t) ht
  exact (Filter.tendsto_congr' hid).mp (renyi_tendsto_vonNeumann_trace C hC)

end
end ReflectedEntropy.ReflectedState

#print axioms ReflectedEntropy.ReflectedState.frobeniusSq_nonneg
#print axioms ReflectedEntropy.ReflectedState.frobeniusSq_eq_zero_iff
#print axioms ReflectedEntropy.ReflectedState.frobeniusSq_pos_iff
#print axioms ReflectedEntropy.ReflectedState.frobeniusSq_realign
#print axioms ReflectedEntropy.ReflectedState.trace_gram
#print axioms ReflectedEntropy.ReflectedState.partialTrace_outer
#print axioms ReflectedEntropy.ReflectedState.marginal_eq_partialTrace
#print axioms ReflectedEntropy.ReflectedState.marginal_trace_one
#print axioms ReflectedEntropy.ReflectedState.posSemidef_real_smul
#print axioms ReflectedEntropy.ReflectedState.marginal_posSemidef
#print axioms ReflectedEntropy.ReflectedState.trace_eq_sum_eigenvalues
#print axioms ReflectedEntropy.ReflectedState.eigenvalues_nonneg
#print axioms ReflectedEntropy.ReflectedState.eigenvalues_sum
#print axioms ReflectedEntropy.ReflectedState.positiveSpectrum_pos
#print axioms ReflectedEntropy.ReflectedState.positiveSpectrum_sum
#print axioms ReflectedEntropy.ReflectedState.positiveSpectrum_nonempty
#print axioms ReflectedEntropy.ReflectedState.complexMoment_entire
#print axioms ReflectedEntropy.ReflectedState.complexMoment_real_power
#print axioms ReflectedEntropy.ReflectedState.renyi_tendsto_spectralEntropy
#print axioms ReflectedEntropy.ReflectedState.trace_cfc_eq_sum_eigenvalues
#print axioms ReflectedEntropy.ReflectedState.trace_pow_eq_sum_eigenvalues
#print axioms ReflectedEntropy.ReflectedState.positiveSpectrum_sum_apply
#print axioms ReflectedEntropy.ReflectedState.positiveSpectrum_card_eq_rank
#print axioms ReflectedEntropy.ReflectedState.complexMoment_eq_trace_cfc_rpow
#print axioms ReflectedEntropy.ReflectedState.realMoment_eq_trace_cfc_rpow_re
#print axioms ReflectedEntropy.ReflectedState.complexMoment_nat_eq_trace_pow
#print axioms ReflectedEntropy.ReflectedState.spectralEntropy_eq_neg_trace_cfc
#print axioms ReflectedEntropy.ReflectedState.cfc_mul_log_eq
#print axioms ReflectedEntropy.ReflectedState.spectralEntropy_eq_neg_trace_mul_log
#print axioms ReflectedEntropy.ReflectedState.renyiEntropy_eq_matrix_trace
#print axioms ReflectedEntropy.ReflectedState.trace_cfc_rpow_re_pos
#print axioms ReflectedEntropy.ReflectedState.renyi_tendsto_vonNeumann_trace
#print axioms ReflectedEntropy.ReflectedState.matrix_renyi_tendsto_vonNeumann_trace
