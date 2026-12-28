/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
The trace_mul_spectral_eq calculation is adapted from QICLean under
Apache License 2.0; see QICLean-LICENSE in this directory.
Source: https://github.com/LionSR/QICLean/blob/main/QICLean/Analysis/TraceHolder.lean
Changes: renamed theorem, moved namespace, ported to Lean 4.19/mathlib 4.19,
and combined the two nested real-to-complex sums into one cast.
All remaining arguments were written for this formalization.
-/
import DensityEntropy
import PhysicalNormalization
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Matrix entropy continuity from a genuine Hermitian trace distance

The matrix argument uses overlaps of actual eigenvector bases. Scalar
regularization and a tangent inequality prove
`|S(D)-S(B)| ≤ 3√δ (4+log d)` for the actual unhalved Hermitian trace norm
`δ = Tr(cfc abs (D-B)) ≤ 1`. Zero distance is included. The dimension
bound `d ≤ χ^c` then gives probability and mean continuity after division
by `log χ`, on varying matrix sizes and varying probability spaces.
Mean convergence assumes measurability of the actual normalized entropy
difference. No eigenvalue matching, quantum entropy continuity theorem,
network concentration, or desired entropy exponent is assumed.
-/

namespace ReflectedEntropy.EntropyContinuity

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section

theorem mul_log_tangent_upper (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u * Real.log u - v * Real.log v ≤ (Real.log u + 1) * (u - v) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)] at h
  have hm := mul_le_mul_of_nonneg_left h hv.le
  have he : v * (u / v - 1) = u - v := by
    field_simp
  rw [he] at hm
  nlinarith

theorem shifted_mul_log_tangent_upper (x y t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    (x + t) * Real.log (x + t) - (y + t) * Real.log (y + t) ≤
      (Real.log (x + t) + 1) * (x - y) := by
  have h := mul_log_tangent_upper (x + t) (y + t) (by linarith) (by linarith)
  simpa only [add_sub_add_right_eq_sub] using h

theorem shifted_mul_log_error (x t : ℝ) (hx : 0 ≤ x) (hxone : x ≤ 1)
    (ht : 0 < t) (htone : t ≤ 1) :
    |(x + t) * Real.log (x + t) - x * Real.log x| ≤ t * (2 - Real.log t) := by
  have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht.le htone
  by_cases hxzero : x = 0
  · subst x
    simp only [zero_add, zero_mul, sub_zero, abs_mul, abs_of_pos ht,
      abs_of_nonpos hlogt]
    nlinarith
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxzero)
  have hzpos : 0 < x + t := by linarith
  have hloglo : Real.log t ≤ Real.log (x + t) :=
    Real.log_le_log ht (by linarith)
  have hloghi : Real.log (x + t) ≤ 1 := by
    have h2 : x + t ≤ 2 := by linarith
    have hl := Real.log_le_log hzpos h2
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogabs : |Real.log (x + t)| ≤ 1 - Real.log t :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hrone : 1 ≤ (x + t) / x := by
    apply (le_div_iff₀ hxpos).mpr
    linarith
  have hratio : 0 ≤ x * Real.log ((x + t) / x) :=
    mul_nonneg hx (Real.log_nonneg hrone)
  have hratioupper : x * Real.log ((x + t) / x) ≤ t := by
    have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hzpos hxpos)) hx
    have he : x * ((x + t) / x - 1) = t := by field_simp
    rwa [he] at hl
  have hid : (x + t) * Real.log (x + t) - x * Real.log x =
      t * Real.log (x + t) + x * Real.log ((x + t) / x) := by
    rw [Real.log_div (ne_of_gt hzpos) hxzero]
    ring
  rw [hid]
  calc
    _ ≤ |t * Real.log (x + t)| + |x * Real.log ((x + t) / x)| := abs_add _ _
    _ = t * |Real.log (x + t)| + x * Real.log ((x + t) / x) := by
      rw [abs_mul, abs_of_pos ht, abs_of_nonneg hratio]
    _ ≤ t * (1 - Real.log t) + t := by gcongr
    _ = _ := by ring

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem unitary_normSq_column_sum (U : Matrix.unitaryGroup A ℂ) (i : A) :
    ∑ j, Complex.normSq ((U : Matrix A A ℂ) j i) = 1 := by
  have hc : ((∑ j, Complex.normSq ((U : Matrix A A ℂ) j i) : ℝ) : ℂ) = 1 := by
    calc
      _ = (star (U : Matrix A A ℂ) * (U : Matrix A A ℂ)) i i := by
        simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.star_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.normSq_eq_conj_mul_self]
        rfl
      _ = 1 := by rw [unitary.coe_star_mul_self]; simp
  exact_mod_cast hc

theorem unitary_normSq_row_sum (U : Matrix.unitaryGroup A ℂ) (i : A) :
    ∑ j, Complex.normSq ((U : Matrix A A ℂ) i j) = 1 := by
  have h := unitary_normSq_column_sum (star U) i
  simpa only [unitary.coe_star, Matrix.star_apply, RCLike.star_def, Complex.normSq_conj] using h

theorem conjugated_diagonal_entry (M : Matrix A A ℂ) (f : A → ℝ) (i : A) :
    (Mᴴ * Matrix.diagonal (fun j => (f j : ℂ)) * M) i i =
      ((∑ j, f j * Complex.normSq (M j i) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

theorem trace_cfc_mul_eq_diagonal {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f : ℝ → ℝ) (H : Matrix A A ℂ) :
    Matrix.trace (cfc f D * H) =
      ∑ i, (f (hD.eigenvalues i) : ℂ) *
        (star (hD.eigenvectorUnitary : Matrix A A ℂ) * H *
          (hD.eigenvectorUnitary : Matrix A A ℂ)) i i := by
  rw [hD.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- The actual trace pairing in two eigenvector bases. The matrix calculation
is adapted from `Matrix.trace_mul_eq_sum_mul_normSq` in QICLean's
`Analysis/TraceHolder.lean` (Apache-2.0, QICLean contributors, 2026).
The remaining entropy argument is independent. -/
theorem trace_mul_spectral_eq (U V : Matrix A A ℂ) (a b : A → ℝ) :
    trace (U * diagonal (fun i => (a i : ℂ)) * Uᴴ *
      (V * diagonal (fun j => (b j : ℂ)) * Vᴴ)) =
      ((∑ i, ∑ j, a i * b j * Complex.normSq ((Uᴴ * V) i j) : ℝ) : ℂ) := by
  have hcyc :
      trace (U * diagonal (fun i => (a i : ℂ)) * Uᴴ *
        (V * diagonal (fun j => (b j : ℂ)) * Vᴴ)) =
      trace (diagonal (fun i => (a i : ℂ)) * (Uᴴ * V) *
        diagonal (fun j => (b j : ℂ)) * (Uᴴ * V)ᴴ) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [trace, diag, mul_apply, diagonal_apply, conjTranspose_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  generalize (∑ k, star (U k i) * V k j) = c
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.mul_conj]
  simp only [RCLike.star_def]
  ring

/-- Squared overlaps of the actual eigenvector bases. -/
def overlap {D H : Matrix A A ℂ} (hD : D.IsHermitian) (hH : H.IsHermitian) : A → A → ℝ :=
  fun i j => Complex.normSq
    ((star (hD.eigenvectorUnitary : Matrix A A ℂ) *
      (hH.eigenvectorUnitary : Matrix A A ℂ)) i j)

theorem overlap_nonneg {D H : Matrix A A ℂ}
    (hD : D.IsHermitian) (hH : H.IsHermitian) (i j : A) : 0 ≤ overlap hD hH i j :=
  Complex.normSq_nonneg _

theorem overlap_row_sum {D H : Matrix A A ℂ}
    (hD : D.IsHermitian) (hH : H.IsHermitian) (i : A) :
    ∑ j, overlap hD hH i j = 1 := by
  exact unitary_normSq_row_sum (star hD.eigenvectorUnitary * hH.eigenvectorUnitary) i

theorem overlap_column_sum {D H : Matrix A A ℂ}
    (hD : D.IsHermitian) (hH : H.IsHermitian) (j : A) :
    ∑ i, overlap hD hH i j = 1 := by
  exact unitary_normSq_column_sum (star hD.eigenvectorUnitary * hH.eigenvectorUnitary) j

theorem re_trace_cfc_mul_eq_overlap {D H : Matrix A A ℂ}
    (hD : D.IsHermitian) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (trace (cfc f D * H)).re =
      ∑ i, ∑ j, f (hD.eigenvalues i) * hH.eigenvalues j * overlap hD hH i j := by
  have hspec := hH.spectral_theorem
  have hcfc := hD.cfc_eq f
  unfold Matrix.IsHermitian.cfc at hcfc
  rw [hcfc]
  conv_lhs => rw [hspec]
  change (trace ((hD.eigenvectorUnitary : Matrix A A ℂ) *
      diagonal (fun i => (f (hD.eigenvalues i) : ℂ)) *
      (hD.eigenvectorUnitary : Matrix A A ℂ)ᴴ *
    ((hH.eigenvectorUnitary : Matrix A A ℂ) *
      diagonal (fun j => (hH.eigenvalues j : ℂ)) *
      (hH.eigenvectorUnitary : Matrix A A ℂ)ᴴ))).re = _
  rw [trace_mul_spectral_eq, Complex.ofReal_re]
  rfl

/-- The trace of the functional-calculus absolute value of an actual
Hermitian matrix. This is the unhalved trace norm of that matrix. -/
def hermitianTraceNorm (H : Matrix A A ℂ) : ℝ :=
  (trace (cfc (fun x : ℝ => |x|) H)).re

theorem hermitianTraceNorm_eq_sum {H : Matrix A A ℂ} (hH : H.IsHermitian) :
    hermitianTraceNorm H = ∑ j, |hH.eigenvalues j| := by
  rw [hermitianTraceNorm, ReflectedState.trace_cfc_eq_sum_eigenvalues hH,
    Complex.ofReal_re]

theorem hermitianTraceNorm_nonneg {H : Matrix A A ℂ} (hH : H.IsHermitian) :
    0 ≤ hermitianTraceNorm H := by
  rw [hermitianTraceNorm_eq_sum hH]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Spectral duality against an actual Hermitian difference; no eigenvalue
matching or perturbation estimate is assumed. -/
theorem abs_re_trace_cfc_mul_le {D H : Matrix A A ℂ}
    (hD : D.IsHermitian) (hH : H.IsHermitian) (f : ℝ → ℝ) (L : ℝ)
    (hf : ∀ i, |f (hD.eigenvalues i)| ≤ L) :
    |(trace (cfc f D * H)).re| ≤ L * hermitianTraceNorm H := by
  rw [re_trace_cfc_mul_eq_overlap hD hH f, hermitianTraceNorm_eq_sum hH]
  calc
    _ ≤ ∑ i, ∑ j, |f (hD.eigenvalues i) * hH.eigenvalues j * overlap hD hH i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, L * |hH.eigenvalues j| * overlap hD hH i j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg (overlap_nonneg hD hH i j)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)) (overlap_nonneg hD hH i j)
    _ = L * ∑ j, |hH.eigenvalues j| := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, overlap_column_sum hD hH, mul_one]

omit [DecidableEq A] in
theorem weighted_sub_sum (p q : A → ℝ) (w : A → A → ℝ)
    (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j = 1) :
    (∑ i, p i) - (∑ j, q j) = ∑ i, ∑ j, (p i - q j) * w i j := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [← Finset.mul_sum, hrow, mul_one]
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hcol, mul_one]

omit [DecidableEq A] in
theorem weighted_gradient_sum (a b g : A → ℝ) (w : A → A → ℝ)
    (hrow : ∀ i, ∑ j, w i j = 1) :
    (∑ i, g i * a i) - (∑ i, ∑ j, g i * b j * w i j) =
      ∑ i, ∑ j, g i * (a i - b j) * w i j := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp only [← Finset.mul_sum, hrow, mul_one]

theorem re_trace_cfc_mul_self {D : Matrix A A ℂ}
    (hD : D.IsHermitian) (f : ℝ → ℝ) :
    (trace (cfc f D * D)).re = ∑ i, f (hD.eigenvalues i) * hD.eigenvalues i := by
  have hcfc : cfc (fun x : ℝ => f x * x) D = cfc f D * D := by
    rw [cfc_mul (R := ℝ) (p := IsSelfAdjoint) f (fun x : ℝ => x) D
      ((Matrix.finite_real_spectrum (A := D)).continuousOn f) continuous_id.continuousOn,
      cfc_id' (p := IsSelfAdjoint) ℝ D hD]
  rw [← hcfc, ReflectedState.trace_cfc_eq_sum_eigenvalues hD, Complex.ofReal_re]

/-- Klein's tangent inequality for a regularized scalar entropy functional.
The overlaps are those of the two actual matrices. -/
theorem shifted_energy_tangent {D B : Matrix A A ℂ}
    (hD : D.PosSemidef) (hB : B.PosSemidef) (t : ℝ) (ht : 0 < t) :
    (trace (cfc (fun x : ℝ => (x+t) * Real.log (x+t)) D)).re -
      (trace (cfc (fun x : ℝ => (x+t) * Real.log (x+t)) B)).re ≤
    (trace (cfc (fun x : ℝ => Real.log (x+t) + 1) D * (D-B))).re := by
  rw [ReflectedState.trace_cfc_eq_sum_eigenvalues hD.isHermitian,
    ReflectedState.trace_cfc_eq_sum_eigenvalues hB.isHermitian,
    Complex.ofReal_re, Complex.ofReal_re, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    re_trace_cfc_mul_self hD.isHermitian,
    re_trace_cfc_mul_eq_overlap hD.isHermitian hB.isHermitian]
  rw [weighted_sub_sum _ _ _ (overlap_row_sum hD.isHermitian hB.isHermitian)
      (overlap_column_sum hD.isHermitian hB.isHermitian),
    weighted_gradient_sum _ _ _ _ (overlap_row_sum hD.isHermitian hB.isHermitian)]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right
    (shifted_mul_log_tangent_upper _ _ t (hD.eigenvalues_nonneg i)
      (hB.eigenvalues_nonneg j) ht) (overlap_nonneg _ _ _ _)

theorem density_eigenvalue_le_one {D : Matrix A A ℂ}
    (hD : D.PosSemidef) (htrace : trace D = 1) (i : A) :
    hD.isHermitian.eigenvalues i ≤ 1 := by
  have hs : ∑ j, hD.isHermitian.eigenvalues j = 1 := by
    have hc := ReflectedState.trace_eq_sum_eigenvalues hD.isHermitian
    rw [htrace] at hc
    exact_mod_cast hc.symm
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => hD.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem shifted_log_gradient_bound (x t : ℝ) (hx : 0 ≤ x) (hxone : x ≤ 1)
    (ht : 0 < t) (htone : t ≤ 1) : |Real.log (x+t) + 1| ≤ 2 - Real.log t := by
  have hlogt := Real.log_nonpos ht.le htone
  have hlo : Real.log t ≤ Real.log (x+t) := Real.log_le_log ht (by linarith)
  have hhi : Real.log (x+t) ≤ 1 := by
    have hp : 0 < x+t := by linarith
    have h := Real.log_le_log hp (show x+t ≤ 2 by linarith)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Entropy is the actual functional-calculus matrix trace, with zero
spectral values interpreted by the continuous extension x log x = 0. -/
def vonNeumannEntropy (D : Matrix A A ℂ) : ℝ :=
  -(trace (cfc (fun x : ℝ => x * Real.log x) D)).re

theorem shifted_energy_error {D : Matrix A A ℂ}
    (hD : D.PosSemidef) (htrace : trace D = 1)
    (t : ℝ) (ht : 0 < t) (htone : t ≤ 1) :
    |(trace (cfc (fun x : ℝ => (x+t) * Real.log (x+t)) D)).re + vonNeumannEntropy D| ≤
      (Fintype.card A : ℝ) * t * (2 - Real.log t) := by
  rw [vonNeumannEntropy, ← sub_eq_add_neg,
    ReflectedState.trace_cfc_eq_sum_eigenvalues hD.isHermitian,
    ReflectedState.trace_cfc_eq_sum_eigenvalues hD.isHermitian,
    Complex.ofReal_re, Complex.ofReal_re, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(hD.isHermitian.eigenvalues i+t) * Real.log (hD.isHermitian.eigenvalues i+t) -
      hD.isHermitian.eigenvalues i * Real.log (hD.isHermitian.eigenvalues i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : A, t * (2 - Real.log t) := by
      exact Finset.sum_le_sum fun i _ => shifted_mul_log_error _ _
        (hD.eigenvalues_nonneg i) (density_eigenvalue_le_one hD htrace i) ht htone
    _ = _ := by simp; ring

theorem shifted_energy_sub_le {D B : Matrix A A ℂ}
    (hD : D.PosSemidef) (hB : B.PosSemidef) (htraceD : trace D = 1)
    (t : ℝ) (ht : 0 < t) (htone : t ≤ 1) :
    (trace (cfc (fun x : ℝ => (x+t) * Real.log (x+t)) D)).re -
      (trace (cfc (fun x : ℝ => (x+t) * Real.log (x+t)) B)).re ≤
      (2 - Real.log t) * hermitianTraceNorm (D-B) := by
  refine (shifted_energy_tangent hD hB t ht).trans ?_
  refine (le_abs_self _).trans (abs_re_trace_cfc_mul_le hD.isHermitian
    (hD.isHermitian.sub hB.isHermitian) _ (2 - Real.log t) ?_)
  intro i
  exact shifted_log_gradient_bound _ _ (hD.eigenvalues_nonneg i)
    (density_eigenvalue_le_one hD htraceD i) ht htone

/-- A genuine dimension-dependent continuity estimate in the trace norm of
D-B. The regulator t may be chosen after the distance is known. -/
theorem entropy_continuity_regulated {D B : Matrix A A ℂ}
    (hD : D.PosSemidef) (hB : B.PosSemidef) (htraceD : trace D = 1) (htraceB : trace B = 1)
    (t : ℝ) (ht : 0 < t) (htone : t ≤ 1) :
    |vonNeumannEntropy D - vonNeumannEntropy B| ≤
      (2 * (Fintype.card A : ℝ) * t + hermitianTraceNorm (D-B)) * (2 - Real.log t) := by
  have hplus := shifted_energy_sub_le hD hB htraceD t ht htone
  have hminus := shifted_energy_tangent hB hD t ht
  have habs := abs_re_trace_cfc_mul_le hB.isHermitian
    (hD.isHermitian.sub hB.isHermitian) (fun x : ℝ => Real.log (x+t)+1) (2 - Real.log t)
    (fun i => shifted_log_gradient_bound _ _ (hB.eigenvalues_nonneg i)
      (density_eigenvalue_le_one hB htraceB i) ht htone)
  have hneg : (trace (cfc (fun x : ℝ => Real.log (x+t)+1) B * (B-D))).re =
      -(trace (cfc (fun x : ℝ => Real.log (x+t)+1) B * (D-B))).re := by
    rw [show B-D = -(D-B) by abel, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  rw [hneg] at hminus
  have heD := shifted_energy_error hD htraceD t ht htone
  have heB := shifted_energy_error hB htraceB t ht htone
  apply abs_le.mpr
  rcases abs_le.mp heD with ⟨heDlo, heDhi⟩
  rcases abs_le.mp heB with ⟨heBlo, heBhi⟩
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  constructor <;> nlinarith

theorem hermitianTraceNorm_eq_zero_iff {H : Matrix A A ℂ} (hH : H.IsHermitian) :
    hermitianTraceNorm H = 0 ↔ H = 0 := by
  constructor
  · intro hz
    rw [hermitianTraceNorm_eq_sum hH] at hz
    have hv : ∀ i, hH.eigenvalues i = 0 := by
      intro i
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => abs_nonneg (hH.eigenvalues j))).mp hz
      exact abs_eq_zero.mp (hsum i (Finset.mem_univ i))
    rw [hH.spectral_theorem]
    simp [Function.comp_def, hv]
  · intro hz
    simp [hermitianTraceNorm, hz]

/-- A weak Fannes estimate with explicit dimension dependence. Here δ is
the actual unhalved trace norm, and the conclusion includes δ=0. -/
theorem entropy_continuity_log [Nonempty A] {D B : Matrix A A ℂ}
    (hD : D.PosSemidef) (hB : B.PosSemidef) (htraceD : trace D = 1) (htraceB : trace B = 1)
    (hdist : hermitianTraceNorm (D-B) ≤ 1) :
    |vonNeumannEntropy D - vonNeumannEntropy B| ≤
      3 * hermitianTraceNorm (D-B) *
        (2 + Real.log (Fintype.card A : ℝ) - Real.log (hermitianTraceNorm (D-B))) := by
  let δ := hermitianTraceNorm (D-B)
  let d : ℝ := Fintype.card A
  have hδnonneg : 0 ≤ δ := hermitianTraceNorm_nonneg (hD.isHermitian.sub hB.isHermitian)
  by_cases hz : δ = 0
  · have heq : D = B := sub_eq_zero.mp
      ((hermitianTraceNorm_eq_zero_iff (hD.isHermitian.sub hB.isHermitian)).mp hz)
    simp [heq, hermitianTraceNorm]
  have hδ : 0 < δ := lt_of_le_of_ne hδnonneg (Ne.symm hz)
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (inferInstance : Nonempty A))
  have hdpos : 0 < d := by linarith
  have ht : 0 < δ / d := div_pos hδ hdpos
  have htone : δ / d ≤ 1 := (div_le_one hdpos).mpr (by dsimp [δ]; linarith)
  have h := entropy_continuity_regulated hD hB htraceD htraceB (δ/d) ht htone
  change _ ≤ (2*d*(δ/d)+δ)*(2-Real.log (δ/d)) at h
  have he : 2*d*(δ/d)+δ = 3*δ := by field_simp; ring
  rw [he, Real.log_div (ne_of_gt hδ) (ne_of_gt hdpos)] at h
  convert h using 1; ring

theorem neg_mul_log_le_two_sqrt (x : ℝ) (hx : 0 ≤ x) :
    -x * Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog := Real.one_sub_inv_le_log_of_pos hs
  rw [Real.log_sqrt hxpos.le] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*x by positivity)
  have hid : (2*x)*(1-(Real.sqrt x)⁻¹) = 2*x-2*Real.sqrt x := by
    have hs2 := Real.sq_sqrt hxpos.le
    field_simp
    nlinarith
  rw [hid] at hm
  nlinarith

/-- A simpler modulus tending to zero at trace distance zero. The
constant is deliberately loose; the dimension enters only through log d. -/
theorem entropy_continuity_sqrt [Nonempty A] {D B : Matrix A A ℂ}
    (hD : D.PosSemidef) (hB : B.PosSemidef) (htraceD : trace D = 1) (htraceB : trace B = 1)
    (hdist : hermitianTraceNorm (D-B) ≤ 1) :
    |vonNeumannEntropy D - vonNeumannEntropy B| ≤
      3 * Real.sqrt (hermitianTraceNorm (D-B)) * (4 + Real.log (Fintype.card A : ℝ)) := by
  have h := entropy_continuity_log hD hB htraceD htraceB hdist
  let δ := hermitianTraceNorm (D-B)
  have hδ : 0 ≤ δ := hermitianTraceNorm_nonneg (hD.isHermitian.sub hB.isHermitian)
  have hsqrt : δ ≤ Real.sqrt δ := by
    have hsqle : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hdist
    calc
      δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ).symm
      _ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left hsqle (Real.sqrt_nonneg _)
      _ = Real.sqrt δ := mul_one _
  have hd : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty A)
  have hlog := Real.log_nonneg hd
  have hsmall := neg_mul_log_le_two_sqrt δ hδ
  have hmul := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 2+Real.log (Fintype.card A : ℝ) by linarith)
  change _ ≤ 3*δ*(2+Real.log (Fintype.card A : ℝ)-Real.log δ) at h
  change _ ≤ 3*Real.sqrt δ*(4+Real.log (Fintype.card A : ℝ))
  nlinarith

/-- Polynomial dimension growth preserves entropy continuity after the
normalization by log χ used in the tensor-network theorem. -/
theorem entropy_continuity_scaled [Nonempty A] {D B : Matrix A A ℂ}
    (hD : D.PosSemidef) (hB : B.PosSemidef) (htraceD : trace D = 1) (htraceB : trace B = 1)
    (hdist : hermitianTraceNorm (D-B) ≤ 1) (χ c : ℝ) (hχ : Real.exp 1 ≤ χ)
    (hdim : (Fintype.card A : ℝ) ≤ χ ^ c) :
    |(vonNeumannEntropy D - vonNeumannEntropy B) / Real.log χ| ≤
      3 * (c+4) * Real.sqrt (hermitianTraceNorm (D-B)) := by
  have hχpos : 0 < χ := lt_of_lt_of_le (Real.exp_pos 1) hχ
  have hlog : 1 ≤ Real.log χ := by
    have h := Real.log_le_log (Real.exp_pos 1) hχ
    simpa only [Real.log_exp] using h
  have hlogpos : 0 < Real.log χ := by linarith
  have hdpos : (0 : ℝ) < Fintype.card A := by positivity
  have hdimlog := Real.log_le_log hdpos hdim
  rw [Real.log_rpow hχpos] at hdimlog
  have h := entropy_continuity_sqrt hD hB htraceD htraceB hdist
  rw [abs_div, abs_of_pos hlogpos, div_le_iff₀ hlogpos]
  have hs := Real.sqrt_nonneg (hermitianTraceNorm (D-B))
  have hmul := mul_le_mul_of_nonneg_left hdimlog (show 0 ≤ 3 *
    Real.sqrt (hermitianTraceNorm (D-B)) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 12 *
    Real.sqrt (hermitianTraceNorm (D-B)) by positivity)
  nlinarith

theorem vonNeumannEntropy_marginal {B : Type*} [Fintype B] (C : Matrix A B ℂ) :
    vonNeumannEntropy (ReflectedState.marginal C) =
      FiniteRealReplica.spectralEntropy (ReflectedState.positiveSpectrum C)
        (ReflectedState.eigenvalues C) :=
  (ReflectedState.spectralEntropy_eq_neg_trace_cfc C).symm

theorem entropy_continuity_marginal [Nonempty A] {J K : Type*} [Fintype J] [Fintype K]
    (C : Matrix A J ℂ) (E : Matrix A K ℂ) (hC : C ≠ 0) (hE : E ≠ 0)
    (hdist : hermitianTraceNorm (ReflectedState.marginal C - ReflectedState.marginal E) ≤ 1) :
    |FiniteRealReplica.spectralEntropy (ReflectedState.positiveSpectrum C)
        (ReflectedState.eigenvalues C) -
      FiniteRealReplica.spectralEntropy (ReflectedState.positiveSpectrum E)
        (ReflectedState.eigenvalues E)| ≤
      3 * Real.sqrt (hermitianTraceNorm (ReflectedState.marginal C - ReflectedState.marginal E)) *
        (4 + Real.log (Fintype.card A : ℝ)) := by
  rw [← vonNeumannEntropy_marginal, ← vonNeumannEntropy_marginal]
  exact entropy_continuity_sqrt (ReflectedState.marginal_posSemidef C)
    (ReflectedState.marginal_posSemidef E) (ReflectedState.marginal_trace_one C hC)
    (ReflectedState.marginal_trace_one E hE) hdist

theorem density_positive_spectral_sum {D : Matrix A A ℂ} (hD : D.PosSemidef)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < hD.isHermitian.eigenvalues i),
      f (hD.isHermitian.eigenvalues i) = ∑ i, f (hD.isHermitian.eigenvalues i) := by
  exact Finset.sum_subset (Finset.filter_subset _ _) (by
    intro i _ hi
    have hnot : ¬0 < hD.isHermitian.eigenvalues i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hz : hD.isHermitian.eigenvalues i = 0 :=
      le_antisymm (le_of_not_gt hnot) (hD.eigenvalues_nonneg i)
    simpa only [hz] using hf)

/-- The uniform entropy bound is proved for every actual positive
trace-one matrix, including matrices with a nontrivial kernel. -/
theorem vonNeumannEntropy_bounds {D : Matrix A A ℂ}
    (hD : D.PosSemidef) (htrace : trace D = 1) :
    0 ≤ vonNeumannEntropy D ∧ vonNeumannEntropy D ≤ Real.log (Fintype.card A : ℝ) := by
  let p : A → ℝ := hD.isHermitian.eigenvalues
  let s : Finset A := Finset.univ.filter (fun i => 0 < p i)
  have hp : ∀ i ∈ s, 0 < p i := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hsum : ∑ i ∈ s, p i = 1 := by
    rw [density_positive_spectral_sum hD (fun x : ℝ => x) rfl]
    have hc := ReflectedState.trace_eq_sum_eigenvalues hD.isHermitian
    rw [htrace] at hc
    exact_mod_cast hc.symm
  have hent : vonNeumannEntropy D = FiniteRealReplica.spectralEntropy s p := by
    rw [vonNeumannEntropy, ReflectedState.trace_cfc_eq_sum_eigenvalues hD.isHermitian,
      Complex.ofReal_re, FiniteRealReplica.spectralEntropy,
      density_positive_spectral_sum hD (fun x : ℝ => x * Real.log x) (by simp)]
  have hsne : s.Nonempty := by
    by_contra hnot
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hnot
    simp [hempty] at hsum
  have hscard : (0 : ℝ) < s.card := by exact_mod_cast hsne.card_pos
  have hcard : (s.card : ℝ) ≤ Fintype.card A := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  rw [hent]
  exact ⟨DensityEntropy.spectralEntropy_nonneg s p hp hsum,
    (DensityEntropy.spectralEntropy_le_log_card s p hp hsum).trans (Real.log_le_log hscard hcard)⟩

theorem normalized_entropy_difference_bound [Nonempty A] {D B : Matrix A A ℂ}
    (hD : D.PosSemidef) (hB : B.PosSemidef) (htraceD : trace D = 1) (htraceB : trace B = 1)
    (χ c : ℝ) (hχ : 1 < χ) (hdim : (Fintype.card A : ℝ) ≤ χ ^ c) :
    |(vonNeumannEntropy D-vonNeumannEntropy B) / Real.log χ| ≤ c := by
  have hDb := vonNeumannEntropy_bounds hD htraceD
  have hBb := vonNeumannEntropy_bounds hB htraceB
  have hlogχ := Real.log_pos hχ
  have hdpos : (0 : ℝ) < Fintype.card A := by positivity
  have hdimlog := Real.log_le_log hdpos hdim
  rw [Real.log_rpow (lt_trans zero_lt_one hχ)] at hdimlog
  rw [abs_div, abs_of_pos hlogχ, div_le_iff₀ hlogχ]
  apply abs_le.mpr
  constructor <;> linarith

section VaryingProbability

open MeasureTheory Filter Topology

variable {I : Type*} {Ω : I → Type*} {ι : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (D B : (i : I) → Ω i → Matrix (ι i) (ι i) ℂ) (χ : I → ℝ)

/-- Trace distance tending to zero in probability is enough for the
normalized entropy difference to tend to zero, with varying matrix sizes
and varying probability spaces. All matrix positivity and trace-one
hypotheses are about the actual observables. -/
theorem entropy_difference_tendsto_probability_zero (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hD : ∀ i ω, (D i ω).PosSemidef) (hB : ∀ i ω, (B i ω).PosSemidef)
    (htraceD : ∀ i ω, trace (D i ω) = 1) (htraceB : ∀ i ω, trace (B i ω) = 1)
    (hχ : Tendsto χ l atTop) (hdim : ∀ i, (Fintype.card (ι i) : ℝ) ≤ χ i ^ c)
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => (ν i).real {ω | δ < hermitianTraceNorm (D i ω-B i ω)}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real
      {ω | ε < |(vonNeumannEntropy (D i ω)-vonNeumannEntropy (B i ω)) / Real.log (χ i)|})
      l (𝓝 0) := by
  let C : ℝ := 3*(c+4)
  have hC : 0 < C := by dsimp [C]; linarith
  let q : ℝ := ε/C
  have hq : 0 < q := div_pos hε hC
  let δ : ℝ := min 1 (q^2)
  have hδ : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos hq)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδsq : δ ≤ q^2 := min_le_right _ _
  have hlarge : ∀ᶠ i in l, Real.exp 1 ≤ χ i := hχ.eventually (eventually_ge_atTop _)
  have hbound : ∀ᶠ i in l,
      (ν i).real {ω | ε < |(vonNeumannEntropy (D i ω)-vonNeumannEntropy (B i ω)) /
        Real.log (χ i)|} ≤
      (ν i).real {ω | δ < hermitianTraceNorm (D i ω-B i ω)} := by
    filter_upwards [hlarge] with i hi
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_contra hnot
    have hnear : hermitianTraceNorm (D i ω-B i ω) ≤ δ := le_of_not_gt hnot
    have hsmall := entropy_continuity_scaled (hD i ω) (hB i ω) (htraceD i ω) (htraceB i ω)
      (hnear.trans hδone) (χ i) c hi (hdim i)
    have hsqrt : Real.sqrt (hermitianTraceNorm (D i ω-B i ω)) ≤ q := by
      calc
        _ ≤ Real.sqrt (q^2) := Real.sqrt_le_sqrt (hnear.trans hδsq)
        _ = q := Real.sqrt_sq (le_of_lt hq)
    have hmul := mul_le_mul_of_nonneg_left hsqrt hC.le
    have heq : C*q = ε := mul_div_cancel₀ ε (ne_of_gt hC)
    rw [heq] at hmul
    exact (not_lt_of_ge (hsmall.trans hmul)) hω
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound (hdist δ hδ)

/-- The actual entropy dimension bounds supply uniform integrability;
measurability is explicit, and no independent bound on the entropy
observable is assumed. -/
theorem entropy_difference_tendsto_mean_absolute_error (c : ℝ) (hc : 0 ≤ c)
    (hD : ∀ i ω, (D i ω).PosSemidef) (hB : ∀ i ω, (B i ω).PosSemidef)
    (htraceD : ∀ i ω, trace (D i ω) = 1) (htraceB : ∀ i ω, trace (B i ω) = 1)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hdim : ∀ i, (Fintype.card (ι i) : ℝ) ≤ χ i ^ c)
    (hmeas : ∀ i, Measurable (fun ω =>
      (vonNeumannEntropy (D i ω)-vonNeumannEntropy (B i ω)) / Real.log (χ i)))
    (hdist : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => (ν i).real {ω | δ < hermitianTraceNorm (D i ω-B i ω)}) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω,
      |(vonNeumannEntropy (D i ω)-vonNeumannEntropy (B i ω)) / Real.log (χ i)| ∂ν i)
      l (𝓝 0) := by
  have hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (ν i).real
      {ω | ε < |(vonNeumannEntropy (D i ω)-vonNeumannEntropy (B i ω)) / Real.log (χ i) - 0|})
      l (𝓝 0) := by
    intro ε hε
    simpa only [sub_zero] using entropy_difference_tendsto_probability_zero ν l D B χ c ε hc hε
      hD hB htraceD htraceB hχ hdim hdist
  have h := PhysicalNormalization.bounded_probability_limit_tendsto_mean_absolute_error ν l
    (fun i ω => (vonNeumannEntropy (D i ω)-vonNeumannEntropy (B i ω)) / Real.log (χ i)) 0 c
    hmeas
    (fun i ω => normalized_entropy_difference_bound (hD i ω) (hB i ω) (htraceD i ω)
      (htraceB i ω) (χ i) c (hχone i) (hdim i)) hprob
  simpa only [sub_zero] using h

end VaryingProbability

#print axioms mul_log_tangent_upper
#print axioms shifted_mul_log_tangent_upper
#print axioms shifted_mul_log_error
#print axioms unitary_normSq_column_sum
#print axioms unitary_normSq_row_sum
#print axioms conjugated_diagonal_entry
#print axioms trace_cfc_mul_eq_diagonal
#print axioms trace_mul_spectral_eq
#print axioms overlap_nonneg
#print axioms overlap_row_sum
#print axioms overlap_column_sum
#print axioms re_trace_cfc_mul_eq_overlap
#print axioms hermitianTraceNorm_eq_sum
#print axioms hermitianTraceNorm_nonneg
#print axioms abs_re_trace_cfc_mul_le
#print axioms weighted_sub_sum
#print axioms weighted_gradient_sum
#print axioms re_trace_cfc_mul_self
#print axioms shifted_energy_tangent
#print axioms density_eigenvalue_le_one
#print axioms shifted_log_gradient_bound
#print axioms shifted_energy_error
#print axioms shifted_energy_sub_le
#print axioms entropy_continuity_regulated
#print axioms hermitianTraceNorm_eq_zero_iff
#print axioms entropy_continuity_log
#print axioms neg_mul_log_le_two_sqrt
#print axioms entropy_continuity_sqrt
#print axioms entropy_continuity_scaled
#print axioms vonNeumannEntropy_marginal
#print axioms entropy_continuity_marginal
#print axioms entropy_difference_tendsto_probability_zero
#print axioms density_positive_spectral_sum
#print axioms vonNeumannEntropy_bounds
#print axioms normalized_entropy_difference_bound
#print axioms entropy_difference_tendsto_mean_absolute_error

end
end ReflectedEntropy.EntropyContinuity
