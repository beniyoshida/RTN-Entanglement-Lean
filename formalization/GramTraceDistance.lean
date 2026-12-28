/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache License 2.0; see QICLean-LICENSE in this directory.
The eigenbasis rotation argument is adapted and strengthened from
QICLean/Entropy/ConditionalMovement/EntropyContinuity.lean,
traceDistance_gram_squared (QICLean main, accessed 2026-10-09).
That source attributes its argument to openai/math (Apache-2.0), commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a,
lean/OAI/MathematicalPhysics/PEPSMove/EntropyContinuity.lean.
Changes: genuine functional-calculus trace norm from EntropyContinuity,
Lean 4.19 port, arbitrary Frobenius norms, and entropy corollaries.
-/
import EntropyContinuity
import SchattenInequalities

/-!
# From coefficient-matrix distance to actual marginal trace distance

The Gram-map estimate uses the eigenbasis of CCᴴ-DDᴴ and scalar
Cauchy--Schwarz. It is independent of a matrix Schatten Hölder theorem.
-/

namespace ReflectedEntropy.GramTraceDistance

open Matrix ReflectedState SchattenInequalities EntropyContinuity
open scoped BigOperators ComplexOrder

noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

omit [DecidableEq A] in
theorem frobeniusSq_eq_sum_norm_sq (C : Matrix A B ℂ) :
    frobeniusSq C = ∑ ij : A × B, ‖C ij.1 ij.2‖ ^ 2 := by
  simp [frobeniusSq, Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]

theorem frobeniusSq_unitary_left (U : Matrix.unitaryGroup A ℂ) (C : Matrix A B ℂ) :
    frobeniusSq ((U : Matrix A A ℂ) * C) = frobeniusSq C := by
  apply Complex.ofReal_injective
  rw [← trace_gram, ← trace_gram, Matrix.conjTranspose_mul]
  have hu : (U : Matrix A A ℂ)ᴴ * (U : Matrix A A ℂ) = 1 := unitary.coe_star_mul_self U
  calc
    _ = trace ((U : Matrix A A ℂ) * (C*Cᴴ) * (U : Matrix A A ℂ)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = trace ((U : Matrix A A ℂ)ᴴ * (U : Matrix A A ℂ) * (C*Cᴴ)) := trace_mul_cycle _ _ _
    _ = _ := by rw [hu, Matrix.one_mul]

theorem frobeniusNorm_unitary_left (U : Matrix.unitaryGroup A ℂ) (C : Matrix A B ℂ) :
    frobeniusNorm ((U : Matrix A A ℂ) * C) = frobeniusNorm C := by
  rw [frobeniusNorm, frobeniusSq_unitary_left, frobeniusNorm]

theorem norm_sq_sub_norm_sq_le (a b : ℂ) :
    |‖a‖^2-‖b‖^2| ≤ ‖a-b‖*(‖a‖+‖b‖) := by
  have h := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b)
    (add_nonneg (norm_nonneg a) (norm_nonneg b))
  calc
    _ = |‖a‖-‖b‖| * (‖a‖+‖b‖) := by
      rw [show ‖a‖^2-‖b‖^2 = (‖a‖-‖b‖)*(‖a‖+‖b‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    _ ≤ _ := h

omit [DecidableEq A] in
theorem sum_norm_add_sq_le (C D : Matrix A B ℂ) :
    (∑ ij : A × B, (‖C ij.1 ij.2‖+‖D ij.1 ij.2‖)^2) ≤
      (frobeniusNorm C+frobeniusNorm D)^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ij : A × B => ‖C ij.1 ij.2‖) (fun ij : A × B => ‖D ij.1 ij.2‖)
  rw [← frobeniusSq_eq_sum_norm_sq, ← frobeniusSq_eq_sum_norm_sq] at hc
  have hcross : (∑ ij : A × B, ‖C ij.1 ij.2‖*‖D ij.1 ij.2‖) ≤
      frobeniusNorm C * frobeniusNorm D := by
    apply le_of_sq_le_sq _ (mul_nonneg (frobeniusNorm_nonneg C) (frobeniusNorm_nonneg D))
    simpa only [mul_pow, frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg C),
      Real.sq_sqrt (frobeniusSq_nonneg D)] using hc
  have he : (∑ ij : A × B, (‖C ij.1 ij.2‖+‖D ij.1 ij.2‖)^2) =
      frobeniusSq C + frobeniusSq D +
        2*(∑ ij : A × B, ‖C ij.1 ij.2‖*‖D ij.1 ij.2‖) := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← frobeniusSq_eq_sum_norm_sq, ← frobeniusSq_eq_sum_norm_sq]
    ring
  rw [he]
  have hC : (frobeniusNorm C)^2 = frobeniusSq C := Real.sq_sqrt (frobeniusSq_nonneg C)
  have hD : (frobeniusNorm D)^2 = frobeniusSq D := Real.sq_sqrt (frobeniusSq_nonneg D)
  nlinarith

/-- The actual Gram-map trace-distance estimate, for arbitrary rectangular
coefficient matrices and arbitrary Frobenius norms. -/
theorem gram_traceNorm_sub_le (C D : Matrix A B ℂ) :
    hermitianTraceNorm (C*Cᴴ-D*Dᴴ) ≤
      (frobeniusNorm C+frobeniusNorm D)*frobeniusNorm (C-D) := by
  let hH := (Matrix.isHermitian_mul_conjTranspose_self C).sub
    (Matrix.isHermitian_mul_conjTranspose_self D)
  let U := hH.eigenvectorUnitary
  let V := star U
  let C' := (V : Matrix A A ℂ)*C
  let D' := (V : Matrix A A ℂ)*D
  have hC : frobeniusNorm C' = frobeniusNorm C := frobeniusNorm_unitary_left V C
  have hD : frobeniusNorm D' = frobeniusNorm D := frobeniusNorm_unitary_left V D
  have hdiff : frobeniusSq (C'-D') = frobeniusSq (C-D) := by
    rw [show C'-D' = (V : Matrix A A ℂ)*(C-D) by simp only [C', D', Matrix.mul_sub]]
    exact frobeniusSq_unitary_left V (C-D)
  have hdiag : C'*C'ᴴ-D'*D'ᴴ = diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    have hspec := hH.spectral_theorem
    change C*Cᴴ-D*Dᴴ = (U : Matrix A A ℂ)*diagonal
      (fun i => (hH.eigenvalues i : ℂ))*star (U : Matrix A A ℂ) at hspec
    have hh := congrArg (fun H : Matrix A A ℂ => star (U : Matrix A A ℂ)*H*
      (U : Matrix A A ℂ)) hspec
    have hu : star (U : Matrix A A ℂ)*(U : Matrix A A ℂ) = 1 := unitary.coe_star_mul_self U
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star (U : Matrix A A ℂ)) (U : Matrix A A ℂ),
      hu, Matrix.one_mul, Matrix.mul_one] at hh
    rw [← hh]
    simp only [C', D', V, unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hrow (i : A) : hH.eigenvalues i = ∑ j, (‖C' i j‖^2-‖D' i j‖^2) := by
    have hh := congrArg (fun H : Matrix A A ℂ => (H i i).re) hdiag
    simpa only [Matrix.sub_apply, Complex.sub_re, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_eq, Complex.ofReal_re, Complex.re_sum, RCLike.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Finset.sum_sub_distrib] using hh.symm
  have hsum : ∑ i, |hH.eigenvalues i| ≤
      ∑ ij : A × B, ‖(C'-D') ij.1 ij.2‖*(‖C' ij.1 ij.2‖+‖D' ij.1 ij.2‖) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    rw [hrow]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => norm_sq_sub_norm_sq_le _ _
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ij : A × B => ‖(C'-D') ij.1 ij.2‖)
    (fun ij : A × B => ‖C' ij.1 ij.2‖+‖D' ij.1 ij.2‖)
  have hb := sum_norm_add_sq_le C' D'
  rw [hC, hD] at hb
  rw [← frobeniusSq_eq_sum_norm_sq, hdiff] at hc
  have hnonneg : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsquare := (sq_le_sq₀ hnonneg (hnonneg.trans hsum)).mpr hsum
  rw [hermitianTraceNorm_eq_sum hH]
  apply le_of_sq_le_sq _ (mul_nonneg
    (add_nonneg (frobeniusNorm_nonneg C) (frobeniusNorm_nonneg D)) (frobeniusNorm_nonneg _))
  calc
    _ ≤ _ := hsquare
    _ ≤ frobeniusSq (C-D)*(∑ ij : A × B, (‖C' ij.1 ij.2‖+‖D' ij.1 ij.2‖)^2) := hc
    _ ≤ frobeniusSq (C-D)*(frobeniusNorm C+frobeniusNorm D)^2 :=
      mul_le_mul_of_nonneg_left hb (frobeniusSq_nonneg _)
    _ = _ := by
      rw [mul_pow, show (frobeniusNorm (C-D))^2 = frobeniusSq (C-D) from
        Real.sq_sqrt (frobeniusSq_nonneg _)]
      ring

theorem gram_traceNorm_sub_le_two (C D : Matrix A B ℂ)
    (hC : frobeniusNorm C = 1) (hD : frobeniusNorm D = 1) :
    hermitianTraceNorm (C*Cᴴ-D*Dᴴ) ≤ 2*frobeniusNorm (C-D) := by
  simpa only [hC, hD, one_add_one_eq_two] using gram_traceNorm_sub_le C D

def normalizedCoefficient (C : Matrix A B ℂ) : Matrix A B ℂ :=
  (((frobeniusNorm C)⁻¹ : ℝ) : ℂ) • C

omit [DecidableEq A] in
theorem normalizedCoefficient_frobeniusNorm (C : Matrix A B ℂ) (hC : C ≠ 0) :
    frobeniusNorm (normalizedCoefficient C) = 1 := by
  have hp : 0 < frobeniusNorm C := Real.sqrt_pos.mpr ((frobeniusSq_pos_iff C).mpr hC)
  rw [normalizedCoefficient, frobeniusNorm_smul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
  exact inv_mul_cancel₀ hp.ne'

omit [DecidableEq A] in
/-- The normalized coefficient Gram matrix is exactly the existing actual
reflected marginal, including the common zero convention at C=0. -/
theorem normalizedCoefficient_gram (C : Matrix A B ℂ) :
    normalizedCoefficient C * (normalizedCoefficient C)ᴴ = marginal C := by
  have hs : (frobeniusNorm C)^2 = frobeniusSq C := Real.sq_sqrt (frobeniusSq_nonneg C)
  have hc : (((frobeniusNorm C)⁻¹ : ℝ) : ℂ) * (((frobeniusNorm C)⁻¹ : ℝ) : ℂ) =
      (((frobeniusSq C)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← sq, inv_pow, hs]
  rw [normalizedCoefficient, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hc]
  ext i j
  simp only [marginal, Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
  rfl

theorem marginal_traceNorm_sub_le (C D : Matrix A B ℂ) (hC : C ≠ 0) (hD : D ≠ 0) :
    hermitianTraceNorm (marginal C-marginal D) ≤
      2*frobeniusNorm (normalizedCoefficient C-normalizedCoefficient D) := by
  rw [← normalizedCoefficient_gram C, ← normalizedCoefficient_gram D]
  exact gram_traceNorm_sub_le_two _ _
    (normalizedCoefficient_frobeniusNorm C hC) (normalizedCoefficient_frobeniusNorm D hD)

omit [DecidableEq A] in
/-- Normalizing an actual nonzero purification preserves a small
relative Frobenius error. The denominator is the reference norm. -/
theorem normalizedCoefficient_sub_le (C D : Matrix A B ℂ) (hC : C ≠ 0) (hD : D ≠ 0) :
    frobeniusNorm (normalizedCoefficient C-normalizedCoefficient D) ≤
      2*frobeniusNorm (C-D)/frobeniusNorm D := by
  have hx : 0 < frobeniusNorm C := Real.sqrt_pos.mpr ((frobeniusSq_pos_iff C).mpr hC)
  have hy : 0 < frobeniusNorm D := Real.sqrt_pos.mpr ((frobeniusSq_pos_iff D).mpr hD)
  have hid : |(frobeniusNorm C)⁻¹-(frobeniusNorm D)⁻¹| * frobeniusNorm C =
      |frobeniusNorm C-frobeniusNorm D|/frobeniusNorm D := by
    have he : (frobeniusNorm C)⁻¹-(frobeniusNorm D)⁻¹ =
        (frobeniusNorm D-frobeniusNorm C)/(frobeniusNorm C*frobeniusNorm D) := by
      field_simp
    rw [he, abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy, abs_sub_comm]
    field_simp
    ring
  have heq : normalizedCoefficient C-normalizedCoefficient D =
      (((frobeniusNorm D)⁻¹ : ℝ) : ℂ) • (C-D) +
        ((((frobeniusNorm C)⁻¹ : ℝ) : ℂ)-(((frobeniusNorm D)⁻¹ : ℝ) : ℂ)) • C := by
    ext i j
    simp only [normalizedCoefficient, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  refine (frobeniusNorm_add_le _ _).trans ?_
  rw [frobeniusNorm_smul, frobeniusNorm_smul, ← Complex.ofReal_sub]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hy]
  rw [hid]
  calc
    (frobeniusNorm D)⁻¹*frobeniusNorm (C-D) +
      |frobeniusNorm C-frobeniusNorm D|/frobeniusNorm D ≤
      (frobeniusNorm D)⁻¹*frobeniusNorm (C-D) +
        frobeniusNorm (C-D)/frobeniusNorm D :=
      add_le_add_left (div_le_div_of_nonneg_right (frobeniusNorm_sub_le C D) hy.le) _
    _ = _ := by ring

theorem marginal_traceNorm_sub_le_relative (C D : Matrix A B ℂ) (hC : C ≠ 0) (hD : D ≠ 0) :
    hermitianTraceNorm (marginal C-marginal D) ≤
      4*frobeniusNorm (C-D)/frobeniusNorm D := by
  calc
    _ ≤ 2*frobeniusNorm (normalizedCoefficient C-normalizedCoefficient D) :=
      marginal_traceNorm_sub_le C D hC hD
    _ ≤ 2*(2*frobeniusNorm (C-D)/frobeniusNorm D) :=
      mul_le_mul_of_nonneg_left (normalizedCoefficient_sub_le C D hC hD) (by norm_num)
    _ = _ := by ring

/-- Purification distance now controls entropy for the actual normalized
marginals. No trace-distance bound is an input to this theorem. -/
theorem marginal_entropy_sub_le [Nonempty A] (C D : Matrix A B ℂ)
    (hC : C ≠ 0) (hD : D ≠ 0)
    (hnear : frobeniusNorm (normalizedCoefficient C-normalizedCoefficient D) ≤ 1/2) :
    |vonNeumannEntropy (marginal C)-vonNeumannEntropy (marginal D)| ≤
      3*Real.sqrt (2*frobeniusNorm (normalizedCoefficient C-normalizedCoefficient D))*
        (4+Real.log (Fintype.card A : ℝ)) := by
  have hdist := marginal_traceNorm_sub_le C D hC hD
  have hdistone : hermitianTraceNorm (marginal C-marginal D) ≤ 1 := by linarith
  have h := entropy_continuity_sqrt (marginal_posSemidef C) (marginal_posSemidef D)
    (marginal_trace_one C hC) (marginal_trace_one D hD) hdistone
  have hd : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (inferInstance : Nonempty A))
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) (by norm_num))
    (by have := Real.log_nonneg hd; linarith))

section VaryingProbability

open MeasureTheory Filter Topology

variable {I : Type*} {Ω : I → Type*} {ι κ : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (ι i)]
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (C D : (i : I) → Ω i → Matrix (ι i) (κ i) ℂ)

theorem marginal_traceNorm_tendsto_probability_zero (δ : ℝ) (hδ : 0 < δ)
    (hC : ∀ i ω, C i ω ≠ 0) (hD : ∀ i ω, D i ω ≠ 0)
    (hrelative : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (ν i).real
      {ω | ε < frobeniusNorm (C i ω-D i ω)/frobeniusNorm (D i ω)}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real
      {ω | δ < hermitianTraceNorm (marginal (C i ω)-marginal (D i ω))}) l (𝓝 0) := by
  have hbound : ∀ i, (ν i).real
      {ω | δ < hermitianTraceNorm (marginal (C i ω)-marginal (D i ω))} ≤
      (ν i).real {ω | δ/4 < frobeniusNorm (C i ω-D i ω)/frobeniusNorm (D i ω)} := by
    intro i
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have h := marginal_traceNorm_sub_le_relative (C i ω) (D i ω) (hC i ω) (hD i ω)
    change δ < _ at hω
    change δ/4 < _
    rw [mul_div_assoc] at h
    linarith
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound (hrelative (δ/4) (by positivity))

/-- A relative approximation of actual coefficient matrices transfers to
the normalized reflected entropy in probability. -/
theorem marginal_entropy_difference_tendsto_probability_zero [∀ i, Nonempty (ι i)]
    (χ : I → ℝ) (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hC : ∀ i ω, C i ω ≠ 0) (hD : ∀ i ω, D i ω ≠ 0)
    (hχ : Tendsto χ l atTop) (hdim : ∀ i, (Fintype.card (ι i) : ℝ) ≤ χ i ^ c)
    (hrelative : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (ν i).real
      {ω | ε < frobeniusNorm (C i ω-D i ω)/frobeniusNorm (D i ω)}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real {ω | ε <
      |(vonNeumannEntropy (marginal (C i ω))-vonNeumannEntropy (marginal (D i ω)))/Real.log (χ i)|})
      l (𝓝 0) := by
  exact entropy_difference_tendsto_probability_zero ν l
    (fun i ω => marginal (C i ω)) (fun i ω => marginal (D i ω)) χ c ε hc hε
    (fun i ω => marginal_posSemidef (C i ω)) (fun i ω => marginal_posSemidef (D i ω))
    (fun i ω => marginal_trace_one (C i ω) (hC i ω))
    (fun i ω => marginal_trace_one (D i ω) (hD i ω)) hχ hdim
    (fun δ hδ => marginal_traceNorm_tendsto_probability_zero ν l C D δ hδ hC hD hrelative)

/-- The corresponding mean transfer follows from actual density entropy
bounds; measurability of the entropy observable remains explicit. -/
theorem marginal_entropy_difference_tendsto_mean_absolute_error [∀ i, Nonempty (ι i)]
    (χ : I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hC : ∀ i ω, C i ω ≠ 0) (hD : ∀ i ω, D i ω ≠ 0)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hdim : ∀ i, (Fintype.card (ι i) : ℝ) ≤ χ i ^ c)
    (hmeas : ∀ i, Measurable (fun ω =>
      (vonNeumannEntropy (marginal (C i ω))-vonNeumannEntropy (marginal (D i ω)))/Real.log (χ i)))
    (hrelative : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (ν i).real
      {ω | ε < frobeniusNorm (C i ω-D i ω)/frobeniusNorm (D i ω)}) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω,
      |(vonNeumannEntropy (marginal (C i ω))-vonNeumannEntropy (marginal (D i ω)))/Real.log (χ i)| ∂ν i)
      l (𝓝 0) := by
  exact entropy_difference_tendsto_mean_absolute_error ν l
    (fun i ω => marginal (C i ω)) (fun i ω => marginal (D i ω)) χ c hc
    (fun i ω => marginal_posSemidef (C i ω)) (fun i ω => marginal_posSemidef (D i ω))
    (fun i ω => marginal_trace_one (C i ω) (hC i ω))
    (fun i ω => marginal_trace_one (D i ω) (hD i ω)) hχone hχ hdim hmeas
    (fun δ hδ => marginal_traceNorm_tendsto_probability_zero ν l C D δ hδ hC hD hrelative)

end VaryingProbability

#print axioms frobeniusSq_eq_sum_norm_sq
#print axioms frobeniusSq_unitary_left
#print axioms frobeniusNorm_unitary_left
#print axioms norm_sq_sub_norm_sq_le
#print axioms sum_norm_add_sq_le
#print axioms gram_traceNorm_sub_le
#print axioms gram_traceNorm_sub_le_two
#print axioms normalizedCoefficient_frobeniusNorm
#print axioms normalizedCoefficient_gram
#print axioms marginal_traceNorm_sub_le
#print axioms normalizedCoefficient_sub_le
#print axioms marginal_traceNorm_sub_le_relative
#print axioms marginal_entropy_sub_le
#print axioms marginal_traceNorm_tendsto_probability_zero
#print axioms marginal_entropy_difference_tendsto_probability_zero
#print axioms marginal_entropy_difference_tendsto_mean_absolute_error

end
end ReflectedEntropy.GramTraceDistance
