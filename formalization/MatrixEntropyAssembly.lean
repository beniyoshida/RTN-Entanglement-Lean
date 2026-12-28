import PhysicalMatrixEntropy
import PurificationFamilyApprox

/-!
# Actual matrix entropy from a norm exponent and normalization

All zero matrices are included. The exact matrix identity handles their
total logarithms consistently, so the probability assembly does not assume
pointwise nonvanishing or remove a null set.
-/

namespace ReflectedEntropy.MatrixEntropyAssembly
noncomputable section
open Matrix MeasureTheory Filter ReflectedState SingularValueMoments SchattenInequalities
open SchattenMeasurable
open scoped Topology BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

theorem singularMoment_pos_of_ne_zero (C : Matrix A B ℂ) (p : ℝ) (hC : C ≠ 0) :
    0 < singularMoment C p := by
  have hsum : 0 < ∑ i, gramEigenvalue C i := by
    rw [gramEigenvalue_sum]
    exact (frobeniusSq_pos_iff C).mpr hC
  have hex : ∃ i, 0 < gramEigenvalue C i := by
    by_contra hn
    have H : ∑ i, gramEigenvalue C i ≤ 0 :=
      Finset.sum_nonpos (fun i _ => le_of_not_gt (not_exists.mp hn i))
    linarith
  obtain ⟨i, hi⟩ := hex
  have hs : 0 < singularValue C i := Real.sqrt_pos.mpr hi
  have hm : i ∈ positiveSingularSpectrum C := by simp [positiveSingularSpectrum, hs]
  exact (Real.rpow_pos_of_pos hs p).trans_le
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (singularValue_nonneg C j) p) hm)

theorem schatten_pos_of_ne_zero (C : Matrix A B ℂ) (p : ℝ) (hC : C ≠ 0) :
    0 < schatten C p := Real.rpow_pos_of_pos (singularMoment_pos_of_ne_zero C p hC) _

theorem schatten_zero (p : ℝ) (hp : 0 < p) : schatten (0 : Matrix A B ℂ) p = 0 := by
  have h : singularMoment (0 : Matrix A B ℂ) p = 0 := by
    apply le_antisymm _ (singularMoment_nonneg _ _)
    have H := singularMoment_le_card_frobenius (0 : Matrix A B ℂ) p hp
    simpa [frobeniusNorm, frobeniusSq, Real.zero_rpow hp.ne'] using H
  rw [schatten, h, Real.zero_rpow (by positivity : 1 / p ≠ 0)]

theorem renyi_eq_log_schatten_add_correction (C : Matrix A B ℂ)
    (n χ : ℝ) (hn : 1 < n) (hχ : 1 < χ) :
    DensityEntropy.renyi C n / Real.log χ =
      ((2 * n) / (n - 1)) * (-Real.log (schatten C (2 * n)) / Real.log χ) +
        (n / (n - 1)) * (Real.log (frobeniusSq C) / Real.log χ) := by
  by_cases hC : C = 0
  · subst C
    simp [PhysicalMatrixEntropy.renyi_zero n (by linarith), schatten_zero (2 * n) (by linarith),
      frobeniusSq]
  · rw [PhysicalMatrixEntropy.renyi_eq_schatten_normalization C n χ hn,
      PhysicalNormalization.normalized_entropy_eq_raw_add_correction n _ _ χ hn
        (schatten_pos_of_ne_zero C (2 * n) hC) ((frobeniusSq_pos_iff C).mpr hC) hχ]
    unfold RealReplicaLimit.entropyCoefficient
    ring

section VaryingDimensions
variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {M N : I → Type*} [∀ i, Fintype (M i)] [∀ i, Fintype (N i)] [∀ i, DecidableEq (M i)]

/-- Final probability assembly for an actual coefficient matrix. -/
theorem renyi_tendsto_probability
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (χ : I → ℝ) (n F : ℝ) (hn : 1 < n)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hraw : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real {ω |
      δ < |-Real.log (schatten (C i ω) (2 * n)) / Real.log (χ i) - F|}) l (𝓝 0))
    (hT : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real
      {ω | δ < |frobeniusSq (C i ω) - 1|}) l (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (ν i).real {ω |
      ε < |DensityEntropy.renyi (C i ω) n / Real.log (χ i) - (2 * n) * F / (n - 1)|})
      l (𝓝 0) := by
  let b : ℝ := (2 * n) / (n - 1)
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hc := PhysicalNormalization.normalization_correction_tendsto_probability_zero
    ν l (fun i ω => frobeniusSq (C i ω)) χ (n / (n - 1)) (ε / 2)
    (half_pos hε) hχone hχ hT
  have hbound : ∀ i, (ν i).real {ω |
      ε < |DensityEntropy.renyi (C i ω) n / Real.log (χ i) - (2 * n) * F / (n - 1)|} ≤
      (ν i).real {ω | ε / (2 * b) <
        |-Real.log (schatten (C i ω) (2 * n)) / Real.log (χ i) - F|} +
      (ν i).real {ω | ε / 2 < |(n / (n - 1)) *
        (Real.log (frobeniusSq (C i ω)) / Real.log (χ i))|} := by
    intro i
    apply (measureReal_mono (show _ ⊆ _ ∪ _ from ?_)).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases hr : ε / (2 * b) <
        |-Real.log (schatten (C i ω) (2 * n)) / Real.log (χ i) - F|
    · exact Or.inl hr
    by_cases ht : ε / 2 < |(n / (n - 1)) *
        (Real.log (frobeniusSq (C i ω)) / Real.log (χ i))|
    · exact Or.inr ht
    have hrle : b * |-Real.log (schatten (C i ω) (2 * n)) / Real.log (χ i) - F| ≤ ε / 2 := by
      have H := mul_le_mul_of_nonneg_left (le_of_not_gt hr) hb.le
      have he : b * (ε / (2 * b)) = ε / 2 := by field_simp; ring
      rwa [he] at H
    have hid : DensityEntropy.renyi (C i ω) n / Real.log (χ i) - (2 * n) * F / (n - 1) =
        b * (-Real.log (schatten (C i ω) (2 * n)) / Real.log (χ i) - F) +
          (n / (n - 1)) * (Real.log (frobeniusSq (C i ω)) / Real.log (χ i)) := by
      rw [renyi_eq_log_schatten_add_correction _ n _ hn (hχone i)]
      dsimp only [b]
      ring
    change ε < |DensityEntropy.renyi (C i ω) n / Real.log (χ i) - (2 * n) * F / (n - 1)| at hω
    rw [hid] at hω
    have H := abs_add (b * (-Real.log (schatten (C i ω) (2 * n)) / Real.log (χ i) - F))
      ((n / (n - 1)) * (Real.log (frobeniusSq (C i ω)) / Real.log (χ i)))
    rw [abs_mul, abs_of_pos hb] at H
    exact False.elim (by linarith [le_of_not_gt ht])
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound
    (by simpa using (hraw (ε / (2 * b)) (div_pos hε (mul_pos (by norm_num) hb))).add hc)

theorem renyi_tendsto_mean_absolute_error
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (hC : ∀ i, Measurable (C i)) (χ : I → ℝ) (n F c : ℝ) (hn : 1 < n) (hc : 0 ≤ c)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hdim : ∀ i, (Fintype.card (M i) : ℝ) ≤ χ i ^ c)
    (hraw : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real {ω |
      δ < |-Real.log (schatten (C i ω) (2 * n)) / Real.log (χ i) - F|}) l (𝓝 0))
    (hT : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real
      {ω | δ < |frobeniusSq (C i ω) - 1|}) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω,
      |DensityEntropy.renyi (C i ω) n / Real.log (χ i) - (2 * n) * F / (n - 1)| ∂ν i)
      l (𝓝 0) :=
  PhysicalMatrixEntropy.matrix_renyi_probability_to_mean ν l C hC χ hχone n
    ((2 * n) * F / (n - 1)) c hn hc hdim
    (renyi_tendsto_probability ν l C χ n F hn hχone hχ hraw hT)

end VaryingDimensions
#print axioms singularMoment_pos_of_ne_zero
#print axioms schatten_pos_of_ne_zero
#print axioms schatten_zero
#print axioms renyi_eq_log_schatten_add_correction
#print axioms renyi_tendsto_probability
#print axioms renyi_tendsto_mean_absolute_error
end
end ReflectedEntropy.MatrixEntropyAssembly
