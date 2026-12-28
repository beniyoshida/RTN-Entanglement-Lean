import VonNeumannMatrix
import PhysicalNormalization

/-! # The actual purity/rank sandwich at the separate entropy endpoint -/
namespace ReflectedEntropy.VonNeumannEntropyAssembly
noncomputable section
open Matrix MeasureTheory Filter ReflectedState DensityEntropy VonNeumannMatrix
open scoped Topology
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

omit [DecidableEq A] in
theorem marginal_rank_le (C : Matrix A B ℂ) : (marginal C).rank ≤ C.rank := by
  have heq : marginal C = C * ((frobeniusSq C)⁻¹ • Cᴴ) := by
    rw [Matrix.mul_smul]
    rfl
  rw [heq]
  exact Matrix.rank_mul_le_left _ _

theorem renyi_two_le_vonNeumann_all (C : Matrix A B ℂ) :
    DensityEntropy.renyi C 2 ≤ DensityEntropy.vonNeumann C := by
  by_cases hC : C = 0
  · simp only [hC, PhysicalMatrixEntropy.renyi_zero 2 (by norm_num), vonNeumann_zero, le_refl]
  · exact renyi_two_le_vonNeumann C hC

theorem vonNeumann_coefficient_le_of_rank (C : Matrix A B ℂ) (χ d : ℝ)
    (hχ : 1 < χ) (hd : 0 ≤ d) (hrank : (C.rank : ℝ) ≤ χ ^ d) :
    DensityEntropy.vonNeumann C / Real.log χ ≤ d := by
  by_cases hC : C = 0
  · simpa only [hC, vonNeumann_zero, zero_div] using hd
  · have hpos : (0 : ℝ) < (marginal C).rank := by
      rw [← positiveSpectrum_card_eq_rank C]
      exact_mod_cast (positiveSpectrum_nonempty C hC).card_pos
    have hrcast : ((marginal C).rank : ℝ) ≤ (C.rank : ℝ) := by
      exact_mod_cast marginal_rank_le C
    have hr : ((marginal C).rank : ℝ) ≤ χ ^ d := hrcast.trans hrank
    apply (div_le_iff₀ (Real.log_pos hχ)).mpr
    calc
      _ ≤ Real.log ((marginal C).rank : ℝ) := marginal_vonNeumann_le_log_rank C hC
      _ ≤ Real.log (χ ^ d) := Real.log_le_log hpos hr
      _ = _ := by rw [Real.log_rpow (zero_lt_one.trans hχ)]

variable {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (M i)] [∀ i, Fintype (N i)] [∀ i, DecidableEq (M i)]

theorem vonNeumann_probability_of_renyi_two
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχ : ∀ i, 1 < χ i)
    (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (d : ℝ) (hd : 0 ≤ d) (hrank : ∀ i x, ((C i x).rank : ℝ) ≤ χ i ^ d)
    (hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |DensityEntropy.renyi (C i x) 2 / Real.log (χ i) - d|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|}) l (𝓝 0) := by
  intro ε hε
  have hbound (i : I) : (μ i).real {x |
      ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|} ≤
      (μ i).real {x | ε < |DensityEntropy.renyi (C i x) 2 / Real.log (χ i) - d|} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have hv := vonNeumann_coefficient_le_of_rank (C i x) (χ i) d (hχ i) hd (hrank i x)
    have hrv := div_le_div_of_nonneg_right (renyi_two_le_vonNeumann_all (C i x))
      (Real.log_pos (hχ i)).le
    have hr : DensityEntropy.renyi (C i x) 2 / Real.log (χ i) ≤ d := hrv.trans hv
    change ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d| at hx
    change ε < |DensityEntropy.renyi (C i x) 2 / Real.log (χ i) - d|
    rw [abs_of_nonpos (sub_nonpos.mpr hv)] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound (hprob ε hε)

theorem vonNeumann_probability_to_mean
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχ : ∀ i, 1 < χ i)
    (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ) (hC : ∀ i, Measurable (C i))
    (d c : ℝ) (hc : 0 ≤ c) (hdim : ∀ i, (Fintype.card (M i) : ℝ) ≤ χ i ^ c)
    (hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|}) l (𝓝 0)) :
    Tendsto (fun i => ∫ x,
      |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d| ∂μ i) l (𝓝 0) := by
  apply PhysicalNormalization.bounded_probability_limit_tendsto_mean_absolute_error μ l _ d c
  · intro i
    exact ((measurable_vonNeumann (A := M i) (B := N i)).comp (hC i)).div_const _
  · intro i x
    by_cases hz : C i x = 0
    · simpa only [hz, vonNeumann_zero, zero_div, abs_zero] using hc
    · exact marginal_vonNeumann_coefficient_bound (C i x) hz (χ i) c (hχ i) (hdim i)
  · exact hprob

#print axioms marginal_rank_le
#print axioms renyi_two_le_vonNeumann_all
#print axioms vonNeumann_coefficient_le_of_rank
#print axioms vonNeumann_probability_of_renyi_two
#print axioms vonNeumann_probability_to_mean
end
end ReflectedEntropy.VonNeumannEntropyAssembly
