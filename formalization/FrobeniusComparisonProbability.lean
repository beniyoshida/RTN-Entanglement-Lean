import SchattenInequalities
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Normalization and relative error for actual matrix comparisons

Actual Frobenius-square normalization and a vanishing Frobenius difference
transfer normalization to the comparison matrix and make the relative error
vanish. The event proofs include zero samples explicitly and require no
everywhere nonvanishing assumption.
-/
namespace ReflectedEntropy.FrobeniusComparisonProbability
noncomputable section
open Matrix MeasureTheory Filter ReflectedState SchattenInequalities
open scoped Topology
attribute [local instance] Classical.propDecidable
variable {A B : Type*} [Fintype A] [Fintype B]

theorem abs_frobeniusNorm_sub_one_le (C : Matrix A B ℂ) :
    |frobeniusNorm C - 1| ≤ |frobeniusSq C - 1| := by
  have hn := frobeniusNorm_nonneg C
  have hs : frobeniusNorm C ^ 2 = frobeniusSq C := Real.sq_sqrt (frobeniusSq_nonneg C)
  apply abs_le.mpr
  constructor
  · by_cases h : frobeniusNorm C ≤ 1
    · have hm := mul_nonneg hn (sub_nonneg.mpr h)
      nlinarith [neg_le_abs (frobeniusSq C - 1)]
    · nlinarith [abs_nonneg (frobeniusSq C - 1)]
  · by_cases h : 1 ≤ frobeniusNorm C
    · have hm := mul_nonneg hn (sub_nonneg.mpr h)
      nlinarith [le_abs_self (frobeniusSq C - 1)]
    · nlinarith [abs_nonneg (frobeniusSq C - 1)]

theorem abs_frobeniusSq_sub_one_le (C : Matrix A B ℂ)
    (hC : |frobeniusNorm C - 1| ≤ 1) :
    |frobeniusSq C - 1| ≤ 3 * |frobeniusNorm C - 1| := by
  have hn := frobeniusNorm_nonneg C
  have hs : frobeniusNorm C ^ 2 = frobeniusSq C := Real.sq_sqrt (frobeniusSq_nonneg C)
  have hhi : frobeniusNorm C + 1 ≤ 3 := by linarith [(abs_le.mp hC).2]
  calc
    _ = |frobeniusNorm C - 1| * (frobeniusNorm C + 1) := by
      rw [← hs, show frobeniusNorm C ^ 2 - 1 = (frobeniusNorm C - 1) * (frobeniusNorm C + 1) by ring,
        abs_mul, abs_of_nonneg (by linarith : 0 ≤ frobeniusNorm C + 1)]
    _ ≤ _ := by nlinarith [abs_nonneg (frobeniusNorm C - 1)]

theorem comparison_norm_deviation_le (C D : Matrix A B ℂ) :
    |frobeniusNorm D - 1| ≤ frobeniusNorm (C - D) + |frobeniusNorm C - 1| := by
  calc
    _ = |(frobeniusNorm D - frobeniusNorm C) + (frobeniusNorm C - 1)| := by congr 1; ring
    _ ≤ |frobeniusNorm D - frobeniusNorm C| + |frobeniusNorm C - 1| := abs_add _ _
    _ = |frobeniusNorm C - frobeniusNorm D| + |frobeniusNorm C - 1| := by rw [abs_sub_comm]
    _ ≤ _ := add_le_add_right (frobeniusNorm_sub_le C D) _

variable {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (l : Filter I) (C D : (i : I) → Ω i → Matrix (M i) (N i) ℂ)

theorem norm_normalization_probability
    (hC : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusSq (C i x) - 1|}) l (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusNorm (C i x) - 1|}) l (𝓝 0) := by
  intro δ hδ
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) (hC δ hδ)
  exact measureReal_mono (fun x hx => hx.trans_le (abs_frobeniusNorm_sub_one_le (C i x)))

theorem comparison_norm_normalization_probability
    (hC : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusSq (C i x) - 1|}) l (𝓝 0))
    (hdiff : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < frobeniusNorm (C i x - D i x)}) l (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusNorm (D i x) - 1|}) l (𝓝 0) := by
  intro δ hδ
  have hbound : ∀ i, (μ i).real {x | δ < |frobeniusNorm (D i x) - 1|} ≤
      (μ i).real {x | δ / 2 < |frobeniusNorm (C i x) - 1|} +
      (μ i).real {x | δ / 2 < frobeniusNorm (C i x - D i x)} := by
    intro i
    refine (measureReal_mono (show {x | δ < |frobeniusNorm (D i x) - 1|} ⊆
      {x | δ / 2 < |frobeniusNorm (C i x) - 1|} ∪
      {x | δ / 2 < frobeniusNorm (C i x - D i x)} from ?_)).trans (measureReal_union_le _ _)
    intro x hx
    change δ < |frobeniusNorm (D i x) - 1| at hx
    by_cases hnorm : δ / 2 < |frobeniusNorm (C i x) - 1|
    · exact Or.inl hnorm
    by_cases herr : δ / 2 < frobeniusNorm (C i x - D i x)
    · exact Or.inr herr
    have H := comparison_norm_deviation_le (C i x) (D i x)
    have hn := le_of_not_gt hnorm
    have he := le_of_not_gt herr
    exact False.elim (by linarith)
  apply squeeze_zero (fun _ => measureReal_nonneg) hbound
  simpa only [add_zero] using
    (norm_normalization_probability μ l C hC (δ / 2) (half_pos hδ)).add (hdiff (δ / 2) (half_pos hδ))

theorem comparison_square_normalization_probability
    (hC : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusSq (C i x) - 1|}) l (𝓝 0))
    (hdiff : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < frobeniusNorm (C i x - D i x)}) l (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusSq (D i x) - 1|}) l (𝓝 0) := by
  intro δ hδ
  let η := min 1 (δ / 3)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hbound : ∀ i, (μ i).real {x | δ < |frobeniusSq (D i x) - 1|} ≤
      (μ i).real {x | η < |frobeniusNorm (D i x) - 1|} := by
    intro i
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    by_contra hn
    have hnear : |frobeniusNorm (D i x) - 1| ≤ η := le_of_not_gt hn
    have H := abs_frobeniusSq_sub_one_le (D i x) (hnear.trans (min_le_left _ _))
    have he := hnear.trans (min_le_right _ _)
    exact (not_lt_of_ge (H.trans (by linarith))) hx
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound
    (comparison_norm_normalization_probability μ l C D hC hdiff η hη)

/-- Relative error vanishes from genuine comparison normalization and
absolute error. Samples with zero denominator lie in the normalization bad
event; they are not excluded by a pointwise hypothesis. -/
theorem relative_error_probability
    (hD : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusNorm (D i x) - 1|}) l (𝓝 0))
    (hdiff : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < frobeniusNorm (C i x - D i x)}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)}) l (𝓝 0) := by
  intro ε hε
  have hbound : ∀ i, (μ i).real {x | ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)} ≤
      (μ i).real {x | (1 / 2 : ℝ) < |frobeniusNorm (D i x) - 1|} +
      (μ i).real {x | ε / 2 < frobeniusNorm (C i x - D i x)} := by
    intro i
    refine (measureReal_mono (show {x | ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)} ⊆
      {x | (1 / 2 : ℝ) < |frobeniusNorm (D i x) - 1|} ∪
      {x | ε / 2 < frobeniusNorm (C i x - D i x)} from ?_)).trans (measureReal_union_le _ _)
    intro x hx
    by_cases hn : (1 / 2 : ℝ) < |frobeniusNorm (D i x) - 1|
    · exact Or.inl hn
    by_cases he : ε / 2 < frobeniusNorm (C i x - D i x)
    · exact Or.inr he
    have hlo : (1 / 2 : ℝ) ≤ frobeniusNorm (D i x) := by linarith [(abs_le.mp (le_of_not_gt hn)).1]
    have hden : 0 < frobeniusNorm (D i x) := by linarith
    have H : frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x) ≤ ε :=
      (div_le_iff₀ hden).mpr (by nlinarith [le_of_not_gt he])
    exact False.elim ((not_lt_of_ge H) hx)
  apply squeeze_zero (fun _ => measureReal_nonneg) hbound
  simpa only [add_zero] using (hD (1 / 2) (by norm_num)).add (hdiff (ε / 2) (half_pos hε))

#print axioms abs_frobeniusNorm_sub_one_le
#print axioms abs_frobeniusSq_sub_one_le
#print axioms comparison_norm_deviation_le
#print axioms norm_normalization_probability
#print axioms comparison_norm_normalization_probability
#print axioms comparison_square_normalization_probability
#print axioms relative_error_probability
end
end ReflectedEntropy.FrobeniusComparisonProbability
