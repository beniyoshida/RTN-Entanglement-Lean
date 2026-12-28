import VonNeumannEntropyAssembly
import MatrixEntropyAssembly
import MomentTail
import Mathlib.Analysis.SpecificLimits.Normed

/-! # An actual fourth-moment upper bound gives the entropy endpoint

The proof uses Markov, normalization and rank. It does not use polynomial
anti-concentration and handles zero coefficients on the normalization bad set.
-/
namespace ReflectedEntropy.PurityEntropyAssembly
noncomputable section
open Matrix MeasureTheory Filter ReflectedState DensityEntropy SingularValueMoments
open VonNeumannMatrix VonNeumannEntropyAssembly
open scoped Topology
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

theorem renyi_two_eq_singular_ratio (C : Matrix A B ℂ) :
    DensityEntropy.renyi C 2 = -Real.log (singularMoment C 4 / frobeniusSq C ^ 2) := by
  rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace C 2 (by norm_num),
    PhysicalMatrixEntropy.marginal_moment_eq_normalized_singularMoment C 2 (by norm_num)]
  norm_num [Real.rpow_two]
  ring

theorem renyi_two_lower_of_moment_bound (C : Matrix A B ℂ) (χ d ε : ℝ)
    (hχ : 1 < χ) (hF : 1 / 2 ≤ frobeniusSq C)
    (hM : singularMoment C 4 ≤ χ ^ (-d + ε / 2))
    (hlog : Real.log 4 / Real.log χ ≤ ε / 2) :
    d - ε ≤ DensityEntropy.renyi C 2 / Real.log χ := by
  have hFpos : 0 < frobeniusSq C := by linarith
  have hC : C ≠ 0 := (frobeniusSq_pos_iff C).mp hFpos
  have hMpos := MatrixEntropyAssembly.singularMoment_pos_of_ne_zero C 4 hC
  have hFtwo : (1 / 4 : ℝ) ≤ frobeniusSq C ^ 2 := by nlinarith
  have hratio : singularMoment C 4 / frobeniusSq C ^ 2 ≤ 4 * χ ^ (-d + ε / 2) := by
    calc
      _ ≤ singularMoment C 4 / (1 / 4) :=
        div_le_div_of_nonneg_left hMpos.le (by norm_num) hFtwo
      _ = 4 * singularMoment C 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hl := Real.log_le_log (div_pos hMpos (sq_pos_of_pos hFpos)) hratio
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hχ) _).ne',
    Real.log_rpow (zero_lt_one.trans hχ)] at hl
  rw [renyi_two_eq_singular_ratio]
  apply (le_div_iff₀ (Real.log_pos hχ)).mpr
  have hlog' := (div_le_iff₀ (Real.log_pos hχ)).mp hlog
  nlinarith

variable {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (M i)] [∀ i, Fintype (N i)] [∀ i, DecidableEq (M i)]

theorem vonNeumann_probability_of_fourth_moment
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (d K : ℝ) (hd : 0 ≤ d) (hrank : ∀ i x, ((C i x).rank : ℝ) ≤ χ i ^ d)
    (hint : ∀ i, Integrable (fun x => singularMoment (C i x) 4) (μ i))
    (hmoment : ∀ᶠ i in l, (∫ x, singularMoment (C i x) 4 ∂μ i) ≤ K * χ i ^ (-d))
    (hnorm : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusSq (C i x) - 1|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|}) l (𝓝 0) := by
  intro ε hε
  have hlog : ∀ᶠ i in l, Real.log 4 / Real.log (χ i) ≤ ε / 2 :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hχ)).eventually
      (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 2))
  have htail : ∀ᶠ i in l,
      (μ i).real {x | χ i ^ (-d + ε / 2) < singularMoment (C i x) 4} ≤
        K * χ i ^ (-ε / 2) := by
    filter_upwards [hmoment] with i hi
    have H := MomentTail.measure_gt_le_bound_div (μ i) (fun x => singularMoment (C i x) 4) 1
      (χ i ^ (-d + ε / 2)) (K * χ i ^ (-d))
      (fun x => singularMoment_nonneg (C i x) 4) (by simpa only [pow_one] using hint i)
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hχone i)) _) (by simpa only [pow_one] using hi)
    convert H using 1
    rw [pow_one, mul_div_assoc, ← Real.rpow_sub (zero_lt_one.trans (hχone i))]
    congr 1
    congr 1
    ring
  have hbound : ∀ᶠ i in l,
      (μ i).real {x | ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|} ≤
      (μ i).real {x | (1 / 2 : ℝ) < |frobeniusSq (C i x) - 1|} + K * χ i ^ (-ε / 2) := by
    filter_upwards [hlog, htail] with i hil hit
    apply (measureReal_mono (show
      {x | ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|} ⊆
      {x | (1 / 2 : ℝ) < |frobeniusSq (C i x) - 1|} ∪
        {x | χ i ^ (-d + ε / 2) < singularMoment (C i x) 4} from ?_)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left hit _))
    intro x hx
    by_contra h
    have hF : |frobeniusSq (C i x) - 1| ≤ 1 / 2 := by
      by_contra hF
      exact h (Or.inl (lt_of_not_ge hF))
    have hM : singularMoment (C i x) 4 ≤ χ i ^ (-d + ε / 2) := by
      by_contra hM
      exact h (Or.inr (lt_of_not_ge hM))
    have hflower : 1 / 2 ≤ frobeniusSq (C i x) := by have H := abs_le.mp hF; linarith
    have hlow := (renyi_two_lower_of_moment_bound (C i x) (χ i) d ε (hχone i)
      hflower hM hil).trans (div_le_div_of_nonneg_right
        (renyi_two_le_vonNeumann_all (C i x)) (Real.log_pos (hχone i)).le)
    have hupp := vonNeumann_coefficient_le_of_rank (C i x) (χ i) d (hχone i) hd (hrank i x)
    change ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d| at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hupp)] at hx
    linarith
  have hdecay : Tendsto (fun i => K * χ i ^ (-ε / 2)) l (𝓝 0) := by
    have H : Tendsto (fun i => K * χ i ^ (-(ε / 2))) l (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by linarith : 0 < ε / 2)).comp hχ)
    simpa only [neg_div, mul_zero] using H
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound
    (by simpa only [add_zero] using (hnorm (1 / 2) (by norm_num)).add hdecay)

#print axioms renyi_two_eq_singular_ratio
#print axioms renyi_two_lower_of_moment_bound
#print axioms vonNeumann_probability_of_fourth_moment
end
end ReflectedEntropy.PurityEntropyAssembly
