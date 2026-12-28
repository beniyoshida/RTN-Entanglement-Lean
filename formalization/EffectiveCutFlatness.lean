import GramPairFlatness
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Two genuine half-cut tails imply effective purification flatness -/
namespace ReflectedEntropy.EffectiveCutFlatness
noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm ComplexOrder Topology

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty B]

theorem weighted_error_le_small (L : Matrix A B ℂ) {S : Matrix B B ℂ}
    (hS : S.PosSemidef) (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 3)
    (hL : ‖Lᴴ * L - 1‖ ≤ δ ^ 2) (hR : ‖S - 1‖ ≤ δ ^ 2) :
    ‖(L * hS.sqrt)ᴴ * (L * hS.sqrt) - 1‖ ≤ δ := by
  have hδsq : δ ^ 2 ≤ 1 := by nlinarith
  calc
    _ ≤ δ ^ 2 * (2 + δ ^ 2) :=
      GramPairFlatness.weighted_right_gram_error_of_flat L hS (δ ^ 2) (sq_nonneg _) hL hR
    _ ≤ δ ^ 2 * (2 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hδsq 2) (sq_nonneg _)
    _ = 3 * δ ^ 2 := by ring
    _ ≤ δ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hsmall)]

variable {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    [∀ i, DecidableEq (N i)] [∀ i, Nonempty (N i)]

theorem weighted_right_gram_tail_tendsto_zero
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχpos : ∀ i, 0 < χ i) (hχ : Tendsto χ l atTop)
    (L : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (S : (i : I) → Ω i → Matrix (N i) (N i) ℂ)
    (hS : ∀ i x, (S i x).PosSemidef)
    (α : ℝ) (hα : 0 < α)
    (hleft : Tendsto (fun i => (μ i).real {x |
      χ i ^ (-(2 * α)) < ‖(L i x)ᴴ * L i x - 1‖}) l (𝓝 0))
    (hright : Tendsto (fun i => (μ i).real {x |
      χ i ^ (-(2 * α)) < ‖S i x - 1‖}) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x |
      χ i ^ (-α) < ‖(L i x * (hS i x).sqrt)ᴴ * (L i x * (hS i x).sqrt) - 1‖}) l (𝓝 0) := by
  have hsmall : ∀ᶠ i in l, χ i ^ (-α) ≤ 1 / 3 :=
    (((tendsto_rpow_neg_atTop hα).comp hχ).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 3))).mono (fun _ h => h.le)
  have hbound : ∀ᶠ i in l,
      (μ i).real {x | χ i ^ (-α) <
        ‖(L i x * (hS i x).sqrt)ᴴ * (L i x * (hS i x).sqrt) - 1‖} ≤
      (μ i).real {x | χ i ^ (-(2 * α)) < ‖(L i x)ᴴ * L i x - 1‖} +
        (μ i).real {x | χ i ^ (-(2 * α)) < ‖S i x - 1‖} := by
    filter_upwards [hsmall] with i hi
    apply (measureReal_mono (show {x | χ i ^ (-α) <
      ‖(L i x * (hS i x).sqrt)ᴴ * (L i x * (hS i x).sqrt) - 1‖} ⊆
      {x | χ i ^ (-(2 * α)) < ‖(L i x)ᴴ * L i x - 1‖} ∪
        {x | χ i ^ (-(2 * α)) < ‖S i x - 1‖} from ?_)).trans
      (measureReal_union_le _ _)
    intro x hx
    by_contra h
    have hL : ‖(L i x)ᴴ * L i x - 1‖ ≤ χ i ^ (-(2 * α)) := by
      by_contra hL
      exact h (Or.inl (lt_of_not_ge hL))
    have hR : ‖S i x - 1‖ ≤ χ i ^ (-(2 * α)) := by
      by_contra hR
      exact h (Or.inr (lt_of_not_ge hR))
    have hpow : χ i ^ (-(2 * α)) = (χ i ^ (-α)) ^ 2 := by
      rw [pow_two, ← Real.rpow_add (hχpos i)]
      congr 1
      ring
    rw [hpow] at hL hR
    exact (not_le_of_gt hx)
      (weighted_error_le_small (L i x) (hS i x) _
        (Real.rpow_nonneg (hχpos i).le _) hi hL hR)
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound
    (by simpa only [add_zero] using hleft.add hright)

#print axioms weighted_error_le_small
#print axioms weighted_right_gram_tail_tendsto_zero
end
end ReflectedEntropy.EffectiveCutFlatness
