import CutGramRawFlatness
import CutGramComplement

/-! # Exact original/half bond normalization constants -/
namespace ReflectedEntropy.CutGramNormalization
noncomputable section
open CutGramCutGraph CutGramComplement CutGramGap CutGramMoment CutGramCardinality
  CutGramRawFlatness
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem half_totalDimension (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    totalDimension (fun e : HalfEdge ends side => d e.val) =
      ∏ e : E, if side (ends e).1 = true ∨ side (ends e).2 = true then (d e : ℝ) else 1 := by
  apply Fintype.prod_of_injective (fun e : HalfEdge ends side => e.val) Subtype.val_injective
  · intro e he
    have H : ¬(side (ends e).1 = true ∨ side (ends e).2 = true) := by
      intro H
      exact he ⟨⟨e, H⟩, rfl⟩
    exact if_neg H
  · intro e
    exact (if_pos e.property).symm

theorem original_cutDimension (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    cutDimension ends d side = ∏ e : CrossEdge ends side, (d e.val : ℝ) := by
  symm
  apply Fintype.prod_of_injective (fun e : CrossEdge ends side => e.val) Subtype.val_injective
  · intro e he
    have H : side (ends e).1 = side (ends e).2 := by
      by_contra H
      exact he ⟨⟨e, H⟩, rfl⟩
    exact if_pos H
  · intro e
    exact (if_neg e.property).symm

theorem half_cutDimension_eq_original (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) :
    cutDimension (halfEnds ends side) (fun e => d e.val)
      (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) = cutDimension ends d side := by
  exact (congrArg (cutDimension (halfEnds ends side) (fun e => d e.val))
    (half_baseCut ends bulk side)).trans ((cutDimension_half ends d side).trans
      (original_cutDimension ends d side).symm)

theorem cutDimension_complement (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    cutDimension ends d (complement side) = cutDimension ends d side := by
  apply Finset.prod_congr rfl
  intro e _
  cases ht : side (ends e).1 <;> cases hh : side (ends e).2 <;>
    simp [complement, ht, hh]

theorem half_totalDimension_product (ends : E → V × V) (d : E → ℕ) (side : V → Bool) :
    totalDimension (fun e : HalfEdge ends side => d e.val) *
      totalDimension (fun e : HalfEdge ends (complement side) => d e.val) =
      totalDimension d * cutDimension ends d side := by
  rw [half_totalDimension, half_totalDimension]
  unfold totalDimension cutDimension
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  cases ht : side (ends e).1 <;> cases hh : side (ends e).2 <;>
    simp [complement, ht, hh]

theorem half_ratio_product (ends : E → V × V) (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (bulk side : V → Bool) :
    (cutDimension (halfEnds ends side) (fun e => d e.val)
      (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) /
        totalDimension (fun e : HalfEdge ends side => d e.val)) *
      (cutDimension (halfEnds ends (complement side)) (fun e => d e.val)
        (baseCut (halfBulk ends bulk (complement side)) (halfCut ends bulk (complement side))) /
          totalDimension (fun e : HalfEdge ends (complement side) => d e.val)) =
      cutDimension ends d side / totalDimension d := by
  rw [half_cutDimension_eq_original, half_cutDimension_eq_original, cutDimension_complement,
    div_mul_div_comm, half_totalDimension_product]
  have HC : 0 < cutDimension ends d side :=
    Finset.prod_pos (fun e _ => by
      split_ifs
      · norm_num
      · exact_mod_cast hd e)
  have HD : 0 < totalDimension d := Finset.prod_pos (fun e _ => by exact_mod_cast hd e)
  field_simp
  ring

/-- The product of the two actual cutMap normalization scalars has exactly
the original cut-to-total bond normalization square. -/
theorem half_sqrt_ratio_product_sq (ends : E → V × V) (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (bulk side : V → Bool) :
    (Real.sqrt (cutDimension (halfEnds ends side) (fun e => d e.val)
      (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) /
        totalDimension (fun e : HalfEdge ends side => d e.val)) *
      Real.sqrt (cutDimension (halfEnds ends (complement side)) (fun e => d e.val)
        (baseCut (halfBulk ends bulk (complement side)) (halfCut ends bulk (complement side))) /
          totalDimension (fun e : HalfEdge ends (complement side) => d e.val))) ^ 2 =
      cutDimension ends d side / totalDimension d := by
  rw [mul_pow, Real.sq_sqrt (dimension_ratio_nonneg _ _ _ _),
    Real.sq_sqrt (dimension_ratio_nonneg _ _ _ _)]
  exact half_ratio_product ends d hd bulk side

#print axioms half_totalDimension
#print axioms original_cutDimension
#print axioms half_cutDimension_eq_original
#print axioms cutDimension_complement
#print axioms half_totalDimension_product
#print axioms half_ratio_product
#print axioms half_sqrt_ratio_product_sq
end
end ReflectedEntropy.CutGramNormalization
