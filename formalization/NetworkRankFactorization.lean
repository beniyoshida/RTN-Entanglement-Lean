import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic

/-! # Rank of an actual contraction factorization through paired seam indices -/
namespace ReflectedEntropy.NetworkRankFactorization
noncomputable section
open Matrix
open scoped BigOperators

theorem rank_factorization_le {A B S : Type*} [Fintype B] [Fintype S]
    (L : Matrix A S ℂ) (R : Matrix S B ℂ) :
    (L * R).rank ≤ Fintype.card S :=
  (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

theorem rank_sum_factorization_le {A B S : Type*} [Fintype B] [Fintype S]
    (L : A → S → ℂ) (R : S → B → ℂ) :
    Matrix.rank (fun a b => ∑ s, L a s * R s b : Matrix A B ℂ) ≤ Fintype.card S :=
  rank_factorization_le L R

variable {E : Type*}
attribute [local instance] Classical.propDecidable

abbrev PairedSeam (seam : Finset E) (d : E → ℕ) :=
  (e : {e : E // e ∈ seam}) → Fin (d e.val) × Fin (d e.val)

theorem pairedSeam_card (seam : Finset E) (d : E → ℕ) :
    Fintype.card (PairedSeam seam d) = ∏ e ∈ seam, d e ^ 2 := by
  simp only [PairedSeam, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, pow_two]
  exact (Finset.prod_subtype seam (fun _ => Iff.rfl) (fun e => d e * d e)).symm

theorem pairedSeam_card_flat (seam : Finset E) (d : E → ℕ) (w : E → ℝ)
    (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (Fintype.card (PairedSeam seam d) : ℝ) = χ ^ (2 * ∑ e ∈ seam, w e) := by
  rw [pairedSeam_card]
  push_cast
  simp_rw [hd, ← Real.rpow_mul_natCast hχ.le]
  rw [← Real.rpow_sum_of_pos hχ]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by norm_num; ring)

theorem rank_pairedSeam_factorization {A B : Type*} [Fintype B]
    (seam : Finset E) (d : E → ℕ)
    (L : Matrix A (PairedSeam seam d) ℂ) (R : Matrix (PairedSeam seam d) B ℂ) :
    (L * R).rank ≤ ∏ e ∈ seam, d e ^ 2 := by
  rw [← pairedSeam_card]
  exact rank_factorization_le L R

#print axioms rank_factorization_le
#print axioms rank_sum_factorization_le
#print axioms pairedSeam_card
#print axioms pairedSeam_card_flat
#print axioms rank_pairedSeam_factorization
end
end ReflectedEntropy.NetworkRankFactorization
