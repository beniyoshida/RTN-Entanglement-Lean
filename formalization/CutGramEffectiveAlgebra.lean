import CutGramReindex
import EffectiveCutMeasurable
import EffectiveCutFlatness

/-! # The effective purification factor of two actual cut maps -/
namespace ReflectedEntropy.CutGramEffectiveAlgebra
noncomputable section
open Matrix CutGramReindex
open scoped Matrix.L2OpNorm ComplexOrder
set_option linter.unusedSectionVars false
variable {A B O D : Type*} [Fintype A] [Fintype B] [Fintype O] [Fintype D]
  [DecidableEq B] [DecidableEq D]

/-- The opposite half's actual ket-bra Gram, transported to the same cut index. -/
def pairDensity (e : D ≃ B) (R : Matrix O D ℂ) : Matrix B B ℂ :=
  squareEquiv e ((Rᴴ * R)ᵀ)

theorem pairDensity_posSemidef (e : D ≃ B) (R : Matrix O D ℂ) :
    (pairDensity e R).PosSemidef :=
  squareEquiv_posSemidef e (Matrix.posSemidef_conjTranspose_mul_self R).transpose

def pairMatrix (e : D ≃ B) (L : Matrix A B ℂ) (R : Matrix O D ℂ) : Matrix A O ℂ :=
  L * (columns e R)ᵀ

/-- This factor has precisely the physical left Gram of the sewn cut maps. -/
def effectiveFactor (e : D ≃ B) (L : Matrix A B ℂ) (R : Matrix O D ℂ) : Matrix A B ℂ :=
  L * (pairDensity_posSemidef e R).sqrt

theorem transpose_rightGram_columns (e : D ≃ B) (R : Matrix O D ℂ) :
    (columns e R)ᵀ * ((columns e R)ᵀ)ᴴ = pairDensity e R := by
  have H := congrArg Matrix.transpose (columns_rightGram e R)
  rw [Matrix.transpose_mul] at H
  exact H

theorem pairMatrix_gram (e : D ≃ B) (L : Matrix A B ℂ) (R : Matrix O D ℂ) :
    pairMatrix e L R * (pairMatrix e L R)ᴴ = L * pairDensity e R * Lᴴ := by
  unfold pairMatrix
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using congrArg (fun M => L * (M * Lᴴ)) (transpose_rightGram_columns e R)

theorem effectiveFactor_gram (e : D ≃ B) (L : Matrix A B ℂ) (R : Matrix O D ℂ) :
    pairMatrix e L R * (pairMatrix e L R)ᴴ = effectiveFactor e L R * (effectiveFactor e L R)ᴴ :=
  (pairMatrix_gram e L R).trans (GramPairFlatness.weighted_gram_factor L (pairDensity_posSemidef e R))

theorem pairDensity_errorNorm (e : D ≃ B) (R : Matrix O D ℂ) :
    ‖pairDensity e R - 1‖ = ‖(Rᴴ * R)ᵀ - 1‖ :=
  squareEquiv_sub_one_norm e ((Rᴴ * R)ᵀ)

#print axioms pairDensity_posSemidef
#print axioms transpose_rightGram_columns
#print axioms pairMatrix_gram
#print axioms effectiveFactor_gram
#print axioms pairDensity_errorNorm
end
end ReflectedEntropy.CutGramEffectiveAlgebra
