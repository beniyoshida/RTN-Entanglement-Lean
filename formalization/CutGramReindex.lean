import GramPairFlatness
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Exact Euclidean operator-norm invariance under cut-index reindexing -/
namespace ReflectedEntropy.CutGramReindex
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]
  [DecidableEq I] [DecidableEq J]

local instance : NonUnitalCStarAlgebra (Matrix I I ℂ) := {}
local instance : NonUnitalCStarAlgebra (Matrix J J ℂ) := {}

def squareEquiv (e : I ≃ J) : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_smul' := fun r M => map_smul (Matrix.reindexAlgEquiv ℂ ℂ e) r M
    map_star' := fun M => (Matrix.conjTranspose_reindex e e M).symm }

theorem squareEquiv_norm (e : I ≃ J) (M : Matrix I I ℂ) :
    ‖squareEquiv e M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map (squareEquiv e) (squareEquiv e).injective M

theorem squareEquiv_sub_one_norm (e : I ≃ J) (M : Matrix I I ℂ) :
    ‖squareEquiv e M - 1‖ = ‖M - 1‖ := by
  rw [← map_one (squareEquiv e), ← map_sub]
  exact squareEquiv_norm e (M - 1)

def columns (e : I ≃ J) (M : Matrix O I ℂ) : Matrix O J ℂ :=
  fun o j => M o (e.symm j)

theorem columns_rightGram (e : I ≃ J) (M : Matrix O I ℂ) :
    (columns e M)ᴴ * columns e M = squareEquiv e (Mᴴ * M) := by
  funext i j
  rfl

theorem columns_rightGram_errorNorm (e : I ≃ J) (M : Matrix O I ℂ) :
    ‖(columns e M)ᴴ * columns e M - 1‖ = ‖Mᴴ * M - 1‖ := by
  rw [columns_rightGram]
  exact squareEquiv_sub_one_norm e (Mᴴ * M)

theorem squareEquiv_posSemidef (e : I ≃ J) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    (squareEquiv e M).PosSemidef := hM.submatrix e.symm

#print axioms squareEquiv
#print axioms squareEquiv_norm
#print axioms squareEquiv_sub_one_norm
#print axioms columns_rightGram
#print axioms columns_rightGram_errorNorm
#print axioms squareEquiv_posSemidef
end
end ReflectedEntropy.CutGramReindex
