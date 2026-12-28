import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# Realignment and positive spectral coefficients

These index identities explain the nonnegative coefficients in the integer-n
spectral expansion used by the replacement for Lemma 32. They do not assume
random tensors or a spectral concentration estimate.
-/

namespace ReflectedEntropy.Realignment

open Matrix

def realign {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × A) (B × B) ℂ :=
  fun a b => X (a.1, b.1) (a.2, b.2)

def outer {A B : Type*} (v : A × B → ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => v i * star (v j)

def conjugateTensorSquare {A B : Type*} (M : Matrix A B ℂ) :
    Matrix (A × A) (B × B) ℂ :=
  fun a b => M a.1 b.1 * star (M a.2 b.2)

/-- Realignment of an eigenprojector is a matrix tensored with its
entrywise conjugate. Normalization of the eigenvector is not needed. -/
theorem realign_outer {A B : Type*} (v : A × B → ℂ) :
    realign (outer v) = conjugateTensorSquare (fun a b => v (a, b)) := rfl

/-- Conjugation of a tensor square commutes with conjugate transpose. -/
theorem tensorSquare_conjTranspose {A B : Type*} (M : Matrix A B ℂ) :
    (conjugateTensorSquare M)ᴴ = conjugateTensorSquare Mᴴ := by
  ext a b
  simp [conjugateTensorSquare, Matrix.conjTranspose_apply, mul_comm]

/-- Multiplication preserves the conjugate tensor-square form. -/
theorem tensorSquare_mul {A B C : Type*} [Fintype B]
    (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    conjugateTensorSquare M * conjugateTensorSquare N =
      conjugateTensorSquare (M * N) := by
  ext a c
  simp only [Matrix.mul_apply, conjugateTensorSquare, Fintype.sum_prod_type]
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, StarMul.star_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  ring

/-- The trace of a conjugate tensor square is a nonnegative real number. -/
theorem trace_tensorSquare {A : Type*} [Fintype A] (M : Matrix A A ℂ) :
    Matrix.trace (conjugateTensorSquare M) =
      (Complex.normSq (Matrix.trace M) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  change _ = star (Matrix.trace M) * Matrix.trace M
  simp only [Matrix.trace, Matrix.diag, conjugateTensorSquare,
    Fintype.sum_prod_type, star_sum]
  rw [mul_comm, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- A monomial in the expansion of a reflected second moment has
nonnegative trace, with its coefficient explicitly a squared modulus. -/
theorem trace_reflected_word {A B : Type*} [Fintype A] [Fintype B]
    (U V W Z : Matrix A B ℂ) :
    Matrix.trace
      (conjugateTensorSquare U * (conjugateTensorSquare V)ᴴ *
        conjugateTensorSquare W * (conjugateTensorSquare Z)ᴴ) =
      (Complex.normSq (Matrix.trace (U * Vᴴ * W * Zᴴ)) : ℂ) := by
  simp only [tensorSquare_conjTranspose, tensorSquare_mul, trace_tensorSquare]

theorem reflected_word_coefficient_nonnegative {A B : Type*}
    [Fintype A] [Fintype B] (U V W Z : Matrix A B ℂ) :
    0 ≤ (Matrix.trace
      (conjugateTensorSquare U * (conjugateTensorSquare V)ᴴ *
        conjugateTensorSquare W * (conjugateTensorSquare Z)ᴴ)).re := by
  rw [trace_reflected_word]
  exact Complex.normSq_nonneg _

/-- The tensor-square map preserves the identity matrix. -/
theorem tensorSquare_one {A : Type*} [DecidableEq A] :
    conjugateTensorSquare (1 : Matrix A A ℂ) = 1 := by
  ext a b
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;>
    simp [conjugateTensorSquare, Matrix.one_apply, Prod.ext_iff, h₁, h₂]

/-- Any ordered matrix word preserves the tensor-square form. -/
theorem tensorSquare_list_prod {A : Type*} [Fintype A] [DecidableEq A]
    (word : List (Matrix A A ℂ)) :
    (word.map conjugateTensorSquare).prod = conjugateTensorSquare word.prod := by
  induction word with
  | nil => simp [tensorSquare_one]
  | cons M word ih =>
    simp only [List.map_cons, List.prod_cons, ih, tensorSquare_mul]

/-- The positive monomial coefficient identity for an arbitrary integer
replica word, including the empty word. -/
theorem trace_arbitrary_reflected_word {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (word : List (Matrix A B ℂ × Matrix A B ℂ)) :
    Matrix.trace ((word.map (fun p => conjugateTensorSquare p.1 *
      (conjugateTensorSquare p.2)ᴴ)).prod) =
      (Complex.normSq (Matrix.trace ((word.map (fun p => p.1 * p.2ᴴ)).prod)) : ℂ) := by
  have hmap : word.map (fun p => conjugateTensorSquare p.1 *
      (conjugateTensorSquare p.2)ᴴ) =
      (word.map (fun p => p.1 * p.2ᴴ)).map conjugateTensorSquare := by
    simp only [List.map_map, Function.comp_def, tensorSquare_conjTranspose, tensorSquare_mul]
  rw [hmap, tensorSquare_list_prod, trace_tensorSquare]

/-- In an eigenbasis, twisting a real diagonal matrix has squared-modulus
coefficients. This is the finite matrix identity underlying the positive
atomic measure; unitarity of the twist is not needed for the identity. -/
theorem trace_diagonal_twist {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (U : Matrix I I ℂ) :
    Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * U *
      Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) =
      ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (Complex.normSq (U i j) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.ofReal_mul]
  change (a i : ℂ) * U i j * (a j : ℂ) * star (U i j) =
    (a i : ℂ) * (a j : ℂ) * (star (U i j) * U i j)
  ring

/-- Nonnegative spectral coefficients yield a nonnegative twisted trace. -/
theorem trace_diagonal_twist_nonnegative {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (U : Matrix I I ℂ) :
    0 ≤ (Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * U *
      Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)).re := by
  rw [trace_diagonal_twist]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (ha i) (ha j)) (Complex.normSq_nonneg _)

end ReflectedEntropy.Realignment

#print axioms ReflectedEntropy.Realignment.realign_outer
#print axioms ReflectedEntropy.Realignment.tensorSquare_conjTranspose
#print axioms ReflectedEntropy.Realignment.tensorSquare_mul
#print axioms ReflectedEntropy.Realignment.trace_tensorSquare
#print axioms ReflectedEntropy.Realignment.trace_reflected_word
#print axioms ReflectedEntropy.Realignment.reflected_word_coefficient_nonnegative
#print axioms ReflectedEntropy.Realignment.tensorSquare_one
#print axioms ReflectedEntropy.Realignment.tensorSquare_list_prod
#print axioms ReflectedEntropy.Realignment.trace_arbitrary_reflected_word
#print axioms ReflectedEntropy.Realignment.trace_diagonal_twist
#print axioms ReflectedEntropy.Realignment.trace_diagonal_twist_nonnegative
