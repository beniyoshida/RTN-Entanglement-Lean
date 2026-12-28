import GaussianOrthogonal
import GaussianQuadraticSmallBall
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-!
# Actual Gaussian small balls for arbitrary positive semidefinite matrices

The spectral basis is constructed by the matrix spectral theorem, and its
orthogonal invariance is proved for the genuine independent Gaussian law.
No diagonalization or distributional identity is supplied as a hypothesis.
-/

namespace ReflectedEntropy.GaussianPSD

noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianOrthogonal GaussianQuadraticSmallBall
open scoped BigOperators InnerProductSpace Matrix
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadraticForm (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  dotProduct x (A *ᵥ x)

def spectralCoordinates {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  hA.eigenvectorBasis.repr.symm

theorem trace_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Matrix.trace A = ∑ i, hA.eigenvalues i := by
  conv_lhs => rw [hA.spectral_theorem, Matrix.trace_mul_cycle]
  simp [unitary.coe_star_mul_self, Function.comp_def, Matrix.trace, Matrix.diag]

theorem spectralCoordinates_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : ι → ℝ) :
    orthogonalCoordinates (spectralCoordinates hA) x = hA.eigenvectorUnitary *ᵥ x := by
  funext i
  simp only [orthogonalCoordinates, spectralCoordinates,
    ← hA.eigenvectorBasis.sum_repr_symm, EuclideanSpace.coe_measurableEquiv,
    EuclideanSpace.coe_measurableEquiv_symm, Matrix.mulVec, dotProduct,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  change (PiLp.projₗ (𝕜 := ℝ) (β := fun _ : ι => ℝ) 2 i)
    (∑ j, x j • hA.eigenvectorBasis j) = _
  rw [map_sum]
  simp [mul_comm]

theorem quadraticForm_orthogonal_diagonal {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : ι → ℝ) :
    quadraticForm A (orthogonalCoordinates (spectralCoordinates hA) x) =
      diagonalQuadratic hA.eigenvalues x := by
  rw [spectralCoordinates_apply]
  have hu (v : ι → ℝ) :
      dotProduct (hA.eigenvectorUnitary *ᵥ x) v =
        dotProduct x ((star (hA.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
    congr 1
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_transpose]
  unfold quadraticForm
  rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hA.star_mul_self_mul_eq_diagonal]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  simp only [dotProduct, Matrix.mulVec_diagonal, diagonalQuadratic]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quadraticForm_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : ι → ℝ) :
    0 ≤ quadraticForm A x := by
  simpa [quadraticForm] using hA.2 x

theorem quadraticForm_mean {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (∫ x, quadraticForm A x ∂productGaussian ι) = Matrix.trace A := by
  rw [← integral_orthogonalCoordinates (spectralCoordinates hA) (quadraticForm A)]
  simp_rw [quadraticForm_orthogonal_diagonal hA]
  rw [diagonalQuadratic_mean, trace_eq_sum_eigenvalues]

theorem quadraticForm_abs_mean {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (∫ x, |quadraticForm A x| ∂productGaussian ι) = Matrix.trace A := by
  simp_rw [abs_of_nonneg (quadraticForm_nonneg hA _)]
  exact quadraticForm_mean hA.isHermitian

/-- The arbitrary normalization of the actual diagonal estimate. -/
theorem diagonalQuadratic_scaled_smallBall (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hT : 0 < ∑ i, w i) (ε : ℝ) (hε : 0 < ε) :
    (productGaussian ι).real {x | diagonalQuadratic w x ≤ ε * ∑ i, w i} ≤
      Real.exp 1 * Real.sqrt ε := by
  let T := ∑ i, w i
  have hnorm : ∑ i, w i / T = 1 := by rw [← Finset.sum_div]; exact div_self hT.ne'
  have heq (x : ι → ℝ) : diagonalQuadratic (fun i => w i / T) x =
      diagonalQuadratic w x / T := by
    unfold diagonalQuadratic
    simp only [div_mul_eq_mul_div, Finset.sum_div]
  have H := gaussian_diagonal_quadratic_smallBall (fun i => w i / T)
    (fun i => div_nonneg (hw i) hT.le) hnorm ε hε
  have hT' : 0 < T := hT
  simpa only [heq, div_le_iff₀ hT', T] using H

/-- Arbitrary real PSD matrices satisfy a dimension-free Gaussian quadratic
small-ball bound, normalized by their actual trace. -/
theorem gaussian_psd_smallBall {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hT : 0 < Matrix.trace A) (ε : ℝ) (hε : 0 < ε) :
    (productGaussian ι).real {x | quadraticForm A x ≤ ε * Matrix.trace A} ≤
      Real.exp 1 * Real.sqrt ε := by
  let U := spectralCoordinates hA.isHermitian
  have hm : MeasurableSet {x : ι → ℝ | quadraticForm A x ≤ ε * Matrix.trace A} := by
    apply measurableSet_le
    · unfold quadraticForm Matrix.mulVec dotProduct
      fun_prop
    · fun_prop
  have Hmap := map_measureReal_apply (μ := productGaussian ι)
    (orthogonalCoordinates_measurePreserving U).measurable hm
  rw [orthogonalCoordinates_map] at Hmap
  rw [Hmap]
  have hpre : (orthogonalCoordinates U) ⁻¹' {x | quadraticForm A x ≤ ε * Matrix.trace A} =
      {x | diagonalQuadratic hA.isHermitian.eigenvalues x ≤ ε * ∑ i, hA.isHermitian.eigenvalues i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, U,
      quadraticForm_orthogonal_diagonal, trace_eq_sum_eigenvalues hA.isHermitian]
  rw [hpre]
  exact diagonalQuadratic_scaled_smallBall _ hA.eigenvalues_nonneg
    (by rwa [← trace_eq_sum_eigenvalues]) ε hε

/-- The same result normalized by the actual Gaussian absolute first moment. -/
theorem gaussian_psd_L1_smallBall {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hT : 0 < Matrix.trace A) (ε : ℝ) (hε : 0 < ε) :
    (productGaussian ι).real {x | |quadraticForm A x| ≤
      ε * ∫ y, |quadraticForm A y| ∂productGaussian ι} ≤ Real.exp 1 * Real.sqrt ε := by
  simp_rw [quadraticForm_abs_mean hA, abs_of_nonneg (quadraticForm_nonneg hA _)]
  exact gaussian_psd_smallBall hA hT ε hε

variable {κ : Type*} [Fintype κ]

def matrixImageSq (A : Matrix κ ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j, (A *ᵥ x) j ^ 2

def frobeniusSq (A : Matrix κ ι ℝ) : ℝ := ∑ j, ∑ i, A j i ^ 2

theorem matrixImageSq_eq_gram (A : Matrix κ ι ℝ) (x : ι → ℝ) :
    matrixImageSq A x = quadraticForm (Aᴴ * A) x := by
  unfold matrixImageSq quadraticForm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
  simp only [star_trivial, dotProduct, pow_two]

theorem gram_trace_eq_frobeniusSq (A : Matrix κ ι ℝ) :
    Matrix.trace (Aᴴ * A) = frobeniusSq A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, frobeniusSq, pow_two]
  exact Finset.sum_comm

/-- The Gaussian mean square of an arbitrary rectangular real matrix image
is exactly its squared Frobenius norm. -/
theorem matrixImageSq_mean (A : Matrix κ ι ℝ) :
    (∫ x, matrixImageSq A x ∂productGaussian ι) = frobeniusSq A := by
  simp_rw [matrixImageSq_eq_gram]
  rw [quadraticForm_mean (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian,
    gram_trace_eq_frobeniusSq]

/-- Dimension-free lower-tail estimate for the genuine Gaussian squared
Euclidean norm of any rectangular real matrix image. -/
theorem gaussian_matrix_image_smallBall (A : Matrix κ ι ℝ)
    (hA : 0 < frobeniusSq A) (ε : ℝ) (hε : 0 < ε) :
    (productGaussian ι).real {x | matrixImageSq A x ≤ ε * frobeniusSq A} ≤
      Real.exp 1 * Real.sqrt ε := by
  simp_rw [matrixImageSq_eq_gram]
  rw [← gram_trace_eq_frobeniusSq]
  exact gaussian_psd_smallBall (Matrix.posSemidef_conjTranspose_mul_self A)
    (by rwa [gram_trace_eq_frobeniusSq]) ε hε

/-- Norm-scale formulation, with a linear lower-tail bound in the relative
Euclidean radius. Both input and output dimensions are arbitrary. -/
theorem gaussian_matrix_norm_smallBall (A : Matrix κ ι ℝ)
    (hA : 0 < frobeniusSq A) (t : ℝ) (ht : 0 < t) :
    (productGaussian ι).real {x |
      ‖(WithLp.equiv 2 (κ → ℝ)).symm (A *ᵥ x)‖ ≤ t * Real.sqrt (frobeniusSq A)} ≤
      Real.exp 1 * t := by
  have heq (x : ι → ℝ) :
      ‖(WithLp.equiv 2 (κ → ℝ)).symm (A *ᵥ x)‖ ^ 2 = matrixImageSq A x := by
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.equiv_symm_pi_apply, matrixImageSq] using
      PiLp.norm_sq_eq_of_L2 (fun _ : κ => ℝ) ((WithLp.equiv 2 (κ → ℝ)).symm (A *ᵥ x))
  have hset : {x | ‖(WithLp.equiv 2 (κ → ℝ)).symm (A *ᵥ x)‖ ≤
      t * Real.sqrt (frobeniusSq A)} = {x | matrixImageSq A x ≤ (t ^ 2) * frobeniusSq A} := by
    ext x
    simp only [Set.mem_setOf_eq]
    have hs : 0 ≤ t * Real.sqrt (frobeniusSq A) := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hs, heq, mul_pow, Real.sq_sqrt hA.le]
  rw [hset]
  have H := gaussian_matrix_image_smallBall A hA (t ^ 2) (sq_pos_of_pos ht)
  simpa only [Real.sqrt_sq_eq_abs, abs_of_pos ht] using H

#print axioms trace_eq_sum_eigenvalues
#print axioms spectralCoordinates_apply
#print axioms quadraticForm_orthogonal_diagonal
#print axioms quadraticForm_nonneg
#print axioms quadraticForm_mean
#print axioms quadraticForm_abs_mean
#print axioms diagonalQuadratic_scaled_smallBall
#print axioms gaussian_psd_smallBall
#print axioms gaussian_psd_L1_smallBall
#print axioms matrixImageSq_eq_gram
#print axioms gram_trace_eq_frobeniusSq
#print axioms matrixImageSq_mean
#print axioms gaussian_matrix_image_smallBall
#print axioms gaussian_matrix_norm_smallBall

end
end ReflectedEntropy.GaussianPSD
