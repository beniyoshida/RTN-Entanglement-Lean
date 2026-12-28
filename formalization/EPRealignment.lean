import EPAncillarySupport

/-! # Realignment and comparison-state expectations

The row index of a comparison matrix is A × B and its column index is A' × B'.
The weighted ancillary matrices are physical marginals of the individual vectors
summed with weights t, so they include the transpose of the column Gram matrix.
-/
namespace EntanglementOfPurification.Realignment
noncomputable section
open Matrix ReflectedEntropy.ReflectedState ReflectedEntropy.SchattenInequalities
open ReflectedEntropy.Realignment
open EntanglementOfPurification.MatrixIdentity EntanglementOfPurification.AncillarySupport
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.L2OpNorm

variable {A B A' B' ι : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] {H : Matrix (A × B) (A × B) ℂ} {h : ℝ}

private theorem hs_transpose (C : Matrix A B ℂ) :
    frobeniusNorm Cᵀ = frobeniusNorm C := by
  unfold frobeniusNorm frobeniusSq
  rw [Finset.sum_comm]
  rfl

private theorem hs_adjoint (C : Matrix A B ℂ) :
    frobeniusNorm Cᴴ = frobeniusNorm C := by
  rw [← hs_transpose Cᴴ]
  simp [frobeniusNorm, frobeniusSq, Complex.normSq_eq_norm_sq]

/-- The adjoint on the first argument compensates for sesquilinearity. -/
theorem trace_pairing [DecidableEq B] (H : Matrix (A × B) (A × B) ℂ)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    trace (H * (U ⊗ₖ V)) =
      ⟪coefficientVector Uᴴ, toEuclideanLin (realign H) (coefficientVector Vᵀ)⟫_ℂ := by
  simp only [trace, diag, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    coefficientVector, toEuclideanLin_apply, Equiv.apply_symm_apply,
    EuclideanSpace.inner_piLp_equiv_symm, dotProduct, mulVec, Pi.star_apply,
    realign, transpose_apply, conjTranspose_apply, star_star, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  ring

theorem bilinear [DecidableEq B] (hh : ‖realign H‖ ≤ h)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    ‖trace (H * (U ⊗ₖ V))‖ ≤ h * frobeniusNorm U * frobeniusNorm V := by
  rw [trace_pairing]
  have hb : ‖toEuclideanLin (realign H) (coefficientVector Vᵀ)‖ ≤
      h * ‖coefficientVector Vᵀ‖ := by
    rw [l2_opNorm_def] at hh
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_)
  rw [← frobeniusNorm_eq_norm, ← frobeniusNorm_eq_norm, hs_adjoint, hs_transpose]
  ring

/-- The ancillary operator in physical coordinates, linear in the weights. -/
def weightedAncillary (F : ι → Matrix A A' ℂ) (t : ι → ℝ) : Matrix A' A' ℂ :=
  ∑ i, t i • ancillary (F i)

omit [Fintype A'] in
theorem weightedAncillary_eq (F : ι → Matrix A A' ℂ) (t : ι → ℝ) :
    weightedAncillary F t = (weightedGram F t)ᵀ := by
  simp only [weightedAncillary, ancillary_eq_transpose, weightedGram, transpose_sum, transpose_smul]

theorem weightedAncillary_psd (F : ι → Matrix A A' ℂ) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (weightedAncillary F t).PosSemidef := by
  rw [weightedAncillary_eq]
  exact (weightedGram_posSemidef F t ht).transpose

/-- Tensor factors are regrouped as (A × B) × (A' × B'). -/
def comparison (F : ι → Matrix A A' ℂ) (G : ι → Matrix B B' ℂ) (t : ι → ℝ) :
    Matrix (A × B) (A' × B') ℂ := ∑ i, t i • (F i ⊗ₖ G i)

variable (F : ι → Matrix A A' ℂ) (G : ι → Matrix B B' ℂ) (t : ι → ℝ)

omit [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] in
theorem comparison_apply (a : A) (b : B) (c : A') (d : B') :
    comparison F G t (a,b) (c,d) = ∑ i, t i • (F i a c * G i b d) := by
  simp only [comparison, Matrix.sum_apply, Matrix.smul_apply, kronecker_apply]

omit [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] in
private theorem adjoint_product (C : Matrix A A' ℂ) (D : Matrix B B' ℂ) :
    (C ⊗ₖ D)ᴴ = Cᴴ ⊗ₖ Dᴴ := by
  ext ⟨c,d⟩ ⟨a,b⟩
  simp [conjTranspose_apply, mul_comm]

omit [Fintype A] [Fintype B] in
theorem comparison_marginal :
    comparison F G t * (comparison F G t)ᴴ =
      ∑ i, ∑ j, (t i * t j) • ((F i * (F j)ᴴ) ⊗ₖ (G i * (G j)ᴴ)) := by
  unfold comparison
  rw [conjTranspose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, conjTranspose_smul, star_trivial, adjoint_product,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_kronecker_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (t j)]

theorem comparison_expectation (H : Matrix (A × B) (A × B) ℂ) :
    let N := comparison F G t
    ⟪coefficientVector N, coefficientVector (H * N)⟫_ℂ =
      ∑ i, ∑ j, (t i * t j) • trace (H * ((F i * (F j)ᴴ) ⊗ₖ (G i * (G j)ᴴ))) := by
  dsimp only
  rw [← trace_pairing_eq_inner, Matrix.mul_assoc, comparison_marginal]
  simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul]

/-- Put the square root of each pair weight into each Cauchy–Schwarz factor. -/
private def factor (F : ι → Matrix A A' ℂ) (t : ι → ℝ) (p : ι × ι) : ℝ :=
  Real.sqrt (t p.1 * t p.2) * frobeniusNorm (F p.1 * (F p.2)ᴴ)

private theorem factor_norm (ht : ∀ i, 0 ≤ t i) :
    Real.sqrt (∑ p, factor F t p ^ 2) = frobeniusNorm (weightedAncillary F t) := by
  rw [weightedAncillary_eq, hs_transpose, Fintype.sum_prod_type]
  simp only [factor, mul_pow, Real.sq_sqrt (mul_nonneg (ht _) (ht _))]
  rw [weighted_hs F t ht, Real.sqrt_sq (frobeniusNorm_nonneg _)]

/-- The expectation is taken on the physical indices of the unnormalized comparison state. -/
theorem expectation_bound [DecidableEq B] (ht : ∀ i, 0 ≤ t i) (hh : ‖realign H‖ ≤ h) :
    let N := comparison F G t
    ‖⟪coefficientVector N, coefficientVector (H * N)⟫_ℂ‖ ≤
      h * frobeniusNorm (weightedAncillary F t) * frobeniusNorm (weightedAncillary G t) := by
  have h0 := (norm_nonneg _).trans hh
  dsimp only
  rw [comparison_expectation]
  calc
    _ ≤ h * ∑ p, factor F t p * factor G t p := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hw := mul_nonneg (ht i) (ht j)
      rw [norm_smul, Real.norm_of_nonneg hw]
      refine (mul_le_mul_of_nonneg_left (bilinear hh _ _) hw).trans_eq ?_
      simp only [factor]
      rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _, Real.mul_self_sqrt hw]
      ring
    _ ≤ _ := by
      rw [mul_assoc, ← factor_norm F t ht, ← factor_norm G t ht]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (factor F t) (factor G t)) h0

variable {QA : Matrix A' A' ℂ} {QB : Matrix B' B' ℂ}

omit [Fintype A] [Fintype B] in
theorem comparison_project (QA : Matrix A' A' ℂ) (QB : Matrix B' B' ℂ) :
    onAncilla (QA ⊗ₖ QB) (comparison F G t) =
      comparison (fun i => F i * QAᵀ) (fun i => G i * QBᵀ) t := by
  simp only [onAncilla, comparison, Matrix.sum_mul, Matrix.smul_mul,
    ← kroneckerMap_transpose, mul_kronecker_mul]

/-- Transposing the compressed Gram matrix gives the physical compression by Q. -/
theorem weightedAncillary_project (ha : OrthProj QA) :
    weightedAncillary (fun i => F i * QAᵀ) t = QA * weightedAncillary F t * QA := by
  rw [weightedAncillary_eq, weightedGram_project F t QAᵀ ha.transpose.herm,
    weightedAncillary_eq, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem projected_expectation_bound [DecidableEq B] (ht : ∀ i, 0 ≤ t i)
    (hh : ‖realign H‖ ≤ h) (ha : OrthProj QA) (hb : OrthProj QB) :
    let N := onAncilla (QA ⊗ₖ QB) (comparison F G t)
    ‖⟪coefficientVector N, coefficientVector (H * N)⟫_ℂ‖ ≤
      h * frobeniusNorm (QA * weightedAncillary F t * QA) *
        frobeniusNorm (QB * weightedAncillary G t * QB) := by
  rw [comparison_project, ← weightedAncillary_project F t ha, ← weightedAncillary_project G t hb]
  exact expectation_bound _ _ t ht hh

#print axioms trace_pairing
#print axioms bilinear
#print axioms weightedAncillary_eq
#print axioms weightedAncillary_psd
#print axioms comparison_apply
#print axioms comparison_marginal
#print axioms comparison_expectation
#print axioms expectation_bound
#print axioms comparison_project
#print axioms weightedAncillary_project
#print axioms projected_expectation_bound

end
end EntanglementOfPurification.Realignment
