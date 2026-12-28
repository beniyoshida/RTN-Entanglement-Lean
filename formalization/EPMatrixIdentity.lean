import SchattenInequalities

/-! # Hilbert–Schmidt and partial-trace identities for Lemma 7

Rows index A and columns index the ancilla B. We use unnormalized outer
products throughout, including for the zero vector.
-/
namespace EntanglementOfPurification.MatrixIdentity
noncomputable section
open Matrix ReflectedEntropy ReflectedEntropy.ReflectedState
open ReflectedEntropy.SchattenInequalities
open scoped ComplexOrder

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]

private theorem norm_sq (F : Matrix A B ℂ) :
    frobeniusNorm F ^ 2 = frobeniusSq F :=
  Real.sq_sqrt (frobeniusSq_nonneg F)

/-- Cyclicity moves the trace from the row space to the column space. -/
theorem hs_product (F G : Matrix A B ℂ) :
    frobeniusNorm (F * Gᴴ) ^ 2 = (trace ((Fᴴ * F) * (Gᴴ * G))).re := by
  rw [norm_sq, ← Complex.ofReal_re (frobeniusSq _), ← trace_gram,
    conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    trace_mul_cycle]
  simp only [Matrix.mul_assoc]

/-- Weighted sum of column Gram matrices, before transposing to the ancillary marginal. -/
def weightedGram (F : ι → Matrix A B ℂ) (t : ι → ℝ) : Matrix B B ℂ :=
  ∑ i, t i • ((F i)ᴴ * F i)

variable (F : ι → Matrix A B ℂ) (t : ι → ℝ)

theorem weightedGram_posSemidef (ht : ∀ i, 0 ≤ t i) :
    (weightedGram F t).PosSemidef := by
  classical
  unfold weightedGram
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (posSemidef_real_smul (posSemidef_conjTranspose_mul_self (F i)) (ht i)).add ih

theorem weightedGram_trace :
    (weightedGram F t).trace.re = ∑ i, t i * frobeniusNorm (F i) ^ 2 := by
  rw [weightedGram, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_smul, trace_mul_comm, trace_gram, norm_sq, RCLike.real_smul_eq_coe_mul]
  simp

theorem weighted_hs (ht : ∀ i, 0 ≤ t i) :
    (∑ i, ∑ j, t i * t j * frobeniusNorm (F i * (F j)ᴴ) ^ 2) =
      frobeniusNorm (weightedGram F t) ^ 2 := by
  conv_rhs =>
    rw [norm_sq, ← Complex.ofReal_re (frobeniusSq _), ← trace_gram,
      (weightedGram_posSemidef F t ht).isHermitian.eq, weightedGram, Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs_product, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    RCLike.real_smul_eq_coe_mul]
  simp

/-- Compression of the weighted Gram matrix needs only self-adjointness. -/
theorem weightedGram_project (Q : Matrix B B ℂ) (hQ : Q.IsHermitian) :
    weightedGram (fun i => F i * Q) t = Q * weightedGram F t * Q := by
  simp only [weightedGram, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, conjTranspose_mul, hQ.eq, Matrix.mul_assoc]

theorem projected_hs (ht : ∀ i, 0 ≤ t i) (Q : Matrix B B ℂ) (hQ : Q.IsHermitian) :
    (∑ i, ∑ j, t i * t j * frobeniusNorm ((F i * Q) * (F j * Q)ᴴ) ^ 2) =
      frobeniusNorm (Q * weightedGram F t * Q) ^ 2 := by
  rw [← weightedGram_project F t Q hQ]
  exact weighted_hs (fun i => F i * Q) t ht

/-! ## Partial traces in the project's coefficient convention -/

/-- The unnormalized operator |f⟩⟨g|, using the project's coefficient vector. -/
def ketBra (C D : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  vecMulVec (fun p => coefficientVector C p) (fun p => star (coefficientVector D p))

omit [Fintype A] [Fintype B] in
theorem ketBra_self (C : Matrix A B ℂ) :
    ketBra C C = Realignment.outer (fun p : A × B => C p.1 p.2) := rfl

omit [Fintype A] in
theorem partialTraceRight_ketBra (C D : Matrix A B ℂ) :
    partialTraceRight (ketBra C D) = C * Dᴴ := by
  ext a a'
  rfl

/-- Trace out A by swapping the factors before applying partialTraceRight. -/
def ancillary (C : Matrix A B ℂ) : Matrix B B ℂ :=
  partialTraceRight ((ketBra C C).submatrix Prod.swap Prod.swap)

omit [Fintype B] in
theorem ancillary_eq_transpose (C : Matrix A B ℂ) :
    ancillary C = (Cᴴ * C)ᵀ := by
  ext b b'
  change (∑ a, C a b * star (C a b')) = ∑ a, star (C a b') * C a b
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The two transposes reverse the product. Cyclicity restores the original order. -/
theorem partial_trace_hs (C D : Matrix A B ℂ) :
    frobeniusNorm (partialTraceRight (ketBra C D)) ^ 2 =
      (trace (ancillary C * ancillary D)).re := by
  rw [partialTraceRight_ketBra, hs_product, ancillary_eq_transpose,
    ancillary_eq_transpose, ← transpose_mul, trace_transpose, trace_mul_comm]

#print axioms hs_product
#print axioms weightedGram_posSemidef
#print axioms weightedGram_trace
#print axioms weighted_hs
#print axioms weightedGram_project
#print axioms projected_hs
#print axioms ketBra_self
#print axioms partialTraceRight_ketBra
#print axioms ancillary_eq_transpose
#print axioms partial_trace_hs

end
end EntanglementOfPurification.MatrixIdentity
