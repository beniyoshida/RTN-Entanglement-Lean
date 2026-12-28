import EPMatrixIdentity
import EPMatrixGrouping
import Mathlib.LinearAlgebra.Trace

/-! # Ancillary support estimate for Lemma 7

Rows index the physical space X, columns the ancillary space Y.
The matrix order hypothesis is expressed by positivity of μ I - M Mᴴ.
-/
namespace EntanglementOfPurification.AncillarySupport
noncomputable section
open Matrix ReflectedEntropy.ReflectedState ReflectedEntropy.SchattenInequalities
open EntanglementOfPurification.MatrixIdentity EntanglementOfPurification.MatrixGrouping
open scoped ComplexOrder InnerProductSpace Kronecker

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {M : Matrix X Y ℂ} {P : Matrix X X ℂ} {Q : Matrix Y Y ℂ} {μ : ℝ}

structure OrthProj (P : Matrix X X ℂ) : Prop where
  herm : P.IsHermitian
  idem : P * P = P

/-- Support of the physical Gram matrix implies support of the coefficient matrix. -/
theorem support (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ) :
    P * M = M := by
  have he : P * (M * Mᴴ) = M * Mᴴ := by
    calc
      _ = P * (P * (M * Mᴴ) * P) := congrArg (P * ·) hs.symm
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem, hs]
  have hz : (P * M - M) * Mᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, he, sub_self]
  apply sub_eq_zero.mp
  apply self_mul_conjTranspose_eq_zero.mp
  rw [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    hz, Matrix.zero_mul, sub_zero]

/-- The trace of a projection is the dimension of its image. -/
theorem OrthProj.trace_rank (hq : OrthProj Q) : Q.trace = (Q.rank : ℂ) := by
  classical
  have h : LinearMap.IsProj (LinearMap.range Q.mulVecLin) Q.mulVecLin := by
    refine ⟨fun x => LinearMap.mem_range_self _ x, ?_⟩
    rintro _ ⟨x, rfl⟩
    change Q *ᵥ (Q *ᵥ x) = Q *ᵥ x
    rw [mulVec_mulVec, hq.idem]
  have ht := h.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at ht
  exact ht

theorem OrthProj.transpose (hq : OrthProj Q) : OrthProj Qᵀ :=
  ⟨hq.herm.transpose, by rw [← transpose_mul, hq.idem]⟩

section Bound
variable [DecidableEq X] [DecidableEq Y]

/-- Transfer the upper bound to the other Gram matrix by completing a square. -/
theorem gram_bound (hμ : 0 ≤ μ) (hb : (μ • (1 : Matrix X X ℂ) - M * Mᴴ).PosSemidef) :
    (μ • (1 : Matrix Y Y ℂ) - Mᴴ * M).PosSemidef := by
  rcases hμ.eq_or_lt with h | h
  · subst μ
    have ht := (trace_real_nonneg hb).2
    rw [zero_smul, trace_sub, trace_zero, trace_gram, Complex.sub_re, Complex.zero_re,
      Complex.ofReal_re] at ht
    have hm := (frobeniusSq_eq_zero_iff M).mp (le_antisymm (by linarith) (frobeniusSq_nonneg M))
    rw [hm, zero_smul, Matrix.mul_zero, sub_zero]
    exact PosSemidef.zero
  let D := μ • (1 : Matrix Y Y ℂ) - Mᴴ * M
  have hd : Dᴴ = D := by simp [D, conjTranspose_smul]
  have he : Dᴴ * D + Mᴴ * (μ • (1 : Matrix X X ℂ) - M * Mᴴ) * M = μ • D := by
    rw [hd]
    unfold D
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub]
    abel
  have hp := (posSemidef_conjTranspose_mul_self D).add (hb.conjTranspose_mul_mul_same M)
  rw [he] at hp
  have hr := posSemidef_real_smul hp (inv_nonneg.mpr h.le)
  rwa [inv_smul_smul₀ h.ne'] at hr

theorem ancillary_bound (hμ : 0 ≤ μ)
    (hb : (μ • (1 : Matrix X X ℂ) - M * Mᴴ).PosSemidef) :
    (μ • (1 : Matrix Y Y ℂ) - ancillary M).PosSemidef := by
  rw [ancillary_eq_transpose]
  simpa only [transpose_sub, transpose_smul, transpose_one] using (gram_bound hμ hb).transpose

omit [DecidableEq X] in
private theorem trace_proj_nonneg {D : Matrix Y Y ℂ} (hd : D.PosSemidef) (hq : OrthProj Q) :
    0 ≤ (D * Q).trace.re := by
  have ht := (trace_real_nonneg (hd.conjTranspose_mul_mul_same Q)).2
  rw [hq.herm.eq, trace_mul_cycle, hq.idem, trace_mul_comm] at ht
  exact ht

theorem ancillary_mass (hn : frobeniusSq M = 1) (hμ : 0 ≤ μ)
    (hb : (μ • (1 : Matrix X X ℂ) - M * Mᴴ).PosSemidef) (hq : OrthProj Q) :
    ((ancillary M) * Q).trace.re ≤ min 1 (μ * Q.rank) := by
  apply le_min
  · have hc : OrthProj (1 - Q) := by
      constructor
      · rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hq.herm.eq]
      · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hq.idem,
          sub_self, sub_zero]
    have ha : (ancillary M).PosSemidef := by
      rw [ancillary_eq_transpose]
      exact (posSemidef_conjTranspose_mul_self M).transpose
    have ht := trace_proj_nonneg ha hc
    have htr : (ancillary M).trace = 1 := by
      rw [ancillary_eq_transpose, trace_transpose, trace_mul_comm, trace_gram, hn,
        Complex.ofReal_one]
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, htr, Complex.sub_re, Complex.one_re] at ht
    exact sub_nonneg.mp ht
  · have ht := trace_proj_nonneg (ancillary_bound hμ hb) hq
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
      hq.trace_rank, Complex.sub_re, RCLike.real_smul_eq_coe_mul] at ht
    simpa using sub_nonneg.mp ht

end Bound

/-- The column action is by transpose, even for complex Hermitian projections. -/
def onAncilla (Q : Matrix Y Y ℂ) (N : Matrix X Y ℂ) : Matrix X Y ℂ := N * Qᵀ

theorem ancillary_action [DecidableEq X] (Q : Matrix Y Y ℂ) (N : Matrix X Y ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ Q) *ᵥ (coefficientVector N : X × Y → ℂ) =
      (coefficientVector (onAncilla Q N) : X × Y → ℂ) := by
  funext ⟨x,y⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, coefficientVector,
    onAncilla, Matrix.mul_apply, ite_mul, mul_comm]

theorem physical_action [DecidableEq Y] (P : Matrix X X ℂ) (N : Matrix X Y ℂ) :
    (P ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (coefficientVector N : X × Y → ℂ) =
      (coefficientVector (P * N) : X × Y → ℂ) := by
  funext ⟨x,y⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, coefficientVector,
    Matrix.mul_apply, mul_ite, ite_mul]

theorem ancillary_norm (M : Matrix X Y ℂ) (hq : OrthProj Q) :
    ‖coefficientVector (onAncilla Q M)‖ ^ 2 = (ancillary M * Q).trace.re := by
  rw [coefficientVector_norm_sq, ← Complex.ofReal_re (frobeniusSq _), ← trace_gram,
    onAncilla, conjTranspose_mul, hq.transpose.herm.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc M Qᵀ, hq.transpose.idem, trace_mul_cycle, ancillary_eq_transpose]
  conv_rhs => rw [← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]

/-- The physical expectation is a real squared norm, without normalizing N. -/
theorem expectation_eq (hp : OrthProj P) (N : Matrix X Y ℂ) :
    ⟪coefficientVector N, coefficientVector (P * N)⟫_ℂ =
      (‖coefficientVector (P * N)‖ ^ 2 : ℝ) := by
  rw [← trace_pairing_eq_inner, coefficientVector_norm_sq, ← trace_gram,
    conjTranspose_mul, hp.herm.eq]
  conv_rhs =>
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem]

theorem expectation_nonneg (hp : OrthProj P) (N : Matrix X Y ℂ) :
    0 ≤ (⟪coefficientVector N, coefficientVector (P * N)⟫_ℂ).re := by
  rw [expectation_eq hp, Complex.ofReal_re]
  exact sq_nonneg _

theorem overlap_eq (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hq : OrthProj Q) (Ω : Matrix X Y ℂ) :
    ⟪coefficientVector M, coefficientVector (onAncilla Q Ω)⟫_ℂ =
    ⟪coefficientVector (onAncilla Q M), coefficientVector (P * onAncilla Q Ω)⟫_ℂ := by
  have hm : Mᴴ * P = Mᴴ := by
    simpa only [conjTranspose_mul, hp.herm.eq] using congrArg conjTranspose (support hp hs)
  have hn : onAncilla Q Ω * Qᵀ = onAncilla Q Ω := by
    rw [onAncilla, Matrix.mul_assoc, hq.transpose.idem]
  rw [← trace_pairing_eq_inner, ← trace_pairing_eq_inner]
  conv_rhs =>
    rw [show onAncilla Q M = M * Qᵀ from rfl, conjTranspose_mul, hq.transpose.herm.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc P, hn, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, hm]

/-- Ancillary-support estimate with arbitrary comparison coefficients Ω. -/
theorem ancillary_overlap [DecidableEq X] [DecidableEq Y]
    (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hb : (μ • (1 : Matrix X X ℂ) - M * Mᴴ).PosSemidef)
    (hq : OrthProj Q) (Ω : Matrix X Y ℂ) :
    let N := onAncilla Q Ω
    ‖⟪coefficientVector M, coefficientVector N⟫_ℂ‖ ^ 2 ≤
      min 1 (μ * Q.rank) * (⟪coefficientVector N, coefficientVector (P * N)⟫_ℂ).re := by
  dsimp only
  rw [overlap_eq hp hs hq Ω, expectation_eq hp, Complex.ofReal_re]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow, ancillary_norm M hq]
  exact mul_le_mul_of_nonneg_right (ancillary_mass hn hμ hb hq) (sq_nonneg _)

section Product
variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  {QA : Matrix A' A' ℂ} {QB : Matrix B' B' ℂ}

theorem OrthProj.product (ha : OrthProj QA) (hb : OrthProj QB) :
    OrthProj (QA ⊗ₖ QB) := by
  constructor
  · change (QA ⊗ₖ QB)ᴴ = QA ⊗ₖ QB
    ext ⟨a,b⟩ ⟨c,d⟩
    rw [conjTranspose_apply, kronecker_apply, StarMul.star_mul, mul_comm, kronecker_apply]
    change QAᴴ a c * QBᴴ b d = _
    rw [ha.herm.eq, hb.herm.eq]
  · rw [← mul_kronecker_mul, ha.idem, hb.idem]

theorem OrthProj.product_rank (ha : OrthProj QA) (hb : OrthProj QB) :
    (QA ⊗ₖ QB).rank = QA.rank * QB.rank := by
  have ht := (ha.product hb).trace_rank
  rw [trace_kronecker, ha.trace_rank, hb.trace_rank] at ht
  exact_mod_cast ht.symm

/-- Product order is (A × B) × (A' × B'), with no restriction on either ancilla. -/
theorem product_overlap [DecidableEq (A × B)] [DecidableEq (A' × B')]
    {M : Matrix (A × B) (A' × B') ℂ} {P : Matrix (A × B) (A × B) ℂ}
    (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hb : (μ • (1 : Matrix (A × B) (A × B) ℂ) - M * Mᴴ).PosSemidef)
    (ha : OrthProj QA) (hb' : OrthProj QB) (Ω : Matrix (A × B) (A' × B') ℂ) :
    let N := onAncilla (QA ⊗ₖ QB) Ω
    ‖⟪coefficientVector M, coefficientVector N⟫_ℂ‖ ^ 2 ≤
      min 1 (μ * QA.rank * QB.rank) *
        (⟪coefficientVector N, coefficientVector (P * N)⟫_ℂ).re := by
  simpa only [ha.product_rank hb', Nat.cast_mul, mul_assoc] using
    ancillary_overlap hn hp hs hμ hb (ha.product hb') Ω

end Product

#print axioms support
#print axioms OrthProj.trace_rank
#print axioms OrthProj.transpose
#print axioms gram_bound
#print axioms ancillary_bound
#print axioms ancillary_mass
#print axioms ancillary_action
#print axioms physical_action
#print axioms ancillary_norm
#print axioms expectation_eq
#print axioms expectation_nonneg
#print axioms overlap_eq
#print axioms ancillary_overlap
#print axioms OrthProj.product
#print axioms OrthProj.product_rank
#print axioms product_overlap

end
end EntanglementOfPurification.AncillarySupport
