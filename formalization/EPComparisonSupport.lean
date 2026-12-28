import EPRealignment

/-! # Trace, rank and support of a finite Schmidt comparison -/
namespace EntanglementOfPurification.Overlap
noncomputable section
open Matrix Finset ReflectedEntropy.ReflectedState ReflectedEntropy.SchattenInequalities
open ReflectedEntropy.Realignment
open EntanglementOfPurification.Realignment EntanglementOfPurification.AncillarySupport
open EntanglementOfPurification.MatrixGrouping
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.L2OpNorm

variable {A B A' B' ι : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] {F : ι → Matrix A A' ℂ} {G : ι → Matrix B B' ℂ} {t : ι → ℝ}

/-- The spectral support, with the same indicator as matrix_grouping. -/
def supp [DecidableEq A'] (Z : Matrix A' A' ℂ) : Matrix A' A' ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else (1 : ℝ)) Z

private theorem supp_sandwich [DecidableEq A'] {Z : Matrix A' A' ℂ} (hz : Z.IsHermitian) :
    OrthProj (supp Z) ∧ supp Z * Z * supp Z = Z := by
  have hp : OrthProj (supp Z) := by
    rw [supp, ← proj_support hz]
    exact ⟨proj_hermitian _ _, proj_idem _ _⟩
  have he : Z * supp Z = Z := by
    apply Matrix.ext_of_mulVec_single
    intro i
    let v : A' → ℂ := Pi.single i 1
    have hv : supp Z *ᵥ (supp Z *ᵥ v - v) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hp.idem, sub_self]
    have hu := (support_kernel hz _).mp hv
    rw [mulVec_sub, mulVec_mulVec] at hu
    exact sub_eq_zero.mp hu
  have hc := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, hp.herm.eq, hz.eq] at hc
  exact ⟨hp, by rw [hc, he]⟩

/-- Each column (i,a) stores the ancillary coefficients at physical row a. -/
private def stack (F : ι → Matrix A A' ℂ) (t : ι → ℝ) : Matrix A' (ι × A) ℂ :=
  fun c p => (Real.sqrt (t p.1) : ℂ) * F p.1 p.2 c

omit [Fintype A'] in
private theorem stack_gram (F : ι → Matrix A A' ℂ) (ht : ∀ i, 0 ≤ t i) :
    stack F t * (stack F t)ᴴ = weightedAncillary F t := by
  rw [weightedAncillary_eq, MatrixIdentity.weightedGram]
  ext c d
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum, conjTranspose_apply,
    stack, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  have hs : (Real.sqrt (t i) : ℂ) ^ 2 = (t i : ℂ) := by exact_mod_cast Real.sq_sqrt (ht i)
  calc
    _ = (Real.sqrt (t i) : ℂ) ^ 2 * ((starRingEnd ℂ) (F i a d) * F i a c) := by ring
    _ = _ := by rw [hs]; rfl

theorem ancillary_rank (F : ι → Matrix A A' ℂ) (ht : ∀ i, 0 ≤ t i) :
    (weightedAncillary F t).rank ≤ Fintype.card A * Fintype.card ι := by
  rw [← stack_gram F ht]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq
    ((Fintype.card_prod ι A).trans (Nat.mul_comm _ _)))

theorem term_support [DecidableEq A'] (F : ι → Matrix A A' ℂ) (ht : ∀ i, 0 ≤ t i)
    {i : ι} (hi : 0 < t i) :
    onAncilla (supp (weightedAncillary F t)) (F i) = F i := by
  obtain ⟨hp, he⟩ := supp_sandwich (weightedAncillary_psd F t ht).isHermitian
  let S := supp (weightedAncillary F t)
  have hu : S * stack F t = stack F t :=
    support hp (by rw [stack_gram F ht]; exact he)
  ext a c
  have hv := congrArg (fun D : Matrix A' (ι × A) ℂ => D c (i,a)) hu
  change (∑ b, S c b * ((Real.sqrt (t i) : ℂ) * F i a b)) =
    (Real.sqrt (t i) : ℂ) * F i a c at hv
  apply mul_left_cancel₀ (show (Real.sqrt (t i) : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hi).ne')
  rw [← hv, onAncilla, Matrix.mul_apply, Finset.mul_sum]
  exact sum_congr rfl fun b _ => by rw [transpose_apply]; unfold S; ring

theorem comparison_support [DecidableEq A'] [DecidableEq B']
    (F : ι → Matrix A A' ℂ) (G : ι → Matrix B B' ℂ) (ht : ∀ i, 0 ≤ t i) :
    onAncilla (supp (weightedAncillary F t) ⊗ₖ supp (weightedAncillary G t))
      (comparison F G t) = comparison F G t := by
  rw [comparison_project]
  unfold comparison
  refine sum_congr rfl fun i _ => ?_
  rcases (ht i).eq_or_lt with hz | hi
  · rw [← hz, zero_smul, zero_smul]
  · exact congrArg (fun D => t i • D)
      (congrArg₂ (fun X Y => X ⊗ₖ Y) (term_support F ht hi) (term_support G ht hi))

theorem ancillary_trace (hf : Orthonormal ℂ (fun i => coefficientVector (F i))) (t : ι → ℝ) :
    (weightedAncillary F t).trace.re = ∑ i, t i := by
  rw [weightedAncillary_eq, trace_transpose, MatrixIdentity.weightedGram_trace]
  exact sum_congr rfl fun i _ => by rw [frobeniusNorm_eq_norm, hf.norm_eq_one i, one_pow, mul_one]

/-- The trace itself is the real sum of the Schmidt coefficients. -/
theorem ancillary_trace_eq [DecidableEq A'] (hf : Orthonormal ℂ (fun i => coefficientVector (F i)))
    (ht : ∀ i, 0 ≤ t i) : (weightedAncillary F t).trace = ((∑ i, t i : ℝ) : ℂ) := by
  exact (trace_real_nonneg (weightedAncillary_psd F t ht)).1.trans
    (congrArg Complex.ofReal (ancillary_trace hf t))

theorem sum_weights_le (ht2 : ∑ i, t i ^ 2 = 1) :
    ∑ i, t i ≤ Real.sqrt (Fintype.card ι) := by
  simpa [ht2] using Real.sum_mul_le_sqrt_mul_sqrt univ t (fun _ => 1)

theorem comparison_normalized (hf : Orthonormal ℂ (fun i => coefficientVector (F i)))
    (hg : Orthonormal ℂ (fun i => coefficientVector (G i))) (ht2 : ∑ i, t i ^ 2 = 1) :
    ‖coefficientVector (comparison F G t)‖ ^ 2 = 1 := by
  classical
  rw [coefficientVector_norm_sq]
  apply Complex.ofReal_injective
  rw [← trace_gram, comparison_marginal, Matrix.trace_sum]
  conv_rhs => rw [← ht2, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_sum, sum_eq_single_of_mem i (mem_univ i)]
  · rw [trace_smul, trace_kronecker, trace_pairing_eq_inner, trace_pairing_eq_inner,
      orthonormal_iff_ite.mp hf i i, orthonormal_iff_ite.mp hg i i]
    simp [RCLike.real_smul_eq_coe_mul, pow_two]
  · intro j _ hji
    rw [trace_smul, trace_kronecker, trace_pairing_eq_inner, hf.inner_eq_zero hji,
      zero_mul, smul_zero]


/-- Logarithmic block budget for a rank upper bound. -/
def L (m : ℕ) := Nat.clog 2 (m + 1)

/-- Only the consequences of spectral grouping needed in the summation. -/
structure Blocks [DecidableEq A'] (Z : Matrix A' A' ℂ) (m : ℕ) where
  J : Finset ℕ
  Q : ℕ → Matrix A' A' ℂ
  count : J.card ≤ L m
  orth : ∀ i ∈ J, OrthProj (Q i)
  disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Q i * Q j = 0
  total : ∑ i ∈ J, Q i = supp Z
  cost : ∑ i ∈ J, weight Z (Q i) ≤ 3 * Z.trace.re

variable [DecidableEq A'] [DecidableEq B']

theorem blocks_exist (F : ι → Matrix A A' ℂ) (ht : ∀ i, 0 ≤ t i) :
    Nonempty (Blocks (weightedAncillary F t) (Fintype.card A * Fintype.card ι)) := by
  obtain ⟨J,Q,_,hc,hq,hd,hs,hw⟩ := matrix_grouping (weightedAncillary_psd F t ht)
  exact ⟨⟨J, Q, hc.trans (Nat.clog_mono_right 2 (Nat.add_le_add_right (ancillary_rank F ht) 1)),
    fun i hi => ⟨(hq i hi).2.1, (hq i hi).2.2.1⟩, hd, hs, hw⟩⟩

variable {Z : Matrix A' A' ℂ} {W : Matrix B' B' ℂ} {m n : ℕ}

def piece (D : Blocks Z m) (E : Blocks W n) (N : Matrix (A × B) (A' × B') ℂ)
    (p : ℕ × ℕ) := onAncilla (D.Q p.1 ⊗ₖ E.Q p.2) N

theorem pieces_sum (ht : ∀ i, 0 ≤ t i)
    (D : Blocks (weightedAncillary F t) m) (E : Blocks (weightedAncillary G t) n) :
    ∑ p ∈ D.J ×ˢ E.J, piece D E (comparison F G t) p = comparison F G t := by
  have he : ∑ p ∈ D.J ×ˢ E.J, D.Q p.1 ⊗ₖ E.Q p.2 = supp (weightedAncillary F t) ⊗ₖ
      supp (weightedAncillary G t) := by
    rw [← D.total, ← E.total, sum_product]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply, kronecker_apply, sum_mul_sum]
  simp only [piece, onAncilla, ← Matrix.mul_sum, ← transpose_sum, he]
  exact comparison_support F G ht

theorem pieces_orthogonal (D : Blocks Z m) (E : Blocks W n)
    (N : Matrix (A × B) (A' × B') ℂ) {p q : ℕ × ℕ}
    (hp : p ∈ D.J ×ˢ E.J) (hq : q ∈ D.J ×ˢ E.J) (hne : p ≠ q) :
    ⟪coefficientVector (piece D E N p), coefficientVector (piece D E N q)⟫_ℂ = 0 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hc,hd⟩ := mem_product.mp hq
  have hz : (D.Q p.1 ⊗ₖ E.Q p.2) * (D.Q q.1 ⊗ₖ E.Q q.2) = 0 := by
    rw [← mul_kronecker_mul]
    by_cases h : p.1 = q.1
    · rw [E.disj _ hb _ hd (fun h' => hne (Prod.ext h h')), kronecker_zero]
    · rw [D.disj _ ha _ hc h, zero_kronecker]
  rw [← trace_pairing_eq_inner, piece, piece, onAncilla, onAncilla, conjTranspose_mul,
    ((D.orth _ ha).product (E.orth _ hb)).transpose.herm.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc N, ← transpose_mul, hz, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    trace_zero]

/-- Parseval on the projected pieces, using only the two support projectors. -/
theorem pieces_energy (ht : ∀ i, 0 ≤ t i)
    (D : Blocks (weightedAncillary F t) m) (E : Blocks (weightedAncillary G t) n)
    (hn : ‖coefficientVector (comparison F G t)‖ ^ 2 = 1) :
    ∑ p ∈ D.J ×ˢ E.J, ‖coefficientVector (piece D E (comparison F G t) p)‖ ^ 2 = 1 := by
  let N := comparison F G t
  let C := piece D E N
  have hs : ∑ p ∈ D.J ×ˢ E.J, C p = N := pieces_sum ht D E
  have he : trace (N * Nᴴ) = (1 : ℂ) := by
    rw [trace_gram, ← coefficientVector_norm_sq, show ‖coefficientVector N‖ ^ 2 = 1 from hn,
      Complex.ofReal_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← he, ← hs, Matrix.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [conjTranspose_sum, Matrix.mul_sum, Matrix.trace_sum, sum_eq_single_of_mem p hp]
  · rw [trace_gram, coefficientVector_norm_sq]
  · intro q hq hne
    rw [trace_pairing_eq_inner]
    exact pieces_orthogonal D E N hq hp hne

#print axioms ancillary_rank
#print axioms term_support
#print axioms comparison_support
#print axioms ancillary_trace
#print axioms ancillary_trace_eq
#print axioms sum_weights_le
#print axioms comparison_normalized
#print axioms blocks_exist
#print axioms pieces_sum
#print axioms pieces_orthogonal
#print axioms pieces_energy
end
end EntanglementOfPurification.Overlap
