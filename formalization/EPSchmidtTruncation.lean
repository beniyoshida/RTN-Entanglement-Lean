import EPOverlap

/-! # Constructed Schmidt decomposition and truncation across AA' : BB'

Only strictly positive singular values are enumerated. The prefix is a subtype
of that enumeration, including for k larger than the actual Schmidt rank.
-/
namespace EntanglementOfPurification.Schmidt
noncomputable section
open Matrix Finset ReflectedEntropy.ReflectedState ReflectedEntropy.SchattenInequalities
open ReflectedEntropy.SingularValueMoments ReflectedEntropy.SchattenBasis
open ReflectedEntropy.Realignment
open EntanglementOfPurification.Realignment EntanglementOfPurification.AncillarySupport
open EntanglementOfPurification.Overlap
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.L2OpNorm

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  {M : Matrix (A × B) (A' × B') ℂ}

def cutMatrix (M : Matrix (A × B) (A' × B') ℂ) : Matrix (A × A') (B × B') ℂ :=
  fun x y => M (x.1,y.1) (x.2,y.2)

def aaMarginal (M : Matrix (A × B) (A' × B') ℂ) :=
  cutMatrix M * (cutMatrix M)ᴴ

theorem cut_norm (M : Matrix (A × B) (A' × B') ℂ) :
    frobeniusSq (cutMatrix M) = frobeniusSq M := by
  simp only [frobeniusSq, cutMatrix, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype A] [Fintype A'] in
theorem aaMarginal_partialTrace (M : Matrix (A × B) (A' × B') ℂ) :
    partialTraceRight (MatrixIdentity.ketBra (cutMatrix M) (cutMatrix M)) = aaMarginal M :=
  MatrixIdentity.partialTraceRight_ketBra _ _

theorem aaMarginal_eq (hn : frobeniusSq M = 1) :
    aaMarginal M = marginal (cutMatrix M) := by
  rw [marginal, cut_norm, hn, inv_one, one_smul, aaMarginal]

variable [DecidableEq A] [DecidableEq A']

private def base (M : Matrix (A × B) (A' × B') ℂ) :
    Fin (cutMatrix M).rank ≃ ↥(positiveSingularSpectrum (cutMatrix M)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, positiveSingularSpectrum_card_eq_rank])

/-- A bijection onto all nonzero left Gram eigenvector indices, counting multiplicities. -/
def order (M : Matrix (A × B) (A' × B') ℂ) :
    Fin (cutMatrix M).rank ≃ ↥(positiveSingularSpectrum (cutMatrix M)) :=
  (Tuple.sort (fun i => -gramEigenvalue (cutMatrix M) (base M i).val)).trans (base M)

def prob (M : Matrix (A × B) (A' × B') ℂ) (i : Fin (cutMatrix M).rank) : ℝ :=
  gramEigenvalue (cutMatrix M) (order M i).val

theorem prob_antitone (M : Matrix (A × B) (A' × B') ℂ) : Antitone (prob M) := by
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort
    (fun i => -gramEigenvalue (cutMatrix M) (base M i).val) hij)

theorem prob_pos (M : Matrix (A × B) (A' × B') ℂ) (i : Fin (cutMatrix M).rank) :
    0 < prob M i :=
  Real.sqrt_pos.mp (positiveSingularSpectrum_pos _ _ (order M i).property)

theorem squared_schmidt (M : Matrix (A × B) (A' × B') ℂ) (i : Fin (cutMatrix M).rank) :
    Real.sqrt (prob M i) ^ 2 =
      (show (aaMarginal M).PosSemidef from posSemidef_self_mul_conjTranspose _).isHermitian.eigenvalues
        (order M i).val :=
  Real.sq_sqrt (prob_pos M i).le

theorem nonzero_iff (M : Matrix (A × B) (A' × B') ℂ) (a : A × A') :
    a ∈ positiveSingularSpectrum (cutMatrix M) ↔ gramEigenvalue (cutMatrix M) a ≠ 0 := by
  simp only [positiveSingularSpectrum, mem_filter, mem_univ, true_and, singularValue,
    Real.sqrt_pos]
  exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (gramEigenvalue_nonneg _ _) h.symm⟩

/-- Sum over the ordered list in place of the ambient spectrum. -/
private theorem ordered_sum {R : Type*} [AddCommMonoid R]
    (M : Matrix (A × B) (A' × B') ℂ) (f : A × A' → R)
    (hz : ∀ a, gramEigenvalue (cutMatrix M) a = 0 → f a = 0) :
    ∑ i, f (order M i).val = ∑ a, f a := by
  rw [(order M).sum_comp (fun a => f a.val)]
  refine (sum_finset_coe f (positiveSingularSpectrum (cutMatrix M))).trans ?_
  exact sum_subset (subset_univ _) fun a _ ha => hz a (not_ne_iff.mp (mt (nonzero_iff M a).mpr ha))

theorem prob_sum (hn : frobeniusSq M = 1) : ∑ i, prob M i = 1 := by
  unfold prob
  rw [ordered_sum M (gramEigenvalue (cutMatrix M)) (fun _ h => h),
    gramEigenvalue_sum, cut_norm, hn]

theorem spectral_sum (M : Matrix (A × B) (A' × B') ℂ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (prob M i) = ∑ a, f (gramEigenvalue (cutMatrix M) a) :=
  ordered_sum M (fun a => f (gramEigenvalue (cutMatrix M) a)) (by intro a h; exact (congrArg f h).trans hf)

def leftCoeff (M : Matrix (A × B) (A' × B') ℂ) (i : Fin (cutMatrix M).rank) :
    Matrix A A' ℂ := fun a c => leftMatrix (cutMatrix M) (a,c) (order M i).val

def rightCoeff (M : Matrix (A × B) (A' × B') ℂ) (i : Fin (cutMatrix M).rank) :
    Matrix B B' ℂ := fun b d => rightVector (cutMatrix M) (order M i).val (b,d)

theorem left_orthonormal (M : Matrix (A × B) (A' × B') ℂ) :
    Orthonormal ℂ (fun i => coefficientVector (leftCoeff M i)) := by
  let h := (posSemidef_self_mul_conjTranspose (cutMatrix M)).isHermitian
  exact h.eigenvectorBasis.orthonormal.comp (fun i => (order M i).val)
    (fun _ _ he => (order M).injective (Subtype.ext he))

theorem right_orthonormal (M : Matrix (A × B) (A' × B') ℂ) :
    Orthonormal ℂ (fun i => coefficientVector (rightCoeff M i)) :=
  (rightVector_orthonormal (cutMatrix M)).comp (order M) (order M).injective

private theorem row_entry (M : Matrix (A × B) (A' × B') ℂ) (a : A × A') (b : B × B') :
    diagonalRows (cutMatrix M) a b =
      (singularValue (cutMatrix M) a : ℂ) * rightVector (cutMatrix M) a b :=
  congrArg (fun v : EuclideanSpace ℂ (B × B') => v b)
    (rawRightVector_eq_singular_smul (cutMatrix M) a)

theorem reconstruct (M : Matrix (A × B) (A' × B') ℂ) :
    comparison (leftCoeff M) (rightCoeff M) (fun i => Real.sqrt (prob M i)) = M := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [comparison_apply]
  let C := cutMatrix M
  let f := fun x => leftMatrix C (a,c) x * diagonalRows C x (b,d)
  have hz : ∀ x, gramEigenvalue C x = 0 → f x = 0 := by
    intro x hx
    unfold f
    rw [row_entry M, singularValue, show gramEigenvalue (cutMatrix M) x = 0 from hx]
    simp
  calc
    _ = ∑ i, f (order M i).val := by
      refine sum_congr rfl fun i _ => ?_
      unfold f C leftCoeff rightCoeff prob
      rw [row_entry, singularValue, RCLike.real_smul_eq_coe_mul]
      exact mul_left_comm _ _ _
    _ = ∑ x, f x := ordered_sum M f hz
    _ = M (a,b) (c,d) := congrArg (fun D : Matrix (A × A') (B × B') ℂ => D (a,c) (b,d))
      (reconstruct_diagonalRows C)

theorem schmidt_decomposition (hn : frobeniusSq M = 1) :
    (∀ i, 0 < prob M i) ∧ Antitone (prob M) ∧ (∑ i, prob M i = 1) ∧
    Orthonormal ℂ (fun i => coefficientVector (leftCoeff M i)) ∧
    Orthonormal ℂ (fun i => coefficientVector (rightCoeff M i)) ∧
    comparison (leftCoeff M) (rightCoeff M) (fun i => Real.sqrt (prob M i)) = M :=
  ⟨prob_pos M, prob_antitone M, prob_sum hn, left_orthonormal M, right_orthonormal M,
    reconstruct M⟩

def first (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

def mass {n : ℕ} (s : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i ∈ first n k, s i

theorem first_card (n k : ℕ) : (first n k).card = min k n := by
  by_cases hk : k < n
  · have he : first n k = Iio (⟨k,hk⟩ : Fin n) := by
      ext i
      simp only [first, mem_filter, mem_univ, true_and, mem_Iio]
      rfl
    rw [he, Fin.card_Iio, min_eq_left hk.le]
  · have he : first n k = univ := by
      ext i
      simp [first, i.isLt.trans_le (le_of_not_gt hk)]
    rw [he, card_univ, Fintype.card_fin, min_eq_right (le_of_not_gt hk)]

theorem mass_zero {n : ℕ} (s : Fin n → ℝ) : mass s 0 = 0 := by simp [mass, first]

theorem mass_full {n k : ℕ} (s : Fin n → ℝ) (hs : ∑ i, s i = 1) (hk : n ≤ k) :
    mass s k = 1 := by
  have he : first n k = univ := by
    ext i
    simp [first, i.isLt.trans_le hk]
  rw [mass, he, hs]

def w (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) := mass (prob M) k

abbrev Kept (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) :=
  ↥(first (cutMatrix M).rank k)

def coeff (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) (i : Kept M k) : ℝ :=
  Real.sqrt (prob M i.val) / Real.sqrt (w M k)

def truncated (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) :=
  comparison (fun i : Kept M k => leftCoeff M i.val)
    (fun i => rightCoeff M i.val) (coeff M k)

omit [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A'] in
theorem kept_card (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) :
    Fintype.card (Kept M k) = min k (cutMatrix M).rank := by
  exact (Fintype.card_coe (first (cutMatrix M).rank k)).trans (first_card _ _)

theorem kept_left (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) :
    Orthonormal ℂ (fun i : Kept M k => coefficientVector (leftCoeff M i.val)) :=
  (left_orthonormal M).comp Subtype.val Subtype.val_injective

theorem kept_right (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) :
    Orthonormal ℂ (fun i : Kept M k => coefficientVector (rightCoeff M i.val)) :=
  (right_orthonormal M).comp Subtype.val Subtype.val_injective

theorem coeff_nonneg (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) (i : Kept M k) :
    0 ≤ coeff M k i := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable {k : ℕ}

private theorem kept_sum (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) :
    ∑ i : Kept M k, prob M i.val = w M k :=
  sum_finset_coe (prob M) (first _ k)

theorem coeff_sq_sum (hw : 0 < w M k) : ∑ i, coeff M k i ^ 2 = 1 := by
  simp only [coeff, div_pow, Real.sq_sqrt (prob_pos M _).le, Real.sq_sqrt hw.le]
  rw [← Finset.sum_div, kept_sum, div_self hw.ne']

theorem truncated_normalized (hw : 0 < w M k) :
    ‖coefficientVector (truncated M k)‖ ^ 2 = 1 :=
  comparison_normalized (kept_left M k) (kept_right M k) (coeff_sq_sum hw)

omit [DecidableEq A] [DecidableEq A'] in
private theorem tensor_pair {C C' : Matrix A A' ℂ} {D D' : Matrix B B' ℂ} :
    trace ((C ⊗ₖ D) * (C' ⊗ₖ D')ᴴ) =
      ⟪coefficientVector C', coefficientVector C⟫_ℂ *
      ⟪coefficientVector D', coefficientVector D⟫_ℂ := by
  have he : (C' ⊗ₖ D')ᴴ = C'ᴴ ⊗ₖ D'ᴴ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [conjTranspose_apply, mul_comm]
  rw [he, ← mul_kronecker_mul, trace_kronecker, trace_pairing_eq_inner, trace_pairing_eq_inner]

private theorem trunc_inner (M : Matrix (A × B) (A' × B') ℂ) (k : ℕ) :
    ⟪coefficientVector M, coefficientVector (truncated M k)⟫_ℂ =
      ((∑ i : Kept M k, coeff M k i * Real.sqrt (prob M i.val) : ℝ) : ℂ) := by
  rw [← trace_pairing_eq_inner]
  conv_lhs => arg 1; rhs; rw [← reconstruct M]
  unfold truncated comparison
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, sum_eq_single_of_mem i.val (mem_univ _)]
  · rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      trace_smul, tensor_pair, orthonormal_iff_ite.mp (left_orthonormal M) i.val i.val,
      orthonormal_iff_ite.mp (right_orthonormal M) i.val i.val]
    simp [RCLike.real_smul_eq_coe_mul]
  · intro j _ hji
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
      tensor_pair, (left_orthonormal M).inner_eq_zero hji, zero_mul, smul_zero, smul_zero]

theorem truncated_overlap (hw : 0 < w M k) :
    ‖⟪coefficientVector M, coefficientVector (truncated M k)⟫_ℂ‖ ^ 2 = w M k := by
  have hs : ∑ i : Kept M k, coeff M k i * Real.sqrt (prob M i.val) =
      Real.sqrt (w M k) := by
    simp only [coeff, div_mul_eq_mul_div, Real.mul_self_sqrt (prob_pos M _).le]
    rw [← Finset.sum_div, kept_sum, div_eq_iff (Real.sqrt_pos.mpr hw).ne',
      Real.mul_self_sqrt hw.le]
  rw [trunc_inner, hs, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw.le]

theorem w_zero (M : Matrix (A × B) (A' × B') ℂ) : w M 0 = 0 := mass_zero _

theorem w_full (hn : frobeniusSq M = 1) (hk : (cutMatrix M).rank ≤ k) :
    w M k = 1 := mass_full _ (prob_sum hn) hk

variable [DecidableEq B] [DecidableEq B']
  {P H R : Matrix (A × B) (A × B) ℂ} {μ ε h : ℝ}

/-- Apply the comparison estimate at the actual prefix cardinality, then enlarge
the two logarithmic budgets and the linear factor to k. -/
theorem w_bound (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hr : (μ • (1 : Matrix (A × B) (A × B) ℂ) - M * Mᴴ).PosSemidef)
    (he : P = H + R) (herr : ‖R‖ ≤ ε) (hh : ‖realign H‖ ≤ h) (k : ℕ) :
    w M k ≤ (L (Fintype.card A * k) : ℝ) * L (Fintype.card B * k) *
        (ε + 9 * (k : ℝ) * h * Real.sqrt μ) := by
  have hε := (norm_nonneg _).trans herr
  have h0 := (norm_nonneg _).trans hh
  by_cases hk : k = 0
  · subst k
    rw [w_zero]
    positivity
  have hw : 0 ≤ w M k := by
    unfold w mass
    exact sum_nonneg fun i _ => (prob_pos M i).le
  rcases hw.eq_or_lt with hz | hw
  · rw [← hz]
    positivity
  have hc : Fintype.card (Kept M k) ≤ k := (kept_card M k).trans_le (min_le_left _ _)
  have hl (d : ℕ) : L (d * Fintype.card (Kept M k)) ≤ L (d * k) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_left d hc) 1)
  have ho := rank_k_overlap hn hp hs hμ hr he herr hh (coeff_nonneg M k)
    (coeff_sq_sum hw) (kept_left M k) (kept_right M k)
  refine (truncated_overlap hw).symm.trans_le (ho.trans ?_)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast Nat.mul_le_mul (hl (Fintype.card A)) (hl (Fintype.card B))
  · gcongr

#print axioms cut_norm
#print axioms aaMarginal_partialTrace
#print axioms aaMarginal_eq
#print axioms squared_schmidt
#print axioms prob_antitone
#print axioms prob_pos
#print axioms nonzero_iff
#print axioms prob_sum
#print axioms spectral_sum
#print axioms left_orthonormal
#print axioms right_orthonormal
#print axioms reconstruct
#print axioms schmidt_decomposition
#print axioms first_card
#print axioms mass_zero
#print axioms mass_full
#print axioms kept_card
#print axioms kept_left
#print axioms kept_right
#print axioms coeff_nonneg
#print axioms coeff_sq_sum
#print axioms truncated_normalized
#print axioms truncated_overlap
#print axioms w_zero
#print axioms w_full
#print axioms w_bound

end
end EntanglementOfPurification.Schmidt
