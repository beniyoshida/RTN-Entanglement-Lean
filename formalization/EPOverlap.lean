import EPComparisonSupport

/-! # Deterministic rank-k comparison-state overlap

R denotes the ordinary operator-norm error in P = H + R. The matrix H
is controlled only after realignment. The Schmidt family may contain zeros.
-/
namespace EntanglementOfPurification.Overlap
noncomputable section
open Matrix Finset ReflectedEntropy.ReflectedState ReflectedEntropy.SchattenInequalities
open ReflectedEntropy.Realignment
open EntanglementOfPurification.Realignment EntanglementOfPurification.AncillarySupport
open EntanglementOfPurification.MatrixGrouping
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.L2OpNorm

variable {A B A' B' ι : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] {F : ι → Matrix A A' ℂ} {G : ι → Matrix B B' ℂ} {t : ι → ℝ}

/-- The ordinary operator acts independently on each ancillary column. -/
theorem ordinary_expectation [DecidableEq A] {R : Matrix A A ℂ} {ε : ℝ}
    (herr : ‖R‖ ≤ ε) (N : Matrix A A' ℂ) :
    ‖⟪coefficientVector N, coefficientVector (R * N)⟫_ℂ‖ ≤ ε * ‖coefficientVector N‖ ^ 2 := by
  let col := fun (C : Matrix A A' ℂ) (b : A') =>
    (WithLp.equiv 2 (A → ℂ)).symm (fun a => C a b)
  have hcol (C : Matrix A A' ℂ) :
      ‖coefficientVector C‖ ^ 2 = ∑ b, ‖col C b‖ ^ 2 := by
    rw [coefficientVector_norm_sq, frobeniusSq, Finset.sum_comm]
    simp [PiLp.norm_sq_eq_of_L2, col, Complex.normSq_eq_norm_sq]
  have h0 := (norm_nonneg _).trans herr
  have hmul : ‖coefficientVector (R * N)‖ ≤ ε * ‖coefficientVector N‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg h0 (norm_nonneg _))
    rw [hcol, mul_pow, hcol, Finset.mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [l2_opNorm_def] at herr
    change ‖toEuclideanLin R (col N b)‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hmul
    (norm_nonneg _)).trans_eq (by ring))

private theorem min_sqrt {x : ℝ} (hx : 0 ≤ x) : min 1 x ≤ Real.sqrt x := by
  rcases le_total x 1 with ha | ha
  · exact (min_le_right _ _).trans (Real.le_sqrt_of_sq_le (by nlinarith))
  · exact (min_le_left _ _).trans (Real.one_le_sqrt.mpr ha)

variable [DecidableEq A] [DecidableEq B]
  {M : Matrix (A × B) (A' × B') ℂ} {P H R : Matrix (A × B) (A × B) ℂ}
  {μ ε h : ℝ}

/-- Only the realignment term needs the square root of the rank factor. -/
theorem projected_overlap (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hr : (μ • (1 : Matrix (A × B) (A × B) ℂ) - M * Mᴴ).PosSemidef)
    (he : P = H + R) (herr : ‖R‖ ≤ ε) (hh : ‖realign H‖ ≤ h)
    (ht : ∀ i, 0 ≤ t i) {QA : Matrix A' A' ℂ} {QB : Matrix B' B' ℂ}
    (ha : OrthProj QA) (hb : OrthProj QB) (F : ι → Matrix A A' ℂ) (G : ι → Matrix B B' ℂ) :
    let N := onAncilla (QA ⊗ₖ QB) (comparison F G t)
    ‖⟪coefficientVector M, coefficientVector N⟫_ℂ‖ ^ 2 ≤
      ε * ‖coefficientVector N‖ ^ 2 + h * Real.sqrt μ *
        weight (weightedAncillary F t) QA * weight (weightedAncillary G t) QB := by
  classical
  let N := onAncilla (QA ⊗ₖ QB) (comparison F G t)
  let v := coefficientVector N
  let x : ℝ := μ * QA.rank * QB.rank
  have hx : 0 ≤ x := by unfold x; positivity
  let a := frobeniusNorm (QA * weightedAncillary F t * QA)
  let b := frobeniusNorm (QB * weightedAncillary G t * QB)
  have h0 := (norm_nonneg _).trans hh
  have ha0 : 0 ≤ a := frobeniusNorm_nonneg _
  have hb0 : 0 ≤ b := frobeniusNorm_nonneg _
  have hε := (norm_nonneg _).trans herr
  have hsum : (⟪v, coefficientVector (P * N)⟫_ℂ).re ≤ ε * ‖v‖ ^ 2 + h * a * b := by
    rw [he, Matrix.add_mul, coefficientVector_add, inner_add_right, Complex.add_re, add_comm]
    exact add_le_add ((Complex.re_le_norm _).trans (ordinary_expectation herr N))
      ((Complex.re_le_norm _).trans (projected_expectation_bound F G t ht hh ha hb))
  refine (product_overlap hn hp hs hμ hr ha hb (comparison F G t)).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (show 0 ≤ min 1 x by positivity)).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  · refine (mul_le_mul_of_nonneg_right (min_sqrt hx) (by positivity : 0 ≤ h * a * b)).trans_eq ?_
    unfold x a b weight
    rw [Real.sqrt_mul (by positivity : 0 ≤ μ * (QA.rank : ℝ)), Real.sqrt_mul hμ]
    ring

variable [DecidableEq A'] [DecidableEq B'] {m n : ℕ}

/-- Summing the orthogonal contributions charges the ordinary error only once. -/
theorem sum_overlap_trace (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hr : (μ • (1 : Matrix (A × B) (A × B) ℂ) - M * Mᴴ).PosSemidef)
    (he : P = H + R) (herr : ‖R‖ ≤ ε) (hh : ‖realign H‖ ≤ h)
    (ht : ∀ i, 0 ≤ t i) (hc : ‖coefficientVector (comparison F G t)‖ ^ 2 = 1)
    (D : Blocks (weightedAncillary F t) m) (E : Blocks (weightedAncillary G t) n) :
    ∑ p ∈ D.J ×ˢ E.J,
      ‖⟪coefficientVector M, coefficientVector (piece D E (comparison F G t) p)⟫_ℂ‖ ^ 2 ≤
      ε + 9 * h * Real.sqrt μ * (weightedAncillary F t).trace.re *
        (weightedAncillary G t).trace.re := by
  let a := fun i => weight (weightedAncillary F t) (D.Q i)
  let b := fun j => weight (weightedAncillary G t) (E.Q j)
  have h0 := (norm_nonneg _).trans hh
  have hb : 0 ≤ ∑ j ∈ E.J, b j := sum_nonneg fun j _ =>
    mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg _)
  have ha := (trace_real_nonneg (weightedAncillary_psd F t ht)).2
  calc
    _ ≤ ∑ p ∈ D.J ×ˢ E.J,
        (ε * ‖coefficientVector (piece D E (comparison F G t) p)‖ ^ 2 +
          h * Real.sqrt μ * a p.1 * b p.2) := by
      refine sum_le_sum fun p hp' => ?_
      obtain ⟨hi,hj⟩ := mem_product.mp hp'
      exact projected_overlap hn hp hs hμ hr he herr hh ht (D.orth _ hi) (E.orth _ hj) F G
    _ = ε + h * Real.sqrt μ * ((∑ i ∈ D.J, a i) * (∑ j ∈ E.J, b j)) := by
      rw [sum_add_distrib, ← Finset.mul_sum, pieces_energy ht D E hc, mul_one, sum_product,
        sum_mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      have ht' := mul_le_mul D.cost E.cost hb (by positivity)
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ht'
        (by positivity : 0 ≤ h * Real.sqrt μ)).trans_eq (by ring))

theorem sum_overlap_rank (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hr : (μ • (1 : Matrix (A × B) (A × B) ℂ) - M * Mᴴ).PosSemidef)
    (he : P = H + R) (herr : ‖R‖ ≤ ε) (hh : ‖realign H‖ ≤ h)
    (ht : ∀ i, 0 ≤ t i) (ht2 : ∑ i, t i ^ 2 = 1)
    (hf : Orthonormal ℂ (fun i => coefficientVector (F i)))
    (hg : Orthonormal ℂ (fun i => coefficientVector (G i)))
    (D : Blocks (weightedAncillary F t) m) (E : Blocks (weightedAncillary G t) n) :
    ∑ p ∈ D.J ×ˢ E.J,
      ‖⟪coefficientVector M, coefficientVector (piece D E (comparison F G t) p)⟫_ℂ‖ ^ 2 ≤
      ε + 9 * (Fintype.card ι : ℝ) * h * Real.sqrt μ := by
  refine (sum_overlap_trace hn hp hs hμ hr he herr hh ht
    (comparison_normalized hf hg ht2) D E).trans ?_
  rw [ancillary_trace hf, ancillary_trace hg, mul_assoc (9 * h * Real.sqrt μ)]
  have ht0 := sum_nonneg (s := univ) (fun i _ => ht i)
  have hle := sum_weights_le ht2
  have ht' := mul_le_mul hle hle ht0 (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at ht'
  have h0 := (norm_nonneg _).trans hh
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ht'
    (by positivity : 0 ≤ 9 * h * Real.sqrt μ)).trans_eq (by ring))

omit [DecidableEq A] [DecidableEq B] in
theorem overlap_cauchy (M : Matrix (A × B) (A' × B') ℂ) (ht : ∀ i, 0 ≤ t i)
    (D : Blocks (weightedAncillary F t) m) (E : Blocks (weightedAncillary G t) n) :
    ‖⟪coefficientVector M, coefficientVector (comparison F G t)⟫_ℂ‖ ^ 2 ≤
      (D.J.card : ℝ) * E.J.card * (∑ p ∈ D.J ×ˢ E.J,
      ‖⟪coefficientVector M, coefficientVector (piece D E (comparison F G t) p)⟫_ℂ‖ ^ 2) := by
  let z := fun p => ⟪coefficientVector M, coefficientVector (piece D E (comparison F G t) p)⟫_ℂ
  have he : ⟪coefficientVector M, coefficientVector (comparison F G t)⟫_ℂ =
      ∑ p ∈ D.J ×ˢ E.J, z p := by
    simp only [z, ← trace_pairing_eq_inner, ← Matrix.trace_sum, ← Matrix.sum_mul,
      pieces_sum ht D E]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul]
    using Finset.sum_mul_sq_le_sq_mul_sq (D.J ×ˢ E.J) (fun _ => (1 : ℝ)) (fun p => ‖z p‖)

/-- Deterministic rank-k overlap. The index cardinality is k, including zero weights. -/
theorem rank_k_overlap (hn : frobeniusSq M = 1) (hp : OrthProj P) (hs : P * (M * Mᴴ) * P = M * Mᴴ)
    (hμ : 0 ≤ μ) (hr : (μ • (1 : Matrix (A × B) (A × B) ℂ) - M * Mᴴ).PosSemidef)
    (he : P = H + R) (herr : ‖R‖ ≤ ε) (hh : ‖realign H‖ ≤ h)
    (ht : ∀ i, 0 ≤ t i) (ht2 : ∑ i, t i ^ 2 = 1)
    (hf : Orthonormal ℂ (fun i => coefficientVector (F i)))
    (hg : Orthonormal ℂ (fun i => coefficientVector (G i))) :
    ‖⟪coefficientVector M, coefficientVector (comparison F G t)⟫_ℂ‖ ^ 2 ≤
      (L (Fintype.card A * Fintype.card ι) : ℝ) * L (Fintype.card B * Fintype.card ι) *
        (ε + 9 * (Fintype.card ι : ℝ) * h * Real.sqrt μ) := by
  obtain ⟨D⟩ := blocks_exist F ht
  obtain ⟨E⟩ := blocks_exist G ht
  refine (overlap_cauchy M ht D E).trans ?_
  have hcount := Nat.mul_le_mul D.count E.count
  refine mul_le_mul ?_ (sum_overlap_rank hn hp hs hμ hr he herr hh ht ht2 hf hg D E)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  exact_mod_cast hcount

#print axioms ordinary_expectation
#print axioms projected_overlap
#print axioms sum_overlap_trace
#print axioms sum_overlap_rank
#print axioms overlap_cauchy
#print axioms rank_k_overlap

end
end EntanglementOfPurification.Overlap
