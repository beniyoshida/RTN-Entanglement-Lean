import EPGeometricRank

/-! Exact correction of the geometric comparison by the exterior square root. -/
namespace EntanglementOfPurification.Upper
noncomputable section
open MeasureTheory Filter Matrix ReflectedEntropy Lemma4 Schmidt Geometric
open TensorContractions TensorNetworkWick CutGramCutGraph CutGramComplement CutGramEffectiveNetwork
  CutGramNormInstances CutGramBoundaryCoordinates CutGramReindex NetworkComponentGeometry
  NetworkTerminalGeometry GraphBoundarySewing UnequalReplicaEnsemble FiniteCutGap
  NetworkReplicaDimensions NetworkFiniteOptimization NetworkReplicaDualEnsemble
  ReflectedState ThreeBoundarySewing GramTraceDistance SchattenInequalities EntropyContinuity
open scoped Matrix.L2OpNorm ComplexOrder Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

section Correction
variable {P C : Type*} [Fintype P] [Fintype C] [DecidableEq C]
  {G : Matrix C C ℂ} (M : Matrix P C ℂ) (hg : G.PosSemidef) {t : ℝ}

theorem root_properties : hg.sqrt.PosSemidef ∧ hg.sqrt.IsHermitian ∧ hg.sqrt * hg.sqrt = G :=
  ⟨hg.posSemidef_sqrt, hg.posSemidef_sqrt.isHermitian, hg.sqrt_mul_self⟩

theorem root_error (ht : 0 ≤ t) (hb : ‖G - 1‖ ≤ t) : ‖hg.sqrt - 1‖ ≤ t := by
  have h := hg.isHermitian
  have he := MatrixSpectralBounds.cfc_operator_error_le h Real.sqrt (1 : ℝ → ℝ) t ht
  rw [cfc_one (p := IsSelfAdjoint) ℝ _ h, ← EffectiveCutMeasurable.sqrt_eq_cfc hg] at he
  apply he
  intro i
  let v := h.eigenvectorBasis i
  let r := h.eigenvalues i
  have hv : v ≠ 0 := h.eigenvectorBasis.orthonormal.ne_zero i
  have hw : (G - 1) *ᵥ (v : C → ℂ) = (r - 1) • (v : C → ℂ) := by
    rw [sub_mulVec, one_mulVec, sub_smul, one_smul]
    exact congrArg (fun y : C → ℂ => y - (fun j => v j)) (h.mulVec_eigenvectorBasis i)
  have hn := Matrix.l2_opNorm_mulVec (G - 1) v
  rw [hw] at hn
  change ‖(r-1) • v‖ ≤ _ at hn
  rw [norm_smul, Real.norm_eq_abs] at hn
  have ha := ((mul_le_mul_right (norm_pos_iff.mpr hv)).mp hn).trans hb
  change |Real.sqrt r - 1| ≤ t
  have hp : 0 ≤ r := hg.eigenvalues_nonneg i
  have heq : r - 1 = (Real.sqrt r - 1) * (Real.sqrt r + 1) := by
    nlinarith [Real.sq_sqrt hp]
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt r + 1)] at ha
  exact (le_mul_of_one_le_right (abs_nonneg _) (by simp)).trans ha

private def rowStar (i : P) : EuclideanSpace ℂ C :=
  (EuclideanSpace.equiv C ℂ).symm (fun j => Mᴴ j i)

private theorem rows_sq : frobeniusSq M = ∑ i, ‖rowStar M i‖ ^ 2 := by
  simp [rowStar, PiLp.norm_sq_eq_of_L2, frobeniusSq, Complex.normSq_eq_norm_sq]

theorem right_frobenius (R : Matrix C C ℂ) :
    frobeniusNorm (M * R) ≤ ‖R‖ * frobeniusNorm M := by
  unfold frobeniusNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (frobeniusSq_nonneg _), rows_sq, rows_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := Matrix.l2_opNorm_mulVec Rᴴ (rowStar M i)
  rw [Matrix.l2_opNorm_conjTranspose] at h
  have he : rowStar (M * R) i = (EuclideanSpace.equiv C ℂ).symm
      (Rᴴ *ᵥ (rowStar M i : C → ℂ)) := by
    unfold rowStar
    rw [conjTranspose_mul]
    rfl
  rw [he, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem correction_error (ht : 0 ≤ t) (hb : ‖G - 1‖ ≤ t) :
    frobeniusNorm (M * hg.sqrt - M) ≤ t * frobeniusNorm M := by
  have h := right_frobenius M (hg.sqrt - 1)
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (root_error hg ht hb) (frobeniusNorm_nonneg M))

theorem correction_nonzero (hm : M ≠ 0) (ht : 0 ≤ t) (hlt : t < 1) (hb : ‖G - 1‖ ≤ t) :
    M * hg.sqrt ≠ 0 := by
  have h := correction_error M hg ht hb
  intro hz
  rw [hz, zero_sub, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm,
    show coefficientVector (-M) = -coefficientVector M from rfl, norm_neg] at h
  rw [← frobeniusNorm_eq_norm] at h
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left
    (Real.sqrt_pos.mpr ((frobeniusSq_pos_iff M).mpr hm)) hlt)

def corrected := normalizedCoefficient (M * hg.sqrt)

theorem corrected_gram :
    corrected M hg * (corrected M hg)ᴴ =
      SupportProjector.normalize (SupportProjector.weighted M G) := by
  rw [corrected, normalizedCoefficient_gram, SupportProjector.weighted,
    GramPairFlatness.weighted_gram_factor M hg, SupportProjector.normalize, trace_gram,
    Complex.ofReal_re]
  rfl

theorem corrected_norms (hm : M ≠ 0) (ht : 0 ≤ t) (hlt : t < 1) (hb : ‖G - 1‖ ≤ t) :
    frobeniusNorm (normalizedCoefficient M) = 1 ∧ frobeniusNorm (corrected M hg) = 1 :=
  ⟨normalizedCoefficient_frobeniusNorm _ hm,
    normalizedCoefficient_frobeniusNorm _ (correction_nonzero M hg hm ht hlt hb)⟩

theorem corrected_close (hm : M ≠ 0) (ht : 0 ≤ t) (hlt : t < 1) (hb : ‖G - 1‖ ≤ t) :
    frobeniusNorm (corrected M hg - normalizedCoefficient M) ≤ 2*t := by
  refine (normalizedCoefficient_sub_le _ M (correction_nonzero M hg hm ht hlt hb) hm).trans ?_
  rw [div_le_iff₀ (show 0 < frobeniusNorm M from Real.sqrt_pos.mpr ((frobeniusSq_pos_iff M).mpr hm)),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (correction_error M hg ht hb) (by norm_num)

end Correction


section Continuity
variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq I] {F M : Matrix (A × B) (I × J) ℂ}

theorem aa_trace_distance (hf : frobeniusSq F = 1) (hm : frobeniusSq M = 1) :
    hermitianTraceNorm (aaMarginal F - aaMarginal M) ≤ 2 * frobeniusNorm (F-M) := by
  have h := gram_traceNorm_sub_le_two (cutMatrix F) (cutMatrix M)
    (by rw [frobeniusNorm, cut_norm, hf, Real.sqrt_one])
    (by rw [frobeniusNorm, cut_norm, hm, Real.sqrt_one])
  rw [show cutMatrix F - cutMatrix M = cutMatrix (F-M) from rfl, frobeniusNorm, cut_norm] at h
  exact h

def continuityError (t n : ℝ) := 3 * Real.sqrt (4*t) * (4 + Real.log n)

theorem aa_continuity_small (hf : frobeniusSq F = 1) (hm : frobeniusSq M = 1)
    {t : ℝ} (ht : 4*t ≤ 1) (h : frobeniusNorm (F-M) ≤ 2*t) :
    hermitianTraceNorm (aaMarginal F - aaMarginal M) ≤ 4*t ∧
    vonNeumannEntropy (aaMarginal F) ≤ vonNeumannEntropy (aaMarginal M) +
      continuityError t (Fintype.card (A × I)) := by
  have hd := (aa_trace_distance hf hm).trans
    (show 2*frobeniusNorm (F-M) ≤ 4*t by linarith)
  haveI : Nonempty (A × I) := by
    by_contra! he
    letI : IsEmpty (A × I) := not_nonempty_iff.mp he
    have hs := (cut_norm M).trans hm
    simp [frobeniusSq] at hs
  have htr (X : Matrix (A × B) (I × J) ℂ) (hx : frobeniusSq X = 1) :
      (aaMarginal X).trace = 1 := by rw [aaMarginal, trace_gram, cut_norm, hx, Complex.ofReal_one]
  have he := entropy_continuity_sqrt (posSemidef_self_mul_conjTranspose (cutMatrix F))
    (posSemidef_self_mul_conjTranspose (cutMatrix M)) (htr F hf) (htr M hm) (hd.trans ht)
  have hn : 1 ≤ (Fintype.card (A × I) : ℝ) := by exact_mod_cast Fintype.card_pos (α := A × I)
  refine ⟨hd, ?_⟩
  rw [add_comm, ← sub_le_iff_le_add]
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by norm_num))
    (add_nonneg (by norm_num) (Real.log_nonneg hn))))

/-- The same modulus covers large perturbations by the entropy dimension bound. -/
theorem aa_continuity (hf : frobeniusSq F = 1) (hm : frobeniusSq M = 1)
    {t : ℝ} (h : frobeniusNorm (F-M) ≤ 2*t) :
    hermitianTraceNorm (aaMarginal F - aaMarginal M) ≤ 4*t ∧
    vonNeumannEntropy (aaMarginal F) ≤ vonNeumannEntropy (aaMarginal M) +
      continuityError t (Fintype.card (A × I)) := by
  by_cases ht : 4*t ≤ 1
  · exact aa_continuity_small hf hm ht h
  refine ⟨(aa_trace_distance hf hm).trans (by linarith), ?_⟩
  have hr : 0 < (cutMatrix F).rank := by
    by_contra! hz
    have hs := prob_sum hf
    letI : IsEmpty (Fin (cutMatrix F).rank) :=
      ⟨fun i => (Nat.not_lt_of_ge (Nat.zero_le i.val)) (i.isLt.trans_le hz)⟩
    simp at hs
  have hn := (cutMatrix F).rank_le_card_height
  have hl : 0 ≤ Real.log (Fintype.card (A × I) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hr.trans_le hn)
  have he := entropy_tail hm 0
  rw [Nat.cast_zero, zero_add, Real.log_one, mul_zero] at he
  have hs : 1 ≤ Real.sqrt (4*t) := Real.le_sqrt_of_sq_le (by linarith)
  refine (entropy_rank F hf).trans ((Real.log_le_log (by exact_mod_cast hr)
    (Nat.cast_le.mpr hn)).trans ?_)
  unfold continuityError
  nlinarith

end Continuity

private theorem transport_weighted {P K L : Type*} [Fintype P] [Fintype K] [Fintype L]
    (T : Matrix P K ℂ) (G : Matrix K K ℂ) (e : L ≃ K) :
    SupportProjector.weighted (T.submatrix id e) (G.submatrix e e) =
      SupportProjector.weighted T G := by
  rw [SupportProjector.weighted, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv]
  rfl

attribute [local instance] Classical.propDecidable Classical.decEq
variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (Z : V → Bool) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "b₀" => outerBoundary A B C
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "γ₀" => Triway.cutCost a w (centerMask U)
local notation "Γ₀" => internalMinimum a w A B (centerMask U)
variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U)) (x : Sample a d)
local notation "M₀" => wedgeState a d Z A B C U hu x
local notation "G₀" => density a d u₀ W₀ x
local notation "e₀" => ancillaryEquiv a d u₀ W₀ Z
local notation "ρ₀" => fullAB a d A B C x

/-- The exterior density already includes the transpose and the edge join. -/
def exterior := (G₀).submatrix e₀ e₀

theorem exterior_psd : (exterior a d Z A B C U x).PosSemidef :=
  (density_posSemidef a d u₀ W₀ x).submatrix e₀

theorem exterior_norm :
    ‖exterior a d Z A B C U x - 1‖ = ‖G₀ - 1‖ :=
  squareEquiv_sub_one_norm (e₀).symm G₀

theorem exterior_weighted :
    SupportProjector.weighted M₀ (exterior a d Z A B C U x) =
      SupportProjector.weighted (insideMap a d A B C U hu x) G₀ :=
  transport_weighted _ _ e₀

def psi := corrected M₀ (exterior_psd a d Z A B C U x)

local notation "Ψ₀" => psi a d Z A B C U hu x
section Exact
variable (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
include hD hd

theorem psi_gram : Ψ₀ * (Ψ₀)ᴴ = ρ₀ := by
  rw [psi, corrected_gram, exterior_weighted, full_state a d w A B C U hu x D hD hd]

variable (t : ℝ) (ht : 0 ≤ t) (hlt : t < 1)
    (hi : gramError (halfMap a d (bulkMask A B C) (centerMask U) x) ≤ t)
    (ho : gramError (halfMap a d (bulkMask A B C) (complement (centerMask U)) x) ≤ t)
include hi ho hlt

theorem reference_ne : M₀ ≠ 0 := by
  rw [wedge_nonzero]
  have h := (full_positive a d w A B C U hu x D hD hd t hlt hi ho).1
  intro hz
  simp [SupportProjector.weighted,hz] at h

include ht
theorem exact_purification :
    frobeniusSq Ψ₀ = 1 ∧ Ψ₀ * (Ψ₀)ᴴ = ρ₀ ∧
    frobeniusNorm (Ψ₀ - normalizedCoefficient M₀) ≤ 2*t := by
  have hm := reference_ne a d w Z A B C U hu x D hD hd t hlt hi ho
  have hb := (exterior_norm a d Z A B C U x).le.trans
    ((outside_error a d A B C U x).le.trans ho)
  have hg := exterior_psd a d Z A B C U x
  exact ⟨normalized_sq _ (correction_nonzero M₀ hg hm ht hlt hb),
    psi_gram a d w Z A B C U hu x D hD hd, corrected_close M₀ hg hm ht hlt hb⟩

end Exact
end
end EntanglementOfPurification.Upper


