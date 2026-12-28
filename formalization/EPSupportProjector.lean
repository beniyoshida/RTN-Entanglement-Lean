import EPComparisonSupport
import GramSupportFlatness

/-! Flat rectangular maps and their trace-normalized weighted states. -/
namespace EntanglementOfPurification.SupportProjector
noncomputable section
open Matrix ReflectedEntropy ReflectedState GramSupportFlatness MatrixSpectralBounds
  MatrixPurificationApprox SchattenTriangle
open AncillarySupport MatrixGrouping Overlap
open scoped Matrix.L2OpNorm ComplexOrder
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {P C : Type*} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]
  {N : Matrix P C ℂ} {G : Matrix C C ℂ} {t : ℝ}

def imageProj (N : Matrix P C ℂ) := supp (N * Nᴴ)

theorem image_orth (N : Matrix P C ℂ) : OrthProj (imageProj N) := by
  rw [imageProj, supp, ← proj_support (posSemidef_self_mul_conjTranspose N).isHermitian]
  exact ⟨proj_hermitian _ _, proj_idem _ _⟩

theorem image_fix (N : Matrix P C ℂ) : imageProj N * N = N := by
  have hp := image_orth N
  have he : N * Nᴴ * imageProj N = N * Nᴴ := by
    apply Matrix.ext_of_mulVec_single
    intro i
    let v : P → ℂ := Pi.single i 1
    have hv : imageProj N *ᵥ (imageProj N *ᵥ v - v) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hp.idem, sub_self]
    have hu := (support_kernel (posSemidef_self_mul_conjTranspose N).isHermitian _).mp hv
    rw [mulVec_sub, mulVec_mulVec] at hu
    exact sub_eq_zero.mp hu
  have hc := congrArg Matrix.conjTranspose he
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hp.herm.eq] at hc
  exact AncillarySupport.support hp (by rw [hc, he])

theorem image_rank (N : Matrix P C ℂ) : (imageProj N).rank = N.rank := by
  rw [imageProj, supp, ← proj_support (posSemidef_self_mul_conjTranspose N).isHermitian,
    proj_rank, nonzeroSpectrum_card_eq_rank, rank_self_mul_conjTranspose]

theorem image_range (N : Matrix P C ℂ) :
    LinearMap.range (imageProj N).mulVecLin = LinearMap.range N.mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    refine ⟨N *ᵥ v, ?_⟩
    change imageProj N *ᵥ (N *ᵥ v) = N *ᵥ v
    rw [mulVec_mulVec, image_fix]
  · exact (image_rank N).symm

theorem full_rank (ht : t < 1) (hn : ‖Nᴴ * N - 1‖ ≤ t) :
    N.rank = Fintype.card C := by
  rw [← rank_self_mul_conjTranspose, rank_left_gram_of_flat N (hn.trans_lt ht)]

theorem projector_rank (ht : t < 1) (hn : ‖Nᴴ * N - 1‖ ≤ t) :
    (imageProj N).rank = Fintype.card C := (image_rank N).trans (full_rank ht hn)

theorem projector_error (ht : 0 ≤ t) (hn : ‖Nᴴ * N - 1‖ ≤ t) :
    ‖imageProj N - N * Nᴴ‖ ≤ t := by
  have h := (posSemidef_self_mul_conjTranspose N).isHermitian
  have he := cfc_operator_error_le h (fun x => if x = 0 then 0 else 1) (fun x => x) t ht
  rw [cfc_id' (p := IsSelfAdjoint) ℝ _ h] at he
  apply he
  intro i
  by_cases hi : h.eigenvalues i = 0
  · simp [hi, ht]
  · dsimp only
    rw [if_neg hi, abs_sub_comm]
    exact (nonzero_left_gram_eigenvalue_flat N i hi).trans hn

private theorem upper {X : Matrix C C ℂ} (hx : X.IsHermitian) (hb : ‖X‖ ≤ t) :
    (t • (1 : Matrix C C ℂ) - X).PosSemidef := by
  let L := spectralHom hx.eigenvectorUnitary
  have he : X = L (fun i => (hx.eigenvalues i : ℂ)) := hx.spectral_theorem
  suffices h : (L (t • (1 : C → ℂ) - fun i => (hx.eigenvalues i : ℂ))).PosSemidef by
    rwa [map_sub, map_smul, map_one, ← he] at h
  apply PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  have h := (le_abs_self _).trans ((eigenvalue_abs_le_operator_norm hx i).trans hb)
  simp [sub_nonneg, Complex.real_smul, h]

private theorem lower (hh : G.IsHermitian) (hg : ‖G - 1‖ ≤ t) :
    (G - (1-t) • (1 : Matrix C C ℂ)).PosSemidef := by
  have h := upper ((isHermitian_one : (1 : Matrix C C ℂ).IsHermitian).sub hh)
    ((norm_sub_rev _ _).le.trans hg)
  rwa [sub_smul, one_smul, show G - (1 - t • (1 : Matrix C C ℂ)) = t • 1 - (1 - G) by abel]


def weighted (N : Matrix P C ℂ) (G : Matrix C C ℂ) := N * G * Nᴴ

def normalize (X : Matrix P P ℂ) := X.trace.re⁻¹ • X

theorem weighted_lower (ht : t < 1) (hn : ‖Nᴴ * N - 1‖ ≤ t)
    (hp : G.PosSemidef) (hg : ‖G - 1‖ ≤ t) :
    (Fintype.card C : ℝ) * (1-t)^2 ≤ (weighted N G).trace.re := by
  have h := (trace_real_nonneg ((lower hp.isHermitian hg).mul_mul_conjTranspose_same N)).2
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    trace_sub, trace_smul, trace_mul_comm N Nᴴ, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h
  have k := (trace_real_nonneg (lower (posSemidef_conjTranspose_mul_self N).isHermitian hn)).2
  rw [trace_sub, trace_smul, trace_one, Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.natCast_re] at k
  unfold weighted
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) k]

variable [Nonempty C]

theorem weighted_positive (ht : t < 1) (hn : ‖Nᴴ * N - 1‖ ≤ t)
    (hp : G.PosSemidef) (hg : ‖G - 1‖ ≤ t) : 0 < (weighted N G).trace.re :=
  lt_of_lt_of_le (mul_pos (by positivity) (pow_pos (sub_pos.mpr ht) _)) (weighted_lower ht hn hp hg)

private theorem near_norm (hg : ‖G - 1‖ ≤ t) : ‖G‖ ≤ 1+t := by
  have h := norm_add_le (G - 1) 1
  rw [sub_add_cancel, norm_one] at h
  linarith

theorem weighted_norm (hn : ‖Nᴴ * N - 1‖ ≤ t) (hg : ‖G - 1‖ ≤ t) :
    ‖weighted N G‖ ≤ (1+t)^2 := by
  have h := near_norm hn
  rw [l2_opNorm_conjTranspose_mul_self] at h
  calc
    _ ≤ ‖N * G‖ * ‖Nᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖N‖ * ‖G‖ * ‖Nᴴ‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖N‖ ^ 2 * ‖G‖ := by rw [l2_opNorm_conjTranspose]; ring
    _ ≤ _ := by
      rw [sq (1+t), sq]
      exact mul_le_mul h (near_norm hg) (norm_nonneg _) ((norm_nonneg G).trans (near_norm hg))

private theorem invertible_near (ht : t < 1) (hg : ‖G - 1‖ ≤ t) : G * G⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  apply (Matrix.isUnit_iff_isUnit_det G).mp
  have h : ‖1 - G‖ < 1 := by rw [norm_sub_rev]; exact hg.trans_lt ht
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h

theorem state_range (ht : t < 1) (hn : ‖Nᴴ * N - 1‖ ≤ t)
    (hp : G.PosSemidef) (hg : ‖G - 1‖ ≤ t) :
    LinearMap.range (normalize (weighted N G)).mulVecLin = LinearMap.range N.mulVecLin := by
  let X := weighted N G
  have hx : X.trace.re ≠ 0 := (weighted_positive ht hn hp hg).ne'
  have he : X * (N * (Nᴴ * N)⁻¹ * G⁻¹) = N := by
    unfold X weighted
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (N * G) Nᴴ N,
      Matrix.mul_assoc (N * G) (Nᴴ * N), invertible_near ht hn, Matrix.mul_one, Matrix.mul_assoc,
      invertible_near ht hg, Matrix.mul_one]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨X.trace.re⁻¹ • (G *ᵥ (Nᴴ *ᵥ v)), ?_⟩
    change N *ᵥ _ = (X.trace.re⁻¹ • (N * G * Nᴴ)) *ᵥ v
    rw [Matrix.smul_mulVec_assoc, Matrix.mulVec_smul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨v,rfl⟩
    refine ⟨X.trace.re • ((N * (Nᴴ * N)⁻¹ * G⁻¹) *ᵥ v), ?_⟩
    change (X.trace.re⁻¹ • X) *ᵥ _ = N *ᵥ v
    rw [Matrix.smul_mulVec_assoc, Matrix.mulVec_smul, inv_smul_smul₀ hx, mulVec_mulVec, he]

theorem state_properties (ht : t < 1) (hn : ‖Nᴴ * N - 1‖ ≤ t)
    (hp : G.PosSemidef) (hg : ‖G - 1‖ ≤ t) :
    let ρ := normalize (weighted N G)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ imageProj N * ρ * imageProj N = ρ := by
  have hx := weighted_positive ht hn hp hg
  have hy : (weighted N G).PosSemidef := hp.mul_mul_conjTranspose_same N
  refine ⟨posSemidef_real_smul hy (inv_nonneg.mpr hx.le), ?_, ?_⟩
  · dsimp only [normalize]
    rw [trace_smul, (trace_real_nonneg hy).1, Complex.real_smul, ← Complex.ofReal_mul,
      Complex.ofReal_re, inv_mul_cancel₀ hx.ne', Complex.ofReal_one]
  · have hr := congrArg Matrix.conjTranspose (image_fix N)
    rw [conjTranspose_mul, (image_orth N).herm.eq] at hr
    dsimp only [normalize, weighted]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      image_fix, Matrix.mul_assoc (N * G), hr]

theorem state_bound (ht : t < 1) (hn : ‖Nᴴ * N - 1‖ ≤ t)
    (hp : G.PosSemidef) (hg : ‖G - 1‖ ≤ t) :
    let ρ := normalize (weighted N G)
    let μ := (1+t)^2 / ((Fintype.card C : ℝ) * (1-t)^2)
    ‖ρ‖ ≤ μ ∧ (μ • (1 : Matrix P P ℂ) - ρ).PosSemidef ∧
      (Fintype.card C : ℝ) * ‖ρ‖ ≤ (1+t)^2 / (1-t)^2 := by
  have hx := weighted_positive ht hn hp hg
  have hc : 0 < (Fintype.card C : ℝ) := by positivity
  have hb : ‖normalize (weighted N G)‖ ≤ (1+t)^2 / ((Fintype.card C : ℝ) * (1-t)^2) := by
    rw [normalize, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), ← div_eq_inv_mul]
    exact div_le_div₀ (sq_nonneg _) (weighted_norm hn hg)
      (mul_pos hc (pow_pos (sub_pos.mpr ht) _)) (weighted_lower ht hn hp hg)
  refine ⟨hb, upper (state_properties ht hn hp hg).1.isHermitian hb, ?_⟩
  refine (mul_le_mul_of_nonneg_left hb hc.le).trans_eq ?_
  rw [mul_div_assoc' , mul_div_mul_left _ _ hc.ne']

end
end EntanglementOfPurification.SupportProjector

