import EFSwap
import EPSupportProjector

/-! Lifting a finite ensemble of a normalized Gram state through its amplitude. -/
namespace EntanglementOfFormation
noncomputable section
open Matrix ReflectedEntropy ReflectedState SchattenInequalities
open EntanglementOfPurification.MatrixIdentity EntanglementOfPurification.SupportProjector
open scoped ComplexOrder
set_option maxHeartbeats 800000

section Factor
variable {D C : Type*} [Fintype D] [Fintype C] [DecidableEq D] [DecidableEq C]

/-- Lift the columns of the row-space projector through the adjoint, then
take adjoints. No choice of basis for the kernel is needed. -/
theorem projector_factor (X : Matrix D C ℂ) :
    ∃ Y : Matrix C D ℂ, Y * X = imageProj Xᴴ ∧ X * Y * X = X := by
  let P := imageProj Xᴴ
  have hp := image_orth Xᴴ
  have cols (i : C) : ∃ v : D → ℂ, Xᴴ *ᵥ v = Pᵀ i := by
    change Pᵀ i ∈ LinearMap.range Xᴴ.mulVecLin
    rw [← image_range]
    exact ⟨Pi.single i 1, mulVec_single_one P i⟩
  choose v hv using cols
  let W : Matrix D C ℂ := fun j i => v i j
  have hw : Xᴴ * W = P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, mulVec_single_one, mulVec_single_one]
    exact hv i
  have hy : Wᴴ * X = imageProj Xᴴ := by
    have h := congrArg Matrix.conjTranspose hw
    rw [conjTranspose_mul, conjTranspose_conjTranspose, show Pᴴ = P from hp.herm.eq] at h
    exact h
  refine ⟨Wᴴ, hy, ?_⟩
  rw [Matrix.mul_assoc, hy]
  have h := congrArg Matrix.conjTranspose (image_fix Xᴴ)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hp.herm.eq] at h
  exact h
end Factor

variable {A B C D ι : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype ι]
  {p : ι → ℝ} {F : ι → Matrix A B ℂ} {X : Matrix (A × B) C ℂ}

theorem gram_state (hx : X ≠ 0) :
    0 < frobeniusSq X ∧ (marginal X).PosSemidef ∧ (marginal X).trace = 1 :=
  ⟨(frobeniusSq_pos_iff X).mpr hx, marginal_posSemidef X, marginal_trace_one X hx⟩

private theorem trace_transformed (T : Matrix D (A × B) ℂ) (M : Matrix A B ℂ) :
    (T * ketBra M M * Tᴴ).trace.re =
      ‖(EuclideanSpace.equiv D ℂ).symm (T *ᵥ (coefficientVector M : A × B → ℂ))‖ ^ 2 := by
  let W : Matrix (A × B) Unit ℂ := fun j _ => coefficientVector M j
  have he : ketBra M M = W * Wᴴ := by
    ext i j
    simp [Matrix.mul_apply, W, ketBra, vecMulVec]
  rw [he, ← Matrix.mul_assoc, Matrix.mul_assoc (T * W), ← conjTranspose_mul,
    trace_gram, Complex.ofReal_re, PiLp.norm_sq_eq_of_L2]
  simp only [frobeniusSq, Fintype.sum_unique, Complex.normSq_eq_norm_sq]
  rfl

/-- Transform all ensemble members at once. The same trace formula applies
to the lifting map and to the error of reconstruction. -/
theorem ensemble_norm_sum (h : IsEnsemble (marginal X) p F) (T : Matrix D (A × B) ℂ) :
    ∑ i, p i * ‖(EuclideanSpace.equiv D ℂ).symm
      (T *ᵥ (coefficientVector (F i) : A × B → ℂ))‖ ^ 2 =
      (frobeniusSq X)⁻¹ * ((T * X) * (T * X)ᴴ).trace.re := by
  calc
    _ = (T * marginal X * Tᴴ).trace.re := by
      rw [← h.mixture, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, ← trace_transformed]
      simp [RCLike.real_smul_eq_coe_mul]
    _ = _ := by
      rw [marginal, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (T * X), ← conjTranspose_mul, trace_smul]
      simp [RCLike.real_smul_eq_coe_mul]


/-- The squared Euclidean norms have an exact mean. Zero-weight members
contribute nothing and are not required to lie in the image. -/
theorem ensemble_preimages (h : IsEnsemble (marginal X) p F) :
    ∃ z : ι → C → ℂ, (∀ i, 0 < p i → coeff X (z i) = F i) ∧
      ∑ i, p i * ‖(EuclideanSpace.equiv C ℂ).symm (z i)‖ ^ 2 =
        (X.rank : ℝ) / frobeniusSq X := by
  classical
  obtain ⟨Y, hy, hxy⟩ := projector_factor X
  let v : ι → A × B → ℂ := fun i => coefficientVector (F i)
  refine ⟨fun i => Y *ᵥ v i, ?_, ?_⟩
  · let T := 1 - X * Y
    have ht : T * X = 0 := by rw [show T = 1 - X * Y from rfl, Matrix.sub_mul,
      Matrix.one_mul, hxy, sub_self]
    have hs := ensemble_norm_sum h T
    rw [ht, Matrix.zero_mul, trace_zero, Complex.zero_re, mul_zero] at hs
    intro i hi
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (h.nonneg j) (sq_nonneg _))).mp hs i (Finset.mem_univ i)
    have hn := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hi.ne'))
    have hz : T *ᵥ v i = 0 := by
      apply (EuclideanSpace.equiv (A × B) ℂ).symm.injective
      rw [map_zero]
      exact hn
    rw [show T = 1 - X * Y from rfl, sub_mulVec, one_mulVec, ← mulVec_mulVec] at hz
    ext a b
    exact congrFun (sub_eq_zero.mp hz).symm (a,b)
  · have hs := ensemble_norm_sum h Y
    have hp := image_orth Xᴴ
    rw [hy, hp.herm.eq, hp.idem, hp.trace_rank, image_rank, rank_conjTranspose,
      Complex.natCast_re, mul_comm, ← div_eq_mul_inv] at hs
    exact hs

end
end EntanglementOfFormation

#print axioms EntanglementOfFormation.projector_factor
#print axioms EntanglementOfFormation.gram_state
#print axioms EntanglementOfFormation.ensemble_norm_sum
#print axioms EntanglementOfFormation.ensemble_preimages
