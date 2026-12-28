import WedgeRank

/-! # The overlap is a trace on the support of the physical density -/
namespace ReflectedEntropy.WedgeOverlap
noncomputable section
open Matrix GramSupportFlatness ReflectedState EntropyContinuity
open scoped BigOperators Matrix.L2OpNorm ComplexOrder Topology
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq K]

def Supported (D H : Matrix A A ℂ) : Prop :=
  ∀ v : A → ℂ, H *ᵥ v = 0 → D *ᵥ v = 0

theorem support_factor (M : Matrix A B ℂ) (N : Matrix B B ℂ) (z : ℂ) :
    Supported (z • ((M * N) * (M * N)ᴴ)) (M * Mᴴ) := by
  intro v hv
  have hm := (self_mul_conjTranspose_mulVec_eq_zero M v).mp hv
  rw [smul_mulVec_assoc,conjTranspose_mul,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,hm,
    mulVec_zero,mulVec_zero,mulVec_zero,smul_zero]

theorem overlap_zero {D H : Matrix A A ℂ} (hD : D.IsHermitian) (hH : H.IsHermitian)
    (hs : Supported D H) (i j : A) (hi : hD.eigenvalues i ≠ 0)
    (hj : hH.eigenvalues j = 0) : overlap hD hH i j = 0 := by
  let v : A → ℂ := hD.eigenvectorBasis i
  let w : A → ℂ := hH.eigenvectorBasis j
  have hv : D *ᵥ v = hD.eigenvalues i • v := hD.mulVec_eigenvectorBasis i
  have hw : H *ᵥ w = 0 := by
    rw [show H *ᵥ w = hH.eigenvalues j • w from hH.mulVec_eigenvectorBasis j,hj,zero_smul]
  have h0 : star (D *ᵥ v) ⬝ᵥ w = 0 := by
    rw [star_mulVec,hD.eq,← dotProduct_mulVec,hs w hw,dotProduct_zero]
  rw [hv,star_smul,star_trivial,smul_dotProduct] at h0
  have h := (smul_eq_zero.mp h0).resolve_left hi
  unfold overlap
  have he : (star (hD.eigenvectorUnitary : Matrix A A ℂ) *
      (hH.eigenvectorUnitary : Matrix A A ℂ)) i j = star v ⬝ᵥ w := by
    simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    rfl
  rw [he,h]
  simp

theorem trace_on_range {D : Matrix A A ℂ} (hD : D.PosSemidef)
    (M : Matrix A B ℂ) (hs : Supported D (M*Mᴴ)) (a : ℝ) (ha : 0<a) :
    let X := cfc (fun x : ℝ => x ^ a) D
    |(trace (X * (M*Mᴴ))).re - (trace X).re| ≤ ‖Mᴴ*M-1‖ * (trace X).re := by
  let hd := hD.isHermitian
  let hh := (posSemidef_self_mul_conjTranspose M).isHermitian
  dsimp only
  rw [re_trace_cfc_mul_eq_overlap hd hh,trace_cfc_eq_sum_eigenvalues hd,Complex.ofReal_re,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  let x := hd.eigenvalues i ^ a
  have hx : 0 ≤ x := Real.rpow_nonneg (hD.eigenvalues_nonneg i) _
  change |(∑ j, x * hh.eigenvalues j * overlap hd hh i j) - x| ≤ _ * x
  have hr : ∑ j, x * overlap hd hh i j = x := by rw [← Finset.mul_sum,overlap_row_sum,mul_one]
  have hr' : ∑ j, ‖Mᴴ*M-1‖ * x * overlap hd hh i j = ‖Mᴴ*M-1‖ * x := by
    rw [← Finset.mul_sum,overlap_row_sum,mul_one]
  refine le_trans ?_ hr'.le
  conv_lhs => rhs; rhs; rw [← hr]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : hd.eigenvalues i = 0
  · have hz : x = 0 := by simp only [x,hi,Real.zero_rpow ha.ne']
    simp [hz]
  by_cases hj : hh.eigenvalues j = 0
  · simp [overlap_zero hd hh hs i j hi hj]
  rw [← sub_mul, show x * hh.eigenvalues j - x = (hh.eigenvalues j - 1)*x by ring,
    abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (overlap_nonneg hd hh i j)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (nonzero_left_gram_eigenvalue_flat M j hj) hx) (overlap_nonneg hd hh i j)

theorem trace_power (T : Matrix A K ℂ) (a : ℝ) :
    (trace (cfc (fun x : ℝ => x ^ a) (T*Tᴴ))).re =
      frobeniusSq (cfc (fun x : ℝ => x ^ (a/2)) (T*Tᴴ)) := by
  have h := posSemidef_self_mul_conjTranspose T
  rw [trace_cfc_eq_sum_eigenvalues h.isHermitian,Complex.ofReal_re,
    MatrixPurificationApprox.frobeniusSq_cfc h.isHermitian]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.rpow_mul_natCast (h.eigenvalues_nonneg i)]
  norm_num

#print axioms support_factor
#print axioms overlap_zero
#print axioms trace_on_range
#print axioms trace_power
end
end ReflectedEntropy.WedgeOverlap
