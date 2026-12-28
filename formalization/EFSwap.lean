import EFFormation

/-! Two-copy partial swap, with the copies ordered as (A × B) × (A × B). -/
namespace EntanglementOfFormation
noncomputable section
open Matrix ReflectedEntropy ReflectedState EntropyContinuity
open scoped Kronecker ComplexOrder InnerProductSpace Matrix.L2OpNorm
set_option maxHeartbeats 1000000

variable {A B C : Type*}

def swapIndex (i : (A × B) × (A × B)) : (A × B) × (A × B) :=
  ((i.2.1, i.1.2), (i.1.1, i.2.2))

/-- Permutation matrix exchanging only the two A indices. -/
def swapA (A B : Type*) [DecidableEq A] [DecidableEq B] :
    Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ :=
  fun i j => if swapIndex i = j then 1 else 0

theorem swapA_hermitian [DecidableEq A] [DecidableEq B] :
    (swapA A B).IsHermitian := by
  ext i j
  have h : swapIndex j = i ↔ swapIndex i = j :=
    ⟨fun e => (congrArg swapIndex e).symm, fun e => (congrArg swapIndex e).symm⟩
  simp [conjTranspose_apply, swapA, h]

/-- The unnormalized two-copy input, equipped with the Euclidean norm. -/
def twoCopy (z : C → ℂ) : EuclideanSpace ℂ (C × C) :=
  (WithLp.equiv 2 _).symm (fun i => z i.1 * z i.2)

variable [Fintype C] (X : Matrix (A × B) C ℂ) (z : C → ℂ)

def coeff : Matrix A B ℂ := fun a b => (X *ᵥ z) (a,b)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def K : Matrix (C × C) (C × C) ℂ :=
  (X ⊗ₖ X)ᴴ * swapA A B * (X ⊗ₖ X)

omit [Fintype C] in
theorem K_hermitian : (K X).IsHermitian := by
  rw [IsHermitian, K, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, swapA_hermitian.eq, Matrix.mul_assoc]

omit [Fintype C] in
theorem swapA_apply (v : (A × B) × (A × B) → ℂ) (i : (A × B) × (A × B)) :
    (swapA A B *ᵥ v) i = v (swapIndex i) := by
  simp [mulVec, dotProduct, swapA, ite_mul]

/- Entry formula with the four input indices exposed. -/
omit [Fintype C] in
theorem K_entry (i j : C × C) :
    K X i j = ∑ a, ∑ b, ∑ c, ∑ d,
      star (X (a,b) i.1 * X (c,d) i.2) * (X (c,b) j.1 * X (a,d) j.2) := by
  rw [K, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
    kronecker]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (fun u => star (X (a,b) i.1 * X (c,d) i.2) * u)
    (swapA_apply (fun k => (X ⊗ₖ X) k j) ((a,b),(c,d)))

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem twoCopy_map :
    (X ⊗ₖ X) *ᵥ (twoCopy z : C × C → ℂ) =
      (twoCopy (X *ᵥ z) : (A × B) × (A × B) → ℂ) := by
  funext i
  change (∑ j : C × C, X i.1 j.1 * X i.2 j.2 * (z j.1 * z j.2)) =
    (∑ j, X i.1 j * z j) * ∑ k, X i.2 k * z k
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem swap_trace (v : A × B → ℂ) :
    let M : Matrix A B ℂ := fun a b => v (a,b)
    trace ((M * Mᴴ)^2) =
      star (twoCopy v : (A × B) × (A × B) → ℂ) ⬝ᵥ
        (swapA A B *ᵥ (twoCopy v : (A × B) × (A × B) → ℂ)) := by
  dsimp only
  simp only [sq, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    dotProduct, Pi.star_apply, swapA_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change _ = star (v (a,b) * v (c,d)) * (v (c,b) * v (a,d))
  rw [StarMul.star_mul]
  ring

/-- Exact complex equality. The first argument of the inner product is conjugated. -/
theorem swap_identity :
    trace ((coeff X z * (coeff X z)ᴴ)^2) =
      ⟪twoCopy z, (EuclideanSpace.equiv (C × C) ℂ).symm
        (K X *ᵥ (twoCopy z : C × C → ℂ))⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = (K X *ᵥ (twoCopy z : C × C → ℂ)) ⬝ᵥ star (twoCopy z : C × C → ℂ)
  rw [dotProduct_comm, K, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, twoCopy_map]
  exact swap_trace (X *ᵥ z)


theorem twoCopy_norm_sq :
    ‖twoCopy z‖ ^ 2 = ‖(EuclideanSpace.equiv C ℂ).symm z‖ ^ 4 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change (∑ i : C × C, ‖z i.1 * z i.2‖ ^ 2) =
    (∑ i, ‖z i‖ ^ 2) * ∑ j, ‖z j‖ ^ 2
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, norm_mul, mul_pow]

variable [DecidableEq C]

theorem purity_le_opNorm :
    (trace ((coeff X z * (coeff X z)ᴴ)^2)).re ≤
      ‖K X‖ * ‖(EuclideanSpace.equiv C ℂ).symm z‖ ^ 4 := by
  rw [swap_identity, ← twoCopy_norm_sq]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec (K X) (twoCopy z))
    (norm_nonneg _)).trans_eq (by ring)

omit [DecidableEq B] [DecidableEq C] in
theorem entropy_purity {M : Matrix A B ℂ} (hn : frobeniusSq M = 1) :
    -Real.log (trace ((M * Mᴴ)^2)).re ≤ pureEntropy M := by
  have hm := (frobeniusSq_pos_iff M).mp (by rw [hn]; exact zero_lt_one)
  rw [pureEntropy_eq hn]
  simpa only [marginal, hn, inv_one, one_smul] using
    DensityEntropy.marginal_neg_log_purity_le_vonNeumann M hm

omit [DecidableEq B] [DecidableEq C] in
theorem purity_pos {M : Matrix A B ℂ} (hn : frobeniusSq M = 1) :
    0 < (trace ((M * Mᴴ)^2)).re := by
  have he : trace (M * Mᴴ) = 1 := by rw [trace_gram, hn, Complex.ofReal_one]
  have hne : M * Mᴴ ≠ 0 := by
    intro h
    rw [h, trace_zero] at he
    exact zero_ne_one he
  have hg := trace_gram (M * Mᴴ)
  rw [(posSemidef_self_mul_conjTranspose M).isHermitian.eq] at hg
  rw [sq, hg, Complex.ofReal_re]
  exact (frobeniusSq_pos_iff _).mpr hne

/-- Entropy of any unit output, without any normalization assumption on its input. -/
theorem entropy_of_unit_output (hn : frobeniusSq (coeff X z) = 1) :
    -Real.log (‖K X‖ * ‖(EuclideanSpace.equiv C ℂ).symm z‖ ^ 4) ≤ pureEntropy (coeff X z) :=
  (neg_le_neg (Real.log_le_log (purity_pos hn) (purity_le_opNorm X z))).trans
    (entropy_purity hn)

end
end EntanglementOfFormation

#print axioms EntanglementOfFormation.swapA_hermitian
#print axioms EntanglementOfFormation.K_hermitian
#print axioms EntanglementOfFormation.K_entry
#print axioms EntanglementOfFormation.swap_identity
#print axioms EntanglementOfFormation.twoCopy_norm_sq
#print axioms EntanglementOfFormation.purity_le_opNorm
#print axioms EntanglementOfFormation.entropy_purity
#print axioms EntanglementOfFormation.purity_pos
#print axioms EntanglementOfFormation.entropy_of_unit_output
