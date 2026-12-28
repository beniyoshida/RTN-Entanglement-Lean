import GramTraceDistance
import EPMatrixIdentity

/-! Entanglement of formation as the infimum over all finite pure-state ensembles. -/
namespace EntanglementOfFormation
noncomputable section
open Matrix ReflectedEntropy ReflectedState EntropyContinuity
  GramTraceDistance SchattenInequalities EntanglementOfPurification.MatrixIdentity
open scoped ComplexOrder
set_option maxHeartbeats 800000

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
  {ρ : Matrix (A × B) (A × B) ℂ}

/-- Entropy in nats of the A marginal of a normalized coefficient matrix. -/
def pureEntropy (M : Matrix A B ℂ) : ℝ := vonNeumannEntropy (M * Mᴴ)

theorem pureEntropy_eq {M : Matrix A B ℂ} (hn : frobeniusSq M = 1) :
    pureEntropy M = DensityEntropy.vonNeumann M := by
  have he : marginal M = M * Mᴴ := by simp [marginal, hn]
  rw [pureEntropy, ← he, vonNeumannEntropy_marginal]
  rfl

theorem pureEntropy_nonneg {M : Matrix A B ℂ} (hn : frobeniusSq M = 1) :
    0 ≤ pureEntropy M := by
  exact (vonNeumannEntropy_bounds (posSemidef_self_mul_conjTranspose M)
    (by rw [trace_gram, hn, Complex.ofReal_one])).1

variable {ι : Type*} [Fintype ι]

/-- Every ensemble member is a unit vector, even if assigned probability zero. -/
structure IsEnsemble (ρ : Matrix (A × B) (A × B) ℂ)
    (p : ι → ℝ) (F : ι → Matrix A B ℂ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  unit : ∀ i, frobeniusSq (F i) = 1
  mixture : ∑ i, p i • ketBra (F i) (F i) = ρ

def achievable (ρ : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {s | ∃ (m : ℕ) (p : Fin m → ℝ) (F : Fin m → Matrix A B ℂ),
    IsEnsemble ρ p F ∧ ∑ i, p i * pureEntropy (F i) = s}

def EF (ρ : Matrix (A × B) (A × B) ℂ) : ℝ := sInf (achievable ρ)

theorem mem_achievable {p : ι → ℝ} {F : ι → Matrix A B ℂ} (h : IsEnsemble ρ p F) :
    ∑ i, p i * pureEntropy (F i) ∈ achievable ρ := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, p ∘ e, F ∘ e, ⟨fun i => h.nonneg _, ?_, fun i => h.unit _, ?_⟩, ?_⟩
  · exact (e.sum_comp p).trans h.total
  · exact (e.sum_comp (fun i => p i • ketBra (F i) (F i))).trans h.mixture
  · exact e.sum_comp (fun i => p i * pureEntropy (F i))

omit [DecidableEq A] in
private theorem restore (M : Matrix A B ℂ) (hm : M ≠ 0) :
    frobeniusSq M • ketBra (normalizedCoefficient M) (normalizedCoefficient M) =
      ketBra M M := by
  have hp := (frobeniusSq_pos_iff M).mpr hm
  have hs : frobeniusNorm M ^ 2 = frobeniusSq M := Real.sq_sqrt hp.le
  have hc : (frobeniusSq M : ℂ) * ((frobeniusNorm M : ℂ)⁻¹)^2 = 1 := by
    rw [inv_pow, ← Complex.ofReal_pow, hs, mul_inv_cancel₀]
    exact_mod_cast hp.ne'
  ext ⟨a,b⟩ ⟨c,d⟩
  change frobeniusSq M • (normalizedCoefficient M a b * star (normalizedCoefficient M c d)) =
    M a b * star (M c d)
  simp only [normalizedCoefficient, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv,
    Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, RCLike.real_smul_eq_coe_mul]
  let t := (frobeniusNorm M : ℂ)⁻¹
  change (frobeniusSq M : ℂ) * (t * M a b * (t * star (M c d))) = M a b * star (M c d)
  calc
    _ = ((frobeniusSq M : ℂ) * t ^ 2) * (M a b * star (M c d)) := by ring
    _ = _ := by rw [show (frobeniusSq M : ℂ) * t ^ 2 = 1 from hc, one_mul]

omit [DecidableEq A] [Fintype A] [Fintype B] in
private theorem sum_nonzero {J D : Type*} [Fintype J] [AddCommMonoid D]
    (F : J → Matrix A B ℂ) (f : Matrix A B ℂ → D) (hz : f 0 = 0)
    [DecidablePred fun j => F j ≠ 0] :
    ∑ j : {j // F j ≠ 0}, f (F j) = ∑ j, f (F j) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => F j ≠ 0) (fun j => f (F j))]
  exact (add_zero _).symm.trans (congrArg (_ + ·) (Finset.sum_eq_zero
    (fun j _ => by rw [not_ne_iff.mp j.property, hz])).symm)

theorem achievable_nonempty (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (achievable ρ).Nonempty := by
  classical
  let X := hp.sqrt
  have hx : X * Xᴴ = ρ := by
    dsimp [X]
    rw [hp.posSemidef_sqrt.isHermitian.eq, hp.sqrt_mul_self]
  let F : A × B → Matrix A B ℂ := fun i a b => X (a,b) i
  let J := {i // F i ≠ 0}
  let p : J → ℝ := fun i => frobeniusSq (F i)
  let N : J → Matrix A B ℂ := fun i => normalizedCoefficient (F i)
  suffices h : IsEnsemble ρ p N from ⟨_, mem_achievable h⟩
  refine ⟨fun i => frobeniusSq_nonneg _, ?_, ?_, ?_⟩
  · have h : frobeniusSq X = 1 := by
      have he := trace_gram X
      rw [hx, ht] at he
      exact_mod_cast he.symm
    change ∑ i : {i // F i ≠ 0}, frobeniusSq (F i) = 1
    rw [sum_nonzero F frobeniusSq ((frobeniusSq_eq_zero_iff _).mpr rfl), ← h]
    unfold frobeniusSq
    rw [Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  · intro i
    have he := normalizedCoefficient_frobeniusNorm (F i) i.property
    exact (Real.sq_sqrt (frobeniusSq_nonneg (N i))).symm.trans
      ((congrArg (fun x : ℝ => x^2) he).trans (one_pow _))
  · calc
      _ = ∑ i : {i // F i ≠ 0}, ketBra (F i) (F i) :=
        Finset.sum_congr rfl fun i _ => restore (F i) i.property
      _ = ∑ i, ketBra (F i) (F i) :=
        sum_nonzero F (fun M => ketBra M M) (by ext; simp [ketBra, coefficientVector, vecMulVec])
      _ = X * Xᴴ := by
        ext ⟨a,b⟩ ⟨c,d⟩
        rw [Matrix.sum_apply]
        rfl
      _ = ρ := hx


theorem achievable_nonneg {s : ℝ} (hs : s ∈ achievable ρ) : 0 ≤ s := by
  obtain ⟨m,p,F,h,rfl⟩ := hs
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (pureEntropy_nonneg (h.unit i))

theorem achievable_bddBelow (ρ : Matrix (A × B) (A × B) ℂ) :
    BddBelow (achievable ρ) := ⟨0, fun _ hs => achievable_nonneg hs⟩

theorem EF_nonneg (hp : ρ.PosSemidef) (ht : ρ.trace = 1) : 0 ≤ EF ρ :=
  le_csInf (achievable_nonempty hp ht) (fun _ hs => achievable_nonneg hs)

theorem EF_le_average {p : ι → ℝ} {F : ι → Matrix A B ℂ} (h : IsEnsemble ρ p F) :
    EF ρ ≤ ∑ i, p i * pureEntropy (F i) :=
  csInf_le (achievable_bddBelow ρ) (mem_achievable h)

theorem le_EF (hp : ρ.PosSemidef) (ht : ρ.trace = 1) {b : ℝ}
    (h : ∀ (m : ℕ) (p : Fin m → ℝ) (F : Fin m → Matrix A B ℂ),
      IsEnsemble ρ p F → b ≤ ∑ i, p i * pureEntropy (F i)) :
    b ≤ EF ρ := by
  apply le_csInf (achievable_nonempty hp ht)
  rintro _ ⟨m,p,F,he,rfl⟩
  exact h m p F he

end
end EntanglementOfFormation

#print axioms EntanglementOfFormation.pureEntropy_eq
#print axioms EntanglementOfFormation.mem_achievable
#print axioms EntanglementOfFormation.achievable_nonempty
#print axioms EntanglementOfFormation.achievable_bddBelow
#print axioms EntanglementOfFormation.EF_nonneg
#print axioms EntanglementOfFormation.EF_le_average
#print axioms EntanglementOfFormation.le_EF
