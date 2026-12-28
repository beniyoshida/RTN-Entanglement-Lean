import EPUpperBound

/-! Entanglement of purification in nats. Ancillary dimensions range over
all natural numbers. The optimization is over real values, independent of
the universes used to represent the physical and purifying spaces. -/
namespace EntanglementOfPurification
noncomputable section
open Matrix ReflectedEntropy ReflectedState EntropyContinuity Schmidt
open scoped Classical ComplexOrder
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

section Reindex
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Trace of the entropy function is unchanged by a bijective change of basis labels. -/
theorem entropy_reindex (e : Y ≃ X) (D : Matrix X X ℂ) (h : D.IsHermitian) :
    vonNeumannEntropy (D.submatrix e e) = vonNeumannEntropy D := by
  let φ := CutGramReindex.squareEquiv e.symm
  have hc : Continuous φ := by
    change Continuous (fun T : Matrix X X ℂ => T.submatrix e e)
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (e j)).comp (continuous_apply (e i))
  have hs : IsSelfAdjoint D := h
  have hf := StarAlgHomClass.map_cfc (S := ℂ) φ (fun x : ℝ => x * Real.log x) D
    ((Matrix.finite_real_spectrum (A := D)).continuousOn _) hc hs (hs.map φ)
  unfold vonNeumannEntropy
  change -(trace (cfc (fun x : ℝ => x * Real.log x) (φ D))).re = _
  rw [← hf]
  exact congrArg (fun z : ℂ => -z.re)
    (NetworkReplicaPhysicalCorrelation.trace_submatrix_equiv _ e)

private theorem entropy_instance (d d' : DecidableEq X) (D : Matrix X X ℂ) :
    @vonNeumannEntropy X _ d D = @vonNeumannEntropy X _ d' D := by
  cases Subsingleton.elim d d'
  rfl
end Reindex

universe u v z
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} {b : ℝ}

/-- All entropies of exact normalized finite purifications of ρ. -/
def achievable (ρ : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {s | ∃ (m n : ℕ) (M : Matrix (A × B) (Fin m × Fin n) ℂ),
    frobeniusSq M = 1 ∧ M * Mᴴ = ρ ∧ vonNeumannEntropy (aaMarginal M) = s}

/-- Real infimum on the achievable set. The density hypotheses below
ensure this set is nonempty and bounded below. -/
def EP (ρ : Matrix (A × B) (A × B) ℂ) : ℝ := sInf (achievable ρ)

section Transport
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (M : Matrix (A × B) (I × J) ℂ) (e : K ≃ I) (f : L ≃ J)

/-- Only the ancillary labels change, in their original order. -/
def relabel := M.submatrix id (e.prodCongr f)

theorem relabel_gram : relabel M e f * (relabel M e f)ᴴ = M * Mᴴ := by
  rw [relabel, conjTranspose_submatrix, submatrix_mul_equiv]
  rfl

theorem relabel_sq : frobeniusSq (relabel M e f) = frobeniusSq M := by
  apply Complex.ofReal_injective
  rw [← trace_gram, ← trace_gram, relabel_gram]

theorem relabel_aa :
    aaMarginal (relabel M e f) =
      (aaMarginal M).submatrix ((Equiv.refl A).prodCongr e) ((Equiv.refl A).prodCongr e) := by
  have h : cutMatrix (relabel M e f) = (cutMatrix M).submatrix
      ((Equiv.refl A).prodCongr e) ((Equiv.refl B).prodCongr f) := rfl
  rw [aaMarginal, h, conjTranspose_submatrix, submatrix_mul_equiv]
  rfl

theorem relabel_entropy [DecidableEq A] [DecidableEq I] [DecidableEq K] :
    vonNeumannEntropy (aaMarginal (relabel M e f)) = vonNeumannEntropy (aaMarginal M) := by
  rw [relabel_aa]
  exact entropy_reindex _ _ (posSemidef_self_mul_conjTranspose (cutMatrix M)).isHermitian

theorem transport_fin [DecidableEq A] [DecidableEq I] :
    let T := relabel M (Fintype.equivFin I).symm (Fintype.equivFin J).symm
    frobeniusSq T = frobeniusSq M ∧ T * Tᴴ = M * Mᴴ ∧
    vonNeumannEntropy (aaMarginal T) = vonNeumannEntropy (aaMarginal M) :=
  ⟨relabel_sq _ _ _, relabel_gram _ _ _, relabel_entropy _ _ _⟩

theorem mem_achievable [DecidableEq A] [DecidableEq I]
    (hn : frobeniusSq M = 1) (he : M * Mᴴ = ρ) :
    vonNeumannEntropy (aaMarginal M) ∈ achievable ρ := by
  let T := relabel M (Fintype.equivFin I).symm (Fintype.equivFin J).symm
  have h := transport_fin M
  refine ⟨Fintype.card I, Fintype.card J, T, h.1.trans hn, h.2.1.trans he, ?_⟩
  exact (entropy_instance _ _ (aaMarginal T)).trans h.2.2

end Transport

theorem achievable_nonempty (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (achievable ρ).Nonempty := by
  obtain ⟨M,hn,he⟩ := Lower.purification_exists hp ht
  exact ⟨_, mem_achievable M hn he⟩

theorem achievable_nonneg {s : ℝ} (hs : s ∈ achievable ρ) : 0 ≤ s := by
  obtain ⟨m,n,M,hn,_,rfl⟩ := hs
  have h := entropy_tail hn 0
  rw [Nat.cast_zero, zero_add, Real.log_one, mul_zero] at h
  exact h

theorem achievable_bddBelow (ρ : Matrix (A × B) (A × B) ℂ) :
    BddBelow (achievable ρ) := ⟨0, fun _ hs => achievable_nonneg hs⟩

theorem EP_nonneg (hp : ρ.PosSemidef) (ht : ρ.trace = 1) : 0 ≤ EP ρ :=
  le_csInf (achievable_nonempty hp ht) (fun _ hs => achievable_nonneg hs)

/-- No minimizing purification is needed. -/
theorem le_EP (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (h : ∀ (m n : ℕ) (M : Matrix (A × B) (Fin m × Fin n) ℂ),
      frobeniusSq M = 1 → M * Mᴴ = ρ → b ≤ vonNeumannEntropy (aaMarginal M)) :
    b ≤ EP ρ := by
  apply le_csInf (achievable_nonempty hp ht)
  rintro _ ⟨m,n,M,hn,he,rfl⟩
  exact h m n M hn he

theorem EP_le_entropy {I J : Type*} [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I]
    (M : Matrix (A × B) (I × J) ℂ) (hn : frobeniusSq M = 1) (he : M * Mᴴ = ρ) :
    EP ρ ≤ vonNeumannEntropy (aaMarginal M) :=
  csInf_le (achievable_bddBelow ρ) (mem_achievable M hn he)

theorem EP_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I]
    (M : Matrix (A × B) (I × J) ℂ) (hn : frobeniusSq M = 1) (he : M * Mᴴ = ρ)
    (hs : vonNeumannEntropy (aaMarginal M) ≤ b) : EP ρ ≤ b :=
  (EP_le_entropy M hn he).trans hs

/-- The universal lower certificate can live in any two ancillary universes.
Lift the finite ordinals to those universes and transport the entropy back. -/
theorem certifies_le_EP.{i,j} (h : Lower.certifies.{u,v,i,j} ρ b) : b ≤ EP ρ := by
  apply le_EP h.1 h.2.1
  intro m n M hn he
  let e : ULift.{i} (Fin m) ≃ Fin m := Equiv.ulift
  let f : ULift.{j} (Fin n) ≃ Fin n := Equiv.ulift
  have hb := h.2.2.2 _ _ (relabel M e f) ((relabel_sq M e f).trans hn)
    ((relabel_gram M e f).trans he)
  exact hb.trans_eq ((entropy_instance _ _ (aaMarginal (relabel M e f))).trans
    (relabel_entropy M e f))

theorem attainable_EP_le [DecidableEq A] (h : Upper.attainable.{z} ρ b) : EP ρ ≤ b := by
  obtain ⟨_,_,I,J,fI,fJ,dI,M,hn,he,hs⟩ := h
  exact EP_le M hn he hs

end
end EntanglementOfPurification

