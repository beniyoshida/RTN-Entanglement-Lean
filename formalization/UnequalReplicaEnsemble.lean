import UnequalReplicaMoment
import CenteredNetworkBlockReplica

/-! # Actual Gaussian ensemble upper bound for unequal block replicas

The observable is the explicit whole-block averaged/centered graph contraction.
Canonical vertex masks and actual sewn twists derive its surviving assignment
conditions from Wick integration. Summing the proved diagram estimate yields
the stated dimension-independent factorial constant.
-/

namespace ReflectedEntropy.UnequalReplicaEnsemble
noncomputable section
open MeasureTheory Equiv UnequalBoundary UnequalNetworkEnergy UnequalReplicaMoment
open BoundaryPermutations TensorContractions TensorNetworkWick CenteredNetworkBlocks
open CenteredNetworkBlockReplica FlowExistence QuotientCut
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

variable {V E : Type*} [Fintype V] [Fintype E]

def bulkMask (A B C : Finset V) (v : V) : Bool := if v ∈ (A ∪ B) ∪ C then false else true

def centerMask (U : Finset V) (v : V) : Bool := if v ∈ U then true else false

def averageMask (W U : Finset V) (v : V) : Bool := if v ∈ W ∧ v ∉ U then true else false

def sewnTwist {ell : ℕ} (k : Replica ell → ℕ) (A B : Finset V) (v : V) : Perm (Label k) :=
  if v ∈ A then sewn k (gA ell) else if v ∈ B then sewn k (gB ell) else 1

omit [Fintype V] in
theorem allowed_implies_survives {ell : ℕ} (k : Replica ell → ℕ)
    (ends : E → V × V) (weight : E → ℝ) (A B C W U D : Finset V)
    (hgeo : CutGeometry ends weight A B C W U D)
    (label : V → Perm (Label k))
    (hl : ∀ v, allowed (bulkMask A B C) (centerMask U) (averageMask W U) Sigma.fst
      (sewnTwist k A B) v (label v)) : Survives k A B C W U label := by
  constructor
  · intro v hv
    have ht : v ∈ (A ∪ B) ∪ C := Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    simpa only [allowed, bulkMask, if_pos ht, sewnTwist, if_pos hv] using hl v
  · intro v hv
    have hn : v ∉ A := fun ha => Finset.disjoint_left.mp hgeo.AB_disjoint ha hv
    have ht : v ∈ (A ∪ B) ∪ C := Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    simpa only [allowed, bulkMask, if_pos ht, sewnTwist, if_neg hn, if_pos hv] using hl v
  · intro v hv
    have hnAB : v ∉ A ∪ B := fun hab => Finset.disjoint_left.mp hgeo.ABC_disjoint hab hv
    have hnA : v ∉ A := fun ha => hnAB (Finset.mem_union_left _ ha)
    have hnB : v ∉ B := fun hb => hnAB (Finset.mem_union_right _ hb)
    have ht : v ∈ (A ∪ B) ∪ C := Finset.mem_union_right _ hv
    simpa only [allowed, bulkMask, if_pos ht, sewnTwist, if_neg hnA, if_neg hnB] using hl v
  · intro v hv hvA hvB d hd
    have hvC : v ∉ C := fun hc => Finset.disjoint_left.mp hgeo.C_disjoint_W hc (hgeo.U_subset_W hv)
    have ht : v ∉ (A ∪ B) ∪ C := by simp [hvA, hvB, hvC]
    have h := hl v
    simp only [allowed, bulkMask, if_neg ht, centerMask, if_pos hv, modeAllowed, if_pos rfl] at h
    apply h d
    rw [preservesBlock_iff]
    intro r hr
    rcases r with ⟨e, j⟩
    change e = d at hr
    subst e
    exact hd j
  · intro v hv hu
    have hvA : v ∉ A := fun ha => hu (hgeo.A_subset_U ha)
    have hvB : v ∉ B := fun hb => hu (hgeo.B_subset_U hb)
    have hvC : v ∉ C := fun hc => Finset.disjoint_left.mp hgeo.C_disjoint_W hc hv
    have ht : v ∉ (A ∪ B) ∪ C := by simp [hvA, hvB, hvC]
    simpa only [allowed, bulkMask, if_neg ht, centerMask, if_neg hu, averageMask,
      if_pos (And.intro hv hu), modeAllowed, Bool.false_eq_true, if_false, if_pos rfl] using hl v

abbrev ActualSurvivor {ell : ℕ} (k : Replica ell → ℕ) (A B C W U : Finset V) :=
  Survivor (bulkMask A B C) (centerMask U) (averageMask W U) Sigma.fst (sewnTwist k A B)

omit [Fintype E] in
theorem actual_survivor_card_le {ell : ℕ} (k : Replica ell → ℕ) (A B C W U : Finset V) :
    Fintype.card (ActualSurvivor k A B C W U) ≤ (totalLabels k).factorial ^ Fintype.card V := by
  have h := Fintype.card_subtype_le
    (fun label : V → Perm (Label k) => ∀ v, allowed (bulkMask A B C) (centerMask U)
      (averageMask W U) Sigma.fst (sewnTwist k A B) v (label v))
  simpa only [Fintype.card_fun, Fintype.card_perm, replica_label_card, totalLabels] using h

/-- Finite Wick counting bound; its term hypothesis is discharged below by the
actual cut-energy theorem. -/
theorem normalized_wick_count_bound {α β : Type*} [Fintype α] [Fintype β]
    (ends : E → V × V) (dim : E → ℕ) (active center average : V → Bool)
    (tag : α → β) (τ : V → Perm α) (c bound : ℝ) (hb : 0 ≤ bound)
    (hterm : ∀ label : V → Perm α, (∀ v, allowed active center average tag τ v (label v)) →
      c * normalizedEdgeDiagram ends (fun e => (dim e : ℝ)) label ≤ bound) :
    c * ((∫ x, observable ends dim active center average tag τ x
        ∂tensorEnsemble (LocalIndex ends dim)) / (∏ e, (dim e : ℂ)^Fintype.card α)).re ≤
      ((Fintype.card α).factorial : ℝ)^Fintype.card V * bound := by
  have hw := congrArg (fun z : ℂ => c * z.re)
    (observable_normalized_wick ends dim active center average tag τ)
  simp only [Complex.re_sum, Complex.ofReal_re] at hw
  apply hw.trans_le
  rw [Finset.mul_sum]
  apply (Finset.sum_le_card_nsmul _ _ bound (fun label _ => hterm label.val label.property)).trans
  rw [nsmul_eq_mul, Finset.card_univ]
  apply mul_le_mul_of_nonneg_right ?_ hb
  exact_mod_cast (Fintype.card_subtype_le
    (fun label : V → Perm α => ∀ v, allowed active center average tag τ v (label v))).trans
    (by simp only [Fintype.card_fun, Fintype.card_perm]; exact le_rfl)

/-- The actual normalized Gaussian whole-block replica integral has the required
upper exponent, with an explicit prefactor independent of `chi` and dimensions. -/
theorem actual_ensemble_moment_upper {ell : ℕ} (hell : 0 < ell) (k : Replica ell → ℕ)
    (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ) (A B C W U D : Finset V)
    (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    boundaryNormalization χ (cutCapacity ends weight W) (totalLabels k) ell *
      ((∫ x, observable ends dim (bulkMask A B C) (centerMask U) (averageMask W U)
        Sigma.fst (sewnTwist k A B) x ∂tensorEnsemble (LocalIndex ends dim)) /
          (∏ e, (dim e : ℂ) ^ Fintype.card (Label k))).re ≤
      ((totalLabels k).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  have h := normalized_wick_count_bound ends dim (bulkMask A B C) (centerMask U)
    (averageMask W U) Sigma.fst (sewnTwist k A B)
    (boundaryNormalization χ (cutCapacity ends weight W) (totalLabels k) ell)
    (χ ^ (-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
      (cutCapacity ends (internalCapacity ends weight U) D)))
    (Real.rpow_nonneg (by linarith : 0 ≤ χ) _) (fun label hl =>
      normalized_term_le hell k ends weight (fun e => (dim e : ℝ))
        A B C W U D hgeo χ hχ hdim label
        (allowed_implies_survives k ends weight A B C W U D hgeo label hl))
  simpa only [replica_label_card, totalLabels] using h

#print axioms allowed_implies_survives
#print axioms actual_survivor_card_le
#print axioms normalized_wick_count_bound
#print axioms actual_ensemble_moment_upper

end
end ReflectedEntropy.UnequalReplicaEnsemble
