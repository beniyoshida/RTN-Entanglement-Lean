import BlockSurvivalEnergy
import TensorContractions
import RealIndexEnvelope

/-! # Summing the actual unequal-block replica diagrams

Survivors are finite permutation assignments with the concrete boundary and
block-centering conditions. The proved graph energy bound gives a termwise
estimate. Counting all assignments gives an explicit factorial prefactor.
The physical factor `r^(M-ell)`, with `r=chi^C0`, cancels `M` exactly.
-/

namespace ReflectedEntropy.UnequalReplicaMoment
noncomputable section
open Equiv UnequalBoundary UnequalNetworkEnergy BlockSurvivalEnergy BoundaryPermutations
open FlowExistence QuotientCut TensorContractions PermutationLength
open scoped BigOperators

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Only actual cut geometry, with no assumed energy or moment estimate. -/
structure CutGeometry (ends : E → V × V) (weight : E → ℝ)
    (A B C W U D : Finset V) : Prop where
  weight_nonneg : ∀ e, 0 ≤ weight e
  AB_disjoint : Disjoint A B
  ABC_disjoint : Disjoint (A ∪ B) C
  A_nonempty : A.Nonempty
  B_nonempty : B.Nonempty
  C_nonempty : C.Nonempty
  A_subset_U : A ⊆ U
  B_subset_U : B ⊆ U
  U_subset_W : U ⊆ W
  C_disjoint_W : Disjoint C W
  minimum_W : ∀ Z : Finset V, A ∪ B ⊆ Z → Disjoint C Z →
    cutCapacity ends weight W ≤ cutCapacity ends weight Z
  A_subset_D : A ⊆ D
  B_disjoint_D : Disjoint B D
  minimum_D : ∀ Z : Finset V, A ⊆ Z → Disjoint B Z →
    cutCapacity ends (internalCapacity ends weight U) D ≤
      cutCapacity ends (internalCapacity ends weight U) Z

/-- The direct permutation restrictions from boundary sewing and whole-block Wick centering. -/
structure Survives {ell : ℕ} (k : Replica ell → ℕ) (A B C W U : Finset V)
    (label : V → Perm (Label k)) : Prop where
  boundary_A : ∀ v ∈ A, label v = sewn k (gA ell)
  boundary_B : ∀ v ∈ B, label v = sewn k (gB ell)
  boundary_C : ∀ v ∈ C, label v = 1
  active : ∀ v ∈ U, v ∉ A → v ∉ B → ∀ d,
    ¬ ∀ j : Fin (k d + 1), (label v ⟨d, j⟩).1 = d
  inactive : ∀ v ∈ W, v ∉ U → ∀ x, (label v x).1 = x.1

def survivors {ell : ℕ} (k : Replica ell → ℕ) (A B C W U : Finset V) :
    Finset (V → Perm (Label k)) := by
  classical
  exact Finset.univ.filter (Survives k A B C W U)

def totalLabels {ell : ℕ} (k : Replica ell → ℕ) : ℕ := ∑ d, (k d + 1)

def boundaryNormalization (χ C0 : ℝ) (M ell : ℕ) : ℝ :=
  χ ^ (((M : ℝ) - ell) * C0)

omit [Fintype E] [DecidableEq E] in
theorem survivors_card_le {ell : ℕ} (k : Replica ell → ℕ) (A B C W U : Finset V) :
    (survivors k A B C W U).card ≤ (totalLabels k).factorial ^ Fintype.card V := by
  classical
  have h := Finset.card_le_card (Finset.filter_subset (Survives k A B C W U)
    (Finset.univ : Finset (V → Perm (Label k))))
  simpa only [survivors, Finset.card_univ, Fintype.card_fun, Fintype.card_perm,
    replica_label_card, totalLabels] using h

theorem survivor_energy {ell : ℕ} (hell : 0 < ell) (k : Replica ell → ℕ)
    (ends : E → V × V) (weight : E → ℝ) (A B C W U D : Finset V)
    (hgeo : CutGeometry ends weight A B C W U D)
    (label : V → Perm (Label k)) (hs : Survives k A B C W U label) :
    ((totalLabels k : ℝ) - 2 * ell) * cutCapacity ends weight W +
      ell * cutCapacity ends weight U + 2 * ((ell : ℝ) - 1) *
        cutCapacity ends (internalCapacity ends weight U) D ≤ graphEnergy ends weight label := by
  classical
  obtain ⟨a, ha⟩ := hgeo.A_nonempty
  obtain ⟨b, hb⟩ := hgeo.B_nonempty
  obtain ⟨c, hc⟩ := hgeo.C_nonempty
  have h := network_energy_of_block_survival hell k ends weight hgeo.weight_nonneg label
    A B C W U D hgeo.AB_disjoint hgeo.ABC_disjoint ha hb hc hgeo.A_subset_U hgeo.B_subset_U
    hgeo.U_subset_W hgeo.C_disjoint_W hgeo.minimum_W hs.boundary_A hs.boundary_B hs.boundary_C
    hs.active hs.inactive hgeo.A_subset_D hgeo.B_disjoint_D hgeo.minimum_D
  convert h using 1
  unfold graphEnergy
  apply Finset.sum_congr rfl
  intro e _
  apply congrArg (fun n : ℕ => weight e * (n : ℝ))
  trans @cayleyDistance (Label k) _ (Classical.decEq _) (label (ends e).1) (label (ends e).2)
  · exact @cayleyDistance_symm (Label k) _ (Classical.decEq _) _ _
  · exact congrArg (fun d : DecidableEq (Label k) =>
      @cayleyDistance (Label k) _ d (label (ends e).1) (label (ends e).2)) (Subsingleton.elim _ _)

theorem normalized_term_le {ell : ℕ} (hell : 0 < ell) (k : Replica ell → ℕ)
    (ends : E → V × V) (weight dim : E → ℝ) (A B C W U D : Finset V)
    (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, dim e = χ ^ weight e)
    (label : V → Perm (Label k)) (hs : Survives k A B C W U label) :
    boundaryNormalization χ (cutCapacity ends weight W) (totalLabels k) ell *
        normalizedEdgeDiagram ends dim label ≤
      χ ^ (-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
        (cutCapacity ends (internalCapacity ends weight U) D)) := by
  have hχpos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ
  rw [normalizedEdgeDiagram_eq_energy ends weight dim χ hχpos hdim, boundaryNormalization,
    ← Real.rpow_add hχpos]
  apply Real.rpow_le_rpow_of_exponent_le hχ
  have h := survivor_energy hell k ends weight A B C W U D hgeo label hs
  unfold replicaCost
  nlinarith

theorem normalized_survivor_sum_le {ell : ℕ} (hell : 0 < ell) (k : Replica ell → ℕ)
    (ends : E → V × V) (weight dim : E → ℝ) (A B C W U D : Finset V)
    (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, dim e = χ ^ weight e) :
    boundaryNormalization χ (cutCapacity ends weight W) (totalLabels k) ell *
        (∑ label ∈ survivors k A B C W U, normalizedEdgeDiagram ends dim label) ≤
      ((totalLabels k).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-replicaCost ell (cutCapacity ends weight U - cutCapacity ends weight W)
          (cutCapacity ends (internalCapacity ends weight U) D)) := by
  classical
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun label hlabel => normalized_term_le hell k ends weight dim
    A B C W U D hgeo χ hχ hdim label (Finset.mem_filter.mp hlabel).2)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
  exact_mod_cast survivors_card_le k A B C W U

#print axioms survivors_card_le
#print axioms survivor_energy
#print axioms normalized_term_le
#print axioms normalized_survivor_sum_le

end
end ReflectedEntropy.UnequalReplicaMoment
