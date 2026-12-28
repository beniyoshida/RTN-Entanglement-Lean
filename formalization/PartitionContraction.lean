import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The submodular-rank step in unequal-block partition contraction

The continuation draft uses finite partition rank `r(P) = M - #P`.
This module proves the universal lattice deduction from monotone submodular
rank, then constructs the actual finite-partition rank using the subspace of
functions constant on each Setoid class. A linear equivalence with quotient
functions proves its dimension equals the actual number of blocks. Dimension
modularity proves rank submodularity, so the final finite-partition theorem has
no assumed rank or contraction inequality. The permutation-to-partition metric
comparison and graph max-flow application remain separate results.
-/

namespace ReflectedEntropy.PartitionContraction

/-- The ordinary lattice rank submodularity inequality. -/
def RankSubmodular {L : Type*} [Lattice L] (rank : L → ℝ) : Prop :=
  ∀ p q, rank (p ⊔ q) + rank (p ⊓ q) ≤ rank p + rank q

section Lattice

variable {L : Type*} [Lattice L]

/-- Joining a fixed block partition adds this many units of rank. In the
partition application this is #P - #(P join X). -/
def contractionDefect (rank : L → ℝ) (x p : L) : ℝ := rank (p ⊔ x) - rank p

/-- Join-path distance associated to a monotone submodular rank. -/
def rankDistance (rank : L → ℝ) (p q : L) : ℝ :=
  2 * rank (p ⊔ q) - rank p - rank q

theorem contractionDefect_nonneg (rank : L → ℝ) (hmono : Monotone rank) (x p : L) :
    0 ≤ contractionDefect rank x p := by
  exact sub_nonneg.mpr (hmono le_sup_left)

theorem rankDistance_nonneg (rank : L → ℝ) (hmono : Monotone rank) (p q : L) :
    0 ≤ rankDistance rank p q := by
  have hp : rank p ≤ rank (p ⊔ q) := hmono le_sup_left
  have hq : rank q ≤ rank (p ⊔ q) := hmono le_sup_right
  unfold rankDistance
  linarith

/-- The precise semimodular step: the increment caused by joining X decreases
as the starting partition is coarsened. -/
theorem contractionDefect_antitone (rank : L → ℝ)
    (hmono : Monotone rank) (hsub : RankSubmodular rank) (x : L) :
    Antitone (contractionDefect rank x) := by
  intro p q hpq
  have hmeet : rank p ≤ rank ((p ⊔ x) ⊓ q) :=
    hmono (le_inf le_sup_left hpq)
  have hs := hsub (p ⊔ x) q
  have hjoin : (p ⊔ x) ⊔ q = q ⊔ x := by
    calc
      _ = (p ⊔ q) ⊔ x := by ac_rfl
      _ = _ := by rw [sup_eq_right.mpr hpq]
  rw [hjoin] at hs
  unfold contractionDefect
  linarith

/-- Each of the two directed rank distances decreases on coarsening by X. -/
theorem directed_rank_distance_contracts (rank : L → ℝ)
    (hmono : Monotone rank) (hsub : RankSubmodular rank) (x p q : L) :
    rank (((p ⊔ x) ⊔ (q ⊔ x))) - rank (p ⊔ x) ≤
      rank (p ⊔ q) - rank p := by
  have H := contractionDefect_antitone rank hmono hsub x
    (show p ≤ p ⊔ q from le_sup_left)
  have hjoin : (p ⊔ x) ⊔ (q ⊔ x) = (p ⊔ q) ⊔ x := by
    calc
      _ = (p ⊔ q) ⊔ (x ⊔ x) := by ac_rfl
      _ = _ := by rw [sup_idem]
  rw [hjoin]
  unfold contractionDefect at H
  linarith

/-- The exact difference of the two directed nonnegative excesses is the
difference between the two block-contraction defects. -/
theorem directed_excess_difference (rank : L → ℝ) (x p q : L) :
    ((rank (p ⊔ q) - rank p) -
      (rank ((p ⊔ x) ⊔ (q ⊔ x)) - rank (p ⊔ x))) -
    ((rank (p ⊔ q) - rank q) -
      (rank ((p ⊔ x) ⊔ (q ⊔ x)) - rank (q ⊔ x))) =
      contractionDefect rank x p - contractionDefect rank x q := by
  unfold contractionDefect
  ring

/-- Nonnegative directed excesses yield the full absolute-defect contraction
inequality used in `latticeexcess`, rather than only a 1-Lipschitz bound. -/
theorem rank_distance_contraction_with_defect (rank : L → ℝ)
    (hmono : Monotone rank) (hsub : RankSubmodular rank) (x p q : L) :
    rankDistance rank (p ⊔ x) (q ⊔ x) +
      |contractionDefect rank x p - contractionDefect rank x q| ≤
        rankDistance rank p q := by
  have hp := directed_rank_distance_contracts rank hmono hsub x p q
  have hq := directed_rank_distance_contracts rank hmono hsub x q p
  rw [sup_comm q p, sup_comm (q ⊔ x) (p ⊔ x)] at hq
  have habs : |contractionDefect rank x p - contractionDefect rank x q| ≤
      rankDistance rank p q - rankDistance rank (p ⊔ x) (q ⊔ x) := by
    apply abs_le.mpr
    unfold rankDistance contractionDefect at *
    constructor <;> linarith
  linarith

/-- Dropping the nonnegative defect term gives ordinary rank contraction. -/
theorem rank_distance_contraction (rank : L → ℝ)
    (hmono : Monotone rank) (hsub : RankSubmodular rank) (x p q : L) :
    rankDistance rank (p ⊔ x) (q ⊔ x) ≤ rankDistance rank p q := by
  have H := rank_distance_contraction_with_defect rank hmono hsub x p q
  have ha := abs_nonneg (contractionDefect rank x p - contractionDefect rank x q)
  linarith

end Lattice

section FiniteSets

variable {α : Type*}

/-- A concrete monotone rank instance, checked from actual finite set counts. -/
theorem finset_card_rank_monotone : Monotone (fun s : Finset α => (s.card : ℝ)) := by
  intro s t hst
  change (s.card : ℝ) ≤ (t.card : ℝ)
  exact_mod_cast Finset.card_le_card hst

variable [DecidableEq α]

/-- Finite-set cardinality satisfies rank submodularity (in fact equality). -/
theorem finset_card_rank_submodular : RankSubmodular (fun s : Finset α => (s.card : ℝ)) := by
  intro s t
  have H := Finset.card_union_add_card_inter s t
  change ((s ∪ t).card : ℝ) + ((s ∩ t).card : ℝ) ≤ (s.card : ℝ) + (t.card : ℝ)
  exact le_of_eq (by exact_mod_cast H)

/-- Actual finite sets instantiate the universal structural theorem. This
does not identify finite-set union with general partition join. -/
theorem finset_card_distance_contraction (x p q : Finset α) :
    rankDistance (fun s : Finset α => (s.card : ℝ)) (p ∪ x) (q ∪ x) +
      |contractionDefect (fun s : Finset α => (s.card : ℝ)) x p -
        contractionDefect (fun s : Finset α => (s.card : ℝ)) x q| ≤
      rankDistance (fun s : Finset α => (s.card : ℝ)) p q :=
  rank_distance_contraction_with_defect _ finset_card_rank_monotone finset_card_rank_submodular x p q

end FiniteSets

section FinitePartitions

variable {α : Type*}

/-- Functions constant on equivalence classes represent the blocks linearly. -/
def classFunctions (p : Setoid α) : Submodule ℝ (α → ℝ) where
  carrier := {f | ∀ a b, p a b → f a = f b}
  zero_mem' := by
    change ∀ a b, p a b → (0 : α → ℝ) a = (0 : α → ℝ) b
    intro a b hab
    rfl
  add_mem' := by
    intro f g hf hg a b hab
    change f a + g a = f b + g b
    rw [hf a b hab, hg a b hab]
  smul_mem' := by
    intro c f hf a b hab
    change c * f a = c * f b
    rw [hf a b hab]

theorem classFunctions_antitone : Antitone (classFunctions (α := α)) := by
  intro p q hpq f hf a b hab
  exact hf a b (hpq hab)

theorem classFunctions_sup (p q : Setoid α) :
    classFunctions (p ⊔ q) = classFunctions p ⊓ classFunctions q := by
  apply le_antisymm
  · exact le_inf (classFunctions_antitone le_sup_left) (classFunctions_antitone le_sup_right)
  · intro f hf
    have hker : p ⊔ q ≤ Setoid.ker f := sup_le hf.1 hf.2
    exact hker

theorem classFunctions_sup_le_inf (p q : Setoid α) :
    classFunctions p ⊔ classFunctions q ≤ classFunctions (p ⊓ q) :=
  sup_le (classFunctions_antitone inf_le_left) (classFunctions_antitone inf_le_right)

variable [Fintype α]

/-- The number of blocks represented as the dimension of class-constant
functions. The quotient-cardinality identity is proved below. -/
noncomputable def partitionBlockCount (p : Setoid α) : ℕ :=
  Module.finrank ℝ (classFunctions p)

/-- Class-constant functions are exactly functions on the quotient blocks. -/
noncomputable def classFunctionsEquivQuotient (p : Setoid α) :
    classFunctions p ≃ₗ[ℝ] (Quotient p → ℝ) where
  toFun f := Quotient.lift f.val f.property
  invFun g := ⟨fun a => g (Quotient.mk p a), fun a b hab => congrArg g (Quotient.sound hab)⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    rfl
  right_inv g := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  map_add' f g := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  map_smul' c f := by
    funext q
    induction q using Quotient.inductionOn
    rfl

/-- The linear block count equals the actual finite number of equivalence
classes; no abstract rank or block-count assumption remains. -/
theorem partitionBlockCount_eq_card (p : Setoid α) :
    partitionBlockCount p = Nat.card (Quotient p) := by
  letI : Fintype (Quotient p) := Fintype.ofFinite _
  calc
    partitionBlockCount p = Module.finrank ℝ (Quotient p → ℝ) :=
      (classFunctionsEquivQuotient p).finrank_eq
    _ = Fintype.card (Quotient p) := Module.finrank_pi ℝ
    _ = Nat.card (Quotient p) := Nat.card_eq_fintype_card.symm

theorem partitionBlockCount_antitone : Antitone (partitionBlockCount (α := α)) := by
  intro p q hpq
  exact Submodule.finrank_mono (classFunctions_antitone hpq)

theorem partitionBlockCount_supermodular (p q : Setoid α) :
    partitionBlockCount p + partitionBlockCount q ≤
      partitionBlockCount (p ⊔ q) + partitionBlockCount (p ⊓ q) := by
  have H := Submodule.finrank_sup_add_finrank_inf_eq (classFunctions p) (classFunctions q)
  have H' := Submodule.finrank_mono (classFunctions_sup_le_inf p q)
  unfold partitionBlockCount
  rw [classFunctions_sup]
  omega

noncomputable def partitionRank (p : Setoid α) : ℝ :=
  (Fintype.card α : ℝ) - (partitionBlockCount p : ℝ)

theorem partitionRank_monotone : Monotone (partitionRank (α := α)) := by
  intro p q hpq
  have H : (partitionBlockCount q : ℝ) ≤ (partitionBlockCount p : ℝ) := by
    exact_mod_cast partitionBlockCount_antitone hpq
  unfold partitionRank
  linarith

theorem partitionRank_submodular : RankSubmodular (partitionRank (α := α)) := by
  intro p q
  have H : (partitionBlockCount p : ℝ) + (partitionBlockCount q : ℝ) ≤
      (partitionBlockCount (p ⊔ q) : ℝ) + (partitionBlockCount (p ⊓ q) : ℝ) := by
    exact_mod_cast partitionBlockCount_supermodular p q
  unfold partitionRank
  linarith

/-- Genuine finite Setoid partitions satisfy the refined metric contraction.
The count is the dimension of class-constant functions. -/
theorem finite_partition_distance_contraction (x p q : Setoid α) :
    rankDistance partitionRank (p ⊔ x) (q ⊔ x) +
      |contractionDefect partitionRank x p - contractionDefect partitionRank x q| ≤
        rankDistance partitionRank p q :=
  rank_distance_contraction_with_defect _ partitionRank_monotone partitionRank_submodular x p q

noncomputable def partitionDistance (p q : Setoid α) : ℝ :=
  (Nat.card (Quotient p) : ℝ) + (Nat.card (Quotient q) : ℝ) -
    2 * (Nat.card (Quotient (p ⊔ q)) : ℝ)

noncomputable def partitionDefect (x p : Setoid α) : ℝ :=
  (Nat.card (Quotient p) : ℝ) - (Nat.card (Quotient (p ⊔ x)) : ℝ)

theorem rankDistance_eq_partitionDistance (p q : Setoid α) :
    rankDistance partitionRank p q = partitionDistance p q := by
  simp only [rankDistance, partitionRank, partitionDistance, partitionBlockCount_eq_card]
  ring

theorem contractionDefect_eq_partitionDefect (x p : Setoid α) :
    contractionDefect partitionRank x p = partitionDefect x p := by
  simp only [contractionDefect, partitionRank, partitionDefect, partitionBlockCount_eq_card]
  ring

/-- The full universal finite-partition inequality of the continuation draft,
expressed using actual quotient class cardinalities and actual Setoid joins. -/
theorem partition_distance_contraction_with_defect (x p q : Setoid α) :
    partitionDistance (p ⊔ x) (q ⊔ x) +
      |partitionDefect x p - partitionDefect x q| ≤ partitionDistance p q := by
  simpa only [rankDistance_eq_partitionDistance, contractionDefect_eq_partitionDefect] using
    finite_partition_distance_contraction x p q

end FinitePartitions
end ReflectedEntropy.PartitionContraction

#print axioms ReflectedEntropy.PartitionContraction.contractionDefect_nonneg
#print axioms ReflectedEntropy.PartitionContraction.rankDistance_nonneg
#print axioms ReflectedEntropy.PartitionContraction.contractionDefect_antitone
#print axioms ReflectedEntropy.PartitionContraction.directed_rank_distance_contracts
#print axioms ReflectedEntropy.PartitionContraction.directed_excess_difference
#print axioms ReflectedEntropy.PartitionContraction.rank_distance_contraction_with_defect
#print axioms ReflectedEntropy.PartitionContraction.rank_distance_contraction
#print axioms ReflectedEntropy.PartitionContraction.finset_card_rank_monotone
#print axioms ReflectedEntropy.PartitionContraction.finset_card_rank_submodular
#print axioms ReflectedEntropy.PartitionContraction.finset_card_distance_contraction
#print axioms ReflectedEntropy.PartitionContraction.classFunctions_antitone
#print axioms ReflectedEntropy.PartitionContraction.classFunctions_sup
#print axioms ReflectedEntropy.PartitionContraction.classFunctions_sup_le_inf
#print axioms ReflectedEntropy.PartitionContraction.partitionBlockCount_eq_card
#print axioms ReflectedEntropy.PartitionContraction.partitionBlockCount_antitone
#print axioms ReflectedEntropy.PartitionContraction.partitionBlockCount_supermodular
#print axioms ReflectedEntropy.PartitionContraction.partitionRank_monotone
#print axioms ReflectedEntropy.PartitionContraction.partitionRank_submodular
#print axioms ReflectedEntropy.PartitionContraction.finite_partition_distance_contraction
#print axioms ReflectedEntropy.PartitionContraction.rankDistance_eq_partitionDistance
#print axioms ReflectedEntropy.PartitionContraction.contractionDefect_eq_partitionDefect
#print axioms ReflectedEntropy.PartitionContraction.partition_distance_contraction_with_defect
