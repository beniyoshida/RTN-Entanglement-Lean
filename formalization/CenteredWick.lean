import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Finite

/-!
# Finite inclusion-exclusion for centered Wick coefficients

This file proves only finite algebra and permutation combinatorics.
For a fixed-point set `F`, the genuine powerset sum
`∑ J ∈ F.powerset, (-1)^J.card` is one if `F` is empty and zero otherwise.
Thus centering cancels every permutation having a fixed point and leaves
every derangement with coefficient one.

No Gaussian moment formula or probabilistic integration theorem is
asserted here. Applying these identities to a random tensor requires
establishing its uncentered Wick expansion separately.
-/

namespace ReflectedEntropy.CenteredWick

open Equiv

variable {α R : Type*} [DecidableEq α] [CommRing R]

omit [DecidableEq α] in
/-- The finite alternating powerset sum is `(1-1)^|F|`. -/
theorem powerset_alternating_sum_eq_zero_pow (F : Finset α) :
    (∑ J ∈ F.powerset, (-1 : R) ^ J.card) = (0 : R) ^ F.card := by
  simpa using Finset.sum_pow_mul_eq_add_pow (-1 : R) (1 : R) F

/-- Genuine inclusion-exclusion: the coefficient is one exactly for
the empty fixed-point set, and is zero for every nonempty set. -/
theorem powerset_alternating_sum (F : Finset α) :
    (∑ J ∈ F.powerset, (-1 : R) ^ J.card) =
      if F = ∅ then 1 else 0 := by
  rw [powerset_alternating_sum_eq_zero_pow]
  by_cases hF : F = ∅
  · simp [hF]
  · have hcard : F.card ≠ 0 := fun hc => hF (Finset.card_eq_zero.mp hc)
    simp [hF, hcard]

variable [Fintype α]

/-- The fixed points of a permutation, recorded as a finset. -/
def fixedPointsFinset (σ : Perm α) : Finset α :=
  Finset.univ.filter (fun x => σ x = x)

@[simp]
theorem mem_fixedPointsFinset (σ : Perm α) (x : α) :
    x ∈ fixedPointsFinset σ ↔ σ x = x := by
  simp [fixedPointsFinset]

/-- Empty fixed-point finset is exactly the derangement condition. -/
theorem fixedPointsFinset_eq_empty_iff (σ : Perm α) :
    fixedPointsFinset σ = ∅ ↔ ∀ x, σ x ≠ x := by
  simp only [Finset.eq_empty_iff_forall_not_mem, mem_fixedPointsFinset]

/-- The coefficient attached to a permutation by centering every
replica double. Its definition is the actual powerset sum. -/
def centeredCoefficient (σ : Perm α) : R :=
  ∑ J ∈ (fixedPointsFinset σ).powerset, (-1 : R) ^ J.card

/-- All fixed-point permutations cancel, while derangements survive
with coefficient one. This also includes the permutation of the empty type. -/
theorem centeredCoefficient_eq_indicator (σ : Perm α) :
    centeredCoefficient (R := R) σ = if (∀ x, σ x ≠ x) then 1 else 0 := by
  unfold centeredCoefficient
  simp only [powerset_alternating_sum, fixedPointsFinset_eq_empty_iff]

theorem centeredCoefficient_of_derangement (σ : Perm α)
    (hσ : ∀ x, σ x ≠ x) : centeredCoefficient (R := R) σ = 1 := by
  simp [centeredCoefficient_eq_indicator, hσ]

theorem centeredCoefficient_of_fixedPoint (σ : Perm α) (x : α)
    (hx : σ x = x) : centeredCoefficient (R := R) σ = 0 := by
  have hσ : ¬∀ x, σ x ≠ x := fun h => h x hx
  simp [centeredCoefficient_eq_indicator, hσ]

/-- After summing assignments with arbitrary algebraic weights,
centering leaves precisely the derangement assignments. -/
theorem sum_centeredCoefficient_mul (s : Finset (Perm α)) (w : Perm α → R) :
    (∑ σ ∈ s, centeredCoefficient (R := R) σ * w σ) =
      ∑ σ ∈ s.filter (fun σ => ∀ x, σ x ≠ x), w σ := by
  simp only [centeredCoefficient_eq_indicator, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ hσ
  split_ifs <;> simp

/-- Replica subsets allowed for a fixed permutation are precisely the
subsets of its fixed-point set. -/
theorem allowed_replica_subsets (σ : Perm α) :
    (Finset.univ : Finset α).powerset.filter
      (fun J => J ⊆ fixedPointsFinset σ) = (fixedPointsFinset σ).powerset := by
  ext J
  simp

/-- Summing over all replica subsets with a fixed-point admissibility
test gives exactly the centered coefficient. -/
theorem coefficient_from_replica_subsets (σ : Perm α) :
    (∑ J ∈ (Finset.univ : Finset α).powerset,
      if J ⊆ fixedPointsFinset σ then (-1 : R) ^ J.card else 0) =
      centeredCoefficient (R := R) σ := by
  rw [← Finset.sum_filter, allowed_replica_subsets]
  rfl

/-- The full finite centered expansion, before collecting each
permutation's coefficient, is exactly a sum over derangements.
The subset `J` represents replicas in which an identity was inserted. -/
theorem centered_expansion_filters_derangements
    (s : Finset (Perm α)) (w : Perm α → R) :
    (∑ J ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ J.card *
      ∑ σ ∈ s.filter (fun σ => J ⊆ fixedPointsFinset σ), w σ) =
      ∑ σ ∈ s.filter (fun σ => ∀ x, σ x ≠ x), w σ := by
  calc
    _ = ∑ J ∈ (Finset.univ : Finset α).powerset,
        ∑ σ ∈ s, if J ⊆ fixedPointsFinset σ
          then (-1 : R) ^ J.card * w σ else 0 := by
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ σ ∈ s, ∑ J ∈ (Finset.univ : Finset α).powerset,
        if J ⊆ fixedPointsFinset σ
          then (-1 : R) ^ J.card * w σ else 0 := Finset.sum_comm
    _ = ∑ σ ∈ s, centeredCoefficient (R := R) σ * w σ := by
      apply Finset.sum_congr rfl
      intro σ hσ
      simpa only [Finset.sum_mul, ite_mul, zero_mul] using
        congrArg (fun a : R => a * w σ) (coefficient_from_replica_subsets σ)
    _ = _ := sum_centeredCoefficient_mul s w

/-- An explicit conditional interface for a future Gaussian Wick
formalization. If every partial identity-insertion moment has the stated
permutation expansion, its centered combination is the derangement sum.
The expansion is a hypothesis, not an asserted Gaussian theorem. -/
theorem centered_moment_of_partial_expansions
    (s : Finset (Perm α)) (w : Perm α → R) (partialMoment : Finset α → R)
    (hWick : ∀ J ∈ (Finset.univ : Finset α).powerset,
      partialMoment J = ∑ σ ∈ s.filter (fun σ => J ⊆ fixedPointsFinset σ), w σ) :
    (∑ J ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ J.card * partialMoment J) =
      ∑ σ ∈ s.filter (fun σ => ∀ x, σ x ≠ x), w σ := by
  calc
    _ = ∑ J ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ J.card *
        ∑ σ ∈ s.filter (fun σ => J ⊆ fixedPointsFinset σ), w σ := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [hWick J hJ]
    _ = _ := centered_expansion_filters_derangements s w

section Nontrivial

variable [Nontrivial R]

theorem centeredCoefficient_eq_one_iff (σ : Perm α) :
    centeredCoefficient (R := R) σ = 1 ↔ ∀ x, σ x ≠ x := by
  rw [centeredCoefficient_eq_indicator]
  split_ifs with h <;> simp [h]

theorem centeredCoefficient_eq_zero_iff (σ : Perm α) :
    centeredCoefficient (R := R) σ = 0 ↔ ∃ x, σ x = x := by
  rw [centeredCoefficient_eq_indicator]
  by_cases h : ∀ x, σ x ≠ x
  · simp [h]
  · have hx : ∃ x, σ x = x := by simpa only [not_forall, not_not] using h
    simp [h, hx]

end Nontrivial

end ReflectedEntropy.CenteredWick

#print axioms ReflectedEntropy.CenteredWick.powerset_alternating_sum_eq_zero_pow
#print axioms ReflectedEntropy.CenteredWick.powerset_alternating_sum
#print axioms ReflectedEntropy.CenteredWick.mem_fixedPointsFinset
#print axioms ReflectedEntropy.CenteredWick.fixedPointsFinset_eq_empty_iff
#print axioms ReflectedEntropy.CenteredWick.centeredCoefficient_eq_indicator
#print axioms ReflectedEntropy.CenteredWick.centeredCoefficient_of_derangement
#print axioms ReflectedEntropy.CenteredWick.centeredCoefficient_of_fixedPoint
#print axioms ReflectedEntropy.CenteredWick.sum_centeredCoefficient_mul
#print axioms ReflectedEntropy.CenteredWick.allowed_replica_subsets
#print axioms ReflectedEntropy.CenteredWick.coefficient_from_replica_subsets
#print axioms ReflectedEntropy.CenteredWick.centered_expansion_filters_derangements
#print axioms ReflectedEntropy.CenteredWick.centered_moment_of_partial_expansions
#print axioms ReflectedEntropy.CenteredWick.centeredCoefficient_eq_one_iff
#print axioms ReflectedEntropy.CenteredWick.centeredCoefficient_eq_zero_iff
