import GraphBoundarySewing

/-! # Unequal sewing with independent tensor data in each whole factor

Separate tensor copies are needed before applying a conditional expectation to
each whole matrix power. The same exact boundary permutations hold with these
factor-dependent raw boundary matrices.
-/
namespace ReflectedEntropy.UnequalMatrixFamilySewing
noncomputable section
open Equiv Matrix UnequalBoundary UnequalMatrixPowers UnequalMatrixSewing
open MatrixTwistConjugation BoundaryPermutations ReflectedState
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) := Classical.decEq _
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Matrix powers with distinct matrices in distinct whole blocks. -/
theorem powers_family_eq_sewn (k : D → ℕ) (σ τ : Perm D)
    (R : D → Matrix (A × B) (A × B) ℂ) :
    (∑ z : D → A × B, ∏ d, (R d ^ (k d + 1)) (z d) ((z (σ d)).1, (z (τ d)).2)) =
      ∑ z : Label k → A × B, ∏ r,
        R r.1 (z r) ((z (sewn k σ r)).1, (z (sewn k τ r)).2) := by
  simp_rw [power_entry, Fintype.prod_sum]
  calc
    _ = ∑ p : (D → A × B) × ((d : D) → Fin (k d) → A × B), ∏ d, ∏ j,
        R d (Fin.cons (α := fun _ => A × B) (p.1 d) (p.2 d) j)
          (Fin.snoc (α := fun _ => A × B) (p.2 d) ((p.1 (σ d)).1, (p.1 (τ d)).2) j) := by
      symm
      apply (Fintype.sum_prod_type _).trans
      apply Finset.sum_congr rfl
      intro z _
      rfl
    _ = _ := by
      apply Fintype.sum_equiv (blockIndexEquiv k)
      intro p
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro d _
      apply Finset.prod_congr rfl
      intro j _
      rw [blockIndexEquiv_sewn, blockIndexEquiv_sewn]
      congr 1
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp

/-- Actual alternating realignment words with different raw density matrices
in different factors, expanded into their unequal sewn boundary word. -/
theorem alternatingTrace_family_eq_threeWord (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ)
    (F : Replica ell → Matrix ((A × B) × C) ((A × B) × C) ℂ)
    (hF : ∀ d, (F d).IsHermitian) :
    alternatingTrace ell (fun d => (partialTraceRight (F d)) ^ (k d + 1)) =
      threeWord (fun r : Label k => F r.1)
        (sewn k (gA ell)) (sewn k (gB ell)) 1 := by
  rw [alternatingTrace_eq_matchings ell hell _
    (fun d => (partialTraceRight_isHermitian _ (hF d)).pow _)]
  have hp := powers_family_eq_sewn k (gA ell) (gB ell) (fun d => partialTraceRight (F d))
  refine Eq.trans ?_ (hp.trans ?_)
  · apply Finset.sum_congr (by ext; simp)
    intro z _
    rfl
  · unfold threeWord
    simp only [partialTraceRight]
    simp_rw [Fintype.prod_sum]
    calc
      _ = ∑ p : (Label k → A × B) × (Label k → C), ∏ r,
          F r.1 (p.1 r, p.2 r) (((p.1 (sewn k (gA ell) r)).1,
            (p.1 (sewn k (gB ell) r)).2), p.2 r) := by
        symm
        apply (Fintype.sum_prod_type (fun p : (Label k → A × B) × (Label k → C) => ∏ r,
          F r.1 (p.1 r, p.2 r) (((p.1 (sewn k (gA ell) r)).1,
            (p.1 (sewn k (gB ell) r)).2), p.2 r))).trans
        apply Finset.sum_congr (by ext; simp)
        intro z _
        apply Finset.sum_congr (by ext; simp)
        intro q _
        rfl
      _ = _ := by
        let e := pairFunctionEquiv (Label k) (A × B) C
        refine Finset.sum_bij (fun p _ => e p) (by intros; simp only [Finset.mem_univ]) ?_ ?_ ?_
        · intro a _ b _ h
          exact e.injective h
        · intro b _
          refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
          simp only [Finset.mem_univ]
        · intro p _
          rfl

/-- The orientation agrees with the original graph inverse-bra convention
also before the independent whole-block tensor copies are identified. -/
theorem alternatingTrace_family_eq_inverse_threeWord (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ)
    (F : Replica ell → Matrix ((A × B) × C) ((A × B) × C) ℂ)
    (hF : ∀ d, (F d).IsHermitian) :
    alternatingTrace ell (fun d => (partialTraceRight (F d)) ^ (k d + 1)) =
      threeWord (fun r : Label k => F r.1)
        (sewn k (gA ell))⁻¹ (sewn k (gB ell))⁻¹ 1 := by
  calc
    _ = star (alternatingTrace ell (fun d => (partialTraceRight (F d)) ^ (k d + 1))) :=
      (alternatingTrace_star ell hell _
        (fun d => (partialTraceRight_isHermitian _ (hF d)).pow _)).symm
    _ = star (threeWord (fun r : Label k => F r.1)
        (sewn k (gA ell)) (sewn k (gB ell)) 1) :=
      congrArg star (alternatingTrace_family_eq_threeWord ell hell k F hF)
    _ = _ := by
      have h := star_threeWord (fun r : Label k => F r.1) (fun r => hF r.1)
        (sewn k (gA ell)) (sewn k (gB ell)) 1
      simpa only [inv_one] using h

#print axioms powers_family_eq_sewn
#print axioms alternatingTrace_family_eq_threeWord
#print axioms alternatingTrace_family_eq_inverse_threeWord
end
end ReflectedEntropy.UnequalMatrixFamilySewing
