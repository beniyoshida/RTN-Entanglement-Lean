import MatrixTwistConjugation
import triway.Triway

/-! # Canonical three-region grouping of dependent boundary indices

The full boundary index is an actual dependent function on terminal legs.
Restriction to A, B, C and assembly give a finite equivalence, used both for
physical realignment and for grouping cut-edge variables.
-/

namespace ReflectedEntropy.ThreeBoundarySewing
noncomputable section
open Equiv MatrixTwistConjugation
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000

variable {T I : Type*} {J : T → Type*}

abbrev AIndex (region : T → Triway.Region) (J : T → Type*) :=
  (t : {t : T // region t = Triway.Region.A}) → J t.val
abbrev BIndex (region : T → Triway.Region) (J : T → Type*) :=
  (t : {t : T // region t = Triway.Region.B}) → J t.val
abbrev CIndex (region : T → Triway.Region) (J : T → Type*) :=
  (t : {t : T // region t = Triway.Region.C}) → J t.val

def assembleABC (region : T → Triway.Region)
    (p : (AIndex region J × BIndex region J) × CIndex region J) : (t : T) → J t :=
  fun t => match h : region t with
    | Triway.Region.A => p.1.1 ⟨t, h⟩
    | Triway.Region.B => p.1.2 ⟨t, h⟩
    | Triway.Region.C => p.2 ⟨t, h⟩

def boundaryEquiv (region : T → Triway.Region) (J : T → Type*) :
    ((AIndex region J × BIndex region J) × CIndex region J) ≃ ((t : T) → J t) where
  toFun := assembleABC region
  invFun z := ((fun t => z t.val, fun t => z t.val), fun t => z t.val)
  left_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · funext t; rcases t with ⟨t, ht⟩; dsimp only [assembleABC]; split <;> rename_i h <;> first | rfl | cases ht.symm.trans h
      · funext t; rcases t with ⟨t, ht⟩; dsimp only [assembleABC]; split <;> rename_i h <;> first | rfl | cases ht.symm.trans h
    · funext t; rcases t with ⟨t, ht⟩; dsimp only [assembleABC]; split <;> rename_i h <;> first | rfl | cases ht.symm.trans h
  right_inv z := by
    funext t
    unfold assembleABC; split <;> rfl

def regionPerm (σ τ ρ : Perm I) : Triway.Region → Perm I
  | Triway.Region.A => σ
  | Triway.Region.B => τ
  | Triway.Region.C => ρ

theorem assembleABC_twist (region : T → Triway.Region) (σ τ ρ : Perm I)
    (z : I → (AIndex region J × BIndex region J) × CIndex region J) (i : I) :
    assembleABC region (((z (σ i)).1.1, (z (τ i)).1.2), (z (ρ i)).2) =
      fun t => assembleABC region (z (regionPerm σ τ ρ (region t) i)) t := by
  funext t
  unfold assembleABC
  split <;> rename_i h <;> simp only [regionPerm, h]

variable [Fintype T] [Fintype I] [∀ t, Fintype (J t)]

/-- The grouped three-factor replica word is exactly the dependent boundary
replica sum, with the inverse-bra convention explicit. -/
theorem threeWord_eq_replica (region : T → Triway.Region)
    (F : I → Matrix ((t : T) → J t) ((t : T) → J t) ℂ) (σ τ ρ : Perm I) :
    threeWord (fun r p q => F r (assembleABC region p) (assembleABC region q)) σ⁻¹ τ⁻¹ ρ⁻¹ =
      ∑ z : I → (t : T) → J t, ∏ r,
        F r (z r) (fun t => z ((regionPerm σ τ ρ (region t))⁻¹ r) t) := by
  unfold threeWord
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : I => boundaryEquiv region J))
  intro z
  apply Finset.prod_congr rfl
  intro r _
  change F r (assembleABC region (z r)) (assembleABC region _) =
    F r (assembleABC region (z r)) _
  apply congrArg (F r (assembleABC region (z r)))
  rw [assembleABC_twist]
  funext t
  congr 2
  cases region t <;> rfl

#print axioms boundaryEquiv
#print axioms assembleABC_twist
#print axioms threeWord_eq_replica

end
end ReflectedEntropy.ThreeBoundarySewing
