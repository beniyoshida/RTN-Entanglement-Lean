import PartitionContraction

/-! # Surjective pullback of finite partitions

A section of a surjective block-index map identifies partition quotients,
preserves joins, and preserves the partition distance. Repeated labels within
unequal blocks therefore do not affect distances between whole-block partitions.
-/

namespace ReflectedEntropy.SetoidPullback
noncomputable section
open ReflectedEntropy.PartitionContraction

variable {A B : Type*} (f : A → B) (g : B → A) (hfg : ∀ b, f (g b) = b)

def quotientEquiv (p : Setoid B) : Quotient (Setoid.comap f p) ≃ Quotient p where
  toFun := Quotient.map' f (fun _ _ h => h)
  invFun := Quotient.map' g (fun x y h => by
    change p (f (g x)) (f (g y))
    simpa only [hfg] using h)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (by change p (f (g (f a))) (f a); rw [hfg])
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ b => exact Quotient.sound (by rw [hfg])

include g hfg

theorem quotient_card (p : Setoid B) :
    Nat.card (Quotient (Setoid.comap f p)) = Nat.card (Quotient p) :=
  Nat.card_congr (quotientEquiv f g hfg p)

theorem comap_sup (p q : Setoid B) :
    Setoid.comap f (p ⊔ q) = Setoid.comap f p ⊔ Setoid.comap f q := by
  apply le_antisymm
  · let r := Setoid.comap f p ⊔ Setoid.comap f q
    have hp : p ≤ Setoid.comap g r := by
      intro x y h
      apply (show Setoid.comap f p ≤ r from le_sup_left)
      change p (f (g x)) (f (g y))
      simpa only [hfg] using h
    have hq : q ≤ Setoid.comap g r := by
      intro x y h
      apply (show Setoid.comap f q ≤ r from le_sup_right)
      change q (f (g x)) (f (g y))
      simpa only [hfg] using h
    have hpq := sup_le hp hq
    intro x y h
    have hx : r x (g (f x)) := by
      apply (show Setoid.comap f p ≤ r from le_sup_left)
      change p (f x) (f (g (f x)))
      rw [hfg]
    have hy : r (g (f y)) y := by
      apply (show Setoid.comap f p ≤ r from le_sup_left)
      change p (f (g (f y))) (f y)
      rw [hfg]
    exact r.trans hx (r.trans (hpq h) hy)
  · apply sup_le
    · exact fun _ _ h => (show p ≤ p ⊔ q from le_sup_left) h
    · exact fun _ _ h => (show q ≤ p ⊔ q from le_sup_right) h

theorem distance (p q : Setoid B) :
    partitionDistance (Setoid.comap f p) (Setoid.comap f q) = partitionDistance p q := by
  unfold partitionDistance
  rw [quotient_card f g hfg p, quotient_card f g hfg q, ← comap_sup f g hfg,
    quotient_card f g hfg (p ⊔ q)]

#print axioms quotientEquiv
#print axioms quotient_card
#print axioms comap_sup
#print axioms distance

end
end ReflectedEntropy.SetoidPullback
