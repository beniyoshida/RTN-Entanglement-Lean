import CutGramMatrix
import ThreeBoundarySewing
import NetworkReplicaGraph

/-! # Actual boundary Kronecker kernel after tracing arbitrary output legs -/
namespace ReflectedEntropy.NetworkPartialTraceKernel
noncomputable section
open CutGramMatrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {T : Type*} [Fintype T] {J : T → Type*} [∀ t, Fintype (J t)]

def inputRestriction (retain : T → Bool) (i : (t : T) → J t) : Input retain J :=
  fun t => i t.val

def outputRestriction (retain : T → Bool) (i : (t : T) → J t) : Output retain J :=
  fun t => i t.val

omit [Fintype T] [∀ t, Fintype (J t)] in
theorem eq_assemble_iff (retain : T → Bool) (i : (t : T) → J t)
    (a : Input retain J) (o : Output retain J) :
    i = assemble retain a o ↔ inputRestriction retain i = a ∧ outputRestriction retain i = o := by
  constructor
  · intro h
    constructor
    · funext t
      have H := congrFun h t.val
      simpa only [inputRestriction, assemble, t.property, dite_true] using H
    · funext t
      have H := congrFun h t.val
      simpa only [outputRestriction, assemble, t.property, dite_false] using H
  · rintro ⟨ha, ho⟩
    funext t
    unfold assemble
    split_ifs with ht
    · exact congrFun ha ⟨t, ht⟩
    · exact congrFun ho ⟨t, ht⟩

omit [∀ t, Fintype (J t)] in
theorem product_delta_eq (i j : (t : T) → J t) :
    (∏ t, if i t = j t then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h]
    obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

omit [∀ t, Fintype (J t)] in
theorem sum_delta_assemble (retain : T → Bool)
    [Fintype (Output retain J)]
    (i j : (t : T) → J t) (a b : Input retain J) :
    (∑ o : Output retain J,
      (if i = assemble retain a o then (1 : ℂ) else 0) *
        (if j = assemble retain b o then (1 : ℂ) else 0)) =
      (if inputRestriction retain i = a then 1 else 0) *
        (if inputRestriction retain j = b then 1 else 0) *
          (if outputRestriction retain i = outputRestriction retain j then 1 else 0) := by
  simp_rw [eq_assemble_iff]
  by_cases ha : inputRestriction retain i = a
  · by_cases hb : inputRestriction retain j = b
    · simp only [ha, hb, true_and, if_true, one_mul]
      rw [Finset.sum_eq_single (outputRestriction retain i)]
      · by_cases h : outputRestriction retain i = outputRestriction retain j
        · simp only [if_pos rfl, if_pos h, if_pos h.symm, if_true, one_mul, mul_one]
        · simp only [if_pos rfl, if_neg h, if_neg (Ne.symm h), if_true, one_mul, mul_zero]
      · intro o _ ho
        simp only [if_neg (Ne.symm ho), zero_mul]
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))
    · simp [ha, hb]
  · simp [ha]

omit [∀ t, Fintype (J t)] in
/-- Tracing a terminal identifies its two internal assignments. Retained
terminal legs keep the ket and bra constraints separately. -/
theorem boundary_kernel_partialTrace (retain : T → Bool)
    [Fintype (Output retain J)]
    (i j : (t : T) → J t) (a b : Input retain J) :
    (∑ o : Output retain J,
      (∏ t, if i t = assemble retain a o t then (1 : ℂ) else 0) *
        (∏ t, if j t = assemble retain b o t then (1 : ℂ) else 0)) =
      (∏ t : {t : T // retain t = true}, if i t.val = a t then 1 else 0) *
        (∏ t : {t : T // retain t = true}, if j t.val = b t then 1 else 0) *
          (∏ t : {t : T // retain t ≠ true}, if i t.val = j t.val then 1 else 0) := by
  simp_rw [product_delta_eq]
  exact sum_delta_assemble retain i j a b

section ArbitraryEquivalence
variable {R O F : Type*} [Fintype O]

theorem sum_delta_equiv (e : (R × O) ≃ F) (i j : F) (a b : R) :
    (∑ o : O, (if i = e (a, o) then (1 : ℂ) else 0) *
      (if j = e (b, o) then (1 : ℂ) else 0)) =
      (if (e.symm i).1 = a then 1 else 0) *
        (if (e.symm j).1 = b then 1 else 0) *
          (if (e.symm i).2 = (e.symm j).2 then 1 else 0) := by
  have hi (o : O) : i = e (a, o) ↔ (e.symm i).1 = a ∧ (e.symm i).2 = o := by
    rw [← e.symm.injective.eq_iff, e.symm_apply_apply, Prod.mk.injEq]
  have hj (o : O) : j = e (b, o) ↔ (e.symm j).1 = b ∧ (e.symm j).2 = o := by
    rw [← e.symm.injective.eq_iff, e.symm_apply_apply, Prod.mk.injEq]
  simp_rw [hi, hj]
  by_cases ha : (e.symm i).1 = a
  · by_cases hb : (e.symm j).1 = b
    · simp only [ha, hb, true_and, if_true, one_mul]
      rw [Finset.sum_eq_single (e.symm i).2]
      · by_cases h : (e.symm i).2 = (e.symm j).2
        · simp only [if_pos rfl, if_pos h, if_pos h.symm, if_true, one_mul, mul_one]
        · simp only [if_pos rfl, if_neg h, if_neg (Ne.symm h), if_true, one_mul, mul_zero]
      · intro o _ ho
        simp only [if_neg (Ne.symm ho), zero_mul]
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))
    · simp [ha, hb]
  · simp [ha]
end ArbitraryEquivalence

open ThreeBoundarySewing

omit [Fintype T] [∀ t, Fintype (J t)] in
def regionEquiv (region : T → Triway.Region) :
    T ≃ ({t : T // region t = .A} ⊕
      ({t : T // region t = .B} ⊕ {t : T // region t = .C})) where
  toFun t := match h : region t with
    | .A => Sum.inl ⟨t, h⟩
    | .B => Sum.inr (Sum.inl ⟨t, h⟩)
    | .C => Sum.inr (Sum.inr ⟨t, h⟩)
  invFun s := match s with
    | Sum.inl t => t.val
    | Sum.inr (Sum.inl t) => t.val
    | Sum.inr (Sum.inr t) => t.val
  left_inv t := by
    dsimp only
    split <;> rename_i heq <;> split at heq <;> cases heq <;> rfl
  right_inv s := by
    rcases s with t | (t | t) <;> rcases t with ⟨t, ht⟩ <;> dsimp only <;>
      split <;> rename_i h <;> first | rfl | cases ht.symm.trans h

omit [∀ t, Fintype (J t)] in
theorem product_region (region : T → Triway.Region) (f : T → ℂ) :
    (∏ t, f t) = (∏ t : {t : T // region t = .A}, f t.val) *
      ((∏ t : {t : T // region t = .B}, f t.val) *
        (∏ t : {t : T // region t = .C}, f t.val)) := by
  have h := Equiv.prod_comp (regionEquiv region).symm f
  simpa only [Fintype.prod_sum_type] using h.symm

theorem boundary_kernel_partialTrace_ABC (region : T → Triway.Region)
    (i j : (t : T) → J t) (a a' : AIndex region J) (b b' : BIndex region J) :
    (∑ c : CIndex region J,
      (∏ t, if i t = assembleABC region ((a, b), c) t then (1 : ℂ) else 0) *
        (∏ t, if j t = assembleABC region ((a', b'), c) t then (1 : ℂ) else 0)) =
      ∏ t, match h : region t with
        | .A => (if i t = a ⟨t, h⟩ then 1 else 0) *
          (if j t = a' ⟨t, h⟩ then 1 else 0)
        | .B => (if i t = b ⟨t, h⟩ then 1 else 0) *
          (if j t = b' ⟨t, h⟩ then 1 else 0)
        | .C => if i t = j t then 1 else 0 := by
  simp_rw [product_delta_eq]
  change (∑ c : CIndex region J,
    (if i = (boundaryEquiv region J) ((a, b), c) then (1 : ℂ) else 0) *
      (if j = (boundaryEquiv region J) ((a', b'), c) then (1 : ℂ) else 0)) = _
  refine Eq.trans ?_ ((sum_delta_equiv (boundaryEquiv region J) i j (a, b) (a', b')).trans ?_)
  · apply Finset.sum_congr rfl
    intro c _
    by_cases hi : i = (boundaryEquiv region J) ((a, b), c) <;>
      by_cases hj : j = (boundaryEquiv region J) ((a', b'), c) <;>
        simp only [hi, hj, if_true, if_false]
  · dsimp only [boundaryEquiv, Equiv.symm, Equiv.coe_fn_mk]
    have ha (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P ∧ Q then (1 : ℂ) else 0) =
          (if P then 1 else 0) * (if Q then 1 else 0) := by
      by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    simp only [Prod.mk.injEq, ha]
    let f (t : T) : ℂ := match h : region t with
      | .A => (if i t = a ⟨t, h⟩ then 1 else 0) * (if j t = a' ⟨t, h⟩ then 1 else 0)
      | .B => (if i t = b ⟨t, h⟩ then 1 else 0) * (if j t = b' ⟨t, h⟩ then 1 else 0)
      | .C => if i t = j t then 1 else 0
    change _ = ∏ t, f t
    have hA (t : {t : T // region t = .A}) : f t.val =
        (if i t.val = a t then 1 else 0) * (if j t.val = a' t then 1 else 0) := by
      dsimp only [f]
      split <;> rename_i h <;> first | rfl | cases t.property.symm.trans h
    have hB (t : {t : T // region t = .B}) : f t.val =
        (if i t.val = b t then 1 else 0) * (if j t.val = b' t then 1 else 0) := by
      dsimp only [f]
      split <;> rename_i h <;> first | rfl | cases t.property.symm.trans h
    have hC (t : {t : T // region t = .C}) : f t.val =
        (if i t.val = j t.val then 1 else 0) := by
      dsimp only [f]
      split <;> rename_i h <;> first | rfl | cases t.property.symm.trans h
    rw [product_region region]
    simp only [hA, hB, hC]
    simp_rw [Finset.prod_mul_distrib, product_delta_eq]
    ring_nf

#print axioms eq_assemble_iff
#print axioms product_delta_eq
#print axioms sum_delta_assemble
#print axioms boundary_kernel_partialTrace
#print axioms sum_delta_equiv
#print axioms regionEquiv
#print axioms product_region
#print axioms boundary_kernel_partialTrace_ABC
end
end ReflectedEntropy.NetworkPartialTraceKernel
