import SingletonMetric

/-! Joint control of triway label disagreement and signed block displacement
on a single permutation edge. The block map need not have equal-sized fibers. -/
namespace EntanglementOfFormation

open Equiv ReflectedEntropy ReflectedEntropy.PermutationLength

/-- Signed direction of a move between blocks. -/
def s (a x : ℕ) : ℤ := if a < x then 1 else if x < a then -1 else 0

variable {I : Type*} [DecidableEq I] (b : I → ℕ)

/-- A fixed slot is B, a move within its block is A, and a move across blocks is C. -/
def L (p : Perm I) (i : I) : Triway.Region :=
  if p i = i then .B else if b (p i) = b i then .A else .C

variable [Fintype I]

def H (p : Perm I) : ℤ := ∑ i, s (b i) (b (p i))

def M (p q : Perm I) : ℕ :=
  (Finset.univ.filter fun i => L b p i ≠ L b q i).card

private def diff (p q : Perm I) (i : I) : ℤ :=
  if L b p i ≠ L b q i then 1 else 0

private theorem count_eq (p q : Perm I) :
    (M b p q : ℤ) = ∑ i, diff b p q i := by
  simp only [diff, Finset.sum_boole, M]

private theorem triangle (p q r : Perm I) :
    (M b p r : ℤ) + |H b p - H b r| ≤
      ((M b p q : ℤ) + |H b p - H b q|) + ((M b q r : ℤ) + |H b q - H b r|) := by
  have h : (M b p r : ℤ) ≤ (M b p q : ℤ) + M b q r := by
    rw [count_eq, count_eq, count_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold diff
    by_cases hp : L b p i = L b q i
    · simp [hp]
    by_cases hr : L b q i = L b r i
    · simp [hr]
    simp only [if_pos hp, if_pos hr]
    split <;> omega
  linarith [abs_sub_le (H b p) (H b q) (H b r)]

private def hit (a x : ℕ) : ℤ := if x = a then 1 else 0

-- At either endpoint the signed difference equals s a c. Away from
-- the endpoints it differs from this center by at most one.
private theorem endpoint (a c x : ℕ) (hne : a ≠ c) :
    hit a x + hit c x + |s a x - s c x - s a c| ≤ 1 := by
  rw [← le_sub_iff_add_le', abs_le]
  unfold hit s
  split_ifs <;> omega

omit [Fintype I] in
private theorem diff_le (p q : Perm I) (i : I) :
    diff b p q i ≤ hit (b i) (b (p i)) + hit (b i) (b (q i)) := by
  have hc (r : Perm I) (h : b (r i) ≠ b i) : L b r i = .C := by
    have hn : r i ≠ i := fun e => h (congrArg b e)
    simp [L, hn, h]
  by_cases hp : b (p i) = b i
  · unfold diff hit
    split_ifs <;> omega
  by_cases hq : b (q i) = b i
  · unfold diff hit
    split_ifs <;> omega
  simp [diff, hit, hp, hq, hc p hp, hc q hq]

private theorem sum_pair (i j : I) (hij : i ≠ j) (f : I → ℤ)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  have he : ∑ k ∈ ({i,j} : Finset I), f k = ∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2
  rw [← he]
  simp [hij]

/-- Left multiplication swaps images at the two inverse images of the letters. -/
private theorem swap_bound (p : Perm I) (u v : I) :
    (M b (swap u v * p) p : ℤ) + |H b (swap u v * p) - H b p| ≤ 2 := by
  by_cases huv : u = v
  · subst v
    simp [M]
  let i := p⁻¹ u
  let j := p⁻¹ v
  let q := swap u v * p
  have hi : p i = u := p.apply_symm_apply u
  have hj : p j = v := p.apply_symm_apply v
  have hij : i ≠ j := fun e => huv (hi.symm.trans ((congrArg p e).trans hj))
  have qi : q i = p j := by simp [q, Perm.mul_apply, hi, hj]
  have qj : q j = p i := by simp [q, Perm.mul_apply, hi, hj]
  have fixed (k : I) (hki : k ≠ i) (hkj : k ≠ j) : q k = p k := by
    rw [show q = swap u v * p from rfl, Perm.mul_apply]
    exact swap_apply_of_ne_of_ne (fun h => hki (p.injective (h.trans hi.symm)))
      (fun h => hkj (p.injective (h.trans hj.symm)))
  have hm : (M b q p : ℤ) = diff b q p i + diff b q p j := by
    rw [count_eq]
    apply sum_pair i j hij
    intro k hki hkj
    simp [diff, L, fixed k hki hkj]
  have hh : H b q - H b p =
      (s (b i) (b (p j)) - s (b i) (b (p i))) +
      (s (b j) (b (p i)) - s (b j) (b (p j))) := by
    unfold H
    rw [← Finset.sum_sub_distrib, sum_pair i j hij _ ?_, qi, qj]
    intro k hki hkj
    simp [fixed k hki hkj]
  change (M b q p : ℤ) + |H b q - H b p| ≤ 2
  rw [hm, hh, ← le_sub_iff_add_le', abs_le]
  by_cases he : b i = b j
  · rw [he]
    unfold diff
    split_ifs <;> omega
  have di := diff_le b q p i
  have dj := diff_le b q p j
  rw [qi] at di
  rw [qj] at dj
  have hx := endpoint (b i) (b j) (b (p i)) he
  have hy := endpoint (b i) (b j) (b (p j)) he
  rw [← le_sub_iff_add_le', abs_le] at hx hy
  omega

private theorem mul_bound (δ q : Perm I) :
    (M b (δ * q) q : ℤ) + |H b (δ * q) - H b q| ≤ 2 * (cayleyLength δ : ℤ) := by
  generalize hk : cayleyLength δ = k
  induction k using Nat.strong_induction_on generalizing δ with
  | h k ih =>
    by_cases hδ : δ = 1
    · subst δ
      simp [M]
    obtain ⟨a, ha⟩ : ∃ a, δ a ≠ a := by
      by_contra! h
      exact hδ (Perm.ext h)
    let δ' := SingletonMetric.deleteLetter δ a
    have hl : cayleyLength δ' + 1 = k :=
      (SingletonMetric.deleteLetter_length_add_one δ a ha).trans hk
    have step := swap_bound b (δ' * q) a (δ a)
    have cancel : swap a (δ a) * (δ' * q) = δ * q := by
      simp only [δ', SingletonMetric.deleteLetter, ← mul_assoc, swap_mul_self, one_mul]
    rw [cancel] at step
    have rest := ih (cayleyLength δ') (by omega) δ' rfl
    have tri := triangle b (δ * q) (δ' * q) q
    omega

/-- The joint rounding cost on an edge is at most twice its Cayley distance. -/
theorem permutation_rounding (p q : Perm I) :
    (M b p q : ℤ) + |H b p - H b q| ≤ 2 * (cayleyDistance p q : ℤ) := by
  simpa only [cayleyDistance, mul_assoc, inv_mul_cancel, mul_one] using
    mul_bound b (p * q⁻¹) q

end EntanglementOfFormation

#print axioms EntanglementOfFormation.permutation_rounding
