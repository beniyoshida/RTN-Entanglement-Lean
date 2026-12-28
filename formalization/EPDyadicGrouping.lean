import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! # Scalar dyadic grouping for entanglement of purification

Only the first `m` entries of `z` are used. Block `j` runs from `cut j` (inclusive)
to `cut (j+1)` (exclusive). The empty partition has no first block.
-/
namespace EntanglementOfPurification.DyadicGrouping
noncomputable section
open Finset

def block (cut : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  Ico (cut j) (cut (j + 1))

structure Grouping (m n : ℕ) (cut : ℕ → ℕ) : Prop where
  start : cut 0 = 0
  stop : cut n = m
  step : ∀ j < n, cut j < cut (j + 1) ∧ cut (j + 1) ≤ m
  first : 0 < n → cut 1 = 1
  growth : ∀ j, j + 1 < n → (block cut (j + 1)).card ≤ 2 * (block cut j).card

def cost (z : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  Real.sqrt s.card * Real.sqrt (∑ i ∈ s, z i ^ 2)

private theorem cost_le (z : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ x) : cost z s ≤ s.card * x := by
  have hs : ∑ i ∈ s, z i ^ 2 ≤ (s.card : ℝ) * x ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ s, x ^ 2 := sum_le_sum fun i hi =>
        pow_le_pow_left₀ (h i hi).1 (h i hi).2 2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  unfold cost
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

variable {m n : ℕ} {cut : ℕ → ℕ} {z : ℕ → ℝ}

/-- Charge each block after the first to its predecessor. -/
private theorem charge (g : Grouping m n cut) (hz : ∀ i < m, 0 ≤ z i)
    (hdec : ∀ i k, i ≤ k → k < m → z k ≤ z i) (j : ℕ) (hj : j + 1 < n) :
    cost z (block cut (j + 1)) ≤ 2 * ∑ i ∈ block cut j, z i := by
  have hs := g.step (j + 1) hj
  have hx := hz _ (hs.1.trans_le hs.2)
  calc
    _ ≤ ((block cut (j + 1)).card : ℝ) * z (cut (j + 1)) := by
      apply cost_le _ _ _ hx
      intro i hi
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      exact ⟨hz i (hu.trans_le hs.2), hdec _ _ hl (hu.trans_le hs.2)⟩
    _ ≤ (2 * ((block cut j).card : ℝ)) * z (cut (j + 1)) := by
      apply mul_le_mul_of_nonneg_right _ hx
      exact_mod_cast g.growth j hj
    _ = 2 * ∑ _i ∈ block cut j, z (cut (j + 1)) := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun i hi => hdec _ _ (mem_Ico.mp hi).2.le (hs.1.trans_le hs.2)

/-- The cost of any consecutive grouping with at most doubling sizes. -/
theorem grouping_le (g : Grouping m n cut) (hz : ∀ i < m, 0 ≤ z i)
    (hdec : ∀ i k, i ≤ k → k < m → z k ≤ z i) :
    ∑ j ∈ range n, cost z (block cut j) ≤ 3 * ∑ i ∈ range m, z i := by
  cases n with
  | zero =>
    have hm := g.start.symm.trans g.stop
    simp [← hm]
  | succ n =>
    have h1 := g.first (Nat.succ_pos n)
    have hm : 1 ≤ m := h1 ▸ (g.step 0 (Nat.succ_pos n)).2
    have hfirst : cost z (block cut 0) = z 0 := by
      simp [cost, block, g.start, h1, Real.sqrt_sq (hz 0 hm)]
    have hprefix (k : ℕ) (hk : k ≤ m) : ∑ i ∈ range k, z i ≤ ∑ i ∈ range m, z i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ => hz i (mem_range.mp hi)
    have hn : cut n ≤ m := (g.step n (Nat.lt_succ_self n)).1.le.trans_eq g.stop
    have hsum : ∑ j ∈ range n, ∑ i ∈ block cut j, z i = ∑ i ∈ range (cut n), z i := by
      calc
        _ = ∑ j ∈ range n, ((∑ i ∈ range (cut (j + 1)), z i) -
            ∑ i ∈ range (cut j), z i) := by
          refine sum_congr rfl fun j hj => sum_Ico_eq_sub z ?_
          exact (g.step j (Nat.lt_succ_of_lt (mem_range.mp hj))).1.le
        _ = _ := by
          rw [sum_range_sub (fun k => ∑ i ∈ range (cut k), z i)]
          simp [g.start]
    rw [sum_range_succ', hfirst]
    have ht := sum_le_sum (s := range n) fun j hj =>
      charge g hz hdec j (Nat.succ_lt_succ (mem_range.mp hj))
    rw [← mul_sum, hsum] at ht
    have h0 := hprefix 1 hm
    rw [sum_range_one] at h0
    linarith [hprefix _ hn]

/-- Every index in the sequence occurs in exactly one block. -/
theorem Grouping.unique_block (g : Grouping m n cut) (i : ℕ) (hi : i < m) :
    ∃! j, j < n ∧ i ∈ block cut j := by
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : cut a ≤ cut b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (g.step b hb).1.le
  have exists_cut : ∃ k, k ≤ n ∧ i < cut k := ⟨n, le_rfl, g.stop.symm ▸ hi⟩
  obtain ⟨hk, hu⟩ := Nat.find_spec exists_cut
  have hp : 0 < Nat.find exists_cut := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, g.start] at hu
    omega
  let j := Nat.find exists_cut - 1
  have he : j + 1 = Nat.find exists_cut := Nat.sub_add_cancel hp
  have hl : cut j ≤ i := by
    by_contra! h
    exact Nat.find_min exists_cut (show j < Nat.find exists_cut by omega) ⟨by omega, h⟩
  refine ⟨j, ⟨by omega, mem_Ico.mpr ⟨hl, by rw [he]; exact hu⟩⟩, ?_⟩
  rintro k ⟨hkn, hki⟩
  obtain ⟨hkl, hku⟩ := mem_Ico.mp hki
  have hmin := Nat.find_min' exists_cut (show k + 1 ≤ n ∧ i < cut (k + 1) from ⟨hkn, hku⟩)
  have hmax : k < Nat.find exists_cut := by
    by_contra! h
    exact not_le_of_gt hu ((mono _ _ h hkn.le).trans hkl)
  omega

/-- Capped zero-based endpoints: 0, 1, 3, 7, ... up to m. -/
def dyadicCut (m j : ℕ) : ℕ := min m (2 ^ j - 1)

theorem dyadic_size (m j : ℕ) :
    (block (dyadicCut m) j).card = min (2 ^ j) (m - (2 ^ j - 1)) := by
  have hp : 0 < (2 : ℕ) ^ j := Nat.pow_pos (by decide)
  rw [block, Nat.card_Ico, dyadicCut, dyadicCut, pow_succ]
  omega

/-- All blocks except possibly the last are full. -/
theorem dyadic_full (m j : ℕ) (hj : j + 1 < Nat.clog 2 (m + 1)) :
    (block (dyadicCut m) j).card = 2 ^ j := by
  have h := (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mpr hj
  rw [pow_succ] at h
  rw [dyadic_size]
  have hp : 0 < (2 : ℕ) ^ j := Nat.pow_pos (by decide)
  omega

theorem dyadic_partition (m : ℕ) :
    Grouping m (Nat.clog 2 (m + 1)) (dyadicCut m) := by
  constructor
  · simp [dyadicCut]
  · have h := Nat.le_pow_clog (by decide : 1 < 2) (m + 1)
    unfold dyadicCut
    omega
  · intro j hj
    have h := (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mpr hj
    have hp : 0 < (2 : ℕ) ^ j := Nat.pow_pos (by decide)
    unfold dyadicCut
    rw [pow_succ]
    omega
  · intro hn
    have h := (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mpr hn
    simp only [pow_zero] at h
    simp [dyadicCut, min_eq_right (show 1 ≤ m by omega)]
  · intro j hj
    rw [dyadic_full m j hj, dyadic_size, pow_succ]
    exact (min_le_left _ _).trans_eq (Nat.mul_comm _ _)

/-- The number of nonempty blocks is exactly the ceiling logarithm. -/
theorem dyadic_count (m : ℕ) :
    ((range (Nat.clog 2 (m + 1))).image (block (dyadicCut m))).card = Nat.clog 2 (m + 1) ∧
    ∀ j, (block (dyadicCut m) j).Nonempty ↔ j < Nat.clog 2 (m + 1) := by
  refine ⟨?_, fun j => ?_⟩
  · refine (card_image_of_injOn ?_).trans (card_range _)
    intro j hj k hk he
    have g := dyadic_partition m
    have sj := g.step j (mem_range.mp hj)
    have hi : dyadicCut m j ∈ block (dyadicCut m) j := mem_Ico.mpr ⟨le_rfl, sj.1⟩
    exact (g.unique_block _ (sj.1.trans_le sj.2)).unique
      ⟨mem_range.mp hj, hi⟩ ⟨mem_range.mp hk, he ▸ hi⟩
  rw [← card_pos, dyadic_size, ← Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)]
  have hp : 0 < (2 : ℕ) ^ j := Nat.pow_pos (by decide)
  omega

theorem dyadic_grouping_le (m : ℕ) (z : ℕ → ℝ) (hz : ∀ i < m, 0 ≤ z i)
    (hdec : ∀ i k, i ≤ k → k < m → z k ≤ z i) :
    ∑ j ∈ range (Nat.clog 2 (m + 1)), cost z (block (dyadicCut m) j) ≤
      3 * ∑ i ∈ range m, z i :=
  grouping_le (dyadic_partition m) hz hdec

#print axioms grouping_le
#print axioms Grouping.unique_block
#print axioms dyadic_size
#print axioms dyadic_full
#print axioms dyadic_partition
#print axioms dyadic_count
#print axioms dyadic_grouping_le

end
end EntanglementOfPurification.DyadicGrouping
