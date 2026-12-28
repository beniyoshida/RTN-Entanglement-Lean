import EPDyadicGrouping
import MatrixPurificationApprox
import SchattenTriangle
import Mathlib.Data.Fin.Tuple.Sort

/-! # Dyadic grouping of positive semidefinite matrices

The ordered list has length exactly the rank. A dyadic cut may separate vectors
with equal eigenvalues. The support, in contrast, is independent of all choices.
-/
namespace EntanglementOfPurification.MatrixGrouping
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open ReflectedEntropy.ReflectedState ReflectedEntropy.SchattenInequalities
open ReflectedEntropy.MatrixPurificationApprox ReflectedEntropy.SchattenTriangle
open EntanglementOfPurification.DyadicGrouping

variable {A : Type*} [Fintype A] [DecidableEq A] {Z : Matrix A A ℂ}

/-- Coordinate mask in the chosen orthonormal eigenbasis. -/
def mask (s : Finset A) (a : A) : ℂ := if a ∈ s then 1 else 0

def proj (h : Z.IsHermitian) (s : Finset A) : Matrix A A ℂ :=
  spectralHom h.eigenvectorUnitary (mask s)

private theorem diag_repr (h : Z.IsHermitian) :
    Z = spectralHom h.eigenvectorUnitary (fun a => (h.eigenvalues a : ℂ)) :=
  h.spectral_theorem

theorem proj_hermitian (h : Z.IsHermitian) (s : Finset A) :
    (proj h s).IsHermitian := by
  change star (spectralHom h.eigenvectorUnitary (mask s)) = _
  rw [← map_star]
  have hs : star (mask s) = mask s := by
    funext a
    simp [mask, apply_ite star]
  rw [hs]
  rfl

theorem proj_idem (h : Z.IsHermitian) (s : Finset A) :
    proj h s * proj h s = proj h s := by
  unfold proj
  rw [← map_mul]
  congr 1
  funext a
  by_cases ha : a ∈ s <;> simp [mask, ha]

theorem proj_orthogonal (h : Z.IsHermitian) {s t : Finset A} (hst : Disjoint s t) :
    proj h s * proj h t = 0 := by
  unfold proj
  rw [← map_mul]
  have hz : mask s * mask t = 0 := by
    funext a
    by_cases ha : a ∈ s
    · simp [mask, disjoint_left.mp hst ha]
    · simp [mask, ha]
  rw [hz, map_zero]

theorem proj_commute (h : Z.IsHermitian) (s : Finset A) :
    Commute (proj h s) Z := by
  unfold proj
  unfold Commute SemiconjBy
  conv_lhs => rhs; rw [diag_repr h]
  conv_rhs => lhs; rw [diag_repr h]
  rw [← map_mul, ← map_mul, mul_comm (mask s)]

theorem proj_rank (h : Z.IsHermitian) (s : Finset A) :
    (proj h s).rank = s.card := by
  rw [proj, spectralHom_apply, ← unitary.coe_star]
  simp [-isUnit_iff_ne_zero, -unitary.coe_star, Matrix.rank_diagonal,
    Fintype.card_subtype, mask]

/-- The whole support is the indicator of the nonzero spectrum applied to Z. -/
theorem proj_support (h : Z.IsHermitian) :
    proj h (nonzeroSpectrum h) = cfc (fun x : ℝ => if x = 0 then 0 else (1 : ℝ)) Z := by
  conv_rhs => arg 2; rw [diag_repr h]
  rw [cfc_spectralHom]
  unfold proj
  congr 1
  funext a
  by_cases ha : h.eigenvalues a = 0 <;> simp [mask, nonzeroSpectrum, ha]

/-- The support projection has precisely the kernel of Z. -/
theorem support_kernel (h : Z.IsHermitian) (v : A → ℂ) :
    (cfc (fun x : ℝ => if x = 0 then 0 else (1 : ℝ)) Z) *ᵥ v = 0 ↔ Z *ᵥ v = 0 := by
  rw [← proj_support h]
  let P := proj h (nonzeroSpectrum h)
  let T := spectralHom h.eigenvectorUnitary (fun a => (h.eigenvalues a : ℂ)⁻¹)
  have hz : Z * P = Z := by
    conv_lhs => lhs; rw [diag_repr h]
    conv_rhs => rw [diag_repr h]
    unfold P proj
    rw [← map_mul]
    apply congrArg (spectralHom _)
    funext a
    by_cases ha : h.eigenvalues a = 0 <;> simp [mask, nonzeroSpectrum, ha]
  have hp : T * Z = P := by
    conv_lhs => rhs; rw [diag_repr h]
    unfold T P proj
    rw [← map_mul]
    apply congrArg (spectralHom _)
    funext a
    by_cases ha : h.eigenvalues a = 0 <;> simp [mask, nonzeroSpectrum, ha]
  change P *ᵥ v = 0 ↔ Z *ᵥ v = 0
  constructor
  · intro hv
    rw [← hz, ← mulVec_mulVec, hv, mulVec_zero]
  · intro hv
    rw [← hp, ← mulVec_mulVec, hv, mulVec_zero]

theorem compression_sq (h : Z.IsHermitian) (s : Finset A) :
    frobeniusSq (proj h s * Z * proj h s) = ∑ a ∈ s, h.eigenvalues a ^ 2 := by
  let U := h.eigenvectorUnitary
  let d : A → ℂ := fun a => if a ∈ s then (h.eigenvalues a : ℂ) else 0
  have hc : proj h s * Z * proj h s = spectralHom U d := by
    conv_lhs => lhs; rhs; rw [diag_repr h]
    unfold proj
    rw [← map_mul, ← map_mul]
    apply congrArg (spectralHom U)
    funext a
    by_cases ha : a ∈ s <;> simp [mask, d, ha]
  have hd : star d = d := by
    funext a
    by_cases ha : a ∈ s <;> simp [d, ha]
  apply Complex.ofReal_injective
  rw [← trace_gram, hc, ← star_eq_conjTranspose, ← map_star, hd, ← map_mul,
    spectralHom_apply, trace_mul_cycle, unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rw [Complex.ofReal_sum]
  refine (sum_subset (subset_univ s) ?_).symm.trans ?_
  · intro a _ ha
    simp [d, ha]
  · exact sum_congr rfl fun a ha => by simp [d, ha, pow_two]

/-- Enumerate nonzero eigenvalues with multiplicity, even when the rank is zero. -/
abbrev Enumeration (h : Z.IsHermitian) := Fin Z.rank ≃ ↥(nonzeroSpectrum h)

variable {h : Z.IsHermitian}

def values (e : Enumeration h) (i : ℕ) : ℝ :=
  if hi : i < Z.rank then h.eigenvalues (e ⟨i, hi⟩).val else 0

theorem ordered (hZ : Z.PosSemidef) :
    ∃ e : Enumeration hZ.isHermitian, (∀ i < Z.rank, 0 < values e i) ∧
      ∀ i k, i ≤ k → k < Z.rank → values e k ≤ values e i := by
  let b : Enumeration hZ.isHermitian := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, nonzeroSpectrum_card_eq_rank])
  let f := fun i => -hZ.isHermitian.eigenvalues (b i).val
  let e := (Tuple.sort f).trans b
  refine ⟨e, ?_, ?_⟩
  · intro i hi
    rw [values, dif_pos hi]
    exact lt_of_le_of_ne (hZ.eigenvalues_nonneg _) (Ne.symm
      (mem_filter.mp (e ⟨i,hi⟩).property).2)
  · intro i k hik hk
    rw [values, dif_pos hk, values, dif_pos (hik.trans_lt hk)]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f
      (show (⟨i, hik.trans_lt hk⟩ : Fin Z.rank) ≤ ⟨k, hk⟩ from hik))

/-- Inverse numbering. Kernel indices are assigned the out-of-range value rank. -/
def number (e : Enumeration h) (a : A) : ℕ :=
  if ha : a ∈ nonzeroSpectrum h then (e.symm ⟨a, ha⟩).val else Z.rank

def slice (e : Enumeration h) (s : Finset ℕ) : Finset A :=
  (nonzeroSpectrum h).filter fun a => number e a ∈ s

private theorem number_lt (e : Enumeration h) {a : A} (ha : a ∈ nonzeroSpectrum h) :
    number e a < Z.rank := by
  rw [number, dif_pos ha]
  exact Fin.isLt _

private theorem slice_sum (e : Enumeration h) {s : Finset ℕ} (hs : ∀ i ∈ s, i < Z.rank)
    {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ a ∈ slice e s, f (h.eigenvalues a) = ∑ i ∈ s, f (values e i) := by
  refine sum_bij (fun a _ => number e a) (fun a ha => (mem_filter.mp ha).2) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' := (mem_filter.mp ha).1
    have hb' := (mem_filter.mp hb).1
    change number e a = number e b at hab
    simp only [number, dif_pos ha', dif_pos hb'] at hab
    exact congrArg Subtype.val (e.symm.injective (Fin.ext hab))
  · intro i hi
    let x : Fin Z.rank := ⟨i, hs i hi⟩
    have hx : number e (e x).val = i := by
      rw [number, dif_pos (e x).property, Subtype.coe_eta, e.symm_apply_apply]
    exact ⟨(e x).val, mem_filter.mpr ⟨(e x).property, hx.symm ▸ hi⟩, hx⟩
  · intro a ha
    have ha' := (mem_filter.mp ha).1
    rw [values, dif_pos (number_lt e ha')]
    simp [number, ha']

theorem slice_rank (e : Enumeration h) {s : Finset ℕ} (hs : ∀ i ∈ s, i < Z.rank) :
    (proj h (slice e s)).rank = s.card := by
  rw [proj_rank]
  simpa using slice_sum e hs (fun _ => (1 : ℕ))

theorem slice_sq (e : Enumeration h) {s : Finset ℕ} (hs : ∀ i ∈ s, i < Z.rank) :
    frobeniusSq (proj h (slice e s) * Z * proj h (slice e s)) =
      ∑ i ∈ s, values e i ^ 2 := by
  rw [compression_sq]
  exact slice_sum e hs (fun x => x ^ 2)

theorem trace_values (e : Enumeration h) :
    Z.trace = ((∑ i ∈ range Z.rank, values e i : ℝ) : ℂ) := by
  rw [ReflectedEntropy.ReflectedState.trace_eq_sum_eigenvalues h]
  apply congrArg Complex.ofReal
  refine Eq.trans ?_ (slice_sum e (s := range Z.rank) (fun _ hi => mem_range.mp hi) id)
  symm
  apply sum_subset (subset_univ _)
  intro a _ ha
  by_contra hn
  have hnz : a ∈ nonzeroSpectrum h := mem_filter.mpr ⟨mem_univ _, hn⟩
  exact ha (mem_filter.mpr ⟨hnz, mem_range.mpr (number_lt e hnz)⟩)

theorem trace_real_nonneg (hZ : Z.PosSemidef) :
    Z.trace = (Z.trace.re : ℂ) ∧ 0 ≤ Z.trace.re := by
  rw [ReflectedEntropy.ReflectedState.trace_eq_sum_eigenvalues hZ.isHermitian,
    Complex.ofReal_re]
  exact ⟨rfl, sum_nonneg fun a _ => hZ.eigenvalues_nonneg a⟩

/-- A partition of the nonzero eigenvector indices into nonempty pieces. -/
structure Partition (h : Z.IsHermitian) (J : Finset ℕ) (S : ℕ → Finset A) : Prop where
  inhabited : ∀ j ∈ J, (S j).Nonempty
  inside : ∀ j ∈ J, S j ⊆ nonzeroSpectrum h
  unique : ∀ a ∈ nonzeroSpectrum h, ∃! j, j ∈ J ∧ a ∈ S j

variable {J : Finset ℕ} {S : ℕ → Finset A}

theorem Partition.sum_proj (p : Partition h J S) :
    ∑ j ∈ J, proj h (S j) = proj h (nonzeroSpectrum h) := by
  unfold proj
  rw [← map_sum]
  apply congrArg (spectralHom _)
  funext a
  rw [Finset.sum_apply]
  by_cases ha : a ∈ nonzeroSpectrum h
  · obtain ⟨j, ⟨hj, haj⟩, hu⟩ := p.unique a ha
    rw [sum_eq_single_of_mem j hj]
    · simp [mask, ha, haj]
    · intro k hk hkj
      simp [mask, show a ∉ S k from fun hak => hkj (hu k ⟨hk, hak⟩)]
  · rw [sum_eq_zero]
    · simp [mask, ha]
    · intro j hj
      simp [mask, show a ∉ S j from fun haj => ha (p.inside j hj haj)]

theorem Partition.orthogonal (p : Partition h J S) {j k : ℕ}
    (hj : j ∈ J) (hk : k ∈ J) (hne : j ≠ k) :
    proj h (S j) * proj h (S k) = 0 := by
  apply proj_orthogonal
  exact disjoint_left.mpr fun a haj hak =>
    hne ((p.unique a (p.inside j hj haj)).unique ⟨hj, haj⟩ ⟨hk, hak⟩)

private theorem block_lt {m j : ℕ} (hj : j < Nat.clog 2 (m + 1)) :
    ∀ i ∈ block (dyadicCut m) j, i < m :=
  fun _ hi => (mem_Ico.mp hi).2.trans_le ((dyadic_partition m).step j hj).2

theorem dyadic_slices (e : Enumeration h) :
    Partition h (range (Nat.clog 2 (Z.rank + 1)))
      (fun j => slice e (block (dyadicCut Z.rank) j)) := by
  constructor
  · intro j hj
    have hs := (dyadic_count Z.rank).2 j |>.mpr (mem_range.mp hj)
    have hr := slice_rank e (block_lt (mem_range.mp hj))
    rw [proj_rank] at hr
    exact card_pos.mp (hr.symm ▸ card_pos.mpr hs)
  · exact fun _ _ => filter_subset _ _
  · intro a ha
    simpa [slice, ha] using (dyadic_partition Z.rank).unique_block _ (number_lt e ha)

def weight (Z Q : Matrix A A ℂ) : ℝ :=
  Real.sqrt Q.rank * frobeniusNorm (Q * Z * Q)

theorem dyadic_estimate (hZ : Z.PosSemidef) :
    ∃ S : ℕ → Finset A, Partition hZ.isHermitian (range (Nat.clog 2 (Z.rank + 1))) S ∧
      ∑ j ∈ range (Nat.clog 2 (Z.rank + 1)), weight Z (proj hZ.isHermitian (S j)) ≤
        3 * Z.trace.re := by
  obtain ⟨e, hp, hd⟩ := ordered hZ
  refine ⟨_, dyadic_slices e, ?_⟩
  rw [trace_values e, Complex.ofReal_re]
  refine le_trans (le_of_eq ?_) (EntanglementOfPurification.DyadicGrouping.dyadic_grouping_le
    Z.rank (values e) (fun i hi => (hp i hi).le) hd)
  refine sum_congr rfl fun j hj => ?_
  unfold weight frobeniusNorm cost
  rw [slice_rank e (block_lt (mem_range.mp hj)), slice_sq e (block_lt (mem_range.mp hj))]

/-! ## Keeping degenerate eigenspaces intact

For t > 0, a group of size n and squared mass b has cost √n √b ≤
(n t² + b)/(2t), with equality for t = √b / √n. Fix these parameters
for the dyadic groups, then assign each eigenvalue to its cheapest group.
This linear upper bound is additive over eigenvectors. Ties are broken once
per eigenvalue, so even repeated eigenvalues give genuine spectral projections.
-/

private def price (t x : ℝ) : ℝ := (t ^ 2 + x ^ 2) / (2 * t)

private theorem price_sum (h : Z.IsHermitian) (s : Finset A) (t : ℝ) :
    ∑ a ∈ s, price t (h.eigenvalues a) =
      (s.card * t ^ 2 + ∑ a ∈ s, h.eigenvalues a ^ 2) / (2 * t) := by
  unfold price
  rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul]

private theorem price_bound (h : Z.IsHermitian) (s : Finset A) (t : ℝ) (ht : 0 < t) :
    weight Z (proj h s) ≤ ∑ a ∈ s, price t (h.eigenvalues a) := by
  rw [price_sum, weight, proj_rank, frobeniusNorm, compression_sq,
    le_div_iff₀ (by positivity : 0 < 2 * t)]
  let b := ∑ a ∈ s, h.eigenvalues a ^ 2
  have hb : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have he := sq_nonneg (Real.sqrt s.card * t - Real.sqrt b)
  rw [sub_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hb] at he
  change Real.sqrt s.card * Real.sqrt b * (2 * t) ≤ s.card * t ^ 2 + b
  linarith

private theorem tight_price (h : Z.IsHermitian) (s : Finset A) (hs : s.Nonempty)
    (hn : s ⊆ nonzeroSpectrum h) :
    ∃ t : ℝ, 0 < t ∧ weight Z (proj h s) = ∑ a ∈ s, price t (h.eigenvalues a) := by
  let b := ∑ a ∈ s, h.eigenvalues a ^ 2
  have hb : 0 < b := sum_pos (fun a ha => sq_pos_of_ne_zero (mem_filter.mp (hn ha)).2) hs
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  let t := Real.sqrt b / Real.sqrt s.card
  have ht : 0 < t := div_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 hc)
  refine ⟨t, ht, ?_⟩
  rw [price_sum, weight, proj_rank, frobeniusNorm, compression_sq,
    eq_div_iff (by positivity : 2 * t ≠ 0)]
  have he : Real.sqrt s.card * t = Real.sqrt b :=
    mul_div_cancel₀ _ (Real.sqrt_pos.2 hc).ne'
  have he' := congrArg (fun x : ℝ => x ^ 2) he
  dsimp only at he'
  rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hb.le] at he'
  change Real.sqrt s.card * Real.sqrt b * (2 * t) = s.card * t ^ 2 + b
  rw [he']
  calc
    _ = 2 * (Real.sqrt s.card * t) * Real.sqrt b := by ring
    _ = _ := by rw [he, mul_assoc, Real.mul_self_sqrt hb.le, two_mul]

private theorem Partition.sum_over (p : Partition h J S) (f : A → ℝ) :
    ∑ j ∈ J, ∑ a ∈ S j, f a = ∑ a ∈ nonzeroSpectrum h, f a := by
  calc
    _ = ∑ j ∈ J, ∑ a ∈ nonzeroSpectrum h, if a ∈ S j then f a else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_filter]
      congr 1
      ext a
      exact (mem_filter.trans (and_iff_right_of_imp (fun ha => p.inside j hj ha))).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨j, ⟨hj, haj⟩, hu⟩ := p.unique a ha
      rw [sum_eq_single_of_mem j hj, if_pos haj]
      intro k hk hkj
      exact if_neg fun hak => hkj (hu k ⟨hk, hak⟩)

private def fiber (h : Z.IsHermitian) (g : ℝ → ℕ) (j : ℕ) : Finset A :=
  (nonzeroSpectrum h).filter fun a => g (h.eigenvalues a) = j

private theorem regroup (p : Partition h J S) :
    ∃ (K : Finset ℕ) (g : ℝ → ℕ), K ⊆ J ∧ Partition h K (fiber h g) ∧
      ∑ j ∈ K, weight Z (proj h (fiber h g j)) ≤ ∑ j ∈ J, weight Z (proj h (S j)) := by
  classical
  have ht : ∀ j, ∃ t : ℝ, 0 < t ∧ (j ∈ J →
      weight Z (proj h (S j)) = ∑ a ∈ S j, price t (h.eigenvalues a)) := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨t, ht, he⟩ := tight_price h (S j) (p.inhabited j hj) (p.inside j hj)
      exact ⟨t, ht, fun _ => he⟩
    · exact ⟨1, one_pos, fun hj' => (hj hj').elim⟩
  choose t ht he using ht
  have hmin : ∀ x : ℝ, ∃ k : ℕ, ∀ j ∈ J, k ∈ J ∧ price (t k) x ≤ price (t j) x := by
    intro x
    by_cases hj : J.Nonempty
    · obtain ⟨k, hk, hle⟩ := J.exists_min_image (fun j => price (t j) x) hj
      exact ⟨k, fun j hj' => ⟨hk, hle j hj'⟩⟩
    · exact ⟨0, fun j hj' => (hj ⟨j, hj'⟩).elim⟩
  choose g hg using hmin
  let K := J.filter fun j => (fiber h g j).Nonempty
  have q : Partition h K (fiber h g) := by
    constructor
    · exact fun _ hj => (mem_filter.mp hj).2
    · exact fun _ _ => filter_subset _ _
    · intro a ha
      obtain ⟨j, ⟨hj, _⟩, _⟩ := p.unique a ha
      have hm : a ∈ fiber h g (g (h.eigenvalues a)) := mem_filter.mpr ⟨ha, rfl⟩
      exact ⟨_, ⟨mem_filter.mpr ⟨(hg _ j hj).1, ⟨a, hm⟩⟩, hm⟩,
        fun k hk => (mem_filter.mp hk.2).2.symm⟩
  refine ⟨K, g, filter_subset _ _, q, ?_⟩
  let f := fun a => price (t (g (h.eigenvalues a))) (h.eigenvalues a)
  calc
    _ ≤ ∑ j ∈ K, ∑ a ∈ fiber h g j, f a := by
      refine sum_le_sum fun j _ => (price_bound h _ _ (ht j)).trans_eq ?_
      refine sum_congr rfl fun a ha => ?_
      unfold f
      rw [(mem_filter.mp ha).2]
    _ = ∑ j ∈ J, ∑ a ∈ S j, f a := (q.sum_over f).trans (p.sum_over f).symm
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      rw [he j hj]
      exact sum_le_sum fun a _ => (hg _ j hj).2

/-- Indicator of a fiber, excluding zero even if it shares a label. -/
def indicator (g : ℝ → ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  if x ≠ 0 ∧ g x = j then 1 else 0

private theorem fiber_cfc (h : Z.IsHermitian) (g : ℝ → ℕ) (j : ℕ) :
    proj h (fiber h g j) = cfc (indicator g j) Z := by
  conv_rhs => arg 2; rw [diag_repr h]
  rw [cfc_spectralHom]
  unfold proj
  congr 1
  funext a
  simp [mask, fiber, nonzeroSpectrum, indicator, apply_ite Complex.ofReal]

/-- Rank-sensitive grouping by whole eigenspaces. For Z = 0 the count forces J = ∅. -/
theorem matrix_grouping (hZ : Z.PosSemidef) :
    ∃ (J : Finset ℕ) (Q : ℕ → Matrix A A ℂ) (g : ℝ → ℕ),
      J.card ≤ Nat.clog 2 (Z.rank + 1) ∧
      (∀ j ∈ J, Q j ≠ 0 ∧ (Q j).IsHermitian ∧ Q j * Q j = Q j ∧
        Commute (Q j) Z ∧ Q j = cfc (indicator g j) Z) ∧
      (∀ j ∈ J, ∀ k ∈ J, j ≠ k → Q j * Q k = 0) ∧
      (∑ j ∈ J, Q j) = cfc (fun x : ℝ => if x = 0 then 0 else (1 : ℝ)) Z ∧
      ∑ j ∈ J, Real.sqrt (Q j).rank * frobeniusNorm (Q j * Z * Q j) ≤
        3 * Z.trace.re := by
  obtain ⟨S, p, hcost⟩ := dyadic_estimate hZ
  obtain ⟨K, g, hK, q, hle⟩ := regroup p
  let h := hZ.isHermitian
  refine ⟨K, fun j => proj h (fiber h g j), g, (card_le_card hK).trans_eq (card_range _),
    ?_, fun _ hj _ hk hne => q.orthogonal hj hk hne,
    q.sum_proj.trans (proj_support h), hle.trans hcost⟩
  intro j hj
  refine ⟨?_, proj_hermitian h _, proj_idem h _, proj_commute h _, fiber_cfc h g j⟩
  intro hz
  change proj h (fiber h g j) = 0 at hz
  have hp : 0 < (fiber h g j).card := card_pos.mpr (q.inhabited j hj)
  rw [← proj_rank h, hz, Matrix.rank_zero] at hp
  exact (lt_irrefl 0) hp

omit [DecidableEq A] in
/-- Any family satisfying the count bound for the zero matrix is empty. -/
theorem empty_of_zero (hz : Z = 0) (hc : J.card ≤ Nat.clog 2 (Z.rank + 1)) :
    J = ∅ := by
  simpa [hz, Matrix.rank_zero] using hc

#print axioms proj_support
#print axioms support_kernel
#print axioms trace_real_nonneg
#print axioms empty_of_zero
#print axioms slice_rank
#print axioms slice_sq
#print axioms trace_values
#print axioms dyadic_estimate
#print axioms matrix_grouping

end
end EntanglementOfPurification.MatrixGrouping
