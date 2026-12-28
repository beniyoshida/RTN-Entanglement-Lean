import CenteredNetworkAmputation
import ThreeBoundarySewing
import NetworkRankFactorization

/-! # Actual cut factorization of amputated double graph contractions

The edge variables are paired ket/bra indices. A graph tensor contraction
whose active vertices lie on two sides factors through the actual paired
indices on edges joining the two active sides.
-/
namespace ReflectedEntropy.CenteredNetworkGraphRank
noncomputable section
open Equiv TensorContractions CenteredNetworkWick CenteredNetworkAmputation ThreeBoundarySewing

open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {V E A B : Type*} [Fintype V] [Fintype E]

/-- A paired edge variable has one actual ket and one actual bra index. -/
abbrev EdgePair (d : E → ℕ) (e : E) := Fin (d e) × Fin (d e)

/-- An edge is incident to an active left vertex. -/
def leftIncident (ends : E → V × V) (active side : V → Bool) (e : E) : Prop :=
  (active (ends e).1 = true ∧ side (ends e).1 = true) ∨
  (active (ends e).2 = true ∧ side (ends e).2 = true)

/-- An edge is incident to an active right vertex. -/
def rightIncident (ends : E → V × V) (active side : V → Bool) (e : E) : Prop :=
  (active (ends e).1 = true ∧ side (ends e).1 ≠ true) ∨
  (active (ends e).2 = true ∧ side (ends e).2 ≠ true)

/-- The genuine variable grouping: seam variables touch both active sides;
right variables touch only the right side; all other variables go left. -/
def edgeRegion (ends : E → V × V) (active side : V → Bool) (e : E) : Triway.Region :=
  if leftIncident ends active side e ∧ rightIncident ends active side e then .C
  else if rightIncident ends active side e then .B else .A

/-- The actual internal cut consists precisely of active left/right edges. -/
def seam (ends : E → V × V) (active side : V → Bool) : Finset E :=
  Finset.univ.filter (fun e => leftIncident ends active side e ∧ rightIncident ends active side e)

@[simp] theorem edgeRegion_eq_C_iff (ends : E → V × V) (active side : V → Bool) (e : E) :
    edgeRegion ends active side e = .C ↔ e ∈ seam ends active side := by
  simp only [edgeRegion, seam, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp_all

/-- A left active local tensor never uses a right-only edge variable. -/
theorem left_leg_not_B (ends : E → V × V) (active side : V → Bool) (v : V)
    (ha : active v = true) (hs : side v = true) (h : EndpointLeg ends v) :
    edgeRegion ends active side h.val.1 ≠ .B := by
  have hl : leftIncident ends active side h.val.1 := by
    unfold leftIncident
    have H := h.property
    cases hh : h.val.2 <;> simp only [EndpointLeg, hh, Bool.false_eq_true, ↓reduceIte] at H
    · exact Or.inl ⟨by simpa [H] using ha, by simpa [H] using hs⟩
    · exact Or.inr ⟨by simpa [H] using ha, by simpa [H] using hs⟩
  unfold edgeRegion
  split_ifs <;> simp_all

/-- A right active local tensor never uses a left-only edge variable. -/
theorem right_leg_not_A (ends : E → V × V) (active side : V → Bool) (v : V)
    (ha : active v = true) (hs : side v ≠ true) (h : EndpointLeg ends v) :
    edgeRegion ends active side h.val.1 ≠ .A := by
  have hr : rightIncident ends active side h.val.1 := by
    unfold rightIncident
    have H := h.property
    cases hh : h.val.2 <;> simp only [EndpointLeg, hh, Bool.false_eq_true, ↓reduceIte] at H
    · exact Or.inl ⟨by simpa [H] using ha, by simpa [H] using hs⟩
    · exact Or.inr ⟨by simpa [H] using ha, by simpa [H] using hs⟩
  unfold edgeRegion
  split_ifs <;> simp_all

/-- Every actual seam edge has two active endpoints. -/
theorem seam_active_endpoints (ends : E → V × V) (active side : V → Bool) (e : E)
    (he : edgeRegion ends active side e = .C) :
    active (ends e).1 = true ∧ active (ends e).2 = true := by
  have H := (edgeRegion_eq_C_iff ends active side e).mp he
  simp only [seam, Finset.mem_filter, Finset.mem_univ, true_and] at H
  rcases H with ⟨hl, hr⟩
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact False.elim (hr.2 hl.2)
  · exact ⟨hl.1, hr.1⟩
  · exact ⟨hr.1, hl.1⟩
  · exact False.elim (hr.2 hl.2)

/-- The paired indices local to a vertex. -/
def pairedLocal (ends : E → V × V) (d : E → ℕ) (v : V)
    (q : (e : E) → EdgePair d e) : (h : EndpointLeg ends v) → EdgePair d h.val.1 :=
  fun h => q h.val.1

/-- Altering only right-only variables leaves every actual left local tensor
index unchanged. -/
theorem left_local_assemble (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (v : V) (ha : active v = true) (hs : side v = true)
    (l : AIndex (edgeRegion ends active side) (EdgePair d))
    (r r' : BIndex (edgeRegion ends active side) (EdgePair d))
    (c : CIndex (edgeRegion ends active side) (EdgePair d)) :
    pairedLocal ends d v (assembleABC (edgeRegion ends active side) ((l, r), c)) =
      pairedLocal ends d v (assembleABC (edgeRegion ends active side) ((l, r'), c)) := by
  funext h
  unfold pairedLocal assembleABC
  split <;> rename_i he
  · rfl
  · exact False.elim (left_leg_not_B ends active side v ha hs h he)
  · rfl

/-- Altering only left-only variables leaves every actual right local tensor
index unchanged. -/
theorem right_local_assemble (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (v : V) (ha : active v = true) (hs : side v ≠ true)
    (l l' : AIndex (edgeRegion ends active side) (EdgePair d))
    (r : BIndex (edgeRegion ends active side) (EdgePair d))
    (c : CIndex (edgeRegion ends active side) (EdgePair d)) :
    pairedLocal ends d v (assembleABC (edgeRegion ends active side) ((l, r), c)) =
      pairedLocal ends d v (assembleABC (edgeRegion ends active side) ((l', r), c)) := by
  funext h
  unfold pairedLocal assembleABC
  split <;> rename_i he
  · exact False.elim (right_leg_not_A ends active side v ha hs h he)
  · rfl
  · rfl

/-- The genuine edge identity left by inactive-vertex amputation. -/
def edgeWeight (ends : E → V × V) (d : E → ℕ) (active : V → Bool)
    (e : E) (q : EdgePair d e) : ℂ :=
  if active (ends e).1 = true ∧ active (ends e).2 = true then 1 else delta q.1 q.2

/-- An internal paired seam is unaffected by inactive-vertex identities. -/
theorem seam_edgeWeight (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (e : E) (he : edgeRegion ends active side e = .C) (q : EdgePair d e) :
    edgeWeight ends d active e q = 1 := by
  exact if_pos (seam_active_endpoints ends active side e he)

/-- The left active vertex product of actual local paired-index tensors. -/
def leftProduct (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (L : (v : V) → A → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ)
    (a : A) (q : (e : E) → EdgePair d e) : ℂ :=
  ∏ v : {v : V // active v = true}, if side v.val = true then
    L v.val a (pairedLocal ends d v.val q) else 1

/-- The right active vertex product of actual local paired-index tensors. -/
def rightProduct (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (R : (v : V) → B → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ)
    (b : B) (q : (e : E) → EdgePair d e) : ℂ :=
  ∏ v : {v : V // active v = true}, if side v.val = true then 1 else
    R v.val b (pairedLocal ends d v.val q)

/-- The actual finite contraction after inactive identity amputation. -/
def amputatedMatrix (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (L : (v : V) → A → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ)
    (R : (v : V) → B → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ) : Matrix A B ℂ :=
  fun a b => ∑ q : (e : E) → EdgePair d e,
    leftProduct ends d active side L a q * rightProduct ends d active side R b q *
      ∏ e, edgeWeight ends d active e (q e)

/-- Actual left contraction factors depend only on left and seam indices. -/
theorem leftProduct_assemble (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (L : (v : V) → A → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ) (a : A)
    (l : AIndex (edgeRegion ends active side) (EdgePair d))
    (r r' : BIndex (edgeRegion ends active side) (EdgePair d))
    (c : CIndex (edgeRegion ends active side) (EdgePair d)) :
    leftProduct ends d active side L a (assembleABC (edgeRegion ends active side) ((l, r), c)) =
      leftProduct ends d active side L a (assembleABC (edgeRegion ends active side) ((l, r'), c)) := by
  unfold leftProduct
  apply Finset.prod_congr rfl
  intro v _
  by_cases hs : side v.val = true
  · simp only [hs, if_true]
    rw [left_local_assemble ends d active side v.val v.property hs l r r' c]
  · simp [hs]

/-- Actual right contraction factors depend only on right and seam indices. -/
theorem rightProduct_assemble (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (R : (v : V) → B → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ) (b : B)
    (l l' : AIndex (edgeRegion ends active side) (EdgePair d))
    (r : BIndex (edgeRegion ends active side) (EdgePair d))
    (c : CIndex (edgeRegion ends active side) (EdgePair d)) :
    rightProduct ends d active side R b (assembleABC (edgeRegion ends active side) ((l, r), c)) =
      rightProduct ends d active side R b (assembleABC (edgeRegion ends active side) ((l', r), c)) := by
  unfold rightProduct
  apply Finset.prod_congr rfl
  intro v _
  by_cases hs : side v.val = true
  · simp only [hs, if_true]
  · simp [hs]
    rw [right_local_assemble ends d active side v.val v.property hs l l' r c]

/-- All amputated edge identities assigned to the left variable group. -/
def leftWeights (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (q : (e : E) → EdgePair d e) : ℂ :=
  ∏ e, if edgeRegion ends active side e = .A then edgeWeight ends d active e (q e) else 1

/-- All amputated edge identities assigned to the right variable group. -/
def rightWeights (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (q : (e : E) → EdgePair d e) : ℂ :=
  ∏ e, if edgeRegion ends active side e = .B then edgeWeight ends d active e (q e) else 1

/-- Actual edge weights split between the two sides, with seam weight one. -/
theorem edgeWeights_split (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (q : (e : E) → EdgePair d e) :
    (∏ e, edgeWeight ends d active e (q e)) =
      leftWeights ends d active side q * rightWeights ends d active side q := by
  unfold leftWeights rightWeights
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  cases he : edgeRegion ends active side e
  · simp
  · simp
  · simp [seam_edgeWeight ends d active side e he]

/-- Changing right-only variables leaves the actual left edge weights fixed. -/
theorem leftWeights_assemble (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (l : AIndex (edgeRegion ends active side) (EdgePair d))
    (r r' : BIndex (edgeRegion ends active side) (EdgePair d))
    (c : CIndex (edgeRegion ends active side) (EdgePair d)) :
    leftWeights ends d active side (assembleABC (edgeRegion ends active side) ((l, r), c)) =
      leftWeights ends d active side (assembleABC (edgeRegion ends active side) ((l, r'), c)) := by
  unfold leftWeights
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : edgeRegion ends active side e = .A
  · simp only [he, if_true, assembleABC]
    split <;> simp_all
  · simp only [he, if_false]

/-- Changing left-only variables leaves the actual right edge weights fixed. -/
theorem rightWeights_assemble (ends : E → V × V) (d : E → ℕ) (active side : V → Bool)
    (l l' : AIndex (edgeRegion ends active side) (EdgePair d))
    (r : BIndex (edgeRegion ends active side) (EdgePair d))
    (c : CIndex (edgeRegion ends active side) (EdgePair d)) :
    rightWeights ends d active side (assembleABC (edgeRegion ends active side) ((l, r), c)) =
      rightWeights ends d active side (assembleABC (edgeRegion ends active side) ((l', r), c)) := by
  unfold rightWeights
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : edgeRegion ends active side e = .B
  · simp only [he, if_true, assembleABC]
    split <;> simp_all
  · simp only [he, if_false]

/-- A concrete dummy paired assignment exists when each bond dimension is
positive; the locality lemmas prove that its unused coordinates do not matter. -/
def zeroPair (d : E → ℕ) (hd : ∀ e, 0 < d e) (e : E) : EdgePair d e :=
  (⟨0, hd e⟩, ⟨0, hd e⟩)

/-- Actual left cut tensor, obtained by summing all left-only paired indices. -/
def leftCutMatrix (ends : E → V × V) (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (active side : V → Bool)
    (L : (v : V) → A → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ) :
    Matrix A (CIndex (edgeRegion ends active side) (EdgePair d)) ℂ :=
  fun a c => ∑ l : AIndex (edgeRegion ends active side) (EdgePair d),
    let q := assembleABC (edgeRegion ends active side) ((l, fun e => zeroPair d hd e.val), c)
    leftProduct ends d active side L a q * leftWeights ends d active side q

/-- Actual right cut tensor, obtained by summing all right-only paired indices. -/
def rightCutMatrix (ends : E → V × V) (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (active side : V → Bool)
    (R : (v : V) → B → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ) :
    Matrix (CIndex (edgeRegion ends active side) (EdgePair d)) B ℂ :=
  fun c b => ∑ r : BIndex (edgeRegion ends active side) (EdgePair d),
    let q := assembleABC (edgeRegion ends active side) (((fun e => zeroPair d hd e.val), r), c)
    rightProduct ends d active side R b q * rightWeights ends d active side q

/-- Genuine graph cut factorization through paired seam variables. The
factorization is derived from the actual finite contraction. -/
theorem amputatedMatrix_eq_mul (ends : E → V × V) (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (active side : V → Bool)
    (L : (v : V) → A → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ)
    (R : (v : V) → B → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ) :
    amputatedMatrix ends d active side L R =
      leftCutMatrix ends d hd active side L * rightCutMatrix ends d hd active side R := by
  ext a b
  unfold amputatedMatrix
  rw [Matrix.mul_apply]
  unfold leftCutMatrix rightCutMatrix
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  let f : ((e : E) → EdgePair d e) → ℂ := fun q =>
    leftProduct ends d active side L a q * rightProduct ends d active side R b q *
      ∏ e, edgeWeight ends d active e (q e)
  have HS := Equiv.sum_comp (boundaryEquiv (edgeRegion ends active side) (EdgePair d)) f
  refine Eq.trans HS.symm ?_
  dsimp only [f, boundaryEquiv]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro l _
  dsimp only
  change leftProduct ends d active side L a (assembleABC (edgeRegion ends active side) ((l, r), c)) *
    rightProduct ends d active side R b (assembleABC (edgeRegion ends active side) ((l, r), c)) *
    (∏ e, edgeWeight ends d active e (assembleABC (edgeRegion ends active side) ((l, r), c) e)) = _
  rw [edgeWeights_split ends d active side]
  rw [leftProduct_assemble ends d active side L a l r (fun e => zeroPair d hd e.val) c]
  rw [rightProduct_assemble ends d active side R b l (fun e => zeroPair d hd e.val) r c]
  rw [leftWeights_assemble ends d active side l r (fun e => zeroPair d hd e.val) c]
  rw [rightWeights_assemble ends d active side l (fun e => zeroPair d hd e.val) r c]
  ring

/-- The actual intermediate dimension is the product of squared bond
dimensions on the internal cut. -/
theorem seamIndex_card (ends : E → V × V) (d : E → ℕ) (active side : V → Bool) :
    Fintype.card (CIndex (edgeRegion ends active side) (EdgePair d)) =
      ∏ e ∈ seam ends active side, d e ^ 2 := by
  simp only [CIndex, Fintype.card_pi, EdgePair, Fintype.card_prod, Fintype.card_fin, pow_two]
  exact (Finset.prod_subtype (seam ends active side)
    (fun e => (edgeRegion_eq_C_iff ends active side e).symm) (fun e => d e * d e)).symm

/-- Actual amputated graph contractions obey the internal-cut rank bound,
with no assumed factorization or assumed rank estimate. -/
theorem amputatedMatrix_rank [Fintype B] (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (active side : V → Bool)
    (L : (v : V) → A → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ)
    (R : (v : V) → B → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ) :
    (amputatedMatrix ends d active side L R).rank ≤
      ∏ e ∈ seam ends active side, d e ^ 2 := by
  rw [amputatedMatrix_eq_mul ends d hd active side L R, ← seamIndex_card ends d active side]
  exact NetworkRankFactorization.rank_factorization_le _ _

/-- The same genuine rank bound with the physical power-law dimensions. -/
theorem amputatedMatrix_rank_flat [Fintype B] (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (active side : V → Bool)
    (L : (v : V) → A → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ)
    (R : (v : V) → B → ((h : EndpointLeg ends v) → EdgePair d h.val.1) → ℂ)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e) :
    ((amputatedMatrix ends d active side L R).rank : ℝ) ≤
      χ ^ (2 * ∑ e ∈ seam ends active side, w e) := by
  rw [← NetworkRankFactorization.pairedSeam_card_flat (seam ends active side) d w χ hχ hflat,
    NetworkRankFactorization.pairedSeam_card]
  exact_mod_cast amputatedMatrix_rank ends d hd active side L R

#print axioms seamIndex_card
#print axioms amputatedMatrix_rank
#print axioms amputatedMatrix_rank_flat
#print axioms edgeWeights_split
#print axioms leftWeights_assemble
#print axioms rightWeights_assemble
#print axioms amputatedMatrix_eq_mul
#print axioms left_local_assemble
#print axioms right_local_assemble
#print axioms seam_edgeWeight
#print axioms leftProduct_assemble
#print axioms rightProduct_assemble
#print axioms seam_active_endpoints
#print axioms edgeRegion_eq_C_iff
#print axioms left_leg_not_B
#print axioms right_leg_not_A
end
end ReflectedEntropy.CenteredNetworkGraphRank
