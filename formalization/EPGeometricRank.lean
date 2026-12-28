import EPWedgeState
import EPEntropyLowerBound
import OrdinaryNetworkVonNeumann
import GramTraceDistance

/-! A single copy of the normalized inside map across AA' : BB'. -/
namespace EntanglementOfPurification.Geometric
noncomputable section
open Matrix ReflectedEntropy Lemma4 Schmidt
open TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramBoundaryCoordinates CutGramCardinality CutGramFactorization
  CutGramGroupedEffective CutGramEffectiveNetwork CutGramPhysicalEffective
  ThreeBoundarySewing NetworkBoundaryReindex GraphBoundarySewing CenteredNetworkPhysicalRank
  NetworkComponentGeometry NetworkTerminalGeometry NetworkFiniteOptimization
  NetworkReplicaDualEnsemble UnequalReplicaEnsemble FiniteCutGap RegionRestriction
  ReflectedState EntropyContinuity GramTraceDistance
open CenteredNetworkGraphRank (seam leftIncident rightIncident)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

section Entropy
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq I] (M : Matrix (X × Y) (I × J) ℂ)

theorem entropy_rank (hn : frobeniusSq M = 1) :
    vonNeumannEntropy (aaMarginal M) ≤ Real.log ((cutMatrix M).rank : ℝ) := by
  rw [entropy_eq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    DensityEntropy.spectralEntropy_le_log_card Finset.univ (prob M)
      (fun i _ => prob_pos M i) (prob_sum hn)

theorem normalized_sq (hm : M ≠ 0) : frobeniusSq (normalizedCoefficient M) = 1 := by
  have h := normalizedCoefficient_frobeniusNorm M hm
  exact (Real.sq_sqrt (frobeniusSq_nonneg (normalizedCoefficient M))).symm.trans
    ((congrArg (fun t : ℝ => t^2) h).trans (one_pow _))

theorem normalized_rank :
    (cutMatrix (normalizedCoefficient M)).rank ≤ (cutMatrix M).rank :=
  OrdinaryNetworkVonNeumann.rank_smul_le
    (((SchattenInequalities.frobeniusNorm M)⁻¹ : ℝ) : ℂ) (cutMatrix M)

theorem normalized_entropy (hm : M ≠ 0) (D Γ : ℝ) (hD : 0 < D)
    (hr : ((cutMatrix M).rank : ℝ) ≤ D ^ Γ) :
    vonNeumannEntropy (aaMarginal (normalizedCoefficient M)) ≤ Γ * Real.log D := by
  have hn := normalized_sq M hm
  have hp : 0 < (cutMatrix (normalizedCoefficient M)).rank := by
    by_contra! hz
    have h := prob_sum hn
    haveI : IsEmpty (Fin (cutMatrix (normalizedCoefficient M)).rank) :=
      ⟨fun i => (Nat.not_lt_of_ge (Nat.zero_le i.val)) (i.isLt.trans_le hz)⟩
    simp at h
  rw [← Real.log_rpow hD]
  exact (entropy_rank _ hn).trans (Real.log_le_log (by exact_mod_cast hp)
    ((Nat.cast_le.mpr (normalized_rank M)).trans hr))
end Entropy

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (u W Z : V → Bool)

/-- The unique endpoint of an outer-cut edge belonging to W. -/
def insideEnd (e : CrossEdge a W) : V :=
  if W (a e.val).1 then (a e.val).1 else (a e.val).2

theorem insideEnd_mem (e : CrossEdge a W) : W (insideEnd a W e) = true := by
  have h := e.property
  cases hl : W (a e.val).1 <;> cases hr : W (a e.val).2 <;>
    simp_all [insideEnd]

def lifted : HalfVertex a W → Bool :=
  Sum.elim (fun v => Z v.val) (fun e => Z (insideEnd a W e))

abbrev Leg (s : Bool) := {e : CrossEdge a W // Z (insideEnd a W e) = s}
abbrev Anc (s : Bool) := (e : Leg a W Z s) → Fin (d e.val.val)

def splitLegs : Anc a d W Z true × Anc a d W Z false ≃
    ((e : CrossEdge a W) → Fin (d e.val)) where
  toFun p e := if h : Z (insideEnd a W e) = true then p.1 ⟨e,h⟩
    else p.2 ⟨e,by simpa using h⟩
  invFun k := (fun e => k e.val, fun e => k e.val)
  left_inv p := by
    apply Prod.ext <;> funext e <;> simp [e.property]
  right_inv k := by funext e; simp

def ancillaryEquiv : Anc a d W Z true × Anc a d W Z false ≃ HalfInput a d u W :=
  (splitLegs a d W Z).trans (inputEquiv a d u W).symm

theorem anc_card (s : Bool) :
    Fintype.card (Anc a d W Z s) = ∏ e : Leg a W Z s, d e.val.val := by
  simp only [Anc, Fintype.card_pi, Fintype.card_fin]

theorem anc_product :
    Fintype.card (Anc a d W Z true) * Fintype.card (Anc a d W Z false) =
      Fintype.card (HalfInput a d u W) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (ancillaryEquiv a d u W Z)

theorem anc_dimension :
    ((Fintype.card (Anc a d W Z true) * Fintype.card (Anc a d W Z false) : ℕ) : ℝ) =
      CutGramMoment.cutDimension a d W := by
  rw [← Fintype.card_prod, Fintype.card_congr (splitLegs a d W Z),
    CutGramNormalization.original_cutDimension, Fintype.card_pi]
  simp

local notation "H" => halfEnds a W
local notation "Dₕ" => wedgeDim a d W
local notation "Zₕ" => lifted a W Z
local notation "Sₕ" => edgeRegion H Zₕ

theorem crossing_iff (e : HalfEdge a W) :
    Sₕ e = .C ↔ e.val ∈ seam a W Z := by
  rw [edgeRegion_C_iff]
  have he := e.property
  cases h : W (a e.val).1 <;> cases k : W (a e.val).2 <;>
    cases i : Z (a e.val).1 <;> cases j : Z (a e.val).2 <;>
    simp_all [halfEnds, halfTail, halfHead, lifted, insideEnd, seam, leftIncident, rightIncident]

def crossingEquiv : {e : HalfEdge a W // Sₕ e = .C} ≃ ↥(seam a W Z) where
  toFun e := ⟨e.val.val, (crossing_iff a W Z e.val).mp e.property⟩
  invFun e := by
    have h := (CenteredNetworkGraphRank.edgeRegion_eq_C_iff a W Z e.val).mpr e.property
    have hp := CenteredNetworkGraphRank.seam_active_endpoints a W Z e.val h
    exact ⟨⟨e.val,Or.inl hp.1⟩,(crossing_iff a W Z _).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Channel := CIndex Sₕ (fun e => Fin (Dₕ e))

theorem channel_card :
    Fintype.card (Channel a d W Z) = ∏ e ∈ seam a W Z, d e := by
  unfold Channel CIndex
  rw [Fintype.card_pi, Finset.prod_subtype (seam a W Z) (fun _ => Iff.rfl) d]
  exact Fintype.prod_equiv (crossingEquiv a W Z) _ _ (fun _ => Fintype.card_fin _)


section Splitting
variable {X Y : Type*}

/-- A single assignment of seam indices is shared between two contractions. -/
def Factors (K : Type*) [Fintype K] (T : Matrix X Y ℂ) : Prop :=
  ∃ (L : Matrix X K ℂ) (R : Matrix K Y ℂ), T = L * R

theorem Factors.rank_bound {K : Type*} [Fintype K] [Fintype Y]
    {T : Matrix X Y ℂ} (hf : Factors K T) : T.rank ≤ Fintype.card K := by
  obtain ⟨L,R,rfl⟩ := hf
  exact NetworkRankFactorization.rank_factorization_le L R

private theorem change_enum {K : Type*} (f g : Fintype K) {T : Matrix X Y ℂ}
    (h : @Factors X Y K f T) : @Factors X Y K g T := by
  cases Subsingleton.elim f g
  exact h

private theorem factor_open (x : Sample a d) (s : ℂ) (b : X → Y → Boundary a d u)
    (x₀ : X) (y₀ : Y)
    (hb : ∀ i j i' j' (t : Terminal u),
      (Z t.val = true → i = i') → (Z t.val = false → j = j') →
        b i j t = b i' j' t) :
    Factors (CIndex (edgeRegion a Z) (fun e => Fin (d e)))
      (fun i j => s * openAmplitude a d u x (b i j) : Matrix X Y ℂ) := by
  refine ⟨fun i k => s * leftAmplitude a d u Z x (b i y₀) k,
    fun k j => rightAmplitude a d u Z x (b x₀ j) k, ?_⟩
  ext i j
  rw [Matrix.mul_apply, openAmplitude_cut_factorization a d u Z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hl : leftAmplitude a d u Z x (b i j) k = leftAmplitude a d u Z x (b i y₀) k := by
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.prod_congr rfl
    intro v _
    unfold vertexFactor
    split
    · rfl
    · rename_i hv
      rw [hb i j i y₀ ⟨v.val,hv⟩ (fun _ => rfl)
        (fun h => False.elim (Bool.false_ne_true (h.symm.trans v.property)))]
  have hr : rightAmplitude a d u Z x (b i j) k = rightAmplitude a d u Z x (b x₀ j) k := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.prod_congr rfl
    intro v _
    unfold vertexFactor
    split
    · rfl
    · rename_i hv
      rw [hb i j x₀ j ⟨v.val,hv⟩
        (fun h => False.elim (Bool.false_ne_true (v.property.symm.trans h))) (fun _ => rfl)]
  rw [hl, hr, mul_assoc]
end Splitting

section Rows
variable (r : Terminal u → Triway.Region) (hs : ∀ t, W t.val = retainRegion r t)
local notation "T" => fun t => LocalIndex a d (Subtype.val t)
local notation "X" => (AIndex r T × Anc a d W Z true)
local notation "Y" => (BIndex r T × Anc a d W Z false)

def labels (i : X) (j : Y) : Boundary H Dₕ (halfBulk a u W) :=
  assemble (halfCut a u W) (ancillaryEquiv a d u W Z (i.2,j.2))
    (outputGroupedEquiv a d u W r hs (i.1,j.1))

theorem labels_local (hc : TerminalCompatibility u W Z r)
    (i : X) (j : Y) (i' : X) (j' : Y) (t : Terminal (halfBulk a u W))
    (hl : Zₕ t.val = true → i = i') (hr : Zₕ t.val = false → j = j') :
    labels a d u W Z r hs i j t = labels a d u W Z r hs i' j' t := by
  rcases t with ⟨v,hv⟩
  cases v with
  | inr e =>
    change Z (insideEnd a W e) = true → _ at hl
    change Z (insideEnd a W e) = false → _ at hr
    change (inputLocalEquiv a d W e).symm (splitLegs a d W Z (i.2,j.2) e) =
      (inputLocalEquiv a d W e).symm (splitLegs a d W Z (i'.2,j'.2) e)
    cases h : Z (insideEnd a W e) with
    | true => simp [splitLegs, h, hl h]
    | false => simp [splitLegs, h, hr h]
  | inl v =>
    let p : Terminal u := ⟨v.val,hv⟩
    let q : {t : Terminal u // retainRegion r t = true} :=
      ⟨p,(hs p).symm.trans v.property⟩
    change Z p.val = true → _ at hl
    change Z p.val = false → _ at hr
    change (CutGramCoordinates.halfLocalEquiv a d W v).symm
      (retainedEquiv r T (i.1,j.1) q) = (CutGramCoordinates.halfLocalEquiv a d W v).symm
      (retainedEquiv r T (i'.1,j'.1) q)
    apply congrArg
    dsimp only [retainedEquiv, Equiv.coe_fn_mk]
    split <;> rename_i h
    · rw [hl (hc.leftA p h)]
    · rw [hr (hc.rightB p h)]
    · exact False.elim (Bool.false_ne_true ((hc.inactiveC p h).symm.trans v.property))

theorem split_half (hc : TerminalCompatibility u W Z r) (hd : ∀ e, 0 < d e)
    (x : Sample a d) :
    Factors (Channel a d W Z)
      (Schmidt.cutMatrix ((halfMap a d u W x).submatrix
        (outputGroupedEquiv a d u W r hs) (ancillaryEquiv a d u W Z))) := by
  let i : X := (fun _ h => ⟨0,hd _⟩, fun _ => ⟨0,hd _⟩)
  let j : Y := (fun _ h => ⟨0,hd _⟩, fun _ => ⟨0,hd _⟩)
  have hf := factor_open H Dₕ (halfBulk a u W) Zₕ (halfTensors a d W x)
    (halfScalar a d u W : ℂ) (labels a d u W Z r hs) i j
    (labels_local a d u W Z r hs hc)
  exact change_enum _ _ hf
end Rows

section Network
variable (w : E → ℝ) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "b₀" => outerBoundary A B C
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "Γ₀" => internalMinimum a w A B W₀
variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U))
  (x : Sample a d)

/-- Only the columns are regrouped. The scalar already belongs to insideMap. -/
def wedgeState :=
  (insideMap a d A B C U hu x).submatrix id (ancillaryEquiv a d u₀ W₀ Z)

local notation "M₀" => wedgeState a d Z A B C U hu x

theorem wedge_entry (i : AIndex r₀ (fun t => LocalIndex a d t.val) × Anc a d W₀ Z true)
    (j : BIndex r₀ (fun t => LocalIndex a d t.val) × Anc a d W₀ Z false) :
    Schmidt.cutMatrix M₀ i j =
      (halfScalar a d u₀ W₀ : ℂ) *
        openAmplitude (halfEnds a W₀) (wedgeDim a d W₀) (halfBulk a u₀ W₀)
          (halfTensors a d W₀ x)
          (labels a d u₀ W₀ Z r₀ (candidate_terminals A B C U hu) i j) := rfl

theorem wedge_gram :
    M₀ * (M₀)ᴴ = insideMap a d A B C U hu x * (insideMap a d A B C U hu x)ᴴ := by
  unfold wedgeState
  rw [conjTranspose_submatrix, submatrix_mul_equiv]
  rfl

open scoped ComplexOrder in
theorem wedge_nonzero :
    M₀ ≠ 0 ↔ insideMap a d A B C U hu x ≠ 0 := by
  rw [← not_iff_not, not_not, not_not, ← self_mul_conjTranspose_eq_zero,
    wedge_gram, self_mul_conjTranspose_eq_zero]

theorem anc_exact (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e) :
    ((Fintype.card (Anc a d W Z true) * Fintype.card (Anc a d W Z false) : ℕ) : ℝ) =
      D ^ Triway.cutCost a w W :=
  (anc_dimension a d W Z).trans (CutGramMoment.cutDimension_eq_rpow a d w D hD hd W)

theorem minimum_attained :
    ∃ Z, BooleanBoundaryFeasible (internalBoundary A B) Z ∧
      internalCutCost a w W₀ Z = Γ₀ :=
  (internalMinimum_spec a w A B W₀).1

theorem channel_exact (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (hz : internalCutCost a w W₀ Z = Γ₀) :
    (Fintype.card (Channel a d W₀ Z) : ℝ) = D ^ Γ₀ := by
  rw [channel_card]
  push_cast
  simp_rw [hd, ← Real.rpow_sum_of_pos hD]
  rw [← internalCutCost_eq_seam_sum, hz]

variable (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
  (hp : BooleanBoundaryFeasible (internalBoundary A B) Z)
include hab habc hp

theorem wedge_factorization (hd : ∀ e, 0 < d e) :
    Factors (Channel a d W₀ Z) (Schmidt.cutMatrix M₀) := by
  have hc : TerminalCompatibility u₀ W₀ Z r₀ := by
    rw [← bulk_outerBoundary A B C]
    exact terminal_compatibility A B C hab habc W₀ Z hu hp
  exact split_half a d u₀ W₀ Z r₀ (candidate_terminals A B C U hu) hc hd x

theorem geometric_rank (hd : ∀ e, 0 < d e) :
    (Schmidt.cutMatrix M₀).rank ≤ ∏ e ∈ seam a W₀ Z, d e :=
  (wedge_factorization a d Z A B C U hu x hab habc hp hd).rank_bound.trans_eq
    (channel_card a d W₀ Z)

theorem empty_seam (hd : ∀ e, 0 < d e) (hempty : seam a W₀ Z = ∅) :
    (Schmidt.cutMatrix M₀).rank ≤ 1 := by
  simpa only [hempty, Finset.prod_empty] using geometric_rank a d Z A B C U hu x hab habc hp hd

variable (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (hz : internalCutCost a w (centerMask U) Z = internalMinimum a w A B (centerMask U))
include hD hd hz

theorem geometric_rank_exact :
    ((Schmidt.cutMatrix M₀).rank : ℝ) ≤ D ^ Γ₀ := by
  have hf := wedge_factorization a d Z A B C U hu x hab habc hp
    (NetworkReplicaDimensions.bond_pos_of_flat d w D hD hd)
  exact (Nat.cast_le.mpr hf.rank_bound).trans_eq (channel_exact a d Z w A B U D hD hd hz)

theorem normalized_geometric_rank :
    ((Schmidt.cutMatrix (normalizedCoefficient M₀)).rank : ℝ) ≤ D ^ Γ₀ :=
  (Nat.cast_le.mpr (normalized_rank M₀)).trans
    (geometric_rank_exact a d Z w A B C U hu x hab habc hp D hD hd hz)

theorem geometric_entropy (hm : M₀ ≠ 0) :
    frobeniusSq (normalizedCoefficient M₀) = 1 ∧
      vonNeumannEntropy (aaMarginal (normalizedCoefficient M₀)) ≤ Γ₀ * Real.log D :=
  ⟨normalized_sq M₀ hm, normalized_entropy M₀ hm D Γ₀ hD
    (geometric_rank_exact a d Z w A B C U hu x hab habc hp D hD hd hz)⟩

/-- Zero minimum cost also permits crossing edges of dimension one. -/
theorem zero_internal (hzero : Γ₀ = 0) (hm : M₀ ≠ 0) :
    (Schmidt.cutMatrix M₀).rank ≤ 1 ∧
    vonNeumannEntropy (aaMarginal (normalizedCoefficient M₀)) = 0 := by
  have hr := geometric_rank_exact a d Z w A B C U hu x hab habc hp D hD hd hz
  have he := (geometric_entropy a d Z w A B C U hu x hab habc hp D hD hd hz hm).2
  rw [hzero, Real.rpow_zero] at hr
  rw [hzero, zero_mul] at he
  refine ⟨by exact_mod_cast hr, le_antisymm he ?_⟩
  have h := entropy_tail (normalized_sq M₀ hm) 0
  rw [Nat.cast_zero, zero_add, Real.log_one, mul_zero] at h
  exact h

end Network
end
end EntanglementOfPurification.Geometric

