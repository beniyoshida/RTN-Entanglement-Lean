import CanonicalTwoCopy
import GaussianHoeffding
import CutGramNormalization

/-! Physical wedge densities. The general entrywise identities use the boundary
of the graph being contracted. Specialize to the half graph below. -/
namespace EntanglementOfPurification.Lemma4
noncomputable section
open MeasureTheory Matrix ReflectedEntropy
open TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit GaussianBlockConditional
  CenteredNetworkWick CenteredNetworkNormalization CutGramCutGraph
open scoped BigOperators ComplexOrder
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (b : V → Option Bool)

abbrev Sample := TensorSample (LocalIndex a d)
abbrev Physical := Input (retain b) (fun t => LocalIndex a d t.val)
abbrev Exposed := Output (retain b) (fun t => LocalIndex a d t.val)
def S := Finset.univ.filter (fun v => bulk b v = true)

@[simp] theorem mem_S (v : V) : v ∈ S b ↔ bulk b v = true := by simp [S]

/-- Deterministic bond normalization, without dividing by the sample trace. -/
abbrev Q := CenteredNetworkComparison.normalizedRawDensity a d b

def QJ (J : Finset V) (x : Sample a d) : Matrix (Physical a d b) (Physical a d b) ℂ :=
  fun i j => conditionalAverage (S b \ J) (fun y => Q a d b y i j) x

def Qcen := MatrixBlockConditional.centeredMatrix (S b) (S b) (Q a d b)

def M (x : Sample a d) : Matrix (Physical a d b) (Exposed a d b) ℂ :=
  fun i o => openAmplitude a d (bulk b) x (assemble (retain b) i o)

theorem expected_trace (hd : ∀ e, 0 < d e) :
    (∫ x, trace (Q a d b x) ∂tensorEnsemble (LocalIndex a d)) = 1 :=
  CanonicalTwoCopy.expected_normalizedRaw_trace a d hd b

theorem Q_eq_gram (x : Sample a d) :
    Q a d b x = ((bondDimension d)⁻¹ : ℝ) • (M a d b x * (M a d b x)ᴴ) := by
  ext i j
  rw [Q, CenteredNetworkComparison.normalizedRawDensity, smul_apply, smul_apply,
    smul_eq_mul, RCLike.real_smul_eq_coe_mul, ← Complex.ofReal_inv]
  apply congrArg (fun z : ℂ => (((bondDimension d)⁻¹ : ℝ) : ℂ) * z)
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro o _
  exact openDouble_raw a d (bulk b) x (assemble (retain b) i o) (assemble (retain b) j o)

theorem Q_posSemidef (x : Sample a d) : (Q a d b x).PosSemidef := by
  rw [Q_eq_gram]
  exact ReflectedState.posSemidef_real_smul (posSemidef_self_mul_conjTranspose _)
    (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))

/-- One summand consists of a traced index and two independent edge assignments. -/
private abbrev Edge := (e : E) → Fin (d e)
private abbrev Term := Exposed a d b × Edge d × Edge d

private def coeff (i j : Physical a d b) (k : Term a d b) : ℂ :=
  ((bondDimension d)⁻¹ : ℂ) *
    (boundaryKernel a d (bulk b) (assemble (retain b) i k.1) k.2.1 *
     boundaryKernel a d (bulk b) (assemble (retain b) j k.1) k.2.2)

private def word (k : Term a d b) (v : V) (y : LocalIndex a d v → Bool → ℝ) : ℂ :=
  if bulk b v then gaussianDouble y (graphAssignment a d v k.2.1)
    (graphAssignment a d v k.2.2) else 1

private theorem word_integrable (k : Term a d b) (v : V) :
    Integrable (fun y => word a d b k v y) (ComplexGaussianWick.complexGaussianEnsemble (LocalIndex a d v)) := by
  by_cases hv : bulk b v = true
  · simpa only [word, hv, if_true, Fintype.prod_unique, gaussianDouble] using
      ComplexGaussianWick.replica_mixed_integrable
        (fun _ : Unit => graphAssignment a d v k.2.1)
        (fun _ : Unit => graphAssignment a d v k.2.2)
  · simp only [word, hv, if_false]
    exact integrable_const _

private theorem word_mean (k : Term a d b) (v : V) (hv : bulk b v = true) :
    localMean (word a d b k) v =
      delta (graphAssignment a d v k.2.1) (graphAssignment a d v k.2.2) := by
  simp only [localMean, word, hv, if_true]
  rw [CenteredNetworkSingleton.gaussianDouble_mean]
  unfold delta
  split_ifs <;> rfl

private theorem expand (i j : Physical a d b)
    (F : (v : {v // bulk b v = true}) → LocalIndex a d v.val → LocalIndex a d v.val → ℂ)
    (f : Term a d b → V → ℂ)
    (h : ∀ k v, f k v = if hv : bulk b v = true then
      F ⟨v,hv⟩ (graphAssignment a d v k.2.1) (graphAssignment a d v k.2.2) else 1) :
    ((bondDimension d)⁻¹ : ℂ) * cutMatrix a d (bulk b) (retain b) F i j =
      ∑ k, coeff a d b i j k * ∏ v, f k v := by
  simp only [cutMatrix, partialTrace, openDouble, Finset.mul_sum,
    Fintype.sum_prod_type, coeff, mul_assoc]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  have he := Fintype.prod_subtype_mul_prod_subtype (fun v => bulk b v = true) (f (o,p,q))
  rw [← he]
  have ht : (∏ v : Terminal (bulk b), f (o,p,q) v.val) = 1 :=
    Finset.prod_eq_one fun v _ => by rw [h, dif_neg v.property]
  rw [ht, mul_one]
  congr 1
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [h, dif_pos v.property]

private theorem entry (i j : Physical a d b) (x : Sample a d) :
    Q a d b x i j = ∑ k, coeff a d b i j k * factorProduct (word a d b k) x := by
  exact expand a d b i j (NetworkReplicaDualSewing.rawLocal a d (bulk b) x)
    (fun k v => word a d b k v (x v)) (by intro k v; simp [word, NetworkReplicaDualSewing.rawLocal])

theorem fiber_integrable (U : Finset V) (x : Sample a d) (i j : Physical a d b) :
    Integrable (fun y => Q a d b (merge U x y) i j)
      (tensorEnsemble (fun v : {v : V // v ∈ U} => LocalIndex a d v.val)) := by
  simp_rw [entry]
  exact integrable_finset_sum _ fun k _ =>
    (merge_factorProduct_integrable U _ (word_integrable a d b k) x).const_mul _

def localJ (J : Finset V) (x : Sample a d) (v : {v // bulk b v = true})
    (i j : LocalIndex a d v.val) : ℂ :=
  if v.val ∈ J then gaussianDouble (x v.val) i j else delta i j

/-- The integral is taken on a single density, before forming any products. -/
theorem partial_average_eq_cutMatrix (J : Finset V) (x : Sample a d) :
    QJ a d b J x = ((bondDimension d)⁻¹ : ℂ) •
      cutMatrix a d (bulk b) (retain b) (localJ a d b J x) := by
  ext i j
  simp only [QJ, entry, smul_apply, smul_eq_mul]
  rw [conditionalAverage_contraction _ _ _ (word_integrable a d b)]
  symm
  apply expand
  intro k v
  by_cases hv : bulk b v = true
  · rw [dif_pos hv, word_mean a d b k v hv]
    by_cases hj : v ∈ J <;> simp [localJ, word, hv, hj]
  · simp [word, hv]

theorem centered_eq_cutMatrix (x : Sample a d) :
    Qcen a d b x = ((bondDimension d)⁻¹ : ℂ) •
      cutMatrix a d (bulk b) (retain b) (fun v => centeredDouble (x v.val)) := by
  ext i j
  simp only [Qcen, MatrixBlockConditional.centeredMatrix, entry, smul_apply, smul_eq_mul]
  rw [centeredAverage_contraction _ _ _ _ (word_integrable a d b)]
  symm
  apply expand
  intro k v
  by_cases hv : bulk b v = true
  · rw [dif_pos hv, word_mean a d b k v hv]
    simp [word, hv, centeredDouble]
  · simp [word, hv]

theorem centered_eq_normalizedDensity (x : Sample a d) :
    Qcen a d b x = normalizedDensity a d b (bulk b) x := by
  rw [centered_eq_cutMatrix]
  have h : NetworkReplicaDualSewing.componentLocal a d (bulk b) (bulk b) x =
      fun v : {v // bulk b v = true} => centeredDouble (x v.val) := by
    funext v i j
    simp only [NetworkReplicaDualSewing.componentLocal, if_pos v.property]
  rw [normalizedDensity, NetworkReplicaDualMatrix.componentDensity, h]

theorem partial_full (x : Sample a d) : QJ a d b (S b) x = Q a d b x := by
  ext i j
  simp only [QJ, Finset.sdiff_self, GaussianHoeffding.conditionalAverage_empty]

theorem partial_empty (x : Sample a d) :
    QJ a d b ∅ x = ((bondDimension d)⁻¹ : ℂ) •
      cutMatrix a d (bulk b) (retain b) (fun _ => delta) := by
  rw [partial_average_eq_cutMatrix]
  have h : localJ a d b ∅ x = fun v : {v // bulk b v = true} => delta (ι := LocalIndex a d v.val) := by
    funext v i j
    simp [localJ]
  rw [h]

theorem empty_bulk (hs : S b = ∅) (J : Finset V) (x : Sample a d) :
    QJ a d b J x = Q a d b x ∧ Qcen a d b x = Q a d b x := by
  constructor <;> ext i j <;>
    simp [QJ, Qcen, MatrixBlockConditional.centeredMatrix, centeredAverage, hs,
      GaussianHoeffding.conditionalAverage_empty]

private theorem integral_psd {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → Matrix I I ℂ)
    (hi : ∀ i j, Integrable (fun y => A y i j) μ) (hp : ∀ y, (A y).PosSemidef) :
    (Matrix.of (fun i j => ∫ y, A y i j ∂μ)).PosSemidef := by
  constructor
  · ext i j
    simp only [conjTranspose_apply, of_apply]
    change (starRingEnd ℂ) (∫ y, A y j i ∂μ) = _
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
      congrFun (congrFun (hp y).1 i) j)
  · intro z
    have h : 0 ≤ ∫ y, dotProduct (star z) (A y *ᵥ z) ∂μ :=
      integral_nonneg fun y => (hp y).2 z
    simp only [mulVec, dotProduct, Finset.mul_sum, of_apply] at h ⊢
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
      ((hi i j).mul_const (z j)).const_mul (star z i)))] at h
    simp_rw [integral_finset_sum _ (fun j _ =>
      ((hi _ j).mul_const (z j)).const_mul _), integral_const_mul, integral_mul_const] at h
    exact h

theorem QJ_posSemidef (J : Finset V) (x : Sample a d) : (QJ a d b J x).PosSemidef :=
  integral_psd _ (fun y => Q a d b (merge (S b \ J) x y))
    (fiber_integrable a d b _ x) (fun _ => Q_posSemidef a d b _)

private theorem continuous_contraction
    (F : Sample a d → (v : {v // bulk b v = true}) →
      LocalIndex a d v.val → LocalIndex a d v.val → ℂ)
    (h : ∀ v i j, Continuous (fun x => F x v i j)) :
    Continuous (fun x => ((bondDimension d)⁻¹ : ℂ) •
      cutMatrix a d (bulk b) (retain b) (F x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [smul_apply, smul_eq_mul, cutMatrix, partialTrace, openDouble]
  apply continuous_const.mul
  refine continuous_finset_sum _ fun o _ => continuous_finset_sum _ fun r _ =>
    continuous_finset_sum _ fun s _ => continuous_const.mul ?_
  exact continuous_finset_prod _ fun v _ => h v _ _

theorem continuous_QJ (J : Finset V) : Continuous (QJ a d b J) := by
  rw [show QJ a d b J = _ from funext (partial_average_eq_cutMatrix a d b J)]
  apply continuous_contraction
  intro v i j
  by_cases hv : v.val ∈ J
  · simp only [localJ, if_pos hv, gaussianDouble]
    exact (CutGramLaw.tensorEntry_continuous v.val i).mul
      (CutGramLaw.tensorEntry_continuous v.val j).star
  · simp only [localJ, if_neg hv]
    exact continuous_const

theorem continuous_Q : Continuous (Q a d b) := by
  rw [← funext (partial_full a d b)]
  exact continuous_QJ a d b _

theorem continuous_Qcen : Continuous (Qcen a d b) := by
  rw [funext (centered_eq_cutMatrix a d b)]
  apply continuous_contraction
  intro v i j
  exact ((CutGramLaw.tensorEntry_continuous v.val i).mul
    (CutGramLaw.tensorEntry_continuous v.val j).star).sub continuous_const

theorem measurable_QJ (J : Finset V) : Measurable (QJ a d b J) :=
  (continuous_QJ a d b J).measurable

theorem measurable_Q : Measurable (Q a d b) := (continuous_Q a d b).measurable

theorem measurable_Qcen : Measurable (Qcen a d b) := (continuous_Qcen a d b).measurable

open CutGramMoment CutGramGap CutGramHermitian CutGramFlatness

/-- Boundary transport is fixed independently of the Gaussian sample. -/
def LeftGramIdentification (u : V → Bool) (q : Terminal u → Bool) (c : ℝ) : Prop :=
    ∃ (r : Physical a d b ≃ Output q (fun t => LocalIndex a d t.val))
      (s : Exposed a d b ≃ Input q (fun t => LocalIndex a d t.val)),
      ∀ x : Sample a d, M a d b x = (cutMap a d u q x).submatrix r s ∧
        c • Q a d b x =
          let N := normalizedCutMap a d u q x
          (N * Nᴴ).submatrix r r

theorem left_gram (u : V → Bool) (q : Terminal u → Bool)
    (hu : u = bulk b) (hb : cutBoundary u q = b) (c : ℝ) (hc : cutDimension a d (baseCut u q) = c) :
    LeftGramIdentification a d b u q c := by
  unfold LeftGramIdentification
  subst c
  subst u
  have hp (t : Terminal (bulk b)) : retain b t = !q t := by
    have he := congrFun hb t.val
    rw [cutBoundary, dif_pos t.property] at he
    unfold retain
    rw [← he]
    rfl
  let r : Physical a d b ≃ Output q (fun t => LocalIndex a d t.val) :=
    { toFun := fun i t => i ⟨t.val, by rw [hp]; simpa using t.property⟩
      invFun := fun o t => o ⟨t.val, by have h := t.property; rw [hp] at h; simpa using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let s : Exposed a d b ≃ Input q (fun t => LocalIndex a d t.val) :=
    { toFun := fun o t => o ⟨t.val, by simp [hp, t.property]⟩
      invFun := fun i t => i ⟨t.val, by have h := t.property; rw [hp] at h; simpa using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨r, s, fun x => ?_⟩
  let C := cutMap a d (bulk b) q x
  have hm : M a d b x = C.submatrix r s := by
    ext i o
    apply congrArg (openAmplitude a d (bulk b) x)
    funext t
    by_cases ht : q t = true
    · rw [assemble, dif_neg (by simp [hp, ht]), assemble, dif_pos ht]
      rfl
    · rw [assemble, dif_pos (by rw [hp]; simpa using ht), assemble, dif_neg ht]
      rfl
  refine ⟨hm, ?_⟩
  have hg : M a d b x * (M a d b x)ᴴ = (C * Cᴴ).submatrix r r := by
    rw [hm]
    ext i j
    exact Fintype.sum_equiv s _ _ (fun _ => rfl)
  dsimp only [normalizedCutMap]
  rw [Q_eq_gram, hg, smul_smul, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (CutGramRawFlatness.dimension_ratio_nonneg a d (bulk b) q)]
  ext i j
  rw [smul_apply, RCLike.real_smul_eq_coe_mul, submatrix_apply, submatrix_apply, smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  rfl

section Wedge
variable (W : V → Bool)

abbrev wedgeDim (e : HalfEdge a W) := d e.val
abbrev wedgeQ := Q (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b)
abbrev wedgeQJ := QJ (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b)
abbrev wedgeQcen := Qcen (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b)

theorem wedge_bulk : bulk (halfBoundary a W b) = halfBulk a (bulk b) W := by
  funext v
  cases v <;> rfl

theorem side_mem (v : SideVertex W) :
    Sum.inl v ∈ S (halfBoundary a W b) ↔ bulk b v.val = true := by
  rw [mem_S]
  rfl

theorem exposed_not_mem (e : CrossEdge a W) :
    Sum.inr e ∉ S (halfBoundary a W b) := by
  rw [mem_S]
  exact Bool.false_ne_true

/-- Compute the trace and product law before specializing the index types. -/
def meanTrace := ∫ x, trace (Q a d b x) ∂tensorEnsemble (LocalIndex a d)

theorem wedge_expected_trace (hd : ∀ e, 0 < d e) :
    meanTrace (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b) = 1 :=
  expected_trace (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b) (fun e => hd e.val)

variable (hw : FiniteCutGap.BooleanBoundaryFeasible b W)
include hw

theorem wedge_boundary :
    cutBoundary (halfBulk a (bulk b) W) (halfCut a (bulk b) W) = halfBoundary a W b := by
  rw [half_cutBoundary]
  have he : physicalBoundary (bulk b) W = b := by
    funext v
    cases hv : b v with
    | none => simp [physicalBoundary, bulk, hv]
    | some c => simp [physicalBoundary, bulk, hv, hw v c hv]
  rw [he]

theorem wedge_retain (t : Terminal (bulk (halfBoundary a W b))) :
    retain (halfBoundary a W b) t =
      !halfCut a (bulk b) W ⟨t.val, by rw [← wedge_bulk]; exact t.property⟩ := by
  have h := congrFun (wedge_boundary a b W hw) t.val
  rw [cutBoundary, dif_pos (by rw [← wedge_bulk]; exact t.property)] at h
  unfold retain
  rw [← h]
  rfl

/-- The scalar is the original cut dimension. The Gram acts on physical rows. -/
theorem wedge_left_gram :
    LeftGramIdentification (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b)
      (halfBulk a (bulk b) W) (halfCut a (bulk b) W) (cutDimension a d W) := by
  exact left_gram (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b)
    (halfBulk a (bulk b) W) (halfCut a (bulk b) W) (wedge_bulk a b W).symm
    (wedge_boundary a b W hw) (cutDimension a d W)
    (CutGramNormalization.half_cutDimension_eq_original a d (bulk b) W)

theorem wedge_left_gram_exact (w : E → ℝ) (D : ℝ) (hD : 0 < D)
    (hd : ∀ e, (d e : ℝ) = D ^ w e) :
    LeftGramIdentification (halfEnds a W) (wedgeDim a d W) (halfBoundary a W b)
      (halfBulk a (bulk b) W) (halfCut a (bulk b) W) (D ^ Triway.cutCost a w W) := by
  rw [← cutDimension_eq_rpow a d w D hD hd W]
  exact wedge_left_gram a d b W hw

end Wedge
end
end EntanglementOfPurification.Lemma4
