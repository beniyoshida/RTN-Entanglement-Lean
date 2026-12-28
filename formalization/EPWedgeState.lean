import EPSupportProjector
import EPDominantMoment
import CutGramPhysicalEffective

/-! The trace-one full-network marginal on grouped A,B rows. -/
namespace EntanglementOfPurification.Lemma4
noncomputable section
open Matrix ReflectedEntropy SupportProjector AncillarySupport
open CutGramMoment CutGramGap CutGramHermitian CutGramFlatness TensorContractions NetworkReplicaGraph CutGramMatrix CutGramCutGraph
  CutGramBoundaryCoordinates CutGramComplement CutGramGroupedEffective CutGramEffectiveNetwork
  CutGramEffectiveAlgebra CutGramReindex CutGramPhysicalEffective CutGramNormInstances
  NetworkComponentGeometry NetworkTerminalGeometry GraphBoundarySewing UnequalReplicaEnsemble
  FiniteCutGap NetworkPolynomial NetworkReplicaDimensions NetworkReplicaPhysicalCorrelation
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit CenteredNetworkNormalization ReflectedState
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

section Algebra
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J]

private theorem transpose_le {X : Matrix I I ℂ} (hx : X.IsHermitian) : ‖Xᵀ‖ ≤ ‖X‖ := by
  apply MatrixSpectralBounds.operator_norm_le_of_eigenvalue_bounds hx.transpose _ (norm_nonneg _)
  intro i
  let r := hx.transpose.eigenvalues i
  have hm : r ∈ spectrum ℝ Xᵀ := hx.transpose.eigenvalues_mem_spectrum_real i
  have hm' : r ∈ spectrum ℝ X := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, ← det_transpose,
      transpose_sub, Algebra.algebraMap_eq_smul_one, transpose_smul, transpose_one]
    rwa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one] at hm
  rw [hx.eigenvalues_eq_spectrum_real] at hm'
  obtain ⟨j,hj⟩ := hm'
  change |r| ≤ _
  rw [← hj]
  exact MatrixSpectralBounds.eigenvalue_abs_le_operator_norm hx j

theorem exterior_error (e : I ≃ J) (T : Matrix K I ℂ) :
    ‖pairDensity e T - 1‖ = ‖Tᴴ * T - 1‖ := by
  rw [pairDensity, squareEquiv_sub_one_norm]
  have h := (posSemidef_conjTranspose_mul_self T).isHermitian.sub isHermitian_one
  have hh := transpose_le h.transpose
  rw [transpose_transpose] at hh
  simpa only [transpose_sub, transpose_one] using le_antisymm (transpose_le h) hh

private theorem normalize_gram (T : Matrix I J ℂ) (s : ℝ) (hs : 0 < s) :
    SupportProjector.normalize (s • (T * Tᴴ)) = marginal T := by
  rw [SupportProjector.normalize, trace_smul, trace_gram, Complex.smul_re, Complex.ofReal_re, smul_eq_mul,
    smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  rfl

private theorem row_gram (T : Matrix I J ℂ) (e : K ≃ I) :
    T.submatrix e id * (T.submatrix e id)ᴴ = (T * Tᴴ).submatrix e e := by
  rw [conjTranspose_submatrix]
  exact submatrix_mul_equiv _ _ _ (Equiv.refl _) _

private theorem row_weighted (T : Matrix I J ℂ) (G : Matrix J J ℂ) (e : K ≃ I) :
    weighted (T.submatrix e id) G = (weighted T G).submatrix e e := by
  ext i j
  rfl

private theorem sub_triangle {T : Type*} [SeminormedAddCommGroup T] (X Y Z : T) :
    ‖X - Z‖ ≤ ‖X - Y‖ + ‖Y - Z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (X-Y) (Y-Z)

private theorem row_error (e : I ≃ J) (c : ℝ) (X Y : Matrix J J ℂ) :
    ‖c • (X.submatrix e e - Y.submatrix e e)‖ = ‖c • (X-Y)‖ :=
  squareEquiv_norm e.symm (c • (X-Y))

end Algebra

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "b₀" => outerBoundary A B C
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "γ₀" => Triway.cutCost a w (centerMask U)
local notation "I₀" => HalfInput a d u₀ W₀

/-- The original normalized boundary density, traced over C. -/
def fullAB (x : Sample a d) :=
  partialTraceRight (TensorScaling.normalizedBoundaryDensity
    (fun p => boundaryMatrix a d u₀ r₀ x p.1 p.2))

def insideMap (hu : BooleanBoundaryFeasible b₀ W₀) (x : Sample a d) :=
  (halfMap a d u₀ W₀ x).submatrix
    (outputGroupedEquiv a d u₀ W₀ r₀ (candidate_terminals A B C U hu)) id

def groupedQ (hu : BooleanBoundaryFeasible b₀ W₀) (x : Sample a d) :=
  let e := candidateRows a d A B C U hu
  (wedgeQ a d b₀ W₀ (halfTensors a d W₀ x)).submatrix e e

variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U)) (x : Sample a d)

theorem inside_error :
    gramError (insideMap a d A B C U hu x) = gramError (halfMap a d u₀ W₀ x) :=
  row_submatrix_gramError (outputGroupedEquiv a d u₀ W₀ r₀ (candidate_terminals A B C U hu)) _

theorem outside_error :
    ‖density a d u₀ W₀ x - 1‖ = gramError (halfMap a d u₀ (complement W₀) x) := by
  rw [density_eq_pairDensity]
  exact exterior_error _ _

section Exact
variable (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
include hD hd

theorem cut_size :
    (Fintype.card I₀ : ℝ) = D ^ γ₀ ∧ cutDimension a d W₀ = D ^ γ₀ :=
  ⟨input_card_eq_rpow a d u₀ W₀ w D hD hd, cutDimension_eq_rpow a d w D hD hd W₀⟩

theorem full_weighted :
    weighted (insideMap a d A B C U hu x) (density a d u₀ W₀ x) =
      (D ^ γ₀ / bondDimension d : ℝ) •
        (boundaryMatrix a d u₀ r₀ x * (boundaryMatrix a d u₀ r₀ x)ᴴ) := by
  have h := groupedFactor_gram_flat a d u₀ W₀ r₀ (candidate_terminals A B C U hu)
    w D hD hd (flattenTensor x)
  rw [groupedFactor_gram, normalizedRaw, smul_smul] at h
  rw [insideMap, row_weighted, weighted,
    GramPairFlatness.weighted_gram_factor _ (density_posSemidef a d u₀ W₀ x),
    groupedAmplitude_gram]
  refine h.trans ?_
  ext i j
  simp only [smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
  rfl

theorem full_state :
    fullAB a d A B C x =
      SupportProjector.normalize (weighted (insideMap a d A B C U hu x) (density a d u₀ W₀ x)) := by
  have hb := CanonicalTwoCopy.bondDimension_pos d (bond_pos_of_flat d w D hD hd)
  rw [full_weighted a d w A B C U hu x D hD hd, normalize_gram _ _ (by positivity)]
  exact (marginal_eq_partialTrace _).symm
end Exact

private theorem rows_error_size {J : Type*} [Fintype J] [DecidableEq J]
    (b : V → Option Bool) (e : J ≃ Physical a d b) (c : ℝ) :
    ‖c • ((Q a d b x).submatrix e e - (Qcen a d b x).submatrix e e)‖ =
      errorSize a d b c x :=
  row_error e c _ _

private theorem gram_instances {J K : Type*} (f g : Fintype K) (T : Matrix J K ℂ) :
    (letI := f; T * Tᴴ) = (letI := g; T * Tᴴ) := by
  cases Subsingleton.elim f g
  rfl

/-- A coordinate-specific refinement of the existential left-Gram identity.
The output equivalence must preserve the value at every retained vertex. -/
private theorem fixed_rows (b : V → Option Bool) (u : V → Bool) (q : Terminal u → Bool)
    (hu' : bulk b = u) (hb : cutBoundary u q = b)
    (e : Output q (fun t => LocalIndex a d t.val) ≃ Physical a d b)
    (he : ∀ z (t : Terminal u) (ht : q t ≠ true)
      (h : bulk b t.val ≠ true) (hr : retain b ⟨t.val,h⟩ = true),
      e z ⟨⟨t.val,h⟩,hr⟩ = z ⟨t,ht⟩) :
    ∀ f : Fintype (Input q (fun t => LocalIndex a d t.val)),
    letI := f
    let L := normalizedCutMap a d u q x
    L * Lᴴ = cutDimension a d (baseCut u q) • (Q a d b x).submatrix e e := by
  intro f
  refine (gram_instances f (inferInstance : Fintype (Input q (fun t => LocalIndex a d t.val)))
    (normalizedCutMap a d u q x)).trans ?_
  subst u
  have hp (t : Terminal (bulk b)) : retain b t = !q t := by
    have h := congrFun hb t.val
    rw [cutBoundary, dif_pos t.property] at h
    unfold retain
    rw [← h]
    rfl
  let s : Exposed a d b ≃ Input q (fun t => LocalIndex a d t.val) :=
    { toFun := fun o t => o ⟨t.val, by simp [hp, t.property]⟩
      invFun := fun i t => i ⟨t.val, by have h := t.property; rw [hp] at h; simpa using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : (M a d b x).submatrix e id = (cutMap a d (bulk b) q x).submatrix id s := by
    ext i o
    apply congrArg (openAmplitude a d (bulk b) x)
    funext t
    by_cases ht : q t = true
    · rw [assemble, dif_neg (by simp [hp, ht]), assemble, dif_pos ht]
      rfl
    · rw [assemble, dif_pos (by rw [hp]; simpa using ht), assemble, dif_neg ht]
      exact he i t ht t.property _
  have hg := (row_gram (M a d b x) e).symm
  rw [hm, conjTranspose_submatrix, submatrix_mul_equiv] at hg
  dsimp only [normalizedCutMap]
  rw [Q_eq_gram, show (((bondDimension d)⁻¹ : ℝ) • (M a d b x * (M a d b x)ᴴ)).submatrix e e =
    ((bondDimension d)⁻¹ : ℝ) • (M a d b x * (M a d b x)ᴴ).submatrix e e from rfl, hg, smul_smul, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (CutGramRawFlatness.dimension_ratio_nonneg a d (bulk b) q)]
  ext i j
  rw [smul_apply, smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul, div_eq_mul_inv]
  rfl

theorem half_left_fixed (b : V → Option Bool) (u W : V → Bool)
    (hb : bulk b = u) (hw : BooleanBoundaryFeasible b W) :
    let e := outputPhysicalEquiv a d u W b hb hw
    halfMap a d u W x * (halfMap a d u W x)ᴴ =
      cutDimension a d W • (wedgeQ a d b W (halfTensors a d W x)).submatrix e e := by
  subst u
  rw [← CutGramNormalization.half_cutDimension_eq_original a d (bulk b) W]
  exact fixed_rows (halfEnds a W) (wedgeDim a d W) (halfTensors a d W x)
    (halfBoundary a W b) (halfBulk a (bulk b) W) (halfCut a (bulk b) W)
    (wedge_bulk a b W) (wedge_boundary a b W hw)
    (outputPhysicalEquiv a d (bulk b) W b rfl hw) (by intros; rfl)
    (inferInstance : Fintype (HalfInput a d (bulk b) W))

theorem grouped_error (c : ℝ) :
    ‖c • (groupedQ a d A B C U hu x - groupedCentered a d A B C U hu x)‖ =
    errorSize (halfEnds a W₀) (wedgeDim a d W₀) (halfBoundary a W₀ b₀) c
      (halfTensors a d W₀ x) :=
  rows_error_size (halfEnds a W₀) (wedgeDim a d W₀) (halfTensors a d W₀ x)
    (halfBoundary a W₀ b₀) (candidateRows a d A B C U hu) c

section Flat
variable (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
include hD hd

theorem inside_left :
    let N := insideMap a d A B C U hu x
    N * Nᴴ = D ^ γ₀ • groupedQ a d A B C U hu x := by
  dsimp only [insideMap]
  rw [row_gram, half_left_fixed a d x b₀ u₀ W₀ (bulk_outerBoundary A B C) hu,
    cutDimension_eq_rpow a d w D hD hd W₀]
  rfl

include hu in
theorem exposed_size :
    (Fintype.card (Exposed (halfEnds a W₀) (wedgeDim a d W₀) (halfBoundary a W₀ b₀)) : ℝ)
      = D ^ γ₀ := by
  obtain ⟨_,s,_⟩ := wedge_left_gram_exact a d b₀ W₀ hu w D hD hd
  rw [Fintype.card_congr s]
  exact input_card_eq_rpow a d (bulk b₀) W₀ w D hD hd

local notation "N₀" => insideMap a d A B C U hu x
local notation "ρ₀" => fullAB a d A B C x
local notation "H₀" => dominantH a d A B C U hu (D ^ γ₀) x

/-- Both normalizing denominators are strictly positive on the flat event. -/
theorem full_positive (t : ℝ) (hlt : t < 1)
    (hi : gramError (halfMap a d u₀ W₀ x) ≤ t)
    (ho : gramError (halfMap a d u₀ (complement W₀) x) ≤ t) :
    0 < (weighted N₀ (density a d u₀ W₀ x)).trace.re ∧
      0 < frobeniusSq (boundaryMatrix a d u₀ r₀ x) := by
  have hc := (cut_size a d w A B C U D hD hd).1
  haveI : Nonempty I₀ := Fintype.card_pos_iff.mp (by
    have hp : 0 < (Fintype.card I₀ : ℝ) := hc.symm ▸ Real.rpow_pos_of_pos hD _
    exact_mod_cast hp)
  have hn : ‖N₀ᴴ * N₀ - 1‖ ≤ t := (inside_error a d A B C U hu x).le.trans hi
  have hg := (outside_error a d A B C U x).le.trans ho
  have hp := weighted_positive hlt hn (density_posSemidef a d u₀ W₀ x) hg
  refine ⟨hp, ?_⟩
  rw [full_weighted a d w A B C U hu x D hD hd, trace_smul, trace_gram,
    Complex.smul_re, Complex.ofReal_re, smul_eq_mul] at hp
  have hb := CanonicalTwoCopy.bondDimension_pos d (bond_pos_of_flat d w D hD hd)
  exact pos_of_mul_pos_right hp (by positivity)

/-- Flatness is imposed on the two original normalized cut maps. -/
theorem support_decomposition (t : ℝ) (ht : 0 ≤ t) (hlt : t < 1)
    (hi : gramError (halfMap a d u₀ W₀ x) ≤ t)
    (ho : gramError (halfMap a d u₀ (complement W₀) x) ≤ t) :
    let P := imageProj N₀
    let R := P - H₀
    let μ := (1+t)^2 / (D ^ γ₀ * (1-t)^2)
    OrthProj P ∧ P.rank = Fintype.card I₀ ∧
    (ρ₀).PosSemidef ∧ (ρ₀).trace = 1 ∧
    LinearMap.range (ρ₀).mulVecLin = LinearMap.range P.mulVecLin ∧
    P * ρ₀ * P = ρ₀ ∧ P = H₀ + R ∧
    ‖R‖ ≤ t + ‖D ^ γ₀ • (groupedQ a d A B C U hu x - groupedCentered a d A B C U hu x)‖ ∧
    0 ≤ μ ∧ (μ • 1 - ρ₀).PosSemidef ∧
    D ^ γ₀ * ‖ρ₀‖ ≤ (1+t)^2 / (1-t)^2 := by
  have hc := (cut_size a d w A B C U D hD hd).1
  haveI : Nonempty I₀ := Fintype.card_pos_iff.mp (by
    have hp : 0 < (Fintype.card I₀ : ℝ) := hc.symm ▸ Real.rpow_pos_of_pos hD _
    exact_mod_cast hp)
  have hn : ‖N₀ᴴ * N₀ - 1‖ ≤ t := (inside_error a d A B C U hu x).le.trans hi
  have hg := (outside_error a d A B C U x).le.trans ho
  have hp := density_posSemidef a d u₀ W₀ x
  have hs := full_state a d w A B C U hu x D hD hd
  have hρ := state_properties hlt hn hp hg
  have hr := state_range hlt hn hp hg
  have hb := state_bound hlt hn hp hg
  dsimp only at hρ hb
  rw [← hs] at hρ hr hb
  rw [hc] at hb
  refine ⟨image_orth _, projector_rank hlt hn, hρ.1, hρ.2.1, hr.trans (image_range _).symm,
    hρ.2.2, by abel, ?_, by positivity, hb.2.1, hb.2.2⟩
  have herr := projector_error ht hn
  rw [inside_left a d w A B C U hu x D hD hd] at herr
  rw [smul_sub]
  exact (sub_triangle _ _ _).trans (add_le_add herr le_rfl)

end Flat
end
end EntanglementOfPurification.Lemma4

