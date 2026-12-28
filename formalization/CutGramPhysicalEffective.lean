import CutGramGroupedEffective
import CutGramNormalization
import NetworkReplicaPhysicalCorrelation
import NetworkReplicaDimensions

/-! # Actual grouped effective Gram and original boundary normalization -/
namespace ReflectedEntropy.CutGramPhysicalEffective
noncomputable section
open Matrix Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramComplement CutGramBoundaryCoordinates CutGramFlatness CutGramMoment
  CutGramGap CutGramHermitian CutGramEffectiveNetwork CutGramEffectiveAlgebra CutGramPairAmplitude
  CutGramGroupedEffective CutGramReindex NetworkBoundaryReindex ThreeBoundarySewing
  GraphBoundarySewing NetworkReplicaPhysicalCorrelation
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def halfScalar (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool) : ℝ :=
  Real.sqrt (cutDimension (halfEnds ends side) (fun e => d e.val)
    (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) /
      totalDimension (fun e : HalfEdge ends side => d e.val))

def tracedSideEquiv (bulk side : V → Bool) (region : Terminal bulk → Triway.Region)
    (J : Terminal bulk → Type*) (hside : ∀ t, side t.val = retainRegion region t) :
    Output (retainRegion region) J ≃
      ((t : {t : Terminal bulk // complement side t.val = true}) → J t.val) where
  toFun z t := z ⟨t.val, by
    rw [← hside t.val]
    have H := t.property
    cases hs : side t.val.val <;> simp [complement, hs] at H ⊢⟩
  invFun z t := z ⟨t.val, by
    have H := t.property
    rw [← hside t.val] at H
    cases hs : side t.val.val <;> simp [complement, hs] at H ⊢⟩
  left_inv _ := rfl
  right_inv _ := rfl

def outputTracedEquiv (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (region : Terminal bulk → Triway.Region) (hside : ∀ t, side t.val = retainRegion region t) :
    CIndex region (fun t => LocalIndex ends d t.val) ≃
      HalfOutput ends d bulk (complement side) :=
  (tracedEquiv region (fun t => LocalIndex ends d t.val)).trans
    ((tracedSideEquiv bulk side region (fun t => LocalIndex ends d t.val) hside).trans
      (outputEquiv ends d bulk (complement side)).symm)

variable (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
variable [Fintype (HalfInput ends d bulk side)] [Fintype (HalfInput ends d bulk (complement side))]
    [DecidableEq (HalfInput ends d bulk side)] [DecidableEq (HalfInput ends d bulk (complement side))]
    [Fintype (HalfOutput ends d bulk side)] [Fintype (HalfOutput ends d bulk (complement side))]

theorem pairMatrix_boundary (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : Boundary ends d bulk) :
    pairMatrix (inputJoinEquiv ends d bulk side) (halfMap ends d bulk side x)
      (halfMap ends d bulk (complement side) x)
      ((outputEquiv ends d bulk side).symm (fun t => b t.val))
      ((outputEquiv ends d bulk (complement side)).symm (fun t => b t.val)) =
      ((halfScalar ends d bulk side * halfScalar ends d bulk (complement side) : ℝ) : ℂ) *
        openAmplitude ends d bulk x b := by
  change (∑ k, ((halfScalar ends d bulk side : ℝ) : ℂ) *
      cutMap (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) (halfTensors ends d side x)
        ((outputEquiv ends d bulk side).symm (fun t => b t.val)) k *
      (((halfScalar ends d bulk (complement side) : ℝ) : ℂ) *
        cutMap (halfEnds ends (complement side)) (fun e => d e.val)
          (halfBulk ends bulk (complement side)) (halfCut ends bulk (complement side))
          (halfTensors ends d (complement side) x)
          ((outputEquiv ends d bulk (complement side)).symm (fun t => b t.val))
          ((inputJoinEquiv ends d bulk side).symm k))) = _
  rw [openAmplitude_eq_half_cutMap_pair ends d bulk side x b, Finset.mul_sum]
  apply Fintype.sum_equiv (CutGramAmplitudeCoordinates.cutIndexEquiv ends d bulk side)
  intro k
  simp only [Equiv.symm_apply_apply, Complex.ofReal_mul]
  simp only [inputJoinEquiv, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_symm]
  ring

variable (region : Terminal bulk → Triway.Region)
    (hside : ∀ t, side t.val = retainRegion region t)

 theorem grouped_output_restriction
    (p : AIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val))
    (c : CIndex region (fun t => LocalIndex ends d t.val)) :
    outputGroupedEquiv ends d bulk side region hside p =
      (outputEquiv ends d bulk side).symm (fun t => assembleABC region (p, c) t.val) := by
  apply (outputEquiv ends d bulk side).injective
  rw [Equiv.apply_symm_apply]
  change (retainedSideEquiv bulk side region (fun t => LocalIndex ends d t.val) hside)
    (retainedEquiv region (fun t => LocalIndex ends d t.val) p) = _
  funext t
  rw [← assemble_equivs region p.1 p.2 c]
  simp [assemble, ← hside t.val, t.property, retainedSideEquiv]

 theorem traced_output_restriction
    (p : AIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val))
    (c : CIndex region (fun t => LocalIndex ends d t.val)) :
    outputTracedEquiv ends d bulk side region hside c =
      (outputEquiv ends d bulk (complement side)).symm (fun t => assembleABC region (p, c) t.val) := by
  apply (outputEquiv ends d bulk (complement side)).injective
  rw [Equiv.apply_symm_apply]
  change (tracedSideEquiv bulk side region (fun t => LocalIndex ends d t.val) hside)
    (tracedEquiv region (fun t => LocalIndex ends d t.val) c) = _
  funext t
  rw [← assemble_equivs region p.1 p.2 c]
  have H : side t.val.val ≠ true := by
    have H := t.property
    cases hs : side t.val.val <;> simp [complement, hs] at H ⊢
  simp [assemble, ← hside t.val, H, tracedSideEquiv]

def boundaryMatrix (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (AIndex region (fun t => LocalIndex ends d t.val) ×
      BIndex region (fun t => LocalIndex ends d t.val))
      (CIndex region (fun t => LocalIndex ends d t.val)) ℂ :=
  fun p c => groupedAmplitude ends d bulk region x (p, c)

theorem pairMatrix_grouped (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (pairMatrix (inputJoinEquiv ends d bulk side) (halfMap ends d bulk side x)
      (halfMap ends d bulk (complement side) x)).submatrix
        (outputGroupedEquiv ends d bulk side region hside)
        (outputTracedEquiv ends d bulk side region hside) =
      (((halfScalar ends d bulk side * halfScalar ends d bulk (complement side) : ℝ) : ℂ) •
        boundaryMatrix ends d bulk region x) := by
  funext p c
  change pairMatrix _ _ _ _ _ = _
  rw [grouped_output_restriction ends d bulk side region hside p c,
    traced_output_restriction ends d bulk side region hside p c]
  exact pairMatrix_boundary ends d bulk side x (assembleABC region (p, c))

theorem groupedAmplitude_gram (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (boundaryMatrix ends d bulk region x) *
      (boundaryMatrix ends d bulk region x)ᴴ =
        rawPhysical ends d bulk region x := by
  refine (ReflectedState.partialTrace_outer (boundaryMatrix ends d bulk region x)).symm.trans ?_
  exact congrArg ReflectedState.partialTraceRight (groupedDouble_raw ends d bulk region x).symm

theorem groupedFactor_gram_normalized (hd : ∀ e, 0 < d e)
    (y : NetworkPolynomial.ScalarIndex (LocalIndex ends d) → ℝ) :
    groupedFactor ends d bulk side region hside y *
      (groupedFactor ends d bulk side region hside y)ᴴ =
      ((cutDimension ends d side : ℝ) : ℂ) •
        normalizedRaw ends d bulk region (NetworkPolynomial.unflattenTensor y) := by
  let x := NetworkPolynomial.unflattenTensor y
  let L := pairMatrix (inputJoinEquiv ends d bulk side) (halfMap ends d bulk side x)
    (halfMap ends d bulk (complement side) x)
  let e := outputGroupedEquiv ends d bulk side region hside
  let f := outputTracedEquiv ends d bulk side region hside
  have HG : L.submatrix e f * (L.submatrix e f)ᴴ = (L * Lᴴ).submatrix e e := by
    rw [Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv _ _ _ f _
  have HS := congrArg (fun M => M * Mᴴ) (pairMatrix_grouped ends d bulk side region hside x)
  have Hscalar :
      ((((halfScalar ends d bulk side * halfScalar ends d bulk (complement side) : ℝ) : ℂ) •
        boundaryMatrix ends d bulk region x) *
      (((halfScalar ends d bulk side * halfScalar ends d bulk (complement side) : ℝ) : ℂ) •
        boundaryMatrix ends d bulk region x)ᴴ) =
      ((cutDimension ends d side / totalDimension d : ℝ) : ℂ) • rawPhysical ends d bulk region x := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      groupedAmplitude_gram ends d bulk region x]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, ← Complex.ofReal_pow]
    exact congrArg (fun r : ℝ => (r : ℂ) • rawPhysical ends d bulk region x)
      (CutGramNormalization.half_sqrt_ratio_product_sq ends d hd bulk side)
  refine (CutGramGroupedEffective.groupedFactor_gram ends d bulk side region hside y).trans ?_
  have Hfactor := factor_gram ends d bulk side x
  refine Eq.trans (congrArg (fun M => M.submatrix e e) Hfactor.symm) ?_
  refine HG.symm.trans (HS.trans (Hscalar.trans ?_))
  unfold normalizedRaw CenteredNetworkNormalization.bondDimension totalDimension
  rw [smul_smul]
  apply congrArg (fun r : ℂ => r • rawPhysical ends d bulk region x)
  simp only [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_prod, Complex.ofReal_natCast]

theorem groupedFactor_gram_flat (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (y : NetworkPolynomial.ScalarIndex (LocalIndex ends d) → ℝ) :
    groupedFactor ends d bulk side region hside y *
      (groupedFactor ends d bulk side region hside y)ᴴ =
      ((χ ^ Triway.cutCost ends w side : ℝ) : ℂ) •
        normalizedRaw ends d bulk region (NetworkPolynomial.unflattenTensor y) := by
  have hdp : ∀ e, 0 < d e := NetworkReplicaDimensions.bond_pos_of_flat d w χ hχ hd
  exact (groupedFactor_gram_normalized ends d bulk side region hside hdp y).trans
    (congrArg (fun r : ℝ => (r : ℂ) •
      normalizedRaw ends d bulk region (NetworkPolynomial.unflattenTensor y))
      (cutDimension_eq_rpow ends d w χ hχ hd side))

#print axioms groupedAmplitude_gram
#print axioms groupedFactor_gram_normalized
#print axioms groupedFactor_gram_flat
#print axioms tracedSideEquiv
#print axioms outputTracedEquiv
#print axioms pairMatrix_boundary
#print axioms grouped_output_restriction
#print axioms traced_output_restriction
#print axioms pairMatrix_grouped
end
end ReflectedEntropy.CutGramPhysicalEffective
