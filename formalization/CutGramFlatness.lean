import CutGramIdentity
import CutGramRightTail
import CutGramHermitian

/-! # Actual half-network Gram flatness

The empty component is the identity. The physical right Gram of the
normalized cut-amplitude map is therefore the finite sum of the transposed
locally centered components, and obeys their proved operator tail.
-/
namespace ReflectedEntropy.CutGramFlatness
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap CutGramMoment CutGramHermitian CutGramExpansion
  CutGramSumTail CutGramRightTail CutGramIdentity CutGramCutGraph FiniteCutGap
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem half_normalizedRaw_sub_one (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk side : V → Bool)
    (x : (v : HalfVertex ends side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ) :
    normalizedRaw (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
      (halfCut ends bulk side) x - 1 =
      componentSum (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) x := by
  have HE₀ := normalizedComponent_empty_eq_one ends d hd bulk side x
  have HE : normalizedComponent (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (fun _ => false) (halfCut ends bulk side) x = 1 := by
    refine HE₀.trans ?_
    exact congrArg (fun dec : DecidableEq (Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) =>
        (@Matrix.one _ ℂ dec inferInstance inferInstance).one) (Subsingleton.elim _ _)
  have HS := normalizedRaw_sub_empty (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) x
  refine Eq.trans ?_ HS
  exact congrArg (fun M => normalizedRaw (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) x - M) HE.symm

theorem half_transposeRaw_sub_one (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk side : V → Bool)
    (x : (v : HalfVertex ends side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ) :
    Matrix.transpose (normalizedRaw (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side) x) - 1 =
      transposedSum (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) x := by
  have H := congrArg Matrix.transpose (half_normalizedRaw_sub_one ends d hd bulk side x)
  simp only [Matrix.transpose_sub, Matrix.transpose_one] at H
  exact H.trans (transpose_componentSum _ _ _ _ _)

/-- Physical cut-amplitude normalization: reciprocal square root of the
internal-bond fiber multiplicity. -/
def normalizedCutMap (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((Real.sqrt (cutDimension ends d (baseCut bulk cut) / totalDimension d) : ℝ) : ℂ) •
    cutMap ends d bulk cut x

theorem normalizedCutMap_rightGram (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (hr : 0 ≤ cutDimension ends d (baseCut bulk cut) / totalDimension d) :
    Matrix.conjTranspose (normalizedCutMap ends d bulk cut x) *
      normalizedCutMap ends d bulk cut x = Matrix.transpose (normalizedRaw ends d bulk cut x) := by
  have HF : (fun (v : {v // bulk v = true}) (i j : LocalIndex ends d v.val) =>
      CenteredNetworkWick.gaussianDouble (x v.val) i j) =
      (fun v i j => tensorEntry x v.val i * star (tensorEntry x v.val j)) := by rfl
  have Hraw := (congrArg (fun F => Matrix.transpose (cutMatrix ends d bulk cut F)) HF).trans
    (raw_cutMatrix_transpose_eq_rightGram ends d bulk cut x)
  unfold normalizedCutMap normalizedRaw
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_smul]
  have HS : star ((Real.sqrt (cutDimension ends d (baseCut bulk cut) / totalDimension d) : ℝ) : ℂ) *
      ((Real.sqrt (cutDimension ends d (baseCut bulk cut) / totalDimension d) : ℝ) : ℂ) =
      ((cutDimension ends d (baseCut bulk cut) / totalDimension d : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt hr)
  exact (congrArg (fun c : ℂ => c • (Matrix.conjTranspose (cutMap ends d bulk cut x) *
    cutMap ends d bulk cut x)) HS).trans
      (congrArg (fun M => ((cutDimension ends d (baseCut bulk cut) / totalDimension d : ℝ) : ℂ) • M)
        Hraw.symm)

/-- The physical right Gram, with its finite matrix multiplication performed
at the generic graph type before specializing to a cut graph. -/
def normalizedRightGram (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  Matrix.conjTranspose (normalizedCutMap ends d bulk cut x) * normalizedCutMap ends d bulk cut x

theorem half_rightGram_sub_one (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk side : V → Bool)
    (x : (v : HalfVertex ends side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ) :
    normalizedRightGram (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side) x - 1 =
      transposedSum (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) x := by
  have HR : 0 ≤ cutDimension (halfEnds ends side) (fun e => d e.val)
      (baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) /
        totalDimension (fun e : HalfEdge ends side => d e.val) := by
    apply div_nonneg
    · exact Finset.prod_nonneg (fun e _ => by split_ifs <;> positivity)
    · exact Finset.prod_nonneg (fun e _ => Nat.cast_nonneg _)
  have H := congrArg (fun M => M - 1) (normalizedCutMap_rightGram
    (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side) (halfCut ends bulk side) x HR)
  have H' : normalizedRightGram (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (halfCut ends bulk side) x - 1 =
      Matrix.transpose (normalizedRaw (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) x) - 1 := by
    refine Eq.trans ?_ H
    exact congrArg (fun dec : DecidableEq (Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) =>
        normalizedRightGram (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) x -
        (@Matrix.one _ ℂ dec inferInstance inferInstance).one) (Subsingleton.elim _ _)
  exact H'.trans (half_transposeRaw_sub_one ends d hd bulk side x)

def graphEnsemble (ends : E → V × V) (d : E → ℕ) :=
  tensorEnsemble (LocalIndex ends d)

def rightGramErrorNorm (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℝ :=
  ‖normalizedRightGram ends d bulk cut x - 1‖

theorem rightGramErrorNorm_eq (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (hr : 0 ≤ cutDimension ends d (baseCut bulk cut) / totalDimension d)
    (HE : normalizedComponent ends d bulk (fun _ => false) cut x = 1) :
    rightGramErrorNorm ends d bulk cut x = ‖transposedSum ends d bulk cut x‖ := by
  have HS := normalizedRaw_sub_empty ends d bulk cut x
  have HS' : normalizedRaw ends d bulk cut x - 1 = componentSum ends d bulk cut x :=
    (congrArg (fun M => normalizedRaw ends d bulk cut x - M) HE.symm).trans HS
  have HT := congrArg Matrix.transpose HS'
  simp only [Matrix.transpose_sub, Matrix.transpose_one] at HT
  have HT' := HT.trans (transpose_componentSum ends d bulk cut x)
  exact congrArg norm ((congrArg (fun M => M - 1)
    (normalizedCutMap_rightGram ends d bulk cut x hr)).trans HT')

def componentTailBound (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (ℓ : ℕ) (χ gap t : ℝ) : ℝ :=
  (Fintype.card (NonemptyFlags bulk) : ℝ) *
    ((((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
      cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap)) /
      (t / Fintype.card (NonemptyFlags bulk)) ^ (2 * ℓ))

def halfTailBound (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (ℓ : ℕ) (χ gap t : ℝ) : ℝ :=
  componentTailBound (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
    (halfCut ends bulk side) ℓ χ gap t

#print axioms half_normalizedRaw_sub_one
#print axioms half_transposeRaw_sub_one
#print axioms normalizedCutMap_rightGram
#print axioms half_rightGram_sub_one
#print axioms rightGramErrorNorm_eq
end
end ReflectedEntropy.CutGramFlatness
