import NetworkReplicaTaylorCorrelation
import PolynomialGramPurification

/-! # Actual raw Gaussian Gram polynomial and common Taylor approximation

Raw local doubles use the Gaussian product itself. Centered local doubles
are not substituted for them. Actual graph contraction, boundary grouping,
normalization and polynomial evaluation are verified entry by entry.
-/
namespace ReflectedEntropy.NetworkReplicaRawPolynomial
noncomputable section
open MeasureTheory Equiv Matrix MvPolynomial GaussianStein NetworkPolynomialParts NetworkPolynomial
  NetworkPolynomialPurification TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaDualSewing NetworkReplicaDualMatrix CutGramMatrix ThreeBoundarySewing
  NetworkBoundaryReindex CenteredNetworkNormalization NetworkReplicaPhysicalCorrelation
  NetworkReplicaTaylorCorrelation CenteredNetworkPhysicalRank
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

def localRawPolynomial (ends : E → V × V) (d : E → ℕ) (v : V)
    (i j : LocalIndex ends d v) : Poly (LocalIndex ends d) :=
  entryPolynomial v i * conjugate (entryPolynomial v j)

def openRawPolynomial (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (b c : Boundary ends d bulk) : Poly (LocalIndex ends d) :=
  ∑ i : (e : E) → Fin (d e), ∑ j : (e : E) → Fin (d e),
    C (boundaryKernel ends d bulk b i * boundaryKernel ends d bulk c j) *
      ∏ v : {v : V // bulk v = true}, localRawPolynomial ends d v.val
        (graphAssignment ends d v.val i) (graphAssignment ends d v.val j)

def rawMatrixPolynomial (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))] :
    Matrix (Input retain (fun v => LocalIndex ends d v.val))
      (Input retain (fun v => LocalIndex ends d v.val)) (Poly (LocalIndex ends d)) :=
  fun a b => ∑ o : Output retain (fun v => LocalIndex ends d v.val),
    openRawPolynomial ends d bulk (assemble retain a o) (assemble retain b o)

theorem eval_localRawPolynomial (ends : E → V × V) (d : E → ℕ)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (v : V) (i j : LocalIndex ends d v) :
    evalReal (localRawPolynomial ends d v i j) (flattenTensor x) =
      CenteredNetworkWick.gaussianDouble (x v) i j := by
  unfold localRawPolynomial
  simp only [evalReal, map_mul]
  change evalReal (entryPolynomial v i) (flattenTensor x) *
    evalReal (conjugate (entryPolynomial v j)) (flattenTensor x) = _
  rw [eval_conjugate, eval_entryPolynomial, eval_entryPolynomial]
  rfl

theorem eval_openRawPolynomial (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (b c : Boundary ends d bulk) :
    evalReal (openRawPolynomial ends d bulk b c) (flattenTensor x) =
      openDouble ends d bulk (rawLocal ends d bulk x) b c := by
  unfold openRawPolynomial openDouble evalReal
  simp only [map_sum, map_mul, eval_C, map_prod]
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro i _
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro j _
  congr 1
  apply Finset.prod_congr (by ext; simp only [Finset.mem_univ])
  intro v _
  exact eval_localRawPolynomial ends d x v.val _ _

theorem eval_rawMatrixPolynomial (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))]
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) (a b) :
    evalReal (rawMatrixPolynomial ends d bulk retain a b) (flattenTensor x) =
      rawDensity ends d bulk retain x a b := by
  unfold rawMatrixPolynomial rawDensity cutMatrix partialTrace evalReal
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun o _ => eval_openRawPolynomial ends d bulk x _ _)

theorem localRawPolynomial_totalDegree (ends : E → V × V) (d : E → ℕ)
    (v : V) (i j : LocalIndex ends d v) :
    (localRawPolynomial ends d v i j).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (entryPolynomial_totalDegree v i)
    ((conjugate_totalDegree_le _).trans (entryPolynomial_totalDegree v j)))

theorem openRawPolynomial_totalDegree (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (b c : Boundary ends d bulk) :
    (openRawPolynomial ends d bulk b c).totalDegree ≤ 2 * Fintype.card V := by
  unfold openRawPolynomial
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _ : {v : V // bulk v = true}, 2 := Finset.sum_le_sum (fun v _ =>
      localRawPolynomial_totalDegree ends d v.val _ _)
    _ = 2 * Fintype.card {v : V // bulk v = true} := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)

theorem rawMatrixPolynomial_totalDegree (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (retain : Terminal bulk → Bool)
    [Fintype (Output retain (fun v => LocalIndex ends d v.val))] (a b) :
    (rawMatrixPolynomial ends d bulk retain a b).totalDegree ≤ 2 * Fintype.card V := by
  apply totalDegree_finsetSum_le
  intro o _
  exact openRawPolynomial_totalDegree ends d bulk _ _

/-- Genuine polynomial entries of the effective Gram χ^C₀ R. -/
def effectiveGramPolynomial (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    Matrix (AIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val))
      (AIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val))
      (Poly (LocalIndex ends d)) :=
  fun a b => C (((χ ^ C₀ : ℝ) : ℂ) * ((bondDimension d)⁻¹ : ℂ)) *
    rawMatrixPolynomial ends d bulk (retainRegion region)
      (retainedEquiv region (fun t => LocalIndex ends d t.val) a)
      (retainedEquiv region (fun t => LocalIndex ends d t.val) b)

theorem eval_effectiveGramPolynomial (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (effectiveGramPolynomial χ C₀ ends d bulk region).map (fun p => evalReal p (flattenTensor x)) =
      ((χ ^ C₀ : ℝ) : ℂ) • normalizedRaw ends d bulk region x := by
  ext a b
  unfold effectiveGramPolynomial normalizedRaw
  rw [rawPhysical_eq_submatrix]
  change evalReal (C _ * _) (flattenTensor x) = _
  simp only [evalReal, map_mul, eval_C]
  change _ * evalReal _ (flattenTensor x) = _
  rw [eval_rawMatrixPolynomial]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, mul_assoc]

theorem effectiveGramPolynomial_totalDegree (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region) (a b) :
    (effectiveGramPolynomial χ C₀ ends d bulk region a b).totalDegree ≤ 2 * Fintype.card V := by
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  exact rawMatrixPolynomial_totalDegree ends d bulk (retainRegion region) _ _

/-- The actual cut dimension gives precisely the common inverse square-root
factor in the physical polynomial. -/
theorem inverse_sqrt_cutCard {K : Type*} [Fintype K] (χ C₀ : ℝ) (hχ : 0 < χ)
    (hcard : (Fintype.card K : ℝ) = χ ^ C₀) :
    (Real.sqrt (Fintype.card K))⁻¹ = χ ^ (-C₀ / 2) := by
  rw [hcard, Real.sqrt_eq_rpow, ← Real.rpow_mul hχ.le, ← Real.rpow_neg hχ.le]
  congr 1
  ring

section GenericEvaluation
variable {W : Type*} [Fintype W] {J : W → Type*} [∀ v, Fintype (J v)]
  {P Q K : Type*} [Fintype P] [Fintype Q] [Fintype K] [DecidableEq P] [DecidableEq Q]

/-- Direct matrix polynomial evaluation, without choosing a square-root factor. -/
theorem eval_approximation_aeval (a : ℝ) (D : ℕ)
    (R : Matrix (P × Q) (P × Q) (Poly J)) (x : ScalarIndex J → ℝ) :
    (PolynomialGramPurification.approximation (K := K) a D R).map (fun p => evalReal p x) =
      Realignment.realign (((Real.sqrt (Fintype.card K))⁻¹ : ℂ) •
        Polynomial.aeval (R.map (fun p => evalReal p x)) (PurificationTaylor.scalarPolynomial a D)) := by
  have H := eval_applyPolynomial (PurificationTaylor.scalarPolynomial a D) R x
  ext r s
  simp only [PolynomialGramPurification.approximation, Matrix.map_apply, evalReal, map_mul, eval_C,
    Realignment.realign, Matrix.smul_apply, smul_eq_mul, NetworkPolynomialRectangular.realignPolynomial]
  exact congrArg (fun z : ℂ => (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) * z)
    (congrArg (fun M : Matrix (P × Q) (P × Q) ℂ => M (r.1, s.1) (r.2, s.2)) H)
end GenericEvaluation

/-- The common Taylor polynomial used by the entropy assembly is exactly
the physical polynomial whose actual graph correlation was proved. -/
theorem eval_common_approximation {K : Type*} [Fintype K] (a : ℝ) (D : ℕ)
    (χ C₀ : ℝ) (hχ : 0 < χ) (hcard : (Fintype.card K : ℝ) = χ ^ C₀)
    (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (PolynomialGramPurification.approximation (K := K) a D
      (effectiveGramPolynomial χ C₀ ends d bulk region)).map (fun p => evalReal p (flattenTensor x)) =
      physicalPolynomial (PurificationTaylor.scalarPolynomial a D) χ C₀ ends d bulk region x := by
  rw [eval_approximation_aeval, eval_effectiveGramPolynomial, physicalPolynomial]
  have H := inverse_sqrt_cutCard (K := K) χ C₀ hχ hcard
  rw [← Complex.ofReal_inv, H]

/-- The actual common approximation has a size-independent entry degree. -/
theorem common_approximation_totalDegree {K : Type*} [Fintype K] (a : ℝ) (D : ℕ)
    (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region) (r s) :
    ((PolynomialGramPurification.approximation (K := K) a D
      (effectiveGramPolynomial χ C₀ ends d bulk region)) r s).totalDegree ≤
      (D + 1) * (2 * Fintype.card V) :=
  PolynomialGramPurification.approximation_totalDegree a D _ _
    (effectiveGramPolynomial_totalDegree χ C₀ ends d bulk region) r s

#print axioms eval_localRawPolynomial
#print axioms eval_openRawPolynomial
#print axioms eval_rawMatrixPolynomial
#print axioms localRawPolynomial_totalDegree
#print axioms openRawPolynomial_totalDegree
#print axioms rawMatrixPolynomial_totalDegree
#print axioms eval_effectiveGramPolynomial
#print axioms effectiveGramPolynomial_totalDegree
#print axioms inverse_sqrt_cutCard
#print axioms eval_approximation_aeval
#print axioms eval_common_approximation
#print axioms common_approximation_totalDegree
end
end ReflectedEntropy.NetworkReplicaRawPolynomial
