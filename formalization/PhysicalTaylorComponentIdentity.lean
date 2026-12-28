import PhysicalTaylorMoment
import NetworkReplicaTaylorCorrelation
import GaussianHoeffding

/-! # Exact whole-matrix Taylor Hoeffding decomposition

The finite Taylor expansion commutes with actual Gaussian fiber averages.
Conditional integrability is obtained from the network's polynomial entries.
-/
namespace ReflectedEntropy.PhysicalTaylorComponentIdentity
noncomputable section
open Matrix MeasureTheory GaussianStein NetworkPolynomial GaussianBlockConditional
  GaussianPolynomialConditional MatrixBlockConditional GaussianHoeffding
  TensorContractions TensorNetworkWick PhysicalCenteredPowers PhysicalCenteredMomentScaling
  PhysicalTaylorMoment NetworkReplicaPhysicalCorrelation NetworkReplicaTaylorCorrelation
  GraphBoundarySewing ThreeBoundarySewing CenteredNetworkNormalization MixedBlockConditional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) squareDecidableEq (X : Type*) : DecidableEq (X × X) := Classical.decEq _
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false

section ConditionalLinearity
variable {V I J K : Type*} [Fintype V] [Fintype K]
variable {ι : V → Type*} [∀ v, Fintype (ι v)]

/-- Finite linearity of the actual conditional Gaussian integral. -/
theorem conditionalAverage_sum_real_smul (S : Finset V) (c : K → ℝ)
    (f : K → TensorSample ι → ℂ) (x : TensorSample ι)
    (hf : ∀ k, Integrable (fun y => f k (merge S x y))
      (tensorEnsemble (fun v : {v : V // v ∈ S} => ι v.val))) :
    conditionalAverage S (fun y => ∑ k, c k • f k y) x =
      ∑ k, c k • conditionalAverage S (f k) x := by
  unfold conditionalAverage
  dsimp only
  calc
    _ = ∑ k, ∫ y, c k • f k (merge S x y)
        ∂tensorEnsemble (fun v : {v : V // v ∈ S} => ι v.val) := by
      exact integral_finset_sum Finset.univ (fun k _ => (hf k).smul (c k))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact integral_smul (c k) _

/-- The entrywise whole-matrix centering is real-linear on every finite family
whose entries have actual integrable Gaussian fibers. -/
theorem centeredMatrix_sum_real_smul (W U : Finset V) (c : K → ℝ)
    (M : K → TensorSample ι → Matrix I J ℂ) (x : TensorSample ι)
    (hM : ∀ S k a b, Integrable (fun y => M k (merge S x y) a b)
      (tensorEnsemble (fun v : {v : V // v ∈ S} => ι v.val))) :
    centeredMatrix W U (fun y => ∑ k, c k • M k y) x =
      ∑ k, c k • centeredMatrix W U (M k) x := by
  ext a b
  simp only [centeredMatrix, Matrix.sum_apply, Matrix.smul_apply]
  unfold centeredAverage
  simp_rw [conditionalAverage_sum_real_smul _ c (fun k y => M k y a b) x
    (fun k => hM _ k a b)]
  simp only [Complex.real_smul, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro S _
  ring
end ConditionalLinearity

/-- Removing the exactly zero constant coefficient gives the actual finite
positive-power matrix Taylor expansion. -/
theorem scaled_aeval_positive_fin {I : Type*} [Fintype I] [DecidableEq I]
    (p : Polynomial ℝ) (hp0 : p.eval 0 = 0) (χ C0 b : ℝ) (M : Matrix I I ℂ) :
    ((χ^(-C0/2) : ℝ) : ℂ) •
      Polynomial.aeval ((((χ^C0 / b) : ℝ) : ℂ) • M) p =
      ∑ k : Fin p.natDegree,
        (p.coeff (k.val + 1) * powerScale χ C0 b k.val) • M^(k.val + 1) := by
  have hp : Polynomial.aeval ((((χ^C0 / b) : ℝ) : ℂ) • M) p =
      ∑ k : Fin p.natDegree, p.coeff (k.val + 1) •
        (((((χ^C0 / b) : ℝ) : ℂ) • M)^(k.val + 1)) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
    simp only [Polynomial.coeff_zero_eq_eval_zero, hp0, zero_smul, add_zero]
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  rw [hp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow]
  ext a b
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, powerScale,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

variable {V E : Type*} [Fintype V] [Fintype E]

section FixedNetwork
variable (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B : Finset V)
local instance (priority := 3000) rowDecidableEq : DecidableEq
    (AIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val) ×
      BIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val)) := Classical.decEq _

/-- Actual network matrix powers remain integrable after fixing arbitrary
complementary tensor coordinates. -/
theorem rawPower_merge_integrable (S : Finset V) (k : ℕ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) (a b) :
    Integrable (fun y => (rawPhysical ends dim active (terminalRegion active A B)
      (merge S x y) ^ (k + 1)) a b)
      (tensorEnsemble (fun v : {v : V // v ∈ S} => LocalIndex ends dim v.val)) := by
  have he (z : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
      evalReal ((rawGramPolynomial ends dim active A B ^ (k + 1)) a b)
        (flattenTensor z) =
        (rawPhysical ends dim active (terminalRegion active A B) z ^ (k + 1)) a b := by
    have H := congrArg (fun M => M a b)
      (show (rawGramPolynomial ends dim active A B ^ (k + 1)).map
        (fun p => evalReal p (flattenTensor z)) = _ by
          rw [NetworkPolynomialWitness.eval_matrix_power, eval_rawGramPolynomial])
    exact H
  exact (polynomial_merge_integrable S x
    ((rawGramPolynomial ends dim active A B ^ (k + 1)) a b)).congr
      (Filter.Eventually.of_forall (fun y => he (merge S x y)))

/-- The graph-centered Taylor component is exactly the whole-factor
Hoeffding component of the actual purification polynomial. -/
theorem taylorComponent_eq_centeredMatrix (p : Polynomial ℝ) (hp0 : p.eval 0 = 0)
    (W U : Finset V) (χ C0 : ℝ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    taylorComponent p ends dim active A B W U χ C0 x =
      centeredMatrix (bulkSet active W) (bulkSet active U)
        (fun y => ((χ^(-C0/2) : ℝ) : ℂ) •
          Polynomial.aeval (((χ^C0 : ℝ) : ℂ) •
            normalizedRaw ends dim active (terminalRegion active A B) y) p) x := by
  have he (y : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
      ((χ^(-C0/2) : ℝ) : ℂ) • Polynomial.aeval (((χ^C0 : ℝ) : ℂ) •
        normalizedRaw ends dim active (terminalRegion active A B) y) p =
      ∑ k : Fin p.natDegree,
        (p.coeff (k.val + 1) * powerScale χ C0 (bondDimension dim) k.val) •
          rawPhysical ends dim active (terminalRegion active A B) y ^ (k.val + 1) := by
    unfold normalizedRaw
    rw [smul_smul]
    have hs : ((χ^C0 : ℝ) : ℂ) * (bondDimension dim : ℂ)⁻¹ =
        ((χ^C0 / bondDimension dim : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv, Complex.ofReal_mul]
    rw [hs]
    exact scaled_aeval_positive_fin p hp0 χ C0 _ _
  rw [show (fun y => ((χ^(-C0/2) : ℝ) : ℂ) •
      Polynomial.aeval (((χ^C0 : ℝ) : ℂ) •
        normalizedRaw ends dim active (terminalRegion active A B) y) p) = _ from funext he]
  rw [centeredMatrix_sum_real_smul _ _ _ _ x
    (fun S k a b => rawPower_merge_integrable ends dim active A B S k.val x a b)]
  unfold taylorComponent scaledCenteredPower centeredRawPower
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul]

end FixedNetwork

/-- Matrix polynomial evaluation is independent of finite enumeration and
of the proof of decidable index equality. -/
theorem matrixAeval_congr_fintype {I : Type*}
    (fi gi : Fintype I) (di ei : DecidableEq I) (M N : Matrix I I ℂ)
    (p : Polynomial ℝ) (h : M = N) :
    (letI := fi; letI := di; Polynomial.aeval M p) =
      (letI := gi; letI := ei; Polynomial.aeval N p) := by
  cases Subsingleton.elim fi gi
  cases Subsingleton.elim di ei
  exact congrArg (fun Q : Matrix I I ℂ => Polynomial.aeval Q p) h

/-- Realignment only reindexes entries, so it commutes exactly with the
actual Gaussian whole-matrix conditional centering. -/
theorem centeredMatrix_realign {V A B : Type*} [Fintype V]
    {ι : V → Type*} [∀ v, Fintype (ι v)]
    (W U : Finset V) (M : TensorSample ι → Matrix (A × B) (A × B) ℂ)
    (x : TensorSample ι) :
    centeredMatrix W U (fun y => Realignment.realign (M y)) x =
      Realignment.realign (centeredMatrix W U M x) := by
  ext a b
  rfl

/-- Restricting an already active set to active vertices does nothing. -/
theorem bulkSet_eq_of_subset (active : V → Bool) (W J : Finset V)
    (hJ : J ⊆ bulkSet active W) : bulkSet active J = J := by
  ext v
  simp only [bulkSet, Finset.mem_filter]
  constructor
  · exact And.left
  · intro hv
    exact ⟨hv, (Finset.mem_filter.mp (hJ hv)).2⟩

section FixedNetworkRealign
variable (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B : Finset V)
local instance (priority := 3000) rowRealignDecidableEq : DecidableEq
    (AIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val) ×
      BIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val)) := Classical.decEq _

theorem realign_taylorComponent_eq_centeredMatrix
    (p : Polynomial ℝ) (hp0 : p.eval 0 = 0) (W U : Finset V) (χ C0 : ℝ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    Realignment.realign (taylorComponent p ends dim active A B W U χ C0 x) =
      centeredMatrix (bulkSet active W) (bulkSet active U)
        (physicalPolynomial p χ C0 ends dim active (terminalRegion active A B)) x := by
  let M := fun y : (v : V) → LocalIndex ends dim v → Bool → ℝ =>
    ((χ^(-C0/2) : ℝ) : ℂ) •
      Polynomial.aeval (((χ^C0 : ℝ) : ℂ) •
        normalizedRaw ends dim active (terminalRegion active A B) y) p
  have he (y : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
      physicalPolynomial p χ C0 ends dim active (terminalRegion active A B) y =
        Realignment.realign (M y) := by
    unfold physicalPolynomial
    dsimp only [M]
    apply congrArg Realignment.realign
    apply congrArg (fun Q => ((χ^(-C0/2) : ℝ) : ℂ) • Q)
    exact matrixAeval_congr_fintype _ _ _ _ _ _ p rfl
  have h := taylorComponent_eq_centeredMatrix ends dim active A B p hp0 W U χ C0 x
  have hr := congrArg Realignment.realign h
  have hc := centeredMatrix_realign (bulkSet active W) (bulkSet active U) M x
  have ht := congrArg (fun F => centeredMatrix (bulkSet active W) (bulkSet active U) F x)
    (funext he)
  exact hr.trans (hc.symm.trans ht.symm)

/-- Summing the actual centered Taylor components over every active subset
reconstructs the actual realigned purification polynomial, pointwise. -/
theorem sum_realign_taylorComponent
    (p : Polynomial ℝ) (hp0 : p.eval 0 = 0) (W : Finset V) (χ C0 : ℝ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (∑ U ∈ (bulkSet active W).powerset,
      Realignment.realign (taylorComponent p ends dim active A B W U χ C0 x)) =
      physicalPolynomial p χ C0 ends dim active (terminalRegion active A B) x := by
  calc
    _ = ∑ U ∈ (bulkSet active W).powerset,
        centeredMatrix (bulkSet active W) U
          (physicalPolynomial p χ C0 ends dim active (terminalRegion active A B)) x := by
      apply Finset.sum_congr rfl
      intro U hU
      exact (realign_taylorComponent_eq_centeredMatrix ends dim active A B p hp0 W U χ C0 x).trans
        (congrArg (fun Z => centeredMatrix (bulkSet active W) Z
          (physicalPolynomial p χ C0 ends dim active (terminalRegion active A B)) x)
          (bulkSet_eq_of_subset active W U (Finset.mem_powerset.mp hU)))
    _ = _ := sum_centeredMatrix _ _ x
end FixedNetworkRealign

#print axioms conditionalAverage_sum_real_smul
#print axioms centeredMatrix_sum_real_smul
#print axioms scaled_aeval_positive_fin
#print axioms rawPower_merge_integrable
#print axioms taylorComponent_eq_centeredMatrix
#print axioms matrixAeval_congr_fintype
#print axioms centeredMatrix_realign
#print axioms bulkSet_eq_of_subset
#print axioms realign_taylorComponent_eq_centeredMatrix
#print axioms sum_realign_taylorComponent
end
end ReflectedEntropy.PhysicalTaylorComponentIdentity
