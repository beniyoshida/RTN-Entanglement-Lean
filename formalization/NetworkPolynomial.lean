import NetworkPolynomialParts
import NetworkReplicaMatrix

/-! # Actual tensor-network polynomials in independent real Gaussian variables -/

namespace ReflectedEntropy.NetworkPolynomial
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianMoments
open ComplexGaussianMoments ComplexGaussianWick TensorNetworkWick TensorScaling
open NetworkReplicaMatrix NetworkPolynomialParts
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]

abbrev ScalarIndex (J : V → Type*) := Sigma (fun v => J v × Bool)
abbrev Poly (J : V → Type*) := MvPolynomial (ScalarIndex J) ℂ

def flattenTensor (x : (v : V) → J v → Bool → ℝ) (q : ScalarIndex J) : ℝ :=
  x q.1 q.2.1 q.2.2

def unflattenTensor (y : ScalarIndex J → ℝ) (v : V) (j : J v) (b : Bool) : ℝ := y ⟨v, (j,b)⟩

theorem flattenTensor_measurable : Measurable (flattenTensor (J := J)) := by
  apply measurable_pi_lambda
  intro q
  exact (measurable_pi_apply q.2.2).comp
    ((measurable_pi_apply q.2.1).comp (measurable_pi_apply q.1))

theorem unflattenTensor_measurable : Measurable (unflattenTensor (J := J)) := by
  apply measurable_pi_lambda
  intro v
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro b
  exact measurable_pi_apply (⟨v,(j,b)⟩ : ScalarIndex J)

def tensorCoordinates : ((v : V) → J v → Bool → ℝ) ≃ᵐ (ScalarIndex J → ℝ) where
  toFun := flattenTensor
  invFun := unflattenTensor
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := flattenTensor_measurable
  measurable_invFun := unflattenTensor_measurable

theorem flattenTensor_measurePreserving : MeasurePreserving (flattenTensor (J := J))
    (tensorEnsemble J) (productGaussian (ScalarIndex J)) := by
  refine ⟨flattenTensor_measurable, ?_⟩
  unfold productGaussian
  apply (Measure.pi_eq _).symm
  intro s hs
  rw [Measure.map_apply flattenTensor_measurable (MeasurableSet.univ_pi hs)]
  have heq : flattenTensor ⁻¹' Set.univ.pi s = Set.univ.pi
      (fun v => Set.univ.pi (fun j => Set.univ.pi (fun b => s ⟨v,(j,b)⟩))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, flattenTensor]
    constructor
    · intro hx v j b
      exact hx ⟨v,(j,b)⟩
    · intro hx ⟨v,j,b⟩
      exact hx v j b
  rw [heq]
  letI : ∀ v, SigmaFinite (complexGaussianEnsemble (J v)) := fun _ => inferInstance
  letI : ∀ v, SigmaFinite (Measure.pi (fun _ : J v => Measure.pi (fun _ : Bool => standardGaussian))) :=
    fun v => inferInstanceAs (SigmaFinite (complexGaussianEnsemble (J v)))
  unfold tensorEnsemble complexGaussianEnsemble productGaussian
  rw [Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro v _
  exact (Fintype.prod_prod_type (fun q : J v × Bool =>
    (ProbabilityTheory.gaussianReal 0 1) (s ⟨v,q⟩))).symm

theorem unflattenTensor_measurePreserving : MeasurePreserving (unflattenTensor (J := J))
    (productGaussian (ScalarIndex J)) (tensorEnsemble J) :=
  (show MeasurePreserving (tensorCoordinates (J := J)) _ _ from
    flattenTensor_measurePreserving).symm

/-- Actual standard complex Gaussian tensor coordinate, as a complex polynomial. -/
def entryPolynomial (v : V) (j : J v) : Poly J :=
  C gaussianScale * (X ⟨v,(j,false)⟩ + C Complex.I * X ⟨v,(j,true)⟩)

theorem eval_entryPolynomial (x : (v : V) → J v → Bool → ℝ) (v : V) (j : J v) :
    evalReal (entryPolynomial v j) (flattenTensor x) = tensorEntry x v j := by
  simp [entryPolynomial, evalReal, flattenTensor, tensorEntry, coordinate, standardComplexCoordinate]

theorem entryPolynomial_totalDegree (v : V) (j : J v) : (entryPolynomial v j).totalDegree ≤ 1 := by
  unfold entryPolynomial
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · exact (totalDegree_mul _ _).trans (by simp)

/-- The boundary amplitude polynomial from the actual internal-index contraction. -/
def amplitudePolynomial {I B : Type*} [Fintype I] (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (b : B) : Poly J :=
  ∑ i, C (K b i) * ∏ v, entryPolynomial v (localAssignment v i)

theorem eval_amplitudePolynomial {I B : Type*} [Fintype I] (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (x : (v : V) → J v → Bool → ℝ) (b : B) :
    evalReal (amplitudePolynomial K localAssignment b) (flattenTensor x) =
      gaussianAmplitude K localAssignment x b := by
  unfold amplitudePolynomial gaussianAmplitude contractionAmplitude evalReal
  simp only [map_sum, map_mul, eval_C, map_prod]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact eval_entryPolynomial x v (localAssignment v i)

theorem amplitudePolynomial_totalDegree {I B : Type*} [Fintype I] (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (b : B) :
    (amplitudePolynomial K localAssignment b).totalDegree ≤ Fintype.card V := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _ : V, 1 := Finset.sum_le_sum (fun v _ => entryPolynomial_totalDegree v _)
    _ = _ := by simp

/-- The actual reduced Gram matrix with polynomial entries and genuine matrix algebra. -/
def gramPolynomial {I B C : Type*} [Fintype I] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v) : Matrix B B (Poly J) :=
  fun b b' => ∑ c, amplitudePolynomial K localAssignment (b,c) *
    conjugate (amplitudePolynomial K localAssignment (b',c))

theorem eval_gramPolynomial {I B C : Type*} [Fintype I] [Fintype B] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) (b b' : B) :
    evalReal (gramPolynomial K localAssignment b b') (flattenTensor x) =
      networkGramMatrix K localAssignment x b b' := by
  unfold gramPolynomial networkGramMatrix gaussianGram evalReal
  simp only [map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [← evalReal, eval_amplitudePolynomial, ← evalReal, eval_conjugate,
    eval_amplitudePolynomial]

theorem gramPolynomial_totalDegree {I B C : Type*} [Fintype I] [Fintype C]
    (K : B × C → I → ℂ) (localAssignment : (v : V) → I → J v) (b b' : B) :
    (gramPolynomial K localAssignment b b').totalDegree ≤ 2 * Fintype.card V := by
  apply totalDegree_finsetSum_le
  intro c _
  apply (totalDegree_mul _ _).trans
  have h1 := amplitudePolynomial_totalDegree K localAssignment (b,c)
  have h2 := (conjugate_totalDegree_le (amplitudePolynomial K localAssignment (b',c))).trans
    (amplitudePolynomial_totalDegree K localAssignment (b',c))
  omega

#print axioms flattenTensor_measurable
#print axioms unflattenTensor_measurable
#print axioms flattenTensor_measurePreserving
#print axioms unflattenTensor_measurePreserving
#print axioms eval_entryPolynomial
#print axioms entryPolynomial_totalDegree
#print axioms eval_amplitudePolynomial
#print axioms amplitudePolynomial_totalDegree
#print axioms eval_gramPolynomial
#print axioms gramPolynomial_totalDegree

end
end ReflectedEntropy.NetworkPolynomial
