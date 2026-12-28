import GaussianBlockConditional

/-! # Separate genuine conditional averages on the whole factors of a word

Independent tensor copies are retained for each factor until after its Gaussian
fiber integration and vertex Möbius centering. The resulting operator factors
on products and commutes with actual integrable finite contractions.
-/
namespace ReflectedEntropy.GaussianBlockFamilyConditional
noncomputable section
open MeasureTheory ComplexGaussianWick TensorNetworkWick GaussianBlockConditional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {D V K : Type*} [Fintype D] [Fintype V] [Fintype K]
variable {ι : V → Type*} [∀ v, Fintype (ι v)]

abbrev Choice (U : Finset V) := {S : Finset V // S ⊆ U}

def multiAverage (sets : D → Finset V) (F : (D → TensorSample ι) → ℂ)
    (x : D → TensorSample ι) : ℂ :=
  ∫ y, F (fun d => merge (sets d) (x d) (y d))
    ∂Measure.pi (fun d => tensorEnsemble (fun v : {v : V // v ∈ sets d} => ι v.val))

def multiCenteredAverage (W U : Finset V) (F : (D → TensorSample ι) → ℂ)
    (x : D → TensorSample ι) : ℂ :=
  ∑ s : D → Choice U, (∏ d, (-1 : ℂ)^(s d).val.card) *
    multiAverage (fun d => (W \ U) ∪ (s d).val) F x

/-- Actual Möbius centering is a finite sum of genuine Gaussian fiber integrals. -/
theorem centeredAverage_eq_sum_choice (W U : Finset V)
    (f : TensorSample ι → ℂ) (x : TensorSample ι) :
    centeredAverage W U f x = ∑ s : Choice U,
      (-1 : ℂ)^s.val.card * conditionalAverage ((W \ U) ∪ s.val) f x := by
  unfold centeredAverage
  exact Finset.sum_subtype _ (fun S => Finset.mem_powerset) _

/-- Gaussian integration over independent whole-factor tensor copies factors
exactly into the actual coordinate averages of those factors. -/
theorem multiAverage_product (sets : D → Finset V)
    (f : D → TensorSample ι → ℂ) (x : D → TensorSample ι) :
    multiAverage sets (fun y => ∏ d, f d (y d)) x =
      ∏ d, conditionalAverage (sets d) (f d) (x d) := by
  letI : ∀ d, MeasureSpace ((v : {v : V // v ∈ sets d}) → ι v.val → Bool → ℝ) :=
    fun d => ⟨tensorEnsemble (fun v : {v : V // v ∈ sets d} => ι v.val)⟩
  letI : ∀ d, IsProbabilityMeasure
      (volume : Measure ((v : {v : V // v ∈ sets d}) → ι v.val → Bool → ℝ)) :=
    fun d => inferInstanceAs (IsProbabilityMeasure
      (tensorEnsemble (fun v : {v : V // v ∈ sets d} => ι v.val)))
  exact integral_fintype_prod_eq_prod D (fun d y => f d (merge (sets d) (x d) y))

/-- The factorwise whole-block Gaussian average and centering really equals
the product of the individually centered whole factors. -/
theorem multiCenteredAverage_product (W U : Finset V)
    (f : D → TensorSample ι → ℂ) (x : D → TensorSample ι) :
    multiCenteredAverage W U (fun y => ∏ d, f d (y d)) x =
      ∏ d, centeredAverage W U (f d) (x d) := by
  unfold multiCenteredAverage
  simp_rw [multiAverage_product, centeredAverage_eq_sum_choice]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (by ext; simp)
  intro s _
  rw [Finset.prod_mul_distrib]

/-- Integrable finite contractions commute with independent whole-factor
Gaussian coordinate averages. -/
theorem multiAverage_contraction (sets : D → Finset V) (c : K → ℂ)
    (f : K → D → TensorSample ι → ℂ) (x : D → TensorSample ι)
    (hf : ∀ k d, Integrable (fun y => f k d (merge (sets d) (x d) y))
      (tensorEnsemble (fun v : {v : V // v ∈ sets d} => ι v.val))) :
    multiAverage sets (fun y => ∑ k, c k * ∏ d, f k d (y d)) x =
      ∑ k, c k * ∏ d, conditionalAverage (sets d) (f k d) (x d) := by
  letI : ∀ d, MeasureSpace ((v : {v : V // v ∈ sets d}) → ι v.val → Bool → ℝ) :=
    fun d => ⟨tensorEnsemble (fun v : {v : V // v ∈ sets d} => ι v.val)⟩
  letI : ∀ d, IsProbabilityMeasure
      (volume : Measure ((v : {v : V // v ∈ sets d}) → ι v.val → Bool → ℝ)) :=
    fun d => inferInstanceAs (IsProbabilityMeasure
      (tensorEnsemble (fun v : {v : V // v ∈ sets d} => ι v.val)))
  unfold multiAverage
  change (∫ y : (d : D) → (v : {v : V // v ∈ sets d}) → ι v.val → Bool → ℝ,
    ∑ k, c k * ∏ d, f k d (merge (sets d) (x d) (y d))) = _
  rw [integral_finset_sum _ (fun k _ =>
    (Integrable.fintype_prod_dep (fun d => hf k d)).const_mul (c k))]
  simp_rw [integral_const_mul]
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun z => c k * z)
    (multiAverage_product sets (f k) x))

/-- Whole-factor Möbius centering commutes with an actual finite multilinear
contraction, and acts on every factor separately. -/
theorem multiCenteredAverage_contraction (W U : Finset V) (c : K → ℂ)
    (f : K → D → TensorSample ι → ℂ) (x : D → TensorSample ι)
    (hf : ∀ (s : D → Choice U) k d,
      Integrable (fun y => f k d (merge ((W \ U) ∪ (s d).val) (x d) y))
        (tensorEnsemble (fun v : {v : V // v ∈ (W \ U) ∪ (s d).val} => ι v.val))) :
    multiCenteredAverage W U (fun y => ∑ k, c k * ∏ d, f k d (y d)) x =
      ∑ k, c k * ∏ d, centeredAverage W U (f k d) (x d) := by
  unfold multiCenteredAverage
  simp_rw [multiAverage_contraction _ c f x (hf _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_left_comm _ (c k), ← Finset.mul_sum]
  have h := multiCenteredAverage_product W U (f k) x
  unfold multiCenteredAverage at h
  simp_rw [multiAverage_product] at h
  exact congrArg (fun z => c k * z) h

/-- Applied to actual finite products of whole local block words, separate
factorwise Gaussian conditioning yields exactly the local mode factors. -/
theorem multiCenteredAverage_local_contraction (W U : Finset V) (c : K → ℂ)
    (f : K → D → (v : V) → (ι v → Bool → ℝ) → ℂ)
    (hf : ∀ k d v, Integrable (f k d v) (complexGaussianEnsemble (ι v)))
    (x : D → TensorSample ι) :
    multiCenteredAverage W U (fun y => ∑ k, c k * ∏ d, factorProduct (f k d) (y d)) x =
      ∑ k, c k * ∏ d, ∏ v, if v ∈ U then f k d v (x d v) - localMean (f k d) v
        else if v ∈ W then localMean (f k d) v else f k d v (x d v) := by
  rw [multiCenteredAverage_contraction W U c _ x
    (fun s k d => merge_factorProduct_integrable _ _ (hf k d) _)]
  simp_rw [centeredAverage_factorProduct]

#print axioms centeredAverage_eq_sum_choice
#print axioms multiAverage_product
#print axioms multiCenteredAverage_product
#print axioms multiAverage_contraction
#print axioms multiCenteredAverage_contraction
#print axioms multiCenteredAverage_local_contraction
end
end ReflectedEntropy.GaussianBlockFamilyConditional
