import CenteredNetworkBlocks

/-! # Genuine coordinate Gaussian averages of whole block contractions

A conditional average integrates exactly the chosen vertex tensor coordinates.
Its Möbius centering is derived on finite factorized contractions, giving a
whole-block mean or whole-block centered factor at each selected vertex.
-/

namespace ReflectedEntropy.GaussianBlockConditional
noncomputable section
open MeasureTheory ComplexGaussianWick TensorNetworkWick CenteredNetworkBlocks
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {V K : Type*} [Fintype V] [Fintype K]
variable {ι : V → Type*} [∀ v, Fintype (ι v)]

abbrev TensorSample (ι : V → Type*) := (v : V) → ι v → Bool → ℝ

def merge (S : Finset V) (x : TensorSample ι)
    (y : (v : {v : V // v ∈ S}) → ι v.val → Bool → ℝ) : TensorSample ι :=
  fun v => if h : v ∈ S then y ⟨v, h⟩ else x v

/-- Actual Gaussian fiber integration over the indicated vertex coordinates. -/
def conditionalAverage (S : Finset V) (f : TensorSample ι → ℂ) (x : TensorSample ι) : ℂ :=
  ∫ y, f (merge S x y) ∂tensorEnsemble (fun v : {v : V // v ∈ S} => ι v.val)

def localMean (f : (v : V) → (ι v → Bool → ℝ) → ℂ) (v : V) : ℂ :=
  ∫ y, f v y ∂complexGaussianEnsemble (ι v)

def factorProduct (f : (v : V) → (ι v → Bool → ℝ) → ℂ) (x : TensorSample ι) : ℂ :=
  ∏ v, f v (x v)

/-- Integrating selected coordinates gives precisely their actual local
Gaussian means, leaving every other tensor coordinate fixed. -/
theorem conditionalAverage_factorProduct (S : Finset V)
    (f : (v : V) → (ι v → Bool → ℝ) → ℂ) (x : TensorSample ι) :
    conditionalAverage S (factorProduct f) x =
      ∏ v, if v ∈ S then localMean f v else f v (x v) := by
  classical
  have hs (y : (v : {v : V // v ∈ S}) → ι v.val → Bool → ℝ) :
      factorProduct f (merge S x y) =
        (∏ v : {v : V // v ∈ S}, f v.val (y v)) *
          ∏ v : {v : V // v ∉ S}, f v.val (x v.val) := by
    unfold factorProduct
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ S)]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr (by ext; simp)
      intro v _
      simp only [merge, dif_pos v.property]
    · apply Finset.prod_congr (by ext; simp)
      intro v _
      simp only [merge, dif_neg v.property]
  unfold conditionalAverage
  simp_rw [hs]
  letI : ∀ v : {v : V // v ∈ S}, MeasureSpace (ι v.val → Bool → ℝ) :=
    fun v => ⟨complexGaussianEnsemble (ι v.val)⟩
  letI : ∀ v : {v : V // v ∈ S}, IsProbabilityMeasure (volume : Measure (ι v.val → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (ι v.val)))
  change (∫ y : (v : {v : V // v ∈ S}) → ι v.val → Bool → ℝ,
    (∏ v, f v.val (y v)) * ∏ v : {v : V // v ∉ S}, f v.val (x v.val)) = _
  rw [integral_mul_const, integral_fintype_prod_eq_prod]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ S)]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr (by ext; simp)
    intro v _
    simp only [if_pos v.property]
    rfl
  · apply Finset.prod_congr (by ext; simp)
    intro v _
    simp only [if_neg v.property]

/-- The actual conditional integrand of a product of integrable local block
words is integrable. -/
theorem merge_factorProduct_integrable (S : Finset V)
    (f : (v : V) → (ι v → Bool → ℝ) → ℂ)
    (hf : ∀ v, Integrable (f v) (complexGaussianEnsemble (ι v))) (x : TensorSample ι) :
    Integrable (fun y => factorProduct f (merge S x y))
      (tensorEnsemble (fun v : {v : V // v ∈ S} => ι v.val)) := by
  classical
  letI : ∀ v : {v : V // v ∈ S}, MeasureSpace (ι v.val → Bool → ℝ) :=
    fun v => ⟨complexGaussianEnsemble (ι v.val)⟩
  letI : ∀ v : {v : V // v ∈ S}, IsProbabilityMeasure (volume : Measure (ι v.val → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (ι v.val)))
  have h (y : (v : {v : V // v ∈ S}) → ι v.val → Bool → ℝ) :
      factorProduct f (merge S x y) =
        (∏ v : {v : V // v ∈ S}, f v.val (y v)) *
          ∏ v : {v : V // v ∉ S}, f v.val (x v.val) := by
    unfold factorProduct
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ S)]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr (by ext; simp)
      intro v _
      simp only [merge, dif_pos v.property]
    · apply Finset.prod_congr (by ext; simp)
      intro v _
      simp only [merge, dif_neg v.property]
  simp_rw [h]
  exact (Integrable.fintype_prod_dep (fun v => hf v.val)).mul_const _

/-- Coordinate Gaussian averaging commutes with an actual finite contraction
of whole vertex-block words. -/
theorem conditionalAverage_contraction (S : Finset V) (c : K → ℂ)
    (f : K → (v : V) → (ι v → Bool → ℝ) → ℂ)
    (hf : ∀ k v, Integrable (f k v) (complexGaussianEnsemble (ι v))) (x : TensorSample ι) :
    conditionalAverage S (fun y => ∑ k, c k * factorProduct (f k) y) x =
      ∑ k, c k * ∏ v, if v ∈ S then localMean (f k) v else f k v (x v) := by
  unfold conditionalAverage
  rw [integral_finset_sum _ (fun k _ =>
    (merge_factorProduct_integrable S (f k) (hf k) x).const_mul (c k))]
  simp_rw [integral_const_mul]
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun z => c k * z)
    (conditionalAverage_factorProduct S (f k) x))

/-- Gaussian averaging outside U, followed by genuine vertex Möbius
centering in U. All averages act on the entire factor being centered. -/
def centeredAverage (W U : Finset V) (f : TensorSample ι → ℂ) (x : TensorSample ι) : ℂ :=
  ∑ S ∈ U.powerset, (-1 : ℂ)^S.card * conditionalAverage ((W \ U) ∪ S) f x

/-- The finite inclusion-exclusion identity behind whole-vertex centering. -/
theorem mobius_product (W U : Finset V) (a b : V → ℂ) :
    (∑ S ∈ U.powerset, (-1 : ℂ)^S.card *
      ∏ v, if v ∈ (W \ U) ∪ S then b v else a v) =
      ∏ v, if v ∈ U then a v - b v else if v ∈ W then b v else a v := by
  classical
  let o := ∏ v ∈ (Finset.univ : Finset V) \ U, if v ∈ W then b v else a v
  have hs (S : Finset V) (hS : S ⊆ U) :
      (∏ v, if v ∈ (W \ U) ∪ S then b v else a v) =
        o * ((∏ v ∈ U \ S, a v) * ∏ v ∈ S, b v) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ U)]
    have h₁ : (∏ v ∈ (Finset.univ : Finset V) \ U,
        if v ∈ (W \ U) ∪ S then b v else a v) = o := by
      apply Finset.prod_congr rfl
      intro v hv
      have hu := (Finset.mem_sdiff.mp hv).2
      have hn : v ∉ S := fun h => hu (hS h)
      simp only [Finset.mem_union, Finset.mem_sdiff, hu, not_false_eq_true,
        and_true, hn, or_false]
    have h₂ : (∏ v ∈ U, if v ∈ (W \ U) ∪ S then b v else a v) =
        (∏ v ∈ S, b v) * ∏ v ∈ U \ S, a v := by
      have hp := Finset.prod_piecewise U S b a
      rw [Finset.inter_eq_right.mpr hS] at hp
      apply Eq.trans ?_ hp
      apply Finset.prod_congr rfl
      intro v hv
      simp only [Finset.piecewise, Finset.mem_union, Finset.mem_sdiff,
        hv, not_true_eq_false, and_false, false_or]
    rw [h₁, h₂]
    ring
  have ht : (∏ v, if v ∈ U then a v - b v else if v ∈ W then b v else a v) =
      o * ∏ v ∈ U, (a v - b v) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ U)]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro v hv
      exact if_neg (Finset.mem_sdiff.mp hv).2
    · apply Finset.prod_congr rfl
      intro v hv
      exact if_pos hv
  calc
    _ = o * ∏ v ∈ U, (a v - b v) := by
      rw [Finset.prod_sub, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      calc
        _ = (-1 : ℂ)^S.card * (o * ((∏ v ∈ U \ S, a v) * ∏ v ∈ S, b v)) :=
          congrArg (fun z : ℂ => (-1 : ℂ)^S.card * z) (hs S (Finset.mem_powerset.mp hS))
        _ = _ := by ring
    _ = _ := by
      apply ht.symm.trans
      apply Finset.prod_congr (by ext; simp)
      intro v _
      rfl

/-- Actual coordinate Gaussian averaging and Möbius centering transform each
whole vertex-block word into its centered/averaged/raw local factor. -/
theorem centeredAverage_factorProduct (W U : Finset V)
    (f : (v : V) → (ι v → Bool → ℝ) → ℂ) (x : TensorSample ι) :
    centeredAverage W U (factorProduct f) x =
      ∏ v, if v ∈ U then f v (x v) - localMean f v
        else if v ∈ W then localMean f v else f v (x v) := by
  unfold centeredAverage
  simp_rw [conditionalAverage_factorProduct]
  exact mobius_product W U _ _

/-- The same actual centering identity commutes with every finite tensor
contraction; integrability is supplied by its local whole-block words. -/
theorem centeredAverage_contraction (W U : Finset V) (c : K → ℂ)
    (f : K → (v : V) → (ι v → Bool → ℝ) → ℂ)
    (hf : ∀ k v, Integrable (f k v) (complexGaussianEnsemble (ι v))) (x : TensorSample ι) :
    centeredAverage W U (fun y => ∑ k, c k * factorProduct (f k) y) x =
      ∑ k, c k * ∏ v, if v ∈ U then f k v (x v) - localMean (f k) v
        else if v ∈ W then localMean (f k) v else f k v (x v) := by
  unfold centeredAverage
  simp_rw [conditionalAverage_contraction _ c f hf]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_left_comm _ (c k), ← Finset.mul_sum]
  exact congrArg (fun z => c k * z) (mobius_product W U _ _)

#print axioms mobius_product
#print axioms centeredAverage_factorProduct
#print axioms centeredAverage_contraction
#print axioms conditionalAverage_factorProduct
#print axioms merge_factorProduct_integrable
#print axioms conditionalAverage_contraction

end
end ReflectedEntropy.GaussianBlockConditional
