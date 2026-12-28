import TensorContractions
import CenteredWick
import Mathlib.GroupTheory.Perm.Support

/-! # Actual centered Gaussian doubles and network Wick restrictions

Identity insertion and centering below are operations on actual Gaussian tensor
entries. The restricted permutation sums are derived from Gaussian integration;
no centered moment formula is assumed.
-/

namespace ReflectedEntropy.CenteredNetworkWick
noncomputable section
open MeasureTheory Equiv ComplexGaussianWick TensorNetworkWick TensorContractions
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

local instance (priority := 3000) inSubsetFintype (S : Finset α) :
    Fintype {r : α // r ∈ S} := Subtype.fintype _

def delta (i j : ι) : ℂ := if j = i then 1 else 0

def gaussianDouble (x : ι → Bool → ℝ) (i j : ι) : ℂ :=
  coordinate x i * star (coordinate x j)

def centeredDouble (x : ι → Bool → ℝ) (i j : ι) : ℂ :=
  gaussianDouble x i j - delta i j

/-- A permutation fixing the inserted identities restricts to their complement. -/
def complementPermEquiv (S : Finset α) :
    {σ : Perm α // ∀ r ∈ S, σ r = r} ≃ Perm {r : α // r ∉ S} where
  toFun σ := σ.val.subtypePerm (fun r => by
    constructor
    · intro hr hmem
      have hfix := σ.property (σ.val r) hmem
      have heq : σ.val r = r := σ.val.injective hfix
      exact hr (by rwa [← heq])
    · intro hr hmem
      exact hr (by rw [σ.property r hmem]; exact hmem))
  invFun σ := ⟨Perm.ofSubtype σ, fun r hr =>
    Perm.ofSubtype_apply_of_not_mem σ (by simpa using hr)⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro r
    change (Perm.ofSubtype (σ.val.subtypePerm _)) r = σ.val r
    by_cases hr : r ∈ S
    · rw [Perm.ofSubtype_apply_of_not_mem _ (by simpa using hr), σ.property r hr]
    · rw [Perm.ofSubtype_apply_of_mem (p := fun r => r ∉ S) (a := r) _ hr]
      rfl
  right_inv σ := by
    apply Equiv.ext
    intro r
    apply Subtype.ext
    exact Perm.ofSubtype_apply_of_mem σ r.property

/-- Factor an actual replica product into the deterministic inserted identities
and the remaining Gaussian word. -/
theorem partial_product (S : Finset α) (a b : α → ι) (x : ι → Bool → ℝ) :
    (∏ r, if r ∈ S then delta (a r) (b r) else gaussianDouble x (a r) (b r)) =
      (∏ r : {r : α // r ∈ S}, delta (a r) (b r)) *
      ((∏ r : {r : α // r ∉ S}, coordinate x (a r)) *
        ∏ r : {r : α // r ∉ S}, star (coordinate x (b r))) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun r => r ∈ S)]
  simp only [Subtype.prop, ↓reduceIte]
  congr 1
  have hfun : (fun r : {r : α // r ∉ S} =>
      if r.val ∈ S then delta (a r) (b r) else gaussianDouble x (a r) (b r)) =
      (fun r : {r : α // r ∉ S} => gaussianDouble x (a r) (b r)) :=
      funext (fun r => if_neg r.property)
  rw [hfun]
  simp only [gaussianDouble, Finset.prod_mul_distrib]

/-- Every identity-inserted product is genuinely integrable. -/
theorem partial_integrable (S : Finset α) (a b : α → ι) :
    Integrable (fun x => ∏ r, if r ∈ S then delta (a r) (b r)
      else gaussianDouble x (a r) (b r)) (complexGaussianEnsemble ι) := by
  simp_rw [partial_product]
  exact (replica_mixed_integrable (fun r : {r : α // r ∉ S} => a r)
    (fun r : {r : α // r ∉ S} => b r)).const_mul _

/-- The actual Kronecker coefficient splits over a fixed subset and its complement. -/
theorem fixed_coefficient (S : Finset α) (a b : α → ι)
    (σ : {σ : Perm α // ∀ r ∈ S, σ r = r}) :
    (∏ r, delta (a r) (b (σ.val r))) =
      (∏ r : {r : α // r ∈ S}, delta (a r) (b r)) *
        ∏ r : {r : α // r ∉ S}, delta (a r) (b (complementPermEquiv S σ r)) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun r => r ∈ S)]
  apply congrArg₂ (· * ·)
  · apply congrArg (fun f : {r : α // r ∈ S} → ℂ => ∏ r, f r)
    funext r
    rw [σ.property r r.property]
  · rfl

/-- Actual partial identity-insertion Wick integration: inserted replicas
force fixed points, with no centered Wick formula supplied as a hypothesis. -/
theorem partial_wick (S : Finset α) (a b : α → ι) :
    (∫ x, ∏ r, if r ∈ S then delta (a r) (b r)
      else gaussianDouble x (a r) (b r) ∂complexGaussianEnsemble ι) =
      ∑ σ : {σ : Perm α // ∀ r ∈ S, σ r = r},
        ∏ r, delta (a r) (b (σ.val r)) := by
  simp_rw [partial_product]
  rw [integral_const_mul, complexGaussian_wick, Finset.mul_sum]
  symm
  have H :=
    (Fintype.sum_equiv (complementPermEquiv S)
      (fun σ : {σ : Perm α // ∀ r ∈ S, σ r = r} => ∏ r, delta (a r) (b (σ.val r)))
      (fun τ : Perm {r : α // r ∉ S} =>
        (∏ r : {r : α // r ∈ S}, delta (a r) (b r)) *
          ∏ r : {r : α // r ∉ S}, delta (a r) (b (τ r)))
      (fixed_coefficient S a b))
  simp only [delta] at H
  apply H.trans
  apply Finset.sum_congr (by ext; simp)
  intro σ _
  simp only [delta]
  apply congrArg₂ (· * ·)
  all_goals
    apply Finset.prod_congr (by ext; simp)
    intro r _
    split_ifs <;> rfl

/-- The subtype Wick sum is the ordinary finite sum with the fixed-point restriction. -/
theorem partial_wick_filter (S : Finset α) (a b : α → ι) :
    (∫ x, ∏ r, if r ∈ S then delta (a r) (b r)
      else gaussianDouble x (a r) (b r) ∂complexGaussianEnsemble ι) =
      ∑ σ ∈ (Finset.univ : Finset (Perm α)).filter
        (fun σ => S ⊆ CenteredWick.fixedPointsFinset σ),
        ∏ r, delta (a r) (b (σ r)) := by
  rw [partial_wick]
  have hpred (σ : Perm α) : (∀ r ∈ S, σ r = r) ↔
      S ⊆ CenteredWick.fixedPointsFinset σ := by
    simp only [Finset.subset_iff, CenteredWick.mem_fixedPointsFinset]
  exact (Finset.sum_subtype
    (p := fun σ : Perm α => ∀ r ∈ S, σ r = r)
    ((Finset.univ : Finset (Perm α)).filter (fun σ => S ⊆ CenteredWick.fixedPointsFinset σ))
    (fun σ => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hpred σ).symm)
    (fun σ => ∏ r, delta (a r) (b (σ r)))).symm

/-- Centering is the genuine finite expansion of the product of actual
Gaussian doubles minus their identity mean. -/
theorem centered_product_expansion (a b : α → ι) (x : ι → Bool → ℝ) :
    (∏ r, centeredDouble x (a r) (b r)) =
      ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : ℂ)^S.card *
        ∏ r, if r ∈ S then delta (a r) (b r) else gaussianDouble x (a r) (b r) := by
  unfold centeredDouble
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro S hS
  have HS : S ⊆ (Finset.univ : Finset α) := Finset.mem_powerset.mp hS
  have HP := Finset.prod_piecewise (Finset.univ : Finset α) S
    (fun r => delta (a r) (b r)) (fun r => gaussianDouble x (a r) (b r))
  simp only [Finset.piecewise, Finset.univ_inter] at HP
  rw [HP]
  ring

/-- Products of the actual centered Gaussian doubles are integrable. -/
theorem centered_integrable (a b : α → ι) :
    Integrable (fun x => ∏ r, centeredDouble x (a r) (b r))
      (complexGaussianEnsemble ι) := by
  simp_rw [centered_product_expansion]
  apply integrable_finset_sum
  intro S _
  exact (partial_integrable S a b).const_mul _

/-- Genuine centered complex Gaussian Wick theorem: only derangements
survive, each with coefficient one, including repeated tensor-entry labels. -/
theorem centered_wick (a b : α → ι) :
    (∫ x, ∏ r, centeredDouble x (a r) (b r) ∂complexGaussianEnsemble ι) =
      ∑ σ ∈ (Finset.univ : Finset (Perm α)).filter (fun σ => ∀ r, σ r ≠ r),
        ∏ r, delta (a r) (b (σ r)) := by
  simp_rw [centered_product_expansion]
  rw [integral_finset_sum _ (fun S _ => (partial_integrable S a b).const_mul _)]
  simp_rw [integral_const_mul, partial_wick_filter]
  exact CenteredWick.centered_expansion_filters_derangements _ _

#print axioms partial_wick_filter
#print axioms centered_product_expansion
#print axioms centered_integrable
#print axioms centered_wick

#print axioms complementPermEquiv
#print axioms partial_product
#print axioms partial_integrable
#print axioms fixed_coefficient
#print axioms partial_wick

end
end ReflectedEntropy.CenteredNetworkWick
