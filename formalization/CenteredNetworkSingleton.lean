import CenteredNetworkSingleBlock
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # A genuine singleton factor in a mixed Gaussian replica word -/
namespace ReflectedEntropy.CenteredNetworkSingleton
noncomputable section
open MeasureTheory Equiv ComplexGaussianWick CenteredNetworkWick CenteredNetworkBlocks
  CenteredNetworkSingleBlock
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
local instance (priority := 3000) eqSubtypeFintype (r₀ : α) :
    Fintype {r : α // r = r₀} := Subtype.fintype _

theorem gaussianDouble_mean (i j : ι) :
    (∫ x, gaussianDouble x i j ∂complexGaussianEnsemble ι) = delta i j := by
  classical
  have H := complexGaussian_wick (fun _ : Unit => i) (fun _ : Unit => j)
  simpa only [Fintype.prod_unique, Fintype.sum_unique,
    gaussianDouble, delta] using H

/-- A singleton block word is the actual one Gaussian double. -/
theorem blockWord_singleton (tag : α → β) (a b : α → ι) (c : β) (r₀ : α)
    (hfiber : ∀ r, tag r = c ↔ r = r₀) (x : ι → Bool → ℝ) :
    blockWord tag a b c x = gaussianDouble x (a r₀) (b r₀) := by
  classical
  unfold blockWord
  rw [Finset.prod_eq_single ⟨r₀, (hfiber r₀).mpr rfl⟩]
  · intro r _ hr
    exact (hr (Subtype.ext ((hfiber r.val).mp r.property))).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Its actual Gaussian mean is the identity matrix entry. -/
theorem blockMean_singleton (tag : α → β) (a b : α → ι) (c : β) (r₀ : α)
    (hfiber : ∀ r, tag r = c ↔ r = r₀) :
    blockMean tag a b c = delta (a r₀) (b r₀) := by
  unfold blockMean
  simp_rw [blockWord_singleton tag a b c r₀ hfiber]
  exact gaussianDouble_mean _ _

/-- A product selecting one replica factors as that value and the product
of the remaining replicas. -/
theorem singleton_product (r₀ : α) (A : ℂ) (f : α → ℂ) :
    (∏ r, if r = r₀ then A else f r) =
      A * ∏ r : {r : α // r ≠ r₀}, f r.val := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun r => r = r₀)]
  apply congrArg₂ (· * ·)
  · rw [Finset.prod_eq_single ⟨r₀, rfl⟩]
    · exact if_pos rfl
    · intro r _ hr
      exact (hr (Subtype.ext r.property)).elim
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · apply Finset.prod_congr rfl
    intro r _
    rw [if_neg r.property]

/-- Averaging the actual singleton whole block inserts precisely its
identity mean and leaves all other Gaussian doubles intact. -/
theorem averagedWord_singleton (tag : α → β) (a b : α → ι) (c : β) (r₀ : α)
    (hfiber : ∀ r, tag r = c ↔ r = r₀) (x : ι → Bool → ℝ) :
    averagedWord tag a b c x =
      delta (a r₀) (b r₀) *
        ∏ r : {r : α // r ≠ r₀}, gaussianDouble x (a r.val) (b r.val) := by
  classical
  unfold averagedWord
  rw [partialProduct_factor]
  have HM : (∏ q, if q ∈ ({c} : Finset β) then blockMean tag a b q else (1 : ℂ)) =
      blockMean tag a b c := by
    simp only [Finset.mem_singleton]
    simpa only [Finset.mem_univ, if_true] using
      Finset.prod_ite_eq' (Finset.univ : Finset β) c (fun q => blockMean tag a b q)
  rw [HM, blockMean_singleton tag a b c r₀ hfiber, remaining_blockWord]
  apply congrArg (fun z : ℂ => delta (a r₀) (b r₀) * z)
  let e : {r : α // tag r ∉ ({c} : Finset β)} ≃ {r : α // r ≠ r₀} :=
    Equiv.subtypeEquivRight (fun r => by simp only [Finset.mem_singleton, hfiber r])
  have H := Equiv.prod_comp e (fun r => gaussianDouble x (a r.val) (b r.val))
  refine Eq.trans ?_ H
  apply Finset.prod_congr (by ext; simp)
  intro r _
  rfl

/-- A genuine selected component local matrix produces precisely the dual
factor word, including its actual one-factor Gaussian centering. -/
theorem dualWord_singleton (center : Bool) (tag : α → β) (a b : α → ι) (c : β) (r₀ : α)
    (hfiber : ∀ r, tag r = c ↔ r = r₀) (x : ι → Bool → ℝ) :
    (∏ r, if r = r₀ then
      (if center = true then centeredDouble x (a r) (b r) else delta (a r) (b r))
      else gaussianDouble x (a r) (b r)) = dualWord center tag a b c x := by
  classical
  have HE : (fun r => if r = r₀ then
      (if center = true then centeredDouble x (a r) (b r) else delta (a r) (b r))
      else gaussianDouble x (a r) (b r)) =
      (fun r => if r = r₀ then
        (if center = true then centeredDouble x (a r₀) (b r₀) else delta (a r₀) (b r₀))
        else gaussianDouble x (a r) (b r)) := by
    funext r
    split_ifs with h <;> simp_all
  rw [HE, singleton_product]
  unfold dualWord
  by_cases hc : center = true
  · simp only [hc, if_true]
    unfold centeredWord rawWord
    rw [averagedWord_singleton tag a b c r₀ hfiber]
    have H : (∏ r, gaussianDouble x (a r) (b r)) =
        gaussianDouble x (a r₀) (b r₀) *
          ∏ r : {r : α // r ≠ r₀}, gaussianDouble x (a r.val) (b r.val) := by
      have HE : (fun r => if r = r₀ then gaussianDouble x (a r₀) (b r₀)
          else gaussianDouble x (a r) (b r)) = (fun r => gaussianDouble x (a r) (b r)) := by
        funext r
        split_ifs with h
        · rw [h]
        · rfl
      simpa only [HE] using singleton_product r₀
        (gaussianDouble x (a r₀) (b r₀)) (fun r => gaussianDouble x (a r) (b r))
    rw [H]
    unfold centeredDouble
    ring
  · simp only [hc, Bool.false_eq_true, if_false]
    exact (averagedWord_singleton tag a b c r₀ hfiber x).symm

#print axioms gaussianDouble_mean
#print axioms blockWord_singleton
#print axioms blockMean_singleton
#print axioms singleton_product
#print axioms averagedWord_singleton
#print axioms dualWord_singleton
end
end ReflectedEntropy.CenteredNetworkSingleton
