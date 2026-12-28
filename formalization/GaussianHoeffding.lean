import MatrixBlockConditional
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Exact finite Gaussian Hoeffding decomposition

Summing the whole-factor centered components over all subsets of the active
vertices reconstructs the original contraction, including outside randomness.
-/
namespace ReflectedEntropy.GaussianHoeffding
noncomputable section
open Matrix MeasureTheory GaussianBlockConditional MatrixBlockConditional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {V A B : Type*} [Fintype V]
variable {ι : V → Type*} [∀ v, Fintype (ι v)]

def mobiusTransform (W U : Finset V) (F : Finset V → ℂ) : ℂ :=
  ∑ S ∈ U.powerset, (-1 : ℂ)^S.card * F ((W \ U) ∪ S)

omit [Fintype V] in
theorem sum_mobiusTransform (W : Finset V) (F : Finset V → ℂ) :
    (∑ U ∈ W.powerset, mobiusTransform W U F) = F ∅ := by
  classical
  induction W using Finset.induction_on generalizing F with
  | empty => simp [mobiusTransform]
  | @insert v W hv ih =>
    have hl (U : Finset V) (hU : U ⊆ W) :
        mobiusTransform (insert v W) U F =
          mobiusTransform W U (fun S => F (insert v S)) := by
      unfold mobiusTransform
      apply Finset.sum_congr rfl
      intro S _
      congr 1
      congr 1
      ext a
      have hvU : v ∉ U := fun h => hv (hU h)
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
      aesop
    have hr (U : Finset V) (hU : U ⊆ W) :
        mobiusTransform (insert v W) (insert v U) F =
          mobiusTransform W U F - mobiusTransform W U (fun S => F (insert v S)) := by
      have hvU : v ∉ U := fun h => hv (hU h)
      have hd : insert v W \ insert v U = W \ U := by ext a; simp; aesop
      unfold mobiusTransform
      rw [Finset.sum_powerset_insert hvU, hd]
      have hs : (∑ S ∈ U.powerset, (-1 : ℂ)^(insert v S).card *
          F ((W \ U) ∪ insert v S)) =
          -(∑ S ∈ U.powerset, (-1 : ℂ)^S.card * F (insert v ((W \ U) ∪ S))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro S hS
        have hvS : v ∉ S := fun h => hvU (Finset.mem_powerset.mp hS h)
        rw [Finset.card_insert_of_not_mem hvS, pow_succ]
        have he : (W \ U) ∪ insert v S = insert v ((W \ U) ∪ S) := by
          ext a; simp
        rw [he]
        ring
      rw [hs]
      ring
    rw [Finset.sum_powerset_insert hv]
    have h₁ : (∑ U ∈ W.powerset, mobiusTransform (insert v W) U F) =
        ∑ U ∈ W.powerset, mobiusTransform W U (fun S => F (insert v S)) :=
      Finset.sum_congr rfl (fun U hU => hl U (Finset.mem_powerset.mp hU))
    have h₂ : (∑ U ∈ W.powerset, mobiusTransform (insert v W) (insert v U) F) =
        ∑ U ∈ W.powerset, (mobiusTransform W U F -
          mobiusTransform W U (fun S => F (insert v S))) :=
      Finset.sum_congr rfl (fun U hU => hr U (Finset.mem_powerset.mp hU))
    rw [h₁, h₂, Finset.sum_sub_distrib, ih F, ih (fun S => F (insert v S))]
    ring

omit [Fintype V] in
theorem conditionalAverage_empty (f : TensorSample ι → ℂ) (x : TensorSample ι) :
    conditionalAverage ∅ f x = f x := by
  have he (y : (v : {v : V // v ∈ (∅ : Finset V)}) → ι v.val → Bool → ℝ) :
      merge ∅ x y = x := by funext v; simp [merge]
  unfold conditionalAverage
  simp_rw [he]
  simp

/-- This is the actual Gaussian fiber-integration decomposition. It requires
no claim of independence between the resulting components. -/
theorem sum_centeredAverage (W : Finset V) (f : TensorSample ι → ℂ)
    (x : TensorSample ι) :
    (∑ U ∈ W.powerset, centeredAverage W U f x) = f x := by
  change (∑ U ∈ W.powerset, mobiusTransform W U (fun S => conditionalAverage S f x)) = _
  rw [sum_mobiusTransform, conditionalAverage_empty]

theorem sum_centeredMatrix (W : Finset V) (M : TensorSample ι → Matrix A B ℂ)
    (x : TensorSample ι) :
    (∑ U ∈ W.powerset, centeredMatrix W U M x) = M x := by
  ext a b
  simp only [Matrix.sum_apply, centeredMatrix]
  exact sum_centeredAverage W (fun y => M y a b) x

#print axioms sum_mobiusTransform
#print axioms conditionalAverage_empty
#print axioms sum_centeredAverage
#print axioms sum_centeredMatrix
end
end ReflectedEntropy.GaussianHoeffding
