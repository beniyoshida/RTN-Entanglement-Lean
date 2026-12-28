import CutGramReindex
import CutGramFlatness
import CutGramRawFlatness

/-! # Instance-independent physical operator norms -/
namespace ReflectedEntropy.CutGramNormInstances
noncomputable section
open Matrix TensorContractions NetworkReplicaGraph CutGramMatrix CutGramFlatness CutGramRawFlatness
open scoped Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

def rightGram {O I : Type*} [Fintype O] (T : Matrix O I ℂ) : Matrix I I ℂ := Tᴴ * T

theorem rightGram_irrel {O I : Type*} (Fo₁ Fo₂ : Fintype O) (T : Matrix O I ℂ) :
    @rightGram O I Fo₁ T = @rightGram O I Fo₂ T := by
  cases Subsingleton.elim Fo₁ Fo₂
  rfl

def gramError {O I : Type*} [Fintype O] [Fintype I] [DecidableEq I] (T : Matrix O I ℂ) : ℝ :=
  ‖Tᴴ * T - 1‖

def squareError {I : Type*} [Fintype I] [DecidableEq I] (S : Matrix I I ℂ) : ℝ := ‖S - 1‖

theorem gramError_irrel {O I : Type*} (Fo₁ Fo₂ : Fintype O) (Fi₁ Fi₂ : Fintype I)
    (dec₁ dec₂ : DecidableEq I) (T : Matrix O I ℂ) :
    @gramError O I Fo₁ Fi₁ dec₁ T = @gramError O I Fo₂ Fi₂ dec₂ T := by
  cases Subsingleton.elim Fo₁ Fo₂
  cases Subsingleton.elim Fi₁ Fi₂
  cases Subsingleton.elim dec₁ dec₂
  rfl

theorem squareError_irrel {I : Type*} (Fi₁ Fi₂ : Fintype I) (dec₁ dec₂ : DecidableEq I)
    (S : Matrix I I ℂ) : @squareError I Fi₁ dec₁ S = @squareError I Fi₂ dec₂ S := by
  cases Subsingleton.elim Fi₁ Fi₂
  cases Subsingleton.elim dec₁ dec₂
  rfl

variable {V E : Type*} [Fintype V] [Fintype E]

theorem normalizedCutMap_error_eq (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    [Fintype (Input cut (fun v => LocalIndex ends d v.val))]
    [Fintype (Output cut (fun v => LocalIndex ends d v.val))]
    [DecidableEq (Input cut (fun v => LocalIndex ends d v.val))]
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    gramError (normalizedCutMap ends d bulk cut x) = rightGramErrorNorm ends d bulk cut x := by
  exact gramError_irrel _ _ _ _ _ _ _

theorem normalizedRaw_error_eq (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    [Fintype (Input cut (fun v => LocalIndex ends d v.val))]
    [DecidableEq (Input cut (fun v => LocalIndex ends d v.val))]
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    squareError (CutGramSumTail.normalizedRaw ends d bulk cut x) = rawErrorNorm ends d bulk cut x := by
  exact squareError_irrel _ _ _ _ _

theorem normalizedRaw_eq_transpose_rightGram (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    [Fintype (Output cut (fun v => LocalIndex ends d v.val))]
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    CutGramSumTail.normalizedRaw ends d bulk cut x =
      (rightGram (normalizedCutMap ends d bulk cut x))ᵀ := by
  refine (CutGramRawFlatness.normalizedRaw_eq_transpose_rightGram ends d bulk cut x).trans ?_
  exact congrArg Matrix.transpose (rightGram_irrel _ _ _)

#print axioms rightGram_irrel
#print axioms normalizedRaw_eq_transpose_rightGram

#print axioms gramError_irrel
#print axioms squareError_irrel
#print axioms normalizedCutMap_error_eq
#print axioms normalizedRaw_error_eq
end
end ReflectedEntropy.CutGramNormInstances
