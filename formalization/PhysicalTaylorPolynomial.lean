import PhysicalTaylorMoment
import GaussianConditionalPolynomial
import NetworkPolynomialRectangular
import SchattenEnsembleInterpolation

/-! # Genuine Gaussian polynomial representatives of centered Taylor components -/
namespace ReflectedEntropy.PhysicalTaylorPolynomial
noncomputable section
open Equiv Matrix MeasureTheory MvPolynomial GaussianStein NetworkPolynomial TensorContractions TensorNetworkWick
open NetworkPolynomialWitness NetworkPolynomialRectangular GaussianConditionalPolynomial
open GaussianBlockConditional GaussianBlockFamilyConditional MatrixBlockConditional
open UnequalMatrixSewing BoundaryPermutations PhysicalCenteredPowers PhysicalCenteredMomentScaling
open PhysicalTaylorMoment UnequalReplicaMoment UnequalReplicaEnsemble CenteredNetworkNormalization
open GraphBoundarySewing ThreeBoundarySewing NetworkReplicaPhysicalCorrelation
open FlowExistence QuotientCut UnequalNetworkEnergy SingularValueMoments SchattenEnsembleInterpolation
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) squareDecidableEq (X : Type*) : DecidableEq (X × X) := Classical.decEq _
set_option maxHeartbeats 100000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

section FixedNetwork
variable (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B W U : Finset V)
local instance (priority := 3000) rowDecidableEq : DecidableEq
    (AIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val) ×
      BIndex (terminalRegion active A B) (fun t => LocalIndex ends dim t.val)) := Classical.decEq _

def centeredRawPowerPolynomial (k : ℕ) :=
  centeredMatrixPolynomial (MixedBlockConditional.bulkSet active W)
    (MixedBlockConditional.bulkSet active U) (rawGramPolynomial ends dim active A B ^ (k + 1))

theorem eval_centeredRawPowerPolynomial (k : ℕ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (centeredRawPowerPolynomial ends dim active A B W U k).map
      (fun p => evalReal p (flattenTensor x)) =
      centeredRawPower ends dim active A B W U k x := by
  rw [centeredRawPowerPolynomial, eval_centeredMatrixPolynomial]
  unfold centeredRawPower
  apply congrArg (fun M => centeredMatrix (MixedBlockConditional.bulkSet active W)
    (MixedBlockConditional.bulkSet active U) M x)
  funext y
  rw [eval_matrix_power, eval_rawGramPolynomial]

/-- This polynomial has actual finite Gaussian conditional averages as its
coefficients; evaluation is the whole-power centered Taylor component. -/
def taylorComponentPolynomial (p : Polynomial ℝ) (χ C0 : ℝ) :=
  realignPolynomial (∑ k : Fin p.natDegree,
    (C (((p.coeff (k.val + 1) * powerScale χ C0 (bondDimension dim) k.val) : ℝ) : ℂ) :
      Poly (LocalIndex ends dim)) •
      centeredRawPowerPolynomial ends dim active A B W U k.val)

theorem eval_taylorComponentPolynomial (p : Polynomial ℝ) (χ C0 : ℝ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (taylorComponentPolynomial ends dim active A B W U p χ C0).map
      (fun q => evalReal q (flattenTensor x)) =
      Realignment.realign (taylorComponent p ends dim active A B W U χ C0 x) := by
  unfold taylorComponentPolynomial
  rw [eval_realignPolynomial]
  apply congrArg Realignment.realign
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    taylorComponent, scaledCenteredPower]
  simp only [evalReal, map_sum, map_mul, eval_C]
  apply Finset.sum_congr rfl
  intro k _
  have hk := congrArg (fun M => M a b)
    (eval_centeredRawPowerPolynomial ends dim active A B W U k.val x)
  simp only [Matrix.map_apply, evalReal] at hk
  rw [hk]
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring
end FixedNetwork

/-- Actual real moments of each centered Taylor component are integrable
under the original tensor ensemble, for every order greater than one. -/
theorem taylorComponent_singularMoment_integrable (p : Polynomial ℝ)
    (ends : E → V × V) (dim : E → ℕ) (active : V → Bool) (A B W U : Finset V)
    (χ C0 q : ℝ) (hq : 1 < q) :
    Integrable (fun x => singularMoment (Realignment.realign
      (taylorComponent p ends dim active A B W U χ C0 x)) q)
      (tensorEnsemble (LocalIndex ends dim)) := by
  let P := taylorComponentPolynomial ends dim active A B W U p χ C0
  have H := polynomial_singularMoment_integrable P q hq
  have H' := (flattenTensor_measurePreserving.integrable_comp H.aestronglyMeasurable).mpr H
  apply H'.congr
  exact ae_of_all _ (fun x => congrArg (fun M => singularMoment M q)
    (eval_taylorComponentPolynomial ends dim active A B W U p χ C0 x))

#print axioms eval_centeredRawPowerPolynomial
#print axioms eval_taylorComponentPolynomial
#print axioms taylorComponent_singularMoment_integrable
end
end ReflectedEntropy.PhysicalTaylorPolynomial
