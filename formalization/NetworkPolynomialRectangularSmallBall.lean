import NetworkPolynomialRectangular
import GaussianPolynomialSmallBall

/-! # Dimension-uniform small balls for actual rectangular network pairings -/

namespace ReflectedEntropy.NetworkPolynomialRectangularSmallBall
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianMoments
open NetworkPolynomialParts NetworkPolynomial NetworkPolynomialRectangular
open GaussianPolynomialSmallBall GaussianPolynomialMeanSmallBall TensorNetworkWick SchattenInequalities
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

universe u v w
variable {V : Type u} [Fintype V] {J : V → Type v} [∀ v, Fintype (J v)]
variable {A B : Type w} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Actual rectangular pairing on the original tensor sample space. -/
def actualPairing (M N : Matrix A B (Poly J)) (x : (v : V) → J v → Bool → ℝ) : ℝ :=
  (Matrix.trace ((M.map (fun p => evalReal p (flattenTensor x))) *
    (N.map (fun p => evalReal p (flattenTensor x))).conjTranspose)).re

theorem actualPairing_mean (M N : Matrix A B (Poly J)) :
    polynomialMean (rectangularWitness M N) = ∫ x, actualPairing M N x ∂tensorEnsemble J := by
  have H := (show MeasurePreserving (tensorCoordinates (J := J)) _ _ from
    flattenTensor_measurePreserving).integral_comp'
      (fun y => MvPolynomial.eval y (rectangularWitness M N))
  symm
  simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    eval_rectangularWitness, actualPairing, polynomialMean] using H

theorem actualPairing_sublevel (M N : Matrix A B (Poly J)) (t : ℝ) :
    (tensorEnsemble J).real {x | |actualPairing M N x| ≤
      t * |∫ z, actualPairing M N z ∂tensorEnsemble J|} =
    (productGaussian (ScalarIndex J)).real {y |
      |MvPolynomial.eval y (rectangularWitness M N)| ≤ t * |polynomialMean (rectangularWitness M N)|} := by
  have hs : MeasurableSet {y : ScalarIndex J → ℝ |
      |MvPolynomial.eval y (rectangularWitness M N)| ≤ t * |polynomialMean (rectangularWitness M N)|} :=
    (MvPolynomial.continuous_eval _).abs.measurable measurableSet_Iic
  rw [measureReal_def, measureReal_def, ← flattenTensor_measurePreserving.map_eq,
    Measure.map_apply flattenTensor_measurable hs]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_setOf_eq, eval_rectangularWitness,
    actualPairing_mean, actualPairing]

/-- Hölder for the same actual scalar witness, with no supplied pairing inequality. -/
theorem actualPairing_holder (M N : Matrix A B (Poly J))
    (x : (v : V) → J v → Bool → ℝ) (p q : ℝ) (hpq : p.HolderConjugate q) :
    |actualPairing M N x| ≤ schatten (M.map (fun r => evalReal r (flattenTensor x))) p *
      schatten (N.map (fun r => evalReal r (flattenTensor x))) q := by
  unfold actualPairing
  rw [← eval_rectangularWitness]
  exact rectangularWitness_holder M N (flattenTensor x) p q hpq

/-- Uniformity over all local tensor dimensions, matrix coefficients and
rectangular boundary dimensions. Only the two polynomial degrees enter. -/
theorem actualPairing_uniform_smallBall (d e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧
    ∀ (J : V → Type v) [∀ v, Fintype (J v)]
      (A B : Type w) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M N : Matrix A B (Poly J)),
      (∀ i j, (M i j).totalDegree ≤ d) → (∀ i j, (N i j).totalDegree ≤ e) →
      (∫ z, actualPairing M N z ∂tensorEnsemble J) ≠ 0 →
      (tensorEnsemble J).real {x | |actualPairing M N x| ≤
        t * |∫ z, actualPairing M N z ∂tensorEnsemble J|} ≤ ε := by
  obtain ⟨t, ht, H⟩ := gaussian_uniformMeanSmallBall.{max u v} (d+e) ε hε
  refine ⟨t, ht, ?_⟩
  intro J _ A B _ _ _ _ M N hM hN hm
  rw [actualPairing_sublevel]
  apply H (ScalarIndex J) (rectangularWitness M N)
  · exact rectangularWitness_totalDegree M N d e hM hN
  · rw [actualPairing_mean]
    exact hm

#print axioms actualPairing_mean
#print axioms actualPairing_sublevel
#print axioms actualPairing_holder
#print axioms actualPairing_uniform_smallBall

end
end ReflectedEntropy.NetworkPolynomialRectangularSmallBall
