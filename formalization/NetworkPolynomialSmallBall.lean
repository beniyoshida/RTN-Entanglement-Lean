import NetworkPolynomialPurification
import GaussianPolynomialSmallBall

/-! # Actual dimension-uniform Gaussian anti-concentration for network witnesses

The witness polynomial is constructed from the network, not supplied by a
hypothesis. Its actual tensor Gaussian law and its actual expectation are
transported to the proved finite-product Gaussian small-ball theorem.
-/

namespace ReflectedEntropy.NetworkPolynomialSmallBall
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianMoments
open NetworkPolynomialParts NetworkPolynomial NetworkPolynomialWitness NetworkPolynomialPurification
open NetworkReplicaMatrix TensorNetworkWick GaussianPolynomialSmallBall GaussianPolynomialMeanSmallBall
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

universe u v w
variable {V : Type u} [Fintype V] {J : V → Type v} [∀ v, Fintype (J v)]
variable {B : Type w} [Fintype B] [DecidableEq B]

def actualWitness {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m : ℕ) (x : (v : V) → J v → Bool → ℝ) : ℝ :=
  (Matrix.trace (Polynomial.aeval (networkGramMatrix K localAssignment x) a *
    (networkGramMatrix L localAssignment x ^ m).conjTranspose)).re

theorem actualWitness_mean {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v) (m : ℕ) :
    polynomialMean (purificationWitness a K L localAssignment m) =
      ∫ x, actualWitness a K L localAssignment m x ∂tensorEnsemble J := by
  have H := (show MeasurePreserving (tensorCoordinates (J := J)) _ _ from
    flattenTensor_measurePreserving).integral_comp'
      (fun y => MvPolynomial.eval y (purificationWitness a K L localAssignment m))
  symm
  simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    eval_purificationWitness, actualWitness, polynomialMean] using H

/-- Exact transport of the actual scalar witness event and its expectation. -/
theorem actualWitness_sublevel {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v)
    (m : ℕ) (t : ℝ) :
    (tensorEnsemble J).real {x | |actualWitness a K L localAssignment m x| ≤
      t * |∫ z, actualWitness a K L localAssignment m z ∂tensorEnsemble J|} =
    (productGaussian (ScalarIndex J)).real {y |
      |MvPolynomial.eval y (purificationWitness a K L localAssignment m)| ≤
        t * |polynomialMean (purificationWitness a K L localAssignment m)|} := by
  have hs : MeasurableSet {y : ScalarIndex J → ℝ |
      |MvPolynomial.eval y (purificationWitness a K L localAssignment m)| ≤
        t * |polynomialMean (purificationWitness a K L localAssignment m)|} :=
    (MvPolynomial.continuous_eval _).abs.measurable measurableSet_Iic
  rw [measureReal_def, measureReal_def, ← flattenTensor_measurePreserving.map_eq,
    Measure.map_apply flattenTensor_measurable hs]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_setOf_eq, eval_purificationWitness,
    actualWitness_mean, actualWitness]

/-- Uniformity over all local tensor dimensions and all deterministic network
coefficients. Only the graph vertex count and purification replica degrees enter. -/
theorem actualWitness_uniform_smallBall (D m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧
    ∀ (J : V → Type v) [∀ v, Fintype (J v)]
      (I C : Type v) [Fintype I] [Fintype C]
      (a : Polynomial ℝ) (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v),
      a.natDegree ≤ D →
      (∫ z, actualWitness a K L localAssignment m z ∂tensorEnsemble J) ≠ 0 →
      (tensorEnsemble J).real {x | |actualWitness a K L localAssignment m x| ≤
        t * |∫ z, actualWitness a K L localAssignment m z ∂tensorEnsemble J|} ≤ ε := by
  obtain ⟨t, ht, H⟩ := gaussian_uniformMeanSmallBall.{max u v} (2*(D+m)*Fintype.card V) ε hε
  refine ⟨t, ht, ?_⟩
  intro J _ I C _ _ a K L localAssignment hD hm
  rw [actualWitness_sublevel]
  apply H (ScalarIndex J) (purificationWitness a K L localAssignment m)
  · exact (purificationWitness_totalDegree a K L localAssignment m).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hD m)))
  · rw [actualWitness_mean]
    exact hm

#print axioms actualWitness_mean
#print axioms actualWitness_sublevel
#print axioms actualWitness_uniform_smallBall

end
end ReflectedEntropy.NetworkPolynomialSmallBall
