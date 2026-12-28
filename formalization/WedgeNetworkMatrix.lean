import NetworkReplicaMomentInputs
import WedgeEffective

namespace ReflectedEntropy.WedgeTight
noncomputable section
open MeasureTheory Equiv Matrix Filter GaussianStein GaussianMoments NetworkPolynomial NetworkPolynomialParts
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  CenteredNetworkPhysicalRank CenteredNetworkGraphRank NetworkBoundaryReindex
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  CenteredNetworkNormalization CenteredNetworkDualMoment NetworkReplicaPairing
  NetworkReplicaPhysicalCorrelation NetworkReplicaTaylorCorrelation NetworkReplicaRawPolynomial
  NetworkReplicaMomentInputs SingularValueMoments RealIndexDual PurificationFamilyApprox
open scoped BigOperators Topology Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem network_matrix_lower
    (ends : E → V × V) (w : E → ℝ)
    (boundary : V → Option Bool) (base : V → Bool) (n F : ℝ) (hn : 1 < n)
    (region : Terminal (bulk boundary) → Triway.Region)
    {I : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop) (hχone : ∀ i, 1 < χ i)
    (d : I → E → ℕ)
    (hcard : ∀ i, (Fintype.card (K i) : ℝ) = χ i ^ Triway.cutCost ends w base)
    (t : (i : I) → (ScalarIndex (LocalIndex ends (d i)) → ℝ) →
      Matrix (AIndex region (fun v => LocalIndex ends (d i) v.val) ×
        BIndex region (fun v => LocalIndex ends (d i) v.val)) (K i) ℂ)
    (hGram : ∀ i x, (t i x) * (t i x)ᴴ =
      ((χ i ^ Triway.cutCost ends w base : ℝ) : ℂ) •
        normalizedRaw ends (d i) (bulk boundary) region (unflattenTensor x))
    (a : ℝ) (ha : 0 < a) (D : ℕ) (α KX : ℝ) (hα : 0 < α)
    (horder : F/(2*n) < α * (D + 1))
    (hflat : Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {x |
      χ i ^ (-α) < ‖(t i x)ᴴ * t i x - 1‖}) l (𝓝 0))
    (hupper : ∀ᶠ i in l,
      (∫ x, singularMoment (physicalPolynomial (PurificationTaylor.scalarPolynomial a D) (χ i)
        (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x) (2 * n)
          ∂tensorEnsemble (LocalIndex ends (d i))) ≤
      KX * χ i ^ (-F)) :
    LowerBound (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i x => DensityEntropy.renyi (realignedPower (I := I)
        (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val))
        (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val))
        (K := K) a i (t i x)) n)
      (F / (n - 1)) := by
  have hχpos : ∀ i, 0 < χ i := fun i => zero_lt_one.trans (hχone i)
  letI (i : I) : Nonempty (K i) := Fintype.card_pos_iff.mp (by
    have H : (0 : ℝ) < Fintype.card (K i) := by rw [hcard]; exact Real.rpow_pos_of_pos (hχpos i) _
    exact_mod_cast H)
  let M := fun i => PolynomialGramPurification.approximation (K := K i) a D
    (effectiveGramPolynomial (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region)
  have heval : ∀ i x, (M i).map (fun p => evalReal p x) = realignedPolynomial (I := I) (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val)) (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) a D i (t i x) := by
    intro i x
    have HR : (effectiveGramPolynomial (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region).map
        (fun p => evalReal p x) = (t i x) * (t i x)ᴴ :=
      (eval_effectiveGramPolynomial (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region
        (unflattenTensor x)).trans (hGram i x).symm
    exact PolynomialGramPurification.eval_approximation a D _ (t i x) x HR
  have hupperM : ∀ᶠ i in l,
      (∫ x : ScalarIndex (LocalIndex ends (d i)) → ℝ,
        singularMoment ((M i).map (fun p => evalReal p x)) (2 * n)
          ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) ≤
      KX * χ i ^ (-(2*n*(F/(2*n)))) := by
    filter_upwards [hupper] with i hi
    have H := (show MeasurePreserving (tensorCoordinates (J := LocalIndex ends (d i))) _ _ from
      flattenTensor_measurePreserving).integral_comp'
        (fun x => singularMoment ((M i).map (fun p => evalReal p x)) (2 * n))
    have H' : (∫ x, singularMoment (physicalPolynomial (PurificationTaylor.scalarPolynomial a D) (χ i)
        (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x) (2 * n)
          ∂tensorEnsemble (LocalIndex ends (d i))) =
        (∫ x : ScalarIndex (LocalIndex ends (d i)) → ℝ,
          singularMoment ((M i).map (fun p => evalReal p x)) (2 * n)
            ∂productGaussian (ScalarIndex (LocalIndex ends (d i)))) := by
      simpa only [tensorCoordinates, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, M,
        eval_common_approximation a D (χ i) (Triway.cutCost ends w base) (hχpos i) (hcard i)] using H
    rw [← H']
    rw [mul_div_cancel₀ F (show 2*n ≠ 0 by linarith)]
    exact hi
  have H := effective_lower (I := I) (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val)) (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) (J := fun i => LocalIndex ends (d i)) l χ t M a ha D α (F/(2*n)) n KX heval hα hn horder hχone hχ hflat hupperM
  rwa [mul_div_cancel₀ F (show 2*n ≠ 0 by linarith)] at H

#print axioms network_matrix_lower
end
end ReflectedEntropy.WedgeTight
