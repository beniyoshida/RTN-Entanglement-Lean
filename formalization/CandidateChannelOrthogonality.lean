import CandidateOrthogonality

/-! # Expected operator orthogonality of the actual candidate channels

Partial trace, realignment and deterministic bond normalization preserve
entrywise covariance zero. Random marginal normalization is not performed.
-/
namespace ReflectedEntropy.CandidateChannelOrthogonality
noncomputable section
open Matrix MeasureTheory TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaDualSewing NetworkReplicaDualMatrix CutGramMatrix
  CandidateOrthogonality CenteredNetworkDualMoment NetworkBoundaryReindex
  ThreeBoundarySewing CenteredNetworkPhysicalRank CenteredNetworkNormalization
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {V E K L : Type*} [Fintype V] [Fintype E] [Fintype K] [Fintype L]
  {J : V → Type*} [∀ v, Fintype (J v)]

theorem contraction_covariance_integrable (active U W : V → Bool)
    (a b : K → (v : V) → J v) (c d : L → (v : V) → J v)
    (weights : K → ℂ) (weights' : L → ℂ) :
    Integrable (fun x => contraction active U a b weights x *
      star (contraction active W c d weights' x)) (tensorEnsemble J) := by
  unfold contraction
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  apply integrable_finset_sum
  intro l _
  apply integrable_finset_sum
  intro k _
  have H := (term_covariance_integrable active U W (a k) (b k) (c l) (d l)).const_mul
    (weights k*star (weights' l))
  convert H using 1
  funext x
  simp only [StarMul.star_mul]
  ring

theorem open_covariance_integrable (ends : E → V × V) (dim : E → ℕ)
    (active U W : V → Bool) (b c d e : Boundary ends dim active) :
    Integrable (fun x => openDouble ends dim active (componentLocal ends dim active U x) b c *
      star (openDouble ends dim active (componentLocal ends dim active W x) d e))
      (tensorEnsemble (LocalIndex ends dim)) := by
  simp_rw [openDouble_eq_contraction]
  exact contraction_covariance_integrable active U W _ _ _ _ _ _

theorem density_covariance_integrable (ends : E → V × V) (dim : E → ℕ)
    (active U W : V → Bool) (retain : Terminal active → Bool)
    [Fintype (Output retain (fun t => LocalIndex ends dim t.val))] (a b c d) :
    Integrable (fun x => componentDensity ends dim active U retain x a b *
      star (componentDensity ends dim active W retain x c d))
      (tensorEnsemble (LocalIndex ends dim)) := by
  unfold componentDensity cutMatrix partialTrace
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  exact integrable_finset_sum _ (fun _ _ => integrable_finset_sum _
    (fun _ _ => open_covariance_integrable ends dim active U W _ _ _ _))

theorem density_covariance_zero (ends : E → V × V) (dim : E → ℕ)
    (active U W : V → Bool) (retain : Terminal active → Bool)
    [Fintype (Output retain (fun t => LocalIndex ends dim t.val))]
    (v : V) (hv : active v=true) (hUW : U v≠W v) (a b c d) :
    (∫ x, componentDensity ends dim active U retain x a b *
      star (componentDensity ends dim active W retain x c d)
      ∂tensorEnsemble (LocalIndex ends dim))=0 := by
  unfold componentDensity cutMatrix partialTrace
  apply sum_covariance_zero
  · intro k l
    exact open_covariance_integrable ends dim active U W _ _ _ _
  · intro k l
    exact openDouble_covariance_zero ends dim active U W v hv hUW _ _ _ _

theorem coefficient_covariance_integrable (ends : E → V × V) (dim : E → ℕ)
    (active U W : V → Bool) (region : Terminal active → Triway.Region) (a b c d) :
    Integrable (fun x => normalizedCoefficient ends dim active U region x a b *
      star (normalizedCoefficient ends dim active W region x c d))
      (tensorEnsemble (LocalIndex ends dim)) := by
  simp only [normalizedCoefficient, physicalComponent_eq_submatrix]
  change Integrable (fun x => ((bondDimension dim)⁻¹ : ℂ)*
    componentDensity ends dim active U (retainRegion region) x _ _ *
    star (((bondDimension dim)⁻¹ : ℂ)*
      componentDensity ends dim active W (retainRegion region) x _ _)) _
  have H := (density_covariance_integrable ends dim active U W (retainRegion region)
    (retainedEquiv region _ (a.1,b.1)) (retainedEquiv region _ (a.2,b.2))
    (retainedEquiv region _ (c.1,d.1)) (retainedEquiv region _ (c.2,d.2))).const_mul
      (((bondDimension dim)⁻¹ : ℂ)*star ((bondDimension dim)⁻¹ : ℂ))
  convert H using 1
  funext x
  simp only [StarMul.star_mul]
  ring

theorem coefficient_covariance_zero (ends : E → V × V) (dim : E → ℕ)
    (active U W : V → Bool) (region : Terminal active → Triway.Region)
    (v : V) (hv : active v=true) (hUW : U v≠W v) (a b c d) :
    (∫ x, normalizedCoefficient ends dim active U region x a b *
      star (normalizedCoefficient ends dim active W region x c d)
      ∂tensorEnsemble (LocalIndex ends dim))=0 := by
  simp only [normalizedCoefficient, physicalComponent_eq_submatrix]
  change (∫ x, ((bondDimension dim)⁻¹ : ℂ)*
    componentDensity ends dim active U (retainRegion region) x _ _ *
    star (((bondDimension dim)⁻¹ : ℂ)*
      componentDensity ends dim active W (retainRegion region) x _ _)
      ∂tensorEnsemble (LocalIndex ends dim))=0
  have H := density_covariance_zero ends dim active U W (retainRegion region) v hv hUW
    (retainedEquiv region _ (a.1,b.1)) (retainedEquiv region _ (a.2,b.2))
    (retainedEquiv region _ (c.1,d.1)) (retainedEquiv region _ (c.2,d.2))
  calc
    _ = (((bondDimension dim)⁻¹ : ℂ)*star ((bondDimension dim)⁻¹ : ℂ))*
        (∫ x, componentDensity ends dim active U (retainRegion region) x _ _ *
          star (componentDensity ends dim active W (retainRegion region) x _ _)
          ∂tensorEnsemble (LocalIndex ends dim)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [StarMul.star_mul]
      ring
    _ = 0 := by rw [H, mul_zero]

/-- Entrywise expected cross Gram vanishes. No random normalization is applied. -/
theorem candidate_crossGram_expectation_zero (ends : E → V × V) (dim : E → ℕ)
    (active U W : V → Bool) (region : Terminal active → Triway.Region)
    (v : V) (hv : active v=true) (hUW : U v≠W v) (a c) :
    (∫ x, (normalizedCoefficient ends dim active U region x *
      (normalizedCoefficient ends dim active W region x)ᴴ) a c
      ∂tensorEnsemble (LocalIndex ends dim))=0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [integral_finset_sum _ (fun _ _ => coefficient_covariance_integrable ends dim active U W region _ _ _ _)]
  simp_rw [coefficient_covariance_zero ends dim active U W region v hv hUW,
    Finset.sum_const_zero]

#print axioms contraction_covariance_integrable
#print axioms open_covariance_integrable
#print axioms density_covariance_integrable
#print axioms density_covariance_zero
#print axioms coefficient_covariance_integrable
#print axioms coefficient_covariance_zero
#print axioms candidate_crossGram_expectation_zero
end
end ReflectedEntropy.CandidateChannelOrthogonality
