import NetworkReplicaRawPolynomial
import NetworkPolynomialNonzero
import NetworkReplicaDimensions

/-! # Genuine raw-network and effective-factor nonvanishing

A concrete bond assignment supplies a nonzero boundary amplitude at the
constant real tensor sample. The actual amplitude polynomial therefore has
a Gaussian-null zero set. Positivity of a reduced-Gram diagonal then gives
almost-everywhere nonzero raw density and every actual effective factor.
-/
namespace ReflectedEntropy.NetworkReplicaNonzero
noncomputable section
open MeasureTheory Equiv Matrix MvPolynomial GaussianStein GaussianMoments
  NetworkPolynomial NetworkPolynomialParts NetworkPolynomialNonzero GaussianPolynomialNull
  TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix NetworkReplicaDualSewing
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  NetworkBoundaryReindex CenteredNetworkNormalization NetworkReplicaPhysicalCorrelation
  NetworkReplicaDimensions
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem boundaryKernel_re_nonneg (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (b : Boundary ends d bulk) (i : (e : E) → Fin (d e)) :
    0 ≤ (boundaryKernel ends d bulk b i).re := by
  simp only [boundaryKernel, Fintype.prod_ite_zero, Finset.prod_const_one]
  split_ifs <;> norm_num

theorem boundaryKernel_graphAssignment (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (i : (e : E) → Fin (d e)) :
    boundaryKernel ends d bulk (fun v => graphAssignment ends d v.val i) i = 1 := by
  simp only [boundaryKernel, if_pos rfl, if_true, Finset.prod_const_one]

def openAmplitudePolynomial (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (b : Boundary ends d bulk) : Poly (LocalIndex ends d) :=
  ∑ i : (e : E) → Fin (d e), C (boundaryKernel ends d bulk b i) *
    ∏ v : {v : V // bulk v = true}, entryPolynomial v.val (graphAssignment ends d v.val i)

theorem eval_openAmplitudePolynomial (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (b : Boundary ends d bulk)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    evalReal (openAmplitudePolynomial ends d bulk b) (flattenTensor x) = openAmplitude ends d bulk x b := by
  unfold openAmplitudePolynomial openAmplitude evalReal
  simp only [map_sum, map_mul, eval_C, map_prod]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact eval_entryPolynomial x v.val _

theorem openAmplitude_constantRealSample (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (b : Boundary ends d bulk) :
    openAmplitude ends d bulk (constantRealSample (LocalIndex ends d)) b =
      (∑ i : (e : E) → Fin (d e), boundaryKernel ends d bulk b i) *
        ComplexGaussianMoments.gaussianScale ^ Fintype.card {v : V // bulk v = true} := by
  simp only [openAmplitude, tensorEntry_constantRealSample, Finset.prod_const,
    Finset.card_univ, Finset.sum_mul]

theorem openAmplitudePolynomial_ne_zero (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (i₀ : (e : E) → Fin (d e)) :
    openAmplitudePolynomial ends d bulk (fun v => graphAssignment ends d v.val i₀) ≠ 0 := by
  intro hz
  have H := eval_openAmplitudePolynomial ends d bulk (fun v => graphAssignment ends d v.val i₀)
    (constantRealSample (LocalIndex ends d))
  have hs : 0 < (∑ i : (e : E) → Fin (d e),
      boundaryKernel ends d bulk (fun v => graphAssignment ends d v.val i₀) i).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos' (fun i _ => boundaryKernel_re_nonneg ends d bulk _ i)
    exact ⟨i₀, Finset.mem_univ _, by rw [boundaryKernel_graphAssignment]; norm_num⟩
  have hn : (∑ i : (e : E) → Fin (d e),
      boundaryKernel ends d bulk (fun v => graphAssignment ends d v.val i₀) i) ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    exact (lt_irrefl _ hs)
  rw [hz] at H
  apply mul_ne_zero hn (pow_ne_zero _ gaussianScale_ne_zero)
  simpa only [evalReal, map_zero, openAmplitude_constantRealSample] using H.symm

theorem openAmplitude_ae_ne_zero (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (i₀ : (e : E) → Fin (d e)) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d),
      openAmplitude ends d bulk x (fun v => graphAssignment ends d v.val i₀) ≠ 0 := by
  have H := gaussian_polynomial_ae_ne_zero _ (openAmplitudePolynomial_ne_zero ends d bulk i₀)
  rw [← flattenTensor_measurePreserving.map_eq] at H
  have H' := ae_of_ae_map flattenTensor_measurable.aemeasurable H
  filter_upwards [H'] with x hx
  simpa only [eval_openAmplitudePolynomial] using hx

theorem rawDensity_ae_ne_zero (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk : V → Bool) (retain : Terminal bulk → Bool) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d), rawDensity ends d bulk retain x ≠ 0 := by
  let i₀ : (e : E) → Fin (d e) := fun e => ⟨0, hd e⟩
  let b₀ : Boundary ends d bulk := fun v => graphAssignment ends d v.val i₀
  let a₀ : Input retain (fun v => LocalIndex ends d v.val) := fun t => b₀ t.val
  let o₀ : Output retain (fun v => LocalIndex ends d v.val) := fun t => b₀ t.val
  have hass : assemble retain a₀ o₀ = b₀ := by
    funext t
    simp only [assemble]
    split_ifs <;> rfl
  filter_upwards [openAmplitude_ae_ne_zero ends d bulk i₀] with x hx
  have H : rawDensity ends d bulk retain x a₀ a₀ =
      ∑ o : Output retain (fun v => LocalIndex ends d v.val),
        openAmplitude ends d bulk x (assemble retain a₀ o) *
          star (openAmplitude ends d bulk x (assemble retain a₀ o)) := by
    unfold rawDensity cutMatrix partialTrace
    exact Finset.sum_congr rfl (fun o _ => openDouble_raw ends d bulk x _ _)
  have hp : 0 < (rawDensity ends d bulk retain x a₀ a₀).re := by
    rw [H, Complex.re_sum]
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    apply Finset.sum_pos' (fun o _ => Complex.normSq_nonneg _)
    refine ⟨o₀, Finset.mem_univ _, ?_⟩
    rw [hass]
    exact Complex.normSq_pos.mpr hx
  intro hz
  rw [hz] at hp
  simp only [Matrix.zero_apply, Complex.zero_re, lt_self_iff_false] at hp

theorem normalizedRaw_ae_ne_zero (ends : E → V × V) (d : E → ℕ)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d), normalizedRaw ends d bulk region x ≠ 0 := by
  have hs : ((bondDimension d)⁻¹ : ℂ) ≠ 0 := by
    rw [bondDimension_flat d w χ hχ hflat]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hχ _).ne')
  filter_upwards [rawDensity_ae_ne_zero ends d (bond_pos_of_flat d w χ hχ hflat) bulk (retainRegion region)] with x hx
  unfold normalizedRaw
  intro hz
  have he : rawPhysical ends d bulk region x = 0 := (smul_eq_zero.mp hz).resolve_left hs
  apply hx
  rw [rawPhysical_eq_submatrix] at he
  ext a b
  have H := congrFun (congrFun he
    ((retainedEquiv region (fun t => LocalIndex ends d t.val)).symm a))
    ((retainedEquiv region (fun t => LocalIndex ends d t.val)).symm b)
  change rawDensity ends d bulk (retainRegion region) x
    ((retainedEquiv region (fun t => LocalIndex ends d t.val))
      ((retainedEquiv region (fun t => LocalIndex ends d t.val)).symm a))
    ((retainedEquiv region (fun t => LocalIndex ends d t.val))
      ((retainedEquiv region (fun t => LocalIndex ends d t.val)).symm b)) = 0 at H
  simpa only [Equiv.apply_symm_apply] using H

/-- Every genuine factor whose left Gram is a positive scalar multiple of
the actual raw density is nonzero almost surely. -/
theorem effectiveFactor_ae_ne_zero {K : Type*} [Fintype K]
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ C₀ : ℝ)
    (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (t : ((v : V) → LocalIndex ends d v → Bool → ℝ) →
      Matrix (ThreeBoundarySewing.AIndex region (fun v => LocalIndex ends d v.val) ×
        ThreeBoundarySewing.BIndex region (fun v => LocalIndex ends d v.val)) K ℂ)
    (hGram : ∀ x, t x * (t x)ᴴ = ((χ ^ C₀ : ℝ) : ℂ) • normalizedRaw ends d bulk region x) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d), t x ≠ 0 := by
  filter_upwards [normalizedRaw_ae_ne_zero ends d w χ hχ hflat bulk region] with x hx
  intro hz
  have H := hGram x
  rw [hz, Matrix.conjTranspose_zero, Matrix.zero_mul] at H
  exact hx ((smul_eq_zero.mp H.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hχ _).ne'))

#print axioms boundaryKernel_re_nonneg
#print axioms boundaryKernel_graphAssignment
#print axioms eval_openAmplitudePolynomial
#print axioms openAmplitude_constantRealSample
#print axioms openAmplitudePolynomial_ne_zero
#print axioms openAmplitude_ae_ne_zero
#print axioms rawDensity_ae_ne_zero
#print axioms normalizedRaw_ae_ne_zero
#print axioms effectiveFactor_ae_ne_zero
end
end ReflectedEntropy.NetworkReplicaNonzero
