import NetworkVonNeumannHaar
import VonNeumannNormalization
import CutGramPhysicalEffective
import NetworkReplicaGaussianNonzero
import EffectiveCutMeasurable

/-! # Direct canonical square-root observable

These are exact finite-network identities. No operator-flatness estimate,
Taylor approximation, or small-ball inequality is used.
-/
namespace ReflectedEntropy.CanonicalPhysicalObservable
noncomputable section
open MeasureTheory Matrix NetworkPolynomial GaussianStein GaussianMoments
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  NetworkBoundaryReindex CenteredNetworkNormalization NetworkReplicaPhysicalCorrelation
  CutGramPhysicalEffective NetworkReplicaRawPolynomial NetworkReplicaGaussianNonzero
  NetworkVonNeumannHaar ReflectedState VonNeumannNormalization
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The raw reduced matrix with normalized bonds is an actual Gram matrix. -/
theorem normalizedRaw_eq_gram (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    normalizedRaw ends d bulk region x =
      (((Real.sqrt ((bondDimension d)⁻¹) : ℝ) : ℂ) • boundaryMatrix ends d bulk region x) *
      (((Real.sqrt ((bondDimension d)⁻¹) : ℝ) : ℂ) • boundaryMatrix ends d bulk region x)ᴴ := by
  have hb0 : 0 ≤ bondDimension d :=
    Finset.prod_nonneg (fun e _ => Nat.cast_nonneg (d e))
  have hs : Complex.normSq ((Real.sqrt ((bondDimension d)⁻¹) : ℝ) : ℂ) =
      (bondDimension d)⁻¹ := by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (inv_nonneg.mpr hb0)]
  rw [ReflectedEntropyNormalization.gram_smul, groupedAmplitude_gram, hs]
  simp only [normalizedRaw, Complex.ofReal_inv]

theorem normalizedRaw_posSemidef (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (normalizedRaw ends d bulk region x).PosSemidef := by
  rw [normalizedRaw_eq_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem normalizedRaw_flat_measurable (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    Measurable (fun y : ScalarIndex (LocalIndex ends d) → ℝ =>
      normalizedRaw ends d bulk region (unflattenTensor y)) := by
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  have hp := (GaussianPolynomialNull.continuous_evalReal
    (rawMatrixPolynomial ends d bulk (retainRegion region)
      (retainedEquiv region (fun t => LocalIndex ends d t.val) a)
      (retainedEquiv region (fun t => LocalIndex ends d t.val) b))).measurable
  convert (measurable_const : Measurable (fun _ : ScalarIndex (LocalIndex ends d) → ℝ =>
    ((bondDimension d)⁻¹ : ℂ))).mul hp using 1
  funext y
  change ((bondDimension d)⁻¹ : ℂ) * rawPhysical ends d bulk region (unflattenTensor y) a b = _
  rw [rawPhysical_eq_submatrix]
  exact congrArg (((bondDimension d)⁻¹ : ℂ) * ·)
    (eval_rawMatrixPolynomial ends d bulk (retainRegion region) (unflattenTensor y) _ _).symm

def directSqrt (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (y : ScalarIndex (LocalIndex ends d) → ℝ) :=
  Realignment.realign (cfc Real.sqrt (normalizedRaw ends d bulk region (unflattenTensor y)))

theorem directSqrt_measurable (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    Measurable (directSqrt ends d bulk region) :=
  HaarReflectedEntropy.continuous_realign.measurable.comp
    ((MatrixCFCMeasurable.measurable_cfc Real.sqrt Real.continuous_sqrt).comp
      (normalizedRaw_flat_measurable ends d bulk region))

theorem cfc_sqrt_ne_zero {A : Type*} [Fintype A] [DecidableEq A]
    (R : Matrix A A ℂ) (hR : R.PosSemidef) (hR0 : R ≠ 0) :
    cfc Real.sqrt R ≠ 0 := by
  intro hz
  have H := hR.sq_sqrt
  rw [EffectiveCutMeasurable.sqrt_eq_cfc hR, hz, zero_pow (by decide : 2 ≠ 0)] at H
  exact hR0 H.symm

theorem directSqrt_flat_ae_ne_zero (ends : E → V × V) (d : E → ℕ)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends d)),
      directSqrt ends d bulk region y ≠ 0 := by
  filter_upwards [normalizedRaw_flat_ae_ne_zero ends d w χ hχ hd bulk region] with y hy
  intro hz
  apply cfc_sqrt_ne_zero _ (normalizedRaw_posSemidef ends d bulk region _) hy
  ext ⟨a,b⟩ ⟨a',b'⟩
  exact congrFun (congrFun hz (a,a')) (b,b')

theorem gaussianVonNeumann_eq_directSqrt (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    [Nonempty (CIndex region (fun t => LocalIndex ends d t.val))]
    (hb : 0 < bondDimension d) (y : ScalarIndex (LocalIndex ends d) → ℝ) :
    gaussianVonNeumann ends d bulk region 1 y =
      DensityEntropy.vonNeumann (directSqrt ends d bulk region y) := by
  let M := boundaryMatrix ends d bulk region (unflattenTensor y)
  have hg : M * Mᴴ = bondDimension d •
      normalizedRaw ends d bulk region (unflattenTensor y) := by
    rw [groupedAmplitude_gram, normalizedRaw]
    ext a b
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'), one_mul]
  change HaarVonNeumann.reflectedVonNeumann 1
    (TensorScaling.normalizedBoundaryDensity (fun p => M p.1 p.2)) = _
  rw [HaarVonNeumann.reflectedVonNeumann, ← ReflectedState.marginal_eq_partialTrace M,
    normalized_purification_vonNeumann M (1 / 2) (by norm_num),
    realignedPower_vonNeumann_eq_raw M (1 / 2), hg,
    PhysicalMatrixEntropy.cfc_smul_rpow (normalizedRaw_posSemidef ends d bulk region _) _ _ hb.le]
  have he (s : ℝ) (D : Matrix
      (AIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val))
      (AIndex region (fun t => LocalIndex ends d t.val) × BIndex region (fun t => LocalIndex ends d t.val)) ℂ) :
      Realignment.realign (s • D) = s • Realignment.realign D := rfl
  rw [he, vonNeumann_real_smul _ (Real.rpow_pos_of_pos hb _).ne']
  simp only [directSqrt, ← Real.sqrt_eq_rpow]

#print axioms normalizedRaw_eq_gram
#print axioms normalizedRaw_posSemidef
#print axioms normalizedRaw_flat_measurable
#print axioms directSqrt_measurable
#print axioms cfc_sqrt_ne_zero
#print axioms directSqrt_flat_ae_ne_zero
#print axioms gaussianVonNeumann_eq_directSqrt
end
end ReflectedEntropy.CanonicalPhysicalObservable
