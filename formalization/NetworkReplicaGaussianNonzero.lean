import NetworkReplicaNonzero
import PurificationFamilyApprox

/-! # Scalar-coordinate and CFC nonvanishing adapters

The actual Gaussian raw state and every effective factor have null zero
sets. Positive real functional-calculus powers of a nonzero Gram matrix
remain nonzero, so the genuine reflected purification also has a null zero
set. Exceptional samples are retained explicitly.
-/
namespace ReflectedEntropy.NetworkReplicaGaussianNonzero
noncomputable section
open MeasureTheory Equiv Matrix MvPolynomial GaussianStein GaussianMoments
  NetworkPolynomial NetworkPolynomialParts TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaDualEnsemble NetworkReplicaPhysicalCorrelation NetworkReplicaNonzero
  NetworkReplicaDimensions GraphBoundarySewing ThreeBoundarySewing ReflectedState
  SingularValueMoments CenteredNetworkNormalization
open scoped BigOperators ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem groupedAmplitude_ae_ne_zero (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    ∀ᵐ x ∂tensorEnsemble (LocalIndex ends d), groupedAmplitude ends d bulk region x ≠ 0 := by
  let i₀ : (e : E) → Fin (d e) := fun e => ⟨0, hd e⟩
  let b₀ : Boundary ends d bulk := fun v => graphAssignment ends d v.val i₀
  let e := boundaryEquiv region (fun v => LocalIndex ends d v.val)
  filter_upwards [openAmplitude_ae_ne_zero ends d bulk i₀] with x hx
  intro hz
  have H := congrFun hz (e.symm b₀)
  change openAmplitude ends d bulk x (e (e.symm b₀)) = 0 at H
  exact hx (by simpa only [Equiv.apply_symm_apply] using H)

theorem normalizedRaw_flat_ae_ne_zero (ends : E → V × V) (d : E → ℕ)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region) :
    ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends d)),
      normalizedRaw ends d bulk region (unflattenTensor y) ≠ 0 := by
  have H := normalizedRaw_ae_ne_zero ends d w χ hχ hflat bulk region
  rw [← unflattenTensor_measurePreserving.map_eq] at H
  exact ae_of_ae_map unflattenTensor_measurable.aemeasurable H

theorem effectiveFactor_flat_ae_ne_zero {K : Type*} [Fintype K]
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ C₀ : ℝ)
    (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (t : (ScalarIndex (LocalIndex ends d) → ℝ) →
      Matrix (AIndex region (fun v => LocalIndex ends d v.val) ×
        BIndex region (fun v => LocalIndex ends d v.val)) K ℂ)
    (hGram : ∀ y, t y * (t y)ᴴ = ((χ ^ C₀ : ℝ) : ℂ) •
      normalizedRaw ends d bulk region (unflattenTensor y)) :
    ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends d)), t y ≠ 0 := by
  filter_upwards [normalizedRaw_flat_ae_ne_zero ends d w χ hχ hflat bulk region] with y hy
  intro hz
  have H := hGram y
  rw [hz, Matrix.conjTranspose_zero, Matrix.zero_mul] at H
  exact hy ((smul_eq_zero.mp H.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hχ _).ne'))

/-- A positive real power of an actual nonzero Gram matrix is nonzero. -/
theorem gram_real_power_ne_zero {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (T : Matrix A B ℂ) (hT : T ≠ 0) (a : ℝ) :
    cfc (fun x : ℝ => x ^ a) (T * Tᴴ) ≠ 0 := by
  have hs : 0 < ∑ i, gramEigenvalue T i := by
    rw [gramEigenvalue_sum]
    exact (frobeniusSq_pos_iff T).mpr hT
  have hs' : (∑ _i : A, (0 : ℝ)) < ∑ i, gramEigenvalue T i := by simpa only [Finset.sum_const_zero] using hs
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hs'
  apply (frobeniusSq_pos_iff _).mp
  rw [MatrixPurificationApprox.frobeniusSq_cfc (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian]
  apply Finset.sum_pos' (fun j _ => sq_nonneg _)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact sq_pos_of_pos (Real.rpow_pos_of_pos hi a)

/-- Support normalization and actual realignment preserve nonvanishing. -/
theorem realigned_gram_power_ne_zero {P Q K : Type*}
    [Fintype P] [Fintype Q] [Fintype K] [DecidableEq P] [DecidableEq Q] [Nonempty K]
    (T : Matrix (P × Q) K ℂ) (hT : T ≠ 0) (a : ℝ) :
    Realignment.realign (((Real.sqrt (Fintype.card K))⁻¹ : ℂ) •
      cfc (fun x : ℝ => x ^ a) (T * Tᴴ)) ≠ 0 := by
  intro hz
  have H : ((Real.sqrt (Fintype.card K))⁻¹ : ℂ) •
      cfc (fun x : ℝ => x ^ a) (T * Tᴴ) = 0 := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    exact congrFun (congrFun hz (p, p')) (q, q')
  have hs : ((Real.sqrt (Fintype.card K))⁻¹ : ℂ) ≠ 0 := by
    apply inv_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := K))).ne'
  exact gram_real_power_ne_zero T hT a ((smul_eq_zero.mp H).resolve_left hs)

/-- The actual effective reflected purification is nonzero almost surely
on the flat Gaussian coordinate space, with no all-sample assumption. -/
theorem effectivePurification_flat_ae_ne_zero {K : Type*} [Fintype K] [Nonempty K]
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ C₀ a : ℝ)
    (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    (t : (ScalarIndex (LocalIndex ends d) → ℝ) →
      Matrix (AIndex region (fun v => LocalIndex ends d v.val) ×
        BIndex region (fun v => LocalIndex ends d v.val)) K ℂ)
    (hGram : ∀ y, t y * (t y)ᴴ = ((χ ^ C₀ : ℝ) : ℂ) •
      normalizedRaw ends d bulk region (unflattenTensor y)) :
    ∀ᵐ y ∂productGaussian (ScalarIndex (LocalIndex ends d)),
      Realignment.realign (((Real.sqrt (Fintype.card K))⁻¹ : ℂ) •
        cfc (fun x : ℝ => x ^ a) (t y * (t y)ᴴ)) ≠ 0 := by
  filter_upwards [effectiveFactor_flat_ae_ne_zero ends d w χ C₀ hχ hflat bulk region t hGram] with y hy
  exact realigned_gram_power_ne_zero (t y) hy a

#print axioms groupedAmplitude_ae_ne_zero
#print axioms normalizedRaw_flat_ae_ne_zero
#print axioms effectiveFactor_flat_ae_ne_zero
#print axioms gram_real_power_ne_zero
#print axioms realigned_gram_power_ne_zero
#print axioms effectivePurification_flat_ae_ne_zero
end
end ReflectedEntropy.NetworkReplicaGaussianNonzero
