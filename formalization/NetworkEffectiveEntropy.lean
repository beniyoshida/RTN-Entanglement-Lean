import CutGramPhysicalEffective
import NetworkHaarEntropy
import ReflectedEntropyNormalization

/-! # Exact paper observable from the actual effective network Gram -/
namespace ReflectedEntropy.NetworkEffectiveEntropy
noncomputable section
open Matrix MeasureTheory NetworkPolynomial NetworkReplicaGraph ThreeBoundarySewing TensorContractions
  NetworkReplicaPhysicalCorrelation CenteredNetworkNormalization NetworkReplicaDimensions
  CutGramPhysicalEffective GraphBoundarySewing PurificationFamilyApprox NetworkHaarEntropy
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K] [Nonempty K]

theorem gaussianEntropy_eq_effective (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (region : Terminal bulk → Triway.Region)
    [Nonempty (CIndex region (fun t => LocalIndex ends d t.val))]
    (w : E → ℝ) (χ C0 : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (T : Matrix (AIndex region (fun t => LocalIndex ends d t.val) ×
      BIndex region (fun t => LocalIndex ends d t.val)) K ℂ)
    (y : ScalarIndex (LocalIndex ends d) → ℝ)
    (hT : T * Tᴴ = ((χ ^ C0 : ℝ) : ℂ) • normalizedRaw ends d bulk region (unflattenTensor y))
    (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    gaussianEntropy ends d bulk region m n y =
      DensityEntropy.renyi (realignedPower (I := Unit)
        (P := fun _ => AIndex region (fun t => LocalIndex ends d t.val))
        (Q := fun _ => BIndex region (fun t => LocalIndex ends d t.val))
        (K := fun _ => K) (m / 2) () T) n := by
  have hb : 0 < bondDimension d := Finset.prod_pos (fun e _ => by
    rw [hd]; exact Real.rpow_pos_of_pos hχ _)
  have hc : 0 < χ ^ C0 := Real.rpow_pos_of_pos hχ _
  have hs : (bondDimension d / χ ^ C0) * (χ ^ C0) * (bondDimension d)⁻¹ = 1 := by
    field_simp
  have hg : boundaryMatrix ends d bulk region (unflattenTensor y) *
      (boundaryMatrix ends d bulk region (unflattenTensor y))ᴴ =
      (bondDimension d / χ ^ C0 : ℝ) • (T * Tᴴ) := by
    rw [groupedAmplitude_gram, hT, normalizedRaw]
    ext a b
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hs, Complex.ofReal_one, one_mul]
  exact ReflectedEntropyNormalization.physical_reflectedEntropy_eq_of_gram_smul
    (boundaryMatrix ends d bulk region (unflattenTensor y)) T _ (div_pos hb hc) hg m n hm hn

#print axioms gaussianEntropy_eq_effective
end
end ReflectedEntropy.NetworkEffectiveEntropy
