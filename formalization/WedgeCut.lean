import WedgeHolder
/-! # Every candidate cut contains the support of the full reduced state -/
namespace ReflectedEntropy.WedgeOverlap
noncomputable section
open Equiv Matrix TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramComplement CutGramBoundaryCoordinates CutGramFlatness
  CutGramHermitian CutGramEffectiveNetwork CutGramPhysicalEffective CutGramAmplitudeCoordinates
  CutGramGroupedEffective CutGramFactorization NetworkBoundaryReindex ThreeBoundarySewing
  GraphBoundarySewing NetworkReplicaPhysicalCorrelation CenteredNetworkPhysicalRank
  CenteredNetworkGraphRank CenteredNetworkWick NetworkPolynomial WedgeFlatness
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

variable (ends : E → V × V) (d : E → ℕ) (bulk U side : V → Bool)
    (region : Terminal bulk → Triway.Region)
local notation "rE" => CutGramFactorization.edgeRegion ends U
local notation "J" => fun e => Fin (d e)
local notation "T" => fun t => LocalIndex ends d (Subtype.val t)


theorem raw_supported (hs : ∀ t, U t.val = retainRegion region t)
    (y : ScalarIndex (LocalIndex ends d) → ℝ)
    [Fintype (HalfInput ends d bulk U)] [Fintype (HalfInput ends d bulk (complement U))]
    [DecidableEq (HalfInput ends d bulk U)] [DecidableEq (HalfInput ends d bulk (complement U))]
    [Fintype (HalfOutput ends d bulk U)] [Fintype (HalfOutput ends d bulk (complement U))]
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (z : ℂ) :
    let M := groupedMap ends d bulk U region hs y
    Supported (z • normalizedRaw ends d bulk region (unflattenTensor y)) (M*Mᴴ) := by
  let M := groupedMap ends d bulk U region hs y
  let N := (density_posSemidef ends d bulk U (unflattenTensor y)).sqrt
  have hF : groupedFactor ends d bulk U region hs y = M * N := by
    ext i j
    rfl
  let t := (↑(χ ^ Triway.cutCost ends w U : ℝ) : ℂ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hχ _).ne'
  have h := support_factor M N (z*t⁻¹)
  rw [← hF,groupedFactor_gram_flat ends d bulk U region hs w χ hχ hd y,
    smul_smul,mul_assoc,inv_mul_cancel₀ ht,mul_one] at h
  exact h

#print axioms raw_supported
end
end ReflectedEntropy.WedgeOverlap
