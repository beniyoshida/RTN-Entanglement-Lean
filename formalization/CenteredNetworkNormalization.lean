import CenteredNetworkFrobenius

/-! # Exact bond-normalized centered component Frobenius second moment -/
namespace ReflectedEntropy.CenteredNetworkNormalization
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph ReflectedState
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit NetworkReplicaDualMatrix CenteredNetworkFrobenius
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Product of actual unnormalized bond dimensions. -/
def bondDimension (d : E → ℕ) : ℝ := ∏ e, (d e : ℝ)

/-- Actual centered density with the physical normalized-bond scalar. -/
def normalizedDensity (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((bondDimension d)⁻¹ : ℂ) • componentDensity ends d (bulk boundary) U (retain boundary) x

/-- Scalar normalization of an actual Frobenius square. -/
theorem frobeniusSq_smul {A B : Type*} [Fintype A] [Fintype B]
    (s : ℂ) (M : Matrix A B ℂ) :
    frobeniusSq (s • M) = Complex.normSq s * frobeniusSq M := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem bondDimension_flat (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) : bondDimension d = χ ^ (∑ e, w e) := by
  unfold bondDimension
  simp_rw [hd]
  exact (Real.rpow_sum_of_pos hχ _ Finset.univ).symm

/-- The actual raw swap-diagram product as a single dimension power. -/
theorem raw_second_product_flat (ends : E → V × V) (d : E → ℕ) (U : V → Bool)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∏ e, (d e : ℝ) ^ (if U (ends e).1 = U (ends e).2 then 2 else 1 : ℕ)) =
      χ ^ (∑ e, w e * (if U (ends e).1 = U (ends e).2 then 2 else 1 : ℕ)) := by
  simp_rw [hd, ← Real.rpow_mul_natCast hχ.le]
  exact (Real.rpow_sum_of_pos hχ _ Finset.univ).symm

/-- Actual normalized-bond second moment equals the genuine outer-cut
power exactly, including its leading constant one. -/
theorem expected_normalized_frobeniusSq (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, frobeniusSq (normalizedDensity ends d boundary U x)
      ∂tensorEnsemble (LocalIndex ends d)) = χ ^ (-Triway.cutCost ends w U) := by
  simp_rw [normalizedDensity, frobeniusSq_smul]
  rw [integral_const_mul, expected_frobeniusSq ends d boundary U hU]
  rw [bondDimension_flat d w χ hχ hd, raw_second_product_flat ends d U w χ hχ hd]
  rw [Complex.normSq_inv, Complex.normSq_ofReal, mul_inv]
  change (χ ^ (∑ e, w e))⁻¹ * (χ ^ (∑ e, w e))⁻¹ *
    χ ^ (∑ e, w e * (if U (ends e).1 = U (ends e).2 then 2 else 1 : ℕ)) = _
  rw [← Real.rpow_neg hχ.le, ← Real.rpow_add hχ, ← Real.rpow_add hχ]
  congr 1
  calc
    _ = ∑ e, (-(w e) + -(w e) + w e *
        (if U (ends e).1 = U (ends e).2 then 2 else 1 : ℕ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    _ = ∑ e, -Triway.edgeCutCost (w e) (U (ends e).1) (U (ends e).2) := by
      apply Finset.sum_congr rfl
      intro e _
      cases h₁ : U (ends e).1 <;> cases h₂ : U (ends e).2 <;>
        simp [Triway.edgeCutCost, h₁, h₂] <;> ring
    _ = _ := by rw [Finset.sum_neg_distrib]; rfl

#print axioms frobeniusSq_smul
#print axioms bondDimension_flat
#print axioms raw_second_product_flat
#print axioms expected_normalized_frobeniusSq
end
end ReflectedEntropy.CenteredNetworkNormalization
