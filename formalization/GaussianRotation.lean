import GaussianMoments
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Actual two-copy Gaussian rotation

The orthogonal mixing of two independent actual Gaussian samples preserves
its product law. This is a Gaussian foundation, not a polynomial small-ball
estimate or a Carbery--Wright hypothesis.
-/

namespace ReflectedEntropy.GaussianRotation

noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments
open scoped BigOperators ENNReal

/-- Rotation of the real pair, transported through the genuine complex plane. -/
def pairRotation (θ : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (Complex.measurableEquivRealProd.symm.trans
    (rotation (Circle.exp θ)).toMeasurableEquiv).trans Complex.measurableEquivRealProd

theorem pairRotation_volume (θ : ℝ) : MeasurePreserving (pairRotation θ) volume volume :=
  Complex.volume_preserving_equiv_real_prod.comp
    ((rotation (Circle.exp θ)).measurePreserving.comp
      Complex.volume_preserving_equiv_real_prod.symm)

/-- Any invariant measurable density transfers an actual invariant measure. -/
theorem measurePreserving_withDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (f : X → ℝ≥0∞) (hf : Measurable f) (hinv : ∀ x, f (e x) = f x) :
    MeasurePreserving e (μ.withDensity f) (μ.withDensity f) := by
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  simpa only [hinv] using he.setLIntegral_comp_preimage hs hf

/-- The actual pair density. -/
def pairDensity (z : ℝ × ℝ) : ℝ≥0∞ := gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2

theorem pairDensity_radial (z : ℝ × ℝ) :
    pairDensity z = ENNReal.ofReal
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2)) := by
  unfold pairDensity gaussianPDF gaussianPDFReal
  simp only [mul_one, sub_zero, NNReal.coe_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z.1 ^ 2 / 2) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z.2 ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        (Real.exp (-z.1 ^ 2 / 2) * Real.exp (-z.2 ^ 2 / 2)) by ring,
    ← Real.exp_add]
  congr 2
  ring

theorem pairRotation_sq_sum (θ : ℝ) (z : ℝ × ℝ) :
    (pairRotation θ z).1 ^ 2 + (pairRotation θ z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  have H := (rotation (Circle.exp θ)).norm_map (Complex.measurableEquivRealProd.symm z)
  have Hsq := congrArg (fun r : ℝ => r ^ 2) H
  simp only [← Complex.normSq_eq_norm_sq] at Hsq
  simpa only [pairRotation, MeasurableEquiv.trans_apply, Complex.measurableEquivRealProd_apply,
    Complex.normSq_apply, pow_two, Complex.measurableEquivRealProd_symm_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv] using Hsq

theorem pairDensity_rotation (θ : ℝ) (z : ℝ × ℝ) :
    pairDensity (pairRotation θ z) = pairDensity z := by
  rw [pairDensity_radial, pairDensity_radial, pairRotation_sq_sum]

theorem gaussianPair_eq_withDensity :
    standardGaussian.prod standardGaussian = (volume : Measure (ℝ × ℝ)).withDensity pairDensity := by
  rw [standardGaussian, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  rfl

/-- Orthogonal mixing preserves the actual pair of independent standard Gaussians. -/
theorem pairRotation_gaussian (θ : ℝ) :
    MeasurePreserving (pairRotation θ) (standardGaussian.prod standardGaussian)
      (standardGaussian.prod standardGaussian) := by
  rw [gaussianPair_eq_withDensity]
  exact measurePreserving_withDensity volume (pairRotation θ) (pairRotation_volume θ)
    pairDensity ((measurable_gaussianPDF _ _).comp measurable_fst |>.mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)) (pairDensity_rotation θ)

theorem pairRotation_apply (θ : ℝ) (z : ℝ × ℝ) :
    pairRotation θ z =
      (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2) := by
  ext <;> simp [pairRotation, rotation_apply, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  all_goals ring

/-- Orthogonal mixing of two complete coordinate vectors. -/
def twoCopyRotation {ι : Type*} (θ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    (ι → ℝ) × (ι → ℝ) :=
  (fun i => (pairRotation θ (z.1 i, z.2 i)).1,
    fun i => (pairRotation θ (z.1 i, z.2 i)).2)

/-- Actual finite-dimensional Gaussian two-copy rotational invariance.
The dimension is arbitrary, and no polynomial or small-ball premise occurs. -/
theorem twoCopyRotation_gaussian {ι : Type*} [Fintype ι] (θ : ℝ) :
    MeasurePreserving (twoCopyRotation (ι := ι) θ)
      ((productGaussian ι).prod (productGaussian ι))
      ((productGaussian ι).prod (productGaussian ι)) := by
  have hp := measurePreserving_pi
    (fun _ : ι => standardGaussian.prod standardGaussian)
    (fun _ : ι => standardGaussian.prod standardGaussian)
    (fun _ => pairRotation_gaussian θ)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => standardGaussian) (fun _ => standardGaussian)
  exact he.comp (hp.comp he.symm)

theorem twoCopyRotation_apply {ι : Type*} (θ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    twoCopyRotation θ z =
      (fun i => Real.cos θ * z.1 i - Real.sin θ * z.2 i,
        fun i => Real.sin θ * z.1 i + Real.cos θ * z.2 i) := by
  simp only [twoCopyRotation, pairRotation_apply]

#print axioms pairRotation_apply
#print axioms twoCopyRotation_gaussian
#print axioms twoCopyRotation_apply

#print axioms pairRotation_volume
#print axioms measurePreserving_withDensity
#print axioms pairDensity_radial
#print axioms pairRotation_sq_sum
#print axioms pairDensity_rotation
#print axioms gaussianPair_eq_withDensity
#print axioms pairRotation_gaussian

end
end ReflectedEntropy.GaussianRotation
