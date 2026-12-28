import GaussianMultilinearSmallBall
import GaussianDifferenceCubeFin

/-! # Ordinary finite-word Gaussian multilinear small balls

The recursive tensor theorem is transported to ordinary `Fin d → ι` words
and to the actual independent Gaussian block law. Scaling is established by
pushforward of genuine Gaussian measures, including the `N(0,2/d)` law in
the finite-difference reduction.
-/

namespace ReflectedEntropy.GaussianMultilinearFin
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianAffineSmallBall
open GaussianDifferenceCube GaussianDifferenceCubeFin GaussianMultilinearSmallBall
open scoped BigOperators NNReal
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance indexMeasurable : MeasurableSpace ι := ⊤

def finEval {d : ℕ} (c : (Fin d → ι) → ℝ) (y : Fin d → ι → ℝ) : ℝ :=
  ∑ w, c w * ∏ j, y j (w j)

def finCoefficientSq {d : ℕ} (c : (Fin d → ι) → ℝ) : ℝ := ∑ w, c w ^ 2

def recursiveCoefficient {d : ℕ} (c : (Fin d → ι) → ℝ)
    (I : ProductSpace ι d) : ℝ := c ((finEquiv (α := ι) d).symm I)

theorem monomial_finEquiv (d : ℕ) (w : Fin d → ι) (y : Fin d → ι → ℝ) :
    monomial d (finEquiv d w) (finEquiv d y) = ∏ j, y j (w j) := by
  induction d with
  | zero => simp [finEquiv_zero, monomial]
  | succ d ih =>
    rw [finEquiv_succ, finEquiv_succ, monomial, ih, Fin.prod_univ_succ]

theorem tensorEval_finEquiv {d : ℕ} (c : (Fin d → ι) → ℝ)
    (y : Fin d → ι → ℝ) :
    tensorEval d (recursiveCoefficient c) (finEquiv d y) = finEval c y := by
  unfold tensorEval
  rw [← (finEquiv (α := ι) d).toEquiv.sum_comp]
  change (∑ w, c ((finEquiv d).symm (finEquiv d w)) *
    monomial d (finEquiv d w) (finEquiv d y)) = _
  simp only [recursiveCoefficient, MeasurableEquiv.symm_apply_apply, monomial_finEquiv, finEval]

theorem coefficientSq_finEquiv {d : ℕ} (c : (Fin d → ι) → ℝ) :
    coefficientSq d (recursiveCoefficient c) = finCoefficientSq c := by
  unfold coefficientSq
  rw [← (finEquiv (α := ι) d).toEquiv.sum_comp]
  change (∑ w, c ((finEquiv d).symm (finEquiv d w)) ^ 2) = _
  simp only [recursiveCoefficient, MeasurableEquiv.symm_apply_apply, finCoefficientSq]

theorem finEval_measurable {d : ℕ} (c : (Fin d → ι) → ℝ) : Measurable (finEval c) := by
  unfold finEval
  fun_prop

/-- The all-degree result for arbitrary ordinary word coefficients and the
actual finite independent standard Gaussian block law. -/
theorem gaussian_multilinear_smallBall (d : ℕ) (c : (Fin (d + 1) → ι) → ℝ)
    (hc : 0 < finCoefficientSq c) (t ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin (d + 1) => productGaussian ι)).real
      {y | |finEval c y - t| ≤ ε * Real.sqrt (finCoefficientSq c)} ≤
        degreeConstant d * ε ^ (((2 : ℝ) ^ d)⁻¹) := by
  have H := tensorEval_power_smallBall d (recursiveCoefficient c)
    (by rwa [coefficientSq_finEquiv]) t ε hε
  have hm : MeasurableSet {x : ProductSpace (ι → ℝ) (d + 1) |
      |tensorEval (d + 1) (recursiveCoefficient c) x - t| ≤
        ε * Real.sqrt (coefficientSq (d + 1) (recursiveCoefficient c))} :=
    measurableSet_le ((tensorEval_measurable _ _).sub measurable_const).abs measurable_const
  rw [← (finEquiv_measurePreserving (productGaussian ι) (d + 1)).measureReal_preimage
    hm.nullMeasurableSet] at H
  simpa only [Set.mem_preimage, Set.preimage_setOf_eq, tensorEval_finEquiv,
    coefficientSq_finEquiv] using H

def coordinateGaussian (v : ℝ≥0) (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 v)

instance coordinateGaussian_probability (v : ℝ≥0) : IsProbabilityMeasure (coordinateGaussian v ι) := by
  unfold coordinateGaussian
  infer_instance

def blockGaussian (d : ℕ) (v : ℝ≥0) (ι : Type*) [Fintype ι] :
    Measure (Fin d → ι → ℝ) := Measure.pi (fun _ : Fin d => coordinateGaussian v ι)

instance blockGaussian_probability (d : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (blockGaussian d v ι) := by
  unfold blockGaussian
  letI : IsProbabilityMeasure (coordinateGaussian v ι) := coordinateGaussian_probability v
  constructor
  simp only [Measure.pi_univ, measure_univ, Finset.prod_const_one]

/-- Scalar Gaussian scaling transports every coordinate of the actual
independent finite-dimensional Gaussian law. -/
theorem coordinateGaussian_scaling (v : ℝ≥0) :
    MeasurePreserving (fun x : ι → ℝ => fun i => Real.sqrt (v : ℝ) * x i)
      (productGaussian ι) (coordinateGaussian v ι) := by
  apply measurePreserving_pi
  intro i
  refine ⟨by fun_prop, ?_⟩
  simpa only [add_zero] using gaussianReal_standard_representation 0 v

/-- Independent Gaussian blocks retain their actual product law under the
same coordinate scaling. -/
theorem blockGaussian_scaling (d : ℕ) (v : ℝ≥0) :
    MeasurePreserving (fun y : Fin d → ι → ℝ => fun j i => Real.sqrt (v : ℝ) * y j i)
      (Measure.pi (fun _ : Fin d => productGaussian ι)) (blockGaussian d v ι) := by
  exact measurePreserving_pi _ _ (fun _ => coordinateGaussian_scaling v)

theorem finEval_scaling {d : ℕ} (c : (Fin d → ι) → ℝ) (s : ℝ)
    (y : Fin d → ι → ℝ) :
    finEval c (fun j i => s * y j i) = s ^ d * finEval c y := by
  unfold finEval
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- All-degree actual independent `N(0,v)` multilinear anti-concentration.
The normalization includes the proved homogeneous Gaussian scaling factor. -/
theorem gaussian_multilinear_scaled_smallBall (d : ℕ) (c : (Fin (d + 1) → ι) → ℝ)
    (hc : 0 < finCoefficientSq c) (v : ℝ≥0) (hv : 0 < v)
    (t ε : ℝ) (hε : 0 < ε) :
    (blockGaussian (d + 1) v ι).real {y | |finEval c y - t| ≤
      ε * (Real.sqrt (v : ℝ)) ^ (d + 1) * Real.sqrt (finCoefficientSq c)} ≤
        degreeConstant d * ε ^ (((2 : ℝ) ^ d)⁻¹) := by
  let s : ℝ := Real.sqrt (v : ℝ) ^ (d + 1)
  have hs : 0 < s := pow_pos (Real.sqrt_pos.2 hv) _
  have hm : MeasurableSet {y : Fin (d + 1) → ι → ℝ | |finEval c y - t| ≤
      ε * s * Real.sqrt (finCoefficientSq c)} :=
    measurableSet_le ((finEval_measurable c).sub measurable_const).abs measurable_const
  rw [← (blockGaussian_scaling (ι := ι) (d + 1) v).measureReal_preimage hm.nullMeasurableSet]
  have hpre : (fun y : Fin (d + 1) → ι → ℝ => fun j i => Real.sqrt (v : ℝ) * y j i) ⁻¹'
      {y | |finEval c y - t| ≤ ε * s * Real.sqrt (finCoefficientSq c)} =
      {y | |finEval c y - t / s| ≤ ε * Real.sqrt (finCoefficientSq c)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq, finEval_scaling]
    change |s * finEval c y - t| ≤ ε * s * Real.sqrt (finCoefficientSq c) ↔ _
    rw [show s * finEval c y - t = s * (finEval c y - t / s) by field_simp; ring,
      abs_mul, abs_of_pos hs, show ε * s * Real.sqrt (finCoefficientSq c) =
        s * (ε * Real.sqrt (finCoefficientSq c)) by ring, mul_le_mul_left hs]
  rw [hpre]
  exact gaussian_multilinear_smallBall d c hc (t / s) ε hε

/-- The precise direction law used by the Gaussian finite-difference
reduction: each direction coordinate has variance `2 / degree`. -/
theorem gaussian_multilinear_differenceLaw_smallBall (d : ℕ)
    (c : (Fin (d + 1) → ι) → ℝ) (hc : 0 < finCoefficientSq c)
    (t ε : ℝ) (hε : 0 < ε) :
    (blockGaussian (d + 1) (⟨2 / (d + 1 : ℝ), by positivity⟩ : ℝ≥0) ι).real
      {y | |finEval c y - t| ≤ ε * (Real.sqrt (2 / (d + 1 : ℝ))) ^ (d + 1) *
        Real.sqrt (finCoefficientSq c)} ≤ degreeConstant d * ε ^ (((2 : ℝ) ^ d)⁻¹) := by
  exact gaussian_multilinear_scaled_smallBall d c hc _
    (by change (0 : ℝ) < 2 / (d + 1 : ℝ); positivity) t ε hε

/-- A proved positive lower bound on the coefficient mass can be used
directly as the normalizer in the genuine Gaussian estimate. -/
theorem gaussian_multilinear_massLower_smallBall (d : ℕ)
    (c : (Fin (d + 1) → ι) → ℝ) (M : ℝ) (hM : 0 < M)
    (hMc : M ≤ finCoefficientSq c) (v : ℝ≥0) (hv : 0 < v)
    (t ε : ℝ) (hε : 0 < ε) :
    (blockGaussian (d + 1) v ι).real {y | |finEval c y - t| ≤
      ε * (Real.sqrt (v : ℝ)) ^ (d + 1) * Real.sqrt M} ≤
        degreeConstant d * ε ^ (((2 : ℝ) ^ d)⁻¹) := by
  refine (measureReal_mono (μ := blockGaussian (d + 1) v ι) (s₁ :=
    {y | |finEval c y - t| ≤ ε * (Real.sqrt (v : ℝ)) ^ (d + 1) * Real.sqrt M})
    (s₂ := {y | |finEval c y - t| ≤ ε * (Real.sqrt (v : ℝ)) ^ (d + 1) *
      Real.sqrt (finCoefficientSq c)}) ?_).trans
      (gaussian_multilinear_scaled_smallBall d c (hM.trans_le hMc) v hv t ε hε)
  intro y hy
  exact hy.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMc) (by positivity))

/-- An absolute radius can be used without normalizing the coefficient
tensor or assuming any distributional estimate. -/
theorem gaussian_multilinear_absolute_smallBall (d : ℕ)
    (c : (Fin (d + 1) → ι) → ℝ) (hc : 0 < finCoefficientSq c)
    (v : ℝ≥0) (hv : 0 < v) (t r : ℝ) (hr : 0 < r) :
    (blockGaussian (d + 1) v ι).real {y | |finEval c y - t| ≤ r} ≤
      degreeConstant d *
        (r / (Real.sqrt (v : ℝ) ^ (d + 1) * Real.sqrt (finCoefficientSq c))) ^
          (((2 : ℝ) ^ d)⁻¹) := by
  have hscale : 0 < Real.sqrt (v : ℝ) ^ (d + 1) * Real.sqrt (finCoefficientSq c) :=
    mul_pos (pow_pos (Real.sqrt_pos.2 hv) _) (Real.sqrt_pos.2 hc)
  have H := gaussian_multilinear_scaled_smallBall d c hc v hv t
    (r / (Real.sqrt (v : ℝ) ^ (d + 1) * Real.sqrt (finCoefficientSq c)))
      (div_pos hr hscale)
  have heq : r / (Real.sqrt (v : ℝ) ^ (d + 1) * Real.sqrt (finCoefficientSq c)) *
      Real.sqrt (v : ℝ) ^ (d + 1) * Real.sqrt (finCoefficientSq c) = r := by
    rw [mul_assoc, div_mul_cancel₀ _ hscale.ne']
  simpa only [heq] using H

#print axioms monomial_finEquiv
#print axioms tensorEval_finEquiv
#print axioms coefficientSq_finEquiv
#print axioms finEval_measurable
#print axioms gaussian_multilinear_smallBall
#print axioms coordinateGaussian_scaling
#print axioms blockGaussian_scaling
#print axioms finEval_scaling
#print axioms gaussian_multilinear_scaled_smallBall
#print axioms gaussian_multilinear_differenceLaw_smallBall
#print axioms gaussian_multilinear_massLower_smallBall
#print axioms gaussian_multilinear_absolute_smallBall

end
end ReflectedEntropy.GaussianMultilinearFin
