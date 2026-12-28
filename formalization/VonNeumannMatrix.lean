import EntropyContinuity
import MatrixCFCMeasurable
import PhysicalMatrixEntropy

/-! # Measurability and purity sandwich for actual von Neumann entropy -/
namespace ReflectedEntropy.VonNeumannMatrix
noncomputable section
open Matrix MeasureTheory ReflectedState EntropyContinuity DensityEntropy
open scoped Matrix.L2OpNorm ComplexOrder BigOperators
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

omit [DecidableEq A] in
theorem measurable_marginal : Measurable (marginal : Matrix A B ℂ → Matrix A A ℂ) := by
  have hf : Measurable (fun C : Matrix A B ℂ => ((frobeniusSq C)⁻¹ : ℂ)) :=
    by simpa only [Function.comp_def, Complex.ofReal_inv] using
      Complex.continuous_ofReal.measurable.comp PhysicalMatrixEntropy.measurable_frobeniusSq.inv
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [marginal, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_inv]
  apply hf.mul
  apply Finset.measurable_sum
  intro k _
  exact ((measurable_pi_apply k).comp (measurable_pi_apply i)).mul
    (Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply k).comp (measurable_pi_apply j)))

theorem measurable_vonNeumannEntropy :
    Measurable (vonNeumannEntropy : Matrix A A ℂ → ℝ) := by
  have hc := MatrixCFCMeasurable.measurable_cfc (A := A) (fun x : ℝ => x * Real.log x)
    Real.continuous_mul_log
  change Measurable (fun D : Matrix A A ℂ => -(∑ i, (cfc (fun x : ℝ => x * Real.log x) D) i i).re)
  apply Measurable.neg
  exact Complex.continuous_re.measurable.comp
    (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hc)))

theorem measurable_vonNeumann : Measurable (DensityEntropy.vonNeumann : Matrix A B ℂ → ℝ) := by
  have h := measurable_vonNeumannEntropy.comp (measurable_marginal (A := A) (B := B))
  change Measurable (fun C : Matrix A B ℂ => vonNeumannEntropy (marginal C)) at h
  simpa only [vonNeumannEntropy_marginal, DensityEntropy.vonNeumann] using h

theorem renyi_two_eq_neg_log_purity (C : Matrix A B ℂ) :
    DensityEntropy.renyi C 2 = -Real.log (Matrix.trace (marginal C ^ 2)).re := by
  rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace C 2 (by norm_num)]
  have hcfc : cfc (fun x : ℝ => x ^ (2 : ℝ)) (marginal C) = marginal C ^ 2 := by
    simpa only [Real.rpow_two] using
      (cfc_pow_id (R := ℝ) (p := IsSelfAdjoint) (marginal C) 2 (marginal_posSemidef C).isHermitian)
  rw [hcfc]
  norm_num
  ring

theorem renyi_two_le_vonNeumann (C : Matrix A B ℂ) (hC : C ≠ 0) :
    DensityEntropy.renyi C 2 ≤ DensityEntropy.vonNeumann C := by
  rw [renyi_two_eq_neg_log_purity]
  exact marginal_neg_log_purity_le_vonNeumann C hC

theorem vonNeumann_zero : DensityEntropy.vonNeumann (0 : Matrix A B ℂ) = 0 := by
  unfold DensityEntropy.vonNeumann
  rw [← vonNeumannEntropy_marginal]
  simp [vonNeumannEntropy, marginal, frobeniusSq]

#print axioms measurable_marginal
#print axioms measurable_vonNeumannEntropy
#print axioms measurable_vonNeumann
#print axioms renyi_two_eq_neg_log_purity
#print axioms renyi_two_le_vonNeumann
#print axioms vonNeumann_zero
end
end ReflectedEntropy.VonNeumannMatrix
