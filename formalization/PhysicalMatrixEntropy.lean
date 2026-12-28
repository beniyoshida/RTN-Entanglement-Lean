import DensityEntropy
import SchattenMeasurable
import PhysicalNormalization

/-!
# The entropy of the actual normalized coefficient matrix

The physical Rényi entropy is identified with the actual Schatten moment
divided by the Frobenius normalization. Measurability follows from the
matrix norm continuity proved separately; no measurable choice of spectral
bases is supplied.
-/

namespace ReflectedEntropy.PhysicalMatrixEntropy
noncomputable section
open Matrix MeasureTheory ReflectedState SingularValueMoments SchattenInequalities Filter
open scoped BigOperators Matrix.L2OpNorm ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
local instance : CStarAlgebra (Matrix A A ℂ) := {}

theorem cfc_smul_rpow {D : Matrix A A ℂ} (hD : D.PosSemidef)
    (r n : ℝ) (hr : 0 ≤ r) :
    cfc (fun x : ℝ => x ^ n) (r • D) = r ^ n • cfc (fun x : ℝ => x ^ n) D := by
  have hf : ContinuousOn (fun x : ℝ => x ^ n) ((r * ·) '' spectrum ℝ D) :=
    ((Matrix.finite_real_spectrum (A := D)).image _).continuousOn _
  calc
    _ = cfc (fun x : ℝ => (r * x) ^ n) D :=
      (cfc_comp_const_mul (p := IsSelfAdjoint) r (fun x : ℝ => x ^ n) D hf hD.isHermitian).symm
    _ = cfc (fun x : ℝ => r ^ n * x ^ n) D := by
      apply cfc_congr
      intro x hx
      rw [hD.isHermitian.eigenvalues_eq_spectrum_real] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Real.mul_rpow hr (hD.eigenvalues_nonneg i)
    _ = _ := cfc_const_mul _ _ D ((Matrix.finite_real_spectrum (A := D)).continuousOn _)

theorem marginal_moment_eq_normalized_singularMoment (C : Matrix A B ℂ)
    (n : ℝ) (hn : 0 < n) :
    (Matrix.trace (cfc (fun x : ℝ => x ^ n) (marginal C))).re =
      singularMoment C (2 * n) / frobeniusSq C ^ n := by
  rw [marginal, cfc_smul_rpow (Matrix.posSemidef_self_mul_conjTranspose C)
    _ n (inv_nonneg.mpr (frobeniusSq_nonneg C)), Matrix.trace_smul]
  rw [Complex.smul_re, smul_eq_mul]
  rw [← singularMoment_eq_trace_cfc C n hn, Real.inv_rpow (frobeniusSq_nonneg C)]
  ring

theorem renyi_eq_schatten_normalization (C : Matrix A B ℂ) (n χ : ℝ) (hn : 1 < n) :
    DensityEntropy.renyi C n / Real.log χ =
      PhysicalNormalization.normalizedEntropyCoefficient n (schatten C (2 * n))
        (frobeniusSq C) χ := by
  rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace C n (by linarith),
    marginal_moment_eq_normalized_singularMoment C n (by linarith)]
  unfold PhysicalNormalization.normalizedEntropyCoefficient
  rw [SchattenTriangle.schatten_pow C (2 * n) (by linarith)]
  rw [div_div]
  rw [show (1 - n) * Real.log χ = -((n - 1) * Real.log χ) by ring, div_neg]
  exact (neg_div _ _).symm

omit [DecidableEq A] in
theorem measurable_frobeniusSq : Measurable (frobeniusSq : Matrix A B ℂ → ℝ) := by
  have h := SchattenMeasurable.continuous_frobeniusNorm (A := A) (B := B)
  have heq : (fun C : Matrix A B ℂ => frobeniusNorm C ^ 2) = frobeniusSq := by
    funext C
    exact Real.sq_sqrt (frobeniusSq_nonneg C)
  rw [← heq]
  exact (h.pow 2).measurable

theorem measurable_renyi (n : ℝ) (hn : 1 < n) :
    Measurable (fun C : Matrix A B ℂ => DensityEntropy.renyi C n) := by
  have heq : (fun C : Matrix A B ℂ => DensityEntropy.renyi C n) =
      fun C => Real.log (singularMoment C (2 * n) / frobeniusSq C ^ n) / (1 - n) := by
    funext C
    rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace C n (by linarith),
      marginal_moment_eq_normalized_singularMoment C n (by linarith)]
  rw [heq]
  exact ((SchattenMeasurable.measurable_singularMoment (2 * n) (by linarith)).div
    (measurable_frobeniusSq.pow_const n)).log.div_const _

theorem renyi_zero (n : ℝ) (hn : 0 < n) :
    DensityEntropy.renyi (0 : Matrix A B ℂ) n = 0 := by
  rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace _ n hn]
  simp [marginal, frobeniusSq, Real.zero_rpow hn.ne']

section VaryingDimensions
variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {M N : I → Type*} [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    [∀ i, DecidableEq (M i)]

/-- Final mean convergence for actual matrix entropy: measurability and
the uniform entropy bound are discharged by matrix facts. The remaining
probability convergence is stated explicitly. -/
theorem matrix_renyi_probability_to_mean
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (hC : ∀ i, Measurable (C i)) (χ : I → ℝ) (hχ : ∀ i, 1 < χ i)
    (n L c : ℝ) (hn : 1 < n) (hc : 0 ≤ c)
    (hdim : ∀ i, (Fintype.card (M i) : ℝ) ≤ χ i ^ c)
    (hprob : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i => (ν i).real {ω | ε < |DensityEntropy.renyi (C i ω) n /
        Real.log (χ i) - L|}) l (nhds 0)) :
    Tendsto (fun i => ∫ ω,
      |DensityEntropy.renyi (C i ω) n / Real.log (χ i) - L| ∂ν i) l (nhds 0) := by
  apply PhysicalNormalization.bounded_probability_limit_tendsto_mean_absolute_error
    ν l _ L c
  · intro i
    exact ((measurable_renyi n hn).comp (hC i)).div_const _
  · intro i ω
    by_cases hz : C i ω = 0
    · simpa [hz, renyi_zero n (by linarith)] using hc
    · exact DensityEntropy.marginal_renyi_coefficient_bound (C i ω) hz n
        (χ i) c hn (hχ i) (hdim i)
  · exact hprob
end VaryingDimensions

#print axioms cfc_smul_rpow
#print axioms marginal_moment_eq_normalized_singularMoment
#print axioms renyi_eq_schatten_normalization
#print axioms measurable_frobeniusSq
#print axioms measurable_renyi
#print axioms renyi_zero
#print axioms matrix_renyi_probability_to_mean

end
end ReflectedEntropy.PhysicalMatrixEntropy
