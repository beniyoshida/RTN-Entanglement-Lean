import MatrixPurificationApprox
import MatrixCFCMeasurable
import PhysicalMatrixEntropy

/-! # Actual purification normalization from support flatness -/
namespace ReflectedEntropy.PurificationNormalization
noncomputable section
open Matrix ReflectedState SchattenInequalities MeasureTheory Filter
open scoped Topology Matrix.L2OpNorm
variable {A : Type*} [Fintype A] [DecidableEq A]
local instance : CStarAlgebra (Matrix A A ℂ) := {}

theorem purification_normalization_near_one (a : ℝ) (ha : 0 < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Matrix A A ℂ) (hD : D.IsHermitian),
      0 < D.rank →
      (∀ i, hD.eigenvalues i ≠ 0 → |hD.eigenvalues i - 1| ≤ δ) →
      |frobeniusSq (cfc (fun x : ℝ => x ^ a) D) / D.rank - 1| ≤ ε := by
  have hc : ContinuousAt (fun x : ℝ => (x ^ a) ^ 2) 1 :=
    ((Real.continuous_rpow_const ha.le).pow 2).continuousAt
  obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro D hD hrank hflat
  apply MatrixPurificationApprox.support_average_square_error hD (fun x : ℝ => x ^ a)
    (Real.zero_rpow ha.ne') hrank
  intro i hi
  have hx : dist (hD.eigenvalues i) 1 < r := by
    rw [Real.dist_eq]
    exact (hflat i hi).trans_lt (by linarith)
  simpa only [Real.dist_eq, Real.one_rpow, one_pow] using (H hx).le

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- Support flatness implies convergence of the actual Frobenius
normalization on varying matrix dimensions and probability spaces. -/
theorem purification_normalization_tendsto_probability
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (D : (i : I) → Ω i → Matrix (M i) (M i) ℂ)
    (hD : ∀ i ω, (D i ω).IsHermitian)
    (hrank : ∀ i ω, 0 < (D i ω).rank)
    (hflat : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => (ν i).real {ω | ∃ j, (hD i ω).eigenvalues j ≠ 0 ∧
        δ < |(hD i ω).eigenvalues j - 1|}) l (𝓝 0))
    (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (ν i).real {ω |
      ε < |frobeniusSq (cfc (fun x : ℝ => x ^ a) (D i ω)) /
        (D i ω).rank - 1|}) l (𝓝 0) := by
  -- The scalar radius is independent of the varying matrix dimension.
  have hc : ContinuousAt (fun x : ℝ => (x ^ a) ^ 2) 1 :=
    ((Real.continuous_rpow_const ha.le).pow 2).continuousAt
  obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.mp hc ε hε
  have hbound : ∀ i, (ν i).real {ω |
      ε < |frobeniusSq (cfc (fun x : ℝ => x ^ a) (D i ω)) /
        (D i ω).rank - 1|} ≤
      (ν i).real {ω | ∃ j, (hD i ω).eigenvalues j ≠ 0 ∧
        r / 2 < |(hD i ω).eigenvalues j - 1|} := by
    intro i
    apply measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_contra hn
    change ¬ ∃ j, (hD i ω).eigenvalues j ≠ 0 ∧
      r / 2 < |(hD i ω).eigenvalues j - 1| at hn
    push_neg at hn
    have hb := MatrixPurificationApprox.support_average_square_error (hD i ω)
      (fun x : ℝ => x ^ a) (Real.zero_rpow ha.ne') (hrank i ω) ε (by
        intro j hj
        have hx : dist ((hD i ω).eigenvalues j) 1 < r := by
          rw [Real.dist_eq]
          exact (hn j hj).trans_lt (by linarith)
        simpa only [Real.dist_eq, Real.one_rpow, one_pow] using (H hx).le)
    exact (not_lt_of_ge hb) hω
  exact squeeze_zero (fun _ => measureReal_nonneg) hbound (hflat _ (half_pos hr))

#print axioms purification_normalization_near_one
#print axioms purification_normalization_tendsto_probability
end
end ReflectedEntropy.PurificationNormalization
