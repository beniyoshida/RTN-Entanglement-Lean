import MatrixSpectralBounds
import SchattenMeasurable
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Measurable functional calculus on actual Hermitian matrix families

Expanding-interval Weierstrass polynomials give pointwise matrix convergence
in the actual Euclidean operator norm. Thus a measurable Hermitian family
has measurable continuous functional calculus, including purification powers.
-/

namespace ReflectedEntropy.MatrixCFCMeasurable
noncomputable section
open Matrix Polynomial MeasureTheory Filter
open scoped Matrix.L2OpNorm Topology
variable {A : Type*} [Fintype A] [DecidableEq A]
local instance : CStarAlgebra (Matrix A A ℂ) := {}

def approximatingPolynomial (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) : Polynomial ℝ :=
  (exists_polynomial_near_of_continuousOn (-(n : ℝ)) n f hf.continuousOn
    (1 / ((n : ℝ) + 1)) (by positivity)).choose

theorem approximatingPolynomial_error (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ)
    (x : ℝ) (hx : |x| ≤ n) :
    |(approximatingPolynomial f hf n).eval x - f x| < 1 / ((n : ℝ) + 1) :=
  (exists_polynomial_near_of_continuousOn (-(n : ℝ)) n f hf.continuousOn
    (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec x (abs_le.mp hx)

theorem aeval_tendsto_cfc {D : Matrix A A ℂ} (hD : D.IsHermitian)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => aeval D (approximatingPolynomial f hf n)) atTop (𝓝 (cfc f D)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, ‖D‖ ≤ (n : ℝ) := hn.eventually (eventually_ge_atTop ‖D‖)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖aeval D (approximatingPolynomial f hf n) - cfc f D‖ ≤ 1 / ((n : ℝ) + 1) := by
    filter_upwards [hlarge] with n hnD
    rw [← cfc_polynomial (approximatingPolynomial f hf n) D hD]
    apply MatrixSpectralBounds.cfc_operator_error_le hD _ _ _ (by positivity)
    intro i
    exact (approximatingPolynomial_error f hf n _
      ((MatrixSpectralBounds.eigenvalue_abs_le_operator_norm hD i).trans hnD)).le
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound
    (tendsto_const_nhds.div_atTop (hn.atTop_add tendsto_const_nhds))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_cfc_family (D : Ω → Matrix A A ℂ) (hD : Measurable D)
    (hHermitian : ∀ ω, (D ω).IsHermitian) (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable (fun ω => cfc f (D ω)) := by
  apply measurable_of_tendsto_metrizable
    (fun n => ((approximatingPolynomial f hf n).continuous_aeval).measurable.comp hD)
  exact tendsto_pi_nhds.mpr (fun ω => aeval_tendsto_cfc (hHermitian ω) f hf)

theorem measurable_purification_power (D : Ω → Matrix A A ℂ) (hD : Measurable D)
    (hHermitian : ∀ ω, (D ω).IsHermitian) (a : ℝ) (ha : 0 ≤ a) :
    Measurable (fun ω => cfc (fun x : ℝ => x ^ a) (D ω)) :=
  measurable_cfc_family D hD hHermitian _ (Real.continuous_rpow_const ha)

omit [DecidableEq A] in
theorem measurableSet_isHermitian : MeasurableSet {D : Matrix A A ℂ | D.IsHermitian} := by
  change MeasurableSet {D : Matrix A A ℂ | star D = D}
  exact (isClosed_eq continuous_star continuous_id).measurableSet

/-- The standard total functional calculus is zero away from Hermitian
matrices, so the measurable statement extends to the full matrix space. -/
theorem measurable_cfc (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable (fun D : Matrix A A ℂ => cfc f D) := by
  classical
  let H : Matrix A A ℂ → Matrix A A ℂ := fun D => if D.IsHermitian then D else 0
  have hH : Measurable H := measurable_id.ite measurableSet_isHermitian measurable_const
  have hHerm : ∀ D, (H D).IsHermitian := by
    intro D
    by_cases hD : D.IsHermitian
    · simp [H, hD]
    · simp [H, hD]
  have heq : (fun D : Matrix A A ℂ => cfc f D) =
      fun D => if D.IsHermitian then cfc f (H D) else 0 := by
    funext D
    by_cases hD : D.IsHermitian
    · simp [H, hD]
    · rw [if_neg hD]
      exact cfc_apply_of_not_predicate (p := IsSelfAdjoint) D hD
  rw [heq]
  exact (measurable_cfc_family H hH hHerm f hf).ite measurableSet_isHermitian measurable_const

#print axioms approximatingPolynomial_error
#print axioms aeval_tendsto_cfc
#print axioms measurable_cfc_family
#print axioms measurable_purification_power
#print axioms measurableSet_isHermitian
#print axioms measurable_cfc
end
end ReflectedEntropy.MatrixCFCMeasurable
