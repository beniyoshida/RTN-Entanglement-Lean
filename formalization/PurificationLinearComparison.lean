import PurificationEntropyAssembly

/-! # Actual positive-power purification versus its linear approximation

The order-zero Taylor polynomial is exactly X. The previously verified
dimension-uniform matrix Taylor estimate therefore proves convergence of
the actual realigned CFC purification to its linear Gram approximation.
-/
namespace ReflectedEntropy.PurificationLinearComparison
noncomputable section
open Matrix MeasureTheory Filter ReflectedState SchattenInequalities
  PurificationFamilyApprox PurificationEntropyAssembly
open scoped Topology Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

theorem scalarPolynomial_order_zero (a : ℝ) : PurificationTaylor.scalarPolynomial a 0 = Polynomial.X := by
  have h0 := (PurificationTaylor.powerSeries_has (a - 1)).coeff_zero (fun _ => (1 : ℝ))
  simp only [Real.one_rpow] at h0
  change (PurificationTaylor.powerSeries (a - 1)).coeff 0 = 1 at h0
  simp [PurificationTaylor.scalarPolynomial, h0]

variable {I : Type*} {P Q K : I → Type*}
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] [∀ i, DecidableEq (K i)]
    [∀ i, Nonempty (K i)]

theorem realignedPolynomial_order_zero (a : ℝ) (i : I) (T : Matrix (P i × Q i) (K i) ℂ) :
    realignedPolynomial (P := P) (Q := Q) (K := K) a 0 i T = realignedPower (P := P) (Q := Q) (K := K) 1 i T := by
  simp only [realignedPolynomial, realignedPower, scalarPolynomial_order_zero, Polynomial.eval_X, Real.rpow_one]

theorem linear_difference_eq_error (a : ℝ) (i : I) (T : Matrix (P i × Q i) (K i) ℂ) :
    frobeniusNorm (realignedPower (P := P) (Q := Q) (K := K) a i T - realignedPower (P := P) (Q := Q) (K := K) 1 i T) =
      normalizedError (A := fun i => P i × Q i) (B := K) a 0 i T := by
  rw [← realignedPolynomial_order_zero (P := P) (Q := Q) (K := K) a i T]
  have H : realignedPower (P := P) (Q := Q) (K := K) a i T - realignedPolynomial (P := P) (Q := Q) (K := K) a 0 i T =
      Realignment.realign (((Real.sqrt (Fintype.card (K i)))⁻¹ : ℂ) •
        (cfc (fun x : ℝ => x ^ a) (T * Tᴴ) -
          cfc (PurificationTaylor.scalarPolynomial a 0).eval (T * Tᴴ))) := by
    ext r c
    simp only [realignedPower, realignedPolynomial, Realignment.realign, Matrix.sub_apply,
      Matrix.smul_apply, smul_sub]
  rw [H, frobeniusNorm, frobeniusSq_realign]
  rfl

variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]

theorem linear_difference_probability_zero
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop) (hχone : ∀ i, 1 < χ i)
    (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (a α : ℝ) (ha : 0 < a) (hα : 0 < α)
    (hflat : Tendsto (fun i => (μ i).real {x | χ i ^ (-α) < ‖(T i x)ᴴ * T i x - 1‖}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (realignedPower (P := P) (Q := Q) (K := K) a i (T i x) - realignedPower (P := P) (Q := Q) (K := K) 1 i (T i x))}) l (𝓝 0) := by
  have H := normalized_error_power_tight (A := fun i => P i × Q i) (B := K)
    μ l χ T a ha 0 α hα hχ (fun i => zero_lt_one.trans (hχone i)) hflat
  simp only [Nat.cast_zero, zero_add, mul_one] at H
  have Htail := RandomApproximation.power_tight_tail_tendsto_zero μ l χ
    (fun i x => normalizedError (A := fun i => P i × Q i) (B := K) a 0 i (T i x))
    α (α / 2) (half_pos hα) hχone hχ H
  have he : -α + α / 2 = -(α / 2) := by ring
  rw [he] at Htail
  intro ε hε
  have hsmall : ∀ᶠ i in l, χ i ^ (-(α / 2)) < ε :=
    ((tendsto_rpow_neg_atTop (half_pos hα)).comp hχ).eventually (eventually_lt_nhds hε)
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ Htail
  filter_upwards [hsmall] with i hi
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change χ i ^ (-(α / 2)) < normalizedError (A := fun i => P i × Q i) (B := K) a 0 i (T i x)
  rw [← linear_difference_eq_error (P := P) (Q := Q) (K := K) a i (T i x)]
  exact hi.trans hx

#print axioms scalarPolynomial_order_zero
#print axioms realignedPolynomial_order_zero
#print axioms linear_difference_eq_error
#print axioms linear_difference_probability_zero
end
end ReflectedEntropy.PurificationLinearComparison
