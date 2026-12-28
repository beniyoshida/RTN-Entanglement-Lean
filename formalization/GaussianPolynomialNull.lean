import GaussianSmallBall
import GaussianStein
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Data.Fintype.Option

/-!
# Null zero sets of nonzero Gaussian polynomials

Complex coefficients and real input coordinates are allowed. The proof
separates one variable, retains a nonzero coefficient, and uses Fubini and
the finite root set of the resulting univariate polynomial. It applies to
arbitrary finite products of sigma-finite nonatomic real measures, and thus
to the genuine Gaussian ensemble. It supplies no dimension-uniform rate.
-/

namespace ReflectedEntropy.GaussianPolynomialNull

universe u

open MeasureTheory MvPolynomial
open GaussianMoments GaussianStein
open Filter Topology

noncomputable section

theorem continuous_evalReal {ι : Type*} (p : MvPolynomial ι ℂ) :
    Continuous (evalReal p) :=
  p.continuous_eval.comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (continuous_apply i))

theorem univariate_evalReal_ae_ne_zero (μ : Measure ℝ) [NoAtoms μ]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∀ᵐ x : ℝ ∂μ, p.eval (x : ℂ) ≠ 0 := by
  have hf : {x : ℝ | p.eval (x : ℂ) = 0}.Finite :=
    (Polynomial.finite_setOf_isRoot hp).preimage Complex.ofReal_injective.injOn
  exact ae_iff.mpr (by simpa only [not_ne_iff] using hf.measure_zero (μ := μ))

/-- Nonzero coordinate polynomials are nonzero almost everywhere under
actual finite product measures. This is a null-set theorem, not a
Carbery--Wright quantitative estimate. -/
theorem evalReal_ae_ne_zero_pi {ι : Type u} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NoAtoms (μ i)]
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, evalReal p x ≠ 0 := by
  classical
  let P : ∀ (τ : Type u) [Fintype τ], Prop := fun τ _ =>
    ∀ (ν : τ → Measure ℝ) [∀ i, SigmaFinite (ν i)] [∀ i, NoAtoms (ν i)]
      (q : MvPolynomial τ ℂ), q ≠ 0 →
      ∀ᵐ x ∂Measure.pi ν, evalReal q x ≠ 0
  have hP : P ι := by
    apply Fintype.induction_empty_option (P := P)
    · intro α β _ e ih ν _ _ q hq
      letI : Fintype α := Fintype.ofEquiv β e.symm
      let r : MvPolynomial α ℂ := rename e.symm q
      have hr : r ≠ 0 := by
        exact fun hz => hq ((rename_injective e.symm e.symm.injective)
          (by simpa only [map_zero] using hz))
      have hgood := ih (fun i => ν (e i)) r hr
      have hpres := measurePreserving_piCongrLeft (α := fun _ : β => ℝ) ν e
      rw [← hpres.map_eq]
      apply (ae_map_iff hpres.measurable.aemeasurable
        (((measurableSet_singleton 0).preimage
          (continuous_evalReal q).measurable).compl)).mpr
      filter_upwards [hgood] with x hx
      change evalReal q (MeasurableEquiv.piCongrLeft (fun _ : β => ℝ) e x) ≠ 0
      convert hx using 1
      unfold evalReal r
      rw [eval_rename]
      congr 2
      funext i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    · intro ν _ _ q hq
      apply ae_of_all
      intro x hx
      have heq := q.eq_C_of_isEmpty
      rw [evalReal, heq, eval_C] at hx
      exact hq (heq.trans (by rw [hx, map_zero]))
    · intro α _ ih ν _ _ q hq
      let r : Polynomial (MvPolynomial α ℂ) := optionEquivLeft ℂ α q
      have hr : r ≠ 0 := by
        exact fun hz => hq ((optionEquivLeft ℂ α).injective
          (by simpa only [map_zero] using hz))
      have hlead : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr
      have hgood := ih (fun i => ν (some i)) r.leadingCoeff hlead
      let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option α => ℝ)).symm
      rw [← Measure.pi_map_piOptionEquivProd ν]
      apply (ae_map_iff e.measurable.aemeasurable
        (((measurableSet_singleton 0).preimage
          (continuous_evalReal q).measurable).compl)).mpr
      apply (Measure.ae_prod_iff_ae_ae
        (((measurableSet_singleton 0).preimage
          ((continuous_evalReal q).measurable.comp e.measurable)).compl)).mpr
      filter_upwards [hgood] with x hx
      let s : Polynomial ℂ := r.map (MvPolynomial.eval (fun i => (x i : ℂ)))
      have hs : s ≠ 0 := by
        intro hz
        have hc := congrArg (fun f : Polynomial ℂ => f.coeff r.natDegree) hz
        apply hx
        simpa only [s, Polynomial.coeff_map, Polynomial.coeff_zero,
          Polynomial.leadingCoeff, evalReal] using hc
      filter_upwards [univariate_evalReal_ae_ne_zero (ν none) s hs] with y hy
      change evalReal q (e (x, y)) ≠ 0
      have he : (fun i => ((e (x, y)) i : ℂ)) =
          fun i => Option.elim i (y : ℂ) (fun j => (x j : ℂ)) := by
        funext i
        cases i <;> rfl
      unfold evalReal
      rw [he, optionEquivLeft_elim_eval]
      exact hy
  exact hP μ p hp

theorem gaussian_polynomial_ae_ne_zero {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∀ᵐ x ∂productGaussian ι, evalReal p x ≠ 0 :=
  evalReal_ae_ne_zero_pi (fun _ => standardGaussian) p hp

theorem gaussian_polynomial_zeroSet {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    productGaussian ι {x | evalReal p x = 0} = 0 := by
  simpa only [ae_iff, not_ne_iff] using gaussian_polynomial_ae_ne_zero p hp

/-- For each fixed nonzero polynomial in a fixed finite Gaussian space,
small-ball probabilities tend to zero. No rate uniform in the coordinate
count or polynomial is claimed. -/
theorem fixed_gaussian_polynomial_smallBall_tendsto_zero {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    Tendsto (fun t : ℝ => (productGaussian ι).real {x | ‖evalReal p x‖ ≤ t})
      (𝓝[>] 0) (𝓝 0) := by
  have hsets : (⋂ r > (0 : ℝ), {x | ‖evalReal p x‖ ≤ r}) =
      {x | evalReal p x = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hx
      by_contra hne
      have hpos : 0 < ‖evalReal p x‖ := norm_pos_iff.mpr hne
      have h := hx (‖evalReal p x‖ / 2) (half_pos hpos)
      linarith
    · intro hx r hr
      simpa only [hx, norm_zero] using hr.le
  have hmeasure := tendsto_measure_biInter_gt (μ := productGaussian ι)
    (s := fun t : ℝ => {x | ‖evalReal p x‖ ≤ t})
    (fun r _ => ((continuous_evalReal p).norm.measurable measurableSet_Iic).nullMeasurableSet)
    (fun _ _ _ hle x hx => hx.trans hle)
    ⟨1, zero_lt_one, measure_ne_top _ _⟩
  rw [hsets, gaussian_polynomial_zeroSet p hp] at hmeasure
  simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeasure

#print axioms continuous_evalReal
#print axioms univariate_evalReal_ae_ne_zero
#print axioms evalReal_ae_ne_zero_pi
#print axioms gaussian_polynomial_ae_ne_zero
#print axioms gaussian_polynomial_zeroSet
#print axioms fixed_gaussian_polynomial_smallBall_tendsto_zero

end

end ReflectedEntropy.GaussianPolynomialNull
