import NetworkPolynomialExponent
import GaussianEffectivePurificationEntropy

/-! # Fixed-confidence estimates, before division by log χ -/
namespace ReflectedEntropy.WedgeTight
noncomputable section
open MeasureTheory Filter Matrix MvPolynomial
open NetworkPolynomialParts NetworkPolynomial NetworkPolynomialRectangular
open NetworkPolynomialIntegrable GaussianStein GaussianMoments GaussianPolynomialMeanSmallBall
open SchattenInequalities SchattenTriangle SingularValueMoments
open scoped Topology
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
def BoundedError (μ : (i : I) → Measure (Ω i)) (l : Filter I) (χ : I → ℝ)
    (f : ∀ i, Ω i → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ i in l, (μ i).real {x | C < |f i x - L * Real.log (χ i)|} ≤ ε

def LowerBound (μ : (i : I) → Measure (Ω i)) (l : Filter I) (χ : I → ℝ)
    (f : ∀ i, Ω i → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ i in l, (μ i).real {x | f i x < L * Real.log (χ i) - C} ≤ ε

theorem threshold (K p ε : ℝ) (hp : 0 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ K ≤ ε * C ^ p := by
  obtain ⟨C,hC,H⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (K/ε)))).exists
  exact ⟨C,hC,by rw [mul_comm]; exact (div_le_iff₀ hε).mp H⟩

theorem markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (χ p s K ε C : ℝ) (hχ : 0 < χ) (hp : 0 < p) (hC : 0 < C)
    (hc : K ≤ ε * C ^ p) (hx : ∀ x, 0 ≤ X x) (hint : Integrable (fun x => X x ^ p) μ)
    (hupper : (∫ x, X x ^ p ∂μ) ≤ K * χ ^ (p * s)) :
    μ.real {x | C * χ ^ s < X x} ≤ ε := by
  have ht := mul_pos hC (Real.rpow_pos_of_pos hχ s)
  apply le_trans (PolynomialExponent.measure_gt_le_real_moment_div μ X p _ hp hx hint ht)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ht p)).mpr
  rw [Real.mul_rpow hC.le (Real.rpow_pos_of_pos hχ s).le,
      ← Real.rpow_mul hχ.le, mul_comm s p, ← mul_assoc]
  exact hupper.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hχ.le _))

variable {V : Type*} [Fintype V] {J : I → V → Type*} [∀ i v, Fintype (J i v)]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]

theorem polynomial_upper (l : Filter I) (χ : I → ℝ)
    (M : (i : I) → Matrix (A i) (B i) (Poly (J i)))
    (p s KX : ℝ) (hp : 1 < p)
    (hχone : ∀ i, 1 < χ i)
    (hupperM : ∀ᶠ i in l, (∫ x : ScalarIndex (J i) → ℝ,
      singularMoment ((M i).map (fun r => evalReal r x)) p ∂productGaussian (ScalarIndex (J i))) ≤
        KX * χ i ^ (-(p*s))) :
    RandomApproximation.PowerTight (fun i => productGaussian (ScalarIndex (J i))) l χ
      (fun i x => schatten ((M i).map (fun r => evalReal r x)) p) s := by
  intro ε hε
  obtain ⟨C,hC,hcx⟩ := threshold KX p _ (by linarith) hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hupperM] with i hi
  exact markov _ _ (χ i) p (-s) KX _ C (zero_lt_one.trans (hχone i)) (by linarith) hC hcx
    (fun x => schatten_nonneg _ _) (schatten_rpow_integrable (M i) p p hp (by linarith))
    (by simpa only [schatten_pow _ p (by linarith : 0<p),mul_neg] using hi)

#print axioms threshold
#print axioms markov
#print axioms polynomial_upper
end
end ReflectedEntropy.WedgeTight
