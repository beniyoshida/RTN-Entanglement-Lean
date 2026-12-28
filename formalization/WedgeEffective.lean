import WedgeTransfer

namespace ReflectedEntropy.WedgeTight
noncomputable section
open Matrix MeasureTheory Filter GaussianStein GaussianMoments
open NetworkPolynomial NetworkPolynomialParts NetworkPolynomialIntegrable PolynomialCutPurification
open PurificationFamilyApprox
open SchattenInequalities SingularValueMoments
open scoped Topology Matrix.L2OpNorm
set_option maxHeartbeats 1600000

variable {I V : Type*} [Fintype V] {J : I → V → Type*} [∀ i v, Fintype (J i v)]
    {P Q K : I → Type*}
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] [∀ i, DecidableEq (K i)]
    [∀ i, Nonempty (K i)]

theorem effective_lower
    (l : Filter I) (χ : I → ℝ)
    (t : (i : I) → (ScalarIndex (J i) → ℝ) → Matrix (P i × Q i) (K i) ℂ)
    (M : (i : I) → Matrix (P i × P i) (Q i × Q i) (Poly (J i)))
    (a : ℝ) (ha : 0 < a) (D : ℕ) (α s n KX : ℝ)
    (heval : ∀ i x, (M i).map (fun p => evalReal p x) = realignedPolynomial a D i (t i x))
    (hα : 0 < α) (hn : 1 < n) (hβ : s < α * (D + 1))
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hflat : Tendsto (fun i => (productGaussian (ScalarIndex (J i))).real {x |
      χ i ^ (-α) < ‖(t i x)ᴴ * t i x - 1‖}) l (𝓝 0))
    (hupperM : ∀ᶠ i in l, (∫ x : ScalarIndex (J i) → ℝ,
      singularMoment ((M i).map (fun p => evalReal p x)) (2 * n)
        ∂productGaussian (ScalarIndex (J i))) ≤ KX * χ i ^ (-(2 * n * s))) :
    LowerBound (fun i => productGaussian (ScalarIndex (J i))) l χ
      (fun i x => DensityEntropy.renyi (realignedPower a i (t i x)) n)
      (2*n*s/(n-1)) := by
  let μ := fun i => productGaussian (ScalarIndex (J i))
  have hpoly := polynomial_upper l χ M (2*n) s KX (by linarith) hχone hupperM
  simp only [heval] at hpoly
  have herror := realigned_schatten_error_power_tight μ l χ t a ha D α hα hχ
    (fun i => zero_lt_one.trans (hχone i)) hflat (2*n) (by linarith)
  have hnorm := PurificationEntropyAssembly.realignedPower_normalization_tendsto_probability
    μ l χ t a ha α hα hχ hflat (1/2) (by norm_num)
  exact transfer_entropy _ n _ hn hχone (transfer_upper hχone hβ hpoly herror) hnorm

#print axioms effective_lower
end
end ReflectedEntropy.WedgeTight

