import GaussianPurificationEntropy

/-! # Effective cut factors with a separately identified polynomial approximation

The effective factor may contain a matrix square root. Only the Taylor
approximation and the dual witness need to be Gaussian polynomials. Their
actual evaluation identity connects polynomial anti-concentration to the
measurable effective factor and its genuine right-Gram tail.
-/
namespace ReflectedEntropy.GaussianEffectivePurificationEntropy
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

theorem actual_entropy_probability_and_mean
    (l : Filter I) (χ : I → ℝ)
    (t : (i : I) → (ScalarIndex (J i) → ℝ) → Matrix (P i × Q i) (K i) ℂ)
    (ht : ∀ i, Measurable (t i))
    (M N : (i : I) → Matrix (P i × P i) (Q i × Q i) (Poly (J i)))
    (d e : ℕ) (hM : ∀ i r s, (M i r s).totalDegree ≤ d)
    (hN : ∀ i r s, (N i r s).totalDegree ≤ e)
    (a : ℝ) (ha : 0 < a) (D : ℕ) (α γ η n q c KX KZ dimPower : ℝ)
    (heval : ∀ i x, (M i).map (fun p => evalReal p x) = realignedPolynomial a D i (t i x))
    (hα : 0 < α) (hn : 1 < n) (hq : 1 < q) (hpq : (2 * n).HolderConjugate q)
    (hβ : γ + η < α * (D + 1)) (hc : 0 < c) (hdimPower : 0 ≤ dimPower)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hdim : ∀ i, (Fintype.card (P i × P i) : ℝ) ≤ χ i ^ dimPower)
    (hflat : Tendsto (fun i => (productGaussian (ScalarIndex (J i))).real {x |
      χ i ^ (-α) < ‖(t i x)ᴴ * t i x - 1‖}) l (𝓝 0))
    (hupperM : ∀ᶠ i in l, (∫ x : ScalarIndex (J i) → ℝ,
      singularMoment ((M i).map (fun p => evalReal p x)) (2 * n)
        ∂productGaussian (ScalarIndex (J i))) ≤ KX * χ i ^ (-(2 * n) * (γ + η)))
    (hupperN : ∀ᶠ i in l, (∫ x : ScalarIndex (J i) → ℝ,
      singularMoment ((N i).map (fun p => evalReal p x)) q
        ∂productGaussian (ScalarIndex (J i))) ≤ KZ * χ i ^ (q * η))
    (hmean : ∀ᶠ i in l, c * χ i ^ (-γ) ≤ |∫ x : ScalarIndex (J i) → ℝ,
      (Matrix.trace (((M i).map (fun p => evalReal p x)) *
        ((N i).map (fun p => evalReal p x)).conjTranspose)).re
          ∂productGaussian (ScalarIndex (J i))|) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (productGaussian (ScalarIndex (J i))).real {x |
      ε < |DensityEntropy.renyi (realignedPower a i (t i x)) n /
        Real.log (χ i) - (2 * n) * (γ + η) / (n - 1)|}) l (𝓝 0)) ∧
    Tendsto (fun i => ∫ x : ScalarIndex (J i) → ℝ,
      |DensityEntropy.renyi (realignedPower a i (t i x)) n /
        Real.log (χ i) - (2 * n) * (γ + η) / (n - 1)|
          ∂productGaussian (ScalarIndex (J i))) l (𝓝 0) := by
  have hpoly (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i => (productGaussian (ScalarIndex (J i))).real {x |
        ε < |-Real.log (SchattenInequalities.schatten (realignedPolynomial a D i (t i x)) (2 * n)) /
          Real.log (χ i) - (γ + η)|}) l (𝓝 0) := by
    have H := NetworkPolynomialExponent.schatten_logarithmic_exponent l χ M N
      d e hM hN (2 * n) q γ η ε c KX KZ (by linarith) hq hpq
      hε hc hχone hχ hupperM hupperN hmean
    simpa only [heval] using H
  have hpos : ∀ᶠ i in l, ∀ᵐ x ∂productGaussian (ScalarIndex (J i)),
      0 < SchattenInequalities.schatten (realignedPolynomial a D i (t i x)) (2 * n) := by
    filter_upwards [hmean] with i hi
    have hm : (∫ x : ScalarIndex (J i) → ℝ,
        (Matrix.trace (((M i).map (fun p => evalReal p x)) *
          ((N i).map (fun p => evalReal p x)).conjTranspose)).re
            ∂productGaussian (ScalarIndex (J i))) ≠ 0 := by
      apply abs_pos.mp
      exact (mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans (hχone i)) _)).trans_le hi
    have H := NetworkPolynomialExponent.pairing_mean_ne_zero_schatten_ae_pos
      (I := I) (V := V) (J := J) (A := fun i => P i × P i) (B := fun i => Q i × Q i)
      i (M i) (N i) (2 * n) hm
    filter_upwards [H] with x hx
    rwa [heval] at hx
  constructor
  · intro ε hε
    exact PurificationEntropyAssembly.realignedPower_renyi_tendsto_probability
      (fun i => productGaussian (ScalarIndex (J i))) l χ t a ha D α (γ + η) n ε
      hα hn hβ hε hχone hχ hflat hpos hpoly
  · exact PurificationEntropyAssembly.realignedPower_renyi_tendsto_mean_absolute_error
      (fun i => productGaussian (ScalarIndex (J i))) l χ t
      ht
      a ha D α (γ + η) n dimPower hα hn hβ hdimPower hχone hχ hdim hflat hpos hpoly

#print axioms actual_entropy_probability_and_mean
end
end ReflectedEntropy.GaussianEffectivePurificationEntropy
