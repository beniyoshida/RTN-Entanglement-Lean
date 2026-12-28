import MatrixEntropyAssembly
import ScalarApproximation
import MatrixCFCMeasurable

/-! # Analytic integration for the actual purification matrix

The exact CFC power is connected to its dimension-uniform Taylor
approximation, normalization, and actual normalized matrix entropy.
The polynomial norm exponent and cut-Gram tail remain explicit inputs;
this module does not assert their specialized graph estimates.
-/
namespace ReflectedEntropy.PurificationEntropyAssembly
noncomputable section
open Matrix MeasureTheory Filter ReflectedState SchattenInequalities SchattenTriangle
open PurificationFamilyApprox
open scoped Topology BigOperators Matrix.L2OpNorm ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B]

theorem frobeniusSq_smul (z : ℂ) (C : Matrix A B ℂ) :
    frobeniusSq (z • C) = Complex.normSq z * frobeniusSq C := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Finset.mul_sum]

section VaryingDimensions
variable {I : Type*} {P Q K : I → Type*}
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] [∀ i, DecidableEq (K i)]
    [∀ i, Nonempty (K i)]

omit [∀ i, DecidableEq (K i)] [∀ i, Nonempty (K i)] in
theorem frobeniusSq_realignedPower (a : ℝ) (i : I)
    (T : Matrix (P i × Q i) (K i) ℂ) :
    frobeniusSq (realignedPower a i T) =
      frobeniusSq (cfc (fun x : ℝ => x ^ a) (T * Tᴴ)) / Fintype.card (K i) := by
  rw [realignedPower, frobeniusSq_realign, frobeniusSq_smul]
  have hs : Complex.normSq (((Real.sqrt (Fintype.card (K i)))⁻¹ : ℂ)) =
      (Fintype.card (K i) : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [hs]
  ring

variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]

omit [∀ i, DecidableEq (K i)] [∀ i, Nonempty (K i)] in
theorem measurable_realignedPower (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (hT : ∀ i, Measurable (T i)) (a : ℝ) (ha : 0 ≤ a) (i : I) :
    Measurable (fun ω => realignedPower a i (T i ω)) := by
  have hgram : Measurable (fun ω => T i ω * (T i ω)ᴴ) :=
    (show Continuous (fun C : Matrix (P i × Q i) (K i) ℂ => C * Cᴴ) from
      continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable.comp (hT i)
  have hpow := MatrixCFCMeasurable.measurable_purification_power _ hgram
    (fun ω => (Matrix.posSemidef_self_mul_conjTranspose (T i ω)).isHermitian) a ha
  have hrealign : Continuous (Realignment.realign :
      Matrix (P i × Q i) (P i × Q i) ℂ → Matrix (P i × P i) (Q i × Q i) ℂ) :=
    continuous_matrix (fun r s => continuous_apply_apply (r.1, s.1) (r.2, s.2))
  have hscaled : Measurable (fun ω =>
      ((Real.sqrt (Fintype.card (K i)))⁻¹ : ℂ) •
        cfc (fun x : ℝ => x ^ a) (T i ω * (T i ω)ᴴ)) :=
    hpow.const_smul ((Real.sqrt (Fintype.card (K i)))⁻¹ : ℂ)
  exact hrealign.measurable.comp hscaled

/-- A polynomial norm exponent survives actual Taylor purification error. -/
theorem realignedPower_logarithmic_exponent
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ) (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (a : ℝ) (ha : 0 < a) (J : ℕ) (α F p ε : ℝ)
    (hα : 0 < α) (hp : 2 ≤ p) (hβ : F < α * (J + 1)) (hε : 0 < ε)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hflat : Tendsto (fun i => (ν i).real {ω |
      χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖}) l (𝓝 0))
    (hpolypos : ∀ᶠ i in l, ∀ᵐ ω ∂ν i, 0 < schatten (realignedPolynomial a J i (T i ω)) p)
    (hpoly : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real {ω |
      δ < |-Real.log (schatten (realignedPolynomial a J i (T i ω)) p) /
        Real.log (χ i) - F|}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real {ω |
      ε < |-Real.log (schatten (realignedPower a i (T i ω)) p) /
        Real.log (χ i) - F|}) l (𝓝 0) := by
  apply ScalarApproximation.power_approximation_logarithmic_exponent ν l χ
    (fun i ω => schatten (realignedPower a i (T i ω)) p)
    (fun i ω => schatten (realignedPolynomial a J i (T i ω)) p)
    (fun _ _ => schatten_nonneg _ _) (fun _ _ => schatten_nonneg _ _) hpolypos
    F (α * (J + 1)) ε hβ hε hχone hχ hpoly
  exact realigned_schatten_error_power_tight ν l χ T a ha J α hα hχ
    (fun i => (zero_lt_one.trans (hχone i))) hflat p hp

/-- The same operator-flat tail also discharges the actual normalization. -/
theorem realignedPower_normalization_tendsto_probability
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ) (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (a : ℝ) (ha : 0 < a) (α : ℝ) (hα : 0 < α)
    (hχ : Tendsto χ l atTop)
    (hflat : Tendsto (fun i => (ν i).real {ω |
      χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖}) l (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (ν i).real {ω |
      ε < |frobeniusSq (realignedPower a i (T i ω)) - 1|}) l (𝓝 0) := by
  simp_rw [frobeniusSq_realignedPower]
  apply normalization_tendsto_probability ν l T a ha _ ε hε
  intro δ hδ
  have hsmall : ∀ᶠ i in l, χ i ^ (-α) < δ :=
    ((tendsto_rpow_neg_atTop hα).comp hχ).eventually (eventually_lt_nhds hδ)
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ hflat
  filter_upwards [hsmall] with i hi
  exact measureReal_mono (fun ω hω => hi.trans hω)

/-- Final analytic probability assembly, with graph estimates explicitly
represented by the actual polynomial exponent and operator-flat tail. -/
theorem realignedPower_renyi_tendsto_probability
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ) (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (a : ℝ) (ha : 0 < a) (J : ℕ) (α F n ε : ℝ)
    (hα : 0 < α) (hn : 1 < n) (hβ : F < α * (J + 1)) (hε : 0 < ε)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hflat : Tendsto (fun i => (ν i).real {ω |
      χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖}) l (𝓝 0))
    (hpolypos : ∀ᶠ i in l, ∀ᵐ ω ∂ν i,
      0 < schatten (realignedPolynomial a J i (T i ω)) (2 * n))
    (hpoly : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real {ω |
      δ < |-Real.log (schatten (realignedPolynomial a J i (T i ω)) (2 * n)) /
        Real.log (χ i) - F|}) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real {ω |
      ε < |DensityEntropy.renyi (realignedPower a i (T i ω)) n / Real.log (χ i) -
        (2 * n) * F / (n - 1)|}) l (𝓝 0) := by
  exact MatrixEntropyAssembly.renyi_tendsto_probability ν l
    (fun i ω => realignedPower a i (T i ω)) χ n F hn hχone hχ
    (fun δ hδ => realignedPower_logarithmic_exponent ν l χ T a ha J α F (2 * n)
      δ hα (by linarith) hβ hδ hχone hχ hflat hpolypos hpoly)
    (realignedPower_normalization_tendsto_probability ν l χ T a ha α hα hχ hflat) ε hε

/-- Mean absolute error uses the actual entropy bound; no supplied
uniform-integrability or measurable spectral-basis hypothesis remains. -/
theorem realignedPower_renyi_tendsto_mean_absolute_error
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ) (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (hT : ∀ i, Measurable (T i))
    (a : ℝ) (ha : 0 < a) (J : ℕ) (α F n c : ℝ)
    (hα : 0 < α) (hn : 1 < n) (hβ : F < α * (J + 1)) (hc : 0 ≤ c)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hdim : ∀ i, (Fintype.card (P i × P i) : ℝ) ≤ χ i ^ c)
    (hflat : Tendsto (fun i => (ν i).real {ω |
      χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖}) l (𝓝 0))
    (hpolypos : ∀ᶠ i in l, ∀ᵐ ω ∂ν i,
      0 < schatten (realignedPolynomial a J i (T i ω)) (2 * n))
    (hpoly : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real {ω |
      δ < |-Real.log (schatten (realignedPolynomial a J i (T i ω)) (2 * n)) /
        Real.log (χ i) - F|}) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω,
      |DensityEntropy.renyi (realignedPower a i (T i ω)) n / Real.log (χ i) -
        (2 * n) * F / (n - 1)| ∂ν i) l (𝓝 0) := by
  exact PhysicalMatrixEntropy.matrix_renyi_probability_to_mean ν l
    (fun i ω => realignedPower a i (T i ω)) (measurable_realignedPower T hT a ha.le) χ hχone
    n ((2 * n) * F / (n - 1)) c hn hc hdim
    (realignedPower_renyi_tendsto_probability ν l χ T a ha J α F n · hα hn hβ ·
      hχone hχ hflat hpolypos hpoly)

end VaryingDimensions
#print axioms frobeniusSq_smul
#print axioms frobeniusSq_realignedPower
#print axioms measurable_realignedPower
#print axioms realignedPower_logarithmic_exponent
#print axioms realignedPower_normalization_tendsto_probability
#print axioms realignedPower_renyi_tendsto_probability
#print axioms realignedPower_renyi_tendsto_mean_absolute_error
end
end ReflectedEntropy.PurificationEntropyAssembly
