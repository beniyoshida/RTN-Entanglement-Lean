import PurityEntropyAssembly
import AlmostSureEntropyTransfer
import CenteredNetworkEndpointComparison

/-! # The von Neumann endpoint from a genuine centered comparison

An actual fourth moment and rank bound supply the comparison entropy.
Relative Frobenius approximation transfers that entropy to the purification;
measurability and the finite boundary dimension supply the mean limit.
-/
namespace ReflectedEntropy.VonNeumannComparisonAssembly
noncomputable section
open Matrix MeasureTheory Filter ReflectedState DensityEntropy VonNeumannMatrix
  SchattenInequalities EntropyContinuity
  VonNeumannEntropyAssembly PurityEntropyAssembly AlmostSureEntropyTransfer
  CenteredNetworkEndpointComparison PurificationFamilyApprox SingularValueMoments
open scoped Topology Matrix.L2OpNorm
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (M i)] [∀ i, Fintype (N i)] [∀ i, DecidableEq (M i)]
    [∀ i, Nonempty (M i)]

/-- A normalized comparison with the actual purity/rank sandwich transfers
its leading von Neumann entropy to a relatively close actual matrix family. -/
theorem limits_of_fourth_moment_comparison
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (C D : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (d K c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hrank : ∀ i x, ((D i x).rank : ℝ) ≤ χ i ^ d)
    (hint : ∀ i, Integrable (fun x => singularMoment (D i x) 4) (μ i))
    (hmoment : ∀ᶠ i in l, (∫ x, singularMoment (D i x) 4 ∂μ i) ≤ K * χ i ^ (-d))
    (hnorm : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusSq (D i x) - 1|}) l (𝓝 0))
    (hmeas : ∀ i, Measurable (C i))
    (hC : ∀ i, ∀ᵐ x ∂μ i, C i x ≠ 0) (hD : ∀ i, ∀ᵐ x ∂μ i, D i x ≠ 0)
    (hdim : ∀ i, (Fintype.card (M i) : ℝ) ≤ χ i ^ c)
    (hrelative : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real
      {x | ε < frobeniusNorm (C i x - D i x) / frobeniusNorm (D i x)}) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|}) l (𝓝 0)) ∧
    Tendsto (fun i => ∫ x,
      |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d| ∂μ i) l (𝓝 0) := by
  classical
  have hprobD := vonNeumann_probability_of_fourth_moment μ l χ hχone hχ D
    d K hd hrank hint hmoment hnorm
  have hdiff (ε : ℝ) (hε : 0 < ε) := marginal_entropy_probability_zero μ l C D χ c ε
    hc hε hC hD hχ hdim hrelative
  simp only [vonNeumannEntropy_marginal] at hdiff
  have hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|}) l (𝓝 0) := by
    intro ε hε
    have hbound (i : I) : (μ i).real {x |
        ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|} ≤
        (μ i).real {x | ε / 2 <
          |(DensityEntropy.vonNeumann (C i x) - DensityEntropy.vonNeumann (D i x)) / Real.log (χ i)|} +
        (μ i).real {x | ε / 2 < |DensityEntropy.vonNeumann (D i x) / Real.log (χ i) - d|} := by
      refine (measureReal_mono (show {x |
        ε < |DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d|} ⊆
          {x | ε / 2 <
            |(DensityEntropy.vonNeumann (C i x) - DensityEntropy.vonNeumann (D i x)) / Real.log (χ i)|} ∪
          {x | ε / 2 < |DensityEntropy.vonNeumann (D i x) / Real.log (χ i) - d|} from ?_)).trans
            (measureReal_union_le _ _)
      intro x hx
      by_contra hn
      have h₁ : |(DensityEntropy.vonNeumann (C i x) - DensityEntropy.vonNeumann (D i x)) /
          Real.log (χ i)| ≤ ε / 2 := by
        exact le_of_not_gt (fun h => hn (Or.inl h))
      have h₂ : |DensityEntropy.vonNeumann (D i x) / Real.log (χ i) - d| ≤ ε / 2 := by
        exact le_of_not_gt (fun h => hn (Or.inr h))
      have H := abs_add
        ((DensityEntropy.vonNeumann (C i x) - DensityEntropy.vonNeumann (D i x)) / Real.log (χ i))
        (DensityEntropy.vonNeumann (D i x) / Real.log (χ i) - d)
      have he : (DensityEntropy.vonNeumann (C i x) - DensityEntropy.vonNeumann (D i x)) /
          Real.log (χ i) + (DensityEntropy.vonNeumann (D i x) / Real.log (χ i) - d) =
          DensityEntropy.vonNeumann (C i x) / Real.log (χ i) - d := by ring
      rw [he] at H
      change ε < _ at hx
      linarith
    apply squeeze_zero (fun _ => measureReal_nonneg) hbound
    simpa only [add_zero] using (hdiff (ε / 2) (half_pos hε)).add
      (hprobD (ε / 2) (half_pos hε))
  exact ⟨hprob, vonNeumann_probability_to_mean μ l χ hχone C hmeas d c hc hdim hprob⟩

#print axioms limits_of_fourth_moment_comparison
end
end ReflectedEntropy.VonNeumannComparisonAssembly
