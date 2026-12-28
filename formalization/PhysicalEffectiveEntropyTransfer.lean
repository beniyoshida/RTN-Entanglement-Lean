import ReflectedEntropyNormalization

/-! # Effective-cut entropy limits imply the exact boundary-state limits -/
namespace ReflectedEntropy.PhysicalEffectiveEntropyTransfer
noncomputable section
open Matrix MeasureTheory Filter ReflectedState TensorScaling PurificationFamilyApprox
open scoped Topology
variable {I : Type*} {Ω A B C K : I → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    [∀ i, Nonempty (C i)] [∀ i, Nonempty (K i)]

theorem physical_limits_of_effective
    (μ : (i : I) → Measure (Ω i)) (l : Filter I) (χ : I → ℝ)
    (M : (i : I) → Ω i → Matrix (A i × B i) (C i) ℂ)
    (T : (i : I) → Ω i → Matrix (A i × B i) (K i) ℂ)
    (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hGram : ∀ i x, M i x * (M i x)ᴴ = r i • (T i x * (T i x)ᴴ))
    (m n L : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hlimit :
      (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x | ε <
        |DensityEntropy.renyi (realignedPower (m / 2) i (T i x)) n /
          Real.log (χ i) - L|}) l (𝓝 0)) ∧
      Tendsto (fun i => ∫ x,
        |DensityEntropy.renyi (realignedPower (m / 2) i (T i x)) n /
          Real.log (χ i) - L| ∂μ i) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x | ε <
      |HaarReflectedEntropy.reflectedEntropy m n
        (normalizedBoundaryDensity (fun p : (A i × B i) × C i => M i x p.1 p.2)) /
          Real.log (χ i) - L|}) l (𝓝 0)) ∧
    Tendsto (fun i => ∫ x,
      |HaarReflectedEntropy.reflectedEntropy m n
        (normalizedBoundaryDensity (fun p : (A i × B i) × C i => M i x p.1 p.2)) /
          Real.log (χ i) - L| ∂μ i) l (𝓝 0) := by
  have heq (i : I) (x : Ω i) :
      HaarReflectedEntropy.reflectedEntropy m n
        (normalizedBoundaryDensity (fun p : (A i × B i) × C i => M i x p.1 p.2)) =
      DensityEntropy.renyi (realignedPower (m / 2) i (T i x)) n :=
    ReflectedEntropyNormalization.physical_reflectedEntropy_eq_of_gram_smul
      (M i x) (T i x) (r i) (hr i) (hGram i x) m n hm hn
  constructor
  · intro ε hε
    simpa only [heq] using hlimit.1 ε hε
  · simpa only [heq] using hlimit.2

#print axioms physical_limits_of_effective
end
end ReflectedEntropy.PhysicalEffectiveEntropyTransfer
