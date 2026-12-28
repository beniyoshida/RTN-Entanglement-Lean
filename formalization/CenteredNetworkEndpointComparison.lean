import CenteredNetworkComparisonNormalization

/-! # Genuine endpoint comparison normalization and relative distance

Operator flatness supplies the actual CFC-to-linear approximation. The
actual cut-gap centering estimate supplies the linear-to-centered
approximation. Their combination proves centered normalization and relative
Frobenius convergence, with no assumed desired comparison error.
-/
namespace ReflectedEntropy.CenteredNetworkEndpointComparison
noncomputable section
open MeasureTheory Matrix Filter ReflectedState SchattenInequalities
  PurificationFamilyApprox PurificationEntropyAssembly PurificationLinearComparison
  FrobeniusComparisonProbability CenteredNetworkComparisonNormalization
  GaussianStein GaussianMoments NetworkPolynomial TensorContractions TensorNetworkWick
  NetworkReplicaGraph ThreeBoundarySewing NetworkReplicaDualEnsemble
  NetworkReplicaDualLimit NetworkBoundaryReindex NetworkReplicaDimensions
open scoped Topology Matrix.L2OpNorm ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

theorem difference_chain_probability_zero
    {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (l : Filter I) (C L D : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (hCL : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (C i x - L i x)}) l (𝓝 0))
    (hLD : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (L i x - D i x)}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (C i x - D i x)}) l (𝓝 0) := by
  intro ε hε
  have hbound : ∀ i, (μ i).real {x | ε < frobeniusNorm (C i x - D i x)} ≤
      (μ i).real {x | ε / 2 < frobeniusNorm (C i x - L i x)} +
      (μ i).real {x | ε / 2 < frobeniusNorm (L i x - D i x)} := by
    intro i
    refine (measureReal_mono (show {x | ε < frobeniusNorm (C i x - D i x)} ⊆
      {x | ε / 2 < frobeniusNorm (C i x - L i x)} ∪
      {x | ε / 2 < frobeniusNorm (L i x - D i x)} from ?_)).trans (measureReal_union_le _ _)
    intro x hx
    change ε < frobeniusNorm (C i x - D i x) at hx
    by_cases h₁ : ε / 2 < frobeniusNorm (C i x - L i x)
    · exact Or.inl h₁
    by_cases h₂ : ε / 2 < frobeniusNorm (L i x - D i x)
    · exact Or.inr h₂
    have H := frobeniusNorm_add_le (C i x - L i x) (L i x - D i x)
    rw [show C i x - L i x + (L i x - D i x) = C i x - D i x by abel] at H
    exact False.elim (by linarith [le_of_not_gt h₁, le_of_not_gt h₂])
  apply squeeze_zero (fun _ => measureReal_nonneg) hbound
  simpa only [add_zero] using (hCL (ε / 2) (half_pos hε)).add (hLD (ε / 2) (half_pos hε))

section AbstractCut
variable {I : Type*} {Ω P Q K : I → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] [∀ i, DecidableEq (K i)] [∀ i, Nonempty (K i)]

theorem cut_comparison_normalization_and_relative
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop) (hχone : ∀ i, 1 < χ i)
    (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (D : (i : I) → Ω i → Matrix (P i × P i) (Q i × Q i) ℂ)
    (a α : ℝ) (ha : 0 < a) (hα : 0 < α)
    (hflat : Tendsto (fun i => (μ i).real {x | χ i ^ (-α) < ‖(T i x)ᴴ * T i x - 1‖}) l (𝓝 0))
    (hlinear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (realignedPower (P := P) (Q := Q) (K := K) 1 i (T i x) - D i x)}) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < |frobeniusSq (D i x) - 1|}) l (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i).real {x |
      ε < frobeniusNorm (realignedPower (P := P) (Q := Q) (K := K) a i (T i x) - D i x) /
        frobeniusNorm (D i x)}) l (𝓝 0)) := by
  have hnorm := realignedPower_normalization_tendsto_probability (P := P) (Q := Q) (K := K)
    μ l χ T 1 (by norm_num) α hα hχ hflat
  have hDn := comparison_norm_normalization_probability μ l
    (fun i x => realignedPower (P := P) (Q := Q) (K := K) 1 i (T i x)) D hnorm hlinear
  refine ⟨comparison_square_normalization_probability μ l
    (fun i x => realignedPower (P := P) (Q := Q) (K := K) 1 i (T i x)) D hnorm hlinear, ?_⟩
  apply relative_error_probability μ l
    (fun i x => realignedPower (P := P) (Q := Q) (K := K) a i (T i x)) D hDn
  exact difference_chain_probability_zero μ l
    (fun i x => realignedPower (P := P) (Q := Q) (K := K) a i (T i x))
    (fun i x => realignedPower (P := P) (Q := Q) (K := K) 1 i (T i x)) D
    (linear_difference_probability_zero (P := P) (Q := Q) (K := K) μ l χ hχ hχone T a α ha hα hflat) hlinear
end AbstractCut

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Actual graph comparison normalization and relative approximation.
The centering error is proved from the graph gap, not an input. -/
theorem actual_comparison_normalization_and_relative
    (ends : E → V × V) (w : E → ℝ) (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region) (hretain : retainRegion region = retain boundary)
    (g : ℝ) (hg : 0 < g)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U)
    {I : Type*} {K : I → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop) (hχone : ∀ i, 1 < χ i)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hcard : ∀ i, (Fintype.card (K i) : ℝ) = χ i ^ Triway.cutCost ends w base)
    (T : (i : I) → (ScalarIndex (LocalIndex ends (d i)) → ℝ) →
      Matrix (AIndex region (fun v => LocalIndex ends (d i) v.val) ×
        BIndex region (fun v => LocalIndex ends (d i) v.val)) (K i) ℂ)
    (hGram : ∀ i y, T i y * (T i y)ᴴ = ((χ i ^ Triway.cutCost ends w base : ℝ) : ℂ) •
      NetworkReplicaPhysicalCorrelation.normalizedRaw ends (d i) (bulk boundary) region (unflattenTensor y))
    (a α : ℝ) (ha : 0 < a) (hα : 0 < α)
    (hflat : Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {y |
      χ i ^ (-α) < ‖(T i y)ᴴ * T i y - 1‖}) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {y |
      ε < |frobeniusSq (scaledCoefficient (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) base region (unflattenTensor y)) - 1|}) l (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => (productGaussian (ScalarIndex (LocalIndex ends (d i)))).real {y |
      ε < frobeniusNorm
        (realignedPower (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val))
          (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) a i (T i y) -
          scaledCoefficient (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) base region (unflattenTensor y)) /
        frobeniusNorm (scaledCoefficient (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) base region (unflattenTensor y))}) l (𝓝 0)) := by
  letI : ∀ i, Nonempty (K i) := fun i => cutSpace_nonempty_of_flat (χ i) (Triway.cutCost ends w base)
    (zero_lt_one.trans (hχone i)) (hcard i)
  apply cut_comparison_normalization_and_relative
    (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val))
    (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K)
    (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ hχ hχone T
    (fun i y => scaledCoefficient (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) base region (unflattenTensor y))
    a α ha hα hflat
  have Hlinear (i : I) (y : ScalarIndex (LocalIndex ends (d i)) → ℝ) :
      realignedPower (P := fun i => AIndex region (fun v => LocalIndex ends (d i) v.val))
        (Q := fun i => BIndex region (fun v => LocalIndex ends (d i) v.val)) (K := K) 1 i (T i y) =
      scaledRaw (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region (unflattenTensor y) :=
    linearPurification_eq_scaledRaw (χ i) (Triway.cutCost ends w base) (zero_lt_one.trans (hχone i))
      (hcard i) ends (d i) (bulk boundary) region (unflattenTensor y) (T i y) (hGram i y)
  simp_rw [Hlinear]
  exact scaledRaw_comparison_probability_zero ends boundary base hb region hretain w g hg hgap
    l χ hχ (fun i => (hχone i).le) d hd

#print axioms difference_chain_probability_zero
#print axioms cut_comparison_normalization_and_relative
#print axioms actual_comparison_normalization_and_relative
end
end ReflectedEntropy.CenteredNetworkEndpointComparison
