import NetworkEntropyLimit
import PhysicalTaylorPrimary

/-! # End-to-end ordinary-network reflected entropy for real n > 1

The conclusions concern the exact normalized physical state and the actual
independently defined Haar tensors. All moments, scalar anti-concentration,
cut-factor flatness, approximation and normalization are proved dependencies.
-/
namespace ReflectedEntropy.OrdinaryNetworkEntropy
noncomputable section
open Matrix MeasureTheory Filter TensorContractions TensorNetworkWick NetworkReplicaGraph
  GaussianMoments NetworkPolynomial NetworkReplicaPhysicalCorrelation NetworkReplicaTaylorCorrelation
  NetworkReplicaDualEnsemble NetworkComponentGeometry NetworkFiniteOptimization NetworkReplicaDimensions
  GraphBoundarySewing NetworkHaarEntropy NetworkEntropyLimit PhysicalTaylorPrimary
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E I : Type*} [Fintype V] [Fintype E]

theorem entropy_limit_of_geometry
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (chosen base : V → Bool) (a : (V → Bool) → ℝ)
    (m n : ℝ) (hm : 0 < m) (hn : 1 < n)
    (hgeo : DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C)
      (internalBoundary A B) chosen base a n)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    [∀ i v, Nonempty (LocalIndex ends (d i) v)] :
    ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      (replicaCost n (Triway.cutCost ends w chosen - Triway.cutCost ends w base) (a chosen) / (n - 1)) ∧
    ProbabilityAndMeanLimit (fun i => GaussianHaarTensor.tensorHaar
      (fun v : Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      (replicaCost n (Triway.cutCost ends w chosen - Triway.cutCost ends w base) (a chosen) / (n - 1)) := by
  apply physical_limits_of_primary ends w A B C hAB hABC chosen base a m n hm hn hgeo l χ hχone hχ d hd
  intro D
  let p := PurificationTaylor.scalarPolynomial (m / 2) D
  refine ⟨primaryMomentConstant p n (Fintype.card V)
    (MixedBlockConditional.bulkSet (UnequalReplicaEnsemble.bulkMask A B C) (regionSet base)).card,
      Filter.Eventually.of_forall (fun i => ?_)⟩
  exact scalarTaylor_primary_upper m D ends (d i) w A B C hAB hABC hA hB hC
    chosen base a n hgeo (χ i) (hχone i).le (hd i)

/-- The finite attained lower envelope, with no chosen minimizing region or
internal cut supplied as a theorem assumption. -/
def entropyCoefficient (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (base : V → Bool) (n : ℝ) : ℝ :=
  replicaCost n
    (Triway.cutCost ends w (minimizingRegion ends w A B C base n) - Triway.cutCost ends w base)
    (internalMinimum ends w A B (minimizingRegion ends w A B C base n)) / (n - 1)

/-- Fixed m > 0 and every real n > 1: convergence in probability and mean
absolute error for the physical Gaussian and independent canonical Haar
networks. The hypotheses are only actual finite graph and bond geometry. -/
theorem ordinary_network_entropy_limit
    (ends : E → V × V) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (base : V → Bool) (m n : ℝ) (hm : 0 < m) (hn : 1 < n)
    (hw : ∀ e, 0 < w e)
    (hb : FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) base)
    (hmin : ∀ U, FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) U →
      Triway.cutCost ends w base ≤ Triway.cutCost ends w U)
    (hunique : ∀ U, FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C) U →
      Triway.cutCost ends w U = Triway.cutCost ends w base → U = base)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e) :
    letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
      fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
    ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (d i)))) l χ
      (fun i => gaussianEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      (entropyCoefficient ends w A B C base n) ∧
    ProbabilityAndMeanLimit (fun i => GaussianHaarTensor.tensorHaar
      (fun v : Bulk (bulk (outerBoundary A B C)) => LocalIndex ends (d i) v.val)) l χ
      (fun i => haarEntropy ends (d i) (bulk (outerBoundary A B C))
        (terminalRegion (bulk (outerBoundary A B C)) A B) m n)
      (entropyCoefficient ends w A B C base n) := by
  letI : ∀ i v, Nonempty (LocalIndex ends (d i) v) :=
    fun i v => localIndex_nonempty_of_flat ends (d i) w (χ i) (zero_lt_one.trans (hχone i)) (hd i) v
  exact entropy_limit_of_geometry ends w A B C hAB hABC hA hB hC
    (minimizingRegion ends w A B C base n) base (internalMinimum ends w A B) m n hm hn
    (minimizingRegion_geometry ends w A B C base n hn hw hb hmin hunique) l χ hχone hχ d hd

#print axioms entropy_limit_of_geometry
#print axioms ordinary_network_entropy_limit
end
end ReflectedEntropy.OrdinaryNetworkEntropy
