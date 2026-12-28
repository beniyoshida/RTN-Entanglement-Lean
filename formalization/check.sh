#!/usr/bin/env bash
set -euo pipefail

# Check project modules against the matching local mathlib cache. For a fresh
# installation, the root lakefile provides the normal pinned dependency instead.
formalization_dir=$(cd "$(dirname "$0")" && pwd)
bundled_toolchain="$formalization_dir/.lake/lean-4.19.0-darwin_aarch64/bin"
bundled_mathlib="$formalization_dir/.lake/mathlib4-4.19.0"
cd "$formalization_dir"
if [[ -n "${REFLECTED_ENTROPY_TOOLCHAIN_BIN:-}" ]]; then
  formalization_toolchain_bin=$REFLECTED_ENTROPY_TOOLCHAIN_BIN
elif [[ -x "$bundled_toolchain/lean" ]]; then
  formalization_toolchain_bin=$bundled_toolchain
else
  formalization_toolchain_bin="$(lean --print-prefix)/bin"
fi
if [[ -n "${REFLECTED_ENTROPY_MATHLIB_DIR:-}" ]]; then
  formalization_mathlib_dir=$REFLECTED_ENTROPY_MATHLIB_DIR
elif [[ -d "$bundled_mathlib/.lake/build/lib/lean/Mathlib" ]]; then
  formalization_mathlib_dir=$bundled_mathlib
else
  formalization_mathlib_dir=$formalization_dir
fi
formalization_lib="$formalization_dir/.lake/build/lib/lean"
formalization_log="$formalization_dir/verification.txt"

test -x "$formalization_toolchain_bin/lean"
test -x "$formalization_toolchain_bin/lake"
if [[ "$formalization_mathlib_dir" = "$formalization_dir" ]]; then
  test -d "$formalization_dir/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib"
else
  test -d "$formalization_mathlib_dir/.lake/build/lib/lean/Mathlib"
fi
mkdir -p "$formalization_lib/triway"
export PATH="$formalization_toolchain_bin:$PATH"
cd "$formalization_mathlib_dir"
formalization_mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$formalization_lib:$formalization_mathlib_path"
lean --version | tee "$formalization_log"

if (( $# > 0 )); then
  formalization_modules=("$@")
else
  formalization_modules=(
    ApproximationTransfer
    CenteredWick
    Coarea
    CorrectedCutoff
    FiniteCutGap
    FinitePowerAsymptotics
    FiniteRealReplica
    GaussianDifferenceCube
    GaussianMoments
    Lemma32Counterexample
    MomentTail
    NetworkRankFactorization
    PartitionContraction
    PermutationLength
    PurificationTaylor
    RealIndexEnvelope
    Realignment
    ReplicaLimit
    SpectralComparison
    TensorScaling
    triway/Triway
    BoundaryPermutations
    ComplexReplicaBranch
    CutGapCoarea
    FiniteComponentTailLimit
    GaussianDifferenceCubeFin
    GaussianRotation
    GaussianSmallBall
    GaussianStein
    NetworkReplicaPairing
    NormalizedReplica
    PolynomialDifference
    PolynomialExponent
    RealIndexDual
    RealMomentInterpolation
    RegionRestriction
    ReplicaEnvelope
    SetoidPullback
    ComplexGaussianMoments
    GaussianAffineSmallBall
    GaussianHermite
    GaussianPolynomialNull
    GaussianPolynomialSublevel
    GaussianQuadraticSmallBall
    NetworkPolynomialParts
    PermutationCoarea
    PolynomialGaussianDifference
    RankMomentBound
    RealReplicaLimit
    ReflectedState
    ScalarWitnessExponent
    ComplexGaussianWick
    DensityEntropy
    GaussianDifferenceBlocks
    GaussianHermiteTensor
    GaussianOrthogonal
    HermitianMomentTail
    PhysicalNormalization
    ScalarWitnessQualitative
    SingletonMetric
    SingularValueMoments
    WeightedTriway
    AnchoredDualLift
    EntropyContinuity
    GaussianDifferenceNorm
    GaussianHaarRadial
    GaussianPSD
    GaussianPolynomialCube
    GaussianPolynomialVariance
    M2UpperBound
    MatrixSpectralBounds
    PermutationPartition
    RandomApproximation
    SchattenInequalities
    TensorNetworkWick
    ActiveAnchoring
    FrobeniusComparisonProbability
    GaussianHaarDensity
    GaussianMultilinearSmallBall
    GaussianPolynomialInduction
    GramTraceDistance
    NetworkReplicaMatrix
    PathFlowBound
    ScalarApproximation
    SchattenBasis
    TensorContractions
    CenteredNetworkWick
    DualDiagramAsymptotics
    FlowExistence
    GaussianHaarComplex
    GaussianMultilinearFin
    GaussianPolynomialMeanSmallBall
    NetworkPolynomial
    NetworkReplicaGraph
    SchattenHolder
    CenteredNetworkBlocks
    CenteredNetworkReplica
    FlowDecomposition
    GaussianHaar
    GaussianPolynomialTopSmallBall
    NetworkPolynomialNonzero
    NetworkPolynomialWitness
    NetworkReplicaSewing
    SchattenTriangle
    CenteredNetworkBlockReplica
    CenteredNetworkSingleBlock
    CutGramMatrix
    GaussianBlockConditional
    GaussianHaarTensor
    GaussianPolynomialSmallBall
    SchattenMeasurable
    TerminalFlow
    CenteredNetworkDualReplica
    CenteredNetworkSingleton
    CutGramReplica
    GaussianBlockFamilyConditional
    GaussianPolynomialConditional
    MatrixCFCMeasurable
    MatrixPurificationApprox
    PhysicalMatrixEntropy
    QuotientCut
    BlockQuotient
    CutGramExpansion
    CutGramGap
    CutGramHermitian
    HaarReflectedEntropy
    NetworkPolynomialPurification
    NetworkReplicaDualEnsemble
    NetworkReplicaDualSewing
    PurificationNormalization
    VonNeumannMatrix
    AlmostSureEntropyTransfer
    CenteredNetworkAmputation
    CutGramCutGraph
    CutGramMoment
    GramSupportFlatness
    HaarEntropyLimitTransfer
    HaarVonNeumann
    NetworkPolynomialRectangular
    NetworkPolynomialSmallBall
    NetworkReplicaDualMatrix
    NetworkReplicaHermitian
    ReplicaPartition
    UnequalBoundary
    VonNeumannEntropyAssembly
    BlockSurvival
    CutGramCardinality
    CutGramComplement
    CutGramCoordinates
    CutGramTail
    GramPairFlatness
    NetworkComponentPolynomial
    NetworkPolynomialIntegrable
    NetworkPolynomialRectangularSmallBall
    NetworkReplicaDualLimit
    PurificationFamilyApprox
    UnequalMatrixPowers
    UnequalNetworkEnergy
    BlockSurvivalEnergy
    CenteredNetworkTwoReplica
    CutGramBond
    CutGramGaussianCoordinates
    CutGramOperatorTail
    CutGramReindex
    EffectiveCutFlatness
    EffectiveCutMeasurable
    MatrixEntropyAssembly
    PolynomialCutPurification
    SchattenEnsembleInterpolation
    UnequalMatrixSewing
    CenteredNetworkFrobenius
    CutGramBoundaryCoordinates
    CutGramEffectiveAlgebra
    CutGramIdentity
    CutGramSumTail
    MatrixBlockConditional
    MatrixTwistConjugation
    MatrixWordExpansion
    NetworkPolynomialExponent
    PolynomialGramPurification
    PurificationEntropyAssembly
    PurityEntropyAssembly
    ReplicaEntropyScales
    SchattenFiniteSum
    UnequalReplicaMoment
    CenteredNetworkNormalization
    CutGramRightTail
    GaussianConditionalPolynomial
    GaussianHoeffding
    GaussianPurificationEntropy
    PurificationLinearComparison
    ReflectedEntropyNormalization
    ThreeBoundarySewing
    UnequalReplicaEnsemble
    CenteredNetworkGraphRank
    CutGramFactorization
    CutGramFlatness
    GaussianEffectivePurificationEntropy
    GraphBoundarySewing
    NetworkPartialTraceKernel
    PhysicalEffectiveEntropyTransfer
    VonNeumannNormalization
    CenteredNetworkPhysicalRank
    CutGramAmplitude
    CutGramFlatnessTail
    CutGramLaw
    NetworkHaarEntropy
    UnequalMatrixFamilySewing
    CutGramAmplitudeCoordinates
    CutGramRawFlatness
    MixedBlockConditional
    NetworkBoundaryReindex
    NetworkVonNeumannHaar
    CenteredNetworkDualMoment
    CutGramFlatnessLimit
    CutGramNormInstances
    CutGramNormalization
    CutGramPairAmplitude
    NetworkComponentGeometry
    NetworkReplicaDimensions
    PhysicalMixedConditional
    CenteredNetworkNonzero
    CutGramEffectiveNetwork
    NetworkFiniteOptimization
    NetworkReplicaPhysicalCorrelation
    CutGramEffectiveTail
    NetworkReplicaTaylorCorrelation
    CutGramGroupedEffective
    NetworkReplicaRawPolynomial
    CenteredNetworkComparison
    CutGramPhysicalEffective
    NetworkReplicaMomentInputs
    NetworkReplicaNonzero
    PhysicalCenteredPowers
    CenteredNetworkPhysicalComparison
    NetworkEffectiveEntropy
    NetworkReplicaEntropyAssembly
    NetworkReplicaGaussianNonzero
    NetworkTerminalGeometry
    PhysicalCenteredMomentScaling
    CenteredNetworkComparisonNormalization
    NetworkEntropyLimit
    NetworkVonNeumannEffective
    PhysicalTaylorMoment
    CenteredNetworkEndpointComparison
    CenteredNetworkSingletonAlgebra
    PhysicalTaylorComponentIdentity
    PhysicalTaylorPolynomial
    CenteredNetworkSingletonMoment
    PhysicalTaylorInterpolation
    VonNeumannComparisonAssembly
    CenteredNetworkPurity
    PhysicalTaylorPrimary
    OrdinaryNetworkEntropy
    OrdinaryNetworkVonNeumann
    NetworkTriwayEnvelope
    CanonicalSqrtComparison
    CanonicalPhysicalObservable
    CanonicalTwoCopy
    CanonicalNetworkVonNeumann
    CandidateNetworkMoment
    CandidateRenyiBounds
    CandidateEntropyProbability
    CandidateNetworkEntropy
    CandidateOrthogonality
    CandidateChannelOrthogonality
    CandidateEffectiveDescription
    CandidateMixtureBound
    CandidateNetworkMixture
    WedgeMinimum
    WedgeFlatness
    WedgeEndpoint
    WedgeRankSum
    WedgeRank
    WedgeOverlap
    WedgeHolder
    WedgeCut
    WedgeWeight
    WedgeTail
    WedgeGeometric
    WedgeTight
    WedgeTransfer
    WedgeEffective
    WedgeNetworkMatrix
    WedgePhysical
    WedgeRenyi
    WedgeContinuity
    WedgeVonNeumann
    WedgeJoint
    ReflectedEntropy
    AxiomAudit

  )
fi

for formalization_module in "${formalization_modules[@]}"; do
  lean --root="$formalization_dir" \
    -o "$formalization_lib/$formalization_module.olean" \
    "$formalization_dir/$formalization_module.lean" 2>&1 |
    tee -a "$formalization_log"
done

if grep -n 'sorryAx' "$formalization_log"; then
  exit 1
fi
