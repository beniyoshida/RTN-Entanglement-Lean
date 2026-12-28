# Reflected entropy in random tensor networks IV

## The revised results

The theorem names below are relative to `ReflectedEntropy`. In the paper, set `m = 1` for the canonical purification. Each physical entropy theorem also covers Appendix C for every fixed real `m > 0`. The network has a fixed finite graph, three disjoint nonempty terminal sets, exact integer bond dimensions `d_e = χ^(w_e)` with fixed positive weights, and a unique minimizing outer vertex region W. Neither the internal cut nor the minimizing triway partition needs to be unique.

| Paper | Theorem | Conclusion (first three rows give a bounded error in probability) |
| --- | --- | --- |
| Theorem 1 and Appendix A | [WedgeTight.network_tight_vonNeumann](WedgeVonNeumann.lean) | The von Neumann entropy minus 2 Γ_W log χ |
| Theorem 2 and Eq. (35) | [WedgeTight.network_tight_triway](WedgeRenyi.lean) | The Rényi entropy minus (𝒜_n − n γ_W) log χ/(n−1), for fixed real n > 1 |
| Discussion | [WedgeTight.joint_network_tight](WedgeJoint.lean) | The Rényi entropy minus 2 Γ_W log χ, for any deterministic n tending to 1 from above |
| Lemma 3 | [CandidateNetworkEntropy.candidate_network_entropy_limit](CandidateNetworkEntropy.lean) | For Gaussian components only, the entropy divided by log χ converges to 2 Γ_U for every fixed finite n > 0 |

For the first three rows Lean proves both independent Gaussian and Haar versions. [BoundedError](WedgeTight.lean) quantifies over every positive tail probability and then chooses a finite constant valid eventually along the specified filter. This leaves open the distribution of the bounded correction. There is no claim for a physical Rényi index below one or for an outer gap closing with χ.

## How the revised proof works

1. [WedgePhysical.lean](WedgePhysical.lean) proves the entropy lower bound. It uses an actual cut factor, Taylor approximation on the support, [integer moment estimates](PhysicalTaylorMoment.lean), [interpolation](PhysicalTaylorInterpolation.lean) and Markov's inequality. The formal argument bounds mixed words, while the text combines the individual monomials by the triangle inequality.
2. [WedgeMinimum.lean](WedgeMinimum.lean) chooses a smallest optimal candidate and proves a strict gap against its proper subregions. [WedgeFlatness.lean](WedgeFlatness.lean) uses that gap on the inside of the chosen cut. [WedgeCut.lean](WedgeCut.lean) proves support containment. [WedgeRank.lean](WedgeRank.lean) proves the realignment rank bound for the open-network Gram matrix.
3. [WedgeWeight.lean](WedgeWeight.lean) controls the relative normalized squared overlap. [WedgeHolder.lean](WedgeHolder.lean) uses Schatten Hölder with the realigned Gram matrix and its rank. This combines the two inequalities in Eqs. (33)–(34) without introducing an explicit projector. [WedgeGeometric.lean](WedgeGeometric.lean) proves that the probability of a physical Gaussian moment below (1−ε)^n χ^(−F(n)) tends to zero for each 0 < ε < 1.
4. [WedgeRenyi.lean](WedgeRenyi.lean) combines the two bounds and transfers them to the physical Haar ensemble. [WedgeVonNeumann.lean](WedgeVonNeumann.lean) uses continuity and rank for the upper bound and monotonicity at a fixed nearby index for the lower bound. The text uses the candidate purity for that last step. [WedgeJoint.lean](WedgeJoint.lean) uses both endpoint estimates and the constant minimizing branch near one.

## Reproduce the checks

From this directory, with the Lean toolchain manager and Python 3 installed, run

```bash
lake update
lake exe cache get
lake build
```

For the recorded form of the complete log and both audits, run the following in the same directory. The cache command above supplies the mathlib dependency in an ordinary Lake checkout. The shell script also understands the bundled-cache directory layout used for the recorded build.

```bash
bash check.sh
python3 audit_verification.py
python3 audit_dependencies.py
```

For an external checkout, set `REFLECTED_ENTROPY_TOOLCHAIN_BIN` to the directory containing Lean and Lake, and `REFLECTED_ENTROPY_MATHLIB_DIR` to a mathlib v4.19.0 checkout with its build cache. The scripts accept paths containing spaces. The complete check can take several minutes. Use a clean extraction and run the full check without arguments. Running the Python scripts alone does not rebuild the Lean sources.

The first audit checks the log, explicit axiom reports, source coverage, imports, and hashes. The second runs [the traversal](final_theorem_dependency_audit.lean.txt) on compiled code and writes the [checked statements](final_theorem_dependency_audit.log) and [dependency lists](final_theorem_dependency_audit.json). The traversal requires both inputs to the geometric Rényi proof and excludes the earlier scalar test and uniform Gaussian small-ball estimates there. The separate Gaussian candidate proof does use a small-ball theorem.

The recorded build used Lean and mathlib v4.19.0. All 291 project modules were compiled from source against cached dependencies. [The certificate](verification_summary.json) records 2,292 explicit result checks and a namespace audit covering 4,126 safe declarations, including 3,303 theorem declarations counting generated proofs. Only `propext`, `Classical.choice` and `Quot.sound` occur. [Build provenance](verification_build_provenance.json) lists the source hashes and compilation order. Compiler checks leave the interpretation of the definitions and hypotheses to the reader.

## Earlier leading limits and independent checks

The centering-first draft also has an end-to-end Gaussian candidate theorem in [`CandidateNetworkEntropy.candidate_network_entropy_limit`](CandidateNetworkEntropy.lean): every feasible candidate has `S_n/log χ → 2 Γ_U` in probability and mean absolute error for each fixed finite `n > 0`. It derives integer moments, cut rank, Gaussian anti-concentration and measurable entropy from the actual contraction, with no outer-minimum or uniqueness assumption. These Gaussian-centered candidates are distinct from a putative centering of Haar tensors; the physical entropy theorem below covers both ensembles.

[`CandidateChannelOrthogonality.lean`](CandidateChannelOrthogonality.lean) verifies actual expected cross-Gram orthogonality through contraction, partial trace, realignment and bond normalization. [`CandidateEffectiveDescription.lean`](CandidateEffectiveDescription.lean) verifies the auxiliary sector spectrum's normalization, moments, entropy, geometric exponent substitution, and block-purification identities for positive mixtures. [`CandidateMixtureBound.lean`](CandidateMixtureBound.lean) controls mean normalized trace distance from the squared purification error and trace-normalization variance, including zero coefficients. [`CandidateNetworkMixture.lean`](CandidateNetworkMixture.lean) derives these inputs from the actual Gaussian network and its geometric outer-cut gap. None of these statements identifies physical marginal supports with direct-sum blocks.

The canonical `m = n = 1` entropy formula has an independent short Lean proof in [`CanonicalNetworkVonNeumann.canonical_network_vonNeumann_limit`](CanonicalNetworkVonNeumann.lean). It proves `S_R/log χ → 2 Γ_W` in probability and mean absolute error for the actual Gaussian network and independently defined canonical Haar bulk tensors. Exact first/two-copy moments and a support-rank square-root comparison replace the general-index approximation argument; the centered fourth moment, rank bound and entropy continuity finish the proof.

The separate general-index development verifies each fixed real `m > 0`, `n > 1`, together with the von Neumann endpoint at `n = 1` for every fixed `m > 0`. All conclusions concern the exact normalized physical state. The combined source and whole-project axiom audits pass.

The earlier real-index theorem is [`OrdinaryNetworkEntropy.ordinary_network_entropy_limit`](OrdinaryNetworkEntropy.lean). Its assumptions are graph and bond data only: a fixed finite ordinary graph; disjoint nonempty terminal sets `A`, `B`, `C`; positive fixed edge weights; a unique minimizing `AB:C` outer region; and integer bond dimensions `d_e = χ^{w_e}` along a family with `χ > 1` tending to infinity. The internal minima, optimizing region, polynomial representations, moment bounds, small-ball estimate, effective cut factor, flatness and local-index nonemptiness are derived inside its proof chain. There is no supplied entropy-limit or desired-moment premise.

For every fixed real `m > 0`, `n > 1`, the conclusion is convergence in probability **and mean absolute error**:

\[
\frac{S_R^{(m,n)}}{\log\chi}
\longrightarrow \frac{F(n)}{n-1},\qquad
F(n)=\min_U\{n(b_U-C_0)+2(n-1)a_U\}.
\]

Here `C₀` is the minimum outer cut, `b_U` is the perimeter of an admissible outer region, and `a_U` is its attained internal `A:B` minimum. No uniqueness of the internal or triway optimizer is assumed. The endpoint uses the physical von Neumann entropy and coefficient `2 a_base`, rather than evaluating the singular Rényi quotient at one.

[`NetworkTriwayEnvelope.ordinary_network_entropy_limit_triway`](NetworkTriwayEnvelope.lean) proves the same conclusion with the paper's explicit coefficient `(triwayMinimum(n) − n C₀)/(n−1)`. Its equality with the nested minimum is proved in both directions using actual three-color partitions with tensions `2(n−1), n, n`. [`OrdinaryNetworkVonNeumann.ordinary_network_vonNeumann_limit`](OrdinaryNetworkVonNeumann.lean) proves probability and mean absolute convergence to `2 a_base` for each fixed `m > 0`.

### Proof chain for the earlier leading limits

| Files | Verified role |
| --- | --- |
| [CanonicalTwoCopy.lean](CanonicalTwoCopy.lean), [CanonicalSqrtComparison.lean](CanonicalSqrtComparison.lean), [CanonicalPhysicalObservable.lean](CanonicalPhysicalObservable.lean), [CanonicalNetworkVonNeumann.lean](CanonicalNetworkVonNeumann.lean) | Independent canonical proof: actual Gaussian trace and Boolean-cut purity sum, support-rank square-root estimate, physical observable identification and final Gaussian/Haar probability and mean limits |
| [GaussianHaar.lean](GaussianHaar.lean), [GaussianHaarTensor.lean](GaussianHaarTensor.lean), [NetworkHaarEntropy.lean](NetworkHaarEntropy.lean) | Actual normalized complex Gaussian law equals canonical sphere probability; independent bulk coupling preserves the normalized physical entropy and its probability/mean laws |
| [TensorContractions.lean](TensorContractions.lean), [PhysicalMixedConditional.lean](PhysicalMixedConditional.lean), [MatrixBlockConditional.lean](MatrixBlockConditional.lean), [PhysicalCenteredPowers.lean](PhysicalCenteredPowers.lean) | Actual finite tensor contractions, Wick integration, whole-block conditional averaging and matrix-word sewing |
| [CutGramMoment.lean](CutGramMoment.lean), [CutGramGroupedEffective.lean](CutGramGroupedEffective.lean), [CutGramPhysicalEffective.lean](CutGramPhysicalEffective.lean) | Genuine half-network moments, original-amplitude identification, exact normalized effective Gram and flatness derived from the unique outer cut |
| [PhysicalTaylorMoment.lean](PhysicalTaylorMoment.lean), [PhysicalTaylorInterpolation.lean](PhysicalTaylorInterpolation.lean), [PhysicalTaylorComponentIdentity.lean](PhysicalTaylorComponentIdentity.lean), [PhysicalTaylorPrimary.lean](PhysicalTaylorPrimary.lean) | Finite Taylor expansion, exact centered-component reconstruction, genuine integer moments, componentwise real-order interpolation and full primary upper bound |
| [CenteredNetworkDualMoment.lean](CenteredNetworkDualMoment.lean), [NetworkReplicaTaylorCorrelation.lean](NetworkReplicaTaylorCorrelation.lean), [NetworkReplicaMomentInputs.lean](NetworkReplicaMomentInputs.lean) | Actual physical dual rank/moment estimate, correlation with leading coefficient one and eventual scalar mean lower bound |
| [GaussianPolynomialSmallBall.lean](GaussianPolynomialSmallBall.lean) | The required fixed-degree scalar Gaussian small-ball conclusion, uniform over finite dimensions and coefficients, proved from Gaussian laws, finite differences and Hermite expansion |
| [SchattenHolder.lean](SchattenHolder.lean), [SchattenTriangle.lean](SchattenTriangle.lean), [MatrixPurificationApprox.lean](MatrixPurificationApprox.lean), [ReflectedEntropyNormalization.lean](ReflectedEntropyNormalization.lean) | Rectangular Schatten inequalities, actual functional-calculus approximation and exact physical-state normalization |
| [NetworkFiniteOptimization.lean](NetworkFiniteOptimization.lean), [NetworkEntropyLimit.lean](NetworkEntropyLimit.lean), [OrdinaryNetworkEntropy.lean](OrdinaryNetworkEntropy.lean), [NetworkTriwayEnvelope.lean](NetworkTriwayEnvelope.lean) | Attained finite graph minima, exact weighted-triway identification and final Gaussian/Haar probability and mean limits for real `n > 1` |
| [CenteredNetworkPurity.lean](CenteredNetworkPurity.lean), [EntropyContinuity.lean](EntropyContinuity.lean), [GramTraceDistance.lean](GramTraceDistance.lean), [VonNeumannComparisonAssembly.lean](VonNeumannComparisonAssembly.lean), [OrdinaryNetworkVonNeumann.lean](OrdinaryNetworkVonNeumann.lean) | Actual centered fourth moment, rank/purity comparison, entropy continuity and final physical Gaussian/Haar endpoint at `n = 1` |

The small-ball step in this earlier general-index proof is applied to the **real scalar polynomial** `Yχ = Re⟨R(P_J), Z_U⟩`. Its degree is fixed before `χ` grows, and its mean has a proved lower bound. Uniform vanishing of its mean-relative small-ball probability prevents the primary norm from being too small through Schatten Hölder. This is exactly the anti-concentration input needed here. The sharp quantitative Carbery–Wright rate and a general Banach-valued theorem are not required or claimed.

## Lemma 32 and continuation scope

The original rank-independent estimate in Lemma 32 of [arXiv:2409.17218](https://arxiv.org/abs/2409.17218) is false. [Lemma32Counterexample.lean](Lemma32Counterexample.lean) checks a counterexample, and [CorrectedCutoff.lean](CorrectedCutoff.lean) proves a valid replacement with relative spectral control. [lemma32_repair.tex](lemma32_repair.tex) records the mathematical repair by cut-map flatness.

The result covers fixed real replica indices above one. The separate entropy endpoint uses a comparison state and entropy continuity. [FiniteRealReplica.lean](FiniteRealReplica.lean) and [ComplexReplicaBranch.lean](ComplexReplicaBranch.lean) also check finite-spectrum complex continuation and its removable entropy singularity. A global holomorphic limiting geometric envelope, arbitrary physical `n < 1`, and uniform limits with growing graphs, general index variation or a closing outer-cut gap are outside this certificate. The literal outer-region uniqueness hypothesis excludes boundary-free connected components; factoring such components out is not a separately certified graph-reduction theorem here. Loops, parallel edges and terminal-only pieces are admitted by the endpoint-map model.

This package proves the ordinary-network entropy conclusion through the direct real-index route. It does not reproduce every published intermediate lemma or Theorem 4's separate reverse-optimization and doubled-replica route. The [theorem status](theorem_status.md) and [analytic audit](analytic_audit.md) distinguish these scopes.

