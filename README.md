# Entanglement of purification and entanglement of formation in random tensor networks

**Beni Yoshida** · Perimeter Institute for Theoretical Physics  
RTN-Entanglement-Lean · 1.1.0 · Lean 4.19.0

[Build and verify](#build-and-verify) · [EP proof](RESULT.md) · [EF proof](EF.md) · [Verification records](CHECKS.md) · [Attribution](THIRD_PARTY_NOTICES.md)

What can the cuts of a graph tell us about the cost of purifying a mixed state or preparing it from a pure-state ensemble? This Lean formalization gives a leading-order equality for entanglement of purification and a lower bound for entanglement of formation. Both results concern the reduced state of a Gaussian random tensor network.

## Geometry

Fix a finite graph with positive real edge weights. Leave the indices at disjoint terminal sets $A,B,C$ open and sample independent complex Gaussian tensors at the remaining vertices. Normalize the boundary state and trace out $C$ to obtain $\rho_{AB}$. All entropies use natural logarithms.

| Symbol | Cut cost in units of $\log D$ |
| --- | --- |
| $\gamma$ | Minimum weight of edges leaving a vertex set $W$ containing $A\cup B$ and excluding $C$ |
| $\Gamma$ | Minimum weight separating $A$ from $B$ within the induced graph on the minimizing $W$ |
| $T$ | Minimum weight of a three-way cut on the full graph. Label the vertices by $A,B,C$ respecting the terminals and count each edge joining distinct labels once |

The minimizing outer set $W$ must be unique, with a positive gap to every other feasible set. Internal and three-way minimizers may tie. The three-way optimization can change the region assigned to $C$. Keeping that region fixed at the complement of $W$ gives a feasible cut of cost $\gamma+\Gamma$, so $T-\gamma\leq\Gamma$.

Supply a family of scales $D>1$ tending to infinity with **exact integer dimensions** $d_e=D^{w_e}$ on each edge. This is a hypothesis on the family. Integer weights and integer scales give one example.

## Theorems

For each fixed $\eta>0$, each statement below holds on measurable events of probability tending to one. On those events the reduced state is positive semidefinite and has trace one. The Lean statements allow general filters for the scaling limit.

**1. Entanglement of purification.** For nonempty $A,B$, the entanglement wedge cross section is $E_W=\Gamma\log D$. The infimum over purifications with arbitrary finite ancillary dimensions satisfies

$$
\left| E_P(\rho_{AB})/\log D-\Gamma\right|\leq\eta.
$$

The lower bound holds for every purification on one event. The upper bound constructs an exact purification. See [EPMain.lean](formalization/EPMain.lean), [the technical guide](FORMALIZATION.md) and [the exported statements](EPFinalStatements.txt).

**2. Entanglement of formation.** The infimum of the average entanglement entropy over all finite pure-state decompositions satisfies

$$
E_F(\rho_{AB})\geq (T-\gamma-\eta)\log D.
$$

For nonempty $A,B,C$, the reflected entropy corollary compares two quantities evaluated on the **same sample**,

$$
E_F(\rho_{AB})\geq \tfrac12 S_R^{(2)}(\rho_{AB})-\eta\log D.
$$

Here $S_R^{(2)}$ is the Rényi-2 entropy across the canonical purification built from $\sqrt{\rho_{AB}}$. See [the EF argument](EF.md) and [the exported statements](EFFinalStatements.txt).

The error allowance is essential to the statements. Exact finite-size inequalities, $E_F=E_W$, general random unitary circuits, rounded scaling and degeneracy of the outer cut remain outside the scope of these results.

| Namespace | Declaration | Source |
| --- | --- | --- |
| EntanglementOfPurification | `EP_eq_EW` | [EPMain](formalization/EPMain.lean) |
| EntanglementOfFormation | `EF_lower_bound` | [EFDeterministic](formalization/EFDeterministic.lean) |
| EntanglementOfFormation | `EF_geometric` | [EFGeometric](formalization/EFGeometric.lean) |
| EntanglementOfFormation | `EF_ge_half_SR2` | [EFMain](formalization/EFMain.lean) |

## Build and verify

Use Bash, Python 3 with assertions enabled, Git, `shasum`, `cmp`, a filesystem with symbolic links and [elan](https://github.com/leanprover/elan). Start in the extracted root. A first installation needs network access and space for Mathlib. Keep the supplied [manifest](formalization/lake-manifest.json) and the default package directory.

```bash
(
  set -e
  shasum -a 256 -c RELEASE.sha256
  cd formalization
  lean --version
  lake exe cache get
  lake build
  cd ..
  bash verify_all.sh
)
```

Lake builds the inherited library. With that library and the pinned packages already built, run only `bash verify_all.sh`. It rebuilds 25 EP modules, audits them, hands their exact output directory to the EF verifier, then rebuilds and audits 14 EF modules. It compares both sets of statements byte for byte. Look for `PASS both audits and both statement comparisons`. Each run leaves separate result directories under `formalization/.lake/build/`. See [CHECKS.md](CHECKS.md) for details.

## Citation and provenance

Please cite Beni Yoshida, *Entanglement of Purification and Entanglement of Formation in Random Tensor Networks*, RTN-Entanglement-Lean, version 1.1.0. See [CITATION.cff](CITATION.cff). The [earlier EP release](https://doi.org/10.5281/zenodo.25701859) has its own DOI.

Please also cite Christopher Akers, Thomas Faulkner, Simon Lin and Pratik Rath, [Lean Proofs for Reflected Entropy in Random Tensor Networks IV: The Final Summit](https://doi.org/10.5281/zenodo.25301378). Their formalization supplies the graph, tensor, probability and entropy infrastructure as well as the reflected entropy theorem. See [notices](THIRD_PARTY_NOTICES.md), [license scope](LICENSE) and [changes](CHANGELOG.md).

## EP module map

| Modules | Role |
| --- | --- |
| `EPDyadicGrouping`, `EPMatrixGrouping`, `EPMatrixIdentity` | Scalar and spectral grouping, trace and marginal identities |
| `EPAncillarySupport`, `EPRealignment`, `EPComparisonSupport`, `EPOverlap` | Complementary overlap estimates and rank bounds |
| `EPSchmidtTruncation`, `EPEntropyLowerBound` | Schmidt decomposition and deterministic entropy inequality |
| `EPWedgeAverage`, `EPPartialReplica`, `EPWedgeEnergy`, `EPWedgeSuppression` | Partial moments, coarea and probability tails |
| `EPWedgeCandidate`, `EPDominantMoment` | Candidate identification and realignment estimate |
| `EPSupportProjector`, `EPWedgeState` | Support and normalized full-network marginal |
| `EPLowerRates`, `EPLowerEvents`, `EPLowerBound` | Uniform lower bound |
| `EPGeometricRank`, `EPExactPurification`, `EPUpperBound` | Geometric rank, correction and upper bound |
| `EPEntanglementOfPurification`, `EPMain` | Infimum, ancillary transport and final theorem |
