# Entanglement of Purification and the Entanglement Wedge Cross Section in Random Tensor Networks: A Lean Proof of Leading-Order Equality

**Beni Yoshida** · Perimeter Institute for Theoretical Physics  
EP-EW-Lean · 1.0.0 · [Lean 4.19.0](formalization/lean-toolchain) · [Verification](VERIFICATION.md)  
[DOI 10.5281/zenodo.25701859](https://doi.org/10.5281/zenodo.25701859) · [GitHub repository](https://github.com/beniyoshida/EP-EW-Lean)

**[Read the research summary](RESULT.md)** · [Technical guide](FORMALIZATION.md) · [Main Lean theorems](formalization/EPMain.lean)

## Abstract

We present a Lean 4 formalization of the leading-order equality between the entanglement of purification $E_P$ and the entanglement wedge cross section $E_W$ in Gaussian random tensor networks. For a fixed finite graph with a unique entanglement wedge, we establish

$$
E_P(A:B) = E_W(A:B) + o(\log D)
$$

with high probability in the large-bond-dimension limit, under the exact bond-dimension scaling specified below. The minimizing entanglement wedge cross section need not be unique.

The lower bound follows from a deterministic estimate on the entanglement entropy of purifications, combined with moment bounds for random tensor networks. The estimate is uniform over all finite-dimensional purifications, with no restriction on ancillary dimensions. The upper bound is obtained by constructing an exact purification associated with a minimizing geometric cut.

The formalization builds upon the Lean infrastructure developed by Akers, Faulkner, Lin, and Rath for reflected entropy in random tensor networks. The accompanying physics manuscript is in preparation.

## Main result

For a bipartite density matrix $\rho_{AB}$, define

$$
E_P(\rho_{AB})=\inf_{\psi:\,\mathrm{Tr}_{A'B'}|\psi\rangle\langle\psi|=\rho_{AB}}
S(\rho^\psi_{AA'}).
$$

The infimum ranges over normalized pure states with arbitrary finite ancillary dimensions. Entropy is in nats.

Fix a finite graph with positive real edge weights $w_e$. The disjoint boundary regions $A,B,C$ have $A,B$ nonempty. The remaining vertices are bulk vertices. The network uses the product complex Gaussian tensor ensemble, with terminal indices left open. Normalize the full boundary state and trace out $C$.

* The outer wedge $W$ contains $A\cup B$ and excludes $C$. Its cut cost is the sum of weights of crossing edges. Every different feasible outer cut costs at least $g>0$ more than $W$.
* Let $\Gamma$ be the minimum weight separating $A$ from $B$ using only edges with both endpoints in $W$. In our convention the entanglement wedge cross section is $E_W(A:B)=\Gamma\log D$. **Internal minimizers may tie**, and $\Gamma=0$ is allowed.
* Supply scales $D_i>1$ tending to infinity along a filter and integer dimensions satisfying $d_{e,i}=D_i^{w_e}$ exactly. The theorem takes this family as input. Existence for arbitrary real weights is a separate question.

For every $\eta>0$ there are measurable events $G_i$ with $\Pr_i(G_i)\to1$. For every $x\in G_i$ the actual reduced matrix $\rho_{AB,i}(x)$ is positive semidefinite with trace one and

$$
\left|\frac{E_P(\rho_{AB,i}(x))}{\log D_i}-\Gamma\right|\le\eta .
$$

Thus $E_P=E_W$ describes the leading coefficient of $\log D$. A finite-dimensional equality, a bounded additive error and a convergence rate are outside this conclusion.

### One event for every purification

For each tolerance, [the lower bound](formalization/EPLowerBound.lean#L190) supplies a single family of events. On each event, **every normalized purification in every finite pair of ancillary dimensions** satisfies $S(AA')\ge(\Gamma-\eta)\log D_i$. The event depends only on the tensors and the fixed problem data. One may therefore choose the purification and its ancillary dimensions after observing the tensors. This order of quantifiers lets us take the infimum without assuming that an optimizer exists.

## Formal scope

[EPMain.lean](formalization/EPMain.lean) exports both forms of the result.

| Declaration | Conclusion |
| --- | --- |
| `EntanglementOfPurification.EP_two_sided` | Both entropy bounds and the normalized estimate on the same event |
| `EntanglementOfPurification.EP_eq_EW` | The normalized estimate above |

The measurable events certify the estimate without a measurability theorem for $E_P$ itself. The development covers Gaussian tensors and the exact dimension law. It does not establish Haar transfer, rounding, equivalence of different scaling families or the case of competing outer minimizers. See [FORMALIZATION.md](FORMALIZATION.md) for the precise quantifiers and proof dependencies.

## Proof overview

1. **Deterministic bound.** Split a supporting projector into a term with small realignment norm and a remainder with small ordinary operator norm. Dyadic grouping of weighted ancillary spectra bounds the overlap with low Schmidt rank states. Schmidt truncation then bounds the entropy of any purification.
2. **Random lower bound.** Conditional Gaussian averaging and permutation energies suppress the difference between the wedge density and its fully centered part. The inherited candidate moment estimate controls the realignment of the centered part. Approximate isometries on the two sides of the outer cut give the support projector and largest-eigenvalue bound needed in the first step.
3. **Geometric upper bound.** Partition exposed legs according to an internal minimizing cut. The inside map factors across this cut through a space of dimension $D_i^\Gamma$. A correction using the exterior Gram matrix produces an exact purification. Entropy continuity bounds the cost of the correction.
4. **Infimum.** Intersect the good events and apply the two bounds to the infimum. This requires neither a minimizing purification nor independence between the events.

## Organization

All Lean modules are in [formalization/](formalization/). The 25 additions use the prefix `EP`. The separate root audit imports the final EP module. The remaining mathematical sources provide the inherited reflected entropy infrastructure.

| New modules | Role |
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

## Installation and verification

Use a Unix-like filesystem that supports symbolic links, Git, Bash, Python 3 with assertions enabled, `shasum` and [elan](https://github.com/leanprover/elan). The [toolchain](formalization/lean-toolchain) selects Lean 4.19.0. The [Lake manifest](formalization/lake-manifest.json) pins Mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. A clean installation needs network access for the pinned toolchain, packages and cache. Start at the repository root.

```bash
set -e
shasum -a 256 -c SHA256SUMS
shasum -a 256 -c EPSourceChecksums.txt
(
  cd formalization
  lean --version
  lake exe cache get
  lake build
)
bash verify_ep.sh
```

Keep the supplied manifest and use the default Lake package directory. The verification script checks the Git revision in `formalization/.lake/packages/mathlib`. The original Lake target builds the inherited library. The last command rebuilds the EP modules in isolation and runs [EPFinalAudit.lean](EPFinalAudit.lean). A successful run ends with `PASS consolidated EP verification`. The [verification report](EPFinalVerification.txt) and [technical README](README_EP.md) describe the earlier verified development. The [Linux verification record](VERIFICATION.md) documents a clean build of the release candidate.

To inspect the result after verification, run the following from the root. Use the directory printed by the successful script if several runs exist.

```bash
cd formalization
out=$(ls -td "$PWD"/.lake/build/ep-final.*/ | head -1)
LEAN_PATH="$(cat "$out/search-path.txt")" lean --trust=0 --stdin <<'LEAN'
import EPMain
#check EntanglementOfPurification.EP_eq_EW
#print axioms EntanglementOfPurification.EP_eq_EW
LEAN
```

[EPFinalStatements.txt](EPFinalStatements.txt) contains the previous Lean output. The [provenance notes](THIRD_PARTY_NOTICES.md) explain the two upstream checksum records.

## Prior work and acknowledgments

Christopher Akers, Thomas Faulkner, Simon Lin and Pratik Rath developed the [physics results](https://arxiv.org/abs/2612.27376) and [Lean Proofs for Reflected Entropy in Random Tensor Networks IV: The Final Summit, version 0.1.0](https://doi.org/10.5281/zenodo.25301378). Their development supplies the network model, Gaussian Wick expansion, cut geometry, candidate moment bounds, Gram flatness and entropy continuity used here.

The present work develops the deterministic purification bounds, the control of the dominant and remainder contributions to the wedge operator, and the geometric construction of an exact purification. Together these ingredients establish the lower and upper bounds on the entanglement of purification.

## AI-assisted formalization

ChatGPT and OpenAI Codex were used in developing the mathematical arguments and the Lean formalization.

## Citation

Beni Yoshida. *Entanglement of Purification and the Entanglement Wedge Cross Section in Random Tensor Networks: A Lean Proof of Leading-Order Equality*. EP-EW-Lean, version 1.0.0. Zenodo. [https://doi.org/10.5281/zenodo.25701859](https://doi.org/10.5281/zenodo.25701859). See [CITATION.cff](CITATION.cff). The separate physics manuscript is in preparation.

```bibtex
@misc{YoshidaEPEWLean,
  author       = {Yoshida, Beni},
  title        = {Entanglement of Purification and the Entanglement Wedge Cross Section in Random Tensor Networks: A {Lean} Proof of Leading-Order Equality},
  howpublished = {Zenodo, software, version 1.0.0},
  doi          = {10.5281/zenodo.25701859},
  url          = {https://doi.org/10.5281/zenodo.25701859}
}
```

## Licensing

The [license terms](LICENSE) distinguish independently authored new Lean code (Apache-2.0), original explanatory documentation (CC BY 4.0), inherited material and separately licensed components. See [third-party notices](THIRD_PARTY_NOTICES.md) for attribution, the upstream license record and the QICLean exceptions.
