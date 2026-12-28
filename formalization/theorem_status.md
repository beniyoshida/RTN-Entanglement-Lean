# Scope of the revised Lean proof

The [proof guide](README.md) maps the manuscript to the new physical theorems and gives reproducible build commands. The declarations below have the prefix `ReflectedEntropy`.

| Statement | Where to start |
| --- | --- |
| Fixed n > 1 with bounded additive error | [WedgeTight.network_tight_triway](WedgeRenyi.lean) |
| Von Neumann entropy with bounded additive error | [WedgeTight.network_tight_vonNeumann](WedgeVonNeumann.lean) |
| Joint right limit, bounded additive error | [WedgeTight.joint_network_tight](WedgeJoint.lean) |
| Joint right limit after division by log χ | [WedgeEndpoint.joint_network_limit](WedgeEndpoint.lean) |
| Sharp lower tail of the Gaussian physical moment | [WedgeOverlap.geometric_moment_lower](WedgeGeometric.lean) |

Each of the first four results treats Gaussian and Haar tensors for every fixed m > 0. Only the outer region must be unique. The last row is the one-sided moment bound on the Gaussian network before passing to the Haar law. For the network assumptions see the linked theorem signatures. Review [WedgeTight.BoundedError](WedgeTight.lean) for the order of the probability quantifiers.

## Earlier leading limits

- [`CanonicalNetworkVonNeumann.canonical_network_vonNeumann_limit`](CanonicalNetworkVonNeumann.lean): an independent `m = n = 1` proof of the physical entropy limit `2 Γ_W`, in probability and mean absolute error. Its exact two-copy purity estimate and square-root comparison avoid the general-index flatness, Taylor and small-ball route.
- [`OrdinaryNetworkEntropy.ordinary_network_entropy_limit`](OrdinaryNetworkEntropy.lean): for each fixed real `m > 0`, `n > 1`, convergence in probability and mean absolute error of the physical reflected Rényi entropy divided by `log χ` to the attained nested geometric envelope divided by `n−1`.
- [`NetworkTriwayEnvelope.ordinary_network_entropy_limit_triway`](NetworkTriwayEnvelope.lean): the same physical limit with coefficient `(triwayMinimum(n) − n C₀)/(n−1)`. Both directions of the equality with the actual three-color minimum are proved; its tensions are `2(n−1), n, n`.
- [`OrdinaryNetworkVonNeumann.ordinary_network_vonNeumann_limit`](OrdinaryNetworkVonNeumann.lean): for each fixed real `m > 0`, the physical von Neumann reflected entropy divided by `log χ` converges in probability and mean absolute error to twice the internal `A:B` minimum in the outer wedge.

Each statement covers both the actual scalar Gaussian model and the independently defined canonical Haar product measure on bulk tensors. Their hypotheses are only a fixed finite ordinary endpoint graph, disjoint nonempty `A/B/C`, positive fixed edge weights, a strictly unique minimizing `AB:C` outer region, and exact flat integer bond dimensions `d_e = χ^{w_e}` with `χ > 1` tending to infinity. They derive local-index nonemptiness, attained internal/outer optimizers and all analytic estimates. No desired moment, anti-concentration, flatness, rank, approximation, nonzero or entropy-limit assumption remains in the final theorem interfaces. Internal and triway minimizers may be nonunique.

## Candidate-wedge and effective-description results

[`CandidateNetworkEntropy.candidate_network_entropy_limit`](CandidateNetworkEntropy.lean) proves `S_n(τ_U)/log χ → 2 Γ_U` in probability and mean absolute error for every fixed feasible Gaussian candidate and every fixed finite real `n > 0`, including the von Neumann case. Its graph hypotheses permit nonnegative edge weights and do not require a globally minimizing candidate, a unique outer wedge, or a unique internal cut. The actual normalized realignment, all integer moments, rank bound, fixed-degree polynomial normalization, small-ball input and entropy measurability are constructed internally. The common nonzero scalar `sqrt(r)` is irrelevant by the checked scale-invariance theorem. The broader candidate index range does not extend the physical general-index entropy theorem below one.

[`CandidateChannelOrthogonality.candidate_crossGram_expectation_zero`](CandidateChannelOrthogonality.lean) is an actual operator covariance statement: distinct centering masks that differ at an active vertex have zero expected cross Gram, entry by entry. The tensor integrability, vertex averaging, finite contraction, partial trace, realignment and bond scalar are proved. Random normalization is not moved outside the expectation.

[`CandidateEffectiveDescription.lean`](CandidateEffectiveDescription.lean) checks the flat-sector probability spectrum and its finite moment/entropy identities, including geometric weights; these are exact identities on an auxiliary spectrum. Its `blocks_error` and `blocks_marginal` identify a positive channel mixture with the marginal of a block-column purification, without any sector orthogonality premise. [`CandidateNetworkMixture.lean`](CandidateNetworkMixture.lean) assembles the mean trace-distance estimate for the actual Gaussian network from a geometric outer-cut gap and flat bonds; no trace-distance or analytic moment estimate is a final hypothesis. All these new results use Gaussian centering. Only the normalized physical entropy observables have the separate Haar transfer proved above.

## Dependencies of the earlier leading limits

- **Gaussian–Haar coupling:** the actual normalized finite complex Gaussian has canonical Lebesgue sphere probability, with unitary invariance and independent bulk product law. Radial cancellation preserves the normalized physical boundary state and the actual entropy probability/mean laws.
- **Physical cut factor:** both normalized half-network maps are identified with the original boundary amplitude. Their genuine Gaussian component moments, empty-component identity, local-coordinate laws and original-cut gap yield effective right-Gram flatness. The exact effective Gram equals the correctly scaled physical partial trace.
- **Primary upper moment:** actual whole-block conditioning commutes with matrix-word contraction; genuine Wick sums satisfy the unequal sewn graph energy bound. Finite Taylor expansion, polynomial integrability, componentwise real-order interpolation and exact finite component reconstruction give the full primary bound.
- **Dual and scalar lower tail:** physical amputation gives the actual dual rank/moment estimate; raw-power and Taylor correlations have leading coefficient one. The scalar pairing is a genuine fixed-degree polynomial with a proved mean lower bound. A dimension-uniform mean-relative Gaussian small-ball modulus is proved internally and supplies the needed lower norm tail.
- **Approximation and physical normalization:** functional calculus, support-sensitive Taylor error, Schatten inequalities and exact normalized-state identities turn those estimates into the actual real-index entropy limit. The measurable effective factor itself need not be a polynomial; its Gram and Taylor approximation have genuine polynomial representatives.
- **Canonical endpoint:** [CanonicalTwoCopy.lean](CanonicalTwoCopy.lean) proves the actual Gaussian trace normalization and Boolean-cut purity sum; [CanonicalSqrtComparison.lean](CanonicalSqrtComparison.lean) gives the support-rank square-root comparison; [CanonicalPhysicalObservable.lean](CanonicalPhysicalObservable.lean) identifies the actual canonical entropy. [CanonicalNetworkVonNeumann.lean](CanonicalNetworkVonNeumann.lean) assembles these with the centered fourth moment, rank and continuity results. A recursive proof-dependency audit excludes the general-index analytic estimates. Basic polynomial integrability and Gaussian polynomial zero sets are still used.
- **General-m endpoint:** the actual centered comparison has a fourth-moment bound `(4!)^{|V|} χ^{−2a_base}`, a rank bound `χ^{2a_base}`, normalization tending to one and vanishing relative Frobenius error. Almost-sure nonvanishing and actual entropy continuity transfer the purity/rank entropy limit to the physical purification and then to Haar tensors.

The required scalar anti-concentration conclusion is complete. The sharp quantitative Carbery–Wright rate and a general Banach-valued version are not claimed. This proof uses only the uniform scalar modulus for its real polynomial pairing witness.

## Limits of the certificate

The revision covers fixed real indices `n > 1`, the endpoint `n = 1`, and the joint right limit at one. It does not assert arbitrary physical below-one continuation, a global holomorphic limiting envelope, or uniform limits with a growing graph, general index variation, a closing cut gap, nonflat bonds or correlated tensors. Finite-spectrum complex continuation is separately checked in [ComplexReplicaBranch.lean](ComplexReplicaBranch.lean).

Loops, parallel edges and terminal-only pieces are admitted. Boundary-free connected components violate the literal outer-region uniqueness assumption unless removed first; a general graph-reduction theorem carrying out that removal is outside the certificate. Empty terminal sectors are also outside the final statement.

The original Lemma 32 estimate is false, and its checked counterexample and corrected cutoff are retained. The entropy conclusion is proved through the repaired direct route. The package does not reproduce every published intermediate lemma or Theorem 4's separate reverse-optimization and doubled-replica chain.

## Dependency audit

The [audit](final_theorem_dependency_audit.json) reaches 3,115 project declarations across 272 modules from 21 roots. The [geometric theorem](WedgeRenyi.lean) alone reaches 2,009 project declarations across 189 modules. Its proof uses both the polynomial estimate and the open cut. The older proof via the centered scalar overlap remains in the source tree and is checked independently.

The [whole-project certificate](verification_summary.json) also covers modules outside those dependency sets. The [build provenance](verification_build_provenance.json) identifies all project sources. These checks do not establish every assertion in Part III or a literal line-by-line correspondence between the article and Lean.
