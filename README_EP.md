# Entanglement of purification in Gaussian random tensor networks

[EPMain.lean](formalization/EPMain.lean) proves
`EntanglementOfPurification.EP_eq_EW`. Write Γ for the internal A:B minimum
cut in the supplied outer wedge. For every η > 0 there are measurable events
whose Gaussian probabilities tend to one. On these events the normalized
full-network AB marginal ρ is positive semidefinite with trace one and

    |EP(ρ) / log D − Γ| ≤ η.

`EP_two_sided` also gives (Γ − η) log D ≤ EP(ρ) ≤ (Γ + η) log D on the same
events. Entropy uses natural logarithms. [The definition](formalization/EPEntanglementOfPurification.lean)
takes the real infimum of AA′ entropies over exact normalized purifications
with all finite ancillary dimensions. `transport_fin` justifies using Fin labels.
No minimizing purification is required.

## Scope

The graph is finite and fixed with positive real edge weights. Boundary
regions A, B and C are pairwise disjoint, with A and B nonempty. The feasible
outer AB wedge has a positive cost gap to every distinct feasible cut.
Internal minimizers may tie, and Γ may vanish. The theorem uses the original
product Gaussian ensemble and a supplied family of integer dimensions
satisfying dₑ = D^wₑ exactly, with D > 1 tending to infinity along the supplied
filter. Existence of such a family for arbitrary real weights is not asserted.

The result does not establish measurability of EP itself. Haar transfer,
rounded dimensions and degenerate outer wedges are outside its scope.

## Proof map

The 25 EP modules in `formalization/` build on the original reflected entropy
development, including its Gaussian contractions, cut geometry, candidate
moment bounds, cut-map flatness and entropy continuity. Names below are
relative to `EntanglementOfPurification`.

1. `Schmidt.purification_entropy` gives the deterministic entropy lower bound
   by grouping Schmidt coefficients and bounding overlaps.
2. `Lemma4.original_wedge_suppression`, `Lemma4.wedge_candidate` and
   `Lemma4.dominantH_suppression` control the centered and residual terms.
   `Lemma4.support_decomposition` relates these to the full state.
   `Lower.uniform_lower` controls all purifications on one event.
3. `Geometric.geometric_rank` and `Geometric.geometric_entropy` bound the
   cut-open state. `Upper.exact_purification` corrects it to purify the actual
   marginal. Entropy continuity gives `Upper.uniform_upper`.
4. `EP_two_sided` intersects the events and uses the infimum inequalities.
   `EP_eq_EW` exports the normalized estimate.

## Reproduce the verification

Use Lean 4.19.0 and the existing Lake checkout of Mathlib v4.19.0
(`c44e0c8ee63ca166450922a373c7409c5d26b00b`). The compiled original project
and package dependencies must already be available as in this workspace.
The script uses Bash, Python 3, Git, shasum and standard shell utilities.
Run from the repository root.

```sh
bash verify_ep.sh
```

The script checks both checksum manifests, scans the sources, and recompiles
all 25 EP modules in dependency order with `--trust=0 -DwarningAsError=true`.
Each run prints its fresh directory under `formalization/.lake/build/`.
The original library is exposed through non-EP object symlinks. Mathlib and
other dependencies are reused. The script checks EP import paths and runs
[EPFinalAudit.lean](EPFinalAudit.lean) against the fresh EPMain object.
Success includes these lines and exit status zero.

```text
All 25 EP modules compiled.
PASS final theorem dependency checks
PASS consolidated EP verification
```

The run directory contains per-module logs, dependency paths, `audit.txt`
and `statements.txt`. Compare the latter with [EPFinalStatements.txt](EPFinalStatements.txt).
[EPFinalVerification.txt](EPFinalVerification.txt) records the inventory,
audit counts and scope. [EPSourceChecksums.txt](EPSourceChecksums.txt)
can also be checked with `shasum -a 256 -c EPSourceChecksums.txt`.
