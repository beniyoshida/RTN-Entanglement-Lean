# Analytic continuation audit for triway cuts

The finite graph theorem in [Akers, Faulkner, Lin and Rath, arXiv 2409.17218v2](https://arxiv.org/html/2409.17218v2) is a suitable target for formalization. Lemma 32 in Appendix B.3 is false as stated. The counterexample below concerns that auxiliary lemma; it does not disprove Theorem 1. A replacement mathematical proof is now written in [lemma32_repair.tex](lemma32_repair.tex), under the paper's fixed-graph, flat-bond and unique outer-cut hypotheses. The associated Lean development now checks the actual Gaussian tensor-network realization, half-cut moments, physical effective factor and spectral concentration. The direct repaired route has end-to-end entropy theorems for fixed real `m > 0`, `n > 1` and the separate von Neumann endpoint; see [the exact verified scope](theorem_status.md).

## Reading this historical audit

The analysis below concerns Part III and the earlier proof of the leading limits. The December revision also proves bounded additive errors and the joint right limit at one. Its Rényi theorem uses the open cut in [WedgeGeometric.lean](WedgeGeometric.lean). The [current proof guide](README.md) gives the exact scope and the new audit records.

## Scope of the published result

Theorem 1 gives the leading ensemble mean of the physical reflected Rényi entropy for integer $n>1$, assuming a unique $AB:C$ minimum cut and a unique tension weighted triway cut. Section 5 and Appendix B.3 address the passage from even integer purification index $m$ to the square root purification $m=1$. The passage to noninteger $n$, including the entropy at $n=1$, is explicitly left as an extrapolation in the introduction and discussion. See [Section 5 and Appendix B.3](https://arxiv.org/html/2409.17218v2#S5).

The method of moments in Section 5 is substantive. Integer replica data alone do not justify continuing the leading saddle after taking the large bond dimension limit. In particular, the rescaled positive measure lacks a controlled zeroth moment, so uniform polynomial approximation of the square root must be accompanied by control of its contribution near zero.

## Counterexample to Lemma 32

Write $C_f=\|\mathfrak F(f')\|_{L^1}<\infty$. Lemma 32, Eq. (B.122), asserts

\[
\left|\langle\eta_1,f(\log\rho+\log\Lambda)\eta_2\rangle\right|
\le C_f\left\|\rho-\frac{\pi_\rho}{\Lambda}\right\|_1,
\qquad \Lambda=\operatorname{Tr}\pi_\rho,
\]

for arbitrary normalized vectors and the specified nonnegative smooth functions $f$. The following is an independent counterexample to that assertion.

Fix a nonzero admissible $f$ and $t_0<0$ with $f(t_0)>0$, and set $\varepsilon=e^{t_0}\in(0,1)$. For each integer $\Lambda\ge2$, take

\[
\rho_\Lambda=\operatorname{diag}\left(
\frac{\varepsilon}{\Lambda},
\underbrace{\frac{1-\varepsilon/\Lambda}{\Lambda-1},\ldots,
\frac{1-\varepsilon/\Lambda}{\Lambda-1}}_{\Lambda-1\text{ entries}}
\right),
\qquad \eta_1=\eta_2=e_1.
\]

This is a full rank positive density matrix, with support projection $I_\Lambda$. Its first eigenvalue is below $1/\Lambda$, and each remaining eigenvalue exceeds $1/\Lambda$. Therefore

\[
\left\|\rho_\Lambda-I_\Lambda/\Lambda\right\|_1
=\frac{2(1-\varepsilon)}{\Lambda},
\qquad
\left|\langle e_1,f(\log\rho_\Lambda+\log\Lambda)e_1\rangle\right|
=f(t_0)>0.
\]

The proposed right hand side tends to zero as $\Lambda\to\infty$, while the left hand side is fixed. Thus Eq. (B.122) cannot hold uniformly in rank. The counterexample also applies when $f$ obeys the additional cutoff conditions used later in the appendix: one may fix a smooth cutoff equal to one sufficiently far below zero, zero above zero, with a transition wide enough to make $C_f<1/2$, and then choose $t_0$ in its plateau.

These formulas occur in the printed PDF on page 76, PDF page 77. Visual inspection confirms that the issue is present in the PDF and is not an omission in arXiv HTML conversion. The inspected source is [Part III, version 2](https://arxiv.org/pdf/2409.17218v2).

## The invalid estimate and the needed replacement

The last inequality of Eq. (B.126) replaces a difference of logarithmic eigenvalues by the trace distance between density matrices. The elementary estimate actually gives

\[
|e^{is\log\lambda}-e^{is\log\lambda'}|
\le |s|\,|\log\lambda-\log\lambda'|.
\]

It does not give the same expression with $|\lambda-\lambda'|$. The logarithm has no uniform Lipschitz constant at zero. Adding a factor that grows with rank, or assuming a positive lower bound on eigenvalues, changes the subsequent large dimension estimates and needs a new argument.

The application following Eq. (B.138) uses particular vectors built from $\varrho^{1/2}$, the replica twist, and a maximally entangled vector. The counterexample uses arbitrary vectors allowed by Lemma 32; it does not prove that every bound exploiting those particular vectors is false. Their normalization alone is insufficient, because the counterexample vectors are normalized too. A repair must use their additional spectral weighting or replace this argument with stronger concentration.

For comparison, spectral weighting can make related estimates valid. For a fixed cutoff $f$, the finite constant

\[
K_f=\sup_{0<x<1}\frac{x f(\log x)}{1-x}
\]

gives, for any full rank density matrix of rank $\Lambda$,

\[
0\le\operatorname{Tr}[\rho f(\log(\Lambda\rho))]
\le\frac{K_f}{2}\|\rho-I_\Lambda/\Lambda\|_1.
\]

This follows eigenvalue by eigenvalue from $x f(\log x)\le K_f(1-x)$ below one and $f=0$ above one. This weighted scalar bound alone does not supply the Appendix B.3 argument. The separate repair note instead proves relative spectral flatness and directly compares the normalized reflected moments.

Two lesser bookkeeping points also need explicit statements in a formal proof: the variance of a finite polynomial in moments contains covariances, unlike the displayed expression in Eq. (B.111); and the factor $\hat\lambda$ in Eq. (B.121) should be tracked through Eqs. (B.139) to (B.141), where the printed integral becomes a zeroth moment. Fixed degree covariance bounds can address the former, while the latter appears to require restoring the first moment factor.

## Relation to the proposed real index extension

The existing local real replica draft supplies a direct route for each fixed real $m>0,n>1$. An independent continuation audit supports its unequal-block partition estimate and noncancelling mixed correlation under the stated unique outer cut, positive capacities, and anchored active components. Its general arguments are supplemented by exact finite diagnostics; the diagnostics alone are not proofs. The small-ball step now uses only the real scalar correlation $Y=\operatorname{Re}\langle\mathcal R(P_J),Z_U\rangle_F$. A uniform mean-relative scalar Gaussian small-ball modulus, rather than the sharp Carbery–Wright rate or a Banach-valued theorem, suffices. [GaussianPolynomialSmallBall.lean](GaussianPolynomialSmallBall.lean) proves this modulus for every fixed degree, uniformly in all finite coordinate counts and coefficients. The proof uses genuine Gaussian finite-difference laws, all-degree multilinear estimates, and Hermite truncation, following [Lovett's elementary route](https://eccc.weizmann.ac.il/report/2010/182/download). The draft handles $n=1$ separately using a comparison state, a reflected rank bound, a purity bound, and entropy continuity; this avoids differentiating a limiting replica formula.

The Lean development checks the actual finite-spectrum entire function and its local logarithm branch, including analytic removal of the singularity at one with the von Neumann value; real measure interpolation; rank/Frobenius interpolation; the scalar dual exponents; region restriction; finite-partition contraction; the refined singleton permutation metric, its graph cost and scalar equality rigidity; the anchored canonical lift; and transfer through a smaller norm approximation error. It also proves the logarithmic exponent for an actual bounded-degree Gaussian polynomial scalar witness from its mean lower bound, pairing inequality and upper witness/primal moments, with Gaussian small-ball control proved internally. Entropy probability and mean absolute transfer are assembled under their stated inputs. Tensor rescaling invariance is proved for explicit finite contractions. The final ordinary-network theorems now identify and discharge these inputs for the actual random network, including primary moments, physical normalization and the independently defined canonical bulk Haar law. No Carbery–Wright assumption or project axiom occurs in the new Gaussian small-ball theorems. See the [current formalization status](README.md).

The draft assumes a fixed finite ordinary graph, independent Haar tensors, flat bonds, and a strictly positive outer cut gap. It permits changes of the optimizing triway cut, so the limiting exponent can have corners. It does not establish a uniform limit when indices vary with bond dimension, when the outer cut gap closes, or when graph size grows. Interpolating individual affine component exponents before minimizing is a crucial part of its proposal; interpolating the already minimized integer answers would not settle changes of optimizer between integers.

The separate weighted two tensor program supplies exact finite regulator continuation identities and proposes control of an exterior planar limit at fixed finite internal spectrum. Its bounds can grow with internal rank. Consequently it does not yet justify a simultaneous semiclassical limit, a general coherent five area continuation near all transitions, or term by term continuation of approximate gravitational saddles.

The replacement proves, for every fixed integer $n\ge2$, that $Q_1/Q_2\to1$ and that the corresponding reflected entropies differ by $o(1)$ in probability and in mean. It also covers each fixed real purification index $m>0$. The positive outer-cut gap yields the centered high-moment estimate through a derangement/coarea argument, removing the cutoff and polynomial approximation from this passage. This does not continue the reflected R\'enyi index $n$ away from integers.

The final application to the physical network is now Lean proved. [OrdinaryNetworkEntropy.lean](OrdinaryNetworkEntropy.lean) discharges the actual primary Taylor moment, cut-factor construction and flatness, dual correlation, scalar anti-concentration and physical Gaussian/Haar normalization for every fixed real `m > 0`, `n > 1`. [NetworkTriwayEnvelope.lean](NetworkTriwayEnvelope.lean) identifies the nested objective with the actual weighted triway minimum. [OrdinaryNetworkVonNeumann.lean](OrdinaryNetworkVonNeumann.lean) separately proves the physical endpoint from the actual centered fourth moment, rank, normalization and entropy continuity. Each theorem gives convergence in probability and mean absolute error under only its stated ordinary graph, unique outer-cut and flat-bond hypotheses. The direct route proves the entropy conclusion without reproducing every intermediate statement of the original Theorem 4 optimization chain. See [the verified scope](theorem_status.md) and [build certificate](verification_summary.json).

## Independent canonical proof, 12 October 2026

The new [`CanonicalNetworkVonNeumann.canonical_network_vonNeumann_limit`](CanonicalNetworkVonNeumann.lean) proves the actual `m=n=1` Gaussian and Haar entropy limits from graph hypotheses alone, independently of the general-index endpoint. [CanonicalTwoCopy.lean](CanonicalTwoCopy.lean) computes the exact mean trace and Boolean-cut purity sum; [CanonicalSqrtComparison.lean](CanonicalSqrtComparison.lean) converts the purity defect and support rank into square-root approximation. [CanonicalPhysicalObservable.lean](CanonicalPhysicalObservable.lean) identifies the normalized physical observable. The centered fourth moment, rank bound and entropy continuity then yield probability and mean absolute convergence. The final dependency audit checks that this route uses no high-Gram flatness, support-preserving Taylor approximation, general-index moment interpolation or dimension-uniform small-ball estimates. Basic polynomial integrability and Gaussian polynomial null sets remain. The longer general-index proof and the general-m endpoint remain separately verified.


## Centering-first candidate results, 20 October 2026

The reorganized draft's candidate entropy corollary is now a separate actual-network theorem, not an assumed effective model: [`CandidateNetworkEntropy.lean`](CandidateNetworkEntropy.lean) proves all fixed finite positive indices from integer Wick moments, an attained internal cut, a rank bound and the same dimension-uniform Gaussian small-ball theorem. Rényi monotonicity supplies real indices without a continuation argument. The final statement gives probability and mean absolute convergence under graph data alone, without outer-cut optimality or uniqueness.

[`CandidateChannelOrthogonality.lean`](CandidateChannelOrthogonality.lean) proves averaged cross-Gram orthogonality for actual distinct Gaussian-centered components. [`CandidateEffectiveDescription.lean`](CandidateEffectiveDescription.lean) checks the auxiliary flat-sector finite-spectrum identities and the positive-mixture block purification. [`CandidateMixtureBound.lean`](CandidateMixtureBound.lean) supplies normalized mean trace distance from the true squared purification error and normalization variance; [`CandidateNetworkMixture.lean`](CandidateNetworkMixture.lean) discharges those quantities from actual Gaussian network estimates and a geometric cut gap. A physical direct-sum interpretation, samplewise orthogonality and exactly flat candidate spectra at finite dimension are not asserted.
