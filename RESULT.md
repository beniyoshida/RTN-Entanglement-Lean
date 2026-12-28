# Entanglement of Purification and the Entanglement Wedge Cross Section in Random Tensor Networks: A Lean Proof of Leading-Order Equality

**Beni Yoshida** · Perimeter Institute for Theoretical Physics  
Version 1.0.0 · [DOI 10.5281/zenodo.25701859](https://doi.org/10.5281/zenodo.25701859) · [GitHub repository](https://github.com/beniyoshida/EP-EW-Lean)

How much entanglement must remain across a bipartition when one is free to purify a mixed state and distribute the auxiliaries between the two sides? In the Gaussian tensor networks considered here, a cut inside the entanglement wedge determines the leading cost. The lower bound applies even when the purification is chosen after the tensors are known.

## Entanglement of purification

Let $\rho_{AB}$ be a density matrix on finite-dimensional systems. Write $\psi$ for a normalized pure state on $ABA'B'$ with $\operatorname{Tr}_{A'B'}|\psi\rangle\langle\psi|=\rho_{AB}$. Then

$$
E_P(A:B)_\rho=\inf_{A',B',\psi} S(\rho^\psi_{AA'}),
\qquad
\rho^\psi_{AA'}=\operatorname{Tr}_{BB'}|\psi\rangle\langle\psi|.
$$

Both ancillary dimensions range over all finite values. We use natural logarithms for entropy and do not assume the infimum is attained.

## Network and geometry

Fix a finite graph with positive real edge weights $w_e$ and pairwise disjoint boundary regions $A,B,C$, with $A$ and $B$ nonempty. The bulk tensors have independent complex Gaussian entries. Contract the bond indices, leaving the terminal indices open. Normalize the resulting boundary vector and trace out $C$ to obtain $\rho_{AB}$. The event in the theorem guarantees a well-defined density matrix.

At scale $D>1$ the integer bond dimensions satisfy $d_e=D^{w_e}$ exactly. Let $W$ contain $A\cup B$ and exclude $C$. Its outer cost is the sum of weights of edges with exactly one endpoint in $W$. Assume every other feasible region costs at least $g>0$ more. This fixes a unique outer wedge.

Partition $W$ into two sides containing $A$ and $B$, respectively. Only edges internal to $W$ that cross the partition contribute. With $\delta_W(Z)$ denoting these edges for the side $Z$ containing $A$, define

$$
\Gamma=\min_{\substack{A\subseteq Z\subseteq W\\ Z\cap B=\varnothing}}
\sum_{e\in\delta_W(Z)} w_e,
\qquad E_W(A:B)=\Gamma\log D.
$$

Several internal partitions may realize the minimum. In particular, the proof allows $\Gamma=0$.

## Leading-order equality

For any supplied family $D_i>1$ tending to infinity along a filter and satisfying the exact dimension law, and every $\eta>0$, there exist measurable events $G_i$ in the respective Gaussian ensembles with $\Pr_i(G_i)\to1$. For every $x\in G_i$, the reduced state is positive semidefinite with trace one and

$$
\left|\frac{E_P(A:B)_{\rho_i(x)}}{\log D_i}-\Gamma\right|\le\eta .
$$

This is the sense in which $E_P=E_W+o(\log D)$ with high probability. The two bounds hold on the same event.

## Lower bound for every purification

The deterministic step concerns any normalized purification of a finite bipartite state $\rho$. Let $d_A,d_B$ be the physical dimensions. Suppose an orthogonal projector $P$ satisfies $P\rho P=\rho$ and admits a decomposition $P=H+R$ with

$$
\rho\le\mu I,\qquad \mu\ge0,\qquad
\|R\|_{\mathrm{op}}\le\epsilon,\qquad
\|\operatorname{realign}(H)\|_{\mathrm{op}}\le h .
$$

Realignment sends $H_{ab,cd}$ to the entry indexed by $(a,c)$ and $(b,d)$. Both norms are Euclidean operator norms. For each integer $k\ge0$, put $L(m)=\lceil\log_2(m+1)\rceil$. The [deterministic entropy inequality](formalization/EPEntropyLowerBound.lean#L83) (`Schmidt.purification_entropy`) is

$$
S(AA')_\psi \ge
\left[1-L(d_A k)L(d_B k)
\left(\epsilon+9kh\sqrt{\mu}\right)\right]\log(k+1).
$$

The estimate bounds the mass of the largest $k$ Schmidt probabilities across $AA':BB'$ by controlling overlaps with rank-at-most-$k$ comparison vectors. The remaining probabilities are each at most $1/(k+1)$, so their mass gives an entropy lower bound. Grouping the weighted ancillary spectra produces the two logarithmic factors. **Neither ancillary dimension enters the bound.**

For the network, approximate isometry of the cut maps controls the support projector and $\mu$. A centered contraction supplies $H$, whose realignment is controlled by singular moments. Conditional averaging and the outer cut gap suppress the remaining contraction in ordinary operator norm. Together these estimates allow the Schmidt cutoff to be chosen so that the entropy lower bound approaches the geometric coefficient on the $\log D$ scale. The event controls the physical state and operators before any purification is chosen. The lower bound therefore survives the infimum over all purifications.

## Upper bound by an exact purification

Choose any minimizing internal cut. Assign each exposed outer bond to the side containing its endpoint in $W$. The resulting reference vector factors across $AA':BB'$ through assignments of the internal crossing indices. Its Schmidt rank is at most $\prod_{e\in\delta_W(Z)}d_e=D^\Gamma$, so its normalized entropy is at most $\Gamma\log D$.

The outside of the network affects the physical marginal. Applying the square root of the appropriately reindexed exterior Gram matrix to the inside map and normalizing gives an [exact purification](formalization/EPExactPurification.lean#L239). Cut-map flatness controls the distance to the reference vector. Entropy continuity and the dimension bound for this construction give the upper estimate. Intersecting the two good events completes the argument.

## Scope and sources

The theorem gives a leading coefficient without a finite-scale identity, bounded additive error or specified probability rate. It makes no measurability claim for $E_P$ itself. Haar tensors, rounded dimensions and degenerate outer wedges are outside the proof. The theorem requires a supplied family of exact integer dimensions. It does not establish that such families exist for arbitrary real weights.

See [`EP_eq_EW`](formalization/EPMain.lean#L89), [`EP_two_sided`](formalization/EPMain.lean#L66) and the [technical guide](FORMALIZATION.md). The accompanying physics manuscript is in preparation.

The network infrastructure comes from Christopher Akers, Thomas Faulkner, Simon Lin and Pratik Rath, [*Lean Proofs for Reflected Entropy in Random Tensor Networks IV: The Final Summit*, v0.1.0](https://doi.org/10.5281/zenodo.25301378) and the corresponding [physics paper](https://arxiv.org/abs/2612.27376).
