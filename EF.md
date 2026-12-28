# Entanglement of formation and the three-way cut

The argument has two parts. First, replace optimization over ensembles by a single operator norm. Then bound that norm with a replica calculation. The Rényi-2 reflected entropy enters only after the geometric bound has been proved.

## One operator for all decompositions

Write the unnormalized boundary amplitude as $X:C\to A\otimes B$ and set

$$
Z=\operatorname{Tr}(XX^\dagger),\qquad
\rho=XX^\dagger/Z,\qquad
K=(X\otimes X)^\dagger F_A(X\otimes X),
$$

where $F_A$ swaps the two copies of $A$. For any nonzero $X$, [EF_lower_bound](formalization/EFDeterministic.lean) gives

$$
E_F(\rho)\geq -\log\lVert K\rVert_{\rm op}
-2\log\left(\frac{\operatorname{rank}X}{Z}\right).
$$

To see why the rank appears, consider any finite decomposition into unit vectors $\psi_i$ with probabilities $p_i$. Choose $z_i=X^+\psi_i$ using the inverse on the support. Then $Xz_i=\psi_i$ for every positive-weight term and

$$
\sum_i p_i\lVert z_i\rVert^2
=\operatorname{Tr}(X^+\rho (X^+)^\dagger)
=\frac{\operatorname{rank}X}{Z}.
$$

The swap identity bounds each reduced purity by $\lVert K\rVert_{\rm op}\lVert z_i\rVert^4$. The von Neumann entropy dominates minus the logarithm of the purity. Averaging and applying Jensen's inequality gives the displayed bound. Only the ensemble average of the squared preimage norm matters. Individual preimages can be large.

Lean sources · [Ensembles](formalization/EFFormation.lean) · [Swap](formalization/EFSwap.lean) · [Preimages](formalization/EFPreimage.lean) · [Entropy estimate](formalization/EFDeterministic.lean)

## Two cut costs from a single permutation

For even $r\geq 2$, expand $\operatorname{Tr}(K^r)$ by Wick contraction. At every vertex the permutation acts on $2r$ slots arranged in $r$ ordered pairs. The three boundary permutations swap within each pair at $A$, fix all slots at $B$, and cyclically advance the pairs at $C$.

For a slot $i$ in block $b(i)$, assign label $B$ if it is fixed, $A$ if it moves inside the block and $C$ if it changes block. In addition define

$$
H(p)=\sum_i\operatorname{sgn}(b(p(i))-b(i)).
$$

The key estimate charges both quantities against the same edge. With $M(p,q)$ the number of slots whose labels differ and $d$ the transposition distance,

$$
M(p,q)+|H(p)-H(q)|\leq 2d(p,q).
$$

The [rounding lemma](formalization/EFPermutationRounding.lean) checks a single transposition and then uses the triangle inequality. Each slot now defines a feasible three-way cut of cost at least $T$. The heights on $A,B,C$ are $0,0,2(r-2)$, respectively. Every intermediate integer level separates $A\cup B$ from $C$ and costs at least $\gamma$. Summing over edges and dividing by two yields the [energy bound](formalization/EFTriwayEnergy.lean)

$$
\mathcal E\geq rT+(r-2)\gamma.
$$

The signed height supplies the extra outer-cut term. Counting label disagreements alone would give only $rT$.

## Returning to the state

Put $Q=\prod_e d_e$. The [replica identity](formalization/EFReplicaIdentity.lean), [graph contraction](formalization/EFGraphReplica.lean) and [Gaussian calculation](formalization/EFGaussianMoment.lean) give

$$
\mathbb E\operatorname{Tr}(K^r)
\leq Q^{2r} ((2r)!)^{|V|} D^{-rT-(r-2)\gamma}.
$$

Since $K$ is Hermitian and $r$ is even, its operator norm to power $r$ is bounded by this trace before averaging. For fixed $\xi>0$, [Markov's inequality](formalization/EFOperatorTail.lean) gives

$$
\lVert K\rVert_{\rm op}\leq Q^2 D^{-(T+\gamma)+2\gamma/r+\xi}
$$

except on a set of probability at most $((2r)!)^{|V|}D^{-r\xi}$. The [normalization and rank estimates](formalization/EFNormalization.lean) give $Z\geq Q/4$ with high probability and $\operatorname{rank}X\leq D^\gamma$. The factors of $Q$ cancel in the [deterministic substitution](formalization/EFLowerBound.lean), leaving

$$
E_F(\rho)\geq (T-\gamma-2\gamma/r-\xi)\log D-2\log 4.
$$

Choose a sufficiently large fixed even $r$, then small $\xi$, then take $D$ large. This order keeps the factorial independent of $D$. The result is [EF_geometric](formalization/EFGeometric.lean).

## Reflected entropy on the same sample

[EFMain](formalization/EFMain.lean) identifies the realignment of $\sqrt{\rho}$ with the canonical purification used in the inherited theorem. At Rényi order two the inherited cut convention counts twice the equal-tension cost $T$. The reflected entropy therefore has leading coefficient $2(T-\gamma)$. The proof transports the scalar Gaussian estimate to the tensor ensemble and restricts the geometric good event so that both estimates concern the same reduced state. Splitting the tolerance between the two estimates gives [EF_ge_half_SR2](EFFinalStatements.txt).
