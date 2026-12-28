# Inspecting the EP theorem

The starting point is [EPMain.lean](formalization/EPMain.lean), lines 66 and 89. The exact signatures appear below. The [recorded output](EPFinalStatements.txt) also contains the elaborated definitions and ten intermediate theorem signatures. EP names below are relative to `EntanglementOfPurification` unless fully qualified.

## Translating the statement

| Mathematical object | Lean representation |
| --- | --- |
| Finite graph | `V` and `E` with `Fintype` and endpoint map `a : E → V × V`. Edge labels are summed individually. |
| Feasible outer region $W$ | `centerMask U` is the Boolean indicator of `U`. `outerBoundary A B C` pins $A\cup B$ inside and $C$ outside. The gap compares every other feasible Boolean labeling. |
| Internal cross section $\Gamma$ | `ReflectedEntropy.NetworkFiniteOptimization.internalMinimum a w A B (centerMask U)`. The partition must put $A$ and $B$ on opposite sides. An edge contributes only if both endpoints lie inside $W$ and the partition separates them. |
| Scale and dimensions | `D : I → ℝ`, `dim : I → E → ℕ`, real power in `hd`. The positive weights may be real, subject to the exact law at every index. |
| Random sample | `Lemma4.Sample a (dim i)` under `ReflectedEntropy.TensorNetworkWick.tensorEnsemble`. Each complex coordinate has two real components. The product measure supplies the vertex tensors. Boundary indices are open in the contraction. |
| Output state | `Lemma4.fullAB` in [EPWedgeState.lean](formalization/EPWedgeState.lean) forms `boundaryMatrix`, applies `TensorScaling.normalizedBoundaryDensity` and traces out $C$ with `partialTraceRight`. Division is total in Lean. The event conclusion guarantees trace one. |

For the geometry see [boundary pins](formalization/NetworkComponentGeometry.lean), [internal cost](formalization/RegionRestriction.lean) and [minimum and specification](formalization/NetworkFiniteOptimization.lean). The graph and weights stay fixed. The filter `l` allows a sequence or a more general family. In particular one may take the natural numbers with `atTop`. The theorem states a limit of probabilities for varying sample spaces, without a coupling across scales. For each positive tolerance there is a family of measurable sets. The estimate holds for *every* sample in those sets. No claim concerns the measurability of the set defined directly by the EP inequality.

## Purification conventions

In [EPEntanglementOfPurification.lean](formalization/EPEntanglementOfPurification.lean), `achievable` (line 44) ranges independently over $m,n\in\mathbb N$ and matrices $M$ with columns indexed by $\mathrm{Fin}(m)\times\mathrm{Fin}(n)$. It requires $\|M\|_F^2=1$ and $MM^\dagger=\rho$. The ancillary density in this convention is $(M^\dagger M)^T$. For the entropy one first reshapes

$$
K_{(a,a'),(b,b')}=M_{(a,b),(a',b')},\qquad \rho_{AA'}=KK^\dagger.
$$

These are `Schmidt.cutMatrix` and `Schmidt.aaMarginal` in [EPSchmidtTruncation.lean](formalization/EPSchmidtTruncation.lean). The objective is $-\mathrm{Tr}(\rho_{AA'}\log\rho_{AA'})$ with the zero eigenvalue contribution zero. `EP` (line 50) is real `sInf`. For density matrices the set is nonempty and bounded below by zero. `transport_fin` preserves the norm, physical Gram and entropy under independent relabelings of any two finite ancillary spaces. The lower bound can therefore use finite ordinals and the upper witness can use the actual exposed indices. No ancillary cutoff or attainment hypothesis enters the optimization.

## Dependency guide

The [module table](README.md) covers all 25 additions. The following checkpoints explain how to read their interfaces.

### Deterministic lower bound

[EPOverlap.lean](formalization/EPOverlap.lean) combines the projection and realignment estimates in `Overlap.rank_k_overlap`. Weighted ancillary matrices have ranks controlled by the physical dimensions and the comparison rank. Spectral grouping bounds the number of terms independently of the ambient ancillary dimensions. [EPEntropyLowerBound.lean](formalization/EPEntropyLowerBound.lean) applies the overlap bound to the leading Schmidt vectors of a general purification.

Specifically, let $P$ be an orthogonal projector supporting $\rho$, with $P=H+R$, $\rho\le\mu I$, $\mu\ge0$, $\|R\|_{\rm op}\le\epsilon$ and $\|\mathrm{realign}(H)\|_{\rm op}\le h$. Both norms are Euclidean operator norms. Only $H$ is realigned. Put $L(m)=\lceil\log_2(m+1)\rceil$. For each natural $k$, `Schmidt.purification_entropy` gives

$$
S(AA')\ge [1-L(d_A k)L(d_B k)(\epsilon+9kh\sqrt{\mu})]\log(k+1).
$$

Here $d_A,d_B$ count physical basis states. The binary logarithm counts blocks, while the entropy uses the natural logarithm.

### Producing the bounds on the network

[EPWedgeAverage.lean](formalization/EPWedgeAverage.lean) uses deterministic bond normalization, so the wedge matrix $Q$ has expected trace one. This differs from the sample normalization of `fullAB`. `QJ` averages over the complement of $J$ **before** taking powers. For a proper subset, each positive height level omits a common bulk vertex. Extending that cut to the original graph recovers its cost and gives the full outer gap. Replica moments, Markov's inequality and inclusion-exclusion yield `Lemma4.original_wedge_suppression` on the original ensemble.

[EPWedgeCandidate.lean](formalization/EPWedgeCandidate.lean) identifies the centered coefficient after boundary transport. The inherited `CandidateNetworkMoment.candidate_integer_moment_upper` controls this coefficient. With $c=D^{\mathrm{cost}(W)}$, `Lemma4.dominantH_suppression` controls the realignment of $H=cQ_{\rm cen}$ in grouped coordinates. [EPSupportProjector.lean](formalization/EPSupportProjector.lean) and `Lemma4.support_decomposition` turn two cut-map flatness bounds into support and spectral control for the actual normalized state. [EPLowerEvents.lean](formalization/EPLowerEvents.lean) constructs the common event. [EPLowerRates.lean](formalization/EPLowerRates.lean) controls the losses and [EPLowerBound.lean](formalization/EPLowerBound.lean) proves `Lower.uniform_lower`. All purifications are covered by the same event at each scale.

### Upper witness and conclusion

[EPGeometricRank.lean](formalization/EPGeometricRank.lean) factors the reshaped inside map through assignments on the internal crossing edges. For a minimizing cut the product of these dimensions is $D^\Gamma$. This gives the reference entropy bound after normalization. [EPExactPurification.lean](formalization/EPExactPurification.lean) uses the square root of the reindexed exterior Gram in the coefficient convention to correct the inside map. `Upper.exact_purification` gives the exact marginal and a Frobenius distance at most $2t$ under the two flatness inequalities with $0\le t<1$. [EPUpperBound.lean](formalization/EPUpperBound.lean) combines continuity, dimension growth and polynomial flatness in `Upper.uniform_upper`.

`certifies_le_EP` and `attainable_EP_le` are the two infimum bridges. The intersection of the lower and upper events still has probability tending to one. `normalized_iff` divides by the positive $\log D$, so no division by $\Gamma$ occurs. The theorem includes $\Gamma=0$. Neither an order-one error bound nor a statement for arbitrary bond rounding follows.

## Verification boundary

[verify_ep.sh](verify_ep.sh) checks the two active inventories, package revision and toolchain. The inherited objects and the dependency cache must already exist. Each run compiles the 25 EP files in order with `--trust=0 -DwarningAsError=true` and checks the new import paths. [EPFinalAudit.lean](EPFinalAudit.lean) traverses safe roots by originating module, including private and generated constants. It rejects unexpected axioms and unsafe dependencies and checks selected dependencies of the final theorem. It lists compiler artifacts separately.

The [baseline report](EPFinalVerification.txt) records 1,054 safe declarations and 55,947 reachable constants. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. This checks the formal dependencies subject to the Lean kernel and imported environment. It does not authenticate binaries, prove that the definitions model every intended physical convention, or verify a separate manuscript. The [Linux verification record](VERIFICATION.md) covers a separate clean build and comparison of exported statements. Follow the [build instructions](README.md) for a fresh verification.

## Exact Lean output

The following is the final section of `EPFinalStatements.txt`, including both axiom reports.

```lean
EntanglementOfPurification.EP_two_sided.{u_1, u_2, u_3} {V : Type u_1} {E : Type u_2} [Fintype V] [Fintype E]
  (a : E → V × V) (w : E → ℝ) (A B C U : Finset V)
  (hu :
    ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible
      (ReflectedEntropy.NetworkComponentGeometry.outerBoundary A B C)
      (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U))
  (g : ℝ) (hw : ∀ (e : E), 0 < w e) (hg : 0 < g)
  (gap :
    ∀ (T : V → Bool),
      ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible
          (ReflectedEntropy.NetworkComponentGeometry.outerBoundary A B C) T →
        T ≠ ReflectedEntropy.UnequalReplicaEnsemble.centerMask U →
          ReflectedEntropy.Triway.cutCost a w (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U) + g ≤
            ReflectedEntropy.Triway.cutCost a w T)
  {I : Type u_3} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ) (hD : ∀ (i : I), 1 < D i)
  (ht : Filter.Tendsto D l Filter.atTop) (hd : ∀ (i : I) (e : E), ↑(dim i e) = D i ^ w e) (hab : Disjoint A B)
  (habc : Disjoint (A ∪ B) C) (ha : A.Nonempty) (hb : B.Nonempty) (η : ℝ) (hη : 0 < η) :
  ∃ G,
    (∀ (i : I), MeasurableSet (G i)) ∧
      Filter.Tendsto
          (fun i =>
            (ReflectedEntropy.TensorNetworkWick.tensorEnsemble
                  (ReflectedEntropy.TensorContractions.LocalIndex a (dim i))).real
              (G i))
          l (nhds 1) ∧
        ∀ (i : I),
          ∀ x ∈ G i,
            let ρ := EntanglementOfPurification.Lemma4.fullAB a (dim i) A B C x;
            ρ.PosSemidef ∧
              ρ.trace = 1 ∧
                (ReflectedEntropy.NetworkFiniteOptimization.internalMinimum a w A B
                          (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U) -
                        η) *
                      Real.log (D i) ≤
                    EntanglementOfPurification.EP ρ ∧
                  EntanglementOfPurification.EP ρ ≤
                      (ReflectedEntropy.NetworkFiniteOptimization.internalMinimum a w A B
                            (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U) +
                          η) *
                        Real.log (D i) ∧
                    |EntanglementOfPurification.EP ρ / Real.log (D i) -
                          ReflectedEntropy.NetworkFiniteOptimization.internalMinimum a w A B
                            (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U)| ≤
                      η
'EntanglementOfPurification.EP_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
EntanglementOfPurification.EP_eq_EW.{u_1, u_2, u_3} {V : Type u_1} {E : Type u_2} [Fintype V] [Fintype E]
  (a : E → V × V) (w : E → ℝ) (A B C U : Finset V)
  (hu :
    ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible
      (ReflectedEntropy.NetworkComponentGeometry.outerBoundary A B C)
      (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U))
  (g : ℝ) (hw : ∀ (e : E), 0 < w e) (hg : 0 < g)
  (gap :
    ∀ (T : V → Bool),
      ReflectedEntropy.FiniteCutGap.BooleanBoundaryFeasible
          (ReflectedEntropy.NetworkComponentGeometry.outerBoundary A B C) T →
        T ≠ ReflectedEntropy.UnequalReplicaEnsemble.centerMask U →
          ReflectedEntropy.Triway.cutCost a w (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U) + g ≤
            ReflectedEntropy.Triway.cutCost a w T)
  {I : Type u_3} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ) (hD : ∀ (i : I), 1 < D i)
  (ht : Filter.Tendsto D l Filter.atTop) (hd : ∀ (i : I) (e : E), ↑(dim i e) = D i ^ w e) (hab : Disjoint A B)
  (habc : Disjoint (A ∪ B) C) (ha : A.Nonempty) (hb : B.Nonempty) (η : ℝ) (hη : 0 < η) :
  ∃ G,
    (∀ (i : I), MeasurableSet (G i)) ∧
      Filter.Tendsto
          (fun i =>
            (ReflectedEntropy.TensorNetworkWick.tensorEnsemble
                  (ReflectedEntropy.TensorContractions.LocalIndex a (dim i))).real
              (G i))
          l (nhds 1) ∧
        ∀ (i : I),
          ∀ x ∈ G i,
            let ρ := EntanglementOfPurification.Lemma4.fullAB a (dim i) A B C x;
            ρ.PosSemidef ∧
              ρ.trace = 1 ∧
                |EntanglementOfPurification.EP ρ / Real.log (D i) -
                      ReflectedEntropy.NetworkFiniteOptimization.internalMinimum a w A B
                        (ReflectedEntropy.UnequalReplicaEnsemble.centerMask U)| ≤
                  η
'EntanglementOfPurification.EP_eq_EW' depends on axioms: [propext, Classical.choice, Quot.sound]
```
