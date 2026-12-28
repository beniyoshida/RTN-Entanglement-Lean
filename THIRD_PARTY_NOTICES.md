# Provenance and third-party notices

## Reflected Entropy IV

Christopher Akers, Thomas Faulkner, Simon Lin and Pratik Rath,
[Lean Proofs for Reflected Entropy in Random Tensor Networks IV: The Final Summit](https://doi.org/10.5281/zenodo.25301378), version 0.1.0. See the [physics paper](https://arxiv.org/abs/2612.27376), [original README](README_UPSTREAM.md), [guide](PROOF-GUIDE.md) and [module overview](formalization/README.md).

The [DataCite record](https://api.datacite.org/dois/10.5281/zenodo.25301378) lists [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) for this version. The archive README directs readers to the record. There is no separate general upstream license file in the archive. The author order here follows the upstream README. DataCite lists Akers, Rath, Faulkner and Lin. The [legal text](LICENSES/CC-BY-4.0.txt) is included. Attribution does not imply endorsement.

## File inventory and changes

The [Zenodo source ZIP](https://zenodo.org/records/25301378/files/ReflectedEntropy-IV-Lean-0.1.0.zip) had SHA-256 `f348d6e38921c09fdd371497edbd25515f0407ccacdfed74b6226641d30c128a`. Its 312 files matched the EP baseline before packaging. The verified EP ZIP, `EP-EW-Lean-v1.0.zip`, had SHA-256 `a686f9c71851d09d5f0e53d1bd6ad92f882372f972a6da9d372d98c52720efd1`.

| Inventory | Treatment |
| --- | --- |
| 310 upstream files other than the root README and manifest | Same paths and bytes, including all 291 Lean files and the files listed below |
| Upstream `README.md` | Unchanged bytes at [README_UPSTREAM.md](README_UPSTREAM.md) |
| Upstream `SHA256SUMS` | Unchanged at [upstream/SHA256SUMS](upstream/SHA256SUMS). The [active copy](SHA256SUMS) substitutes only `README_UPSTREAM.md` for `README.md`, with identical hashes |
| [25 EP Lean sources](EPSourceChecksums.txt) | Added in the EP development and preserved byte for byte |
| Other EP baseline additions | `EPSourceChecksums.txt`, `README_EP.md`, `EPFinalAudit.lean`, `verify_ep.sh`, `EPFinalVerification.txt`, `EPFinalStatements.txt` and `formalization/lake-manifest.json` |
| Publication additions | New root README, research summary, formalization guide, citation, changelog, notices, licensing schedule, two license texts, Linux verification record and ignore rules |

Use `shasum -a 256 -c SHA256SUMS` at the root. To check the archived record directly with the same path mapping, run

```bash
sed 's/  README\.md$/  README_UPSTREAM.md/' upstream/SHA256SUMS | shasum -a 256 -c -
```

The older build records and logs document the upstream release. Its standalone audit scripts expect the original source inventory and can overwrite recorded artifacts. Use the root README for this combined project. The inherited Lake package name and version identify that library.

## Separately licensed components

- [EntropyContinuity.lean](formalization/EntropyContinuity.lean) credits the QICLean contributors, copyright 2026, for the `trace_mul_spectral_eq` calculation adapted from [TraceHolder.lean](https://github.com/LionSR/QICLean/blob/main/QICLean/Analysis/TraceHolder.lean). Its header describes the Lean port, renaming, namespace and sum changes and distinguishes the remaining arguments.
- [GramTraceDistance.lean](formalization/GramTraceDistance.lean) retains its Apache-2.0 notice and credits the QICLean contributors, copyright 2026, for the strengthened eigenbasis rotation argument from [ConditionalMovement/EntropyContinuity.lean](https://github.com/LionSR/QICLean/blob/main/QICLean/Entropy/ConditionalMovement/EntropyContinuity.lean). Its header identifies the earlier [openai/math source](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/MathematicalPhysics/PEPSMove/EntropyContinuity.lean) under Apache-2.0 and details the changes made upstream.
- The original [QICLean license](formalization/QICLean-LICENSE) and both file headers are unchanged. The CC BY record does not replace separate licenses. Lean, Mathlib and transitive packages are external dependencies with their own terms. Their sources and binaries are excluded.

## EP additions

The [licensing schedule](LICENSE) distinguishes independent EP contributions from inherited material. The standard texts come from [Apache](https://www.apache.org/licenses/LICENSE-2.0.txt) and [Creative Commons](https://creativecommons.org/licenses/by/4.0/legalcode.txt). The EP modules use the reflected entropy library, including [replica sewing](formalization/NetworkReplicaSewing.lean). [EPFinalAudit.lean](EPFinalAudit.lean) follows the traversal approach in the upstream [AxiomAudit.lean](formalization/AxiomAudit.lean). The original QICLean references to the main branch are preserved as supplied.

## EF additions in the combined release

The [14 EF modules](EFSourceChecksums.txt), [audit](EFFinalAudit.lean), exported statements and macOS record come from the review archive with SHA-256 `8046663e685a1c40b507e5efae037f57f50de373fa59a3175efc88541de136fd`. The EF audit adapts the EP audit. The EF argument uses the EP matrix, state and normalization results and the upstream Wick and reflected entropy theorems. The [original EF verifier](records/verify_ef.sh) is retained for provenance. The root version accepts an isolated EP output directory. See [CHECKS.md](CHECKS.md) for the combined procedure. The schedule in [LICENSE](LICENSE) extends the prior treatment of original contributions to the EF additions, subject to author approval before publication.
