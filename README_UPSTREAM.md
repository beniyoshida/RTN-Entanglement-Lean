# Reflected Entropy in Random Tensor Networks IV
## Lean proofs and verification records · 0.1.0

This is the companion software for *Reflected Entropy in Random Tensor Networks IV: The Final Summit* by Chris Akers, Thomas Faulkner, Simon Lin and Pratik Rath. It contains the proofs of the physical entropy bounds, the joint limit near Rényi index one, and the Gaussian candidate-wedge result. The paper uses the canonical purification. The physical results also cover any fixed positive purification power.

**To read the statements without installing Lean**, start with the [translation guide](PROOF-GUIDE.md) and [Lean's printed statements and definitions](STATEMENTS.txt). The [project overview](formalization/README.md) identifies the source modules. The revised entropy proof starts with the files named `Wedge…`. The archive retains earlier proof routes because the full project imports and checks them.

**To reproduce the checks**, use an extracted copy. The scripts replace the generated audit files in that copy. Verify checksums first, from the directory containing this README.

```bash
shasum -a 256 -c SHA256SUMS
```

Linux users can also run `sha256sum -c SHA256SUMS`. For the standard build, install [elan](https://github.com/leanprover/elan), Git, Bash and Python 3. Lean and mathlib are pinned to v4.19.0. The first two commands need network access unless the dependencies are already present.

```bash
cd formalization
lake update
lake exe cache get
lake build
```

To regenerate the project log and both audits, run these commands in `formalization/` with Python assertions enabled. The first command compiles the project files again. See the [project instructions](formalization/README.md) for existing toolchain or cache paths.

```bash
bash check.sh
python3 audit_verification.py
python3 audit_dependencies.py
```

To inspect the five key theorem types and 61 definitions after building, use

```bash
lake env lean --trust=0 --stdin < ../ReadStatements.lean.txt > ../my-statements.txt
diff -u ../STATEMENTS.txt ../my-statements.txt
```

The query is stored with a `.txt` suffix so that it is separate from the source set. All paths in the [table of sources](formalization/README.md) start inside `formalization/`. The source package excludes toolchain binaries, project build products and dependency caches.

## Recorded run

The run on 14 December 2026 used Lean 4.19.0 on Apple silicon. All 291 project modules were compiled into an empty project build directory in dependency order, with independent modules compiled concurrently. The combined log follows the order in `check.sh`. It matches the previous verification log byte for byte. The run reused the external mathlib and dependency cache. The 6,309 mathlib source and configuration files compared against the [v4.19.0 source](https://github.com/leanprover-community/mathlib4/tree/v4.19.0) matched. That comparison does not attest to external binaries.

| Question | Evidence |
| --- | --- |
| What was built? | [Source hashes, times, dependency versions, manuscript digest and checks](formalization/verification_build_provenance.json) |
| What did Lean report? | [Compiler and axiom log](formalization/verification.txt) and [summary](formalization/verification_summary.json) |
| What do the final results depend on? | [Lean traversal](formalization/final_theorem_dependency_audit.lean.txt), [log](formalization/final_theorem_dependency_audit.log) and [per-theorem dependencies](formalization/final_theorem_dependency_audit.json) |

The audit reports 2,292 explicit axiom inquiries and 4,126 safe declarations in the project namespace, including generated declarations. The check of 21 selected roots reached 3,115 project declarations in 272 modules. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. No admissions or project axioms were found. The scripts summarize mathematical scope in words and flags. The theorem types, definitions and checked proof terms are the evidence for the results. An independent reader should compare the definitions to the manuscript.

Rebuilding produces new files and may change timestamps. The supplied provenance and checksums describe the archived run. The manuscript compared with this release is identified by SHA-256 `d9fa060eb1df7b4383dbd64ae98afc786e0e8d018add0a673693b223ee911da1`. The ZIP contains no manuscript PDF.

## Related material and attribution

The older [analytic notes](formalization/analytic_audit.md) and [repair note](formalization/lemma32_repair.tex) discuss an issue in Part III. The reference to Eq. (B.122) in [arXiv v2](https://arxiv.org/pdf/2409.17218v2) corresponds to Eq. (B.117) in the [journal version](https://doi.org/10.1007/JHEP12(2024)209). The file `Lemma32Counterexample.lean` gives a diagonal counterexample. The conclusions for Part IV do not require that estimate. Compilation of this project does not certify all the arguments in the older paper or in the repair note.

Third-party attribution and licensing notices are retained in [EntropyContinuity.lean](formalization/EntropyContinuity.lean), [GramTraceDistance.lean](formalization/GramTraceDistance.lean) and the [QICLean license](formalization/QICLean-LICENSE). The license for these contributions applies to the corresponding material. Consult the record for terms governing the original project.
