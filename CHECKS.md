# Verifying the combined development

Follow the [build instructions](README.md#build-and-verify) in a fresh checkout. The inherited Lake package is named `reflected_entropy` and retains its original version number. Its default target builds the upstream library. The two extensions are compiled by the root scripts.

## How the two builds connect

1. [verify_all.sh](verify_all.sh) runs the unchanged [EP verifier](verify_ep.sh) and reads the directory printed by this invocation. It checks the exported statements against [EPFinalStatements.txt](EPFinalStatements.txt).
2. It passes this directory as `RTN_EP_RUN` to [verify_ef.sh](verify_ef.sh). The EF verifier requires all 25 EP objects in that directory. It links those and the inventoried upstream objects into an isolated directory, with a separate empty output directory first on the search path. No old EF objects are used.
3. The EF verifier checks the resolved imports, compiles the EF modules, runs [EFFinalAudit.lean](EFFinalAudit.lean) and prints the audit summary. The wrapper compares the generated statements against [EFFinalStatements.txt](EFFinalStatements.txt). A nonzero exit at any step signals a failure.

Both extensions use `lean --trust=0 -DwarningAsError=true`. Each verification directory retains the module logs, dependency lists, search path, audit and statements. To repeat just EF after a successful EP verification, substitute the absolute EP directory printed by that run.

```bash
RTN_EP_RUN="/absolute/path/to/ep-final.XXXXXXXX" bash verify_ef.sh
```

Without the variable, the standalone EF script retains the old behavior and expects EP objects in the ordinary project library. Use the wrapper for a fresh checkout. Avoid running the upstream-only inventory scripts against the extended tree.

## Historical evidence

The [EP report](EPFinalVerification.txt) and [EF report](EFFinalVerification.txt) document the development runs. The EF report refers to the unmodified verifier now stored at [records/verify_ef.sh](records/verify_ef.sh) and the original upstream manifest at [upstream/SHA256SUMS](upstream/SHA256SUMS). Its independent EP rerun matched the EP objects used in the EF run. The earlier [Linux record](VERIFICATION.md) covers EP version 1.0.0.

The audits traverse dependencies of safe declarations, including private proofs. They check for unresolved or unsafe dependencies and restrict axioms to `propext`, `Classical.choice` and `Quot.sound`. Compiler-generated unsafe artifacts are excluded as roots. These checks presuppose the Lean kernel and imported environment. Assessing whether the definitions capture the intended physical model also requires reading the statements.

## Combined Linux verification · 28 December 2026

Ran `bash verify_all.sh` on Linux x86-64 with Lean 4.19.0 (6caaee842e94) and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The run reused the previously built upstream library and pinned dependency cache from the EP release. No EP or EF objects were present in the ordinary Lake library. This run did not test a fresh download or rebuild of those dependencies.

All 25 EP and 14 EF modules were compiled from the candidate sources. All 25 EP links in the EF dependency directory resolved to this run's EP output. Both audits passed and both exported statement files matched the supplied macOS records byte for byte. The command exited with status zero.

| Extension | Safe declarations | Theorems | Reachable constants |
| --- | ---: | ---: | ---: |
| EP | 1,054 | 607 | 55,947 |
| EF | 316 | 236 | 55,895 |

The reachable sets overlap. See [the Linux run log](records/linux-combined.txt) for the module order and audit summaries. The absolute project path has been replaced by `<root>`. The [release manifest](RELEASE.sha256) covers every packaged file other than itself.
