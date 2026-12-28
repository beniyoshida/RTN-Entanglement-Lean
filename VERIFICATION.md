# Verification of EP-EW-Lean 1.0.0

A separate Linux x86-64 build started from a clean extraction of `EP-EW-Lean-v1.0.0-rc1.zip` (SHA-256 `0f162da76fea4e6395ae4eaa519ec938947e108b3ffcf395d417284de9e0bbc0`). Version 1.0.0 retains the same Lean sources, audit program, verification script, toolchain, Lake configuration and manifest. The changes cover documentation, licensing and citation metadata.

## Procedure

1. Checked the archive digest, 311 upstream checksums and 25 EP checksums.
2. Installed Lean 4.19.0 (6caaee842e94) and checked out all nine dependencies at the revisions in the Lake manifest. Used the Mathlib cache for dependencies.
3. Ran `lake build` from `formalization/` to compile the inherited project from source.
4. Ran `bash verify_ep.sh` from the root, rebuilding the EP modules in isolation with `--trust=0 -DwarningAsError=true`.
5. Compared the resulting statements file with [EPFinalStatements.txt](EPFinalStatements.txt) byte for byte. They matched.

## Audit output

```text
PASS 126 private safe declarations included
PASS 55947 resolved constants in safe closure
PASS final theorem dependency checks
PASS 25 EP modules, 1054 safe declarations, 607 theorems, 3398 unsafe declarations excluded
PASS transitive axiom set [propext, Quot.sound, Classical.choice]
PASS consolidated EP verification
```

This checks the Lean development with the specified toolchain and dependencies. The audit reports unsafe compiler artifacts separately and checks the dependencies of safe declarations. The [technical guide](FORMALIZATION.md) describes the theorem and the scope of verification.
