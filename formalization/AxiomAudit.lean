import ReflectedEntropy
import Lean.Util.CollectAxioms

/-!
Audit every safe declaration in the project namespace, including definitions
and automatically generated proof declarations. This does not rely on a manually
maintained list of `#print axioms` commands. Any admission or additional axiom
causes this final build module to fail. Lean's unsafe compiler implementation
stubs are excluded; they cannot occur in kernel-checked theorem proofs.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut declarations : Array Name := #[]
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    if (`ReflectedEntropy).isPrefixOf name && !info.isUnsafe then
      declarations := declarations.push name
      if info.isTheorem then
        theorems := theorems + 1
  -- Share the visited set while traversing all proof dependencies.
  let (_, audit) := ((declarations.forM Lean.CollectAxioms.collect).run env).run {}
  for axiomName in audit.axioms do
    unless axiomName == `propext || axiomName == `Classical.choice ||
        axiomName == `Quot.sound do
      throwError "Nonstandard axiom {axiomName} in project proof dependencies"
  logInfo m!"Project axiom audit passed: {declarations.size} safe declarations, {theorems} theorems; only propext, Classical.choice, Quot.sound."
