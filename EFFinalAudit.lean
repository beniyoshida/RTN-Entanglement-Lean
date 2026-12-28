import EFMain
import Lean.Util.CollectAxioms
import Lean.Compiler.Old

/- Audit kernel constants by originating object, including private names and
   generated declarations. Share the traversal across all safe roots. -/
set_option maxHeartbeats 0
set_option format.width 120
set_option pp.fullNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true

open Lean Elab Command in
run_cmd do
  let modules : Array Name := #[
    `EFPermutationRounding,
    `EFTriwayEnergy,
    `EFFormation,
    `EFSwap,
    `EFPreimage,
    `EFDeterministic,
    `EFReplicaIdentity,
    `EFGraphReplica,
    `EFGaussianMoment,
    `EFOperatorTail,
    `EFNormalization,
    `EFLowerBound,
    `EFGeometric,
    `EFMain]
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms := 0
  let mut priv := 0
  let mut excluded : Array Name := #[]
  let mut seen : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.toString.startsWith "EF" && !modules.contains modName then
      throwError "Unexpected EF module {modName}"
    if modules.contains modName then
      seen := seen.insert modName
      let start := roots.size
      let before := thms
      let prior := excluded.size
      for info in data.constants do
        let name := info.name
        if info.isUnsafe then
          -- Only compiler stages, specializations and eager lambda lifting.
          let label := name.toString
          unless label.endsWith "._cstage1" || label.endsWith "._cstage2" ||
              Lean.Compiler.isEagerLambdaLiftingName name || (label.splitOn "._spec_").length > 1 do
            throwError "Review unexpected unsafe declaration {name}"
          excluded := excluded.push name
          -- Lean can encode compiler-only specializations as unsafe axiomInfo.
          let kind := match info with
            | .axiomInfo _ => "unsafe-axiomInfo"
            | _ => "compiler"
          logInfo m!"UNSAFE {modName} {name} [{kind}]"
        else
          if let .axiomInfo _ := info then throwError "EF axiom {name}"
          unless (env.checked.get.find? name).isSome do throwError "Missing kernel constant {name}"
          roots := roots.push name
          if isPrivateName name then priv := priv + 1
          if info.isTheorem then thms := thms + 1
      unless start < roots.size do throwError "No safe roots in {modName}"
      logInfo m!"MODULE {modName} safe={roots.size-start} theorems={thms-before} unsafe={excluded.size-prior}"
  for m in modules do
    unless seen.contains m do throwError "Missing module {m}"
  let (_, audit) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for a in [`propext, `Classical.choice, `Quot.sound] do
    unless audit.axioms.contains a do throwError "Missing expected axiom {a}"
  for a in audit.axioms do
    unless a == `propext || a == `Classical.choice || a == `Quot.sound do
      throwError "Unexpected axiom {a}"
  for dep in audit.visited do
    let some ci := env.checked.get.find? dep | throwError "Unresolved dependency {dep}"
    if ci.isUnsafe then throwError "Unsafe proof dependency {dep}"
  logInfo m!"PASS {priv} private safe declarations included"
  logInfo m!"PASS {audit.visited.size} resolved constants in safe closure"
  let (_, mainDeps) := ((Lean.CollectAxioms.collect `EntanglementOfFormation.EF_ge_half_SR2).run env).run {}
  for dep in [
      `EntanglementOfFormation.IsEnsemble,
      `EntanglementOfFormation.achievable,
      `EntanglementOfFormation.EF,
      `EntanglementOfFormation.SR2,
      `EntanglementOfFormation.K,
      `EntanglementOfFormation.permutation_rounding,
      `EntanglementOfFormation.equal_triway_energy,
      `EntanglementOfFormation.ensemble_preimages,
      `EntanglementOfFormation.EF_lower_bound,
      `EntanglementOfFormation.trace_K_boundaryObservable,
      `EntanglementOfFormation.gaussian_wick,
      `EntanglementOfFormation.gaussian_moment_upper,
      `EntanglementOfFormation.gaussian_K_tail,
      `EntanglementOfFormation.boundary_rank,
      `EntanglementOfFormation.flat_normalization,
      `EntanglementOfFormation.EF_raw_lower,
      `EntanglementOfFormation.EF_geometric,
      `EntanglementOfFormation.SR2_fullAB,
      `EntanglementOfFormation.SR2_bounded_error,
      `EntanglementOfFormation.trace_K_threeWord,
      `EntanglementOfFormation.norm_K_even_le_trace,
      `EntanglementOfFormation.geometric_good,
      `EntanglementOfFormation.outer_cost,
      `EntanglementOfFormation.triway_two,
      `EntanglementOfPurification.Lemma4.fullAB,
      `EntanglementOfPurification.Lower.polynomial_flat,
      `ReflectedEntropy.WedgeTight.network_tight_triway,
      `ReflectedEntropy.NetworkPolynomial.flattenTensor_measurePreserving,
      `ReflectedEntropy.TensorContractions.boundaryReplicaObservable_flat_wick] do
    unless mainDeps.visited.contains dep do throwError "Missing expected main dependency {dep}"
  logInfo "PASS final theorem dependency checks"
  logInfo m!"PASS {modules.size} EF modules, {roots.size} safe declarations, {thms} theorems, {excluded.size} unsafe declarations excluded"
  logInfo m!"PASS transitive axiom set {audit.axioms}"

#eval IO.println "PRINCIPAL STATEMENTS"

set_option pp.explicit true in
#print EntanglementOfFormation.IsEnsemble
#print axioms EntanglementOfFormation.IsEnsemble

set_option pp.explicit true in
#print EntanglementOfFormation.achievable
#print axioms EntanglementOfFormation.achievable

set_option pp.explicit true in
#print EntanglementOfFormation.EF
#print axioms EntanglementOfFormation.EF

set_option pp.proofs true in
set_option pp.explicit true in
#print EntanglementOfFormation.SR2
#print axioms EntanglementOfFormation.SR2

set_option pp.explicit true in
#print EntanglementOfFormation.K
#print axioms EntanglementOfFormation.K

#check EntanglementOfFormation.permutation_rounding
#print axioms EntanglementOfFormation.permutation_rounding

#check EntanglementOfFormation.equal_triway_energy
#print axioms EntanglementOfFormation.equal_triway_energy

#check EntanglementOfFormation.ensemble_preimages
#print axioms EntanglementOfFormation.ensemble_preimages

#check EntanglementOfFormation.EF_lower_bound
#print axioms EntanglementOfFormation.EF_lower_bound

#check EntanglementOfFormation.trace_K_boundaryObservable
#print axioms EntanglementOfFormation.trace_K_boundaryObservable

#check EntanglementOfFormation.gaussian_wick
#print axioms EntanglementOfFormation.gaussian_wick

#check EntanglementOfFormation.gaussian_moment_upper
#print axioms EntanglementOfFormation.gaussian_moment_upper

#check EntanglementOfFormation.gaussian_K_tail
#print axioms EntanglementOfFormation.gaussian_K_tail

#check EntanglementOfFormation.boundary_rank
#print axioms EntanglementOfFormation.boundary_rank

#check EntanglementOfFormation.flat_normalization
#print axioms EntanglementOfFormation.flat_normalization

#check EntanglementOfFormation.EF_raw_lower
#print axioms EntanglementOfFormation.EF_raw_lower

#check EntanglementOfFormation.EF_geometric
#print axioms EntanglementOfFormation.EF_geometric

#check EntanglementOfFormation.SR2_fullAB
#print axioms EntanglementOfFormation.SR2_fullAB

#check EntanglementOfFormation.SR2_bounded_error
#print axioms EntanglementOfFormation.SR2_bounded_error

#check EntanglementOfFormation.EF_ge_half_SR2
#print axioms EntanglementOfFormation.EF_ge_half_SR2
