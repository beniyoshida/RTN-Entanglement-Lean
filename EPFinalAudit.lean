import EPMain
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
    `EPDyadicGrouping, `EPMatrixGrouping, `EPMatrixIdentity, `EPAncillarySupport,
    `EPRealignment, `EPComparisonSupport, `EPOverlap, `EPSchmidtTruncation,
    `EPEntropyLowerBound, `EPWedgeAverage, `EPPartialReplica, `EPWedgeEnergy,
    `EPWedgeSuppression, `EPWedgeCandidate, `EPDominantMoment, `EPSupportProjector,
    `EPWedgeState, `EPLowerRates, `EPLowerEvents, `EPLowerBound,
    `EPGeometricRank, `EPExactPurification, `EPUpperBound, `EPEntanglementOfPurification,
    `EPMain]
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms := 0
  let mut priv := 0
  let mut excluded : Array Name := #[]
  let mut seen : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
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
          logInfo m!"UNSAFE {modName} {name}"
        else
          if let .axiomInfo _ := info then throwError "EP axiom {name}"
          unless (env.checked.get.find? name).isSome do throwError "Missing kernel constant {name}"
          roots := roots.push name
          if isPrivateName name then priv := priv + 1
          if info.isTheorem then thms := thms + 1
      unless start < roots.size do throwError "No safe roots in {modName}"
      logInfo m!"MODULE {modName} safe={roots.size-start} theorems={thms-before} unsafe={excluded.size-prior}"
  for m in modules do
    unless seen.contains m do throwError "Missing module {m}"
  let (_, audit) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for a in audit.axioms do
    unless a == `propext || a == `Classical.choice || a == `Quot.sound do
      throwError "Unexpected axiom {a}"
  for dep in audit.visited do
    let some ci := env.checked.get.find? dep | throwError "Unresolved dependency {dep}"
    if ci.isUnsafe then throwError "Unsafe proof dependency {dep}"
  logInfo m!"PASS {priv} private safe declarations included"
  logInfo m!"PASS {audit.visited.size} resolved constants in safe closure"
  let (_, mainDeps) := ((Lean.CollectAxioms.collect `EntanglementOfPurification.EP_eq_EW).run env).run {}
  for dep in [`EntanglementOfPurification.EP_two_sided, `EntanglementOfPurification.Lower.uniform_lower,
      `EntanglementOfPurification.Upper.uniform_upper, `EntanglementOfPurification.EP,
      `EntanglementOfPurification.achievable, `EntanglementOfPurification.Lemma4.fullAB,
      `ReflectedEntropy.NetworkFiniteOptimization.internalMinimum] do
    unless mainDeps.visited.contains dep do throwError "Missing expected main dependency {dep}"
  logInfo "PASS final theorem dependency checks"
  logInfo m!"PASS {modules.size} EP modules, {roots.size} safe declarations, {thms} theorems, {excluded.size} unsafe declarations excluded"
  logInfo m!"PASS transitive axiom set {audit.axioms}"

set_option pp.explicit true in
#print EntanglementOfPurification.achievable
#print axioms EntanglementOfPurification.achievable

set_option pp.explicit true in
#print EntanglementOfPurification.EP
#print axioms EntanglementOfPurification.EP

#check EntanglementOfPurification.Schmidt.purification_entropy
#print axioms EntanglementOfPurification.Schmidt.purification_entropy

#check EntanglementOfPurification.Lemma4.original_wedge_suppression
#print axioms EntanglementOfPurification.Lemma4.original_wedge_suppression

#check EntanglementOfPurification.Lemma4.wedge_candidate
#print axioms EntanglementOfPurification.Lemma4.wedge_candidate

#check EntanglementOfPurification.Lemma4.dominantH_suppression
#print axioms EntanglementOfPurification.Lemma4.dominantH_suppression

#check EntanglementOfPurification.Lemma4.support_decomposition
#print axioms EntanglementOfPurification.Lemma4.support_decomposition

#check EntanglementOfPurification.Lower.uniform_lower
#print axioms EntanglementOfPurification.Lower.uniform_lower

#check EntanglementOfPurification.Geometric.geometric_rank
#print axioms EntanglementOfPurification.Geometric.geometric_rank

#check EntanglementOfPurification.Geometric.geometric_entropy
#print axioms EntanglementOfPurification.Geometric.geometric_entropy

#check EntanglementOfPurification.Upper.exact_purification
#print axioms EntanglementOfPurification.Upper.exact_purification

#check EntanglementOfPurification.Upper.uniform_upper
#print axioms EntanglementOfPurification.Upper.uniform_upper

#check EntanglementOfPurification.EP_two_sided
#print axioms EntanglementOfPurification.EP_two_sided

#check EntanglementOfPurification.EP_eq_EW
#print axioms EntanglementOfPurification.EP_eq_EW

