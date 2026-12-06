import Lean
import Artifact

open Lean

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let anchor := (← IO.getEnv "ETHPQ_AUDIT_ANCHOR").getD ""
  let allowSpec := (← IO.getEnv "ETHPQ_AUDIT_AXIOMS").getD ""
  let allowed := (allowSpec.splitOn ",").filterMap (fun s => if s.isEmpty then none else some s.toName)
  let mut checked : Nat := 0
  let mut foundAnchor := false
  let mut footprint : Array Name := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[idx.toNat]? == some `Artifact do continue
    checked := checked + 1
    if info.isTheorem && (privateToUserName? n).getD n == anchor.toName then foundAnchor := true
    let axioms ← collectAxioms n
    if axioms.contains ``sorryAx then throwError "Unfinished proof on {n}: sorryAx"
    for ax in axioms do
      unless footprint.contains ax do footprint := footprint.push ax
    let bad := axioms.filter (!allowed.contains ·)
    unless bad.isEmpty do throwError "Unexpected axioms on {n}: {bad.toList}"
  if checked == 0 then throwError "No declarations from Artifact"
  unless anchor.isEmpty || foundAnchor do throwError "Missing expected theorem {anchor} in Artifact"
  let some report ← IO.getEnv "ETHPQ_AUDIT_REPORT" | throwError "Missing axiom report path"
  let input := Parser.mkInputContext (← IO.FS.readFile "Artifact.lean") "Artifact.lean"
  let (_, parserState, headerMessages) ← Parser.parseHeader input
  if headerMessages.hasErrors then throwError "Could not parse Artifact header"
  let summary := Json.mkObj [("declarations", toJson checked), ("header_end", toJson parserState.pos.byteIdx),
    ("axioms", toJson (footprint.map Name.toString).toList.mergeSort)]
  IO.FS.writeFile report summary.compress
