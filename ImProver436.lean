import TrainingData.InfoTree.TacticInvocation.Basic
import Lean.Util.CollectAxioms
import Lean.Elab.Frontend
import ImProver436.Metrics

/-! Inspect one theorem in its project's parser and elaboration environment. -/

open Lean Elab Frontend

namespace ImProver436

/-- The body after `:=` of an ordinary theorem or lemma, excluding its optional where clauses. -/
private def proofSite? (cmd : Syntax) : Option (Syntax × Syntax) := Id.run do
  let mut found := none
  for node in cmd.topDown do
    if node[0].getAtomVal == "theorem" || node[0].getAtomVal == "lemma" then
      for arg in node.getArgs do
        if arg.isOfKind ``Parser.Command.declValSimple then
          if found.isSome then return none
          found := some (node, arg[1])
  return found

/-- A private theorem is selected by its user-visible, namespace-qualified name. -/
private def introducedTheorem? (before after : Environment) (name : Name) : Option Name :=
  [name, mkPrivateName after name].find? fun n =>
    (before.find? n).isNone && (after.find? n).any (·.isTheorem)

/-- Parse the next command before elaborating it, so an edit cannot escape its selected term. -/
private def nextCommand (expected : Option (Nat × Nat)) : FrontendM Syntax := do
  updateCmdPos
  let state ← getCommandState
  let input ← getInputContext
  let scope := state.scopes.head!
  let parseCtx := { env := state.env, options := scope.opts,
                    currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, parserState, msgs) := Parser.parseCommand input parseCtx (← getParserState) state.messages
  if let some (lo, hi) := expected then
    let start := (← getParserState).pos.byteIdx
    if start ≤ lo && lo < parserState.pos.byteIdx then
      let bodyRange := (proofSite? cmd).bind (fun (_, body) => body.getRange?)
      unless bodyRange.any (fun r => r.start.byteIdx == lo && r.stop.byteIdx == hi) do
        throw <| IO.userError "Candidate must be exactly one proof term of the selected declaration"
  setParserState parserState
  setMessages msgs
  elabCommandAtFrontend cmd
  return cmd

private def checkMessages (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    let errors ← (messages.toList.filter (·.severity == .error)).mapM (·.toString)
    throw <| IO.userError ("Lean rejected the file:\n" ++ "\n".intercalate errors)

/-- Compile the whole file, gathering source ranges, metric and axiom evidence for the target. -/
private partial def inspectCommands (name : Name) (expected : Option (Nat × Nat))
    (result : Option Json := none) : FrontendM Json := do
  let before ← getCommandState
  let cmd ← nextCommand expected
  let after ← getCommandState
  checkMessages after.messages
  let mut found := result
  if let some actual := introducedTheorem? before.env after.env name then
    let some (declaration, body) := proofSite? cmd
      | throw <| IO.userError "Expected a single theorem or lemma with a := proof"
    let spelling := declaration[1][0].getId.toString
    let target := name.toString
    unless spelling == target || spelling == "_root_." ++ target || target.endsWith ("." ++ spelling) do
      throw <| IO.userError "Target is not the source declaration in this command"
    let some range := body.getRange? | throw <| IO.userError "Proof has no original source range"
    let some decl := cmd.getRange? | throw <| IO.userError "Declaration has no original source range"
    if let some (lo, hi) := expected then
      unless lo == range.start.byteIdx && hi == range.stop.byteIdx do
        throw <| IO.userError "Selected theorem does not match the candidate span"
    let trees := after.infoState.trees.toArray
    let tactics := InfoTree.tactics_new trees.toList
    let score := tactics.length
    let mut goals := #[]
    if expected.isNone then
      for t in tactics do
        let some loc := t.info.stx.getRange? | continue
        if range.start.byteIdx ≤ loc.start.byteIdx && loc.stop.byteIdx ≤ range.stop.byteIdx then
          let state := (← t.mainGoalStateBefore).pretty
          goals := goals.push <| Json.mkObj [("byte", toJson loc.start.byteIdx),
            ("before", toJson state)]

    let extra ← extraMetrics before.env cmd trees.toList actual before.scopes
    let some info := after.env.find? actual | throw <| IO.userError "Missing theorem information"
    let axioms ← runCommandElabM <| collectAxioms actual
    found := some <| Json.mkObj [
      ("theorem", toJson name.toString), ("goals", Json.arr goals),
      ("decl_start", toJson decl.start.byteIdx),
      ("proof_start", toJson range.start.byteIdx), ("proof_end", toJson range.stop.byteIdx),
      ("scores", Json.mkObj ((("length", score) :: extra).map fun (k, v) => (k, toJson v))),
      ("type", toJson (reprStr info.type)), ("universes", toJson (info.levelParams.map (·.toString))),
      ("axioms", toJson (axioms.map (·.toString)).toList.mergeSort)]
  if Parser.isTerminalCommand cmd then
    let some value := found | throw <| IO.userError s!"No theorem named {name} in this file"
    return value
  inspectCommands name expected found

/-- Run the single-file frontend with the module identity and search path of the user's project. -/
unsafe def inspect (fileName virtualName setupFile : String) (moduleName target : Name)
    (span : Option (Nat × Nat)) : IO Json := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input := Parser.mkInputContext (← IO.FS.readFile fileName) virtualName
  let (header, parser, messages) ← Parser.parseHeader input
  let setup? ← if setupFile == "-" then pure none else some <$> ModuleSetup.load setupFile
  let opts := Elab.async.set ((setup?.map (·.options.toOptions)).getD {}) false
  let (env, messages) ← match setup? with
    | none => processHeader header opts messages input (mainModule := moduleName)
    | some setup => do
      setup.dynlibs.forM Lean.loadDynlib
      processHeaderCore (HeaderSyntax.startPos header) (setup.imports?.getD (HeaderSyntax.imports header))
        (setup.isModule || HeaderSyntax.isModule header) opts messages input (plugins := setup.plugins)
        (mainModule := moduleName) (package? := setup.package?) (arts := setup.importArts)
        (headerStx? := header)
  checkMessages messages
  let state := { Command.mkState env messages opts with infoState.enabled := true }
  return (← ((inspectCommands target span).run {inputCtx := input}).run
    {commandState := state, parserState := parser, cmdPos := parser.pos}).1

end ImProver436

/-- Write the machine-readable result separately from any diagnostic output of the input file. -/
unsafe def main (args : List String) : IO UInt32 := do
  let file :: virtualName :: setupFile :: mod :: name :: report :: tail := args
    | throw <| IO.userError "Expected INPUT VIRTUAL_NAME SETUP_JSON_OR_DASH MODULE THEOREM REPORT [START END]"
  let span ← match tail with
    | [] => pure none
    | [a, b] => match a.toNat?, b.toNat? with
      | some lo, some hi => pure (some (lo, hi))
      | _, _ => throw <| IO.userError "Invalid UTF-8 byte offsets"
    | _ => throw <| IO.userError "Expected zero or two byte offsets"
  if mod.toName.isAnonymous then throw <| IO.userError s!"Invalid module name {mod}. Supply --module NAME"
  if name.toName.isAnonymous then throw <| IO.userError s!"Invalid Lean theorem name {name}"
  let summary ← ImProver436.inspect file virtualName setupFile mod.toName name.toName span
  IO.FS.writeFile report (summary.compress ++ "\n")
  return 0
