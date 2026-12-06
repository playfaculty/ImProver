import Lean.Elab.Frontend
import Lean.Meta.Tactic.TryThis

open Lean Elab

namespace ProofReview

private structure ReviewState where
  hints : Array Json := #[]
  rules : List String := []
  unfolded : List Name := []

private abbrev ReviewM := StateM ReviewState

private abbrev Suggestions := Std.HashMap Nat String

private def suggestions (src : Parser.InputContext) (trees : Array InfoTree) : Suggestions := Id.run do
  let mut found := {}
  for tree in trees do
    let edits := tree.collectNodesBottomUp fun _ info _ acc => Id.run do
      if let .ofCustomInfo custom := info then
        if let some suggestion := custom.value.get? Meta.Tactic.TryThis.TryThisInfo then
          return suggestion.edit :: acc
      return acc
    for edit in edits do
      let start := src.fileMap.lspPosToUtf8Pos edit.range.start
      found := found.insertIfNew start.byteIdx edit.newText
  return found

private def addHint (src : Parser.InputContext) (stx : Syntax) (rule action : String) :
    ReviewM Unit := do
  let state ← get
  if state.hints.size ≥ 8 || state.rules.contains rule then return
  let some raw := stx.getPos? | return
  let pos := src.fileMap.toPosition raw
  let hint := Json.mkObj [("line", toJson pos.line), ("column", toJson (pos.column + 1)),
    ("kind", toJson rule), ("message", toJson action)]
  set { state with hints := state.hints.push hint, rules := rule :: state.rules }

private partial def inspect (src : Parser.InputContext) (edits : Suggestions) (stx : Syntax)
    (inBody := false) (inProof := false) : ReviewM Unit := do
  if (← get).hints.size ≥ 8 || stx.isQuot then return
  let kind := stx.getKind
  let inBody := inBody || kind == `Lean.Parser.Command.declValSimple ||
    kind == `Lean.Parser.Command.declValEqns
  let inProof := inProof || (inBody && kind == `Lean.Parser.Term.byTactic)
  if inProof then
    let tactic := stx[0].getAtomVal
    if kind == `Lean.Parser.Tactic.traceState then
      addHint src stx "trace-state" "Remove trace_state after inspecting its goal."
    if [`Lean.Parser.Tactic.exact?, `Lean.Parser.Tactic.apply?, `Lean.Parser.Tactic.rewrites?,
        `Lean.Parser.Tactic.grindTrace].contains kind then
      if let some edit := stx.getPos?.bind (edits.get? ·.byteIdx) then
        let action := if edit.utf8ByteSize ≤ 160 && !edit.contains '\n' then
          s!"Replay `{edit}` in place of `{tactic}`."
        else s!"Replay the replacement Lean suggested for `{tactic}`."
        addHint src stx "search-suggestion" action
    if kind == `Lean.Parser.Tactic.tacticErw___ then
      addHint src stx "erw" "Try rw here. If it fails, check which definition requires extra unfolding."
    if kind == `Lean.Parser.Tactic.unfold then
      for id in stx[1].getArgs do
        let name := id.getId
        if (← get).unfolded.contains name then
          addHint src stx "repeated-unfold" s!"{name} is unfolded again in this declaration. Check whether an equation lemma expresses both steps."
        else
          modify fun state => { state with unfolded := name :: state.unfolded }
  for child in stx.getArgs do
    inspect src edits child inBody inProof

private def review (src : Parser.InputContext) (cmds : Array Syntax) (trees : Array InfoTree) : Array Json := Id.run do
  let edits := suggestions src trees
  let mut hints := #[]
  for cmd in cmds do
    let (_, state) := (inspect src edits cmd).run { hints }
    hints := state.hints
  return hints

end ProofReview

unsafe def main (args : List String) : IO Unit := do
  let [file, output] := args | throw (IO.userError "Expected a source and JSON output path")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let src := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, parser, messages) ← Parser.parseHeader src
  let opts := Elab.async.set {} false
  let (env, messages) ← processHeader header opts messages src (mainModule := `Artifact)
  let state ← Elab.IO.processCommands src parser
    { Command.mkState env messages opts with infoState.enabled := true }
  if state.commandState.messages.hasErrors then
    let errors ← (state.commandState.messages.toList.filter (·.severity == .error)).mapM (·.toString)
    throw (IO.userError <| "\n".intercalate errors)
  let hints := ProofReview.review src state.commands state.commandState.infoState.trees.toArray
  IO.FS.writeFile output (Json.arr hints).compress
