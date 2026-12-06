open Lean Batteries.Tactic.Lint in
run_cmd Elab.Command.liftCoreM do
  let some spec ← IO.getEnv "ETHPQ_LINT_BUNDLES" | throwError "Missing verifier bundle digest"
  let roots := (spec.splitOn ",").map (fun s => ("B_" ++ s).toName)
  let decls ← getDeclsInCurrModule
  for root in roots do
    unless decls.any (fun n => root.isPrefixOf (privateToUserName n)) do
      throwError "Missing verifier namespace {root} in the artifact"
  let linters ← getChecks true none none
  unless linters.any (fun l => l.name == `defsWithUnderscore) do
    throwError "The pinned naming linter was not loaded"
  let linters := linters.map fun l =>
    if l.name != `defsWithUnderscore then l else
    { l with test := fun n => do
        let failure ← l.test n
        if failure.isNone then return none
        let some root := roots.find? (fun r => r.isPrefixOf n) | return failure
        let suffix := n.replacePrefix root .anonymous
        if Mathlib.Linter.Style.nameCheck.isBadNameWithUnderscore suffix then return failure
        return none }
  let results ← lintCore decls linters
  let msg ← formatLinterResults results decls false "in the current file" true .high linters.size
  if results.any (!·.2.isEmpty) then logError msg
  else logInfo m!"{msg}\n-- All linting checks passed!"
