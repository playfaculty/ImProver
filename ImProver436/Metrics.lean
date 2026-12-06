import Lean

namespace ImProver436
open Lean Elab

/-! Ports of ImProver's dependency and declarativity objectives to Lean 4.36. -/

/-- Collect the identifiers written in a command, including its statement.
    The upstream dependency metric does not count implicit proof-term constants. -/
private partial def identifiers (stx : Syntax) : List Name :=
  match stx with
  | .ident _ _ n _ => [n]
  | .node _ _ args => args.toList.flatMap identifiers
  | _ => []

private def auxiliaryLemma : Name → Bool
  | .num (.str _ "_auxLemma") _ => true
  | _ => false

private def dependencyCount (before : Environment) (scopes : List Command.Scope)
    (stx : Syntax) : Nat := Id.run do
  -- Match TrainingData/Utils/context.lean: literal name, then cumulative
  -- headers from the outermost scope. In particular, do not resolve open
  -- namespaces or count a second spelling of an already-counted theorem.
  let mut current := Name.anonymous
  let mut prefixes := #[]
  for scope in scopes.reverse do
    let header := scope.header.trimAscii.toString
    unless header.isEmpty do
      current := Name.str current header
      prefixes := prefixes.push current
  let mut used : NameSet := {}
  for raw in identifiers stx do
    let candidates := raw :: prefixes.toList.map (fun p => p.append raw)
    if let some (.thmInfo thm) := candidates.findSome? before.constants.find? then
      let mod := (before.getModuleIdxFor? thm.name).elim before.mainModule
        (fun idx => before.header.moduleNames[idx.toNat]!)
      unless mod.isAnonymous || auxiliaryLemma thm.name do
        used := used.insert thm.name
  return used.toList.length

/-- The projection of an upstream ProofStep needed to compute the objective.
    All upstream edge predicates compare metavariable IDs only. -/
private structure Step where
  goal : MVarId
  after : List MVarId
  spawned : List MVarId := []
  deriving Inhabited

private structure Steps where
  steps : List Step := []
  goals : Std.HashSet MVarId := {}

private def unassigned (ctx : MetavarContext) (id : MVarId) : Bool :=
  (ctx.findDecl? id).isSome && !ctx.eAssignment.contains id && !ctx.dAssignment.contains id

private def goalChanges (ctx : ContextInfo) (info : TacticInfo) : IO (List Step) := do
  let ids := info.goalsBefore ++ info.goalsAfter
  let before := ids.filter (unassigned info.mctxBefore)
  let after := ids.filter (unassigned info.mctxAfter)
  let removed := before.filter (!after.contains ·)
  let added := after.filter (!before.contains ·)
  let mut edges := []
  for id in removed do
    let some decl := info.mctxBefore.findDecl? id | continue
    let assigned ← ctx.runMetaM decl.lctx do
      let some expr := info.mctxAfter.getExprAssignmentCore? id | return []
      let (_, state) ← (Meta.collectMVars expr).run {}
      return state.result.toList
    edges := { goal := id, after := added.filter assigned.contains } :: edges
  return edges

/-- Reproduce TreeParser.postNode's classification of orphan goals as spawned
    goals. Pretty-printed goals and tactic text have no effect on this score. -/
private def gather (ctx : ContextInfo) (info : Info) (_ : PersistentArray InfoTree)
    (children : List (Option Steps)) : IO Steps := do
  let children := children.filterMap id
  let steps := children.flatMap Steps.steps
  let subgoals := children.foldl (fun all r => all.insertMany r.goals.toList) ({} : Std.HashSet MVarId)
  let .ofTacticInfo ti := info | return ⟨steps, subgoals⟩
  if ti.stx.getSubstring?.isNone then return ⟨steps, subgoals⟩
  let some ctx := info.updateContext? ctx | throw <| IO.userError "missing tactic context"
  let edges ← goalChanges ctx ti
  let current := edges.flatMap (fun e => e.goal :: e.after)
  let allGoals := subgoals.insertMany current
  let connected := steps.flatMap (fun s => s.after ++ s.spawned)
  let spawned := (connected ++ current).foldl Std.HashSet.erase allGoals |>.toList
  let newSteps := edges.filterMap fun e =>
    if steps.any (·.goal == e.goal) then none else some {e with spawned}
  return ⟨newSteps ++ steps, allGoals⟩

/-- Count the spawned-child edges reachable from the first root, exactly as
    getProofTree and getSpawnedGoalsCount do. Ordinary subgoals contribute
    through their descendants but do not themselves increase the score. -/
private def declarativityCount (steps : Array Step) : IO Nat := do
  let mut indices : Std.HashMap MVarId (List Nat) := {}
  for i in [:steps.size] do
    let goal := steps[i]!.goal
    indices := indices.insert goal (i :: (indices.getD goal []))
  let mut graph : Array (List Nat × Nat) := #[]
  let mut inbound : Std.HashSet Nat := {}
  for i in [:steps.size] do
    let s := steps[i]!
    let targets (ids : List MVarId) : List Nat :=
      ((ids.eraseDups.flatMap (indices.getD · [])).filter (· != i))
    let children := targets (s.after ++ s.spawned)
    graph := graph.push (children, (targets s.spawned).length)
    inbound := inbound.insertMany children
  let some root := (List.range graph.size).find? (!inbound.contains ·) | return 0
  -- Cache scores of shared descendants; each incoming path still contributes.
  let rec score (i : Nat) (fuel : Nat) (cache : Std.HashMap Nat Nat) :
      IO (Nat × Std.HashMap Nat Nat) := do
    if let some n := cache.get? i then return (n, cache)
    match fuel with
    | 0 => throw <| IO.userError "cycle in tactic goal graph"
    | n+1 =>
      let (children, spawned) := graph[i]!
      let mut value := spawned
      let mut seen := cache
      for j in children do
        let (child, updated) ← score j n seen
        value := value + child
        seen := updated
      return (value, seen.insert i value)
  return (← score root graph.size {}).1

/-- Score one elaborated command using its *before* environment and scope
    stack, and the trees generated while elaborating that same command. -/
def extraMetrics (env : Environment) (stx : Syntax) (trees : List InfoTree)
    (_declaration : Name) (scopes : List Command.Scope := []) : IO (List (String × Nat)) := do
  let results ← trees.filterMapM (fun tree => tree.visitM (postNode := gather))
  return [("dependency", dependencyCount env scopes stx),
    ("declarativity", ← declarativityCount (results.flatMap Steps.steps).toArray)]

end ImProver436
