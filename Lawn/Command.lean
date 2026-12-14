import Lean
import Lawn.Ledger
import Lawn.Export

/-!
# `#ledger` and `ledger`

Editor and build integration for ledgers.

**Tactic.** `ledger` proves a goal the way `decide +kernel` does. If the proof
fails, the error explains why with the ledger, not just "the proposition is
false". It understands goals built from `Theory.Accepted`,
`Theory.AcceptedOnBurden`, `Theory.WellFormed`, `¬` and `∧`. For any other
goal, say which theory to explain:

```lean
theorem t1 : found.Accepted enforceable := by ledger
theorem t2 : (carpet.outcome).refundAtMost = 60000 := by
  ledger using carpet.theory                 -- every conclusion's verdict
theorem t3 : … := by ledger using carpet.theory ⊢ valid "carpet"   -- one ledger
```

**Command.** `#ledger` shows a ledger in the infoview and warns about the
theory's `problems` at the theory itself. With `expect` it also asserts the
verdict, failing the build on a mismatch:

```lean
#ledger found                                    -- verdict of every conclusion
#ledger found ⊢ enforceable                      -- full ledger
#ledger contested ⊢ enforceable expect .open     -- …and check the verdict
```
-/

namespace Lawn.Meta

open Lean Elab Meta Term Command Tactic

/-! ## Evaluating theories and literals at elaboration time -/

unsafe def evalTheoryUnsafe (e : Expr) : MetaM Theory := evalExpr Theory (mkConst ``Theory) e
@[implemented_by evalTheoryUnsafe] opaque evalTheory (e : Expr) : MetaM Theory

unsafe def evalLitUnsafe (e : Expr) : MetaM Lit := evalExpr Lit (mkConst ``Lit) e
@[implemented_by evalLitUnsafe] opaque evalLit (e : Expr) : MetaM Lit

unsafe def evalVerdictUnsafe (e : Expr) : MetaM Verdict := evalExpr Verdict (mkConst ``Verdict) e
@[implemented_by evalVerdictUnsafe] opaque evalVerdict (e : Expr) : MetaM Verdict

/-- Elaborate `stx` at type `ty`, with every metavariable resolved. -/
def elabClosed (stx : Syntax) (ty : Expr) : TermElabM Expr := do
  let e ← elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def elabTheory (stx : Syntax) : TermElabM Theory := do
  evalTheory (← elabClosed stx (mkConst ``Theory))

def elabLit (stx : Syntax) : TermElabM Lit := do
  evalLit (← elabClosed stx (mkConst ``Lit))

def elabVerdict (stx : Syntax) : TermElabM Verdict := do
  evalVerdict (← elabClosed stx (mkConst ``Verdict))

/-- The verdict on `l`, then its ledger. -/
def ledgerText (t : Theory) (l : Lit) : String :=
  s!"Verdict: {(t.verdicts [l]).headD .rejected}\n\n" ++ t.ledger l

def problemsText (t : Theory) : String :=
  if t.problems.isEmpty then ""
  else "The theory has problems:\n" ++ String.join (t.problems.map (s!"  • {·}\n"))

/-! ## Explaining a goal -/

/-- Ledgers for the parts of a goal that `lawn` understands. -/
partial def explainGoal (e : Expr) : MetaM (List String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Not 1 then
    explainGoal e.appArg!
  else if e.isAppOfArity ``And 2 then
    return (← explainGoal e.appFn!.appArg!) ++ (← explainGoal e.appArg!)
  else if e.isAppOfArity ``Theory.Accepted 2 || e.isAppOfArity ``Theory.AcceptedOnBurden 2 then
    if e.hasFVar || e.hasMVar then return []
    let t ← evalTheory e.appFn!.appArg!
    let l ← evalLit e.appArg!
    return [problemsText t ++ ledgerText t l]
  else if e.isAppOfArity ``Theory.WellFormed 1 then
    if e.hasFVar || e.hasMVar then return []
    return [problemsText (← evalTheory e.appArg!)]
  else
    return []

/-! ## The tactic -/

/-- Prove a `lawn` goal by kernel evaluation. If it fails, explain why. -/
syntax (name := ledgerTac) "ledger" (" using " term (" ⊢ " term)?)? : tactic

@[tactic ledgerTac] def evalLedgerTac : Tactic := fun stx => do
  let goal ← getMainGoal
  let saved ← Tactic.saveState
  try
    evalTactic (← `(tactic| decide +kernel))
  catch err =>
    saved.restore
    let explanations ← match stx with
      | `(tactic| ledger using $t ⊢ $l) => do
        let th ← elabTheory t
        pure [problemsText th ++ ledgerText th (← elabLit l)]
      | `(tactic| ledger using $t) => do
        let th ← elabTheory t
        pure [problemsText th ++ th.summary]
      | _ => explainGoal (← instantiateMVars (← goal.getType))
    let why := if explanations.isEmpty then
        "(no ledger: this goal does not mention `Theory.Accepted`; \
         add `using theory` or `using theory ⊢ conclusion`)"
      else "\n\n".intercalate explanations
    throwError "{err.toMessageData}\n\n── ledger ──\n{why}"

/-! ## The command -/

syntax (name := ledgerCmd) "#ledger " term (" ⊢ " term)? (" expect " term)? : command

@[command_elab ledgerCmd] def elabLedgerCmd : CommandElab := fun stx =>
  match stx with
  | `(#ledger $t $[⊢ $l]? $[expect $v]?) => liftTermElabM do
    let th ← elabTheory t
    for p in th.problems do
      logWarningAt t m!"{p}"
    match l with
    | none => logInfo th.summary
    | some l =>
      let lit ← elabLit l
      let text := ledgerText th lit
      match v with
      | none => logInfo text
      | some v =>
        let want ← elabVerdict v
        let got := (th.verdicts [lit]).headD .rejected
        if want == got then logInfo m!"✓ {lit}: {got}"
        else logErrorAt v m!"expected {want}, but the verdict is {got}\n\n{text}"
  | _ => throwUnsupportedSyntax

/-! ## Export -/

/-- `#lawn_export t` logs `LAWN-EXPORT <json>` with the theory's structure, for
tools such as the web UI. -/
syntax (name := lawnExportCmd) "#lawn_export " term : command

@[command_elab lawnExportCmd] def elabLawnExport : CommandElab := fun stx =>
  match stx with
  | `(#lawn_export $t) => liftTermElabM do
    let th ← elabTheory t
    logInfo m!"LAWN-EXPORT {th.toJson.compress}"
  | _ => throwUnsupportedSyntax

end Lawn.Meta
