import Lawn.Premise

/-!
# Rules and theories

A `Rule` is a defeasible inference backed by an authority. It may contain
variables (`?d`). Each way of binding them gives an *instance* of the rule. An
exception ("unless …") is itself a rule. It concludes `¬applicable(r, args…)`
and so *undercuts* the matching instances of `r`.

A `Theory` is the closed universe of the analysis: the premises and rules from
which all arguments are built. Nothing outside the theory is considered, so the
theory as written is itself the closed-world assumption.
-/

namespace Lawn

structure Rule where
  id : String
  name : String := ""
  authority : Authority
  antecedents : List Lit
  conclusion : Lit
  deriving DecidableEq, Repr, Inhabited

namespace Rule

/-- The rule's variables, in order of first occurrence, antecedents first.
They identify an instance: `applicable(r, v₁, …, vₙ)`. -/
def params (r : Rule) : List String :=
  dedup (r.antecedents.flatMap Lit.vars ++ r.conclusion.vars)

/-- The `applicable` atom for the instance of `r` under `σ`. -/
def instanceAtom (r : Rule) (σ : Subst) : Atom :=
  applicable r.id (r.params.map fun v => (Term.var v).subst σ)

/-- An exception to rule `ruleId`: when `antecedents` hold, the instance of
`ruleId` named by `args` does not apply. Give `args` in the order of the target
rule's `params`. They are usually variables shared with `antecedents`. -/
def exception (id : String) (ruleId : String) (authority : Authority)
    (antecedents : List Lit) (args : List Term := []) (name := "") : Rule :=
  { id, name, authority, antecedents, conclusion := .neg (applicable ruleId args) }

/-- Problems that would stop the rule from working as written:
* a variable in the conclusion that no antecedent binds;
* an empty `id`. -/
def problems (r : Rule) : List String :=
  let bound := r.antecedents.flatMap Lit.vars
  let unbound := r.conclusion.vars.filter (!bound.contains ·)
  (if unbound.isEmpty then []
   else [s!"{r.id}: conclusion variable(s) {unbound} not bound by any antecedent"]) ++
  (if r.id.isEmpty then ["a rule has an empty id"] else [])

end Rule

structure Theory where
  premises : List Premise
  rules : List Rule
  /-- Explicit priorities `(r₁, r₂)`: `r₁` beats `r₂`. Use these for
  *lex specialis* or any priority that authority level alone doesn't settle. -/
  priorities : List (String × String) := []
  deriving Repr, Inhabited

namespace Theory

/-- `r₁` is strictly preferred over `r₂`. The tests run in this order:
1. an explicit priority between them,
2. *lex superior*: higher level of authority,
3. *lex posterior*: later enactment. -/
def prefers (t : Theory) (r₁ r₂ : Rule) : Bool :=
  if t.priorities.contains (r₁.id, r₂.id) then true
  else if t.priorities.contains (r₂.id, r₁.id) then false
  else if r₁.authority.level.rank != r₂.authority.level.rank then
    r₁.authority.level.rank > r₂.authority.level.rank
  else r₁.authority.enacted > r₂.authority.enacted

/-- Problems with the theory as written: unbound variables in rules, premises
that are not ground, duplicate ids, and exceptions whose `args` don't match
their target's variables. An empty list means the theory is well formed. -/
def problems (t : Theory) : List String :=
  let ruleIds := t.rules.map (·.id)
  let premiseIds := t.premises.map (·.id)
  t.rules.flatMap Rule.problems ++
  (t.premises.filter (!·.claim.isGround)).map (s!"premise {·.id} is not ground") ++
  ((dedup ruleIds).filter fun i => (ruleIds.filter (· == i)).length > 1).map
    (s!"duplicate rule id {·}") ++
  ((dedup premiseIds).filter fun i => (premiseIds.filter (· == i)).length > 1).map
    (s!"duplicate premise id {·}") ++
  t.rules.filterMap fun r =>
    match r.conclusion with
    | .neg { pred := "applicable", args := .const target :: args } =>
      match t.rules.find? (·.id == target) with
      | none => some s!"{r.id}: excepts unknown rule {target}"
      | some tr =>
        if tr.params.length == args.length then none
        else some s!"{r.id}: {target} has {tr.params.length} variable(s) {tr.params}, but the exception gives {args.length}"
    | _ => none

/-- The theory is well formed. Check it with `by decide`. -/
abbrev WellFormed (t : Theory) : Prop := t.problems = []

end Theory
end Lawn
