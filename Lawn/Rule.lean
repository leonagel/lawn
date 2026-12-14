import Lawn.Premise

/-!
# Rules and theories

A `Rule` is a defeasible inference backed by an authority. An exception
("unless …") is itself a rule. It concludes `¬applicable(r)` and so
*undercuts* every application of `r`.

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

/-- An exception to rule `ruleId`: when `antecedents` hold, `ruleId` does not apply. -/
def Rule.exception (id : String) (ruleId : String) (authority : Authority)
    (antecedents : List Lit) (name := "") : Rule :=
  { id, name, authority, antecedents, conclusion := .neg (applicable ruleId) }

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

end Theory
end Lawn
