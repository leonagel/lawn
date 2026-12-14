import Lawn.Argument

/-!
# Attack and defeat

Attacks in the style of ASPIC+. Argument `A` can attack argument `B` at any
sub-argument `B'` of `B`:

* **undermine**: `A` concludes the negation of the premise `B'`, and that
  premise is not firm. Undermining always succeeds.
* **undercut**: `B'` applies rule `r` and `A` concludes `¬applicable(r)`.
  Undercutting always succeeds, because an exception does not compete with
  the rule it carves out.
* **rebut**: `B'` applies rule `r` and `A` concludes the negation of `r`'s
  conclusion. A rebuttal succeeds unless `r` is strictly preferred over `A`'s
  last rule (last-link). An argument that is a single premise always
  succeeds in rebutting: facts beat defeasible inferences.
-/

namespace Lawn

inductive AttackKind where
  | undermine
  | undercut
  | rebut
  deriving DecidableEq, Repr

instance : ToString AttackKind where
  toString
    | .undermine => "undermines"
    | .undercut => "undercuts"
    | .rebut => "rebuts"

namespace Theory

/-- How `a` defeats the sub-argument `b'` directly, if it does. -/
def defeatAt (t : Theory) (a b' : Argument) : Option AttackKind :=
  match b' with
  | .premise p =>
    if a.conclusion.contradicts p.claim && !p.firm then some .undermine else none
  | .apply r _ =>
    if a.conclusion == .neg (applicable r.id) then some .undercut
    else if a.conclusion.contradicts r.conclusion then
      match a.topRule? with
      | none => some .rebut
      | some ra => if t.prefers r ra then none else some .rebut
    else none

/-- How `a` defeats `b`, at some sub-argument of `b`, if it does. -/
def defeats (t : Theory) (a b : Argument) : Option AttackKind :=
  b.subargs.findSome? (t.defeatAt a)

end Theory
end Lawn
