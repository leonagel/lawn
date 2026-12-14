import Lawn.Semantics

/-!
# Burden of proof

Grounded semantics leaves a genuine factual dispute UNDEC. A court cannot: when
a fact is unresolved, the party who bears the burden of proving it loses on
that point.

`Theory.onBurden` applies that rule. It drops every alleged premise that is
UNDEC and carries a burden, because its proponent has not carried that burden,
and it keeps everything else. The opposing allegation, which carries no
burden, then stands unchallenged.

This is a single pass. If a dispute only becomes undecided because of another
dispute, it is resolved only to the extent the first pass resolves it.
-/

namespace Lawn
namespace Theory

/-- The alleged premises that are UNDEC and carry a burden. -/
def unprovenPremises (t : Theory) : List Premise :=
  let f := t.framework
  let g := f.grounded
  (indexed f.args).filterMap fun (i, a) =>
    match a with
    | .premise p =>
      if p.burden != .nobody && f.label g i == .undecided then some p else none
    | _ => none

/-- The theory with unresolved, burden-bearing allegations removed. -/
def onBurden (t : Theory) : Theory :=
  let unproven := t.unprovenPremises.map (·.id)
  { t with premises := t.premises.filter fun p => !unproven.contains p.id }

/-- `l` is justified once unresolved facts are decided against the party
bearing the burden. -/
abbrev AcceptedOnBurden (t : Theory) (l : Lit) : Prop := t.onBurden.accepts l = true

end Theory
end Lawn
