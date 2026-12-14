/-!
# Legal authority

Where a rule comes from. The level of authority drives *lex superior*, and the
enactment date drives *lex posterior*.
-/

namespace Lawn

inductive Level where
  | constitution
  | statute
  | regulation
  | bindingPrecedent
  | persuasivePrecedent
  | secondary
  deriving DecidableEq, Repr, Inhabited

/-- Higher rank means stronger authority. -/
def Level.rank : Level → Nat
  | .constitution        => 5
  | .statute             => 4
  | .regulation          => 3
  | .bindingPrecedent    => 2
  | .persuasivePrecedent => 1
  | .secondary           => 0

instance : ToString Level where
  toString
    | .constitution        => "constitution"
    | .statute             => "statute"
    | .regulation          => "regulation"
    | .bindingPrecedent    => "binding precedent"
    | .persuasivePrecedent => "persuasive precedent"
    | .secondary           => "secondary"

structure Authority where
  cite : String
  level : Level
  jurisdiction : String := ""
  /-- Enactment or decision date as `yyyymmdd`; `0` if unknown. -/
  enacted : Nat := 0
  /-- The citation should be checked by a person: for example, it was supplied
  by an automated formalizer and not taken from the case materials. -/
  needsReview : Bool := false
  /-- Where the law was taken from: the passage of the case materials that
  states it, verbatim. Empty for authorities defined in a library. -/
  quote : String := ""
  deriving DecidableEq, Repr, Inhabited

instance : ToString Authority where
  toString a := s!"{a.cite} [{a.level}]{if a.needsReview then " (verify)" else ""}"

end Lawn
