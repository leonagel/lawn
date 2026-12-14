import Lawn.Premise

/-!
# Intake

Helpers that turn a user's account of the facts into premises. Every factual
issue is answered with a `Fact`. The library that asks the question says which
party bears the burden of proving it, and which side of it they must prove.
-/

namespace Lawn

inductive Fact where
  /-- Both parties agree it holds (`true`) or does not (`false`). -/
  | agreed (holds : Bool)
  /-- The trier of fact has decided it. -/
  | found (holds : Bool)
  /-- Each side asserts its version and nothing has been decided. -/
  | disputed
  /-- Nobody has raised it. Whoever bears the burden has not met it. -/
  | unaddressed
  deriving DecidableEq, Repr, Inhabited

private def litOf (a : Atom) (holds : Bool) : Lit := if holds then .pos a else .neg a

/-- The premises for one factual issue about `a`. `bearer` bears the burden of
proving `side` (`true` means `a` holds). -/
def Fact.premises (f : Fact) (id : String) (a : Atom) (bearer : Party)
    (side : Bool := true) (note := "") : List Premise :=
  match f with
  | .agreed h => [{ id, claim := litOf a h, kind := .fact .stipulated, note }]
  | .found h => [{ id, claim := litOf a h, kind := .fact .found, note }]
  | .disputed =>
    [{ id := id ++ "+", claim := litOf a side, kind := .fact .alleged bearer, note },
     { id := id ++ "-", claim := litOf a !side, kind := .fact .alleged, note }]
  | .unaddressed => []

/-- A premise computed from agreed inputs. -/
def derived (id : String) (a : Atom) (holds : Bool) (how : String) : Premise :=
  { id, claim := litOf a holds, kind := .derived how }

end Lawn
