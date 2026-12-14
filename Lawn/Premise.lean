import Lawn.Lit
import Lawn.Authority

/-!
# Premises

The leaves of an argument: findings of fact, characterizations of
open-textured terms, and explicit assumptions. Each premise records how firm it
is. Firm premises (stipulated or found) cannot be undermined. Every other
premise can be attacked by an argument for its negation.
-/

namespace Lawn

inductive Party where
  | plaintiff
  | defendant
  | prosecution
  | nobody
  deriving DecidableEq, Repr, Inhabited

inductive Standard where
  | preponderance
  | clearAndConvincing
  | beyondReasonableDoubt
  deriving DecidableEq, Repr, Inhabited

inductive FactStatus where
  /-- Agreed by the parties. Firm. -/
  | stipulated
  /-- Found by the trier of fact. Firm. -/
  | found
  /-- Asserted by a party and not yet resolved. -/
  | alleged
  deriving DecidableEq, Repr, Inhabited

inductive PremiseKind where
  | fact (status : FactStatus) (burden : Party := .nobody)
      (standard : Standard := .preponderance)
  /-- Characterizes an open-textured term ("software is goods"). -/
  | interpretation (auth : Authority)
  /-- An assumption the analysis takes for granted. -/
  | assumption
  deriving DecidableEq, Repr, Inhabited

structure Premise where
  id : String
  claim : Lit
  kind : PremiseKind
  note : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Firm premises cannot be undermined. -/
def Premise.firm (p : Premise) : Bool :=
  match p.kind with
  | .fact .stipulated .. | .fact .found .. => true
  | _ => false

instance : ToString Party where
  toString
    | .plaintiff => "plaintiff" | .defendant => "defendant"
    | .prosecution => "prosecution" | .nobody => "nobody"

instance : ToString Standard where
  toString
    | .preponderance => "preponderance"
    | .clearAndConvincing => "clear and convincing"
    | .beyondReasonableDoubt => "beyond reasonable doubt"

def PremiseKind.describe : PremiseKind → String
  | .fact .stipulated .. => "stipulated"
  | .fact .found .. => "found"
  | .fact .alleged b s => s!"alleged · burden: {b}, {s}"
  | .interpretation a => s!"interpretive · {a}"
  | .assumption => "assumed"

end Lawn
