/-!
# Literals

The propositional vocabulary of a legal theory. An `Atom` is a predicate
applied to constant arguments, such as `offer(alice, bob, c1)`. A `Lit` is an
atom or its negation.

Rules are ground for now (no variables). Rule schemas with variables come later.
-/

namespace Lawn

structure Atom where
  pred : String
  args : List String := []
  deriving DecidableEq, Repr, Inhabited

inductive Lit where
  | pos : Atom → Lit
  | neg : Atom → Lit
  deriving DecidableEq, Repr, Inhabited

namespace Lit

def atom : Lit → Atom
  | pos a => a
  | neg a => a

def negate : Lit → Lit
  | pos a => neg a
  | neg a => pos a

/-- `a` and `b` are contradictory literals. -/
def contradicts (a b : Lit) : Bool := a == b.negate

end Lit

instance : Coe Atom Lit := ⟨Lit.pos⟩

def Atom.toString (a : Atom) : String :=
  match a.args with
  | [] => a.pred
  | args => a.pred ++ "(" ++ ", ".intercalate args ++ ")"

instance : ToString Atom := ⟨Atom.toString⟩

instance : ToString Lit where
  toString
    | .pos a => toString a
    | .neg a => "¬" ++ toString a

/-- Build an atom: `atom "offer" ["alice", "bob"]`. -/
def atom (pred : String) (args : List String := []) : Atom := { pred, args }

/-- `applicable(r)`: the atom that an undercutter of rule `r` denies. -/
def applicable (ruleId : String) : Atom := atom "applicable" [ruleId]

end Lawn
