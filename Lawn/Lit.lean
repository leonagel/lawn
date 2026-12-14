/-!
# Terms, atoms and literals

The propositional vocabulary of a legal theory. An `Atom` is a predicate
applied to terms, such as `offer(alice, bob, c1)`. A term is a constant or a
variable, written `?d`. A `Lit` is an atom or its negation.

Premises are ground (no variables). Rules may contain variables. The engine
binds them by matching a rule's antecedents against conclusions it has
already established.
-/

namespace Lawn

inductive Term where
  | const (name : String)
  | var (name : String)
  deriving DecidableEq, Repr, Inhabited

instance : Coe String Term := ⟨Term.const⟩

/-- A variable, e.g. `var "d"`, printed `?d`. -/
def var (name : String) : Term := .var name

structure Atom where
  pred : String
  args : List Term := []
  deriving DecidableEq, Repr, Inhabited

inductive Lit where
  | pos : Atom → Lit
  | neg : Atom → Lit
  deriving DecidableEq, Repr, Inhabited

/-! ## Substitutions -/

/-- Bindings from variable names to constants. -/
abbrev Subst := List (String × String)

namespace Term

def subst (σ : Subst) : Term → Term
  | const c => const c
  | var v => match σ.lookup v with
    | some c => const c
    | none => var v

def vars : Term → List String
  | const _ => []
  | var v => [v]

def isGround : Term → Bool
  | const _ => true
  | var _ => false

/-- Extend `σ` so the pattern `p` matches the ground term `g`. -/
def «match» (σ : Subst) (p g : Term) : Option Subst :=
  match p, g with
  | const c, const c' => if c == c' then some σ else none
  | var v, const c =>
    match σ.lookup v with
    | some c' => if c == c' then some σ else none
    | none => some ((v, c) :: σ)
  | _, var _ => none

end Term

def matchArgs (σ : Subst) : List Term → List Term → Option Subst
  | [], [] => some σ
  | p :: ps, g :: gs => (Term.match σ p g).bind fun σ' => matchArgs σ' ps gs
  | _, _ => none

namespace Atom

def subst (σ : Subst) (a : Atom) : Atom := { a with args := a.args.map (Term.subst σ) }
def vars (a : Atom) : List String := a.args.flatMap Term.vars
def isGround (a : Atom) : Bool := a.args.all Term.isGround

def «match» (σ : Subst) (p g : Atom) : Option Subst :=
  if p.pred == g.pred then matchArgs σ p.args g.args else none

end Atom

namespace Lit

def atom : Lit → Atom
  | pos a => a
  | neg a => a

def negate : Lit → Lit
  | pos a => neg a
  | neg a => pos a

/-- `a` and `b` are contradictory literals. -/
def contradicts (a b : Lit) : Bool := a == b.negate

def subst (σ : Subst) : Lit → Lit
  | pos a => pos (a.subst σ)
  | neg a => neg (a.subst σ)

def vars (l : Lit) : List String := l.atom.vars
def isGround (l : Lit) : Bool := l.atom.isGround

/-- Extend `σ` so the pattern `p` matches the ground literal `g`. -/
def «match» (σ : Subst) : Lit → Lit → Option Subst
  | pos p, pos g => Atom.match σ p g
  | neg p, neg g => Atom.match σ p g
  | _, _ => none

end Lit

/-- Distinct elements, in order of first occurrence. -/
def dedup {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (dedup xs).filter (· != x)

instance : Coe Atom Lit := ⟨Lit.pos⟩

instance : ToString Term where
  toString
    | .const c => c
    | .var v => "?" ++ v

def Atom.toString (a : Atom) : String :=
  match a.args with
  | [] => a.pred
  | args => a.pred ++ "(" ++ ", ".intercalate (args.map ToString.toString) ++ ")"

instance : ToString Atom := ⟨Atom.toString⟩

instance : ToString Lit where
  toString
    | .pos a => toString a
    | .neg a => "¬" ++ toString a

def Subst.render (σ : Subst) : String :=
  if σ.isEmpty then ""
  else "[" ++ ", ".intercalate (σ.reverse.map fun (v, c) => s!"?{v} := {c}") ++ "]"

/-- Build an atom: `atom "offer" ["alice", var "x"]`. -/
def atom (pred : String) (args : List Term := []) : Atom := { pred, args }

/-- `applicable(r, args…)`: the atom an undercutter of rule `r` denies. `args`
name the instance, in the order of `r`'s variables (`Rule.params`). -/
def applicable (ruleId : String) (args : List Term := []) : Atom :=
  atom "applicable" (.const ruleId :: args)

end Lawn
