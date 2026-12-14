import Lawn.Defeat

/-!
# Grounded semantics

The theory's arguments and the defeat relation between them form a Dung
argumentation framework. The *grounded extension* is the most sceptical
acceptable set of arguments. It is the least fixed point of
`F(S) = { a | every defeater of a is defeated by some member of S }`.

Each argument gets one of three labels:
* `in`: in the grounded extension,
* `out`: defeated by an `in` argument,
* `undec`: neither. These are the unresolved disputes.

Everything here is computable and structurally recursive, so `decide` can check
acceptance in the kernel.
-/

namespace Lawn

/-- Pair each element with its index. -/
def indexed {α : Type} (xs : List α) : List (Nat × α) :=
  go 0 xs
where
  go : Nat → List α → List (Nat × α)
    | _, [] => []
    | i, x :: xs => (i, x) :: go (i + 1) xs

structure Framework where
  args : List Argument
  /-- `attackers[i]` lists the indices of the arguments that defeat argument `i`. -/
  attackers : List (List Nat)

namespace Framework

def size (f : Framework) : Nat := f.args.length
def arg (f : Framework) (i : Nat) : Argument := f.args.getD i default
def attackersOf (f : Framework) (i : Nat) : List Nat := f.attackers.getD i []

def step (f : Framework) (s : List Nat) : List Nat :=
  (List.range f.size).filter fun a =>
    (f.attackersOf a).all fun b => (f.attackersOf b).any s.contains

def iterate (f : Framework) : Nat → List Nat → List Nat
  | 0, s => s
  | n + 1, s => f.iterate n (f.step s)

/-- `F` is monotone, so starting from `∅` it reaches its least fixed point
within `size + 1` steps. -/
def grounded (f : Framework) : List Nat := f.iterate (f.size + 1) []

inductive Label where
  | accepted
  | rejected
  | undecided
  deriving DecidableEq, Repr

instance : ToString Label where
  toString
    | .accepted => "IN"
    | .rejected => "OUT"
    | .undecided => "UNDEC"

def label (f : Framework) (g : List Nat) (i : Nat) : Label :=
  if g.contains i then .accepted
  else if (f.attackersOf i).any g.contains then .rejected
  else .undecided

end Framework

namespace Theory

def framework (t : Theory) : Framework :=
  let args := t.arguments
  let ixs := indexed args
  { args
    attackers := args.map fun b =>
      ixs.filterMap fun (j, a) => (t.defeats a b).map fun _ => j }

/-- Some argument for `l` is in the grounded extension. -/
def accepts (t : Theory) (l : Lit) : Bool :=
  let f := t.framework
  f.grounded.any fun i => (f.arg i).conclusion == l

/-- `l` is sceptically justified by theory `t`. Prove it with `by decide`. -/
abbrev Accepted (t : Theory) (l : Lit) : Prop := t.accepts l = true

end Theory
end Lawn

namespace Lawn

/-- The status of a conclusion:
* `accepted`: some argument for it is IN;
* `open`: none is IN, but some is UNDEC;
* `rejected`: every argument for it is OUT, or there is none. -/
inductive Verdict where
  | accepted
  | «open»
  | rejected
  deriving DecidableEq, Repr, Inhabited

instance : ToString Verdict where
  toString
    | .accepted => "accepted"
    | .open => "open"
    | .rejected => "rejected"

def Framework.verdict (f : Framework) (g : List Nat) (l : Lit) : Verdict :=
  let mine := (indexed f.args).filter fun (_, a) => a.conclusion == l
  if mine.any (fun (i, _) => g.contains i) then .accepted
  else if mine.any (fun (i, _) => f.label g i == .undecided) then .open
  else .rejected

/-- Verdicts for several conclusions, building the framework once. -/
def Theory.verdicts (t : Theory) (ls : List Lit) : List Verdict :=
  let f := t.framework
  let g := f.grounded
  ls.map (f.verdict g)

end Lawn
