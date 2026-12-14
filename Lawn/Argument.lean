import Lawn.Rule

/-!
# Arguments

An argument is a tree. The leaves are premises and each inner node applies an
*instance* of a rule (the rule plus a substitution for its variables) to
sub-arguments, one for each antecedent. `Theory.arguments` builds every
non-circular argument the theory supports. That set is the universe the
semantics works over.
-/

namespace Lawn

/-- A rule instance: a rule with its variables bound. -/
structure Step where
  rule : Rule
  subst : Subst
  deriving Inhabited

namespace Step

def conclusion (s : Step) : Lit := s.rule.conclusion.subst s.subst

/-- The atom an undercutter of this instance concludes the negation of. -/
def instanceAtom (s : Step) : Atom := s.rule.instanceAtom s.subst

/-- `e1[?d := carpet]`, or just `e1` for a rule without variables. -/
def name (s : Step) : String := s.rule.id ++ s.subst.render

end Step

inductive Argument where
  | premise (p : Premise)
  | apply (step : Step) (subs : List Argument)
  deriving Inhabited

namespace Argument

def conclusion : Argument → Lit
  | premise p => p.claim
  | apply s _ => s.conclusion

/-- The rule instance applied at the root, if any. -/
def topStep? : Argument → Option Step
  | premise _ => none
  | apply s _ => some s

mutual
/-- All sub-arguments, including the argument itself. -/
def subargs : Argument → List Argument
  | premise p => [premise p]
  | apply s subs => apply s subs :: subargsList subs
def subargsList : List Argument → List Argument
  | [] => []
  | a :: as => subargs a ++ subargsList as
end

mutual
def premises : Argument → List Premise
  | premise p => [p]
  | apply _ subs => premisesList subs
def premisesList : List Argument → List Premise
  | [] => []
  | a :: as => premises a ++ premisesList as
end

mutual
/-- The rule instances used, root first. -/
def steps : Argument → List Step
  | premise _ => []
  | apply s subs => s :: stepsList subs
def stepsList : List Argument → List Step
  | [] => []
  | a :: as => steps a ++ stepsList as
end

/-- The root's conclusion reappears beneath it. -/
def circular : Argument → Bool
  | premise _ => false
  | apply s subs => (subargsList subs).any (·.conclusion == s.conclusion)

mutual
def render (indent : String) : Argument → String
  | premise p => s!"{indent}{p.claim}    ⟵ {p.id} ({p.kind.describe})\n"
  | apply s subs =>
      s!"{indent}{s.conclusion}    ⟵ {s.name} · {s.rule.authority}\n" ++
        renderList (indent ++ "  ") subs
def renderList (indent : String) : List Argument → String
  | [] => ""
  | a :: as => render indent a ++ renderList indent as
end

instance : ToString Argument := ⟨render ""⟩

end Argument

/-- Every way to support the antecedents `ls`, in order, with arguments from
`prev`, extending the substitution `σ`. Returns each final substitution together
with the chosen sub-arguments. -/
def joins (prev : List Argument) : List Lit → Subst → List (Subst × List Argument)
  | [], σ => [(σ, [])]
  | l :: ls, σ => prev.flatMap fun a =>
    match l.match σ a.conclusion with
    | none => []
    | some σ' => (joins prev ls σ').map fun (τ, subs) => (τ, a :: subs)

namespace Theory

/-- The premises, plus every application of a rule instance to arguments in
`prev`. If `prev` holds exactly the arguments of height `≤ k`, the result holds
exactly those of height `≤ k + 1`, each once.

Variables are bound only by matching antecedents against conclusions already
established. A rule instance whose conclusion would not be ground is skipped.
`Theory.problems` reports such rules. -/
def extend (t : Theory) (prev : List Argument) : List Argument :=
  t.premises.map .premise ++ t.rules.flatMap fun r =>
    (joins prev r.antecedents []).filterMap fun (σ, subs) =>
      let a := Argument.apply ⟨r, σ⟩ subs
      if !a.conclusion.isGround || a.circular then none else some a

/-- Extend until nothing new appears, or the fuel runs out. The levels are
nested, so equal sizes mean a fixed point. -/
def buildFrom (t : Theory) : Nat → List Argument → List Argument
  | 0, prev => prev
  | n + 1, prev =>
    let next := t.extend prev
    if next.length == prev.length then prev else t.buildFrom n next

/-- Every non-circular argument. Construction stops at the fixed point. The
height of a non-circular argument is at most the number of distinct ground
conclusions, so the fixed point always exists. The fuel is only a guard that
keeps the definition structurally recursive. It allows one level per rule per
premise, well above what real theories need. -/
def arguments (t : Theory) : List Argument :=
  t.buildFrom (t.rules.length * (t.premises.length + 1) + 1) (t.premises.map .premise)

end Theory
end Lawn
