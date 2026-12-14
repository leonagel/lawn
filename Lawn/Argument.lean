import Lawn.Rule

/-!
# Arguments

An argument is a tree. The leaves are premises and each inner node applies a
rule to sub-arguments, one for each antecedent. `Theory.arguments` builds every
non-circular argument the theory supports. That set is the universe the
semantics works over.
-/

namespace Lawn

inductive Argument where
  | premise (p : Premise)
  | apply (r : Rule) (subs : List Argument)
  deriving Inhabited

namespace Argument

def conclusion : Argument → Lit
  | premise p => p.claim
  | apply r _ => r.conclusion

/-- The rule applied at the root, if any. -/
def topRule? : Argument → Option Rule
  | premise _ => none
  | apply r _ => some r

mutual
/-- All sub-arguments, including the argument itself. -/
def subargs : Argument → List Argument
  | premise p => [premise p]
  | apply r subs => apply r subs :: subargsList subs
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
def rules : Argument → List Rule
  | premise _ => []
  | apply r subs => r :: rulesList subs
def rulesList : List Argument → List Rule
  | [] => []
  | a :: as => rules a ++ rulesList as
end

/-- The root's conclusion reappears beneath it. -/
def circular : Argument → Bool
  | premise _ => false
  | apply r subs => (subargsList subs).any (·.conclusion == r.conclusion)

mutual
def render (indent : String) : Argument → String
  | premise p => s!"{indent}{p.claim}    ⟵ {p.id} ({p.kind.describe})\n"
  | apply r subs =>
      s!"{indent}{r.conclusion}    ⟵ {r.id} · {r.authority}\n" ++
        renderList (indent ++ "  ") subs
def renderList (indent : String) : List Argument → String
  | [] => ""
  | a :: as => render indent a ++ renderList indent as
end

instance : ToString Argument := ⟨render ""⟩

end Argument

/-- Every way of picking one element from each list. -/
def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (cartesian rest).map (x :: ·)

namespace Theory

/-- Every non-circular argument of height at most `k`, each exactly once. -/
def build (t : Theory) : Nat → List Argument
  | 0 => t.premises.map .premise
  | k + 1 =>
    let prev := t.build k
    t.premises.map .premise ++ t.rules.flatMap fun r =>
      let choices := r.antecedents.map fun l => prev.filter (·.conclusion == l)
      (cartesian choices).filterMap fun subs =>
        let a := Argument.apply r subs
        if a.circular then none else some a

/-- Every non-circular argument. A non-circular argument uses each rule at most
once along any path, so its height is at most the number of rules. -/
def arguments (t : Theory) : List Argument := t.build t.rules.length

end Theory
end Lawn
