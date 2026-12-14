import Lawn.Burden

/-!
# Assumption ledger

The ledger is the legal counterpart of `#print axioms`. For a conclusion, it
reports:
* whether the conclusion is accepted,
* the premises and authorities it rests on,
* the challengers it survives, and how each is answered,
* if it is not accepted, the disputed premises the outcome turns on.

Use it with `#eval theory.report lit`.
-/

namespace Lawn

private def dedupBy {α : Type} (key : α → String) : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupBy key xs
    if rest.any (key · == key x) then rest else x :: rest

namespace Theory

private def premiseLines (ps : List Premise) : String :=
  String.join <| (dedupBy (·.id) ps).map fun p =>
    s!"  [{p.kind.describe}] {p.claim}    ({p.id}){if p.note.isEmpty then "" else " — " ++ p.note}\n"

private def stepLines (ss : List Step) : String :=
  String.join <| (dedupBy (·.name) ss).map fun s =>
    s!"  {s.name}: {s.conclusion}    · {s.rule.authority}\n"

def ledger (t : Theory) (l : Lit) : String := Id.run do
  let f := t.framework
  let g := f.grounded
  let ixs := indexed f.args
  let pro := ixs.filter fun (_, a) => a.conclusion == l
  let con := ixs.filter fun (_, a) => a.conclusion == l.negate
  let mut out := s!"── {l} ──\n"
  match pro.find? (fun (i, _) => g.contains i) with
  | some (i, a) =>
    out := out ++ "ACCEPTED (grounded)\n\nArgument:\n" ++ Argument.render "  " a
    out := out ++ "\nRests on premises:\n" ++ premiseLines a.premises
    unless a.steps.isEmpty do
      out := out ++ "\nRests on rules:\n" ++ stepLines a.steps
    let challengers := f.attackersOf i
    unless challengers.isEmpty do
      out := out ++ "\nSurvives challenges:\n"
      for j in challengers do
        let c := f.arg j
        let how := (t.defeats c a).map toString |>.getD "attacks"
        let answeredBy := (f.attackersOf j).filter g.contains
          |>.map (fun k => toString (f.arg k).conclusion)
        out := out ++ s!"  {c.conclusion} {how} it; answered by: {", ".intercalate answeredBy}\n"
      let defenders := challengers.flatMap fun j => (f.attackersOf j).filter g.contains
      let defence := defenders.flatMap fun k => (f.arg k).premises
      out := out ++ "\nAnswering those challenges rests on:\n" ++ premiseLines defence
        ++ stepLines (defenders.flatMap fun k => (f.arg k).steps)
  | none =>
    out := out ++ "NOT ACCEPTED\n"
    let listArgs := fun (title : String) (xs : List (Nat × Argument)) => Id.run do
      let mut s := s!"\n{title}:\n"
      if xs.isEmpty then s := s ++ "  (none)\n"
      for (i, a) in xs do
        s := s ++ s!"  [{f.label g i}]\n" ++ Argument.render "    " a
      return s
    out := out ++ listArgs s!"Arguments for {l}" pro
    out := out ++ listArgs s!"Arguments for {l.negate}" con
    -- Non-firm premises that stand against an undecided counter-argument.
    let undecided := ixs.filter fun (i, _) => f.label g i == .undecided
    let disputed := undecided.filterMap fun
      | (_, .premise p) =>
        if !p.firm && undecided.any (fun (_, b) => b.conclusion.contradicts p.claim)
        then some p else none
      | _ => none
    unless disputed.isEmpty do
      out := out ++ "\nThe outcome turns on:\n" ++ premiseLines disputed
    let unproven := t.unprovenPremises
    unless unproven.isEmpty do
      let b := t.onBurden
      let verdict :=
        if b.accepts l then "ACCEPTED"
        else if b.accepts l.negate then s!"REJECTED ({l.negate} accepted)"
        else "still not accepted"
      out := out ++ "\nOn the burden of proof, these allegations fail:\n" ++ premiseLines unproven
        ++ s!"  ⇒ {l}: {verdict}\n"
  out := out ++ s!"\nClosed world: {f.size} arguments built from {t.premises.length} premises and {t.rules.length} rules.\n"
  return out

def report (t : Theory) (l : Lit) : IO Unit := IO.println (t.ledger l)

/-- Every conclusion some rule instance reaches, with its verdict as the record
stands and on the burden of proof. Exceptions show up as `¬applicable(…)`. -/
def summary (t : Theory) : String :=
  let concls := dedup <| t.framework.args.filterMap fun
    | a@(.apply _ _) => some a.conclusion
    | .premise _ => none
  let strict := t.verdicts concls
  let burden := t.onBurden.verdicts concls
  let pad (s : String) (n : Nat) := s ++ "".pushn ' ' (n - s.length)
  let rows := (concls.zip (strict.zip burden)).map fun (l, v, b) =>
    s!"  {pad (toString v) 9} {pad (toString b) 9} {l}\n"
  s!"  {pad "record" 9} {pad "burden" 9} conclusion\n" ++ String.join rows ++
    s!"\nClosed world: {t.framework.size} arguments built from {t.premises.length} premises and {t.rules.length} rules.\n"

end Theory
end Lawn
