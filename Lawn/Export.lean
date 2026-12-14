import Lean.Data.Json
import Lawn.Rule

/-!
# Exporting a theory as JSON

Tools outside Lean, such as the web UI, read a theory's structure through
`Theory.toJson`. Literals are rendered as text (`¬pred(a, ?x)`). An exception
(a rule concluding `¬applicable(r, args…)`) is reported with its target and
arguments.
-/

namespace Lawn
open Lean (Json)

private def str (s : String) : Json := Json.str s

def Level.key : Level → String
  | .constitution => "constitution"
  | .statute => "statute"
  | .regulation => "regulation"
  | .bindingPrecedent => "bindingPrecedent"
  | .persuasivePrecedent => "persuasivePrecedent"
  | .secondary => "secondary"

def Authority.toJson (a : Authority) : Json :=
  Json.mkObj [("cite", str a.cite), ("level", str a.level.key),
    ("jurisdiction", str a.jurisdiction), ("enacted", Json.num a.enacted),
    ("needsReview", Json.bool a.needsReview), ("quote", str a.quote)]

def Rule.toJson (r : Rule) : Json :=
  let base := [("id", str r.id), ("name", str r.name), ("authority", r.authority.toJson),
    ("antecedents", Json.arr (r.antecedents.map (str ∘ toString)).toArray)]
  match r.conclusion with
  | .neg { pred := "applicable", args := .const target :: args } =>
    Json.mkObj (base ++ [("conclusion", str ""), ("exception_of", str target),
      ("exception_args", Json.arr (args.map (str ∘ toString)).toArray)])
  | c => Json.mkObj (base ++ [("conclusion", str (toString c)), ("exception_of", str ""),
      ("exception_args", Json.arr #[])])

private def Party.key : Party → String
  | .plaintiff => "plaintiff" | .defendant => "defendant"
  | .prosecution => "prosecution" | .nobody => "nobody"

private def Standard.key : Standard → String
  | .preponderance => "preponderance"
  | .clearAndConvincing => "clearAndConvincing"
  | .beyondReasonableDoubt => "beyondReasonableDoubt"

def Premise.toJson (p : Premise) : Json :=
  let (kind, burden, standard, auth) : String × Party × Standard × Option Authority :=
    match p.kind with
    | .fact .stipulated b s => ("stipulated", b, s, none)
    | .fact .found b s => ("found", b, s, none)
    | .fact .alleged b s => ("alleged", b, s, none)
    | .interpretation a => ("interpretation", .nobody, .preponderance, some a)
    | .assumption => ("assumption", .nobody, .preponderance, none)
    | .derived _ => ("derived", .nobody, .preponderance, none)
  let note := match p.kind with
    | .derived how => if p.note.isEmpty then how else p.note
    | _ => p.note
  Json.mkObj [("id", str p.id), ("claim", str (toString p.claim)), ("kind", str kind),
    ("burden", str burden.key), ("standard", str standard.key), ("note", str note),
    ("authority", match auth with | some a => a.toJson | none => Json.null)]

def Theory.toJson (t : Theory) : Json :=
  Json.mkObj [
    ("rules", Json.arr (t.rules.map Rule.toJson).toArray),
    ("premises", Json.arr (t.premises.map Premise.toJson).toArray),
    ("priorities", Json.arr (t.priorities.map fun (w, l) =>
      Json.mkObj [("winner", str w), ("loser", str l)]).toArray),
    ("problems", Json.arr (t.problems.map str).toArray)]

end Lawn
