import Library.California.SecurityDeposit.Statute

/-!
# Intake, outcome and report

A `Scenario` is a user's account of a tenancy. It holds the dates and amounts,
each deduction the landlord claimed, and each side's position on the issues
§1950.5 makes relevant. `Scenario.theory` compiles it into a `Theory`.
`Scenario.outcome` reads off which deductions stand and what the tenant
can recover.
-/

namespace Lawn.CA.SecurityDeposit

/-- A deduction the landlord took from the security. -/
structure Deduction where
  id : String
  description : String := ""
  category : Category
  amount : Cents
  /-- (b)(2): damage caused by the tenant or a guest. The landlord must prove it. -/
  tenantCaused : Fact := .unaddressed
  /-- (b)(3): cleaning needed to restore move-in cleanliness. The landlord must prove it. -/
  restoresCleanliness : Fact := .unaddressed
  /-- (b)(4): the lease authorizes applying the security. The landlord must prove it. -/
  leaseAuthorizes : Fact := .unaddressed
  /-- (e)(1), (m): the amount is reasonably necessary. The landlord must prove it. -/
  reasonable : Fact := .unaddressed
  /-- (e)(2)(A): ordinary wear and tear. Under (m) the landlord must prove it is not. -/
  wearAndTear : Fact := .unaddressed
  /-- (e)(2)(A): the condition preexisted the tenancy. Under (m) the landlord
  must prove it did not. -/
  preexisting : Fact := .unaddressed
  /-- (f)(2): listed in the itemized statement given at the initial inspection. -/
  inInspectionStatement : Bool := true
  /-- (f)(6): not identified at the inspection because of the tenant's possessions. -/
  hiddenByPossessions : Fact := .unaddressed
  /-- (f)(6): arose after the initial inspection. -/
  aroseAfterInspection : Fact := .unaddressed
  /-- (h)(2)(A)–(C): bills, invoices or receipts (or time and rate) were provided. -/
  documented : Bool := true
  /-- (h)(2)(D): photographs were provided. -/
  photographed : Bool := true
  deriving Repr, Inhabited

/-- Someone who took over the landlord's interest in the premises (§1950.5(i)). -/
structure Successor where
  name : String
  /-- (i)(1): the landlord transferred the remaining security to this successor. -/
  transferred : Bool
  /-- (k)(3): good-faith belief, after inquiry and reasonable investigation, that the
  security was transferred or returned. The successor must prove it. -/
  goodFaithBelief : Fact := .unaddressed
  deriving Repr, Inhabited

structure Scenario where
  name : String := ""
  landlord : String := "landlord"
  monthlyRent : Cents
  security : Cents
  /-- When the security was collected. Determines whether the (c) cap applies. -/
  collected : Date
  /-- When the tenant vacated. Starts the 21-day clock in (h)(1). -/
  vacated : Date
  /-- When the itemized statement was furnished, if it was. -/
  statementFurnished : Option Date
  /-- Amount of security returned to the tenant. -/
  refunded : Cents
  deductions : List Deduction := []
  /-- (c)(5)(A): natural person or LLC of natural persons, owning at most two
  properties with at most four units in total. -/
  smallLandlord : Bool := false
  /-- (c)(5)(B): the tenant is a service member. -/
  serviceMember : Bool := false
  /-- (f): an initial inspection took place. -/
  initialInspection : Bool := false
  /-- (h)(4)(B): a valid, timely written waiver of the documentation rights. -/
  documentationWaived : Bool := false
  /-- (h)(5): the tenant asked for documentation within 14 days of the statement. -/
  documentationRequested : Bool := false
  /-- (n): the lease calls the security "nonrefundable". -/
  nonrefundableClause : Bool := false
  /-- Bad faith, for (h)(7) and (m). The tenant must prove it. -/
  badFaith : Fact := .unaddressed
  /-- Successors in interest to the landlord. -/
  successors : List Successor := []
  /-- (i)(2): on transferring its interest, the landlord returned the remaining
  security to the tenant. -/
  returnedOnTransfer : Bool := false
  deriving Repr, Inhabited

/-! ## Compiling a scenario into a theory -/

namespace Deduction

def premises (x : Deduction) (s : Scenario) : List Premise :=
  let d := x.id
  let landlord := Party.defendant
  [ derived s!"{d}.claimed" (SecurityDeposit.claimed d) true
      s!"{dollars (x.amount)} deducted for {x.description}",
    derived s!"{d}.category" (SecurityDeposit.ofCategory x.category d) true "category in the itemized statement" ]
  ++ x.tenantCaused.premises s!"{d}.caused" (SecurityDeposit.tenantCaused d) landlord
  ++ x.restoresCleanliness.premises s!"{d}.cleanliness" (SecurityDeposit.restoresCleanliness d) landlord
  ++ x.leaseAuthorizes.premises s!"{d}.lease" (SecurityDeposit.leaseAuthorizes d) landlord
  ++ x.reasonable.premises s!"{d}.reasonable" (SecurityDeposit.reasonable d) landlord
  ++ x.wearAndTear.premises s!"{d}.wear" (SecurityDeposit.wearAndTear d) landlord (side := false)
  ++ x.preexisting.premises s!"{d}.preexisting" (SecurityDeposit.preexisting d) landlord (side := false)
  ++ x.hiddenByPossessions.premises s!"{d}.hidden" (SecurityDeposit.hiddenByPossessions d) landlord
  ++ x.aroseAfterInspection.premises s!"{d}.later" (SecurityDeposit.aroseAfterInspection d) landlord
  ++ (if s.initialInspection && !x.inInspectionStatement && x.category.isRepairOrCleaning then
        [derived s!"{d}.notInspected" (SecurityDeposit.notInInspection d) true
          "not listed in the initial-inspection statement"] else [])
  ++ (if !x.documented && x.category.isRepairOrCleaning then
        [derived s!"{d}.undocumented" (SecurityDeposit.undocumented d) true "no bills, invoices or receipts provided"]
      else [])
  ++ (if !x.photographed && x.category.isRepairOrCleaning then
        [derived s!"{d}.unphotographed" (SecurityDeposit.unphotographed d) true "no photographs provided"]
      else [])

end Deduction

namespace Scenario

def repairAndCleaningTotal (s : Scenario) : Cents :=
  (s.deductions.filter (·.category.isRepairOrCleaning)).foldl (· + ·.amount) 0

def deductedTotal (s : Scenario) : Cents := s.deductions.foldl (· + ·.amount) 0

def statementIsLate (s : Scenario) : Bool :=
  match s.statementFurnished with
  | none => true
  | some d => Date.daysBetween s.vacated d > 21

def capStart : Date := ⟨2024, 7, 1⟩
def photoStart : Date := ⟨2025, 4, 1⟩

def premises (s : Scenario) : List Premise :=
  let flag (id : String) (a : Atom) (b : Bool) (how : String) : List Premise :=
    if b then [derived id a true how] else []
  flag "statementLate" statementLate s.statementIsLate
      (match s.statementFurnished with
       | none => "no itemized statement furnished"
       | some d => s!"furnished {d}, {Date.daysBetween s.vacated d} days after vacating on {s.vacated}")
  ++ flag "smallDeductions" smallDeductions (s.repairAndCleaningTotal ≤ 12500)
      s!"repairs and cleaning total {dollars (s.repairAndCleaningTotal)}"
  ++ flag "photosRequired" photosRequired (Date.le photoStart s.vacated)
      s!"possession returned {s.vacated}, on or after {photoStart}"
  ++ flag "unaccounted" unaccounted (s.refunded + s.deductedTotal < s.security)
      s!"{dollars (s.security)} security − {dollars (s.refunded)} refunded − {dollars (s.deductedTotal)} itemized"
  ++ flag "exceedsOneMonth" exceedsOneMonth (s.security > s.monthlyRent)
      s!"security {dollars (s.security)}, rent {dollars (s.monthlyRent)}"
  ++ flag "withinTwoMonths" withinTwoMonths (s.security ≤ 2 * s.monthlyRent)
      s!"security {dollars (s.security)}, two months' rent {dollars ((2 * s.monthlyRent))}"
  ++ flag "collectedBefore" collectedBeforeCap (Date.lt s.collected capStart)
      s!"collected {s.collected}"
  ++ flag "smallLandlord" SecurityDeposit.smallLandlord s.smallLandlord "per intake"
  ++ [derived "serviceMember" SecurityDeposit.serviceMember s.serviceMember "per intake"]
  ++ flag "initialInspection" SecurityDeposit.initialInspection s.initialInspection "per intake"
  ++ flag "waiver" docsWaived s.documentationWaived "per intake"
  ++ flag "docsRequested" docsRequested s.documentationRequested "per intake"
  ++ flag "nonrefundable" SecurityDeposit.nonrefundableClause s.nonrefundableClause "per intake"
  ++ s.badFaith.premises "badFaith" SecurityDeposit.badFaith .plaintiff
  ++ s.deductions.flatMap (·.premises s)
  ++ (if s.successors.isEmpty then [] else
      [derived "returnedOnTransfer" (SecurityDeposit.returnedOnTransfer s.landlord) s.returnedOnTransfer
        "per intake"])
  ++ s.successors.flatMap fun x =>
      [derived s!"{x.name}.successor" (successorOf x.name s.landlord) true "per intake",
       derived s!"{x.name}.transferred" (transferredTo s.landlord x.name) x.transferred
        "per intake"]
      ++ x.goodFaithBelief.premises s!"{x.name}.goodFaith" (goodFaithBelief x.name) .defendant

def theory (s : Scenario) : Theory where
  premises := s.premises
  rules := SecurityDeposit.rules
  priorities := SecurityDeposit.priorities

/-! ## Outcome -/

inductive Mode where
  /-- Grounded semantics only. Unresolved disputes stay open. -/
  | strict
  /-- Unresolved disputes are decided against the party bearing the burden. -/
  | onBurden
  deriving DecidableEq, Repr

structure Outcome where
  /-- Each deduction with its verdict on `deduction_valid`. -/
  deductions : List (Deduction × Verdict)
  forfeited : Verdict
  statutoryDamages : Verdict
  excessSecurity : Verdict
  nonrefundableClause : Verdict
  /-- What the tenant is owed if every open deduction is upheld. -/
  refundAtLeast : Cents
  /-- What the tenant is owed if every open deduction fails. -/
  refundAtMost : Cents
  /-- Statutory damages under (m) are "up to twice the amount of the security". -/
  statutoryDamagesCap : Cents
  /-- Each successor with its verdict on joint and several liability under (k)(1). -/
  successors : List (String × Verdict)
  deriving Repr

def outcome (s : Scenario) (mode : Mode := .onBurden) : Outcome :=
  let t := match mode with
    | .strict => s.theory
    | .onBurden => s.theory.onBurden
  let ds := s.deductions
  let vs := t.verdicts <|
    [.pos forfeits, .pos statutoryDamages, .pos excessSecurity, .pos clauseProhibited]
      ++ ds.map (fun x => .pos (valid x.id))
      ++ s.successors.map (fun x => .pos (jointlyLiable x.name s.landlord))
  let v (i : Nat) := vs.getD i .rejected
  let dvs := ds.zip (vs.drop 4)
  let kept (p : Verdict → Bool) :=
    (dvs.filter (fun (_, w) => p w)).foldl (fun acc (x, _) => acc + x.amount) 0
  let owed (allowed : Cents) := s.security - s.refunded - allowed
  { deductions := dvs
    forfeited := v 0
    statutoryDamages := v 1
    excessSecurity := v 2
    nonrefundableClause := v 3
    refundAtLeast := owed (kept fun w => w != .rejected)
    refundAtMost := owed (kept fun w => w == .accepted)
    statutoryDamagesCap := if v 1 == .rejected then 0 else 2 * s.security
    successors := s.successors.map (·.name) |>.zip (vs.drop (4 + ds.length)) }

/-! ## Report -/

def Outcome.render (o : Outcome) : String :=
  let lines := o.deductions.map fun (x, w) =>
    s!"  {x.id}  {dollars (x.amount)}  {x.description}: {w}\n"
  let refund :=
    if o.refundAtLeast == o.refundAtMost then dollars o.refundAtLeast
    else s!"{dollars (o.refundAtLeast)} – {dollars (o.refundAtMost)}"
  "Deductions:\n" ++ String.join lines ++
  s!"Security owed to tenant: {refund}\n" ++
  s!"Forfeiture under (h)(7): {o.forfeited}\n" ++
  s!"Statutory damages under (m): {o.statutoryDamages}" ++
    (if o.statutoryDamagesCap > 0 then s!" (up to {dollars (o.statutoryDamagesCap)})" else "") ++ "\n" ++
  s!"Excess security under (c): {o.excessSecurity}\n" ++
  s!"\"Nonrefundable\" clause prohibited under (n): {o.nonrefundableClause}\n" ++
  String.join (o.successors.map fun (n, w) =>
    s!"Successor {n} jointly and severally liable under (k)(1): {w}\n")

def report (s : Scenario) : IO Unit := do
  IO.println s!"══ {s.name} ══"
  IO.println "\n── As the record stands (unresolved disputes left open) ──"
  IO.println (s.outcome .strict).render
  IO.println "── On the burden of proof ──"
  IO.println (s.outcome .onBurden).render

/-- The full ledger for one conclusion, e.g. `s.explain (.pos (valid "carpet"))`. -/
def explain (s : Scenario) (l : Lit) : IO Unit := s.theory.report l

end Scenario
end Lawn.CA.SecurityDeposit
