import Library.California.SecurityDeposit.Scenario

/-!
# Golden scenarios for §1950.5

Each scenario's expected outcome is a theorem checked by the kernel. These are
hand-built hypotheticals, not reported decisions, and a California
practitioner should review them before anyone relies on the library.

Amounts are in cents.
-/

namespace Lawn.CA.SecurityDeposit.Tests
open Lawn Lawn.CA.SecurityDeposit

/-- A tenancy that ended on March 1, 2026, with a $2,000 deposit on $2,000 rent. -/
def base : Scenario :=
  { monthlyRent := 200000, security := 200000, collected := ⟨2025, 1, 1⟩,
    vacated := ⟨2026, 3, 1⟩, statementFurnished := some ⟨2026, 3, 15⟩, refunded := 200000 }

/-! ## 1. A compliant return -/

def compliant : Scenario :=
  { base with
    name := "Compliant return: documented $150 cleaning, statement on day 14"
    refunded := 185000
    deductions := [
      { id := "clean", description := "move-out cleaning", category := .cleaning,
        amount := 15000, restoresCleanliness := .agreed true, reasonable := .agreed true } ] }

theorem compliant_nothing_owed :
    (compliant.outcome).refundAtMost = 0 ∧
    (compliant.outcome).statutoryDamages = .rejected := by
  decide +kernel

/-! ## 2. Disputed wear and tear -/

def carpet : Scenario :=
  { base with
    name := "Carpet replacement: tenant says wear and tear"
    refunded := 140000
    deductions := [
      { id := "carpet", description := "replace bedroom carpet", category := .repair,
        amount := 60000, tenantCaused := .disputed, wearAndTear := .disputed,
        reasonable := .agreed true } ] }

-- As the record stands, the deduction is open: the tenant is owed $0 to $600.
theorem carpet_open :
    (carpet.outcome .strict).refundAtLeast = 0 ∧
    (carpet.outcome .strict).refundAtMost = 60000 := by
  decide +kernel

-- The landlord bears the burden under (m), so on the burden the deduction fails.
theorem carpet_on_burden : (carpet.outcome).refundAtMost = 60000 ∧
    (carpet.outcome).refundAtLeast = 60000 := by
  decide +kernel

/-! ## 3. Late statement in bad faith -/

def lateBadFaith : Scenario :=
  { base with
    name := "Statement 40 days late, bad faith found"
    statementFurnished := some ⟨2026, 4, 10⟩
    refunded := 170000
    badFaith := .found true
    deductions := [
      { id := "clean", description := "move-out cleaning", category := .cleaning,
        amount := 30000, restoresCleanliness := .agreed true, reasonable := .agreed true } ] }

-- (h)(7) forfeits the whole claim, and (m) exposes the landlord to up to $4,000.
theorem lateBadFaith_forfeits :
    (lateBadFaith.outcome).forfeited = .accepted ∧
    (lateBadFaith.outcome).refundAtMost = 30000 ∧
    (lateBadFaith.outcome).statutoryDamages = .accepted ∧
    (lateBadFaith.outcome).statutoryDamagesCap = 400000 := by
  decide +kernel

-- A late statement without bad faith does not forfeit a proper deduction.
theorem late_without_bad_faith :
    ({ lateBadFaith with badFaith := .unaddressed }.outcome).refundAtMost = 0 := by
  decide +kernel

/-! ## 4. The $125 documentation threshold -/

def smallUndocumented : Scenario :=
  { base with
    name := "$100 cleaning, no receipts or photos, bad faith found"
    refunded := 190000
    badFaith := .found true
    deductions := [
      { id := "clean", description := "move-out cleaning", category := .cleaning,
        amount := 10000, restoresCleanliness := .agreed true, reasonable := .agreed true,
        documented := false, photographed := false } ] }

-- At $125 or less, (h)(4)(A) excuses documentation: no violation, no forfeiture.
theorem small_excused :
    (smallUndocumented.outcome).forfeited = .rejected ∧
    (smallUndocumented.outcome).refundAtMost = 0 := by
  decide +kernel

-- A timely request under (h)(5) revives the duty, so bad-faith noncompliance forfeits.
theorem small_requested :
    ({ smallUndocumented with documentationRequested := true }.outcome).forfeited = .accepted ∧
    ({ smallUndocumented with documentationRequested := true }.outcome).refundAtMost = 10000 := by
  decide +kernel

/-! ## 5. The initial inspection -/

def inspection : Scenario :=
  { base with
    name := "Wall damage missing from the initial-inspection statement"
    refunded := 160000
    initialInspection := true
    deductions := [
      { id := "wall", description := "patch and paint wall", category := .repair,
        amount := 40000, tenantCaused := .agreed true, reasonable := .agreed true,
        inInspectionStatement := false } ] }

-- (f)(4) bars a repair not identified at the initial inspection…
theorem inspection_bars : (inspection.outcome).refundAtMost = 40000 := by
  decide +kernel

-- …unless (f)(6) applies: the tenant's possessions hid it.
theorem inspection_hidden :
    ({ inspection with
        deductions := inspection.deductions.map fun (x : Deduction) =>
          { x with hiddenByPossessions := .found true } }.outcome).refundAtMost = 0 := by
  decide +kernel

/-! ## 6. The deposit cap -/

def twoMonths : Scenario :=
  { base with
    name := "Two months' rent collected in August 2024"
    security := 400000
    refunded := 400000
    collected := ⟨2024, 8, 1⟩ }

theorem cap_exceeded : (twoMonths.outcome).excessSecurity = .accepted := by
  decide +kernel

theorem cap_small_landlord :
    ({ twoMonths with smallLandlord := true }.outcome).excessSecurity = .rejected := by
  decide +kernel

theorem cap_small_landlord_service_member :
    ({ twoMonths with smallLandlord := true, serviceMember := true }.outcome).excessSecurity
      = .accepted := by
  decide +kernel

theorem cap_before_effective_date :
    ({ twoMonths with collected := ⟨2024, 1, 1⟩ }.outcome).excessSecurity = .rejected := by
  decide +kernel

/-! ## 7. "Nonrefundable" -/

theorem nonrefundable :
    ({ base with nonrefundableClause := true }.outcome).nonrefundableClause = .accepted := by
  decide +kernel

/-! ## 8. Successors in interest (two variables: ?s and ?l) -/

def sold : Scenario :=
  { base with
    name := "Building sold twice; security went with only one sale"
    landlord := "olivia"
    successors := [
      { name := "pine_llc", transferred := true },
      { name := "oak_llc", transferred := false },
      { name := "elm_llc", transferred := false, goodFaithBelief := .disputed } ] }

-- (k)(1) binds ?s := oak_llc, ?l := olivia: no transfer and no return to the tenant.
theorem sold_oak_liable :
    (sold.outcome).successors.lookup "oak_llc" = some .accepted := by
  decide +kernel

-- The security was transferred to pine_llc, so (k)(1) does not apply to it.
theorem sold_pine_not_liable :
    (sold.outcome).successors.lookup "pine_llc" = some .rejected := by
  decide +kernel

-- Elm's (k)(3) good faith is disputed: open on the record, and on the burden
-- (which elm bears) elm is liable.
theorem sold_elm :
    (sold.outcome .strict).successors.lookup "elm_llc" = some .open ∧
    (sold.outcome).successors.lookup "elm_llc" = some .accepted := by
  decide +kernel

-- If the landlord returned the security to the tenant instead, no successor is liable.
theorem sold_returned :
    ({ sold with returnedOnTransfer := true }.outcome).successors.all (·.2 == Verdict.rejected) := by
  decide +kernel

/-! ## Well-formedness

Every schema binds the variables in its conclusion, and every exception names
its target's variables correctly. -/

theorem rules_well_formed : sold.theory.WellFormed ∧ carpet.theory.WellFormed := by
  decide +kernel

/-! ## Reports -/

#eval carpet.report
#eval lateBadFaith.report
#eval carpet.explain (.pos (valid "carpet"))
#eval sold.report

end Lawn.CA.SecurityDeposit.Tests
