import Lawn

/-!
# Cal. Civ. Code §1950.5: residential security deposits

The vocabulary and rules of §1950.5 as amended by Stats. 2025, ch. 340 (AB 414),
effective January 1, 2026. Each rule cites the subdivision it encodes.

Conventions:
* The **tenant** is the plaintiff and the **landlord** the defendant.
* The rules are schemas with variables: `?d` for a deduction, `?s` for a
  successor in interest, `?l` for a landlord.
* A deduction counts only if `deduction_valid(d)` is accepted. A default rule
  concludes `¬deduction_valid(d)`, and the (e)(1) rule overrides it. Without
  proof from the landlord, the deduction therefore fails. This implements
  subdivision (m), which puts on the landlord "the burden of proof as to the
  reasonableness of the amounts claimed".

Not yet encoded: (c)(2)–(4) (advance rent, alterations, service-member
statements), the (f)(1)–(3) inspection procedure itself, the (h)(1) method of
return, (h)(3) good-faith estimates, the (g)(1) move-in photographs, the
successor provisions other than (k)(1) and (k)(3), and case law.
-/

namespace Lawn.CA.SecurityDeposit

/-- Authority for a subdivision of §1950.5, e.g. `sec "(e)(2)(A)"`. -/
def sec (sub : String) : Authority :=
  { cite := s!"Civ. Code §1950.5{sub}", level := .statute, jurisdiction := "CA",
    enacted := 20260101 }

/-! ## Vocabulary -/

inductive Category where
  /-- (b)(1) "a tenant's default in the payment of rent" -/
  | unpaidRent
  /-- (b)(2) "repair of damages to the premises" -/
  | repair
  /-- (b)(3) "cleaning of the premises upon termination of the tenancy" -/
  | cleaning
  /-- (b)(4) "restore, replace, or return personal property or appurtenances" -/
  | propertyRestoration
  deriving DecidableEq, Repr, Inhabited

def Category.name : Category → String
  | .unpaidRent => "unpaid_rent"
  | .repair => "repair"
  | .cleaning => "cleaning"
  | .propertyRestoration => "property_restoration"

/-- Repairs and cleaning: the deductions subject to (e)(2), (f)(4) and (h)(2). -/
def Category.isRepairOrCleaning : Category → Bool
  | .repair | .cleaning => true
  | _ => false

-- Per deduction
def claimed (d : Term)             : Atom := atom "deduction_claimed" [d]
def ofCategory (c : Category) (d : Term) : Atom := atom c.name [d]
def tenantCaused (d : Term)        : Atom := atom "damage_caused_by_tenant_or_guest" [d]
def restoresCleanliness (d : Term) : Atom := atom "cleaning_needed_to_restore_move_in_cleanliness" [d]
def leaseAuthorizes (d : Term)     : Atom := atom "lease_authorizes_use_of_security" [d]
def reasonable (d : Term)          : Atom := atom "amount_reasonably_necessary" [d]
def wearAndTear (d : Term)         : Atom := atom "ordinary_wear_and_tear" [d]
def preexisting (d : Term)         : Atom := atom "preexisting_condition" [d]
def notInInspection (d : Term)     : Atom := atom "not_in_initial_inspection_statement" [d]
def hiddenByPossessions (d : Term) : Atom := atom "hidden_by_tenant_possessions" [d]
def aroseAfterInspection (d : Term): Atom := atom "arose_after_initial_inspection" [d]
def undocumented (d : Term)        : Atom := atom "charges_not_documented" [d]
def unphotographed (d : Term)      : Atom := atom "photographs_not_provided" [d]
def authorized (d : Term)          : Atom := atom "authorized_purpose" [d]
def valid (d : Term)               : Atom := atom "deduction_valid" [d]
def wrongful (d : Term)            : Atom := atom "wrongfully_retained" [d]

-- Tenancy-wide
def initialInspection   : Atom := atom "initial_inspection_conducted"
def statementLate       : Atom := atom "itemized_statement_late_or_missing"
def smallDeductions     : Atom := atom "repairs_and_cleaning_total_at_most_125"
def docsWaived          : Atom := atom "tenant_validly_waived_documentation"
def docsRequested       : Atom := atom "tenant_requested_documentation_within_14_days"
def docsExcused         : Atom := atom "documentation_excused"
def photosRequired      : Atom := atom "move_out_photographs_required"
def violationH          : Atom := atom "noncompliance_with_subdivision_h"
def badFaith            : Atom := atom "landlord_acted_in_bad_faith"
def forfeits            : Atom := atom "landlord_forfeits_claim_to_security"
def unaccounted         : Atom := atom "security_retained_without_itemization"
def statutoryDamages    : Atom := atom "statutory_damages_available"
def exceedsOneMonth     : Atom := atom "security_exceeds_one_months_rent"
def withinTwoMonths     : Atom := atom "security_at_most_two_months_rent"
def smallLandlord       : Atom := atom "small_landlord"
def serviceMember       : Atom := atom "tenant_is_service_member"
def collectedBeforeCap  : Atom := atom "security_collected_before_2024_07_01"
def excessSecurity      : Atom := atom "excess_security_demanded"
def nonrefundableClause : Atom := atom "lease_calls_security_nonrefundable"
def clauseProhibited    : Atom := atom "nonrefundable_clause_prohibited"

-- Successors in interest
def successorOf (s l : Term)         : Atom := atom "successor_in_interest" [s, l]
def transferredTo (l s : Term)       : Atom := atom "security_transferred_to_successor" [l, s]
def returnedOnTransfer (l : Term)    : Atom := atom "security_returned_to_tenant_on_transfer" [l]
def goodFaithBelief (s : Term)       : Atom := atom "successor_good_faith_belief" [s]
def jointlyLiable (s l : Term)       : Atom := atom "jointly_and_severally_liable" [s, l]

/-! ## Rules

Each rule is a schema. `?d` ranges over deductions, `?s` over successors in
interest, and `?l` over landlords. The engine binds them by matching
antecedents against what the scenario establishes. -/

def D : Term := var "d"
def S : Term := var "s"
def L : Term := var "l"

/-- Rules about each deduction `?d`. -/
def deductionRules : List Rule := [
  -- (b): the permitted purposes
  { id := "b1", name := "default in payment of rent", authority := sec "(b)(1)",
    antecedents := [ofCategory .unpaidRent D], conclusion := authorized D },
  { id := "b2", name := "repair of damage caused by tenant or guest", authority := sec "(b)(2)",
    antecedents := [ofCategory .repair D, tenantCaused D], conclusion := authorized D },
  { id := "b3", name := "cleaning to move-in level of cleanliness", authority := sec "(b)(3)",
    antecedents := [ofCategory .cleaning D, restoresCleanliness D], conclusion := authorized D },
  { id := "b4", name := "restoring property, if the lease authorizes it", authority := sec "(b)(4)",
    antecedents := [ofCategory .propertyRestoration D, leaseAuthorizes D],
    conclusion := authorized D },
  -- (e)(1) and the (m) burden
  { id := "e1", name := "only amounts reasonably necessary for a (b) purpose",
    authority := sec "(e)(1)",
    antecedents := [authorized D, reasonable D], conclusion := valid D },
  { id := "burden", name := "landlord bears the burden on deductions", authority := sec "(m)",
    antecedents := [claimed D], conclusion := .neg (valid D) },
  -- (e)(2)(A)
  Rule.exception "e2A_wear" "e1" (sec "(e)(2)(A)") [wearAndTear D] (args := [D])
    (name := "no claim for ordinary wear and tear"),
  Rule.exception "e2A_pre" "e1" (sec "(e)(2)(A)") [preexisting D] (args := [D])
    (name := "no claim for conditions that preexisted the tenancy"),
  -- (f)(4), (f)(6). Intake records `not_in_initial_inspection_statement` only for
  -- repairs and cleaning, the deductions (f)(4) covers.
  Rule.exception "f4" "e1" (sec "(f)(4)") [initialInspection, notInInspection D] (args := [D])
    (name := "not identified at the initial inspection"),
  Rule.exception "f6_hidden" "f4" (sec "(f)(6)") [hiddenByPossessions D] (args := [D])
    (name := "not identified because of the tenant's possessions"),
  Rule.exception "f6_later" "f4" (sec "(f)(6)") [aroseAfterInspection D] (args := [D])
    (name := "arose after the initial inspection"),
  -- (h)(2), (h)(4). Intake records missing documents and photographs only for
  -- repairs and cleaning.
  { id := "h2", name := "copies of bills, invoices or receipts", authority := sec "(h)(2)(A)–(C)",
    antecedents := [undocumented D], conclusion := violationH },
  { id := "h2D", name := "photographs of repairs and cleaning", authority := sec "(h)(2)(D)",
    antecedents := [photosRequired, unphotographed D], conclusion := violationH },
  Rule.exception "h4" "h2" (sec "(h)(4)") [docsExcused, undocumented D] (args := [D]),
  Rule.exception "h4D" "h2D" (sec "(h)(4)") [docsExcused, unphotographed D] (args := [D]),
  -- (h)(7) and (m)
  Rule.exception "h7_forfeit" "e1" (sec "(h)(7)") [forfeits, claimed D] (args := [D])
    (name := "bad-faith noncompliance forfeits any claim"),
  { id := "wrongful", name := "retention without authority", authority := sec "(e)(1)",
    antecedents := [.neg (valid D)], conclusion := wrongful D },
  { id := "m", name := "bad-faith retention", authority := sec "(m)",
    antecedents := [badFaith, wrongful D], conclusion := statutoryDamages }
]

/-- Rules about the tenancy as a whole. -/
def tenancyRules : List Rule := [
  { id := "h1", name := "itemized statement within 21 days", authority := sec "(h)(1)",
    antecedents := [statementLate], conclusion := violationH },
  { id := "h4A", name := "repairs and cleaning ≤ $125", authority := sec "(h)(4)(A)",
    antecedents := [smallDeductions], conclusion := docsExcused },
  { id := "h4B", name := "tenant's waiver", authority := sec "(h)(4)(B)",
    antecedents := [docsWaived], conclusion := docsExcused },
  Rule.exception "h5A" "h4A" (sec "(h)(5)") [docsRequested]
    (name := "tenant requested documentation within 14 days"),
  Rule.exception "h5B" "h4B" (sec "(h)(5)") [docsRequested]
    (name := "tenant requested documentation within 14 days"),
  { id := "h7", name := "bad-faith noncompliance with (h)", authority := sec "(h)(7)",
    antecedents := [badFaith, violationH], conclusion := forfeits },
  { id := "m_unaccounted", name := "bad-faith retention without itemization",
    authority := sec "(m)",
    antecedents := [badFaith, unaccounted], conclusion := statutoryDamages },
  { id := "c1", name := "security capped at one month's rent", authority := sec "(c)(1)",
    antecedents := [exceedsOneMonth], conclusion := excessSecurity },
  Rule.exception "c5" "c1" (sec "(c)(5)")
    [smallLandlord, withinTwoMonths, .neg serviceMember]
    (name := "small landlord may take two months' rent, except from a service member"),
  Rule.exception "c6" "c1" (sec "(c)(6)") [collectedBeforeCap]
    (name := "cap does not apply to security collected before July 1, 2024"),
  { id := "n", name := "no \"nonrefundable\" security", authority := sec "(n)",
    antecedents := [nonrefundableClause], conclusion := clauseProhibited }
]

/-- Rules about successors in interest: `?s` succeeded landlord `?l`. -/
def successorRules : List Rule := [
  { id := "k1", name := "successor liable if the security was neither transferred nor returned",
    authority := sec "(k)(1)",
    antecedents := [successorOf S L, .neg (transferredTo L S), .neg (returnedOnTransfer L)],
    conclusion := jointlyLiable S L },
  Rule.exception "k3" "k1" (sec "(k)(3)") [goodFaithBelief S, successorOf S L] (args := [S, L])
    (name := "successor's good-faith belief after reasonable inquiry")
]

def rules : List Rule := deductionRules ++ tenancyRules ++ successorRules

/-- Explicit priorities: (e)(1) overrides the (m) default against a deduction. -/
def priorities : List (String × String) := [("e1", "burden")]

/-- The library's rules with no premises: what a draft builds on, and the
reference theory for provenance checks. -/
def base : Theory := { rules, premises := [], priorities }

end Lawn.CA.SecurityDeposit
