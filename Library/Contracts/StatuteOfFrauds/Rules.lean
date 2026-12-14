import Lawn

/-!
# The UCC statute of frauds (§2-201)

The statute of frauds for contracts for the sale of goods, as UCC §2-201
states it, and nothing else: no case law, no Restatement, no general
contract law.

* **(1)** A contract for the sale of goods for $500 or more is not
  enforceable without a sufficient writing signed by the party against whom
  enforcement is sought.
* **(2)** Between merchants, a written confirmation that the recipient has
  reason to know of satisfies (1) against the recipient, unless the recipient
  gives written notice of objection within 10 days.
* **(3)** A contract that fails (1) "but which is valid in other respects is
  enforceable" (a) for specially manufactured goods, after a substantial
  beginning before notice of repudiation; (b) if the party against whom
  enforcement is sought admits in court that a contract was made; (c) for
  goods paid for and accepted, or received and accepted.

All rules take a contract variable `?c`. The library only says when §2-201
bars or permits enforcement. Everything else is a fact the case supplies:
that the contract is a `sale_of_goods`, that it is `valid_in_other_respects`
(formation and other defences), and the facts behind each exception.
Without a §2-201 issue, the library says nothing about enforceability.

Simplifications: quantity is not modelled. A writing under (1) makes the
contract enforceable only up to the quantity it shows, (3)(b) only up to the
quantity admitted, and (3)(c) only "with respect to goods" paid for or
received and accepted; here each applies to the whole contract. The writing
requirement is a single fact, `signed_writing(?c)`: a writing sufficient under
(1) and signed by the party against whom enforcement is sought.

Source: checked on 2026-12-14 against the text at law.cornell.edu/ucc/2/2-201
($500 threshold, 10-day objection period, the (3)(a)–(c) exceptions).
-/

namespace Lawn.Contracts.StatuteOfFrauds

def C : Term := var "c"

/-! ## Vocabulary -/

def enforceable (c : Term)              : Atom := atom "enforceable" [c]
def saleOfGoods (c : Term)              : Atom := atom "sale_of_goods" [c]
def priceAtLeast500 (c : Term)          : Atom := atom "price_at_least_500" [c]
def signedWriting (c : Term)            : Atom := atom "signed_writing" [c]
def validInOtherRespects (c : Term)     : Atom := atom "valid_in_other_respects" [c]
def betweenMerchants (c : Term)         : Atom := atom "between_merchants" [c]
def confirmationSent (c : Term)         : Atom := atom "written_confirmation_sent_within_reasonable_time" [c]
def recipientKnewContents (c : Term)    : Atom := atom "recipient_had_reason_to_know_contents" [c]
def objectionWithin10Days (c : Term)    : Atom := atom "written_objection_within_10_days" [c]
def speciallyManufactured (c : Term)    : Atom := atom "specially_manufactured_goods" [c]
def substantialBeginning (c : Term)     : Atom := atom "substantial_beginning_before_repudiation" [c]
def admittedInCourt (c : Term)          : Atom := atom "contract_admitted_in_court" [c]
def goodsReceivedAccepted (c : Term)    : Atom := atom "goods_received_and_accepted" [c]
def paymentMadeAccepted (c : Term)      : Atom := atom "payment_made_and_accepted" [c]

/-! ## Rules -/

def ucc (sub : String) : Authority :=
  { cite := s!"UCC §2-201{sub}", level := .statute }

/-- The (3) exceptions: a contract valid in other respects is enforceable. -/
private def subsection3 (id letter name : String) (conditions : List Lit) : Rule :=
  { id, name, authority := ucc s!"(3)({letter})",
    antecedents := .pos (validInOtherRespects C) :: conditions,
    conclusion := .pos (enforceable C) }

def rules : List Rule := [
  { id := "sof", name := "no signed writing: a sale of goods for $500 or more is not enforceable",
    authority := ucc "(1)",
    antecedents := [.pos (saleOfGoods C), .pos (priceAtLeast500 C), .neg (signedWriting C)],
    conclusion := .neg (enforceable C) },
  Rule.exception "sof_merchant_confirmation" "sof" (ucc "(2)")
    [.pos (betweenMerchants C), .pos (confirmationSent C), .pos (recipientKnewContents C),
     .neg (objectionWithin10Days C)] (args := [C])
    (name := "merchant's confirmation, no objection within 10 days"),
  subsection3 "sof_special_manufacture" "a" "specially manufactured goods, substantial beginning"
    [.pos (speciallyManufactured C), .pos (substantialBeginning C)],
  subsection3 "sof_admission" "b" "contract admitted in pleading, testimony or otherwise in court"
    [.pos (admittedInCourt C)],
  subsection3 "sof_goods_accepted" "c" "goods received and accepted"
    [.pos (goodsReceivedAccepted C)],
  subsection3 "sof_payment_accepted" "c" "payment made and accepted"
    [.pos (paymentMadeAccepted C)]
]

/-- (3) prevails over (1): it applies to "a contract which does not satisfy the
requirements of subsection (1)". -/
def priorities : List (String × String) :=
  ["sof_special_manufacture", "sof_admission", "sof_goods_accepted", "sof_payment_accepted"].map
    (·, "sof")

/-- The §2-201 rules with no premises: what a draft builds on, and the
library's reference theory for provenance checks. -/
def base : Theory := { rules, premises := [], priorities }

theorem rules_well_formed : base.WellFormed := by ledger

end Lawn.Contracts.StatuteOfFrauds
