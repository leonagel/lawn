import Lawn

/-!
# The UCC statute of frauds (§2-201)

Rules for whether a contract for the sale of goods is enforceable without a
signed writing. They follow the official text of UCC §2-201, as most states
enacted it (the $500 threshold; the 2003 amendments, which raised it to
$5,000, were withdrawn without having been adopted). They also include the
common-law formation rule that a statute of frauds defence presupposes.

All rules take a contract variable `?c`. A case supplies ground facts about its
own contract, e.g. `offer("c1")`, and asks about `enforceable("c1")`.

Exceptions to §2-201(1), each undercutting rule `sof`:
* (2) merchant's written confirmation, without a timely objection;
* (3)(a) specially manufactured goods, after a substantial beginning;
* (3)(b) admission in court that a contract was made;
* (3)(c) goods received and accepted, or payment made and accepted.

Simplifications: the quantity limits in (3)(b) and (3)(c) ("but not beyond
the quantity…") are not modelled, so these exceptions make the whole contract
enforceable. The writing requirement is a single fact, `signed_writing(?c)`,
meaning a writing signed by the party against whom enforcement is sought that
is sufficient under §2-201(1).
-/

namespace Lawn.Contracts.StatuteOfFrauds

def C : Term := var "c"

/-! ## Vocabulary -/

def offer (c : Term)                    : Atom := atom "offer" [c]
def acceptance (c : Term)               : Atom := atom "acceptance" [c]
def consideration (c : Term)            : Atom := atom "consideration" [c]
def contractFormed (c : Term)           : Atom := atom "contract_formed" [c]
def enforceable (c : Term)              : Atom := atom "enforceable" [c]
def saleOfGoods (c : Term)              : Atom := atom "sale_of_goods" [c]
def softwareLicense (c : Term)          : Atom := atom "software_license" [c]
def priceAtLeast500 (c : Term)          : Atom := atom "price_at_least_500" [c]
def signedWriting (c : Term)            : Atom := atom "signed_writing" [c]
def betweenMerchants (c : Term)         : Atom := atom "between_merchants" [c]
def confirmationSent (c : Term)         : Atom := atom "written_confirmation_sent_within_reasonable_time" [c]
def recipientKnewContents (c : Term)    : Atom := atom "recipient_had_reason_to_know_contents" [c]
def objectionWithin10Days (c : Term)    : Atom := atom "written_objection_within_10_days" [c]
def speciallyManufactured (c : Term)    : Atom := atom "specially_manufactured_goods" [c]
def substantialBeginning (c : Term)     : Atom := atom "substantial_beginning_before_repudiation" [c]
def admittedInCourt (c : Term)          : Atom := atom "contract_admitted_in_court" [c]
def goodsReceivedAccepted (c : Term)    : Atom := atom "goods_received_and_accepted" [c]
def paymentMadeAccepted (c : Term)      : Atom := atom "payment_made_and_accepted" [c]

/-! ## Authorities -/

def ucc (sub : String) : Authority :=
  { cite := s!"UCC §2-201{sub}", level := .statute }

def restatement17 : Authority :=
  { cite := "Restatement (Second) of Contracts §17", level := .secondary }

def advent : Authority :=
  { cite := "Advent Sys. Ltd. v. Unisys Corp., 925 F.2d 670 (3d Cir. 1991)",
    level := .persuasivePrecedent, enacted := 19910205 }

/-! ## Rules -/

def rules : List Rule := [
  { id := "formation", name := "offer, acceptance and consideration form a contract",
    authority := restatement17,
    antecedents := [.pos (offer C), .pos (acceptance C), .pos (consideration C)],
    conclusion := .pos (contractFormed C) },
  { id := "enforce", name := "a formed contract is enforceable", authority := restatement17,
    antecedents := [.pos (contractFormed C)], conclusion := .pos (enforceable C) },
  { id := "software_goods", name := "a software license is a sale of goods",
    authority := advent,
    antecedents := [.pos (softwareLicense C)], conclusion := .pos (saleOfGoods C) },
  { id := "sof", name := "no signed writing: a sale of goods for $500 or more is unenforceable",
    authority := ucc "(1)",
    antecedents := [.pos (saleOfGoods C), .pos (priceAtLeast500 C), .neg (signedWriting C)],
    conclusion := .neg (enforceable C) },
  Rule.exception "sof_merchant_confirmation" "sof" (ucc "(2)")
    [.pos (betweenMerchants C), .pos (confirmationSent C), .pos (recipientKnewContents C),
     .neg (objectionWithin10Days C)] (args := [C])
    (name := "merchant's confirmation, no objection within 10 days"),
  Rule.exception "sof_special_manufacture" "sof" (ucc "(3)(a)")
    [.pos (speciallyManufactured C), .pos (substantialBeginning C)] (args := [C])
    (name := "specially manufactured goods, substantial beginning"),
  Rule.exception "sof_admission" "sof" (ucc "(3)(b)")
    [.pos (admittedInCourt C)] (args := [C])
    (name := "contract admitted in pleading or testimony"),
  Rule.exception "sof_goods_accepted" "sof" (ucc "(3)(c)")
    [.pos (goodsReceivedAccepted C)] (args := [C])
    (name := "goods received and accepted"),
  Rule.exception "sof_payment_accepted" "sof" (ucc "(3)(c)")
    [.pos (paymentMadeAccepted C)] (args := [C])
    (name := "payment made and accepted")
]

/-- An empty theory with the statute-of-frauds rules. Add a case's premises. -/
def base : Theory := { rules, premises := [] }

theorem rules_well_formed : base.WellFormed := by ledger

end Lawn.Contracts.StatuteOfFrauds
