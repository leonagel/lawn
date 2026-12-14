import Lawn
import Library.Contracts.StatuteOfFrauds.Rules

/-!
# Example: an oral sale of goods and the statute of frauds

Alice agreed orally to sell Bob $10,000 of goods and delivered the first
shipment. Bob refuses to pay and says the contract is unenforceable because
nothing was put in writing. Apart from the writing, the contract is valid.

The law is UCC §2-201 alone, from the statute-of-frauds library:
* (1): a sale of goods for $500 or more without a signed writing is not
  enforceable;
* (3)(c): a contract that fails (1) but is valid in other respects is
  enforceable for goods received and accepted, and (3) prevails over (1).

Whether Bob accepted the first shipment is disputed. The first theory leaves
it alleged; the second has the court find it.
-/

open Lawn

namespace Examples.StatuteOfFrauds

def c := "c1"

-- The library's vocabulary, applied to this case's contract.
def enforceable    : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.enforceable c)
def saleOfGoods    : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.saleOfGoods c)
def price500       : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.priceAtLeast500 c)
def signedWriting  : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.signedWriting c)
def validOtherwise : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.validInOtherRespects c)
def accepted       : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.goodsReceivedAccepted c)

def stipulated (id : String) (l : Lit) (note := "") : Premise :=
  { id, claim := l, kind := .fact .stipulated, note }

def agreedFacts : List Premise := [
  stipulated "f_goods" saleOfGoods,
  stipulated "f_price" price500 "$10,000",
  stipulated "f_no_writing" signedWriting.negate "oral agreement",
  stipulated "f_valid" validOtherwise "offer, acceptance and consideration not in dispute"
]

/-- Acceptance of the first shipment is disputed: each side alleges its version. -/
def contested : Theory :=
  { Lawn.Contracts.StatuteOfFrauds.base with
    premises := agreedFacts ++ [
      { id := "p_accepted", claim := accepted, kind := .fact .alleged .plaintiff,
        note := "Alice: Bob received and kept the first shipment" },
      { id := "d_accepted", claim := accepted.negate, kind := .fact .alleged,
        note := "Bob: he rejected the shipment" } ] }

/-- The court finds that Bob received and accepted the first shipment. -/
def found : Theory :=
  { Lawn.Contracts.StatuteOfFrauds.base with
    premises := agreedFacts ++ [
      { id := "p_accepted", claim := accepted, kind := .fact .found,
        note := "Finding of fact ¶12" },
      { id := "d_accepted", claim := accepted.negate, kind := .fact .alleged } ] }

/-! ## Checked results -/

-- While acceptance is disputed, neither side's position is justified.
theorem contested_open :
    ¬ contested.Accepted enforceable ∧ ¬ contested.Accepted enforceable.negate := by
  ledger

-- Alice bears the burden of proving acceptance. If the dispute stays
-- unresolved she loses on it, and §2-201(1) bars enforcement.
theorem contested_on_burden : contested.AcceptedOnBurden enforceable.negate := by
  ledger

-- Once the court finds acceptance, §2-201(3)(c) prevails over (1).
theorem found_enforceable : found.Accepted enforceable := by
  ledger

/-! ## Ledgers -/

#ledger contested ⊢ enforceable expect .open
#ledger found ⊢ enforceable expect .accepted
#ledger found ⊢ enforceable

end Examples.StatuteOfFrauds
