import Lawn
import Library.Contracts.StatuteOfFrauds.Rules

/-!
# Example: a software deal and the statute of frauds

Alice licensed software to Bob for $10,000 under an oral agreement and has
already delivered part of it. Bob refuses to pay and argues the contract is
unenforceable because nothing was put in writing.

* Common law: offer + acceptance + consideration ⇒ an enforceable contract.
* UCC §2-201(1): a sale of goods for $500 or more without a signed writing is
  unenforceable. The statute outranks the common-law rule.
* UCC §2-201(3)(c): exception for goods that have been accepted (partial
  performance).
* *Advent Systems v. Unisys*: software counts as "goods". Persuasive
  authority only.

Whether partial performance occurred is disputed. The first theory leaves it
alleged and the second has the court find it.
-/

open Lawn

namespace Examples.StatuteOfFrauds

def c := "c1"

-- Vocabulary and rules come from the library; these name this case's literals.

def offer : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.offer c)
def acceptance     : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.acceptance c)
def consideration  : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.consideration c)
def enforceable    : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.enforceable c)
def softwareDeal   : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.softwareLicense c)
def saleOfGoods    : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.saleOfGoods c)
def price500       : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.priceAtLeast500 c)
def signedWriting  : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.signedWriting c)
def partPerf       : Lit := .pos (Lawn.Contracts.StatuteOfFrauds.goodsReceivedAccepted c)

def rules : List Rule := Lawn.Contracts.StatuteOfFrauds.rules

def stipulated (id : String) (l : Lit) : Premise :=
  { id, claim := l, kind := .fact .stipulated }

def agreedFacts : List Premise := [
  stipulated "f_offer" offer,
  stipulated "f_accept" acceptance,
  stipulated "f_consid" consideration,
  stipulated "f_software" softwareDeal,
  stipulated "f_price" price500,
  stipulated "f_no_writing" signedWriting.negate
]

/-- Partial performance is disputed: each side alleges its version. -/
def contested : Theory where
  rules := rules
  premises := agreedFacts ++ [
    { id := "p_partperf", claim := partPerf,
      kind := .fact .alleged .plaintiff .preponderance,
      note := "Alice: Bob accepted delivery of module 1" },
    { id := "d_partperf", claim := partPerf.negate,
      kind := .fact .alleged,
      note := "Bob: module 1 was a trial, not an acceptance" }
  ]

/-- The court finds partial performance. -/
def found : Theory where
  rules := rules
  premises := agreedFacts ++ [
    { id := "p_partperf", claim := partPerf, kind := .fact .found,
      note := "Finding of fact ¶12" },
    { id := "d_partperf", claim := partPerf.negate,
      kind := .fact .alleged .defendant .preponderance }
  ]

/-! ## Checked results -/

-- While partial performance is disputed, neither side's position is justified.
theorem contested_open :
    ¬ contested.Accepted enforceable ∧ ¬ contested.Accepted enforceable.negate := by
  ledger

-- Alice bears the burden of proving partial performance. If the dispute stays
-- unresolved she loses on it, and the statute of frauds bars enforcement.
theorem contested_on_burden : contested.AcceptedOnBurden enforceable.negate := by
  ledger

-- Once the court finds partial performance, the exception undercuts the
-- statute of frauds and the common-law rule stands.
theorem found_enforceable : found.Accepted enforceable := by
  ledger

-- The statute still makes it a sale of goods; it just doesn't bar enforcement.
theorem found_goods : found.Accepted saleOfGoods := by
  ledger

/-! ## Ledgers -/

#ledger contested ⊢ enforceable expect .open
#ledger found ⊢ enforceable expect .accepted
#ledger found ⊢ enforceable

end Examples.StatuteOfFrauds
