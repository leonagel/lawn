import Lawn

/-!
# Oral sale of office chairs and the statute of frauds

Alice (plaintiff) agreed orally to sell Bob (defendant) 200 office chairs for
$10,000 and delivered 40 of them. Bob refuses to pay and relies on the lack of
a signed writing.

Notes:
* The law is the person's own statement of UCC §2-201(1) and (3)(c). No other law is used.
* Whether Bob received and accepted the first 40 chairs is disputed. Alice must prove it. Bob's denial carries no burden.
* As stated, (3)(c) makes the contract enforceable only "with respect to goods" received and accepted. The theory treats enforceability as a single question, so even if Alice wins it may cover only the 40 chairs delivered, not all 200.
* Interest on the price can't be answered: neither the text nor a library gives the law on it.
-/

open Lawn

namespace Draft

def ucc2201_1 : Authority :=
  { cite := "UCC §2-201(1)", level := .statute,
    quote := "Under UCC §2-201(1), a contract for the sale of goods for $500 or more is not enforceable unless there is a writing signed by the party against whom enforcement is sought." }
def ucc2201_3c : Authority :=
  { cite := "UCC §2-201(3)(c)", level := .statute,
    quote := "Under §2-201(3)(c), a contract that doesn't meet that requirement but is valid in other respects is enforceable with respect to goods that have been received and accepted." }

def C := var "c"

def theory : Theory where
  rules := [
    { id := "sof", name := "no signed writing: not enforceable", authority := ucc2201_1,
      antecedents := [.pos (atom "sale_of_goods" [C]), .pos (atom "price_at_least_500" [C]),
                      .neg (atom "signed_writing" [C])],
      conclusion := .neg (atom "enforceable" [C]) },
    { id := "sof_goods_accepted", name := "valid otherwise, goods received and accepted",
      authority := ucc2201_3c,
      antecedents := [.pos (atom "valid_in_other_respects" [C]),
                      .pos (atom "goods_received_and_accepted" [C])],
      conclusion := .pos (atom "enforceable" [C]) }
  ]
  premises := [
    { id := "f_goods", claim := .pos (atom "sale_of_goods" ["c1"]), kind := .fact .stipulated,
      note := "200 office chairs" },
    { id := "f_price", claim := .pos (atom "price_at_least_500" ["c1"]), kind := .fact .stipulated,
      note := "$10,000" },
    { id := "f_no_writing", claim := .neg (atom "signed_writing" ["c1"]), kind := .fact .stipulated,
      note := "oral agreement" },
    { id := "f_valid", claim := .pos (atom "valid_in_other_respects" ["c1"]),
      kind := .fact .stipulated, note := "both sides accept the deal was otherwise valid" },
    { id := "p_accepted", claim := .pos (atom "goods_received_and_accepted" ["c1"]),
      kind := .fact .alleged .plaintiff, note := "Alice: Bob kept and used the first delivery" },
    { id := "d_accepted", claim := .neg (atom "goods_received_and_accepted" ["c1"]),
      kind := .fact .alleged, note := "Bob: he rejected the chairs on delivery" }
  ]
  -- (3)(c) applies to a contract "that doesn't meet that requirement", so it prevails over (1).
  priorities := [("sof_goods_accepted", "sof")]

theorem well_formed : theory.WellFormed := by ledger

#ledger theory

-- Is the contract enforceable?
#ledger theory ⊢ .pos (atom "enforceable" ["c1"]) expect .open
#ledger theory ⊢ .pos (atom "enforceable" ["c1"])

-- unanswered: Can Alice also recover interest on the price?
-- needs: the law on interest on an unpaid contract price

end Draft
