import Lawn

/-!
# Oral software deal and the statute of frauds

Alice (plaintiff) licensed software to Bob (defendant) for $10,000 under an oral
agreement and delivered part of it. Bob refuses to pay and says the contract is
unenforceable for want of a signed writing.

Notes:
* Treated the software license as a sale of goods under UCC Article 2, the majority view; courts divide on this.
* Bob's denial of partial performance carries no burden; Alice must prove that Bob accepted module 1.
* The answer turns on that disputed fact: as the record stands enforceability is open, and on the burden of proof the statute of frauds bars enforcement.
-/

open Lawn

namespace Draft

def restatement17 : Authority :=
  { cite := "Restatement (Second) of Contracts §17", level := .secondary, needsReview := true }
def ucc2201 : Authority :=
  { cite := "UCC §2-201(1)", level := .statute, needsReview := true }
def ucc2201_3c : Authority :=
  { cite := "UCC §2-201(3)(c)", level := .statute, needsReview := true }
def softwareIsGoods : Authority :=
  { cite := "Majority view that software licenses are sales of goods (no specific citation)",
    level := .secondary, needsReview := true }

def C := var "c"

def theory : Theory where
  rules := [
    { id := "formation", name := "offer, acceptance and consideration form a contract",
      authority := restatement17,
      antecedents := [.pos (atom "offer" [C]), .pos (atom "acceptance" [C]),
                      .pos (atom "consideration" [C])],
      conclusion := .pos (atom "contract_formed" [C]) },
    { id := "enforce", name := "a formed contract is enforceable", authority := restatement17,
      antecedents := [.pos (atom "contract_formed" [C])],
      conclusion := .pos (atom "enforceable" [C]) },
    { id := "software_goods", name := "a software license is a sale of goods",
      authority := softwareIsGoods,
      antecedents := [.pos (atom "software_license" [C])],
      conclusion := .pos (atom "sale_of_goods" [C]) },
    { id := "sof", name := "statute of frauds", authority := ucc2201,
      antecedents := [.pos (atom "sale_of_goods" [C]), .pos (atom "price_at_least_500" [C]),
                      .neg (atom "signed_writing" [C])],
      conclusion := .neg (atom "enforceable" [C]) },
    Rule.exception "sof_part_perf" "sof" ucc2201_3c
      [.pos (atom "partial_performance" [C])] (args := [C])
      (name := "goods received and accepted")
  ]
  premises := [
    { id := "f_offer", claim := .pos (atom "offer" ["c1"]), kind := .fact .stipulated },
    { id := "f_accept", claim := .pos (atom "acceptance" ["c1"]), kind := .fact .stipulated },
    { id := "f_consid", claim := .pos (atom "consideration" ["c1"]), kind := .fact .stipulated },
    { id := "f_software", claim := .pos (atom "software_license" ["c1"]), kind := .fact .stipulated },
    { id := "f_price", claim := .pos (atom "price_at_least_500" ["c1"]), kind := .fact .stipulated,
      note := "$10,000" },
    { id := "f_no_writing", claim := .neg (atom "signed_writing" ["c1"]), kind := .fact .stipulated,
      note := "oral agreement" },
    { id := "p_partperf", claim := .pos (atom "partial_performance" ["c1"]),
      kind := .fact .alleged .plaintiff, note := "Alice: Bob accepted module 1 by using it" },
    { id := "d_partperf", claim := .neg (atom "partial_performance" ["c1"]),
      kind := .fact .alleged, note := "Bob: module 1 was only a trial" }
  ]

theorem well_formed : theory.WellFormed := by ledger

#ledger theory

-- Is the contract enforceable, given the statute of frauds in UCC §2-201?
#ledger theory ⊢ .pos (atom "enforceable" ["c1"]) expect .open
#ledger theory ⊢ .pos (atom "enforceable" ["c1"])

end Draft
