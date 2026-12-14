import Lawn

/-!
# Example: rules with variables (agency)

A principal is bound by a contract that their agent made with actual authority.
The rule has three variables, `?agent`, `?principal` and `?contract`, and it
joins three facts on them. An exception names the instance it defeats by
binding the same variables.

The facts are illustrative and simplified. This is not a full statement of
agency law.
-/

open Lawn

namespace Examples.Agency

def A := var "agent"
def P := var "principal"
def C := var "contract"

def restatement (sec : String) : Authority :=
  { cite := s!"Restatement (Third) of Agency {sec}", level := .secondary }

def agentOf (a p : Term) : Atom := atom "agent_of" [a, p]
def made (a c : Term) : Atom := atom "made_contract" [a, c]
def withinAuthority (a c : Term) : Atom := atom "within_actual_authority" [a, c]
def revokedBefore (p a c : Term) : Atom := atom "authority_revoked_before" [p, a, c]
def bound (p c : Term) : Atom := atom "bound_by" [p, c]

def rules : List Rule := [
  { id := "bound", name := "principal bound by agent's authorized contract",
    authority := restatement "§6.01",
    antecedents := [agentOf A P, made A C, withinAuthority A C],
    conclusion := bound P C },
  -- The exception binds the target's variables in its order: ?agent, ?principal, ?contract.
  Rule.exception "revoked" "bound" (restatement "§3.10")
    [revokedBefore P A C] (args := [A, P, C])
    (name := "authority revoked before the contract was made")
]

def fact (id : String) (a : Atom) : Premise := { id, claim := a, kind := .fact .stipulated }

def theory : Theory where
  rules := rules
  premises := [
    fact "f1" (agentOf "ada" "acme"),
    fact "f2" (made "ada" "lease"),
    fact "f3" (withinAuthority "ada" "lease"),
    fact "f4" (made "ada" "loan"),
    fact "f5" (withinAuthority "ada" "loan"),
    fact "f6" (revokedBefore "acme" "ada" "loan"),
    fact "f7" (agentOf "bo" "beta"),
    fact "f8" (made "bo" "sale")
  ]

theorem well_formed : theory.WellFormed := by decide +kernel

-- Matching binds ?agent := ada, ?principal := acme, ?contract := lease.
theorem acme_bound_by_lease : theory.Accepted (bound "acme" "lease") := by decide +kernel

-- The exception defeats only the loan instance.
theorem acme_not_bound_by_loan : ¬ theory.Accepted (bound "acme" "loan") := by decide +kernel

-- Bo acted without authority, so no instance applies to the sale.
theorem beta_not_bound_by_sale : ¬ theory.Accepted (bound "beta" "sale") := by decide +kernel

-- A rule whose conclusion uses a variable no antecedent binds is reported.
def broken : Theory where
  premises := []
  rules := [{ id := "bad", authority := restatement "§1.01",
              antecedents := [agentOf A P], conclusion := bound P C }]

#eval broken.problems
#eval theory.report (bound "acme" "loan")

end Examples.Agency
