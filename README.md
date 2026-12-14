# lawn

**Machine-checked legal arguments in Lean 4.**

`lawn` is what Lean does for mathematical proof, applied to legal analysis. You
write down the facts, the rules and their exceptions, and the authority behind
each one. Lean's kernel then checks which conclusions follow, and the ledger
shows everything those conclusions rest on.

Law is not mathematics. Rules have exceptions, authorities conflict, facts are
disputed, and terms like "reasonable" have no fixed meaning. So `lawn` does not
claim to prove that a legal conclusion is *true*. It checks that a conclusion
*follows* from premises you have stated, and it makes every one of those
premises visible.

```lean
theorem found_enforceable : found.Accepted enforceable := by decide +kernel
```

```
── enforceable(c1) ──
ACCEPTED (grounded)

Rests on premises:
  [stipulated] offer(c1)    (f_offer)
  [stipulated] acceptance(c1)    (f_accept)
  [stipulated] consideration(c1)    (f_consid)

Survives challenges:
  ¬enforceable(c1) rebuts it; answered by: ¬applicable(sof)

Answering those challenges rests on:
  [found] partial_performance(c1)    (p_partperf) — Finding of fact ¶12
  sof_part_perf: ¬applicable(sof)    · UCC §2-201(3)(c) [statute]
```

## How it works

Arguments are data. A **theory** lists premises and defeasible rules. `lawn`
builds every argument the theory supports, works out which arguments defeat
which, and computes the arguments that survive. This follows the ASPIC+ model
of structured arguments, evaluated under Dung's grounded semantics.

```
Theory ──build──▶ Arguments ──defeat──▶ Argument graph ──grounded──▶ IN / OUT / UNDEC
```

### Building blocks

| Concept | What it models |
|---|---|
| **Premise** | A fact (stipulated, found, or alleged, with burden and standard of proof), an interpretation of an open-textured term, or an explicit assumption |
| **Rule** | A defeasible inference backed by an **Authority**: its citation, level, jurisdiction and date |
| **Exception** | A rule concluding `¬applicable(r)`: "unless …" |
| **Theory** | The closed universe of the analysis: premises, rules, explicit priorities |
| **Argument** | A tree of rule applications that bottoms out in premises |

### How arguments defeat each other

| Attack | Target | Succeeds when |
|---|---|---|
| **Undermine** | A premise | The premise is not firm. Stipulated and found facts cannot be undermined |
| **Undercut** | A rule application | Always. An exception does not compete with the rule it carves out |
| **Rebut** | A rule's conclusion | The target rule is not strictly preferred over the attacker's last rule |

Rule preference applies three tests in order:

1. **Explicit priority**: you state it, for example to encode *lex specialis*.
2. **Lex superior**: higher authority wins. The order is constitution, statute,
   regulation, binding precedent, persuasive precedent, secondary sources.
3. **Lex posterior**: the later rule wins.

### Results

An argument is **IN** if it is in the grounded extension, **OUT** if an IN
argument defeats it, and **UNDEC** otherwise. `theory.Accepted lit` holds when
some argument for `lit` is IN. Everything is computable, so `decide +kernel`
checks it in Lean's kernel.

When a conclusion isn't accepted, the ledger names the disputed premises the
outcome turns on:

```
── enforceable(c1) ──
NOT ACCEPTED
...
The outcome turns on:
  [alleged · burden: plaintiff, preponderance] partial_performance(c1)
  [alleged · burden: defendant, preponderance] ¬partial_performance(c1)
```

## Example: the statute of frauds

[`Examples/StatuteOfFrauds.lean`](Examples/StatuteOfFrauds.lean) models an
oral $10,000 software deal:

- **Common law** (Restatement §17): offer, acceptance and consideration make an
  enforceable contract.
- **UCC §2-201(1)**: a sale of goods for $500 or more without a signed writing is
  unenforceable. The statute outranks the common-law rule.
- **UCC §2-201(3)(c)**: there is an exception for partial performance.
- ***Advent v. Unisys***: software counts as "goods". This is persuasive
  authority only.

It proves two results:

- While partial performance is only alleged, **neither side's position is
  accepted**.
- Once the court **finds** partial performance, the exception undercuts the
  statute and **the contract is enforceable**.

## Getting started

You need [elan](https://github.com/leanprover/elan). The pinned toolchain is in
`lean-toolchain`. There are no dependencies beyond core Lean.

```bash
lake build
```

The build checks every theorem and prints the ledgers in the example.

## Project layout

```
Lawn/
  Lit.lean         atoms and literals
  Authority.lean   sources, levels, dates
  Premise.lean     facts, interpretations, assumptions; burdens and standards
  Rule.lean        rules, exceptions, theories, rule preference
  Argument.lean    argument trees and exhaustive construction
  Defeat.lean      undermine / undercut / rebut
  Semantics.lean   argument graph and grounded extension
  Ledger.lean      what a conclusion rests on, or turns on
Examples/
  StatuteOfFrauds.lean
```

## Roadmap

- [ ] Rule schemas with variables (rules are ground today)
- [ ] Surface syntax: `rule … if … then … unless …`
- [ ] `#ledger` command and editor-friendly output
- [ ] Burden-of-proof-aware semantics
- [ ] Dates when rules are in force and when events happen
- [ ] Case-based reasoning: factors, analogy and distinguishing (HYPO/CATO)
- [ ] Cheaper argument construction for large theories
- [ ] LLM-assisted formalization of statutes, with each rule traceable to its source text

## Prior art

Catala · L4 · Logical English · Sergot et al., *The British Nationality Act as a
Logic Program* (1986) · ASPIC+ · Carneades · HYPO / CATO · Governatori's
defeasible deontic logic.

## Caveat

The checker verifies structure, not truth. Whether an encoding faithfully
captures a statute is itself a legal judgment. `lawn` makes that judgment
explicit and reviewable, but it does not make it for you.
