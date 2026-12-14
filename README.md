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
theorem found_enforceable : found.Accepted enforceable := by ledger
#ledger found ⊢ enforceable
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
  [found] goods_received_and_accepted(c1)    (p_partperf) — Finding of fact ¶12
  sof_goods_accepted[?c := c1]: ¬applicable(sof, c1)    · UCC §2-201(3)(c) [statute]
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
| **Rule** | A defeasible inference backed by an **Authority**: its citation, level, jurisdiction and date. May contain variables (`?d`) |
| **Exception** | A rule concluding `¬applicable(r, args…)`: "unless …", for the matching instances of `r` |
| **Theory** | The closed universe of the analysis: premises, rules, explicit priorities |
| **Argument** | A tree of rule instances that bottoms out in premises |

### Variables

Rules are schemas. The engine binds their variables by matching antecedents
against conclusions it has already established, as in Datalog:

```lean
{ id := "bound", authority := restatement "§6.01",
  antecedents := [agentOf A P, made A C, withinAuthority A C],
  conclusion := bound P C }

Rule.exception "revoked" "bound" (restatement "§3.10")
  [revokedBefore P A C] (args := [A, P, C])
```

With facts about Ada acting for Acme, `bound` applies as
`bound[?agent := ada, ?principal := acme, ?contract := lease]`. The exception
defeats only the instance it names. Premises are ground, so variables only ever
take constants that appear in the facts. Evaluation stays finite,
deterministic and kernel-checkable. `theory.problems`, or the proposition
`theory.WellFormed`, catches unbound conclusion variables, duplicate ids, and
exceptions whose arguments don't match their target. See
[`Examples/Agency.lean`](Examples/Agency.lean).

### Writing a theory

```lean
open Lawn

def ucc : Authority := { cite := "UCC §2-201(1)", level := .statute }

def t : Theory where
  rules := [
    { id := "sof", authority := ucc,
      antecedents := [atom "sale_of_goods" ["c1"], .neg (atom "signed_writing" ["c1"])],
      conclusion := .neg (atom "enforceable" ["c1"]) } ]
  premises := [
    { id := "f1", claim := atom "sale_of_goods" ["c1"], kind := .fact .stipulated },
    { id := "f2", claim := .neg (atom "signed_writing" ["c1"]),
      kind := .fact .alleged .defendant } ]

#ledger t ⊢ .neg (atom "enforceable" ["c1"]) expect .accepted
```

Add rules with variables (`var "d"`), exceptions (`Rule.exception`) and
explicit priorities as the analysis grows. `#ledger t` shows the verdict of
every conclusion as you go.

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
some argument for `lit` is IN. Everything is computable, so Lean's kernel
checks it by evaluation. A `Verdict` is `accepted`, `open` (some argument is
UNDEC) or `rejected`.

When a conclusion isn't accepted, the ledger names the disputed premises the
outcome turns on:

```
── enforceable(c1) ──
NOT ACCEPTED
...
The outcome turns on:
  [alleged · burden: plaintiff, preponderance] partial_performance(c1)
  [alleged] ¬partial_performance(c1)

On the burden of proof, these allegations fail:
  [alleged · burden: plaintiff, preponderance] partial_performance(c1)
  ⇒ enforceable(c1): REJECTED (¬enforceable(c1) accepted)
```

### Burden of proof

Grounded semantics leaves a genuine factual dispute UNDEC, and the verdict
`open`. A court cannot leave it there. `theory.onBurden` drops every unresolved
allegation whose proponent bears the burden of proving it, and the opposing
allegation then stands. `AcceptedOnBurden t lit` is the corresponding
proposition. Ledgers and summaries report both views: **as the record stands**
and **on the burden of proof**.

### `ledger` and `#ledger`

The **`ledger` tactic** proves a goal by kernel evaluation. When the proof
fails, the error explains why. It doesn't just say the proposition is false:

```lean
theorem wrong : (carpet.outcome).refundAtMost = 0 := by
  ledger using carpet.theory
```

```
error: Tactic `decide` proved that the proposition
  carpet.outcome.refundAtMost = 0
is false

── ledger ──
  record    burden    conclusion
  open      rejected  authorized_purpose(carpet)
  open      rejected  deduction_valid(carpet)
  open      accepted  ¬deduction_valid(carpet)
  open      accepted  ¬applicable(e1, carpet)
  open      accepted  wrongfully_retained(carpet)
```

For goals built from `Accepted`, `AcceptedOnBurden`, `WellFormed`, `¬` and `∧`,
`ledger` finds the theory and conclusion itself and attaches the full ledger.
For other goals, name them: `ledger using t` gives every conclusion's verdict,
and `ledger using t ⊢ lit` gives one full ledger.

The **`#ledger` command** shows ledgers in the editor and checks expectations
in the build:

```lean
#ledger found                                   -- every conclusion's verdict
#ledger found ⊢ enforceable                     -- the full ledger
#ledger contested ⊢ enforceable expect .open    -- fails the build if the verdict differs
```

It also warns, at the theory, about anything `theory.problems` reports.

## Example: the statute of frauds

[`Examples/StatuteOfFrauds.lean`](Examples/StatuteOfFrauds.lean) models an
oral $10,000 sale of goods. The law is UCC §2-201 alone, from the
statute-of-frauds library (below); the case adds only its facts:

- **§2-201(1)**: a sale of goods for $500 or more without a signed writing is
  not enforceable.
- **§2-201(3)(c)**: a contract that fails (1) but is valid in other respects is
  enforceable for goods received and accepted. (3) prevails over (1).

It proves three results:

- While acceptance of the first shipment is only alleged, **neither side's
  position is accepted**.
- Alice bears the burden of proving acceptance, so **on the burden of proof the
  statute of frauds bars enforcement**.
- Once the court **finds** acceptance, **(3)(c) makes the contract
  enforceable**.

## Libraries

A library is a folder under `Library/` with Lean modules and a `library.json`
manifest: its name, description, the modules a draft imports, its namespace,
the sources the formalizer reads, and a short guide to using it. Lake builds
every module under `Library/`.

| Library | Covers |
|---|---|
| [`Contracts/StatuteOfFrauds`](Library/Contracts/StatuteOfFrauds) | UCC §2-201 only: the writing requirement (1), merchant confirmations (2), and the (3)(a)–(c) exceptions. No case law; checked against the text on LII |
| [`California/SecurityDeposit`](Library/California/SecurityDeposit) | Cal. Civ. Code §1950.5, with a scenario intake and remedy calculation (below) |

### California security deposits

[`Library/California/SecurityDeposit`](Library/California/SecurityDeposit) encodes
Cal. Civ. Code §1950.5 as amended by Stats. 2025, ch. 340 (effective
January 1, 2026). A practitioner or a tenant describes the tenancy as a
`Scenario`: dates, amounts, each deduction, and each side's position on every
issue (`agreed`, `found`, `disputed` or `unaddressed`). The library compiles it
into a theory and reports which deductions stand and what is owed.

```lean
def carpet : Scenario :=
  { base with
    refunded := 140000
    deductions := [
      { id := "carpet", description := "replace bedroom carpet", category := .repair,
        amount := 60000, tenantCaused := .disputed, wearAndTear := .disputed,
        reasonable := .agreed true } ] }

#eval carpet.report
```

```
── As the record stands (unresolved disputes left open) ──
  carpet  $600.00  replace bedroom carpet: open
Security owed to tenant: $0.00 – $600.00

── On the burden of proof ──
  carpet  $600.00  replace bedroom carpet: rejected
Security owed to tenant: $600.00
```

The landlord bears the burden on deductions under §1950.5(m), so an unresolved
dispute over wear and tear goes to the tenant. `#ledger carpet.theory ⊢ lit`
shows the full ledger for any conclusion.

| Subdivision | Encoded as |
|---|---|
| (b)(1)–(4) | Permitted purposes for each deduction category |
| (c)(1), (5), (6) | One-month cap; small-landlord exception (not for service members); collected before July 1, 2024 |
| (e)(1), (e)(2)(A) | Reasonably necessary amounts; no wear and tear, no preexisting conditions |
| (f)(4), (f)(6) | Repairs and cleaning not identified at an initial inspection, unless hidden or arising later |
| (h)(1), (h)(2), (h)(4), (h)(5) | 21-day statement; receipts and photographs; $125 and waiver exceptions; tenant's request |
| (h)(7) | Bad-faith noncompliance forfeits the claim to the security |
| (m) | Landlord's burden; statutory damages up to twice the security for bad-faith retention |
| (n) | No "nonrefundable" security |
| (k)(1), (k)(3) | A successor `?s` to landlord `?l` is liable if the security was neither transferred nor returned, unless it believed in good faith that it was |

[`Tests.lean`](Library/California/SecurityDeposit/Tests.lean) holds 19 golden
scenarios, each a kernel-checked theorem. They are hypotheticals, not reported
decisions. **Have a California practitioner review the encoding before relying
on it.** Case law, the successor provisions other than (k)(1) and (k)(3),
(h)(3) estimates and move-in photographs are not yet encoded.

## Web GUI: draft theories with Claude

`web/` is a local web app for drafting theories without writing Lean:

1. **Describe the case** in two boxes: the **facts** (what happened, who says
   what) and the **legal questions** you want answered, with the law that
   applies.
2. **Formalize with Claude.** Claude (`claude-opus-5-5`) writes a Lean file
   using lawn directly: authorities, rules with variables, exceptions, premises
   with their status and burden, and one `#ledger … expect` pair for each of
   your questions, with its predicted verdict. It asks only your questions.
3. **Check.** A safety check runs first. It allows only `Lawn` and registered
   library imports, and it refuses `#eval`, `IO`, `unsafe`, attributes, custom
   syntax and anything else that could run code at compile time. Then Lean
   checks the file. Then strict sourcing is enforced (below). If anything
   fails, Claude repairs the file (at most twice).

**Strict sourcing.** Claude may use law from only two sources: your text and
the libraries you selected. It must never supply law from its own knowledge.
Every rule must be one of:
- a library rule, reused exactly as the library defines it (compared against
  the library's own exported theory);
- a rule whose authority carries a `quote` that appears verbatim in your facts
  or questions (`…` may mark omitted words).

The same applies to the authority behind any interpretation premise. If the
law a question needs is in neither source, Claude marks the question **not
answered** and names the missing law, instead of encoding anything. The
blocks show each authority's source ("your text", or the library's name).
Rules taken from your text show the quoted passage. Library citations not yet
checked against a source are marked "verify".

4. **Read it as blocks.** The panel is drawn from the checked Lean itself, via
   `#lawn_export`, so it always matches what was checked. It shows:
   - **questions**, each leading with its answer: **Established**, **Not
     established**, or **Undecided** as the record stands. An undecided question
     lists the disputed facts it turns on, with who must prove each, and gives
     the answer on the burden of proof. Claude's prediction is shown next to
     Lean's verdict;
   - **facts**, grouped as agreed, found or alleged, with each disputed fact as
     a two-sided block that shows who must prove it;
   - **rules** as IF / THEN blocks of claim pills, with their exceptions nested
     inside as UNLESS blocks, and conflicts between rules shown together with
     which rule prevails and why;
   - **authorities**, each with its source;
   - questions that couldn't be answered, with the law they need;
   - Claude's interpretive choices, under **Review these choices**.

   Every THEN shows the instances Lean derived and their verdicts, both as the
   record stands and on the burden of proof.

When a formal verdict differs from Claude's prediction, it is flagged, not
silently fixed. You can ask Claude to **revise** in plain words; it works from
the current Lean, including your edits. The **Lean source** drawer at the
bottom of the panel (a debug view, closed by default) lets you edit the file
and re-check it. **Download .lean** saves it.

**Libraries.** The **Libraries** button opens the library manager. Choose
which libraries drafts build on. Claude reads each selected library's guide
and source, imports it, and reuses its rules instead of re-encoding that law.
You can view each library's source, save a checked draft as a new library
under `Library/User/` (its `#ledger` lines are dropped, and Lake builds it
straight away), and delete libraries you saved. Drafts may import only `Lawn`
and registered library modules.

**Connecting to Claude.** The button at the top right shows whether Claude is
connected, and opens a dialog with two options:
- sign in with `ant auth login` in a terminal, then click **Check again**;
- paste an API key. lawn validates it with a request that uses no tokens, then
  saves it in `~/.config/lawn/credentials.json` (owner-only permissions,
  outside the repo).

`ANTHROPIC_API_KEY` in the environment also works. A key saved in the UI takes
precedence over the environment, and **Forget the saved key** removes it.

### Running it

```bash
python3 -m venv web/.venv
```

```bash
web/.venv/bin/pip install -r web/requirements.txt
```

```bash
web/.venv/bin/python web/server.py
```

Then open <http://127.0.0.1:8765> and connect Claude from the top-right button. The server builds `Lawn` on start, listens
on localhost only, accepts POST requests only from its own page (they carry
an `X-Lawn` header that other sites can't add), and checks drafts in
`web/.work/`. Requests use adaptive
thinking at high effort, prompt caching for the system prompt, and the API's
server-side refusal fallback (`fallbacks: "default"`).

| File | Role |
|---|---|
| `web/prompt.md` | The formalizer's instructions: lawn's model, the Lean API, modelling rules, a worked example |
| `web/examples/` | Example cases, and the worked example `statute_of_frauds.lean` |
| `web/safety.py` | Refuses Lean that could run code at compile time |
| `web/checker.py` | Runs `lake env lean --json`, classifies messages, reads `#lawn_export` |
| `web/view.py` | Builds the blocks view from the export, the doc comment and the `#ledger` lines |
| `web/formalize.py` | Claude call, check, repair loop |
| `web/libraries.py` | Library discovery, prompt material, saving drafts as libraries |
| `web/provenance.py` | Strict sourcing: rules must come from a library or a verbatim quote of the case |
| `web/auth.py` | Claude credentials: saved key, environment, or `ant` profile |
| `web/server.py` | Standard-library HTTP server and job queue |
| `web/static/` | The single-page UI |

## Getting started

You need [elan](https://github.com/leanprover/elan). The pinned toolchain is in
`lean-toolchain`. There are no dependencies beyond core Lean.

```bash
lake build
```

The build checks every theorem (27 across the library and examples) and every
`#ledger … expect`, and prints the example ledgers and reports. For ledgers in
the editor, open the project in VS Code with the Lean 4 extension: `#ledger`
output appears in the infoview.

## Project layout

```
Lawn/
  Lit.lean         terms, atoms, literals, substitution and matching
  Date.lean        calendar dates and amounts in cents
  Authority.lean   sources, levels, dates
  Premise.lean     facts, interpretations, assumptions; burdens and standards
  Intake.lean      agreed / found / disputed / unaddressed facts → premises
  Rule.lean        rules, exceptions, theories, preference, well-formedness
  Argument.lean    rule instances, argument trees, construction by matching
  Defeat.lean      undermine / undercut / rebut
  Semantics.lean   argument graph, grounded extension, verdicts
  Burden.lean      resolving unresolved disputes against the burdened party
  Ledger.lean      what a conclusion rests on, or turns on
  Export.lean      a theory as JSON, for tools
  Command.lean     the `ledger` tactic, `#ledger` and `#lawn_export`
Library/Contracts/StatuteOfFrauds/
  Rules.lean       UCC §2-201 rules and vocabulary
Library/California/SecurityDeposit/
  Statute.lean     §1950.5 vocabulary and rules
  Scenario.lean    intake, outcome, report
  Tests.lean       golden scenarios
Examples/
  StatuteOfFrauds.lean
  Agency.lean      rules with variables
web/               local web GUI: Claude formalizer + Lean checker
```

## Roadmap

- [x] Rules with variables, bound by matching
- [x] Burden of proof: unresolved disputes decided against the burdened party
- [x] Dates and amounts in intake (deadlines, thresholds, caps)
- [x] `ledger` tactic that explains failed proofs; `#ledger` command with expectations
- [x] First library: Cal. Civ. Code §1950.5 (security deposits)
- [x] Web GUI with a Claude-based formalizer
- [ ] Surface syntax: `rule … if … then … unless …`
- [ ] Click-through from ledger output to rule definitions and their citations
- [ ] Dates when rules are in force, so one theory covers several versions of a statute
- [ ] Case law in the security-deposit library, and review by a California practitioner
- [ ] Case-based reasoning: factors, analogy and distinguishing (HYPO/CATO)
- [ ] Cheaper argument construction for large theories
- [ ] Trace each formalized rule back to the sentence of the source text it came from

## Prior art

Catala · L4 · Logical English · Sergot et al., *The British Nationality Act as a
Logic Program* (1986) · ASPIC+ · Carneades · HYPO / CATO · Governatori's
defeasible deontic logic.

## Caveat

The checker verifies structure, not truth. Whether an encoding faithfully
captures a statute is itself a legal judgment. `lawn` makes that judgment
explicit and reviewable, but it does not make it for you.
