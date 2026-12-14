// lawn web UI: formalize text with Claude, check the theory with Lean.

const $ = (sel) => document.querySelector(sel);
const state = {
  theory: null,     // the blocks view of the last checked Lean (from the server)
  lean: "",         // the Lean source being checked
  leanChecked: "",  // the Lean that `theory` and `check` describe
  check: null,
  busy: false,
};

// ---------- persistence ----------
function save() {
  localStorage.setItem("lawn.draft", JSON.stringify({
    facts: $("#facts").value, questions: $("#questions").value, theory: state.theory, lean: $("#lean").value,
    leanChecked: state.leanChecked, check: state.check,
  }));
}
function load() {
  try {
    const d = JSON.parse(localStorage.getItem("lawn.draft") || "null");
    if (!d) return;
    $("#facts").value = d.facts ?? d.text ?? "";
    $("#questions").value = d.questions || "";
    // Drafts saved before Claude wrote Lean directly have no `leanChecked`.
    state.theory = d.leanChecked !== undefined ? d.theory : null;
    state.leanChecked = d.leanChecked || "";
    $("#lean").value = d.lean || "";
    state.check = d.check;
  } catch { /* ignore a corrupt draft */ }
}

// ---------- helpers ----------
const esc = (s) => String(s ?? "").replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
const isNeg = (lit) => /^\s*(¬|!|~|not\s)/.test(lit);
const litHtml = (lit) => `<span class="lit${isNeg(lit) ? " neg" : ""}">${esc(lit)}</span>`;

async function api(path, body) {
  const res = await fetch(path, body === undefined ? {} : {
    method: "POST", headers: { "Content-Type": "application/json", "X-Lawn": "1" }, body: JSON.stringify(body),
  });
  const data = await res.json();
  if (!res.ok) throw new Error(data.error || res.statusText);
  return data;
}

function setStatus(kind, title, detail = "") {
  const el = $("#status");
  el.className = `status ${kind}`;
  el.innerHTML = esc(title) + (detail ? `<span class="detail">${esc(detail)}</span>` : "");
}

function setBusy(b) {
  state.busy = b;
  for (const id of ["#btn-formalize", "#btn-revise", "#btn-check"]) $(id).disabled = b;
}

function leanDirty() {
  return !!$("#lean").value.trim() && $("#lean").value !== state.leanChecked;
}
function refreshDirty() {
  const d = leanDirty();
  $("#lean-dirty").hidden = !d;
  $("#edited-note").hidden = !d;
  $("#btn-download").disabled = !$("#lean").value.trim();
}

// ---------- literals ----------
// "¬pred(a, ?x)" → { neg, pred, args: [{ name, isVar }] }
function parseLit(lit) {
  const m = /^\s*(¬|!|~|not\s+)?\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(([^()]*)\))?\s*$/.exec(lit || "");
  if (!m) return { neg: false, pred: lit || "", args: [] };
  const args = (m[3] || "").split(",").map((x) => x.trim()).filter(Boolean)
    .map((x) => (x.startsWith("?") ? { name: x.slice(1), isVar: true } : { name: x, isVar: false }));
  return { neg: !!m[1], pred: m[2], args };
}
// The form Lean prints: `¬pred(a, b)`.
const litKey = (l) => (l.neg ? "¬" : "") + l.pred + (l.args.length ? `(${l.args.map((a) => (a.isVar ? "?" : "") + a.name).join(", ")})` : "");
const humanize = (pred) => pred.replace(/_/g, " ");

// Does the pattern (may have variables) match the ground literal?
function matches(pattern, ground) {
  if (pattern.neg !== ground.neg || pattern.pred !== ground.pred || pattern.args.length !== ground.args.length) return false;
  const bind = {};
  return pattern.args.every((a, i) => {
    const g = ground.args[i].name;
    if (!a.isVar) return a.name === g;
    if (bind[a.name] === undefined) { bind[a.name] = g; return true; }
    return bind[a.name] === g;
  });
}

function pill(lit, { verdict = null, extraClass = "" } = {}) {
  const l = typeof lit === "string" ? parseLit(lit) : lit;
  const args = l.args.map((a) => `<span class="arg${a.isVar ? " var" : ""}">${a.isVar ? "?" : ""}${esc(a.name)}</span>`).join("");
  return `<span class="pill${l.neg ? " neg" : ""}${verdict ? " v-" + verdict : ""} ${extraClass}" data-pred="${esc(l.pred)}" title="${esc(litKey(l))}">${l.neg ? '<span class="not">not</span>' : ""}<span class="pw">${esc(humanize(l.pred))}</span>${args}</span>`;
}

const verdictChip = (v, label = "") => (v ? `<span class="chip ${v}">${label ? `<span class="chip-label">${label}</span> ` : ""}${v}</span>` : "");

// ---------- verdicts from the last check ----------
// literal (Lean's printed form) → { record, burden }
function verdictMaps() {
  const summary = new Map(), queries = new Map();
  for (const m of state.check?.messages || []) {
    if (!m.source.startsWith("#ledger")) continue;
    if (!m.source.includes("⊢")) {
      for (const line of m.text.split("\n")) {
        const r = /^\s+(accepted|open|rejected)\s+(accepted|open|rejected)\s+(.+?)\s*$/.exec(line);
        if (r) summary.set(r[3], { record: r[1], burden: r[2] });
      }
    } else if (!m.source.includes(" expect ")) {
      const v = verdictOf(m.text);
      // Key by the literal Lean printed (`── lit ──`), which doesn't depend on
      // how the source spelled it (`atom "p" ["c1"]` or a helper like `p "c1"`).
      const printed = /── (.+?) ──/.exec(m.text)?.[1] || friendly(m.source);
      if (v) queries.set(printed, { record: v, ...parseLedger(m.text) });
    }
  }
  return { summary, queries };
}

// From a query's ledger: the disputed premises the outcome turns on, and the
// answer once unresolved allegations are decided against whoever must prove them.
function parseLedger(text) {
  const section = (title) => {
    const i = text.indexOf(title);
    if (i < 0) return [];
    const out = [];
    for (const line of text.slice(i + title.length).split("\n").slice(1)) {
      const m = /^\s+\[(.+?)\] (.+?)\s{2,}\((\S+)\)(?: — (.*))?$/.exec(line);
      if (!m) break;
      out.push({ status: m[1], claim: m[2].trim(), id: m[3], note: m[4] || "" });
    }
    return out;
  };
  const b = /⇒ .+?: (ACCEPTED|REJECTED|still not accepted)/.exec(text);
  return {
    turnsOn: section("The outcome turns on:"),
    failing: section("On the burden of proof, these allegations fail:"),
    burden: b ? { ACCEPTED: "accepted", REJECTED: "rejected" }[b[1]] || "open" : null,
  };
}

const ANSWER = { accepted: "Established", rejected: "Not established", open: "Undecided" };

// ---------- theory view (blocks) ----------
const LEVEL_RANK = { constitution: 5, statute: 4, regulation: 3, bindingPrecedent: 2, persuasivePrecedent: 1, secondary: 0 };
const LEVEL_LABEL = { constitution: "constitution", statute: "statute", regulation: "regulation", bindingPrecedent: "binding precedent", persuasivePrecedent: "persuasive precedent", secondary: "secondary" };

function renderTheory() {
  const t = state.theory;
  $("#theory-empty").hidden = !!t;
  $("#theory-view").hidden = !t;
  $("#revise-box").hidden = !t;
  $("#legend").hidden = !t;
  if (!t) return;

  const auth = Object.fromEntries((t.authorities || []).map((a) => [a.id, a]));
  const { summary, queries } = verdictMaps();
  const derived = [...summary.entries()].map(([k, v]) => ({ lit: parseLit(k), key: k, ...v }));
  const rules = t.rules || [];
  const byId = Object.fromEntries(rules.map((r) => [r.id, r]));
  const exceptionsOf = {};
  for (const r of rules) if (r.exception_of && byId[r.exception_of]) (exceptionsOf[r.exception_of] ||= []).push(r);

  const authBadge = (id) => {
    const a = auth[id];
    if (!a) return `<span class="auth-badge">${esc(id)}</span>`;
    const level = LEVEL_LABEL[a.level] || a.level;
    let src, why, cls = "";
    if (a.library) { src = `<span class="src lib">${esc(a.library)}</span>`; why = `from the library “${a.library}”`; }
    else if (a.quote && a.quote_found) { src = '<span class="src text">your text</span>'; why = `quoted from your text: “${a.quote}”`; }
    else if (a.quote) { src = '<span class="src bad">quote not found</span>'; why = `its quote isn't in your text: “${a.quote}”`; cls = " unsourced"; }
    else { src = '<span class="src bad">no source</span>'; why = "neither quoted from your text nor from a selected library"; cls = " unsourced"; }
    const verify = a.needs_review ? '<span class="verify" title="The library flags this citation as not yet checked against a source">verify</span>' : "";
    return `<span class="auth-badge lvl-${esc(a.level)}${cls}" title="${esc(level)} · ${esc(why)}">${verify}${esc(a.cite)}${src}</span>`;
  };

  // Who wins when two rules reach opposite conclusions.
  function prevails(r1, r2) {
    const pr = t.priorities || [];
    if (pr.some((p) => p.winner === r1.id && p.loser === r2.id)) return [r1, "explicit priority"];
    if (pr.some((p) => p.winner === r2.id && p.loser === r1.id)) return [r2, "explicit priority"];
    const a1 = auth[r1.authority] || {}, a2 = auth[r2.authority] || {};
    const k1 = LEVEL_RANK[a1.level] ?? 0, k2 = LEVEL_RANK[a2.level] ?? 0;
    if (k1 !== k2) return k1 > k2 ? [r1, `${LEVEL_LABEL[a1.level]} outranks ${LEVEL_LABEL[a2.level]}`] : [r2, `${LEVEL_LABEL[a2.level]} outranks ${LEVEL_LABEL[a1.level]}`];
    if ((a1.enacted || 0) !== (a2.enacted || 0)) return (a1.enacted || 0) > (a2.enacted || 0) ? [r1, "later in time"] : [r2, "later in time"];
    return [null, "neither is preferred, so they defeat each other"];
  }

  function derivedRows(patternLit) {
    const pat = parseLit(patternLit);
    const rows = derived.filter((d) => matches(pat, d.lit));
    if (!rows.length) return state.check ? `<div class="derived none">Lean derived no instance of this conclusion.</div>` : "";
    const show = (d) => d.lit.pred === "applicable" && d.lit.neg && d.lit.args.length
      ? `<span class="pill excepts v-${d.record}">rule <span class="rid">${esc(d.lit.args[0].name)}</span> does not apply${d.lit.args.length > 1 ? ` to ${d.lit.args.slice(1).map((a) => `<span class="arg">${esc(a.name)}</span>`).join("")}` : ""}</span>`
      : pill(d.lit, { verdict: d.record });
    return `<div class="derived">${rows.map((d) => `<div class="derived-row"><span class="derived-arrow">⤷</span>${show(d)}<span class="verdicts">${verdictChip(d.record, "record")}${d.burden !== d.record ? verdictChip(d.burden, "on burden") : ""}</span></div>`).join("")}</div>`;
  }

  function ruleBlock(r) {
    const ex = !!r.exception_of;
    const ifs = (r.antecedents || []).map((l) => pill(l)).join('<span class="and">and</span>') || '<span class="sub">always</span>';
    let then, rowsFor;
    if (ex) {
      const target = byId[r.exception_of];
      const args = (r.exception_args || []).map((x) => `<span class="arg${x.startsWith("?") ? " var" : ""}">${esc(x)}</span>`).join("");
      then = `<span class="pill excepts">rule <span class="rid">${esc(r.exception_of)}</span>${target?.name ? `<span class="pw">${esc(target.name)}</span>` : ""} does not apply${args ? ` to ${args}` : ""}</span>`;
      rowsFor = `¬applicable(${[r.exception_of, ...(r.exception_args || [])].join(", ")})`;
    } else {
      then = pill(r.conclusion);
      rowsFor = r.conclusion;
    }
    const conflicts = ex ? [] : rules.filter((o) => !o.exception_of && o.id !== r.id && (() => {
      const a = parseLit(r.conclusion), b = parseLit(o.conclusion);
      return a.pred === b.pred && a.neg !== b.neg && a.args.length === b.args.length;
    })());
    const conflictHtml = conflicts.map((o) => {
      const [w, why] = prevails(r, o);
      return `<div class="conflict">⇄ Conflicts with <span class="rid">${esc(o.id)}</span>: ${w ? `<b>${esc(w.id)}</b> prevails (${esc(why)})` : esc(why)}</div>`;
    }).join("");
    const kids = exceptionsOf[r.id] || [];
    const unless = kids.length ? `<div class="unless">${kids.map((k) => `<div class="unless-row"><span class="kw kw-unless">UNLESS</span>${ruleBlock(k)}</div>`).join("")}</div>` : "";
    return `<div class="block rule${ex ? " exception" : ""}" data-rule="${esc(r.id)}">
      <div class="block-head"><span class="rid">${esc(r.id)}</span><span class="bname">${esc(r.name || "")}</span>${authBadge(r.authority)}</div>
      ${!r.library && auth[r.authority]?.quote ? `<blockquote class="rule-quote">“${esc(auth[r.authority].quote)}”</blockquote>` : ""}
      <div class="slot"><span class="kw kw-if">IF</span><div class="pills">${ifs}</div></div>
      <div class="slot"><span class="kw kw-then">THEN</span><div class="pills">${then}</div></div>
      ${derivedRows(rowsFor)}${conflictHtml}${unless}
    </div>`;
  }

  const parts = [];
  if (leanDirty()) parts.push(`<div class="banner">The Lean source has changed since these blocks were drawn. Press <b>Check with Lean</b> in the Lean drawer to update them.</div>`);
  if (state.check && state.check.export == null && state.leanChecked) parts.push(`<div class="banner bad">The last check couldn't read a theory from the Lean, so these blocks show the last version that could be read. See Results.</div>`);
  parts.push(`<div class="block header-block"><h3 class="t-title">${esc(t.title)}</h3><p class="t-summary">${esc(t.summary)}</p></div>`);
  if (t.notes?.length) {
    parts.push(`<div class="block notes-block"><div class="section-label">Review these choices</div><ul>${t.notes.map((n) => `<li>${esc(n)}</li>`).join("")}</ul></div>`);
  }

  // Questions first: they are what the person asked.
  if (t.queries?.length) {
    const qs = t.queries.map((q) => {
      const key = litKey(parseLit(q.claim));
      const s = summary.get(key);
      const ledger = queries.get(key);
      const record = ledger?.record || s?.record || null;
      const burden = ledger?.burden || s?.burden || record;
      const predicted = q.expect !== "none" ? q.expect : null;
      const status = !record || !predicted ? "" : record === predicted
        ? `<span class="match ok" title="Claude's prediction matches Lean">✓</span>`
        : `<span class="match bad" title="Claude predicted ${esc(predicted)}; Lean computed ${esc(record)}">≠</span>`;
      const answer = record ? `<div class="answer a-${record}"><span class="answer-label">${ANSWER[record]}</span>${
        record === "open" ? "<span>as the record stands: the arguments for and against defeat each other.</span>"
        : record === "accepted" ? "<span>An argument for it survives every challenge.</span>"
        : "<span>No argument for it survives.</span>"}</div>` : "";
      let why = "";
      if (record === "open") {
        const turns = (ledger?.turnsOn || []).map((d) =>
          `<li>${pill(d.claim)} <span class="chip ${d.status.startsWith("alleged") ? "alleged" : ""}">${esc(d.status.replace(/, preponderance$/, ""))}</span>${d.note ? ` <span class="fact-note">${esc(d.note)}</span>` : ""}</li>`).join("");
        const failing = (ledger?.failing || []).map((d) => pill(d.claim)).join(" ");
        why = `<div class="undecided">
          ${turns ? `<div class="u-label">It turns on:</div><ul class="turns">${turns}</ul>` : '<div class="u-label">The arguments for and against defeat each other.</div>'}
          ${burden && burden !== "open"
            ? `<div class="u-burden"><span class="u-label">On the burden of proof:</span> <span class="answer-label small a-${burden}">${ANSWER[burden]}</span>${failing ? ` <span class="sub">because these allegations aren't proven:</span> ${failing}` : ""}</div>`
            : `<div class="u-burden"><span class="u-label">On the burden of proof:</span> still undecided.</div>`}
        </div>`;
      }
      return `<div class="block question q-${record || "unchecked"}">
        <div class="q-text">${esc(q.question)}</div>
        ${answer}
        <div class="q-row">${pill(q.claim, { verdict: record })}</div>
        ${why}
        <div class="q-verdicts">${predicted ? `<span class="pred">Claude predicted ${verdictChip(predicted)}</span>` : ""}${record ? `<span class="pred">Lean: ${verdictChip(record, "record")}${burden && burden !== record ? verdictChip(burden, "on burden") : ""}</span>` : state.check ? "" : '<span class="sub">Not checked yet</span>'}${status}</div>
      </div>`;
    }).join("");
    parts.push(`<div class="group"><div class="section-label">Questions</div>${qs}${unansweredBlocks(t)}</div>`);
  } else if (t.unanswered?.length) {
    parts.push(`<div class="group"><div class="section-label">Questions</div>${unansweredBlocks(t)}</div>`);
  }


  // Facts: disputes as two-sided blocks, the rest by status.
  const premises = t.premises || [];
  const atomKey = (p) => { const l = parseLit(p.claim); return l.pred + "(" + l.args.map((a) => a.name).join(",") + ")"; };
  const groups = {};
  for (const p of premises) (groups[atomKey(p)] ||= []).push(p);
  const disputed = new Set();
  const disputes = [];
  for (const ps of Object.values(groups)) {
    const pos = ps.filter((p) => !parseLit(p.claim).neg), neg = ps.filter((p) => parseLit(p.claim).neg);
    if (pos.length && neg.length) { ps.forEach((p) => disputed.add(p)); disputes.push({ pos, neg }); }
  }
  const side = (p) => `<div class="side">${pill(p.claim)}<div class="fact-meta">${factBadges(p)}</div>${p.note ? `<div class="fact-note">${esc(p.note)}</div>` : ""}</div>`;
  function factBadges(p) {
    const b = [`<span class="chip ${esc(p.kind)}">${esc(p.kind)}</span>`];
    if (p.kind === "alleged") b.push(p.burden !== "nobody" ? `<span class="chip burden">${esc(p.burden)} must prove</span>` : `<span class="chip">no burden</span>`);
    if (p.kind === "alleged" && p.standard !== "preponderance") b.push(`<span class="chip">${esc(p.standard)}</span>`);
    if (p.kind === "interpretation") b.push(authBadge(p.authority));
    return b.join("");
  }
  const factParts = disputes.map((d) => `<div class="block dispute"><div class="dispute-head">⚖ Disputed: ${pill(d.pos[0].claim)}</div><div class="sides">${d.pos.map(side).join("")}<div class="versus">vs</div>${d.neg.map(side).join("")}</div></div>`);
  const lanes = [["stipulated", "Agreed"], ["found", "Found by the court"], ["alleged", "Alleged"], ["assumption", "Assumed"], ["interpretation", "Interpretations"]];
  for (const [kind, label] of lanes) {
    const ps = premises.filter((p) => p.kind === kind && !disputed.has(p));
    if (!ps.length) continue;
    factParts.push(`<div class="block facts"><div class="lane-label">${label}</div><div class="fact-list">${ps.map((p) => `<div class="fact">${pill(p.claim)}${kind === "alleged" || kind === "interpretation" ? `<span class="fact-meta">${factBadges(p)}</span>` : ""}${p.note ? `<span class="fact-note">${esc(p.note)}</span>` : ""}</div>`).join("")}</div></div>`);
  }
  if (factParts.length) parts.push(`<div class="group"><div class="section-label">Facts</div>${factParts.join("")}</div>`);

  // The reasoning comes after the facts it works from.
  const tops = rules.filter((r) => !r.exception_of || !byId[r.exception_of]);
  if (tops.length) parts.push(`<div class="group"><div class="section-label">Rules</div>${tops.map(ruleBlock).join("")}</div>`);

  if (t.authorities?.length) {
    const review = t.authorities.filter((a) => a.needs_review).length;
    const unsourced = t.authorities.filter((a) => !a.library && !a.quote_found).length;
    const flags = [unsourced ? `${unsourced} without a source` : "", review ? `${review} to verify` : ""].filter(Boolean).join(" · ");
    parts.push(`<details class="group authorities"${flags ? " open" : ""}><summary class="section-label">Authorities (${t.authorities.length})${flags ? ` · <span class="verify-count">${flags}</span>` : ""}</summary>${t.authorities.map((a) => `<div class="auth-row">${authBadge(a.id)}<span class="sub">${esc(LEVEL_LABEL[a.level] || a.level)}${a.jurisdiction ? " · " + esc(a.jurisdiction) : ""}${a.enacted ? " · " + a.enacted : ""}</span></div>`).join("")}</details>`);
  }
  $("#theory-view").innerHTML = parts.join("");
}

function unansweredBlocks(t) {
  return (t.unanswered || []).map((u) => `<div class="block question unanswered">
    <div class="q-text">${esc(u.question)}</div>
    <div class="q-verdicts"><span class="chip">not answered</span><span>${u.needs ? `Needs ${esc(u.needs.replace(/^the /, "the "))}, which neither your text nor a selected library provides.` : "Neither your text nor a selected library provides the law."} Add it to the questions box or select a library that covers it.</span></div>
  </div>`).join("");
}

// Hovering a claim highlights every claim with the same predicate.
document.addEventListener("mouseover", (e) => {
  const p = e.target.closest?.(".pill[data-pred]");
  document.querySelectorAll(".pill.linked").forEach((x) => x.classList.remove("linked"));
  if (p) document.querySelectorAll(`.pill[data-pred="${CSS.escape(p.dataset.pred)}"]`).forEach((x) => x.classList.add("linked"));
});

// ---------- results ----------
function verdictOf(text) {
  const m = /^Verdict: (accepted|open|rejected)/m.exec(text) || /^✓ .*: (accepted|open|rejected)$/m.exec(text);
  return m ? m[1] : null;
}

// `#ledger theory ⊢ .neg (atom "p" ["a", var "x"]) expect .open` → `¬p(a, ?x) · expect open`
function friendly(source) {
  return source
    .replace(/^#ledger\s+\S+\s+⊢\s+/, "")
    .replace(/\.(pos|neg) \(atom "([^"]*)"(?: \[([^\]]*)\])?\)/g, (_, pol, pred, args) => {
      const terms = (args || "").split(",").map((t) => t.trim()).filter(Boolean)
        .map((t) => (t.startsWith("var ") ? "?" + t.slice(5, -1) : t.replace(/^"|"$/g, "")));
      return (pol === "neg" ? "¬" : "") + pred + (terms.length ? `(${terms.join(", ")})` : "");
    })
    .replace(/ expect \.(\w+)$/, " · expected $1");
}

function questionFor(line, leanLines) {
  for (let i = line - 2; i >= 0 && i >= line - 4; i--) {
    const s = (leanLines[i] || "").trim();
    if (s.startsWith("-- ")) return s.slice(3);
    if (s && !s.startsWith("#ledger")) break;
  }
  return "";
}

function renderResults() {
  const r = state.check;
  const box = $("#results");
  box.innerHTML = "";
  if (!r) return;
  const c = r.counts || {};
  if (c.error) setStatus("bad", `✗ ${c.error} error${c.error > 1 ? "s" : ""}`, "Lean rejected part of the theory. See below, or ask Claude to revise.");
  else if (c.disagreement) setStatus("warn", `⚠ ${c.disagreement} ${c.disagreement > 1 ? "predictions differ" : "prediction differs"} from the formal result`, "Claude predicted one verdict; Lean computed another. Check whether the theory or the prediction is wrong.");
  else if (r.messages?.length) {
    const { queries } = verdictMaps();
    const open = [...queries.values()].filter((q) => q.record === "open").length;
    const unanswered = state.theory?.unanswered?.length || 0;
    const total = queries.size + unanswered;
    const parts = [];
    if (open) parts.push(`${open} undecided as the record stands, because ${open > 1 ? "they turn" : "it turns"} on disputed facts. See the question${open > 1 ? "s" : ""} for what ${open > 1 ? "they turn" : "it turns"} on and the answer on the burden of proof.`);
    if (unanswered) parts.push(`${unanswered} not answered: neither your text nor a selected library has the law.`);
    if (open || unanswered) {
      const n = open + unanswered;
      setStatus("warn", `⚖ ${n} of ${total} question${total > 1 ? "s" : ""} ${open && !unanswered ? "undecided" : unanswered && !open ? "not answered" : "without a decided answer"}`,
                parts.join(" ") + " The theory itself checks.");
    } else {
      setStatus("ok", `✓ ${total > 1 ? `All ${total} questions` : "The question"} answered`, "The theory checks, and every prediction matches the formal result.");
    }
  }
  else setStatus("bad", "✗ Lean produced no output", r.stderr || "");

  const leanLines = $("#lean").value.split("\n");
  for (const m of r.messages || []) {
    const verdict = verdictOf(m.text);
    let title, sub = m.source.startsWith("#ledger") ? friendly(m.source) : m.source, open = false;
    if (m.source.startsWith("#ledger") && !m.source.includes("⊢")) {
      title = "All conclusions: as the record stands, and on the burden of proof"; sub = "";
    } else if (m.source.startsWith("#ledger") && m.source.includes(" expect ")) {
      if (m.kind === "info") continue; // a passing prediction; the full ledger follows
      title = "Prediction differs: " + (m.text.split("\n")[0]); open = false;
    } else if (m.source.startsWith("#ledger")) {
      title = questionFor(m.line, leanLines) || "Ledger";
    } else if (m.source === "(provenance)") {
      title = "Law not traceable to your text or a library"; sub = ""; open = true;
    } else if (m.source === "(not sent to Lean)") {
      title = "Refused by the safety check"; sub = `line ${m.line}`; open = true;
    } else if (m.source.startsWith("#lawn_export")) {
      title = "The theory couldn't be read"; sub = ""; open = true;
    } else if (m.source.startsWith("theorem well_formed") && m.kind === "error") {
      title = "The theory is not well formed"; open = true;
    } else {
      title = m.kind === "error" ? "Lean error" : m.kind === "warning" ? "Warning" : "Message";
      open = m.kind === "error";
    }
    const el = document.createElement("details");
    el.className = `result ${m.kind}`;
    el.open = open;
    el.innerHTML = `<summary><span class="q">${esc(title)}${sub ? `<small>${esc(sub)}</small>` : ""}</span>${verdict ? `<span class="chip ${verdict}">${verdict}</span>` : ""}<span class="line-no">L${m.line}</span></summary><pre>${esc(m.text)}</pre>`;
    box.appendChild(el);
  }
  if (r.stderr && r.messages?.length) {
    const el = document.createElement("details");
    el.className = "result warning";
    el.innerHTML = `<summary><span class="q">Lean diagnostics</span></summary><pre>${esc(r.stderr)}</pre>`;
    box.appendChild(el);
  }
}

// ---------- actions ----------
async function runJob(start) {
  setBusy(true);
  const log = $("#log");
  log.hidden = false; log.innerHTML = "";
  setStatus("busy", "Working…");
  try {
    const { job } = await start();
    while (true) {
      await new Promise((r) => setTimeout(r, 700));
      const j = await api(`/api/jobs/${job}`);
      log.innerHTML = j.log.map((l, i) => `<li class="${i === j.log.length - 1 && j.status === "running" ? "current" : ""}">${esc(l.msg)} <span class="sub">${l.t}s</span></li>`).join("");
      if (j.status === "failed") throw new Error(j.error);
      if (j.status === "done") return j.result;
    }
  } finally {
    setBusy(false);
  }
}

function applyResult(res) {
  if (res.view) state.theory = res.view;
  state.leanChecked = res.lean || "";
  $("#lean").value = res.lean || "";
  state.check = res.check;
  renderResults();
  renderTheory();
  if (res.repairs) {
    const li = document.createElement("li");
    li.textContent = `Claude repaired the theory ${res.repairs} time${res.repairs > 1 ? "s" : ""} after Lean found problems.`;
    $("#log").appendChild(li);
  }
  refreshDirty();
  save();
}

async function formalizeText() {
  const facts = $("#facts").value.trim(), questions = $("#questions").value.trim();
  if (state.busy) return;
  if (!facts || !questions) {
    setStatus("bad", "Fill in both boxes", !facts ? "Describe the facts of the case." : "Ask at least one legal question.");
    $("#" + (!facts ? "facts" : "questions")).focus();
    return;
  }
  if (state.auth && !state.auth.connected) { openAuth(); return; }
  try {
    applyResult(await runJob(() => api("/api/formalize", { facts, questions, libraries: selectedLibraries() })));
  } catch (e) {
    setStatus("bad", "✗ Formalization failed", e.message);
    if (/connect claude|credentials/i.test(e.message)) { refreshAuth(true); openAuth(); }
  }
}

async function revise() {
  if (!$("#lean").value.trim() || state.busy) return;
  try {
    const res = await runJob(() => api("/api/revise", {
      facts: $("#facts").value, questions: $("#questions").value, lean: $("#lean").value,
      instruction: $("#instruction").value, check: leanDirty() ? null : state.check,
      libraries: selectedLibraries(),
    }));
    applyResult(res);
    $("#instruction").value = "";
  } catch (e) {
    setStatus("bad", "✗ Revision failed", e.message);
    if (/connect claude|credentials/i.test(e.message)) { refreshAuth(true); openAuth(); }
  }
}

async function checkLean() {
  const lean = $("#lean").value;
  if (!lean.trim() || state.busy) return;
  setBusy(true);
  $("#log").hidden = true;
  setStatus("busy", "Lean is checking…");
  try {
    const res = await api("/api/check", { lean, facts: $("#facts").value, questions: $("#questions").value });
    state.check = res.check;
    state.leanChecked = lean;
    if (res.view) state.theory = res.view;
    renderResults();
    renderTheory();
    refreshDirty();
    save();
  } catch (e) {
    setStatus("bad", "✗ Check failed", e.message);
  } finally {
    setBusy(false);
  }
}

function download() {
  const blob = new Blob([$("#lean").value], { type: "text/plain" });
  const a = document.createElement("a");
  const slug = (state.theory?.title || "draft").toLowerCase().replace(/[^a-z0-9]+/g, "_").replace(/^_|_$/g, "");
  a.href = URL.createObjectURL(blob);
  a.download = `${slug || "draft"}.lean`;
  a.click();
  URL.revokeObjectURL(a.href);
}

function reset() {
  if (!confirm("Clear the facts, questions, theory and results?")) return;
  localStorage.removeItem("lawn.draft");
  Object.assign(state, { theory: null, leanChecked: "", check: null });
  $("#facts").value = ""; $("#questions").value = ""; $("#lean").value = ""; $("#instruction").value = "";
  $("#log").hidden = true; $("#results").innerHTML = "";
  setStatus("idle", "Nothing checked yet.");
  renderTheory(); refreshDirty();
}

// ---------- wiring ----------
function setDrawer(open) {
  $("#drawer").classList.toggle("open", open);
  $("#drawer-body").hidden = !open;
  $("#drawer-toggle").setAttribute("aria-expanded", String(open));
  localStorage.setItem("lawn.drawer", open ? "1" : "");
}
$("#drawer-toggle").addEventListener("click", () => setDrawer(!$("#drawer").classList.contains("open")));
$("#btn-formalize").addEventListener("click", formalizeText);
$("#btn-revise").addEventListener("click", revise);
$("#btn-check").addEventListener("click", checkLean);
$("#btn-download").addEventListener("click", download);
$("#btn-new").addEventListener("click", reset);
for (const id of ["#facts", "#questions"]) {
  $(id).addEventListener("keydown", (e) => { if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) formalizeText(); });
  $(id).addEventListener("input", save);
}
$("#instruction").addEventListener("keydown", (e) => { if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) revise(); });
$("#lean").addEventListener("keydown", (e) => {
  if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) { e.preventDefault(); checkLean(); }
  if (e.key === "Tab") { // indent instead of leaving the editor
    e.preventDefault();
    const t = e.target, s = t.selectionStart;
    t.setRangeText("  ", s, t.selectionEnd, "end");
  }
});
$("#lean").addEventListener("input", () => { refreshDirty(); save(); });
$("#lean").addEventListener("change", renderTheory);


// ---------- Claude connection ----------
function showAuth(st) {
  state.auth = st;
  const btn = $("#btn-auth");
  btn.classList.toggle("connected", !!st.connected);
  btn.classList.toggle("disconnected", !st.connected);
  $("#auth-label").textContent = st.connected ? "Claude connected" : "Connect Claude";
  btn.title = st.connected ? `Using ${st.source}${st.key_hint ? " " + st.key_hint : ""}` : st.detail || "Not connected";
  const box = $("#auth-status");
  if (st.connected) {
    box.className = "status ok";
    box.innerHTML = `✓ Connected to ${esc(st.model)}<span class="detail">Using ${esc(st.source)}${st.key_hint ? " " + esc(st.key_hint) : ""}.</span>`;
  } else {
    box.className = "status warn";
    box.innerHTML = `Not connected<span class="detail">${esc(st.detail || "No credentials found.")}</span>`;
  }
  $("#btn-forget-key").hidden = !st.key_hint;
}

async function refreshAuth(refresh = false) {
  try { showAuth(await api("/api/auth" + (refresh ? "?refresh" : ""))); }
  catch (e) { showAuth({ connected: false, detail: e.message }); }
}

function openAuth() { $("#auth-dialog").showModal(); }

async function saveKey() {
  const key = $("#api-key").value.trim();
  if (!key) return;
  const btn = $("#btn-save-key");
  btn.disabled = true; btn.textContent = "Checking…";
  try {
    showAuth(await api("/api/auth", { api_key: key }));
    $("#api-key").value = "";
    setTimeout(() => $("#auth-dialog").close(), 700);
  } catch (e) {
    const box = $("#auth-status");
    box.className = "status bad";
    box.innerHTML = `✗ That key didn't work<span class="detail">${esc(e.message)}</span>`;
  } finally {
    btn.disabled = false; btn.textContent = "Check and save";
  }
}

$("#btn-auth").addEventListener("click", () => { openAuth(); refreshAuth(true); });
$("#btn-auth-recheck").addEventListener("click", async () => {
  $("#auth-status").className = "status busy"; $("#auth-status").textContent = "Checking…";
  await refreshAuth(true);
});
$("#btn-save-key").addEventListener("click", saveKey);
$("#api-key").addEventListener("keydown", (e) => { if (e.key === "Enter") { e.preventDefault(); saveKey(); } });
$("#btn-forget-key").addEventListener("click", async () => {
  if (confirm("Delete the saved API key from this computer?")) showAuth(await api("/api/auth/forget", {}));
});

// ---------- libraries ----------
state.libraries = [];
function selectedLibraries() {
  const saved = localStorage.getItem("lawn.libraries");
  // On first use, every library in the repo is selected.
  if (saved === null) return state.libraries.filter((l) => !l.user).map((l) => l.id);
  const ids = JSON.parse(saved);
  return ids.filter((id) => state.libraries.some((l) => l.id === id));
}
function setSelected(ids) { localStorage.setItem("lawn.libraries", JSON.stringify(ids)); renderLibChips(); }

function renderLibChips() {
  const sel = selectedLibraries();
  const names = state.libraries.filter((l) => sel.includes(l.id)).map((l) => `<span class="lib-chip">${esc(l.name)}</span>`);
  $("#lib-chips").innerHTML = names.length ? names.join("") : '<span class="sub">Lawn only</span>';
  $("#btn-libraries").textContent = `Libraries (${sel.length})`;
}

function renderLibList() {
  const sel = selectedLibraries();
  $("#lib-list").innerHTML = state.libraries.map((l) => `
    <div class="lib-item${sel.includes(l.id) ? " on" : ""}" data-id="${esc(l.id)}">
      <input type="checkbox" ${sel.includes(l.id) ? "checked" : ""} aria-label="Use ${esc(l.name)}">
      <div class="lib-title">${esc(l.name)}<span class="chip">${l.user ? "saved by you" : "in the repo"}</span></div>
      <div class="lib-actions"><button type="button" class="ghost lib-view">Source</button>${l.user ? '<button type="button" class="ghost danger lib-del">Delete</button>' : ""}</div>
      <div class="lib-desc">${esc(l.description)}</div>
      <div class="lib-meta sub">${l.modules.map((m) => `<code>import ${esc(m)}</code>`).join(" ")}</div>
    </div>`).join("") || '<div class="sub">No libraries found under Library/.</div>';
}

async function loadLibraries() {
  try { state.libraries = await api("/api/libraries"); } catch { state.libraries = []; }
  renderLibChips(); renderLibList();
}

function openLibraries() { renderLibList(); $("#lib-save-status").textContent = ""; $("#lib-dialog").showModal(); }
$("#btn-libraries").addEventListener("click", openLibraries);
$("#btn-libraries-2").addEventListener("click", openLibraries);

$("#lib-list").addEventListener("change", (e) => {
  if (e.target.type !== "checkbox") return;
  const id = e.target.closest(".lib-item").dataset.id;
  const sel = new Set(selectedLibraries());
  e.target.checked ? sel.add(id) : sel.delete(id);
  setSelected([...sel]);
  renderLibList();
});
$("#lib-list").addEventListener("click", async (e) => {
  const item = e.target.closest(".lib-item");
  if (!item) return;
  const id = item.dataset.id;
  if (e.target.classList.contains("lib-view")) {
    const open = item.querySelector(".lib-source");
    if (open) { open.remove(); return; }
    const { source } = await api(`/api/libraries/${encodeURIComponent(id)}/source`);
    item.insertAdjacentHTML("beforeend", `<pre class="lib-source">${esc(source)}</pre>`);
  } else if (e.target.classList.contains("lib-del")) {
    const lib = state.libraries.find((l) => l.id === id);
    if (!confirm(`Delete the library "${lib.name}"? Its folder ${lib.folder} is removed from disk, and drafts that import it will stop checking.`)) return;
    try { await api("/api/libraries/delete", { id }); await loadLibraries(); }
    catch (err) { alert(err.message); }
  }
});
$("#btn-lib-save").addEventListener("click", async () => {
  const status = $("#lib-save-status");
  const lean = $("#lean").value;
  if (!lean.trim()) { status.textContent = "There is no draft to save yet."; return; }
  if (leanDirty() || !state.check?.ok) { status.textContent = "Check the draft first: only a draft that checks without errors can be saved."; return; }
  const btn = $("#btn-lib-save");
  btn.disabled = true; status.textContent = "Saving and building…";
  try {
    const lib = await api("/api/libraries/save", { name: $("#lib-name").value, description: $("#lib-desc").value, lean });
    await loadLibraries();
    setSelected([...new Set([...selectedLibraries(), lib.id])]);
    renderLibList();
    status.textContent = `Saved as ${lib.folder}. It is selected for new drafts.`;
    $("#lib-name").value = ""; $("#lib-desc").value = "";
  } catch (err) {
    status.textContent = err.message;
  } finally { btn.disabled = false; }
});

(async function init() {
  load();
  setDrawer(!!localStorage.getItem("lawn.drawer"));
  refreshAuth();
  loadLibraries();
  renderResults(); renderTheory(); refreshDirty();
  try {
    const examples = await api("/api/examples");
    const sel = $("#examples");
    examples.forEach((ex, i) => sel.insertAdjacentHTML("beforeend", `<option value="${i}">${esc(ex.name)}</option>`));
    sel.addEventListener("change", () => {
      if (sel.value === "") return;
      const empty = !$("#facts").value.trim() && !$("#questions").value.trim();
      if (empty || confirm("Replace the current facts and questions with this example?")) {
        $("#facts").value = examples[+sel.value].facts;
        $("#questions").value = examples[+sel.value].questions;
        save();
      }
      sel.value = "";
    });
  } catch { /* examples are optional */ }
})();
