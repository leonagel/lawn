// lawn web UI: formalize text with Claude, check the theory with Lean.

const $ = (sel) => document.querySelector(sel);
const state = {
  text: "",
  theory: null,     // the formalizer's JSON
  lean: "",         // the Lean source being checked
  leanFromTheory: "", // the Lean last generated from `theory`, to detect hand edits
  check: null,
  busy: false,
};

// ---------- persistence ----------
function save() {
  localStorage.setItem("lawn.draft", JSON.stringify({
    text: $("#text").value, theory: state.theory, lean: $("#lean").value,
    leanFromTheory: state.leanFromTheory, check: state.check,
  }));
}
function load() {
  try {
    const d = JSON.parse(localStorage.getItem("lawn.draft") || "null");
    if (!d) return;
    $("#text").value = d.text || "";
    state.theory = d.theory; state.leanFromTheory = d.leanFromTheory || "";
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
    method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body),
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
  return state.leanFromTheory && $("#lean").value !== state.leanFromTheory;
}
function refreshDirty() {
  const d = leanDirty();
  $("#lean-dirty").hidden = !d;
  $("#edited-note").hidden = !d;
  $("#btn-download").disabled = !$("#lean").value.trim();
}

// ---------- theory view ----------
function renderTheory() {
  const t = state.theory;
  $("#theory-empty").hidden = !!t;
  $("#theory-view").hidden = !t;
  $("#revise-box").hidden = !t;
  if (!t) return;
  const auth = Object.fromEntries((t.authorities || []).map((a) => [a.id, a]));
  const authLabel = (id) => (auth[id] ? auth[id].cite : id);
  const parts = [];
  parts.push(`<div><h3 class="t-title">${esc(t.title)}</h3><p class="t-summary">${esc(t.summary)}</p></div>`);
  if (t.notes?.length) {
    parts.push(`<div><div class="section-label">Review these choices</div><ul class="notes">${t.notes.map((n) => `<li>${esc(n)}</li>`).join("")}</ul></div>`);
  }
  if (t.rules?.length) {
    const rules = t.rules.map((r) => {
      const ex = !!r.exception_of;
      const ifs = (r.antecedents || []).map(litHtml).join(" <span class='kw'>and</span> ");
      const then = ex
        ? `<span class="kw">then</span> rule <span class="rid">${esc(r.exception_of)}</span> does not apply${r.exception_args?.length ? ` to (${esc(r.exception_args.join(", "))})` : ""}`
        : `<span class="kw">then</span> ${litHtml(r.conclusion)}`;
      return `<div class="card${ex ? " exception" : ""}">
        <div class="rule-head"><span class="rid">${esc(r.id)}</span>${ex ? '<span class="chip open">exception</span>' : ""}<span class="rname">${esc(r.name)}</span><span class="auth">${esc(authLabel(r.authority))}</span></div>
        <div class="logic"><span class="kw">if</span> ${ifs || "<span class='sub'>always</span>"}<br>${then}</div></div>`;
    }).join("");
    parts.push(`<div><div class="section-label">Rules</div>${rules}</div>`);
  }
  if (t.priorities?.length) {
    parts.push(`<div><div class="section-label">Priorities</div>${t.priorities.map((p) => `<span class="rid">${esc(p.winner)}</span> prevails over <span class="rid">${esc(p.loser)}</span>`).join("<br>")}</div>`);
  }
  if (t.premises?.length) {
    const rows = t.premises.map((p) => {
      const extra = p.kind === "alleged" ? `<div class="sub">burden: ${esc(p.burden)}${p.standard !== "preponderance" ? `, ${esc(p.standard)}` : ""}</div>`
        : p.kind === "interpretation" ? `<div class="sub">${esc(authLabel(p.authority))}</div>` : "";
      return `<tr><td class="mono">${litHtml(p.claim)}</td><td><span class="chip ${esc(p.kind)}">${esc(p.kind)}</span>${extra}</td><td>${esc(p.note)}</td></tr>`;
    }).join("");
    parts.push(`<div><div class="section-label">Premises</div><table><thead><tr><th>Claim</th><th>Status</th><th>Note</th></tr></thead><tbody>${rows}</tbody></table></div>`);
  }
  if (t.authorities?.length) {
    const rows = t.authorities.map((a) => `<tr><td class="mono">${esc(a.id)}</td><td>${esc(a.cite)}</td><td><span class="chip">${esc(a.level)}</span></td></tr>`).join("");
    parts.push(`<div><div class="section-label">Authorities</div><table><tbody>${rows}</tbody></table></div>`);
  }
  if (t.queries?.length) {
    const rows = t.queries.map((q) => `<tr><td>${esc(q.question)}</td><td class="mono">${litHtml(q.claim)}</td><td>${q.expect !== "none" ? `<span class="chip ${esc(q.expect)}">${esc(q.expect)}</span>` : ""}</td></tr>`).join("");
    parts.push(`<div><div class="section-label">Questions · Claude's prediction</div><table><tbody>${rows}</tbody></table></div>`);
  }
  $("#theory-view").innerHTML = parts.join("");
}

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
  else if (r.messages?.length) setStatus("ok", "✓ The theory checks", "Well formed; every prediction matches the formal result.");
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
  state.theory = res.theory;
  state.leanFromTheory = res.lean || "";
  $("#lean").value = res.lean || "";
  state.check = res.check;
  renderTheory();
  renderResults();
  if (res.unrepaired?.length && !res.check) {
    setStatus("bad", "✗ The theory couldn't be rendered", res.unrepaired.join("\n"));
  }
  if (res.repairs) {
    const li = document.createElement("li");
    li.textContent = `Claude repaired the theory ${res.repairs} time${res.repairs > 1 ? "s" : ""} after Lean found problems.`;
    $("#log").appendChild(li);
  }
  refreshDirty();
  save();
}

async function formalizeText() {
  const text = $("#text").value.trim();
  if (!text || state.busy) return;
  try {
    applyResult(await runJob(() => api("/api/formalize", { text })));
  } catch (e) {
    setStatus("bad", "✗ Formalization failed", e.message);
  }
}

async function revise() {
  if (!state.theory || state.busy) return;
  try {
    const res = await runJob(() => api("/api/revise", {
      text: $("#text").value, theory: state.theory,
      instruction: $("#instruction").value, edited_lean: leanDirty() ? $("#lean").value : "",
    }));
    applyResult(res);
    $("#instruction").value = "";
  } catch (e) {
    setStatus("bad", "✗ Revision failed", e.message);
  }
}

async function checkLean() {
  const lean = $("#lean").value;
  if (!lean.trim() || state.busy) return;
  setBusy(true);
  $("#log").hidden = true;
  setStatus("busy", "Lean is checking…");
  try {
    state.check = await api("/api/check", { lean });
    renderResults();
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
  if (!confirm("Clear the text, theory and results?")) return;
  localStorage.removeItem("lawn.draft");
  Object.assign(state, { theory: null, leanFromTheory: "", check: null });
  $("#text").value = ""; $("#lean").value = ""; $("#instruction").value = "";
  $("#log").hidden = true; $("#results").innerHTML = "";
  setStatus("idle", "Nothing checked yet.");
  renderTheory(); refreshDirty();
}

// ---------- wiring ----------
document.querySelectorAll(".tab").forEach((b) => b.addEventListener("click", () => {
  document.querySelectorAll(".tab").forEach((x) => x.classList.toggle("active", x === b));
  $("#tab-theory").hidden = b.dataset.tab !== "theory";
  $("#tab-lean").hidden = b.dataset.tab !== "lean";
}));
$("#btn-formalize").addEventListener("click", formalizeText);
$("#btn-revise").addEventListener("click", revise);
$("#btn-check").addEventListener("click", checkLean);
$("#btn-download").addEventListener("click", download);
$("#btn-new").addEventListener("click", reset);
$("#text").addEventListener("keydown", (e) => { if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) formalizeText(); });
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
$("#text").addEventListener("input", save);

(async function init() {
  load();
  renderTheory(); renderResults(); refreshDirty();
  try {
    const examples = await api("/api/examples");
    const sel = $("#examples");
    examples.forEach((ex, i) => sel.insertAdjacentHTML("beforeend", `<option value="${i}">${esc(ex.name)}</option>`));
    sel.addEventListener("change", () => {
      if (sel.value === "") return;
      if (!$("#text").value.trim() || confirm("Replace the current text with this example?")) {
        $("#text").value = examples[+sel.value].text; save();
      }
      sel.value = "";
    });
  } catch { /* examples are optional */ }
})();
