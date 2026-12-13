import { transcriptViewer } from "./transcripts.js";

const byId = (id) => document.getElementById(id);
const fmt = new Intl.NumberFormat(undefined, { maximumFractionDigits: 1 });
const usd = new Intl.NumberFormat(undefined, { style: "currency", currency: "USD", maximumFractionDigits: 6 });
const number = (value) => typeof value === "number" && Number.isFinite(value);
const human = (name) => ({
  bash: "Bash", bash_only: "Bash only", "bash-only": "Bash only", theoremsearch: "TheoremSearch",
  mcp__theoremsearch__theorem_search: "TheoremSearch", infrastructure_error: "Infrastructure error",
  preflight: "Preflight", running: "Running", complete: "Complete", checked: "Preflight only",
  accepted: "Accepted", rejected: "Rejected", timeout: "Timeout", compare_statements: "Statement mismatch",
  check_axioms: "Unapproved axiom", solver_timeout: "Solver time limit", judge_timeout: "Judge time limit",
  pi_resolved_unexpected_model: "Pi resolved a different model; proof not judged",
})[name] ?? (typeof name === "string" ? name.replaceAll("_", " ") : "Unknown");
const tone = (status) => ({
  accepted: "good", rejected: "bad", infrastructure_error: "warn", timeout: "warn",
  running: "live", preflight: "live", complete: "good", error: "warn", interrupted: "warn",
})[status] ?? "";
const attempts = (run) => run?.attempts ?? [];
const problems = (run) => run?.benchmark?.problems ?? [];
const modelLabel = (run) => run.model || "No model";
const resolvedModel = (result) => {
  const model = result?.usage?.model;
  return model?.provider && model.id ? `${model.provider}/${model.id}` : null;
};
const isoTime = (time) => Number.isFinite(Date.parse(time)) ? new Date(time).toLocaleString() : "Unknown time";
const make = (tag, content, cls) => {
  const el = document.createElement(tag);
  if (content != null) el.textContent = content;
  if (cls) el.className = cls;
  return el;
};
const badge = (status, label = human(status)) => make("span", label, `badge ${tone(status)}`);

let runs = new Map();
const manual = { a: false, b: false };
const selected = { a: "", b: "" };
let view = "compare", allProblem = "", loading = false;

function label(run) {
  return `${human(run.profile)} · ${modelLabel(run)} · ${isoTime(run.started_at)}`;
}
const transcripts = transcriptViewer(label);

function options() {
  const list = [...runs.values()];
  if (!manual.a) selected.a = list.find((r) => r.profile === "bash-only" && r.model)?.run_id ?? "";
  if (!manual.b) {
    const a = runs.get(selected.a);
    const search = list.filter((r) => r.profile === "theoremsearch" && r.model);
    selected.b = (search.find((r) => a && differences(a, r).length === 0) ?? search[0])?.run_id ?? "";
  }
  for (const slot of ["a", "b"]) {
    const select = byId(`run-${slot}`);
    if (selected[slot] && !runs.has(selected[slot])) selected[slot] = "";
    const children = [new Option("No run selected", ""), ...list.map((r) => new Option(label(r), r.run_id))];
    // Avoid replacing an open select's options on every polling tick.
    if (Array.from(select.options, (o) => [o.value, o.text]).toString() !== children.map((o) => [o.value, o.text]).toString()) {
      select.replaceChildren(...children);
    }
    select.disabled = list.length === 0;
    select.value = selected[slot];
  }
}

function metric(title, value, detail) {
  const item = make("div", null, "metric");
  item.append(make("dt", title), make("dd", value), make("small", detail));
  return item;
}

function measured(run, getter) {
  const rows = attempts(run);
  const values = rows.map(getter).filter(number);
  return {
    value: values.length ? values.reduce((sum, n) => sum + n, 0) : null,
    complete: values.length === rows.length && rows.every((r) => r.usage?.usage_complete !== false),
    count: values.length,
  };
}

function renderSummary(slot, run) {
  const dest = byId(`summary-${slot}`);
  if (!run) {
    dest.replaceChildren(make("p", slot === "a" ? "Select a run to get started." : "Select a second run to compare.", "quiet"));
    return;
  }
  const rows = attempts(run);
  const solved = rows.filter((r) => r.status === "accepted").length;
  const planned = problems(run).length;
  const tokens = measured(run, (r) => r.usage?.tokens?.total);
  const cost = measured(run, (r) => r.usage?.cost_usd);
  const meta = make("div", null, "run-meta");
  const link = make("a", "Run JSON");
  link.href = run.path;
  const errorCount = rows.filter((r) => r.status === "infrastructure_error").length;
  const limit = run.timeout_seconds === 0 ? "No solver limit"
    : number(run.timeout_seconds) && `${run.timeout_seconds}s limit`;
  const config = [run.benchmark?.track, run.thinking && `${run.thinking} thinking`, limit].filter(Boolean);
  meta.append(badge(run.status), make("span", config.join(" · ")), link);
  if (transcripts.available && run.model) {
    const open = make("button", "View transcript");
    open.type = "button";
    open.addEventListener("click", () => transcripts.open(run.run_id));
    meta.append(open);
  }
  const metrics = make("dl", null, "metrics");
  metrics.append(
    metric("Accepted / planned", `${fmt.format(solved)} / ${fmt.format(planned)}`,
      `${rows.length} finished${errorCount ? ` · ${errorCount} infra error${errorCount === 1 ? "" : "s"}` : ""}`),
    metric("Tokens", tokens.value === null ? "—" : fmt.format(tokens.value),
      tokens.value === null ? "Not reported" : tokens.complete ? "Reported total" : `Partial · ${tokens.count} reported`),
    metric("Est. cost", cost.value === null ? "—" : usd.format(cost.value),
      cost.value === null ? "Not reported" : cost.complete ? "USD" : `Known subtotal · ${cost.count} priced`),
  );
  dest.replaceChildren(meta, metrics);
}

function differences(a, b) {
  const checks = [
    ["benchmark", a.benchmark?.benchmark, b.benchmark?.benchmark],
    ["benchmark revision", a.benchmark?.revision, b.benchmark?.revision],
    ["track", a.benchmark?.track, b.benchmark?.track],
    ["problem slice", JSON.stringify(problems(a)), JSON.stringify(problems(b))],
    ["model", a.model, b.model], ["thinking level", a.thinking, b.thinking],
    ["time limit", a.timeout_seconds, b.timeout_seconds],
    ["Bash time limit", a.bash_timeout_seconds ?? 45, b.bash_timeout_seconds ?? 45],
    ["Lean", a.lean_toolchain, b.lean_toolchain], ["Mathlib", a.mathlib_revision, b.mathlib_revision],
    ["Docker image", a.docker_image_id, b.docker_image_id], ["Pi version", a.pi_version, b.pi_version],
    ["prompt", JSON.stringify(a.prompt), JSON.stringify(b.prompt)],
  ];
  const different = checks.filter(([, av, bv]) => av !== bv).map(([name]) => name);
  if (problems(a).some((id) => a.input_sha256?.[id] && b.input_sha256?.[id] && a.input_sha256[id] !== b.input_sha256[id])) {
    different.push("problem inputs");
  }
  return different;
}

function currentProblem(run) {
  return problems(run)[attempts(run).length];
}

function resultCell(run, problem, result) {
  const td = make("td");
  if (!result) {
    let text = "—";
    if (problems(run).includes(problem)) {
      const current = currentProblem(run) === problem;
      if (current && run.status === "running") text = "In progress";
      else if (current && run.status === "interrupted") text = "Run interrupted · no result";
      else if (current && run.status === "error") text = "Run error · no result";
      else text = ["running", "preflight"].includes(run.status) ? "Pending" : "Not attempted";
    }
    td.append(make("span", text, "quiet"));
    return td;
  }
  td.append(badge(result.status));
  const usage = result.usage;
  const partial = usage?.usage_complete === false;
  const stats = [number(usage?.tokens?.total) && `${fmt.format(usage.tokens.total)} tokens${partial ? " (partial)" : ""}`,
    number(usage?.cost_usd) ? `${usd.format(usage.cost_usd)}${partial ? " (partial)" : ""}` : "Cost unknown",
    number(result.solver_seconds) && `${fmt.format(result.solver_seconds)}s solver`,
    number(result.judge_seconds) && `${fmt.format(result.judge_seconds)}s judge`].filter(Boolean);
  td.append(make("span", stats.join(" · "), "details"));
  const calls = Object.entries(usage?.tool_calls ?? {}).filter(([, count]) => number(count));
  if (calls.length) td.append(make("span", calls.map(([name, count]) => `${human(name)} ×${count}`).join(" · "), "details"));
  if (result.reason) td.append(make("span", human(result.reason), "reason"));
  const resolved = resolvedModel(result);
  if (resolved && resolved !== run.model) td.append(make("span", `Resolved: ${resolved}`, "details resolved-model"));
  return td;
}

function chartValue(result, metric) {
  const value = metric === "seconds" ? result?.solver_seconds : result?.usage?.tokens?.[metric];
  return number(value) && value >= 0 ? value : null;
}

function chartSeries(value, metric, max, { slot = "", partial = false } = {}) {
  const series = make("div", null, slot ? `chart-series chart-${slot.toLowerCase()}` : "chart-series");
  const label = make("div", null, "chart-label");
  const text = value === null ? "Not reported" : `${fmt.format(value)}${metric === "seconds" ? "s" : ""}${partial ? " (partial)" : ""}`;
  if (slot) label.append(make("strong", slot));
  label.append(make("span", text, value === null ? "quiet" : ""));
  series.append(label);
  if (value !== null) {
    const track = make("div", null, "chart-track");
    track.setAttribute("aria-hidden", "true");
    const bar = make("div", null, "chart-bar");
    bar.style.width = `${max > 0 ? (value / max) * 100 : 0}%`;
    track.append(bar);
    series.append(track);
  }
  return series;
}

function chartCell(left, right, metric, max) {
  const td = make("td", null, "chart-cell");
  for (const [slot, result] of [["A", left], ["B", right]]) {
    td.append(chartSeries(chartValue(result, metric), metric, max, {
      slot, partial: metric !== "seconds" && result?.usage?.usage_complete === false,
    }));
  }
  return td;
}

function renderResultHeader(slot, run) {
  const header = byId(`col-${slot}`);
  const letter = slot.toUpperCase();
  if (!run) {
    header.textContent = `Run ${letter}`;
    return;
  }
  header.replaceChildren(`${letter} · ${human(run.profile)}`, make("span", modelLabel(run), "result-model"));
}

function renderComparison() {
  options();
  const a = runs.get(selected.a), b = runs.get(selected.b);
  renderSummary("a", a);
  renderSummary("b", b);
  renderResultHeader("a", a);
  renderResultHeader("b", b);
  const note = byId("comparison-note");
  const changed = a && b ? differences(a, b) : [];
  note.hidden = !changed.length && !(a && b && a.run_id === b.run_id);
  note.textContent = changed.length ? `Configurations differ: ${changed.join(", ")}. Changes may not be attributable to the tool profile.`
    : "Both sides are showing the same run.";
  const ids = [...new Set([...problems(a), ...problems(b)])];
  byId("results-table").hidden = !ids.length;
  byId("chart-controls").hidden = !ids.length;
  const picker = byId("chart-metric");
  const metric = picker.value;
  byId("chart-heading").textContent = picker.selectedOptions[0].text;
  const empty = byId("empty");
  empty.hidden = ids.length > 0;
  empty.textContent = runs.size ? "Select a run to see its problems." : "No run summaries yet. Start a benchmark run from the command line.";
  const maps = [a, b].map((r) => new Map(attempts(r).map((attempt) => [attempt.problem_id, attempt])));
  const chartMax = ids.reduce((max, id) => Math.max(max,
    chartValue(maps[0].get(id), metric) ?? 0, chartValue(maps[1].get(id), metric) ?? 0), 0);
  let gains = 0, losses = 0, paired = 0;
  byId("rows").replaceChildren(...ids.map((id) => {
    const left = maps[0].get(id), right = maps[1].get(id);
    const usable = (r) => ["accepted", "rejected", "timeout"].includes(r?.status);
    const comparable = usable(left) && usable(right);
    const gain = comparable && left.status !== "accepted" && right.status === "accepted";
    const loss = comparable && left.status === "accepted" && right.status !== "accepted";
    if (comparable) paired++;
    if (gain) gains++;
    if (loss) losses++;
    const row = make("tr");
    const name = make("th", id, "problem-id");
    name.scope = "row";
    const delta = make("td");
    if (gain || loss) delta.append(badge(gain ? "accepted" : "rejected", gain ? "Solved by B" : "Solved by A"));
    else delta.textContent = comparable ? "No solve change" : "—";
    row.append(name, chartCell(left, right, metric, chartMax), resultCell(a, id, left), resultCell(b, id, right), delta);
    return row;
  }));
  const flips = byId("flips");
  flips.hidden = !a || !b;
  flips.textContent = `${paired} comparable · ${gains} solved only by B · ${losses} solved only by A`;
}

function acceptedAverage(entries, metric) {
  const values = entries.map(({ result }) => metric !== "seconds" && result.usage?.usage_complete === false
    ? null : chartValue(result, metric)).filter(number);
  return { value: values.length ? values.reduce((sum, n) => sum + n, 0) / values.length : null, count: values.length };
}

function averageCell(average, size, metric, max) {
  const td = make("td", null, metric === "seconds" ? "all-chart-cell avg-time" : "all-chart-cell");
  td.append(chartSeries(average.value, metric, max));
  if (average.count > 0 && average.count < size) {
    td.append(make("span", `${average.count} of ${size} runs measured`, "details"));
  }
  return td;
}

function modelRow({ model, entries, tokens, time }, problem, metric, maxTokens, maxTime, expanded) {
  const tr = make("tr");
  const name = make("th", null, "all-model");
  name.scope = "row";
  const profiles = new Map();
  for (const { run } of entries) profiles.set(run.profile, (profiles.get(run.profile) ?? 0) + 1);
  name.append(make("span", model, "result-model"), make("span",
    [...profiles].map(([profile, count]) => `${human(profile)} ×${count}`).join(" · "), "details"));
  const runCell = make("td");
  const details = make("details", null, "accepted-runs");
  details.dataset.group = JSON.stringify([problem, model]);
  details.open = expanded.has(details.dataset.group);
  details.append(make("summary", `${entries.length} ${entries.length === 1 ? "run" : "runs"}`));
  const list = make("ul");
  for (const { run } of entries) {
    const item = make("li");
    const link = make("a", `${human(run.profile)} · ${isoTime(run.started_at)}`);
    link.href = run.path;
    link.title = "Open run JSON";
    item.append(link);
    if (transcripts.available) {
      const open = make("button", "View transcript");
      open.type = "button";
      open.addEventListener("click", () => transcripts.open(run.run_id, problem));
      item.append(open);
    }
    list.append(item);
  }
  details.append(list);
  runCell.append(details);
  tr.append(name, averageCell(tokens, entries.length, metric, maxTokens),
    averageCell(time, entries.length, "seconds", maxTime), runCell);
  return tr;
}

function renderAllRuns() {
  const modelRuns = [...runs.values()].filter((run) => run.model);
  const ids = [...new Set(modelRuns.flatMap(problems))].sort();
  if (!ids.includes(allProblem)) allProblem = ids[0] ?? "";
  const select = byId("all-problem");
  if (ids.join("\n") !== Array.from(select.options, (o) => o.value).join("\n")) {
    select.replaceChildren(...ids.map((id) => new Option(id, id)));
  }
  select.value = allProblem;
  byId("all-controls").hidden = !ids.length;
  const picker = byId("all-metric");
  const metric = picker.value;
  byId("all-chart-heading").textContent = `Avg. ${picker.selectedOptions[0].text.toLowerCase()}`;
  const groups = new Map();
  let accepted = 0;
  for (const run of modelRuns) {
    const result = attempts(run).find((r) => r.problem_id === allProblem && r.status === "accepted");
    if (!result) continue;
    const model = resolvedModel(result) ?? run.model;
    if (!groups.has(model)) groups.set(model, []);
    groups.get(model).push({ run, result });
    accepted++;
  }
  const rows = [...groups].map(([model, entries]) => ({ model, entries,
    tokens: acceptedAverage(entries, metric), time: acceptedAverage(entries, "seconds"),
  })).sort((a, b) => (a.tokens.value ?? Infinity) - (b.tokens.value ?? Infinity) || a.model.localeCompare(b.model));
  const maxTokens = rows.reduce((n, r) => Math.max(n, r.tokens.value ?? 0), 0);
  const maxTime = rows.reduce((n, r) => Math.max(n, r.time.value ?? 0), 0);
  const count = byId("all-count");
  count.hidden = byId("all-results").hidden = !rows.length;
  count.textContent = `${rows.length} ${rows.length === 1 ? "model" : "models"} · ${accepted} accepted ${accepted === 1 ? "run" : "runs"}`;
  const empty = byId("all-empty");
  empty.hidden = Boolean(rows.length);
  empty.textContent = ids.length ? "No accepted runs for this problem." : "No model runs yet.";
  const body = byId("all-rows");
  const expanded = new Set([...body.querySelectorAll("details[open]")].map((d) => d.dataset.group));
  body.replaceChildren(...rows.map((row) => modelRow(row, allProblem, metric, maxTokens, maxTime, expanded)));
}

function render() {
  transcripts.update(runs);
  for (const name of ["compare", "all"]) {
    byId(`view-${name}`).hidden = view !== name;
    byId(`show-${name}`).setAttribute("aria-pressed", String(view === name));
  }
  if (view === "all") renderAllRuns();
  else renderComparison();
}

async function refresh() {
  if (loading) return;
  loading = true;
  const button = byId("refresh"), status = byId("connection");
  button.disabled = true;
  try {
    const index = await fetch("artifacts/index.json", { cache: "no-store" });
    if (index.status === 404) {
      runs.clear();
      render();
      status.textContent = "Waiting for the first run";
      return;
    }
    if (!index.ok) throw new Error(`Index returned HTTP ${index.status}`);
    const data = await index.json();
    if (data.schema_version !== 1 || !Array.isArray(data.runs)) throw new Error("Unsupported artifact index");
    const paths = data.runs.filter((p) => typeof p === "string" && /^[A-Za-z0-9_-]+\/run\.json$/.test(p));
    const loaded = await Promise.allSettled(paths.map(async (p) => {
      const path = `artifacts/${p}`;
      const response = await fetch(path, { cache: "no-store" });
      if (!response.ok) throw new Error(`Run returned HTTP ${response.status}`);
      const run = await response.json();
      if (run.schema_version !== 1 || run.run_id !== p.split("/")[0] || !Array.isArray(run.attempts)
          || !Array.isArray(run.benchmark?.problems)) throw new Error("Invalid run summary");
      return { ...run, path };
    }));
    runs = new Map(loaded.filter((r) => r.status === "fulfilled").map(({ value }) => [value.run_id, value]));
    render();
    const unread = data.runs.length - runs.size;
    status.textContent = unread ? `${runs.size} loaded · ${unread} unreadable` : `Updated ${new Date().toLocaleTimeString()}`;
  } catch (err) {
    status.textContent = "Could not load run summaries";
    if (!runs.size) {
      const message = location.protocol === "file:" ? "Serve this folder over HTTP (see README) rather than opening index.html directly."
        : String(err.message);
      byId("empty").textContent = byId("all-empty").textContent = message;
    }
  } finally {
    loading = false;
    button.disabled = false;
  }
}

for (const slot of ["a", "b"]) {
  byId(`run-${slot}`).addEventListener("change", (event) => {
    selected[slot] = event.target.value;
    manual[slot] = true;
    render();
  });
}
for (const name of ["compare", "all"]) {
  byId(`show-${name}`).addEventListener("click", () => { view = name; render(); });
}
byId("all-problem").addEventListener("change", (event) => { allProblem = event.target.value; render(); });
for (const id of ["chart-metric", "all-metric"]) byId(id).addEventListener("change", render);
byId("refresh").addEventListener("click", refresh);
refresh();
setInterval(refresh, 5000);
