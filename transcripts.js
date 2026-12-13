const HTTP = ["http:", "https:"].includes(location.protocol);
const ID = /^[A-Za-z0-9_-]{1,160}$/;
const CHUNK = 256 * 1024;
const MAX_EVENT = 256 * 1024;
const MAX_BLOCK = 128 * 1024;
const MAX_ROWS = 400;
const active = (r) => r?.status === "running" || r?.status === "preflight";
const excerpt = (s, n) => s.length > n ? s.slice(0, n) + " … [truncated]" : s;

function keepRecent(rows, text) {
  rows.push(text);
  if (rows.length > MAX_ROWS) rows.shift();
}

function streamBlock(log, kind, index, text, append = false) {
  const key = `${kind}:${index ?? 0}`;
  let block = log.blocks.get(key);
  if (!block) {
    block = { kind, text: "", clipped: false };
    log.blocks.set(key, block);
    keepRecent(log.activity, block);
  }
  const value = append ? block.text + text : text;
  block.clipped = value.length > MAX_BLOCK || (append && block.clipped);
  block.text = value.slice(0, MAX_BLOCK);
  log.activityVersion++;
}

function line(log, text, oversized) {
  if (!text.trim() && !oversized) return;
  log.count++;
  keepRecent(log.raw, excerpt(text, 4096) + (oversized ? " … [oversized event]" : ""));
  if (oversized) return;
  let event;
  try { event = JSON.parse(text); } catch { return; }
  if (!event || typeof event !== "object") return;
  const update = event.assistantMessageEvent;
  const notice = (value) => {
    keepRecent(log.activity, { kind: "notice", text: excerpt(value, 3000) });
    log.activityVersion++;
  };
  if (event.type === "message_start" && event.message?.role === "assistant") {
    log.blocks.clear();
  } else if (event.type === "message_update" && update) {
    if (update.type === "thinking_start") streamBlock(log, "thinking", update.contentIndex, "");
    else if (update.type === "thinking_delta" && typeof update.delta === "string") {
      streamBlock(log, "thinking", update.contentIndex, update.delta, true);
    } else if (update.type === "thinking_end" && typeof update.content === "string" && update.content) {
      streamBlock(log, "thinking", update.contentIndex, update.content);
    } else if (update.type === "text_delta" && typeof update.delta === "string") {
      streamBlock(log, "text", update.contentIndex, update.delta, true);
    }
  } else if (event.type === "tool_execution_start") {
    const args = typeof event.args?.command === "string" ? event.args.command : JSON.stringify(event.args ?? {});
    notice(`[${event.toolName ?? "tool"}] ${args}`);
  } else if (event.type === "tool_execution_end") {
    const body = Array.isArray(event.result?.content) ? event.result.content
      .filter((b) => b?.type === "text" && typeof b.text === "string").map((b) => b.text).join("\n") : "";
    notice(`[${event.toolName ?? "tool"}: ${event.isError ? "error" : "done"}]${body ? "\n" + body : ""}`);
  } else if (event.type === "message_end" && event.message?.role === "assistant") {
    if (Array.isArray(event.message.content)) {
      event.message.content.forEach((block, index) => {
        if (block?.type === "thinking" && typeof block.thinking === "string" && block.thinking) {
          streamBlock(log, "thinking", index, block.thinking);
        }
      });
    }
    log.blocks.clear();
    if (event.message.stopReason === "error") notice(`[Agent error] ${event.message.errorMessage ?? ""}`);
  } else if (event.type === "agent_settled") {
    notice(event.aborted ? "[Agent stopped]" : "[Agent finished]");
  }
}

function consume(log, text) {
  const parts = text.split("\n");
  parts.forEach((fragment, index) => {
    const room = MAX_EVENT - log.pending.length;
    log.pending += fragment.slice(0, room);
    log.oversized ||= fragment.length > room;
    if (index < parts.length - 1) {
      line(log, log.pending, log.oversized);
      log.pending = "";
      log.oversized = false;
    }
  });
}

function newLog(run, problem) {
  return { run, problem, path: `transcripts/${run}/${problem}.jsonl`, offset: 0, decoder: new TextDecoder(),
    pending: "", oversized: false, raw: [], activity: [], blocks: new Map(), activityVersion: 0,
    count: 0, exists: false, done: false };
}

export function transcriptViewer(labelRun) {
  const el = (id) => document.getElementById(id);
  const panel = el("transcripts"), runSelect = el("transcript-run"), problemSelect = el("transcript-problem");
  const format = el("transcript-format"), pause = el("transcript-pause"), status = el("transcript-status");
  const download = el("transcript-download"), output = el("transcript-output");
  let runs = new Map(), runId = "", fixedRun = false, problemId = "";
  let capable = null, log = null, paused = false, busy = false;
  let rendered = {};

  function say(text) {
    if (status.textContent !== text) status.textContent = text;
  }

  function selectOptions(select, options, value) {
    if (JSON.stringify(Array.from(select.options, (o) => [o.value, o.text])) !== JSON.stringify(options)) {
      select.replaceChildren(...options.map(([id, title]) => new Option(title, id)));
    }
    select.value = value;
  }

  function render(force = false) {
    const raw = format.value === "raw";
    const version = raw ? log?.count : log?.activityVersion;
    const exists = log?.exists;
    if (rendered.log !== log || rendered.raw !== raw || rendered.version !== version || rendered.exists !== exists) {
      const rows = raw ? log?.raw : log?.activity;
      const y = output.scrollTop;
      const atBottom = output.scrollHeight - output.clientHeight - y < 32;
      if (!rows?.length) output.textContent = exists ? "No events to show in this view yet." : "No transcript loaded.";
      else if (raw) output.textContent = rows.join("\n");
      else output.replaceChildren(...rows.map(({ kind, text, clipped }) => {
        const span = document.createElement("span");
        span.className = `transcript-block transcript-${kind}`;
        const value = kind === "thinking" ? `Thinking\n${text || "…"}` : text;
        span.textContent = `${value}${clipped ? "\n… [download JSONL for the full block]" : ""}\n`;
        return span;
      }));
      rendered = { log, raw, version, exists };
      output.scrollTop = force || (atBottom && !paused) ? output.scrollHeight : y;
    } else if (force) output.scrollTop = output.scrollHeight;
    pause.textContent = paused ? "Resume follow" : "Pause follow";
    pause.disabled = !log || capable !== true || log.done;
    download.hidden = !log?.exists;
    if (log?.exists) download.href = log.path;
    else download.removeAttribute("href");
  }

  function sync() {
    const choices = [...runs.values()].filter((r) => r.model && ID.test(r.run_id));
    const next = paused && log ? log.run : fixedRun ? runId : (choices.find(active) ?? choices[0])?.run_id ?? "";
    if (runId !== next || !runs.has(next)) problemId = "";
    runId = runs.has(next) ? next : "";
    const run = runs.get(runId);
    const problems = (run?.benchmark.problems ?? []).filter((p) => typeof p === "string" && ID.test(p));
    if (!problems.includes(problemId)) problemId = "";
    selectOptions(runSelect, [["", "Newest active run (auto)"], ...choices.map((r) => [r.run_id, labelRun(r)])], fixedRun ? runId : "");
    selectOptions(problemSelect, [["", "Current problem (auto)"], ...problems.map((p) => [p, p])], problemId);
    runSelect.disabled = !choices.length || !HTTP || capable === false;
    problemSelect.disabled = !problems.length || !HTTP || capable === false;
    const done = new Set(run?.attempts.map((a) => a.problem_id));
    const current = problems.find((p) => !done.has(p));
    const latest = problems.filter((p) => done.has(p)).at(-1);
    const problem = (paused && log ? log.problem : problemId) || (active(run) ? current ?? latest : latest) || problems[0];
    if (!run || !problem) log = null;
    else if (log?.run !== runId || log?.problem !== problem) log = newLog(runId, problem);
    render();
  }

  async function poll() {
    if (!panel.open || busy) return;
    if (!HTTP) {
      say("Serve the dashboard over HTTP to open transcripts: python3 runner/serve.py");
      return;
    }
    busy = true;
    try {
      if (capable === null) {
        const resp = await fetch("transcripts/status.json", { cache: "no-store", signal: AbortSignal.timeout(5000) });
        capable = resp.ok && (await resp.json()).version === 1;
        sync();
      }
      if (!capable) {
        say("This server serves summaries only. Use python3 runner/serve.py to open transcripts.");
        return;
      }
      if (!log) { say("Select a run to view its transcript."); return; }
      if (paused) { say(`Paused · ${log.problem}`); return; }
      if (log.done) { say(`${log.problem} · ${log.count} events · End of transcript`); return; }
      const target = log;
      const run = runs.get(target.run);
      const stillActive = active(run) && !run.attempts.some((a) => a.problem_id === target.problem);
      let caughtUp = false;
      for (let i = 0; i < 8 && panel.open && !paused && log === target; i++) {
        const resp = await fetch(target.path, { cache: "no-store", signal: AbortSignal.timeout(5000),
          headers: { Range: `bytes=${target.offset}-${target.offset + CHUNK - 1}` } });
        if (!panel.open || log !== target || paused) return;
        if (resp.status === 404) {
          say(stillActive ? `Waiting for ${target.problem} to start…` : `No transcript for ${target.problem}.`);
          return;
        }
        if (resp.status === 416) {
          const match = /^bytes \*\/(\d+)$/.exec(resp.headers.get("Content-Range") ?? "");
          if (!match) throw new Error("Server did not report the transcript size");
          if (Number(match[1]) < target.offset) {
            log = newLog(target.run, target.problem);  // The log was truncated or replaced.
            render(true);
            return;
          }
          target.exists = true;
          caughtUp = true;
          break;
        }
        const range = /^bytes (\d+)-(\d+)\/(\d+)$/.exec(resp.headers.get("Content-Range") ?? "");
        if (resp.status !== 206 || !range || Number(range[1]) !== target.offset) {
          throw new Error("Server did not return the requested transcript range");
        }
        const bytes = await resp.arrayBuffer();
        if (!panel.open || log !== target || paused) return;
        if (bytes.byteLength !== Number(range[2]) - target.offset + 1) throw new Error("Incomplete response");
        target.exists = true;
        target.offset += bytes.byteLength;
        consume(target, target.decoder.decode(bytes, { stream: true }));
        caughtUp = target.offset >= Number(range[3]);
        if (caughtUp) break;
      }
      if (!stillActive && caughtUp) {
        consume(target, target.decoder.decode() + "\n");
        target.done = true;
      }
      const mode = target.done ? "End of transcript" : stillActive ? "Following" : "Loading";
      say(`${target.problem} · ${target.count} events · ${mode}${target.count > MAX_ROWS ? " · Recent output shown" : ""}`);
      render();
    } catch (err) {
      say(`Could not load transcript: ${err.message}.`);
    } finally {
      busy = false;
    }
  }

  panel.addEventListener("toggle", () => { if (panel.open) { sync(); poll(); } });
  runSelect.addEventListener("change", () => {
    runId = runSelect.value; fixedRun = Boolean(runId); problemId = ""; paused = false;
    sync(); poll();
  });
  problemSelect.addEventListener("change", () => { problemId = problemSelect.value; paused = false; sync(); poll(); });
  format.addEventListener("change", () => render(true));
  pause.addEventListener("click", () => { paused = !paused; sync(); render(!paused); poll(); });
  setInterval(poll, 1000);
  return {
    available: HTTP,
    update(newRuns) { runs = newRuns; sync(); },
    open(id, problem = "") {
      runId = id; fixedRun = true; problemId = problem; paused = false;
      panel.open = true;
      sync(); poll();
      panel.scrollIntoView({ block: "start" });
    },
  };
}
