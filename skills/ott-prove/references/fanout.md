# Parallel proving rounds with pi-subagents

Use this playbook only when the operator opts into subagents for the proving task. The parent owns the proof, notes, and the pinned judge verdict. The purpose of a wave is to get independent, reproducible evidence quickly, not to ask four copies of the same model to solve the same theorem.

## Dispatch

1. Read `ott-prove` and `pi-subagents`, the current problem notes, and the relevant Lean statements. If the loader is visible, call `subagents_enable({})` first. Launch one async `parallel` workflow per independent wave, with **at most four active children total** for this task. Use fewer if there aren't four independent tests. Do not fork parent history or permit nested delegation. Save the run ID and assignments so a `/task` callback doesn't start a duplicate wave.
2. Pass `model: "openrouter/deepseek/deepseek-v4.1-flash-1017"` on **every** child launch. `openrouter` is the Pi provider; `deepseek/deepseek-v4.1-flash-1017` is its catalogue ID. Do not inherit the parent's model or fall back to another model. Example tool shape (replace the placeholders):

   ```js
   subagent({ workflow: "parallel", async: true, options: { context: "fresh" },
     args: { tasks: [
       { agent: "ott-literature", label: "Check source results", cwd: repo, model, task: literatureBrief },
       { agent: "delegate", label: "Search for witnesses", cwd: searchDir, model, task: searchBrief },
       { agent: "delegate", label: "Falsify invariant", cwd: invariantDir, model, task: invariantBrief },
       { agent: "delegate", label: "Compile Lean lemma", cwd: leanDir, model, task: leanBrief }
     ] }
   })
   ```

3. Supply the absolute project root and cwd, target paths, read-only inputs, assigned hypothesis/test, stop condition, and expected evidence in each brief. Create a distinct directory in the session scratchpad for each writing child. They may write only there; no Git worktrees needed. The parent alone writes durable notes or submissions and runs `judge.sh` on live workspaces. Never change `Challenge.lean`, `config.json`, `Support/`, or the judge. For Lean probes, have the child copy the needed workspace files into scratch (dereference the `Support/` symlinks) and use `bash <repo>/targets/lean.sh <scratch-workspace> [FILE]`. Even a local compile can write `.olean` files, so children must not compile in live workspaces.
4. Give each lane a first deliverable and a finite stopping point (e.g. one lemma, a fixed size/state/time budget, or three focused literature queries). A short `contact_supervisor` progress update is worthwhile for a significant witness, counterexample, or blocker; no routine updates. While they run, verify primary citations or work on a non-overlapping proof step. Yield when only children remain; use Pi's completion notices, not polling. If a lane fails to launch, record the error and follow `pi-subagents` recovery rules rather than switching model or runner.

## First wave for `bomega`

| Lane | Assignment | Evidence to return |
|---|---|---|
| Literature (`ott-literature`) | Look up Statman (1993), McCune–Wos (1991), TLCA #4, and later work on weak convertibility. Identify the key step of a *reducing* nonexistence proof and whether any source actually extends it to convertibility. | Exact source/locator and claim, proof step if available, and what is only inferred or still unverified. |
| Witness search | Enumerate closed `Y` over `B` and `ω`. For `t = Y ⬝ var 0`, search bounded reductions from `t` and `var 0 ⬝ t` for an intersection. Sanity-check the engine with the known open-term fixed point `ω (B x ω)`. | Script, bounds and counts, and exact replay paths for any join. A truncated search or an empty intersection within bounds is not a nonexistence result. |
| Invariant falsification | Pick one concrete obstruction to `Red t (var 0 ⬝ t)` or to a common reduct of `t` and `var 0 ⬝ t`. State its domain precisely and try to break its preservation under both root rules and contexts on small terms. | Smallest counterexample and its reduction trace, or the precise invariant still standing and the first unproved case. State whether it addresses `Red` or `Conv`. |
| Lean calibration | Formalize one independent building block in scratch: a reduct of `var 0 ⬝ t` must be `var 0 ⬝ t'` with `Red t t'`, and conversely. Do not try to finish the calibration theorem in this lane. | Source file and exact compile command/outcome, or the smallest blocking Lean goal. No `sorry` counted as evidence. |

## Integrate before repeating

- Demand a minimal handoff: claim, support (citation locator, replay command/bounds, or compiled lemma), artifact path, caveat, and the next discriminating test. Independently replay decisive results. A join witnesses convertibility without any confluence theorem; ruling out joins only addresses convertibility once confluence is proved. The calibration theorem alone does not rule out a convertible fixed-point combinator.
- Record only useful evidence in `targets/<family>/<id>/notes/research.md`. Promote reusable scripts to that workspace's `notes/experiments/` and verified lemmas to its `Submission/` directory. Summarize the accepted proof in the workspace's `README.md`. Integrate and judge a viable proof before commissioning more speculative work.
- Use the next wave for the strongest unresolved questions, not automatic reruns. If a child has useful context, resume it on a narrower follow-up; use a fresh child to try to refute a promising claim independently. Do not launch a replacement before its slot is free. If nothing warrants delegation, proceed as the parent.
