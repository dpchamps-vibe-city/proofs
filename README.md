# Proof harness

The runner compares two Pi profiles on PutnamBench, LeanEval, and custom Lean benchmark workspaces. They use the root [`lean-toolchain`](lean-toolchain) and the same Mathlib pin.

- **`bash-only`:** just Bash with the benchmark instructions.
- **`theoremsearch`:** the normal Pi system prompt and coding tools (`read`, `edit`, `write`, `grep`, `find`, `ls`, `bash`), plus the project's TheoremSearch MCP. This comparison measures the full tool setup, not just adding one search tool.

## License and citation

This repository, including its Lean proofs, is licensed under the [MIT License](LICENSE), copyright © 2026 Dave Campion. External benchmarks and third-party dependencies remain under their respective licenses. Keep the copyright and permission notices with copies or substantial portions of the licensed material, as MIT requires.

If you use the [Lean formalizations](targets/open-type-theory/) in research or a publication, please cite **Dave Campion**. Include the proof's file path or theorem name and the Git commit you used. See [`CITATION.cff`](CITATION.cff) for citation metadata. This scholarly citation request is not an additional license condition; continue to credit any underlying results to their original authors.

## Run it

Use Linux with a working local Docker daemon, Python 3.11+, Lean via Elan, and a model already configured in Pi. From the project root:

```sh
bash benchmarks/fetch.sh
python3 runner/run.py prepare                  # once; builds the numerical image and fetches Mathlib
pi --list-models                               # choose a provider and exact model ID
export MODEL='provider/exact-model-id'         # replace this
python3 runner/run.py run --model "$MODEL" --profile bash-only --limit 1
```

Use `--problem` with **any problem ID** in either pinned checkout. The picks below are Putnam 1972 B3 (group theory) and LeanEval v1's four-target Annals Duffin–Schaeffer problem:

```sh
python3 runner/run.py run --model "$MODEL" --profile theoremsearch --problem putnam_1972_b3
python3 runner/run.py run --model "$MODEL" --profile theoremsearch --problem annals_duffin_schaeffer_conjecture
```

`--benchmark putnambench` selects the full Lean 4 corpus; `--benchmark lean-eval` selects the frozen v1 set. `--limit N` takes the first N from the selected set. With neither `--benchmark` nor `--problem`, the original [eight-problem dev slice](runner/putnam-dev.json) remains the default. `--benchmark` can also point to a [custom benchmark manifest](benchmarks/README.md#custom-lean-benchmarks). Use the same options on both sides of a profile comparison:

```sh
python3 runner/run.py run --model "$MODEL" --profile bash-only     --seconds 240
python3 runner/run.py run --model "$MODEL" --profile theoremsearch --seconds 240
```

Use `--thinking` to change the common thinking level (default `medium`). Set `--seconds 0` to remove the per-attempt solver time limit. `--bash-seconds` sets the separate per-command Bash limit (default 45); judge timeouts are unchanged. Use `run --check` to elaborate and export the selected problems without calling a model. Every live run also does this preflight before making model calls. CLI help: `python3 runner/run.py run --help`.

The [default prompt](runner/proof-prompt.md) asks both profiles to search for existing lemmas before trying to prove the statement: TheoremSearch when available, otherwise local Mathlib through Bash. Use `--prompt-file path/to/prompt.md` to try different instructions. For a tool-profile comparison, use the same prompt file for both runs. The exact prompt is saved in `run.json`.

## Numerical tools

Both profiles use `proof-harness:numerics-v1` by default, built from [`runner/Dockerfile`](runner/Dockerfile) with a pinned base image and dated Ubuntu package snapshot. If the Lean/Mathlib cache is already prepared, run `python3 runner/run.py prepare --image-only` to build just the image.

- **Floating-point numerics:** Python 3 with NumPy and SciPy, plus OpenBLAS and LAPACK.
- **Symbolic, exact and arbitrary-precision work:** SymPy, mpmath, gmpy2, and python-flint (`import flint`) for exact polynomial arithmetic and Arb ball arithmetic.
- **Native code:** GCC, Clang, g++, gfortran, and development headers for Python, GMP, MPFR, OpenBLAS and LAPACK.

Bash commands are offline and use a fresh non-root container with 2 CPUs and 4 GiB RAM. Keep scripts, binaries, and checkpoints in `/work`, not `/tmp`, to reuse them in later calls. For longer calculations, try `--bash-seconds 180` and allow enough time in the overall `--seconds` budget. Match both budgets for comparisons; the run JSON records them and the resolved Docker image ID. Numerical experiments can guide the proof, but do not substitute for a Lean proof.

## Watch a live attempt

Add `--tail` to see visible model text, tool calls, and short tool results in the same terminal:

```sh
python3 runner/run.py run --model "$MODEL" --profile bash-only --limit 1 --tail
```

Either way, the runner prints a copyable watch command at the start of each attempt. Paste it into a second terminal to follow that attempt without changing the run. `Ctrl-C` in the second terminal stops only the viewer; `Ctrl-C` in the runner interrupts the run. Full events are still saved in `.run-private/`.

## Compare runs in the dashboard

From the project root:

```sh
python3 runner/serve.py
```

Open [http://127.0.0.1:8000/](http://127.0.0.1:8000/) on this machine, or `http://<server-ip-or-hostname>:8000/` remotely. Use **Compare two runs** for a side-by-side comparison, or **All runs by problem** for one row per model on the selected problem. The model view averages tokens and solver time across accepted runs only, across tool profiles, and shows how many runs contributed. Expand the accepted-run count to inspect individual runs.

Click **View transcript** on a run, or open **Run transcripts** to follow the newest active run. **Current problem (auto)** switches logs as the run advances. Choose **Activity** to see live thinking text when the model emits it, alongside visible replies and tool calls, or switch to **Raw JSONL**. You can pause to inspect output or download the full transcript. The viewer fetches appended events about once a second and only while open.

`runner/serve.py` binds to all IPv4 interfaces by default and accepts requests from any origin. Anyone who can reach the port can read the transcripts; there is no authentication. The server does not expose saved proof files or other private files. Use `--port` to change ports or `--bind 127.0.0.1` to make it local-only. The comparison page also works on a static host: publish `index.html`, `dashboard.css`, `dashboard.js`, `transcripts.js`, and the `artifacts/` summaries only.

## What the runner records

- `artifacts/index.json` lists the `artifacts/<run-id>/run.json` files. Each summary is updated atomically as problems finish and includes the resolved configuration, judge status, timing, tool calls, token usage, and Pi's cost estimate in USD when known. These are estimates, not bills.
- `.run-private/<run-id>/` contains raw Pi events, submitted proofs, and diagnostics. Keep it private, especially if serving the results over HTTP.

Pi uses the existing auth and model configuration, not unrelated user-installed extensions or skills. Bash and the full profile's coding tools run in the same non-root Docker workspace without network access. The solver sees only its own workspace, the Lean toolchain and shared library files; TheoremSearch is connected by Pi outside the container. Challenge and submission exports are made in separate containers, and a third, read-only container compares them using Lean and NanoDa; it doesn't elaborate model code. Docker supplies the isolation for this runner, so it doesn't need host bubblewrap.

See [benchmark notes](benchmarks/README.md) and [checker smoke tests](smoke-tests/README.md).
