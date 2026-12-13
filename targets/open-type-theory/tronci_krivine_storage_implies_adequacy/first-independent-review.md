# Adversarial review: Krivine storage implies adequacy

2026-12-13 UTC · `targets/open-type-theory/tronci_krivine_storage_implies_adequacy/` · **PASS with minor corrections.**

I found no defect invalidating the theorem as stated, or mismatch with the cited pure λ-calculus definitions. I reviewed the README, the root proof, all 31 helper sources, both trusted support modules, the relevant sections of the two cited papers, and the judge wrapper. I did not modify the submitted proof, trusted inputs or judge. All experiments ran on scratch copies or read-only inputs. This is not a priority search or an audit of the kernel implementations.

## Findings

1. **README.md:48–50 — two passes describe the plan, not the number of calls.** A trial can hit a gate before the second call starts. In `Submission/KTrial.lean:78–80`, the first `Hit` branch returns before `Safe.erase`. Line 91 also allows a hit during the second pass. Moreover `MeterReplay.lean:35–57,65–94` may evaluate a trial again with a different gate. A concrete Lean check is in [Zero.lean](notes/adversarial-proofs/Zero.lean). Write `F` for a loader for `Krivine.churchStore` and `g` for any gate. At width 0, `look 0 g a b u =β a b g`. Thus the outer two instrumented pushes replace both the padding flag and the continuation that would start pass B. The expression `trial F 0 (church 0) g` equals `g g g` modulo β, without using that continuation. This is a valid Krivine operator on an actual numeral system, not an artificial invalid trial. I checked these β-equations, not a cost semantics. Suggested wording: *Each width trial starts an instrumented call. If it reaches the first continuation without demanding a gate, that continuation passes the actual instrumented payload to a second call. Either pass can hit a gate; search can replay the trial.* The stuck-marker argument concerns the reference run on `u`, not a claim that arbitrary runtime hole values are stuck.

   The reason for the `p+1` bound is also worth one sentence: `u` is not literally the unpainted first input. `KTrial.boundA` uses `StdRed.of_conv` and `Paint.lean:141` to match every step of the first painted run by zero or more steps of the second run. At a matched state only the outermost unconsumed tag on the left spine adds an application (`Meter.painted_height`).

2. **Linked `../notes/tronci_krivine.md:75` — the source hash depends on the calling shell's locale.** `LC_ALL=C sha256sum Submission.lean Submission/*.lean | sha256sum` assigns the locale to the command, not to the shell expanding the glob. I reproduced `5b1149de49189defbfa56fc068b068e18757dc947125ccafed5e991906edd958` with `en_US.UTF-8` collation, and `2f15cafa76731663f0dae4d846f245fa2667b23d5a364997289dcff8a3b4dc15` with C collation on the **same** files. `Meter.lean` and `MeterCode.lean` switch places. Use `(export LC_ALL=C; sha256sum Submission.lean Submission/*.lean | sha256sum)` in the workspace and record the latter digest. The README's trusted-input pin is correct and separate.

3. **Delivery check.** The root `Submission.lean` is modified, but all 31 workspace helpers and the nine new canonical `K*.lean` sources are untracked, as are the README and linked new notes/script. A patch made only from `git diff` would fail at `import Submission.KReader`. The full working tree passed `shared/Proofs/sync.sh --check`.

**Status, later on 2026-12-13 UTC.** Added by the second reviewer at the maintainer's request. The findings above are unchanged.

- Finding 1 is fixed. The README's width-search paragraph now follows the suggested wording, and the stack-bound sentence cites `boundA`. The reference `README.md:48–50` is to the earlier text (SHA-256 `3fa84791…`).
- Finding 2 is fixed. The proof notes give the subshell command and the C-collation digest `2f15cafa…`.
- Finding 3 is still open. This review, the second review and `notes/adversarial-proofs/` are untracked as well.
- Rechecked on the current tree with the same results: the pin, the clean-copy judge and its report hash, `check.sh`, `check.sh --judge`, `sync.sh --check`, the six numbers from the Python experiment, and the line references in this file.

## What I tried to break

- **Statement and nonvacuity.** [Nour 1997 §§2.1, 3.1](https://arxiv.org/html/0905.0574#S3.SS1) states the closed-representative version and notes the Krivine variant. [On Storage Operators §§3–4](https://arxiv.org/html/0905.1099#S3) gives the open-template definition, including the substitution of an arbitrary continuation for `f`. `TronciKrivine.lean:45–48` fixes `τ` before the presentation and requires `τ =β d n` before substitution. The test requires an actual head-reduction endpoint, not just conversion. `Tronci.lean:143–156` requires distinct closed β-normal numerals and a single closed predecessor on all positive inputs. The Church system jointly satisfies the hypotheses, including with an operator which is not proper. This is not a claim about System F.
- **Freshness and residual syntax.** `isKrivineStorageOperator_iff` first takes an actually fresh observer; only then is it specialized to index zero. No assumption that the template avoids index zero is needed. `Runs.steps_of_head` rules out crossing a leading λ on a run to `f x`. The synchronized `Twin.steps` and head determinism force two actual instances of the same template. At a tag matched by a template application, a bound variable cannot account for either the differing left shapes or the free marker on the right. `Mask.inst` keeps every replaced variable free as a binder disappears; `Mask.step` only needs to follow reductions of the template, not of the unrestricted replacements. `Strip.unique` connects this projected payload to both later simulations.
- **Metering.** The proof never assumes that the second output is the first output, or that the runtime can strip markers. `Safe.gate` retains the prior derivation, and `Safe.erase` preserves the runtime function of the port. A dead port has proof-side head `var 1`, impossible on a trace to `var 0`. `KTrial.passes` uses the intact padding cell to certify success only after the second simulation finishes without an earlier gate demand. `MeterPad.Hit` quantifies the count `k` **before** `g`, not after. Hence replay may change all argument contents without changing how many arguments to ignore. If `w ≤ p ≤ b`, then `k ≤ p+w+2 ≤ 2b+2`; `w = p+1` rules out a hit. The program does not need `p` as an input.
- **Divergent holes and binders.** `KPartial.Part.hole` permits any β-class only outside the current binder depth. `Part.beta` preserves this invariant. `KLazy.normalize_aux` uses the closedness of the target at depth `n` to exclude a hole exactly when the result needs a variable. The application case excludes an abstraction on the left by normality, not an unsafe total comparison of partial codes. I separately checked a case with arbitrary garbage under a binder ([Strengthen.lean](notes/adversarial-proofs/Strengthen.lean), `discarded`).
- **Uniformity.** `KReader.reader` obtains one `Q : V` before quantifying over numerals and templates. Its input is the numeral, not syntax or an index. `O` is compiled from its syntax; there is no claim of a black-box transformer on arbitrary `O`. `V` is exactly syntax modulo β (`Algebra.veq`), not extensional equality. `close₂` closes a representative by substitution on equations with closed inputs and results. `Equality.search` closes one search term and applies it to `d 0` before quantifying over `n`. The root's declaration dependency closure does not use `IsStorageOperator`, the proper reader, `Meter.two`, or `IsNumeralSystem.zeroTest`.

## Independent checks

- **Official challenge:** the README pin `957958d493a5df6be42adb65e018eb2065c1864959d66b929509e768f2d84dd3` matched. A scratch copy with only the Lean sources and config passed statement and axiom checks, Lean default and NanoDa. Its report matches the supplied one byte-for-byte (SHA-256 `78669963e01a0ddc0ef04e2958915527fdbef12b7b779d73b5ffde239e45c411`). The original support files, challenge, config and judge matched the repository version. The wrapper exports inside Docker before invoking the comparator; skipped comparator build/export stages are expected.
- **Negative controls:** the incomplete starter and an injected `sorry` in `KTwin.project` were both rejected at `check_axioms` for `sorryAx`. A proof of `True` under the target name was rejected at `compare_statements`. The negative-control logs were temporary.
- **Independent axiom/dependency audit:** [Audit.lean](notes/adversarial-proofs/Audit.lean) examined 1,492 imported local declarations (root, 31 helpers and two support modules). Only `propext`, `Classical.choice` and `Quot.sound` occurred. None of the three generated unsafe `ctorIdx._impl` declarations is in the root's dependency closure. `Submission.Reader` and `Submission.MeterSim` are imported but have no declarations in that closure.
- **Separate scratch challenge accepted by both kernels** ([Strengthen.lean](notes/adversarial-proofs/Strengthen.lean)): `joint` checks nonvacuity with a non-proper operator. `stronger` obtains one closed quoter and closed discriminator per closed operator for all injective closed normal families it stores, without successor or zero test. It uses the repository's `Support.TronciQuote` and `Submission.Recode` to turn the internal binary words into the prescribed closed normal tree code. `noZeroTestNeeded` obtains both a zero test and predecessor given just successor in addition to storage on such a family. These extra statements are not claims about the coverage of the official judge report.
- **Closed-only challenge to the source interpretation:** [Closed.lean](notes/adversarial-proofs/Closed.lean), `ClosedOnly.equivalent`, proves that for a family of closed data, quantification over only closed presentations gives the same predicate for the same operator. It does not import the reader. Reserve index 0 for the observer, then close the data slots first by Ω and separately by distinct closed λ-prefixes. The Ω run forces the open trace to reach the observer: exposing any data slot would loop. Determinism identifies both closed outputs as substitutions into the same open payload. A merge operation decodes the variables where λ-prefix and application shapes differ, commutes with simultaneous substitution under binders, and hence recovers an instance of the **same** template, even with repeated variables. This addresses the possibility that using open painted terms accidentally strengthened the hypothesis.
- Reran the linked Python experiment: `44772 4308 58 29 0 350`, matching the notes. Cutoffs are not proof evidence.

## Reproduction from the repository root

The [review proofs and audit](notes/adversarial-proofs/) are separate from the submitted proof. The first command checks all four Lean files locally. The second uses the [review challenge](notes/adversarial-proofs/robust/Challenge.lean.in) to check `joint`, `stronger`, `noZeroTestNeeded` and `ClosedOnly.equivalent` with both kernels. Each run builds a temporary workspace from the current sources, including the shared `TronciQuote` and `Recode` modules.

```sh
review=targets/open-type-theory/tronci_krivine_storage_implies_adequacy/notes/adversarial-proofs
bash "$review/check.sh"
bash "$review/check.sh" --judge
```

The following commands reproduce the official check on a clean copy without replacing the workspace’s `.judge/` logs.

```sh
(
  set -eu
  ws=targets/open-type-theory/tronci_krivine_storage_implies_adequacy
  scratch=$(mktemp -d)
  trap 'rm -rf -- "$scratch"' EXIT
  out=$scratch/${ws##*/}
  mkdir -p "$out/Support" "$out/Submission"
  cp "$ws/Challenge.lean" "$ws/config.json" "$ws/Submission.lean" "$out/"
  cp -L "$ws"/Support/*.lean "$out/Support/"
  cp "$ws"/Submission/*.lean "$out/Submission/"
  (cd "$out"; export LC_ALL=C; sha256sum Submission.lean Submission/*.lean | sha256sum)
  bash targets/judge.sh --expect 957958d493a5df6be42adb65e018eb2065c1864959d66b929509e768f2d84dd3 "$out"
  bash targets/open-type-theory/shared/Proofs/sync.sh --check
)
```
