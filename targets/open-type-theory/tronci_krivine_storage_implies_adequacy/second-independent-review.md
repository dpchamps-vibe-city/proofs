# Second independent review: Krivine storage implies adequacy

**Date:** 2026-12-13 UTC  
**Target:** `tronci_krivine_storage_implies_adequacy`  
**Reviewer:** Claude (Fable 5.2), in a session separate from the proving agent and from the first reviewer. I contributed nothing to the statement or to the proof.  
**Stance:** adversarial. Each check below is an attempt to break the claim.  
**Verdict: PASS, with caveats on how the claim is scoped.**  
**Sibling record:** [first independent review](first-independent-review.md). I read it only after finishing my own checks. [§5](#5-relation-to-the-first-review) says where the two agree and differ.  
**Updated:** later on 2026-12-13 UTC. The first reviewer's Lean proofs were added under [notes/adversarial-proofs](notes/adversarial-proofs/), and at the maintainer's request I corrected the README and one line of the proof notes. [§8](#8-status-after-the-corrections) gives the status of each finding. README line numbers in §§1–5 refer to the README as first reviewed (SHA-256 `3fa84791…`).

I could not break the proof. It is kernel-checked from clean sources against the pinned definitions, the definitions match Nour's text, and the README as first reviewed described the code accurately apart from one sentence. The findings below are about the scope of the claim, loose ends in the tree, and presentation. None is a defect in the proof.

```lean
theorem tronci_krivine_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasKrivineStorageOperator d → IsAdequate d
```

## Materials reviewed

- [README](README.md), [Challenge](Challenge.lean), [root proof](Submission.lean) and the supplied `.judge/report.json`.
- [Trusted definitions](../shared/Support/Tronci.lean) and [their Krivine extension](../shared/Support/TronciKrivine.lean), in full.
- The 31 [helper modules](Submission/). I read these in full: the nine `K*` modules, `Basic`, `Standard`, `Algebra`, `Stacks`, `Quote`, `Paint`, `Runs`, `Window`, `Adapt`, `Expose`, `Bounded`, `Observed`, `Meter`, `MeterTrial`, `MeterReplay`, `Reader` and `Equality`. I did not read `Dynamic`, `MeterCode`, `MeterPad`, `MeterSim` or `Tree` line by line; the kernel covers those.
- [Proof notes](../notes/tronci_krivine.md), the [judge wrapper](../../judge.sh), [`lean.sh`](../../lean.sh) and [`sync.sh`](../shared/Proofs/sync.sh).
- [Nour 1997](https://arxiv.org/html/0905.0574#S3.SS1) §§2.1 and 3.1 and [*On Storage Operators*](https://arxiv.org/html/0905.1099#S3) §§3–5, through a page fetch that returned those sections verbatim.
- Added in the update: the first reviewer's [`Closed.lean`](notes/adversarial-proofs/Closed.lean), [`Strengthen.lean`](notes/adversarial-proofs/Strengthen.lean), [`Zero.lean`](notes/adversarial-proofs/Zero.lean), [`check.sh`](notes/adversarial-proofs/check.sh) and [review challenge](notes/adversarial-proofs/robust/Challenge.lean.in), in full. I ran `Audit.lean` through `check.sh` but read only its first 30 lines.
- Added in the update: [Nour 1996](https://arxiv.org/pdf/0905.0551), all five pages of the PDF, and the reference list of Nour 1997 on its [Numdam record](https://www.numdam.org/item/ITA_1997__31_6_539_0/).

State reviewed: `HEAD` is `49150cc` with the uncommitted files listed in [finding 5](#5-low--nothing-of-the-solution-is-committed). The trusted-input digest is `957958d493a5df6be42adb65e018eb2065c1864959d66b929509e768f2d84dd3`. The source hash is `2f15cafa76731663f0dae4d846f245fa2667b23d5a364997289dcff8a3b4dc15` with C collation (see [§5](#5-relation-to-the-first-review)).

## 1. Findings

### 1. Medium — The README headline is stronger than the notes behind it

[README line 3](README.md) says the proof "establishes Tronci's conjecture in the pure untyped λ-calculus". The [notes, line 64](../notes/tronci_krivine.md#definition-issues), say "No independent review of priority or of the informal source interpretation is claimed", and the README drops that sentence.

What the theorem establishes is the statement in Nour 1997 §3.1 under the open-template definition from *On Storage Operators* ("Definition (final)", extended to sets of closed normal terms in §4). Nour gives no citation for Tronci's own wording: the introduction and §3.1 name Tronci without a reference, and the paper's reference list of seven entries has none by Tronci. The same pipeline wrote the definitions and the proof. My comparison with the two papers ([§3](#3-the-statement-against-the-sources)) and one web search support the reading, but they are not an expert review.

Suggested fix: carry the caveat into the README and name the source of the statement in the headline.

### 2. Medium — The proof needs open presentations, and the README does not say so

[README line 20](README.md) says "The presentation `θ` may be open". The proof depends on it. The marker in both painted inputs is a free variable ([`tag`](Submission/Paint.lean#L8), [`alt`](Submission/KTwin.lean#L9)), and the second storage run is on an open term ([`KReader.lean` line 20](Submission/KReader.lean#L20)).

Nour puts no closedness condition on `θₙ`, while he does require a closed operator and, in the proper definition, a closed `τₙ`. So the Lean reading is the literal one. A reader who takes `θₙ` to be closed gets no result from the files in this tree.

The first review's `ClosedOnly.equivalent` settles this. For a family of closed terms, it proves that quantifying over closed presentations only gives the same predicate for the same operator. When I wrote this finding the file was not in the repository. It is now at [notes/adversarial-proofs/Closed.lean](notes/adversarial-proofs/Closed.lean); I read it, and the judge accepts it ([§2](#2-independent-verification)). The README now points to it.

### 3. Low — Existence only

[README line 32](README.md) says `KRead.reader` "constructs a single λ-program `Q`". In Lean, `Q` is a β-class in `V`. Representatives come from `Classical.choose` ([`raw`](Submission/Algebra.lean#L23)), and [`close₂`](Submission/Algebra.lean#L38) closes one by substituting `I` for its free variables. No explicit predecessor term is produced. This is enough for `IsAdequate`, which asks only for existence.

### 4. Low — About 8% of the helper declarations are unused by this theorem

Of 457 named declarations in the root and the 31 helpers, 41 are outside the theorem's kernel-level dependency cone. Five of those are notations or `rfl` lemmas used through `simp` (`eval0`, `sapp`, `Tree.lam_eq`), which leave no trace in proof terms. The other 36 are unused.

- `Reader.lean` and `MeterSim.lean` contribute nothing to the theorem.
- The unused declarations are mostly the proper-storage path: `Meter.reader`, `equalityFor`, `Meter.two`, `Meter.call`, `Meter.simulation`, `Window.simulation`, `extract_scoped`, `initial_run`, `bound_first`, `Alive`, `Result`, `pushing`, `modify`, `quote_eq`, `prog_quote`, `Live.quote`, plus ten lemmas in `Tree.lean`.
- `IsStorageOperator` is not in the cone, so the proof does not pass through the proper-storage hypothesis.
- The header of [`Equality.lean`](Submission/Equality.lean#L6) refers to `Discriminator.lean` and `Predecessor.lean`, which are not in this workspace.

`KReader` imports `Equality` only for `search`. Moving `search` to its own module would drop `Reader` and `MeterSim` from this workspace.

### 5. Low — Nothing of the solution is committed

Untracked: the README, `Submission/`, the nine canonical `K*.lean` sources under `shared/Proofs/Tronci/Submission/`, the notes and the experiment script, and now also both reviews and `notes/adversarial-proofs/`. Modified: `Submission.lean` and `sync.sh`. The trusted inputs are committed and unchanged from `HEAD`. The accepted result exists only in a working tree, so the README's verification section does not yet name a state that someone else can check out.

### 6. Low — The calibration target is still `sorry`

[`tronci_krivine_of_proper`](../tronci_krivine_of_proper/Challenge.lean) has a failing judge report and an unsolved `Submission.lean`. Its statement is exactly the trusted lemma [`IsStorageOperator.krivine`](../shared/Support/TronciKrivine.lean#L60), so it is a one-line proof. The equivalence sentence at [README line 58](README.md) holds through that lemma, not through the workspace. This was true when reviewed; the workspace has since been filled in and accepted ([§8](#8-status-after-the-corrections)).

### 7. Nits

- [README line 62](README.md): "accepted the challenge" should read "accepted the submission".
- The pinned toolchain is a release candidate, `leanprover/lean4:v4.37.0-rc1`.

## 2. Independent verification

All runs used a scratch copy holding only the `.lean` files and `config.json`, with the `Support` symlinks resolved and no build products. Nothing in the repository was changed during the review. The later document corrections are listed in [§8](#8-status-after-the-corrections).

| Check | Result |
|---|---|
| Trusted-input digest | `judge.sh --pin` gives `957958d4…`, as in the README |
| Clean re-judge with `--expect` | ACCEPTED: statement comparison, axiom check, Lean default and NanoDa |
| `#print axioms` on the theorem, `reader` and `discriminator` | `propext`, `Classical.choice`, `Quot.sound` only |
| `#check` on the theorem | Prints the challenge statement with the trusted `Term`, `IsNumeralSystem`, `HasKrivineStorageOperator`, `IsAdequate` |
| Negative control: `axiom cheat : False` | REJECTED at `check_axioms` |
| Negative control: a second `IsAdequate := True` in `Tronci.Machine` | REJECTED at `compare_statements` |
| Negative control: the `sorry` starter (`judge.sh --check`) | Rejected at `check_axioms` |
| Opposite target `tronci_krivine_counterexample` | Still `sorry`; no contradiction is accepted |
| Source scan | No `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `set_option`, macro or elaborator; no helper redeclares a trusted name |
| `sync.sh --check` | Passes: the workspace copies equal the canonical sources |
| README links and line anchors | All resolve to the named declarations |
| Trusted inputs against `HEAD` | Unchanged |
| Update: `notes/adversarial-proofs/check.sh` | `Audit`, `Zero`, `Closed` and `Strengthen` compile; every `#print axioms` shows the three permitted axioms only |
| Update: `check.sh --judge` | ACCEPTED: `joint`, `stronger`, `noZeroTestNeeded` and `ClosedOnly.equivalent`, against the first review's own challenge file. These are not pinned targets |
| Update: fresh `report.json` from a clean copy | Byte-for-byte equal to the supplied one, SHA-256 `78669963e01a0ddc0ef04e2958915527fdbef12b7b779d73b5ffde239e45c411` |
| Update: the Python experiment in the notes | Prints `44772 4308 58 29 0 350`, as the notes record. I did not audit the script |

The first twelve rows were run during the review. I repeated the digest, the clean re-judge, the axiom print, `sync.sh --check` and the sibling-target status for the update, with the same results.

The dependency cone in [finding 4](#4-low--about-8-of-the-helper-declarations-are-unused-by-this-theorem) is the transitive closure of `ConstantInfo.getUsedConstantsAsSet` from the theorem. The count covers named declarations in `Submission` modules and skips constructors and auto-generated names. The audit script was a temporary artifact.

## 3. The statement against the sources

The Lean definitions match the text.

- **Numeral system, successor, zero test, adequacy.** [`Tronci.lean` lines 135–156](../shared/Support/Tronci.lean#L135) transcribe Nour 1997 §3.1: "une suite de λ-termes normaux clos distincts", closed `S_d` and `Z_d` with `≃β` equations, and a closed `P_d` with `(P_d dₙ₊₁) ≃β dₙ`.
- **Krivine storage.** [`IsKrivineStorageOperator`](../shared/Support/TronciKrivine.lean#L45) follows "Definition (final)": for every `n` there is `τₙ ≃β n̲` such that for every `θₙ ≃β n̲` there is a substitution `σ` with `(T)θₙ f ≻ (f)σ(τₙ)`, `f` new. The paper confirms that the conversion is before substitution. §4 extends the definition to any set of closed normal terms.
- **Reduction and conversion.** `≻` is head reduction and `≃β` has no η, as in §2.1. A run from an application to `f τ` never enters a leading λ, so head and weak-head reduction agree on these runs.

Where the Lean differs from the text, it weakens the hypothesis, which strengthens the theorem.

- `σ` is unrestricted and may mention `f`. Nour 1997 says the replacements depend only on `θₙ`.
- `f` need only work when it is fresh for `τ` as well as for `θ`.

The specialisation of the observer to index 0 in [`Submission.lean`](Submission.lean) goes through [`isKrivineStorageOperator_iff`](../shared/Support/TronciKrivine.lean#L97), which is a proved lemma in the trusted file, not an assumption.

**Is the hypothesis doing work?** Only if some numeral system has no predecessor. Nour's 1996 note *An example of a non adequate numeral system* states exactly that as its theorem, under the same definitions: distinct closed normal terms, a closed successor and zero test, a closed predecessor, β-conversion. I read the note in full. Two cautions:

- The result is not machine-checked here. No file in this repository proves `¬ IsAdequate` for any system.
- The successor printed in the note's §3, `λn.⟨F, λx.n⟩`, does not send `dₙ` to `dₙ₊₁` on the note's own numerals. I normalised both sides for `n < 8`. `λn.⟨F, λx.(n F)⟩` does, for the indexing of the English section. The French summary indexes the numerals differently.

The abstract of Nour's *A conjecture on numeral systems* also says that successor, predecessor and zero test are independent. I read only that abstract.

The proof does not use the zero test at all: only `normal`, `closed`, `distinct` and `successor` of `IsNumeralSystem` appear. The first review's `noZeroTestNeeded` goes further and derives a zero test from the other hypotheses.

**Prior work.** One web search found no resolution of the pure case. Nour's abstract still says the conjecture "remains open in pure λ-calculus", and his negative answer is for typed systems only. This is not a literature review.

## 4. The README against the code

| README step | Lemma cited | Matches |
|---|---|---|
| One program `Q` from `O`, taking the numeral itself | [`KRead.reader`](Submission/KReader.lean#L10) | Yes; see [finding 3](#3-low--existence-only) on "constructs" |
| Two paintings, `(λz.a) m` and `(I (λz.a)) m` | [`tag`](Submission/Paint.lean#L8), [`alt`](Submission/KTwin.lean#L9), [`project`](Submission/KTwin.lean#L178) | Yes |
| Surviving wrappers and `f` become a hole; only free variables or pairs of free variables in the template change | [`Twin.mask`](Submission/KTwin.lean#L126), `Strip` | Yes |
| The stripped term still converts to `t` | [`Mask.preserves`](Submission/KMask.lean#L93) | Yes |
| A second run on the open `u`; the marked run peaks at most one higher | [`KReader.lean` line 20](Submission/KReader.lean#L20), `KTrial.boundA` | Yes |
| The trial "runs instrumented storage twice" | [`passes`](Submission/KTrial.lean#L64) | Loose: lines 78–79 and 92 return at a gate hit before or during the second call. See [§5](#5-relation-to-the-first-review). Reworded in the update |
| Only proof-side syntax is erased | [`Safe.erase`](Submission/KPorts.lean#L26) | Yes: `j.a = i.a` |
| A hole at the head cannot reach `f` | `Safe.dead` case of [`measure`](Submission/KSim.lean) | Yes |
| Partial tree for `u`, any value at a hole | [`extract_part`](Submission/KExtract.lean#L106), `Part.hole` | Yes |
| Lazy normalisation gives the exact code of `t` | [`normalize_aux`](Submission/KLazy.lean#L66), [`Part.beta`](Submission/KPartial.lean#L81) | Yes |
| Equality test, then search from `d₀`; no zero test | [`discriminator`](Submission/KReader.lean#L29), [`search`](Submission/Equality.lean#L43) | Yes |
| The Church operator can deliver `(λz.d₀) (θ f)` at zero | [`churchStore_run`](../shared/Support/TronciKrivine.lean#L277) | Yes |

## 5. Relation to the first review

The two reviews reach the same verdict independently and overlap on the core checks: the digest, the clean re-judge, the axioms, rejection of cheats, `Reader` and `MeterSim` lying outside the dependency closure, and the uncommitted delivery. The negative controls differ. The first review injected a `sorry` into `KTwin.project` and submitted a proof of `True` under the target name; I smuggled an axiom and shadowed `IsAdequate`.

- **Its finding 1, "two passes describe the plan, not the number of calls".** I had read [README line 50](README.md) as accurate. On rereading [`KTrial.lean` lines 78–79 and 92](Submission/KTrial.lean#L78), a trial can return at a gate hit before the second call starts or during it. I agree with the finding. Its `trial F 0 (church 0) g` computation is `firstHit` in [`Zero.lean`](notes/adversarial-proofs/Zero.lean), which compiles with the three permitted axioms.
- **Its finding 2, the locale-dependent source hash.** Confirmed. In my shell (`en_US.UTF-8`) the command in the notes gives `5b1149de49189defbfa56fc068b068e18757dc947125ccafed5e991906edd958`. With `export LC_ALL=C` before the glob expands it gives `2f15cafa76731663f0dae4d846f245fa2667b23d5a364997289dcff8a3b4dc15`.
- **Its closed-presentation and strengthened results.** Not checked during the review, because the Lean files were not in the repository. Checked in the update: I read the four statements and the proofs in `Closed.lean` and `Strengthen.lean`, and `check.sh --judge` returns `ACCEPTED`. See [finding 2](#2-medium--the-proof-needs-open-presentations-and-the-readme-does-not-say-so).
- **Findings here that are not in the first review:** the scope of the headline (1), existence only (3), the count of unused declarations (4), the unsolved calibration target (6) and the nits (7).

## 6. Not checked

- The Lean kernel, NanoDa, the exporter and the comparator themselves, and the Docker image.
- `Dynamic`, `MeterCode`, `MeterPad`, `MeterSim` and `Tree` line by line.
- The Theorem 8 workspace, [`tronci_adequacy_implies_storage`](../tronci_adequacy_implies_storage/README.md), beyond confirming that its judge report says accepted.
- Priority and novelty, beyond one web search.
- Tronci's original statement of the conjecture, which I did not locate. Nour's reference list has no entry by Tronci.
- Nour's 1996 proof that his system has no predecessor. I read it; nothing here formalises it.
- The Python experiment in the notes, beyond rerunning it.

## 7. Reproduction

From the repository root. This judges a clean copy and leaves the workspace's `.judge/` logs alone.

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
  bash targets/judge.sh --expect 957958d493a5df6be42adb65e018eb2065c1864959d66b929509e768f2d84dd3 "$out"
  bash targets/judge.sh --check "$out"
  printf 'import Submission\n#print axioms tronci_krivine_storage_implies_adequacy\n' > "$out/Audit.lean"
  bash targets/lean.sh "$out" Audit.lean
)
```

The two negative controls replace `Submission.lean` in a copy that has no `Submission/` directory. Each is rejected.

```lean
-- Rejected at check_axioms.
import Support.TronciKrivine
open Tronci
axiom cheat : False
theorem tronci_krivine_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasKrivineStorageOperator d → IsAdequate d :=
  cheat.elim
```

```lean
-- Rejected at compare_statements.
import Support.TronciKrivine
namespace Tronci.Machine
def IsAdequate (_d : Nat → Tronci.Term) : Prop := True
end Tronci.Machine
open Tronci
theorem tronci_krivine_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasKrivineStorageOperator d → Machine.IsAdequate d :=
  fun _ _ _ => trivial
```

The first review's `check.sh` replays the additional proofs. From the repository root, `bash targets/open-type-theory/tronci_krivine_storage_implies_adequacy/notes/adversarial-proofs/check.sh` compiles them, and the same command with `--judge` judges the four extra statements.

## 8. Status after the corrections

Checked against the working tree later on 2026-12-13 UTC. `HEAD` is still `49150cc`, the trusted-input digest is unchanged, and the proof sources are unchanged (same source hash).

| Finding | Status | What changed |
|---|---|---|
| 1. Headline stronger than the notes | Fixed in the README | The headline says "as Nour states it (1997, §3.1)". A scope note says that Tronci's own wording was not located and that no expert review of the interpretation or of priority is claimed |
| 2. Open presentations | Fixed in the README | It says the proof applies storage to open presentations and links `ClosedOnly.equivalent` |
| 3. Existence only | Fixed in the README | "Constructs" became "shows that there is", with a sentence that no explicit predecessor term is written out |
| 4. Unused declarations | Open | No source change. The first review's `Audit.lean` reports the same two unused modules |
| 5. Nothing committed | Open | Both reviews and `notes/adversarial-proofs/` are untracked as well |
| 6. Calibration target still `sorry` | Fixed | I filled in `tronci_krivine_of_proper` with a two-line proof that cites the trusted lemma `IsStorageOperator.krivine`. The pinned judge accepted it (digest `fc1f36c1dd39121ed5c45e84af02cc5cbd801978845c660bca984ec83b749ee4`). The README's equivalence sentence also links that lemma directly |
| 7. Nits | First one fixed | The README says "accepted the submission against the challenge". The toolchain is unchanged |
| First review, 1. Two passes | Fixed in the README | The width-search paragraph follows the first review's suggested wording. The stack-bound sentence now cites `boundA` and says that only a wrapper still at the head adds an argument (`painted_height`) |
| First review, 2. Locale-dependent hash | Fixed in the proof notes | [Line 75](../notes/tronci_krivine.md#verification) gives the subshell command and the C-collation digest `2f15cafa…` |

I made these edits to the README and to that one line of the proof notes, and I wrote the calibration proof in `tronci_krivine_of_proper/Submission.lean`. I changed no other Lean file, no trusted input and no judge script. The main theorem's proof is untouched. The README also gained a short list of the first review's additional results and links to both reviews.

One paragraph of the original §3 is gone. It was a "consistency probe" that rested on a fact I had recalled and not verified, so it was not evidence.

## Sources

- Karim Nour, [*Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés*](https://arxiv.org/html/0905.0574), RAIRO 31(6) (1997), 539–558. Records: [HAL](https://hal.archives-ouvertes.fr/hal-00381049), [Numdam](https://numdam.org/item/ITA_1997__31_6_539_0/).
- Karim Nour, [*On Storage Operators*](https://arxiv.org/html/0905.1099).
- Karim Nour, [*A conjecture on numeral systems*](https://arxiv.org/pdf/0905.0755).
- Karim Nour, [*An example of a non adequate numeral system*](https://arxiv.org/pdf/0905.0551), C. R. Acad. Sci. Paris 323, Série I (1996), 439–442.
