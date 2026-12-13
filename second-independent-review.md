# Second independent review: Tronci’s conjecture

**Date:** 2026-12-13 UTC  
**Target:** `tronci_storage_implies_adequacy`  
**Verdict: PASS, with documentation issues.**

I found no mathematical or formalization defect that invalidates the proof. A clean build reproduced the supplied judge report byte-for-byte. The submission establishes the implication as stated in [Nour (1997), §3.1, after Theorem 8](https://arxiv.org/html/0905.0574#S3.SS1), for the pure untyped λ-calculus and a single closed stored representative per numeral.

The main issue is an omitted qualification in the informal overflow argument. I reproduced a case that defeats an overly broad reading of that argument. The Lean proof handles the case correctly. I recommend correcting the exposition and obtaining independent mathematical peer review before announcing a resolution of the open problem. This review does not establish publication priority.

## Materials reviewed

- [Challenge](targets/open-type-theory/tronci_storage_implies_adequacy/Challenge.lean) and [submitted theorem](targets/open-type-theory/tronci_storage_implies_adequacy/Submission.lean)
- [All 44 Lean helper modules](targets/open-type-theory/tronci_storage_implies_adequacy/Submission/)
- [Informal proof and research notes](targets/open-type-theory/notes/tronci.md)
- [Supplied judge report](targets/open-type-theory/tronci_storage_implies_adequacy/.judge/report.json) and [judge wrapper](targets/judge.sh)
- [Trusted definitions and sanity lemmas](targets/open-type-theory/shared/Support/Tronci.lean)

## 1. Findings

### Medium — The informal overflow argument needs a qualification

[Notes, line 48](targets/open-type-theory/notes/tronci.md#L48):

> Starting at zero real slots on B, if the first padding cell survives, the real stack can never cross w, and every spine height on B is at most w

An intact first padding cell at an **early gate hit** does not bound the rest of the original trace. The simulation may have stopped before the original computation reaches its peak.

**Suggested replacement:** If the second simulation reaches its final observer without first demanding a gate, and the first padding cell is still intact there, then every spine height on B is at most `w`, so `p ≤ w`.

I reproduced the issue with the following small example for the local two-trace argument. Application associates to the left; `I = λx.x`.

```text
t = λx.x I I I I
H = λa.(λz b c d u f.f u) I
O = λy f.y H t f
```

Both `O (paint t) f` and `O t f` head-reduce to `f t`. The second trace reaches `H I I I I t f`, with peak height `p = 6`. At trial width `w = 3`, the native first input supplies four arguments without instrumentation. After `H` consumes the first, its translated push replaces the real slot carrying `t`, not the first padding cell. The first continuation passes this gate to the second invocation. The gate is reached with seven arguments and the first padding cell intact, despite `6 > 3`.

This example tests the local inference, not the existence of a counterexample numeral system. [MeterTrial.lean:104–112](targets/open-type-theory/tronci_storage_implies_adequacy/Submission/MeterTrial.lean#L104) handles the early-hit branch separately before using the padding flag to conclude `p ≤ w`. **No Lean proof change is needed.**

### Low — Judge coverage differs from helper-directory coverage

The submission transitively imports 34 of the 44 helper modules. The final theorem’s declaration-level dependency closure reaches 27 helper modules, plus the root and trusted support module. Ten historical modules are outside the judged import graph. I separately compiled and audited all 44 helpers. The distinction matters when describing what the supplied report certifies.

### Low — Stale descriptions of the final proof

[Notes, line 126](targets/open-type-theory/notes/tronci.md#L126) says the submission invokes the tree-case proof, and [line 143](targets/open-type-theory/notes/tronci.md#L143) says it uses the head-fresh case. Neither is on the final proof path. [Submission.lean:9–11](targets/open-type-theory/tronci_storage_implies_adequacy/Submission.lean#L9) applies `Machine.Meter.sufficient` directly. Mark the older descriptions as historical. The [catalogue](targets/open-type-theory/CATALOGUE.md#L31) also still lists the conjecture as open.

### Low — The report does not identify the submitted source snapshot

The supplied JSON says `sandboxed: false` and marks build and export stages as skipped. [The wrapper](targets/judge.sh#L182) builds and exports the challenge and submission in separate Docker containers, then runs the comparator on those exports in another container, disabling the comparator’s own sandbox. I reproduced this behavior. It is not evidence of a verification bypass.

The trusted-input pin does not cover the submitted proof. For publication, archive the submission sources and a digest manifest alongside the judge report. Snapshot identifiers are recorded below.

## 2. Independent verification

I rebuilt the submission from source in a scratch workspace without copying existing `.olean` files or judge results. I also tested the judge against the incomplete starter for the same target.

| Check | Result |
|---|---|
| Trusted inputs match the catalogue’s two-workspace pin | PASS |
| Clean positive-target judge run | **ACCEPTED** |
| Statement comparison and permitted-axiom check | PASS |
| Lean default kernel and NanoDa | PASS |
| Fresh report identical to supplied report | PASS |
| Incomplete starter rejected for `sorryAx` | PASS |
| All 44 helper modules compile in Lean | PASS |
| Axiom audit of 2,188 workspace declarations | PASS |
| Seven recorded Python experiment scripts rerun | Reported results reproduced |

The complete union of axioms found was `propext`, `Classical.choice` and `Quot.sound`. I found no `sorryAx`, additional axioms, unsafe declarations, native decision procedures or apparent verification bypass in the proof. The first version of my temporary audit script failed to infer the type of a counter. I annotated it as `Nat` and reran the audit successfully. The error was outside the submission.

The experiment scripts provide supporting evidence only. Neither the finite searches nor their timeouts establish the general theorem.

## 3. Trusted definitions and nonvacuity

I compared the definitions with [Nour, §§2.1 and 3.1](https://arxiv.org/html/0905.0574#S3.SS1). The trusted file uses capture-avoiding de Bruijn substitution, full contextual β-conversion without η, and a separate head-reduction relation. A numeral system consists of distinct closed β-normal terms with closed successor and zero test. Adequacy asks for one closed predecessor on all positive inputs, with no condition at zero.

The critical [storage definition, lines 164–169](targets/open-type-theory/shared/Support/Tronci.lean#L164), has the right quantifier order: one closed operator `O`; for each `n`, one closed `τₙ =β dₙ`; for every presentation `θ =β dₙ` and fresh `f`, actual head reduction `O θ f ≻ f τₙ`. Merely obtaining a β-equivalent payload is not enough. The representative need not be normal.

I verified two additional Lean proofs in scratch, both using only the permitted axioms:

1. **Joint nonvacuity.** The Church system satisfies both `IsNumeralSystem` and `HasStorageOperator`. The trusted file’s `church_numeralSystem` establishes only the first. The extra proof uses the base-first Church convention, `J = λk y.k (churchSucc y)` and `O = λn f.n f J (church 0)`, with stored output `churchSuccⁿ (church 0)`. It uses weak-head factorization from `Standard.lean`, not the metering or predecessor theorem.
2. **Closed-presentation robustness.** For closed numeral data and the same fixed closed representatives, testing only closed β-equivalent presentations is equivalent to the stated test allowing open presentations. A free input variable exposed at the head can be defeated by substituting a sufficiently long λ-prefix. A residual free variable in the answer can be detected by two different constant substitutions. Thus using a marked open input does not exploit a stronger interpretation of the presentation quantifier.

These checks do not relax the requirement that the stored representative itself be closed and independent of the presentation.

## 4. Mathematical attack surface

| Potential failure | Review result |
|---|---|
| Painting changes the numeral’s β-class | `Queries.paint_conv` in `Paint.lean` proves conversion to the unpainted instance. |
| The first trace can exceed the second trace’s bound by more than one | `Queries.Sim.step` and `Meter.bound_first` transfer the bound with exactly one unit of slack. |
| Native syntax or the old continuation survives in the second invocation | `Meter.used` and `Alive.clean` exclude both for closed instantiations while explicitly permitting gates. |
| Gate-dependent argument contents invalidate replay | `Hit` fixes one length for every gate, not one list of argument values. |
| Width search assumes the answer it must compute | `Meter.search` uses finite downward induction from `p+1`; the runtime program never receives `p`. |
| Quotation inspects the unknown numeral as syntax | `Adapt.program` compiles the fixed operator. The input is native; `Live.quote` and `Quote.quote_eq` justify reading closed outputs only. |
| Quotient equality introduces extensionality or η | `Machine.veq` identifies equality of term classes with precisely the trusted β-conversion relation. |
| Classical choice acts as a runtime oracle | Representatives are selected in the metatheory; `Machine.adequate` closes a representative of a single comparator by substitution. |
| The predecessor depends on the index or is open | `Search.scan` constructs one closed λ-term before proving its equations for all positive inputs. |

### Why the replay is uniform

The critical quantifier order in [MeterPad.lean:62–63](targets/open-type-theory/tronci_storage_implies_adequacy/Submission/MeterPad.lean#L62) is:

```lean
∃ k, k ≤ p+1+(w+1) ∧
  ∀ g, ∃ l : List V, l.length = k ∧ M g = spine g l
```

The count `k` is chosen **before** the gate `g`. A replay using a selector can therefore measure the length needed by a different gate, even if every argument changes. This is the key distinction from the earlier approach that required independence of the argument contents.

In the hit case, `w ≤ p`. If the recursive answer is `b ≥ p`, then `k ≤ p+w+2 ≤ 2b+2`, so the replay window is wide enough. At `w = p+1`, a hit is impossible, and the recursive argument is unnecessary. This supplies the base case without a runtime stopping test. [MeterReplay.lean:96–110](targets/open-type-theory/tronci_storage_implies_adequacy/Submission/MeterReplay.lean#L96) obtains the width program `W` before introducing `n`.

### Why the final comparison suffices

The extractor returns the syntax code of the stored representative without normalizing it. Deterministic head reduction ensures equal indices yield equal outputs. Conversely, equal codes give identical representatives by `Quote.lit_inj`; Church–Rosser, normality and injectivity then give equal indices. Searching the successor orbit with this comparator yields the predecessor. The final theorem’s dependency closure contains no reference to the `IsNumeralSystem.zeroTest` projection, consistent with the notes’ claim that the construction does not use the zero test.

## 5. Reproducibility and scope

The audit used Lean `4.37.0-rc1`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.

| Identifier | SHA-256 |
|---|---|
| Catalogue pin, positive then counterexample workspaces | `158f44b6b8f95b283229b543a2446831292cd4bf33dc4af8d5e2c8a5167e2566` |
| Positive workspace trusted inputs only | `04aa9cd699dceaf9ba8b19244381b50eb24ce873244f7ab5243339ff76314663` |
| Submission source manifest, command below | `f7eaff11e53e5042ce77f9db518517cba64148bb8df2740d1be23aadb7fe9bdc` |
| Supplied and reproduced `report.json` | `9c069c8aab27369f634132206f7a06a5b14b2c5272e6a4f96188f082de31af99` |

From the project root, the following commands compute the source-manifest digest and rerun the positive judge. The judge replaces the workspace’s `.judge/` directory; use a scratch copy to preserve an existing report.

```bash
ws=targets/open-type-theory/tronci_storage_implies_adequacy
(cd "$ws" && sha256sum Submission.lean Submission/*.lean | sha256sum)
bash targets/judge.sh --expect \
  04aa9cd699dceaf9ba8b19244381b50eb24ce873244f7ab5243339ff76314663 "$ws"
```

The proof concerns **proper storage in the pure untyped λ-calculus**. It does not establish the System F analogue, Krivine’s variant with substituted open representatives, or an efficient predecessor implementation. The additional audit scripts and proofs were temporary scratch checks, not changes to the judged submission.

**Final assessment:** No blocking issue found. The result survives the objections examined concerning vacuity, open presentations, uniform definability, exact syntactic storage, gate replay and circular recursion. The principal revision needed is to distinguish completion of the second simulation from an early gate hit in the informal proof.
