# tronci_krivine — working notes
Status: **solved** ([`tronci_krivine_storage_implies_adequacy`](../tronci_krivine_storage_implies_adequacy/Submission.lean), pinned judge **ACCEPTED** 2026-12-13 UTC, Lean default and NanoDa).

## Current plan
Complete. Two synchronised paintings with different outer redex shapes let us cut residual tags and the first observer to a variable, giving an **open** payload `u =β t`. Use `u` as presentation for the second meter run; the hole cannot be forced on a run to the second observer. Extract a partial tree (arbitrary code at the hole) and lazily normalize it before comparing. Reuse the proper proof's width search, window, tree operations and predecessor search. The [informal proof](#informal-proof) details the construction.

## Lemmas proved (Submission/…)
The new canonical modules are in [shared/Proofs/Tronci/Submission](../shared/Proofs/Tronci/Submission/), synced to `tronci_krivine_storage_implies_adequacy` by `shared/Proofs/sync.sh`.
- `KMask`: `Mask.preserves` (independent holes and pairs of holes); `Strip.unique`, `Strip.program`.
- `KTwin`: `Twin.steps`, `Twin.mask` and `project` construct the stripped representative of the right β-class from two different paintings.
- `KPartial`: `Part.beta` and `Part.quote` for lazy codes. `KLazy`: `head_steps`, `normalize_aux`, `normalize` for partially known trees with a closed normal form.
- `KExtract`: `partial_quote`, `simulate`, `extract_part` prove the new postcondition for the existing window extractor.
- `KPorts`, `KSim`, `KTrial`: `Safe.erase`, `measure`, `boundA`, `passes` for the existing width trial, now retaining gate provenance and allowing a stuck variable on pass B.
- `KReader`: `reader` computes the normal form's exact tree code; `discriminator` compares it. Root submission uses `isKrivineStorageOperator_iff` and `Machine.search`.
## Experiments (what, bounds, result, script)
`python3 -B targets/open-type-theory/notes/scratch/tronci_krivine.py`: 44,772 tests (β-normal bodies of sizes 1–9 in two variables, four closed inputs). 4,308 reached the observer with one argument on both paints; test both bare and garbage-wrapped payloads. In 58 tests their common pattern normalized to the input, 29 with surviving marks or observer; erasing preserved the normal form in all 58. 350 cutoffs (100/200 weak-head iterations, 100 per normalization head or Python recursion limit). Four deliberate garbage examples also pass. Finite checks only.
## Informal proof

Fix the closed storage operator `O`. For an input `t = dₙ` let `τ =β t` be the open template, before substitution. We construct **one** λ-program (depending only on `O`) returning a tree code of `t` on input `t`. We work modulo β in constructing programs, but use literal syntax and actual head traces for the storage hypothesis. Only at the very end do we need successor.

### 1. An erasure lemma for the first payload

Use the continuation lemma `isKrivineStorageOperator_iff` with `f = var 0` throughout. In particular a template may already use index 0. This poses no freshness requirement: the lemma first uses a fresh name and then plugs the chosen continuation into the images of the substitution. Every presentation of `t` thus has a head trace to `f x` with `x` a syntactic instance of the *same* `τ`. These traces use only weak-head steps: entering a leading λ would prevent the observed endpoint.

In the proof only, paint every constructor of `t`, including each variable, with a tag. Take marker `m = var 1`. Use two paints, wrapping an already recursively decorated node `a` by either

```
(λz.a) m                 or                 (I (λz.a)) m
```

where `z` is unused. Both are presentations of `t`. In a pair of terms match ordinary syntax identically, allowing also these paired tags around matching terms. The relation (`Twin`) is stable under instantiation, taking account of the shifts of the free marker. Each weak-head step on the left matches a sequence on the right: two steps for popping a tag, one for ordinary β, lifted under trailing arguments. Thus the left trace `A: O (paint t) f ≻ f x` ends with a corresponding right trace to `f x'`; head determinism identifies this right payload with the specified instance on the other paint. The pair `x, x'` consists of related terms and simultaneously of two instances of `τ`.

Strip `x` by replacing each remaining tag, contents included, and each remaining observer by a hole `m`, retaining all other constructors. This projection is unique (`Strip.unique`): a standalone marker cannot occur in the ordinary syntax, so a tag cannot also arise from the ordinary application clause. Call the projection `u`. **Claim: `u =β t`.** Compare the paired outputs against the template under binders. A template free variable may give anything. A bound variable is fixed by both substitutions. Ordinary constructors match recursively. At a paired tag there is just one extra possibility beyond a free variable: the template may itself have an application here. Its operator must be a free variable, since the two instances there have different constructors (abstraction vs application). Its operand must also be a free variable, since it instantiates to the free marker, not a bound variable. Thus `u` is obtained from `τ` by independently replacing occurrences of free variables or whole applications of two free variables (`Twin.mask`).

Such replacements preserve every closed normal form (`Mask.preserves`). Follow a β-reduction of the template to that form, which exists by Church–Rosser. The replacement relation is stable under contracting matching redexes by simultaneous capture-avoiding substitution: free variables of the surrounding term stay free when a binder is popped. No step on the template side can be *inside* a replaced variable or pair, since neither contains a redex. Hence the reductions can be mirrored, and the final closed tree admits no replacements. No coherence between different occurrences of a hole is needed.

### 2. Computing a width despite holes

Now `B: O u f ≻ f y` exists, even for open `u`, by storage. We need nothing else about `y`. Let `p` be the peak number of pending arguments in B. The peak on A is at most `p+1`: factor `u →β* t` into weak-head steps exposing each constructor followed by reductions of its children (`Standard`). Relate a residual painted subtree to any such expansion in related environments. Each tag removal can then be matched by the exposing steps on B, and ordinary contractions preserve the relation. A still wrapped node adds at most one to the height. `boundA` uses identity environments for this comparison, exploiting closedness only of `t`. In particular at most `p+1` raw children are exposed at any visited input head.

Use the [proper-storage width program](../tronci_storage_implies_adequacy/notes/tronci.md#3-computing-a-sufficient-width-without-knowing-p) unchanged. For width `w`, instrument each application of `O` (including its two outer calls' application nodes) to replace pending slot `w`, zero-based, with a parameter `g` just before pushing. Input `t` runs natively. The first continuation calls instrumented storage again on the **actual** first payload. The calls share a suffix of Church `w` and `w` dummies. The last continuation discards its argument and returns the first suffix cell while ignoring the dummies.

The new invariant is `Safe`. Each port carries proof-side syntax and a runtime value varying with `g`. Keep the original port's derivation even under a gate replacement. On reaching the first continuation, strip **only the proof-side syntax** of its argument, keeping the runtime function unchanged (`Safe.erase`). Compiled closures transform by stripping their environments; a gate stays a gate over the projected port. Native closures and the old continuation become ports with syntax `m` and arbitrary runtime behavior. By uniqueness the projected syntax is `u`, independently of gate placement. These arbitrary ports are safe on B: no state headed by `m` can reach the required head `f`. Consequently, up to the first gate demand all pushes on B are instrumented. This does not assume that the first runtime result is closed or that the program can detect and remove a tag.

The two-pass trial `M_w(g)` therefore has the original dichotomy (`passes`). If it finishes without a gate demand and the first padding cell is intact, B never crossed width `w`, since crossing it permanently overwrites that cell. Hence `p ≤ w` and the trial returns Church `w`. Otherwise, a real slot or the first padding cell was replaced when at least `w` arguments were present before the push, so `w ≤ p`. At first demand the result is `g` applied to `k ≤ p+w+2` arguments, with the same `k` for all `g` but possibly different arguments; returning a replaced first cell counts as `k=0`. An early demand need not imply any bound from an intact cell.

For completeness, the recursive search tries width `w` with a gate parametrized by the answer `b` from width `w+1`. At `p+1` the gate is ignored. Inductively in a demand case, `b ≥ p` gives `k ≤ 2b+2`. Replay this same trial with a window selector of width `2b+2` as gate, append padding and count the collected arguments. The real gate can thus ignore exactly `k` arguments and return Church `b`. Downward induction gives a sufficient Church width at 0. See `MeterReplay` and the [worked replay example](../tronci_storage_implies_adequacy/notes/recursive-first-hit-replay.md).

### 3. Lazy quotation and predecessor

Run the [window extractor](../tronci_storage_implies_adequacy/notes/tronci.md#2-a-bounded-stack-reader) with that width. Compiled closures carry execution and syntax components. When evaluating native input, feed selector-wrapped stack entries. A selected closure receives at most `w+1` arbitrary children followed by forwarded selectors. With `w+1` dummy selectors and a stop cell appended, a sliding reader looking `w+1` slots ahead can advance on a selector or stop on the final cell. It collects the stack without inspecting any raw child. This simulates A, and at the observer returns the syntax component of the sole argument.

The new postcondition (`extract_part`) is a **partial** code of `u`: preserve λ, application and bound indices, but allow any value, even divergence, as code at a free variable. For a compiled closure, substitute its environment's partial codes when building the tree. Inserting a top-level code under binders leaves all its bound indices intact and its holes unspecified. A forwarded selector alias preserves its left projection. Raw closures and the observer satisfy the condition unconditionally since they project to holes. This proves the postcondition by induction on live closures and the run, again using uniqueness of the strip.

Normalize this partial tree lazily. `head` recursively exposes the operator of an application; for a λ it performs coded substitution of the still unevaluated argument and continues, and for a neutral result it just appends the argument. `Part.beta` shows that coded substitution respects partial trees: a lifted free occurrence is still free and its code need not be inspected. Thus each weak-head step preserves `head`'s result for some partial code of the reduct. `deep` takes the exposed head, recursively normalizing λ bodies and neutral operands with a new `head` call, traversing the already exposed left spine directly. Induct on the weak-head factorization of `u →β* t`. At each exposed variable the target's closedness at the current depth ensures it is bound, hence has exact code. In the application case normality rules out a λ on the normalized left, so the neutral rule applies. This gives the **exact** tree of `t` without forcing any hole (`normalize_aux`). All the programs are λ-definable by bracket abstraction and fixed points in the β quotient; `u`, the traces and the peak are only proof witnesses.

Compare two resulting codes by binary tree equality. Injectivity of coding and of `d` gives the two Church booleans according to equality of indices. Close the program by substituting `I` for every free variable, which preserves equations on closed inputs and boolean results. Finally `Machine.search` starts at `d₀`, tests the successor of the current candidate against the input, and advances on failure. On `dₙ₊₁` it returns `dₙ` after `n` failures. No equation at `d₀` and no zero test are required.

## Dead ends (approach — why it failed)
The first payload need not be closed or even independent of the observer (`Krivine.churchStore_requires_f`). Eager structural equality on a partial syntax code could force a hole.
## Literature
Nour, [On Storage Operators](https://arxiv.org/abs/0905.1099), §§3–4 (TheoremSearch, `both`, paper 0905.1099, Thm 4.1 symbolic boxes and Thm 4.2 β-invariance); [1997 §3.1](https://arxiv.org/html/0905.0574#S3.SS1) via the catalogue and trusted statements. A `cs.LO` search did not return this implication. Main starting point: [the proper storage proof](../tronci_storage_implies_adequacy/notes/tronci.md).
## Definition issues
After acceptance I reread [Tronci.lean](../shared/Support/Tronci.lean) and [TronciKrivine.lean](../shared/Support/TronciKrivine.lean). No defect found. The hypothesis is nonvacuous: `church_numeralSystem` and `Krivine.churchStore_krivine` give an example, and `churchStore_requires_f` confirms that the old observer really can occur in a used image. The argument needs the template's conversion **before** substitution, not a fixed output or a restriction on the images. The universal test includes the open painted presentations and the open stripped presentation. It is actual head reduction with a syntactically fixed endpoint, not conversion. `isKrivineStorageOperator_iff` is a proved lemma, not an assumption. Terms are de Bruijn syntax, substitution is capture-avoiding, conversion is β only, and the conclusion is one closed predecessor on every positive numeral, not a meta-level predecessor for each index. The new result concerns existence on a system; it does not make each Krivine operator proper. No independent review of priority or of the informal source interpretation is claimed.

## Verification
`bash targets/lean.sh targets/open-type-theory/tronci_krivine_storage_implies_adequacy` and `bash targets/open-type-theory/shared/Proofs/sync.sh --check` passed. Pinned check:

```sh
bash targets/judge.sh --any --expect 3e2e0b91895479f5d8264ed18e86551752d64112fad9e37d896658c402be5c35 \
  targets/open-type-theory/tronci_krivine_storage_implies_adequacy \
  targets/open-type-theory/tronci_krivine_counterexample
```

The implication passed statement comparison, permitted axioms, Lean default and NanoDa. The negation's untouched starter was rejected for `sorryAx`, as expected. Source manifest, run inside the accepted workspace (`(export LC_ALL=C; sha256sum Submission.lean Submission/*.lean | sha256sum)`): `2f15cafa76731663f0dae4d846f245fa2667b23d5a364997289dcff8a3b4dc15`. The subshell matters: the glob must expand under C collation. The earlier form of this command set the locale for `sha256sum` only and gave `5b1149de49189defbfa56fc068b068e18757dc947125ccafed5e991906edd958` in an `en_US.UTF-8` shell on the same files.

## Log
2026-12-13 UTC — tested the two-paint criterion, proved erasure, open-payload metering and lazy normalization, built the predecessor; pinned judge **ACCEPTED** the implication. Reread definitions and recorded argument.
