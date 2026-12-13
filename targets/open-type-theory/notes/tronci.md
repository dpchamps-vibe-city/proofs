# Tronci — working notes

**Status:** For numeral systems in the pure untyped λ-calculus, proper storage is equivalent to adequacy. The pinned judge accepted both [Tronci’s conjecture](../tronci_storage_implies_adequacy/Submission.lean) and [Nour’s converse](../tronci_adequacy_implies_storage/Submission.lean) on 2026-12-13 UTC (Lean default and NanoDa).

- [Storage implies adequacy](../tronci_storage_implies_adequacy/README.md) — the proof of Tronci’s conjecture, from storage to a closed predecessor.
- [Recursive first-hit replay](../tronci_storage_implies_adequacy/notes/recursive-first-hit-replay.md) — the width search and a worked trace.
- [Adequacy implies storage](../tronci_adequacy_implies_storage/README.md) — Nour’s Theorem 8, Church non-vacuity and the closed-presentation equivalence.
- [Informal proof](../tronci_storage_implies_adequacy/notes/tronci.md) — argument and definition checks.
- [Statement review: `TronciQuote`](tronci-quote-review.md) — source comparison and Lean checks for the discriminator, full adequacy and uniform quotation extensions.
- [Lean module guide](../tronci_storage_implies_adequacy/notes/modules.md) — final proof path and earlier results.
- [Research history](../tronci_storage_implies_adequacy/notes/research.md) — round log, plans, dead ends and literature.
- [Experiments](../tronci_storage_implies_adequacy/notes/experiments.md) — scripts, search bounds and results.

## Calibration: a nonadequate numeral system

**Status:** solved ([tronci_nonadequate_numeral_system](../tronci_nonadequate_numeral_system/Submission.lean), pinned judge **ACCEPTED** 2026-12-13 UTC). The goal is existence, not nonadequacy of a prescribed family or a counterexample to storage ⇒ adequacy.

**Source and choice of witness.** K. Nour, [*An example of a non adequate numeral system* (1996), §§2–3](https://arxiv.org/html/0905.0551v1#S3). TheoremSearch (`both`, nonadequate numeral systems, successor and zero test without predecessor) returned other encodings; the argument here is from Nour. The French summary puts `pₙ` in `dₙ₊₁`; we use the English section's `pₙ₊₁`. The printed successor wraps the entire input instead of its second projection. At zero it would put `λx.d₀` in the second component instead of `λx.p₀`. The original normalisation check of the replacement covered only `n < 8`; `successor` below addresses all indices.

**Lemmas and argument.** [Nour.lean](../shared/Proofs/Tronci/Submission/Nour.lean) uses [Standard.lean](../shared/Proofs/Tronci/Submission/Standard.lean) for weak-head factorization and [Basic.lean](../shared/Proofs/Tronci/Submission/Basic.lean) for Church selectors. The root submission builds the numeral system and rules out a predecessor.

1. Set `p₀ = I`, `pₙ₊₁ = λx.pₙ`, `b₀ = T`, `bₙ₊₁ = F` and `dₙ = λs.s bₙ pₙ`. The payloads are closed, β-normal and pairwise distinct by their binder counts. The same properties follow for the pairs. Selecting with `T` yields the flag and selecting with `F` yields the payload. Thus `Z = λd.d T` tests zero and `S = λd.⟨F, λx.(d F)⟩` sends every `dₙ` to `dₙ₊₁`, using conversion under the binders (`system`).
2. A context `t` whose instance `t[x]` converts to a variable `i` has a spine computation to `i` by `StdRed.to_var`. Pull that computation back through substitution (`observe`). Either `t[y] =β i` for all `y`, or there is a fixed `k` such that `t[pₙ₊ₖ] =β pₙ` for all `n`. Indeed an open spine step persists after every substitution, and determinism identifies its instance with the next recorded step. If a step becomes possible only after filling the hole, the hole is at the head of an application spine. Stripping arguments from the right proves this by structural induction (`active_inst`): the bare hole has `k = 0`, and adding an argument increments `k` since `pₙ₊₁` discards that argument, whatever it contains. If the recorded trace ends immediately at a variable, the template is either that fixed variable or the bare hole.
3. Suppose `P` is a closed predecessor. With distinct free variables `x,y`, take `t[z] = Z (P ⟨F,z⟩) x y`. At `p₁` it gives `x`; at every `pₙ₊₂` it gives `y`. The constant case fails at `p₂`. In the other case, `t[pₖ₊₂]` converts both to `p₂` and to `y`, impossible by uniqueness of β-normal forms (`no_test`, `not_adequate`).

**Definition issues.** None found on rereading [Tronci.lean](../shared/Support/Tronci.lean). The constructed family satisfies all five fields of `IsNumeralSystem`, including full β-normality and syntactic injectivity modulo α. `Conv` is full β-conversion, not just spine reduction; `StdRed.to_var` justifies using a spine computation for a variable result. `P` is arbitrary and closed, with no restriction at zero. Its closedness ensures substitution into the open test does not change it.

**Log.** 2026-12-13 UTC — proved the corrected successor and the variable separation obstruction. `targets/lean.sh` and `shared/Proofs/sync.sh --check` passed. `bash targets/judge.sh --expect a16d09e808a924e052bf1ff405195b34aafedafda20ba7d46b4500709067127d targets/open-type-theory/tronci_nonadequate_numeral_system` returned **ACCEPTED** (statements, axioms, Lean default and NanoDa all passed). Later the same day the Challenge docstring was updated (comment only, statement unchanged): it no longer says the corrected successor was checked for `n < 8` only. The digest is now `d2722896413f60157a75ddf007958af3ecbb66d5d9699788ba13070ec070f056`; the judge returned **ACCEPTED** again with that digest and refuses the old one.

## Shared proof modules and post-cleanup verification

The three extensions and the calibration take their helper modules from [the canonical Tronci library](../shared/Proofs/Tronci/Submission/). Edit the canonical sources and run [the sync script](../shared/Proofs/sync.sh) to refresh the four workspaces. Each workspace gets only its transitive `Submission.*` imports as byte-identical physical copies, since the judge does not follow symlinks under `Submission/`.

On 2026-12-13 UTC the pinned judge accepted all four post-cleanup submissions with empty build logs. The trusted inputs and the four root `Submission.lean` files did not change. These are the new source manifests (`LC_ALL=C`, `sha256sum Submission.lean Submission/*.lean | sha256sum` from each workspace):

| Workspace | Helper modules | Source manifest |
|---|---:|---|
| (a) [Discriminator](../tronci_storage_implies_discriminator/first-independent-review.md) | 22 | `70d786c0302e5f80b223c055ff6a212f03f73502bd5829ebb8ff8f5133e90718` |
| (b) [Full adequacy](../tronci_storage_successor_implies_full_adequacy/first-independent-review.md) | 23 | `41cc1edd8acd384f35593ddaccd05fad2a12d4544c72fbebc9d803f48d37e142` |
| (c) [Quotation](../tronci_storage_iff_quotation/first-independent-review.md) | 27 | `bbca1e6ed09a07946301f8771b9bbe29c0073db241d104c910245b564e0b33a2` |
| [Calibration](../tronci_adequacy_implies_storage/README.md) | 2 | `a668937f0f1421be91c5b9930ccf3e67936fb2868a8b31ef14efd7896869c974` |

The three independent extension reviews certify their **pre-cleanup** manifests, not the new ones. Their missing Church examples are now in [the standalone sanity suite](../shared/Proofs/Tronci/Submission/Checks.lean), outside the judged import closures. The pinned rejudging and the sanity suite are not a new independent review. The original `tronci_storage_implies_adequacy` proof remains separate and unchanged: its [module guide](../tronci_storage_implies_adequacy/notes/modules.md) distinguishes the judged import graph from the historical helpers, and its [informal proof](../tronci_storage_implies_adequacy/notes/tronci.md#trial-outcomes) includes the early-gate qualification requested in the second review. That review's stale-status finding was also addressed; the original conjecture and all three extensions are recorded as accepted.

From the repository root:

```bash
bash targets/open-type-theory/shared/Proofs/sync.sh --check
bash targets/lean.sh targets/open-type-theory/shared/Proofs/Tronci Submission/Checks.lean
```

### Rejudge the synced submissions

These are positive proof checks, not `--check` starter tests. The judge replaces `.judge/` in the workspace it runs on.

```bash
base=targets/open-type-theory
bash targets/judge.sh --expect aaa53d7e0c5ae4cc09b399f39dcb429c9026f4c587e28f278a6f0558318adf69 \
  "$base/tronci_storage_implies_discriminator"
bash targets/judge.sh --expect 5f9e73dcddb7de91d9f2d89d666848bfe50f37e979976c7077dc9a99fba7dd0f \
  "$base/tronci_storage_successor_implies_full_adequacy"
bash targets/judge.sh --expect d6cae7b0e4056deb117199283e3a5be8fe3674c1307d72235df7dd2915450171 \
  "$base/tronci_storage_iff_quotation"
bash targets/judge.sh --expect 302d901271d11d3e7d0cf4d97d667b4e762ec49e390bf6d47ef0c747332c9049 \
  "$base/tronci_adequacy_implies_storage"
```

## Extension (a): storage implies a Church discriminator

**Status:** solved ([`tronci_storage_implies_discriminator`](../tronci_storage_implies_discriminator/Submission.lean), pinned judge **ACCEPTED** 2026-12-13 UTC; statement, axioms, Lean default and NanoDa all passed).

**Lemmas.** [Reader.lean](../shared/Proofs/Tronci/Submission/Reader.lean) extracts `Meter.reader` from the original adequacy construction, without the successor search. [Equality.lean](../shared/Proofs/Tronci/Submission/Equality.lean) uses it and `Machine.close₂` to build `Machine.equalityFor`; [Discriminator.lean](../shared/Proofs/Tronci/Submission/Discriminator.lean) states that result as `Machine.discriminatorFor`, one discriminator for every normal family stored by a given `O`.

**Experiments.** Reran [`python3 -B targets/open-type-theory/notes/scratch/tronci_window.py`](scratch/tronci_window.py). On closed normal forms of sizes 2–10, with 0, 1 or 4 extra selectors and 5,000 transitions, widths 0, 1, 2 recovered the head and stack length in all 6,408, 10,239, 10,839 respective in-bound tests. Widths 0 and 1 failed in 1,955 and 114 out-of-bound tests respectively. This motivates computing a sufficient width rather than fixing one.

**Literature and limits.** [Nour §3.1](https://arxiv.org/html/0905.0574#S3.SS1) gives the proper storage hypothesis. [Statman–Barendregt Defs. 16, 17(iii), Thm. 20](https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf) give the discriminator equations and a result for recursively enumerable β-closed sets. We use the equations, not the theorem. TheoremSearch (`both`, `cs.LO`, storage and Church discriminators) did not supply this implication. The direct source is the [accepted proof, §§1–4](../tronci_storage_implies_adequacy/notes/tronci.md), up to but excluding the final search.

### Informal proof

Fix a closed `O`. We construct a single discriminator for **all** normal families that `O` stores. Here is the reader argument from the [detailed proof](../tronci_storage_implies_adequacy/notes/tronci.md), with its hypotheses made local to one input.

1. Let `t` be closed and β-normal and let `u` be its fixed closed stored representative, `u =β t`. In the proof, paint every node of `t` by surrounding it with a vacuous redex bearing a free marker. Storage yields two head traces, `O (paint t) f ≻ f u` and `O u f ≻ f u`, with `f` distinct from the marker. Neither trace can enter a leading λ and then return to a variable head. Let `p` be the peak number of pending arguments in the second trace. The first trace has height at most `p+1`: weak-head factorization of `u →β* t` lets a tag removal on the left expose the corresponding constructor on the right by zero or more spine steps. Ordinary contractions preserve the simulation by substitution, and a still-painted node has height just one. Thus each visited input head exposes at most `p+1` children.
2. The program receives `t`, not its syntax or `p`. At trial width `w`, instrument applications of `O` to replace stack slot `w` by a parameter `g` before each push. Run twice as above, passing the first result directly to the second call, with one shared suffix of Church `w` and `w` dummy cells. Closedness of `u` excludes any surviving painted subtree or observer in that payload. Thus in the second call all pushes before the first demand for `g` are instrumented. A completed run with intact first suffix cell certifies `p ≤ w` and returns Church `w`. Otherwise `w ≤ p` and the trial `M_w(g)` equals `g` applied to `k ≤ p+w+2` arguments. Their contents may depend on `g`, but the first demand fixes **one length** for all `g` (`Meter.two`). A replaced first cell returned at the end counts as `k=0`.
3. Use a fixed point `R(w) = M_w(G M_w (R(w+1)))`. At `p+1` the recursive argument is ignored. In the demand case the recursive answer `b ≥ p` permits replay of the *same* trial using a reader of width `2b+2 ≥ k`. Its selector collects the pending arguments as a Scott list, so `G` can ignore exactly `k` arguments and return Church `b`. Downward induction gives `R(0) ≥ p` in Church notation. See [first-hit replay](../tronci_storage_implies_adequacy/notes/recursive-first-hit-replay.md) for the equations.
4. With that width, simulate the first trace compiling only `O`. Apply the native input to selector-wrapped stack entries. A selected head receives raw children followed by forwarded selectors. The [sliding reader](../tronci_storage_implies_discriminator/Submission/Window.lean) looks beyond the at most `b+1` raw children: a selector advances one slot, a padded end marker stops the traversal. This recovers the selected closure and its whole stack without inspecting raw children. Compiled closures also carry syntax codes built from the known program and environment. At `f` the sole argument is closed, so its used environment entries are closed and no painted subtree can remain. The syntax component therefore gives the exact de Bruijn tree code of `u` (`extract_scoped`). Width search and extraction compose to one λ-program `Q` in the β-quotient (`Meter.reader`).
5. Define `E x y = Quote.eq (Q x) (Q y)` by bracket abstraction. Fix witnesses `uₙ` for the proof only. Recursive binary-tree equality returns true exactly when `lit uₘ = lit uₙ`. For equal indices this is immediate. Conversely `lit` is injective, so equal trees give `dₘ =β uₘ = uₙ =β dₙ`, hence `m=n` by uniqueness of normal forms and injectivity. Substituting `I` for every free variable of a representative of `E` preserves these equations since the inputs and both booleans are closed. This gives the required closed `Δ`, chosen before the family or the witnesses.

### Definition issues and verification

None found on rereading [Tronci](../shared/Support/Tronci.lean) and [TronciQuote](../shared/Support/TronciQuote.lean). Storage requires actual head reduction to the same closed syntax on every β-presentation, including the open tagged one. The trusted `isStorageOperator_iff` justifies using `var 0` as continuation. `Conv` is β alone, and `T` and `F` are inequivalent. `IsDiscriminator` requires one closed term on all pairs; `isDiscriminator_iff` extends the equations to the β-closure among closed terms. Church successor is used for **width arithmetic**, never as an operation on `d`. Reading `uₙ` does not imply it is normal, and we have not claimed quotation of `dₙ` here.

The nonvacuity check `Tronci.Checks.discriminator_church` in [the sanity suite](../shared/Proofs/Tronci/Submission/Checks.lean) combines `discriminatorFor` with Church storage to prove `∃ Δ, ∀ g : Nat → Nat, Function.Injective g → IsDiscriminator (church ∘ g) Δ`.

**Log.** 2026-12-13 UTC — isolated the two-trace reader and derived a discriminator uniform over the families stored by one operator. `targets/lean.sh` passed; `targets/judge.sh --expect aaa53d7e0c5ae4cc09b399f39dcb429c9026f4c587e28f278a6f0558318adf69 targets/open-type-theory/tronci_storage_implies_discriminator` returned **ACCEPTED**.

## Extension (b): successor and proper storage imply full adequacy

**Status:** solved ([`tronci_storage_successor_implies_full_adequacy`](../tronci_storage_successor_implies_full_adequacy/Submission.lean), pinned judge **ACCEPTED** 2026-12-13 UTC; statement, axioms, Lean default and NanoDa all passed).

**Lemmas.** This proof uses the same canonical modules as (a), plus [Predecessor.lean](../shared/Proofs/Tronci/Submission/Predecessor.lean). `IsDiscriminator.predecessor` wraps `Machine.search` from `Equality.lean` and needs just a discriminator, closed numerals and the given successor. It does not take `IsNumeralSystem`, which would already assume a zero test. The zero test comes from the trusted `IsDiscriminator.zeroTest`.

**Experiments.** [`python3 -B targets/open-type-theory/notes/scratch/tronci_successor.py`](scratch/tronci_successor.py) tested the last step with a recursive Scott equality test. On `dₙ = Scott(a + sn)` for `(a,s) = (0,1), (3,2), (1,3)`, `0 ≤ n ≤ 16`, we tested both ordinary and open tagged inputs. All 102 zero-test and 96 positive predecessor checks passed within 100,000 machine transitions per check. The shifted examples require the test to recognize the family's first element, not Scott zero. This tests the search given equality, not the construction of equality from storage.

**Literature.** [Statman–Barendregt Defs. 9 and 17(iii)](https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf) give the intended equations; Theorem 20 concerns existence of an adequate enumeration for an infinite recursively enumerable β-closed set. Here we keep the supplied order. TheoremSearch (`both`, `cs.LO`, numeral systems, discriminator and predecessor) returned examples of particular encodings rather than this implication. The direct ingredients are (a) and the [successor search in the original proof, §4](../tronci_storage_implies_adequacy/notes/tronci.md).

### Informal proof

Apply (a) to the normal family and its proper storage operator. The reader compares the syntax of the fixed closed stored representatives, which are equal exactly at equal indices. This yields a closed `Δ` with `Δ dᵢ dⱼ =β T` for `i = j` and `F` otherwise. Set `Z = Δ d₀`. Both factors are closed and the equations at `0` and `n+1` follow immediately.

In the β-quotient take a fixed point giving `L x y =β Δ (S x) y x (L (S x) y)`. Fix `y = dₙ₊₁`. At `x = dₖ`, congruence and the supplied successor equation turn `S x` into `dₖ₊₁` in both places. For `k < n` the boolean is `F`, so `L dₖ y =β L dₖ₊₁ y`. Induction gives `L d₀ y =β L dₙ y`. At `k = n` the boolean is `T`, which selects `dₙ` without requiring the recursive branch to terminate. Thus only finitely many unfoldings are needed for each positive input. The indices are used in the proof, never passed to the program.

Choose a representative of `L` and substitute `I` for all free variables, giving a closed `R`. Substitution preserves conversion and fixes `d₀`, `y` and `dₙ`, so all the equations `R d₀ dₙ₊₁ =β dₙ` hold simultaneously (`Machine.close₂`). Hence `P = R d₀` is closed and is the required predecessor. Nothing is asserted about `P d₀`.

### Definition issues and verification

None found on rereading [Tronci](../shared/Support/Tronci.lean) and [TronciQuote](../shared/Support/TronciQuote.lean). `IsNormalFamily` assumes only closedness, β-normality and injectivity. Storage still requires head reduction to one fixed closed payload per index for all presentations, not just conversion. The two output predicates require single closed terms and β-conversion in the given order; neither an input zero test nor a reordering was used. `fullAdequacy_iff_iter` identifies the resulting equations with Def. 9 on the given successor iterates.

The nonvacuity check `Tronci.Checks.fullAdequacy_church_tail` in [the sanity suite](../shared/Proofs/Tronci/Submission/Checks.lean) applies the discriminator, predecessor and zero-test lemmas and `fullAdequacy_iff_iter` to **every** tail `dₙ = church (a+n)`. The zero test recognizes `church a`, not Church zero.

**Log.** 2026-12-13 UTC — reused (a), proved the successor search independently of a zero test, and checked shifted examples. `targets/lean.sh` passed; `targets/judge.sh --expect 5f9e73dcddb7de91d9f2d89d666848bfe50f37e979976c7077dc9a99fba7dd0f targets/open-type-theory/tronci_storage_successor_implies_full_adequacy` returned **ACCEPTED**.

## Extension (c): proper storage iff uniform quotation

**Status:** solved ([`tronci_storage_iff_quotation`](../tronci_storage_iff_quotation/Submission.lean), pinned judge **ACCEPTED** 2026-12-13 UTC; statement, axioms, Lean default and NanoDa all passed).

**Lemmas.** The [canonical quotation modules](../shared/Proofs/Tronci/Submission/) use the same two-trace `Meter.reader` as (a), and the same `StdRed` and Church `store_run` as the calibration. Forward steps: `Tree.contract` (`Tree.lean`), `Tree.dev_eq`, `Tree.reaches_normal`, `Tree.normalize_eq` (`Normalize.lean`), `Tree.recode_eq` (`Recode.lean`), `Machine.quoterFor` (`Quoter.lean`). Reverse: `Storage.interpret` and `payload_conv` (`Environment.lean`), `Storage.body_run`, `tree_run` and `storage_of_quoter` (`StoreTree.lean`). Neither direction uses injectivity.

**Experiments.** [`python3 -B targets/open-type-theory/notes/scratch/tronci_quotation.py`](scratch/tronci_quotation.py) enumerated the 337 closed β-normal terms of sizes 2–8. Tested the continuation-passing handlers on the canonical tree, an open tree with vacuous redexes at every node, and the identity applied to the tree (`I tree`). All 1,011 traces returned within 10,000 machine transitions each, with literally the same syntax at the continuation for each triple. Iterating complete developments on each payload reached the original term in 5–23 iterations (bound 100). This tests the handler idea and the normalization strategy, not the width search or the implementation of development on binary words.

**Literature and pitfalls.** [Nour (1997), §§2.1 and 3.1](https://arxiv.org/html/0905.0574#S3.SS1) gives proper storage and the Church example `λn f. n f J 0`. The normalization argument uses M. Takahashi, *Parallel Reductions in λ-Calculus*, Information and Computation 118 (1995), 120–127, via `Parallel.triangle` in the trusted file. TheoremSearch (`both`, `cs.LO`, complete developments and storage/quotation) did not supply this project equivalence. The [reader proof](../tronci_storage_implies_adequacy/notes/tronci.md) only recovers a representative. Re-encoding that representative without normalization would quote the wrong syntax. Conversely, simply placing `decode (Q θ)` behind `f` leaves the presentation in the payload, since no head step can enter the argument of `f`.

### Informal proof

**From proper storage to quotation.** Write `[s]` for the reader's binary word encoding of de Bruijn syntax, and `⌜s⌝` for the specified Church tree. All programs in this direction are built in the applicative algebra of λ-terms modulo β, with bracket abstraction and a fixed-point combinator. In particular the recursive programs below take codes at runtime, not proofs of termination.

1. Fix `O`. The two-trace reader from steps 1–4 of (a) gives one `R` with `R t =β [u]` for each closed normal `t` stored with closed representative `u =β t`. Indeed the open tagged presentation of `t` and the presentation `u` must give the very same `u` under the observer. The second trace bounds the exposed arities in the first; measuring that bound by replay makes the sliding reader uniform. The reader simulates the operator and quotes the closed closure delivered to the observer. The input to `R` is the ordinary λ-term `t`, not a code, a width or an index.
2. Implement one complete development `D [s] =β [s*]` on binary trees. Test the constructor of the **original** operator of an application. For `(λx.a) b`, substitute the developed operand into the developed body, lowering higher indices; otherwise rebuild from developed children. The tree fold for substitution takes an environment mapping indices to codes. Under a binder, the new zero maps to variable zero, and each successor maps to the old answer shifted by one. A first fold using index-valued environments implements renaming, hence this shift. These equations also work on open subtrees.
3. Define `N c = eq c (D c) c (N (D c))`, where `eq` compares binary words literally. If `s =β t` with `t` normal, `s →β* t` by Church–Rosser. Iterating complete development reaches `t`: pull a finite development chain ending at `t` backwards through each β-step. More generally, for parallel `a ⇒ b`, if `b = t`, the triangle lemma gives `t ⇒ a*`, so `a* = t`; if the chain begins at `b` with a step to `b*`, apply induction to `a* ⇒ b*` (triangle twice) and prepend `a → a*`. Each β-step is parallel. Now induct on the resulting chain from `s`: at the normal endpoint `t* = t`, so the first branch returns `[t]`; at a changed code the second branch uses the induction hypothesis; at an unchanged code the induction hypothesis already applies to that very code. Thus `N [s] =β [t]`. Stability alone would not imply normality, e.g. for Ω.
4. Fold `[t]` to `⌜t⌝`, converting each index to its base-first Church numeral. The constructors build three actual λs and apply child codes to the three handlers under those binders. Those applications convert to `codeBody` of the children. This gives β-conversion of the whole result without η. Compose this fold with `N` and `R`. Replace all free variables of a representative by `I`; the equations on `t` are preserved since both `t` and `⌜t⌝` are closed. The resulting single closed `Q` works on every `θ =β t` by congruence.

**From quotation to proper storage.** Here the operational proof is on actual syntax, not on β-classes. Write `⟨x,e⟩` for a pair selected by `T,F`. Define four closed terms by the following λ-bodies:

```
Z = λe. e T                    S = λp e. p (e F)
A = λp q e. p e (q e)          L = λp e x. p ⟨x,e⟩
```

Define `P(i) = Sⁱ Z`, `P(a b) = A P(a) P(b)` and `P(λ.a) = L P(a)`, literally as applications, not normalized. Thus `P(t)` is closed even for open `t`. For every environment term `e`, `P(t) e` converts to `t` with its free variables replaced by the corresponding lookups in `e`. The variable and application equations are immediate by induction. Under a λ, the environment becomes the pair of the new variable and the shifted old environment. Lookup at zero returns the variable; lookup at `i+1` returns the shifted old lookup at `i`. This is precisely capture-avoiding substitution under a binder. In particular `P(t) I =β t` for closed `t`.

Run `Q θ` with three handlers. Each builds a program in continuation-passing style. The variable handler uses the Church storage construction with step `S` and seed `Z`. The application handler visits the left child, then the right child, then passes `A p q` to its continuation. The abstraction handler visits its child and passes `L p`. The final continuation sends `p I` to the original `f`.

Why does this work for *any* presentation of the code? Because `⌜t⌝` is normal, `Q θ =β ⌜t⌝` gives a standard reduction tree: expose the outer constructor by spine steps and retain standard reductions for the children. Open the three binders one at a time, substituting the handlers into the spine steps. Induct on `t`, generalizing over residual presentations and continuations. Each node exposes just the handler and its arguments. In a variable leaf the residual index converts to the closed Church numeral, so Church storage delivers exactly `Sⁱ Z`. In the other two cases the induction hypotheses deliver the exact child programs before the handler constructs the parent. Thus the traversal head-reduces to `k P(t)` for any continuation `k`, and with the final continuation to `f (P(t) I)`. This closed payload is chosen solely from `t`, never from `θ`. Wrapping this traversal around `Q` gives a closed operator.

### Definition issues and verification

None found on rereading [Tronci](../shared/Support/Tronci.lean) and [TronciQuote](../shared/Support/TronciQuote.lean). `Conv` is β alone, including under λ; the trusted code is closed, normal and injective even modulo β. Quotation asks for this code of `dₙ`, not the presentation or the stored term. Both predicates include open presentations. `isStorageOperator_iff` changes the fresh observer to an arbitrary continuation by substitution, without weakening head reduction or changing the fixed payload. No operation on the family was assumed. This is the proper, not the Krivine, variant.

In [the sanity suite](../shared/Proofs/Tronci/Submission/Checks.lean), `quoter_roundTrip` starts from `church_quoter`, constructs a storage operator and then a new quoter working simultaneously on all `church ∘ g`, even with repetitions. For every `n`, `payload_code_differs` shows that the code of `payload (church n)` is **not** convertible to the code of `church n`; `normalize_recode` shows that normalizing the binary word and re-encoding gives the latter code.

**Log.** 2026-12-13 UTC — combined the two-trace reader with complete developments and proved the converse by storing an environment program. `targets/lean.sh` passed; `bash targets/judge.sh --expect d6cae7b0e4056deb117199283e3a5be8fe3674c1307d72235df7dd2915450171 targets/open-type-theory/tronci_storage_iff_quotation` returned **ACCEPTED**.
