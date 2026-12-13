# Independent review: δ plus λ-enumeration implies proper storage

**Verdict: the project statement is faithful and the proof is sound.** One closed operator delivers one fixed closed term per index, by head reduction, for **every** β-presentation, including open non-normal ones. The delivered term need not be normal. I found no counterexample under the stated hypotheses. A β-equivalent replacement for the inner store and a search allowing extraneous outputs both failed concrete tests below; neither is what the proof uses.

## 1. Formalization fidelity

The [project claim](../CATALOGUE.md#statmanbarendregt-with-storage), [README](README.md) and [research notes](notes/research.md) extend, rather than restate, [Statman–Barendregt (2005), final layout](https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf). Definitions 1, 10 and 16 set the closed-term, β-only and V-set conventions. Lemma 11 gives the enumeration criterion; Def. 17(iii) gives δ (also Thm. 12(iii), explicitly a combinator). Theorem 20 has **no storage clause**. Its proof, (iv) ⇒ (v), equation (5), motivates the least-index search.

[Nour (1997)](https://arxiv.org/pdf/0905.0574), §2.1 and §3.1, defines head reduction and, immediately before the Church example and remark preceding Thm. 8, storage with a **closed** `τₙ` chosen before `θₙ`. Thm. 8 assumes an adequate numeral system. Here the project takes the storage condition pointwise on just the distinct closed normal representatives, without requiring successor, zero test or predecessor in the given order. This is not the substitutable-template variant in that remark or the “Definition (final)” of [*On Storage Operators*](https://arxiv.org/pdf/0905.1099), §§3–4; see §5 just before Thm. 5.3 for “proper”.

The [challenge](Challenge.lean) and [elaborated solution](Submission.lean#L27) say exactly this:

- For any sequence `d : ℕ → Term` of pairwise distinct closed β-normal forms, put `V = {M closed | ∃n, M =β dₙ}`. By Church–Rosser and normality, `dₘ =β dₙ` iff `m = n`, so there are infinitely many classes. One closed `Δ` must return `T = λxy.x` on equal indices and `F = λxy.y` otherwise, modulo β. On any two members of `V` this is exactly the equality test on their β-classes by congruence; conversely restrict to representatives. See [the family and discriminator](Support/TronciQuote.lean#L46) and [`discriminator_iff`](Support/StatmanBarendregt.lean#L88).
- One closed `E` must satisfy both `∀k ∃n, E cₖ =β dₙ` and `∀n ∃k, E cₖ =β dₙ`, with `cₖ = λf x.fᵏ x`. These are precisely the two inclusions of Lemma 11's closed β-range equality ([`isEnumerator_iff`](Support/StatmanBarendregt.lean#L178)). Neither the order nor unique occurrences are prescribed. There is no computability assumption on `n ↦ dₙ`. The formal hypothesis is the λ-term side, not a mechanization of RE on codes or a statement for arbitrary V-sets with non-normalizable members.
- [The conclusion](Support/Tronci.lean#L164) is `∃ W closed, ∀ n, ∃ τ closed, τ =β dₙ ∧ ∀ θ =β dₙ, ∀ f fresh for θ, W θ f ≻ f τ`. There is no `θ ∈ V` restriction. Only the displayed conversion tests use β-equivalence; the endpoint is literal syntax modulo α.

[The encoding](Support/Tronci.lean#L30) represents bound variables by distance and free name `i` at depth `b` by `b+i`. Reading back with distinct fresh binders reverses this up to α. `Fresh` increments its test under λ; `up` fixes index zero and shifts substituted terms, and `single` removes the contracted binder. Thus `inst` implements capture-free β-substitution in both directions. `Conv` closes contextual β-steps under equivalence, not η. [`headStep_iff`](Support/Tronci.lean#L333) gives exactly a root redex on the left spine below leading lambdas, with untouched trailing arguments. `HeadRed` is its finite reflexive transitive closure; the bridge actually takes at least three steps. A variable-headed answer cannot step inside its argument.

## 2. Proof soundness

**Search.** In [`FirstHit.firstHit`](Submission/FirstHit.lean#L183), no junk gives each `E cₖ` a unique class `σ(k)`; coverage makes `σ` onto. For fixed `n`, take `k* = min {k | σ(k)=n}`. `H_unfold` unfolds Turing's fixed point: `Δ (E cₖ) dₙ` chooses the current numeral on `T` and the recursive call on its successor on `F`. At `k*` the unused recursive arm is discarded; below it the false case advances exactly once. Induction on distance back to zero proves `D dₙ =β cₖ*` and the matching `E cₖ* =β dₙ`. Choice and `Nat.find` justify the specification, not an oracle inside `D`. Minimality is internal; the exported round trip alone suffices. For open `θ =β dₙ`, congruence gives `D θ =β cₖ*` without pretending `θ ≻ dₙ`.

**The conversion-to-head step is proved.** [`churchStore_expands_proper`](Support/TronciKrivine.lean#L299) supplies the **reduct** `O = λp f. p f J N₀`, not `Krivine.churchStore` itself. Here `Nₖ = λx f.fᵏ x`, `S = churchSucc`, `J = λx y.x (S y)`. Its fixed argument is the syntax `uₖ = Sᵏ N₀`. For any `X =β Nₖ`, [`Std.of_conv`](Support/TronciKrivine.lean#L209) uses confluence, normality of `Nₖ` and factorization of β-steps into spine prefixes and recursive subterm reductions. In the root case `Std.tail` exposes the function's λ on the spine, contracts, and uses `instBoth` on the residuals. [`read_church` and `accumulate`](Support/TronciKrivine.lean#L244) expose the two binders and each iteration in turn: `J x y` moves a successor onto the untouched seed, and the base exposes `f`. This gives actual spine steps to `f uₖ`, with no closedness condition on `X`. It is not an inference of head reduction from arbitrary conversion.

**Quantifiers and capture.** [`isStorageOperator_iff`](Support/Tronci.lean#L389) keeps the very same payload. For each presentation choose a fresh `f` (finite syntax guarantees one), then substitute the desired continuation for `f` throughout the head trace. `HeadRed.subst` preserves the steps; freshness fixes the presentation and closedness fixes both operator and payload. Conversely take the continuation `var f`. There is no need for one globally fresh name.

In [`storage_from_firstHit`](Submission/StorageBridge.lean#L92), `W = Bridge O D E` is closed and chosen before `n`. At `k = label n` the proof takes the Church witness **before** introducing `θ` or `K` and sets `τ = E (A uₖ)` with `A = flipArgs`. It is closed and `τ =β E cₖ =β dₙ` by `flip_church`. Put `X = A (D θ)` and `C = λu.K (E (A u))`. The entire trace is

```text
W θ K  ──2 head steps──▶  O X C  ──Church trace──▶  C uₖ  ──1 head step──▶  K (E (A uₖ)).
```

`flip_c` proves `X =β Nₖ` only to qualify **that actual X** for the middle trace. The [three substitution identities](Submission/StorageBridge.lean#L35) shift `θ` under the `K` binder and `K` under the `u` binder; removing each binder cancels the corresponding shift. The last contraction does not run `E`, `A` or `K`. For arbitrary `K` this is a prefix; for fresh `f` the endpoint is terminal and [syntactically unique](Support/Tronci.lean#L573).

**Verification.** I replayed `bash targets/judge.sh --expect 744159e301f722e8faefb4fc981496d806e100aeaf3afdcd90b1f8f9c6408525 "$copy"` from the repository root on a fresh same-basename source copy with support links dereferenced. **ACCEPTED**: statement comparison, axiom check, Lean default and NanoDa all succeeded. [Audit.lean](notes/adversarial-proofs/Audit.lean) prints the elaborated target, predicates, bridge and Church proofs and inspects public and private dependencies. The sole configured theorem uses exactly `propext`, `Classical.choice`, `Quot.sound`; no extra axioms, hidden parameters or admitted dependencies appeared. The solution imports no challenge placeholder.

## 3. Attempts to break it

A refutation needs valid `d,E,Δ` such that **every** closed `W` fails at some index: for each candidate closed convertible payload, some presentation and fresh variable miss the required endpoint. I attacked the constructed witness by trying to force different literal answers for the same class.

- **Repetition, reordering and capture.** [Fixture.lean](notes/adversarial-proofs/Fixture.lean) proves all premises for `d = N₁,N₀,N₂,…`, `E cₖ =β N_{max(k−1,0)}`, and a single λ-discriminator using two truncated subtractions. The open `θ = λx g.g ((λ_.x) y)` is β-convertible to `d₀` but is already head-normal, not β-normal. [Runs.lean](notes/adversarial-proofs/Runs.lean#L50) tests the submitted `FirstHit.D` and `Bridge` definitions with the explicit contracted Church store, not their correctness theorems. A proved spine stepper and kernel reflexivity certify these exact prefixes, writing `Pₖ = E (A (Sᵏ N₀))`:

  | Input | Continuation | Steps | Literal result |
  |---|---|---:|---|
  | `d₁` | `y` | 43 | `y P₀` (first duplicate) |
  | `d₀` | `y` | 181 | `y P₂` |
  | open `θ` | fresh `f` | 185 | `f P₂` |
  | open `θ` | `K = λw.y w` sharing `y` | 185 | `K P₂`, itself a redex |

  `frozen_not_normalized` proves conversion to `f d₀` but **no** head trace there. The fixed closed payload contains a redex and is not replaced by its normal form.
- **Dependence on the continuation or presentation.** [Checks.lean](notes/adversarial-proofs/Checks.lean#L73) and the fixture import no submission. Using the support's proper Church theorem but not `isStorageOperator_iff`, `fixed` independently proves the local round-trip bridge with an explicit step count `∀ θ =β t, ∃ r, ∀ K, Trace (r+3) …` after fixing `u` and `τ`. `positive` even uses a different indexer selecting the *second* zero. [`Stress.same_syntax`](notes/adversarial-proofs/Runs.lean#L8) identifies the independently written wrapper with `Bridge` by reflexivity.
- **Successful negative control.** Expand the Church seed to `(λ_.N₀) (p f)` as in `Krivine.churchStore`. With that second-hit indexer the resulting wrapper is one β-step from a proper operator. Yet [mutant_run through no_common_payload](notes/adversarial-proofs/Checks.lean#L115) prove that the frozen seed retains `X C`, hence the test variable, despite giving a β-correct argument. Even allowing an open common payload fails on the two closed presentations `N₀` and `(λ_.N₀) I` with the same continuation. Properness cannot be transported merely by conversion.
- **One-sided coverage.** Restrict to positive numerals and compare their predecessors. This is a valid δ there, but now the same `E` also lists zero, which δ confuses with one. [`junk`](notes/adversarial-proofs/Fixture.lean#L144) proves coverage **and** `¬ IsEnumerator pos enumTerm`; [`false_hit`](notes/adversarial-proofs/Runs.lean#L83) certifies 67 steps delivering `P₀` for one, in the wrong class. This refutes the search guarantee for that invalid enumerator, not existence of storage for the family (the proper Church store restricts to it). Conversely, an omitted class would invalidate `σ_surj`.

**Replay** from the root with an existing scratch directory:

```bash
bash targets/open-type-theory/sb_delta_implies_storage/notes/adversarial-proofs/replay.sh "$scratch"
```

The [script](notes/adversarial-proofs/replay.sh) checks the reviewed solution hashes separately from the trusted pin, judges before staging review files, then runs the saved Lean checks and axiom inspections. I verified this clean replay. The review checks are independent Lean evidence, not additional NanoDa-judged targets.
