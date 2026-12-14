# From separation to an adequate enumeration

**A λ-enumerable family of distinct closed β-normal terms with a separator admits an adequate enumeration of exactly the same β-classes.** The judge checks this declaration in [Submission.lean](Submission.lean):

```lean
theorem sb_separable_implies_adequate :
    ∀ d : Nat → Term, IsNormalFamily d → LambdaEnumerable d →
      Separable d → HasAdequateEnumeration d
```

This is a calibration of [Statman–Barendregt (2005), Theorem 20](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf#page=9), [implication (v) ⇒ (i)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf#page=10). The [trusted definitions](Support/StatmanBarendregt.lean#L143-L196) take the λ-term side of [Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf#page=5) as a hypothesis. The equivalence with recursive enumerability on codes is cited, not mechanized. The [normal-family restriction](Support/TronciQuote.lean#L46-L56) ensures infinitely many distinct β-classes. No storage hypothesis is needed.

The enumerator `E` may repeat classes and list them in any order, but must cover every class and produce no others. The separator assigns distinct Church labels, not necessarily positions in `E`. The conclusion asks for closed `O,S,Z,P` operating on the iterates `Sⁿ O`, **not** necessarily in the order of `d`.

## 1. Choose one position per class

[Compare the separator's labels](Submission/Ranked.lean#L19) using [Church equality](Submission/Delta.lean#L204) to get a discriminator `Δ`. [First-hit search](Submission/FirstHit.lean#L183) then scans `E c₀, E c₁, …` for the input using `Δ`. It supplies a closed indexer `D` and a function `g` satisfying

```text
D dᵢ =β c(g i)        E c(g i) =β dᵢ.
```

The second equation makes `g` injective: a shared position would give the same β-class. The rest of the proof needs these equations, not the minimality of the chosen positions.

## 2. Order the classes and recognize gaps

[Sort the range of `g`](Submission/Ranked.lean#L46-L75) in increasing order and pull it back along `g`. This gives a permutation `p` with `eₙ = d(p n)` and strictly increasing positions `f n = g(p n)`. The permutation is used only in the proof, never as an input to a λ-term.

At counter `c k`, test `Eq (D (E (c k))) (c k)`. At `k = f n` the two coding equations make the test true. At any `k` strictly between `f n` and `f (n+1)`, the output of `E` is some `eⱼ` modulo β, but `f j` cannot lie in that gap. The test is therefore false. This [round-trip test](Submission/Scan.lean#L58-L82) replaces the paper's comparison against a whole prefix.

For example, if `E` starts with `a, b, a, c`, first-hit search selects positions `0, 1, 3`. At position `2`, the test fails because `D a` returns `0`. Thus the successor of `b` is `c`, and the predecessor of `c` is `b`, despite the intervening `a`.

## 3. Scan in either direction

The [fixed-point loop](Submission/Scan.lean#L14-L44) takes a Church step `s` and a Church counter `y`:

```text
scanₛ y =β Eq (D (E y)) y (E y) (scanₛ (s y))
jumpₛ x =β scanₛ (s (D x)).
```

Moving once before testing skips the current class. With Church successor, [the forward scan](Submission/Scan.lean#L84-L94) gives `S eₙ =β eₙ₊₁`. With Church predecessor, [the reverse scan](Submission/Scan.lean#L97-L111) gives `P eₙ₊₁ =β eₙ`. No behavior is required of `P e₀`.

Take `O = e₀` and `Z = Δ O`. Injectivity of `p` preserves the discriminator equations, so `Z` tests exactly zero. The trusted [reindexing equivalence](Support/StatmanBarendregt.lean#L220-L244) turns the operations on `e` into the required equations on iterates and equality of β-closures. Surjectivity of `p` ensures no class was omitted.

## Proof and verification

[Challenge](Challenge.lean) · [Submission](Submission.lean) · [Research notes and experiments](notes/research.md)

The pinned judge **ACCEPTED** `sb_separable_implies_adequate` on 2026-12-14 UTC. Statement comparison, the permitted-axiom check, the Lean default kernel and NanoDa all passed. This is a formal verification of the calibration above, not an independent review of the paper.

From the repository root:

```sh
ws=targets/open-type-theory/sb_separable_implies_adequate
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 92c61ae25a64b9d554914fd788169bca2e84991f7c2a4aa189a2794aeb36140e "$ws"
```
