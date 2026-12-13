**Verdict: sound for the claimed normal-family instance of Theorem 20 (iii) ⇒ (v).** The submitted closed term returns the least matching enumeration index, not necessarily the supplied family index. No counterexample to the target was found. The printed last line of (5) has a polarity problem; the submission follows the equality test in its first two lines, correctly.

## Formalization fidelity

[Statman–Barendregt (2005)](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf), Defs. 1, 6, 10, 17(iii), Lemma 11 and Theorem 20 (PDF pp. 1, 3, 5, 8–10): on an infinite V-set of combinators, one Church equality test implies one combinator mapping every member to a Church numeral and preserving **and reflecting** β-equality. Theorem 12(iii) explicitly requires a combinator. The route through (iv) takes `Φ(N) = Δ N` and searches an enumeration for the first match.

[The challenge](Challenge.lean) and the elaborated [submission](Submission.lean) quantify over every injective sequence `d : ℕ → Term` of closed β-normal terms. If there exist a closed enumerator `E` and a closed `Δ` testing index equality on every pair of representatives, there exist **one** closed `D` and an injection `l : ℕ → ℕ` with `D dₙ =β c_{l(n)}` for every n. No effectivity of `d`, surjectivity of `l`, or further instance parameter occurs.

* [Tronci](Support/Tronci.lean#L33-L123) represents α-classes by de Bruijn indices (distance to binder, free indices beyond the depth). Lifting substitutions protects free indices; root contraction in either application position and under λ, followed by equivalence closure, gives full β, not η or head reduction. [Confluence and normal-form uniqueness](Support/Tronci.lean#L502-L529) give `dₘ =β dₙ ↔ m = n` and distinct booleans. Thus `V = betaRange d` contains infinitely many classes. It includes **closed** non-normal presentations, not open expansions. Conversely, infinitely many classes with normal forms in such a β-closed set can be indexed by their distinct normal forms since syntax is countable. This does not cover arbitrary V-sets with non-normalizable members.
* [IsEnumerator and its bridge](Support/StatmanBarendregt.lean#L178-L188) give exactly `V = {E cₖ | k ∈ ℕ}ᵝ` among closed terms: every output lies in a represented class and every class is hit. These follow back by testing the two generating families. This is **the λ-term side** of Lemma 11, not a proof of the equivalence with RE on codes. Neither Ershov morphisms nor an ordered enumeration of `d` is assumed.
* [Discrimination](Support/TronciQuote.lean#L46-L90) extends to V by congruence in both arguments and class uniqueness; restriction recovers the indexed test. [The separator bridge](Support/StatmanBarendregt.lean#L98-L175) uses step-first `cₙ = λf x.fⁿ x` with `cᵢ =β cⱼ ↔ i = j`. Congruence extends the outputs, and label injectivity reflects equality. Conversely choose a numeral for each representative using Def. 6(i); (ii) forces those labels to be injective.

## Proof soundness

[FirstHit](Submission/FirstHit.lean#L183-L279) chooses the unique class `σ(k)` of each output. Coverage gives a witness for `σ(k) = n`; `Nat.find_spec` and `Nat.find_min` give a hit at `k*` and failures at **all** smaller positions. No-junk ensures every tested pair is in the discriminator's domain. These classical choices describe the answer; none occurs in the λ-term.

[The actual syntax](Submission/FirstHit.lean#L72-L178) uses a closed fixed point and `D m = H m c₀`. Unfolding at `cⱼ` lets `Δ (E cⱼ) m` select `cⱼ` on true and `H m c_{j+1}` on false. Closedness justifies substitution under the binders. At the hit the recursive tail is discarded; induction on distance back to zero needs no bound uniform in n and no normalization of that tail. [The final step](Submission.lean#L12-L22) uses only matching: equal labels give the **same** enumerator application convertible to both representatives, hence equal indices. It never inverts a possibly repetitive enumeration.

The sole configured target `sb_delta_implies_separable` passed a fresh source-only, same-basename `judge.sh --expect` replay with dereferenced support and the supplied pin `4524b6c52ba179d2e333e97385d24ffd12509c5e6bde59b6a46dcbb9e3bd10c2`. Statement comparison, axiom check, Lean and NanoDa all succeeded. [Audit.lean](notes/adversarial-proofs/Audit.lean) prints elaborated declarations and dependencies: the target uses exactly `propext`, `Classical.choice`, `Quot.sound`; the critical lemmas use no others. No assumed target or unchecked computation was needed.

## Attempts to break it

A refutation needs all three premises and **no** single separator. [Checks.lean](notes/adversarial-proofs/Checks.lean) uses the submitted term definitions but no submitted theorems.

* **Wrong minimum or collision.** [`minimum`, `uniform`](notes/adversarial-proofs/Checks.lean#L37-L113) rederive the β-step from syntax, shrink any hit to a least one by strong induction and walk forward across the failures. For every `M ∈ V`, the actual `D` returns that least numeral; `E (D M) =β M` rules out collisions even on different presentations. The exported `firstHit` conclusion alone promises matching, not leastness.
* **Repeats and gaps.** [`stress`, `nonminimal`](notes/adversarial-proofs/Checks.lean#L117-L251) construct a closed Church comparison and, for arbitrary r and permutation p, take `dₙ = c_{p(n)}` and `E cₖ =β c_{max(k−r,0)}`. All premises hold. The first r+1 entries repeat zero. The same `D` for every p returns label 0 for `p(n)=0`, otherwise `p(n)+r`. At r=1 and p the identity, successor also satisfies both matching clauses but returns 1 on zero. That alternative is not the submitted search.
* **Impossible order.** [`impossibleOrder`](notes/adversarial-proofs/Checks.lean#L253-L283) lists all terms `tᵢ` and swaps `2i, 2i+1` exactly when `tᵢ c_{2i} =β c_{2i}`. Each candidate fails to realize p at its own even input. Since p is involutive, no term can recover the given indices either. Yet `stress` applies. Requiring the given labels would be false.
* **Polarity.** On PDF p. 10 the last predicate in (5) prints `U²₂`, unlike `U²₁` just above and the displayed recursion. [`polarity`](notes/adversarial-proofs/Checks.lean#L290-L300) refutes stopping on false: if position zero represents class a, classes a+1 and a+2 would both get zero. This affects that literal reading, not the theorem or the proof here.
* **One-sided coverage.** [`omitted`, `junk`](notes/adversarial-proofs/Checks.lean#L302-L338) show successor misses zero and all tests there fail; conversely enumerating all numerals for the positive family lets a valid discriminator answer true on the extraneous zero and collapse the search. These break the weakened search guarantees, not the stated implication.

Replay from the repository root with an existing scratch directory:

```bash
bash targets/open-type-theory/sb_delta_implies_separable/notes/adversarial-proofs/replay.sh "$SCRATCHPAD"
```

[The script](notes/adversarial-proofs/replay.sh) also binds the reviewed solution hashes. After judging, it runs the separate Lean checks and repeats them with only the six submitted definitions available. Both review runs passed with only the permitted axioms; they are not part of the judge verdict.
