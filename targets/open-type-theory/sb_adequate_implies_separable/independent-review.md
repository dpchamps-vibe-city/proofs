# Independent review — adequate enumeration implies separability

**Sound for the stated normal-family calibration.** The pinned replay accepted the proof. I found no counterexample or missing assumption. The separator reads the adequate system's order, not the supplied indexing. In fact there is an adequate normal family for which **no** λ-term can return the supplied indices. The judged proposition is narrower than the paper's set-level implication; the submitted counter itself works in the wider scope.

## Formalization fidelity

I checked [Statman & Barendregt (2005), final layout](https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf) against the local PDF, especially Def. 1 (PDF p. 1), Def. 6 (p. 3), Defs. 9–10 and Lemma 11 (p. 5), Def. 16 (p. 8) and Thm. 20 (pp. 9–10). For an infinite RE β-closed set `V` of combinators, (i) ⇒ (v) asks for **one closed** `D` mapping every member to some `cₙ = λf x.fⁿ x`, with `DM =β DN ↔ M =β N` on `V`. Equation (1), used in the paper's (i) ⇒ (ii), is `H(Sⁿ O) =β cₙ`. It suffices directly for (v).

[The elaborated target](Submission.lean#L17) quantifies over every `d : ℕ → Term` of distinct closed β-normal terms. Write `B(d) = {M closed | ∃n, M =β dₙ}`. Assume there exist closed `O,S,Z,P` such that for `eₖ = Sᵏ O`,

- `B(d) = B(e)`, `P eₖ₊₁ =β eₖ`, `Z O =β λxy.x`, and `Z eₖ₊₁ =β λxy.y` for every `k`.

Then there exist a closed `D` and an injection `l : ℕ → ℕ` with `D dₙ =β c_{l(n)}` for every `n`. There are no further parameters or typeclass hypotheses. [De Bruijn syntax](Support/Tronci.lean#L33) represents terms up to α: index zero denotes the innermost binder, substitution shifts free indices under λ, and `Conv` is the equivalence closure of β-contraction in all contexts, not η or head reduction.

**Def. 9(i) needs an interpretation.** The paper prints `X = {Sⁿ O | n ∈ ℕ}` without a closure superscript. For Thm. 20 the [formal equality](Support/StatmanBarendregt.lean#L194) compares the generated classes, equivalently [coverage both ways](Support/StatmanBarendregt.lean#L61), not raw syntax. This agrees with Def. 1(ii), Lemma 11's explicit β-closure and the proof on p. 10 dropping the superscript for an enumeration. Literal raw equality with saturated `V` would be impossible (tested below). Closure is **among closed terms** as in Defs. 10 and 16; unrestricted expansion can introduce free variables.

**Def. 6 in both directions.** Congruence transports each output to its whole class; equality of outputs forces equal labels by `c_conv_iff`, hence equal indices and convertible inputs. The other implication is congruence. Conversely, choose a numeral for each `D dₙ` in Def. 6. Equal labels force convertible representatives and hence equal indices by Church–Rosser, normality and injectivity. This is [isSeparator_iff](Support/StatmanBarendregt.lean#L153). Neither direction requires `l = id` or an effective indexing.

The normal-family restriction is explicit in the [project scope](../CATALOGUE.md#statmanbarendregt-with-storage), not in Thm. 20. It supplies infinitely many classes. Conversely, if all adequate iterates normalize, their normal forms supply such a `d`: reduction preserves closure, `P,Z` force distinct classes (`index_unique`), and normalization preserves their β-closure. No separate RE assumption is needed: `λn.n S O` enumerates the classes ([checked](Support/StatmanBarendregt.lean#L251)); the bridge to codes is Lemma 11, not an axiom of this proof.

## Proof soundness

[CountDown.lean](Submission/CountDown.lean#L45) proves `Y M =β M (Y M)` by contracting to a self-application and using conversion back inside `M`. Closed `P,Z` can be embedded under both binders without capture. Thus one closed `H = Y (λh x. Z x c₀ (aSuc (h (P x))))` unfolds at every input. At zero the first projection discards the entire recursive call. At a successor the second projection selects it; predecessor conversion, induction and step-first Church successor give `cₖ₊₁`. [counter_conv](Submission/CountDown.lean#L133) needs only the predecessor and test predicates, not normality or termination of `P O`.

The final proof chooses `k(n)` with `dₙ =β e_{k(n)}` by coverage. Equal choices force convertible representatives, so `IsNormalFamily.conv_iff` gives injectivity. Reverse coverage and `index_unique` even make this label surjective, but neither is needed for injectivity. Choice supplies the mathematical label, not code consulted by `H`.

I replayed `bash targets/judge.sh --expect 968433a1cff4c198a6739fc9072f7994ef6939f677c29c6b8b98d1a262dfc37c "$copy"` from the repository root on a fresh same-basename source copy with dereferenced support, no caches or review files. **Accepted:** statement comparison, axiom check, Lean default and NanoDa all succeeded. [Audit.lean](notes/adversarial-proofs/Audit.lean) prints the elaborated predicates, proof terms and dependencies. The sole configured target `sb_adequate_implies_separable` and `counter_conv` use precisely the permitted `propext`, `Quot.sound`, `Classical.choice`; no admission or circular dependency surfaced.

## Attempts to break it

A counterexample needs a normal family with all four adequate witnesses but **no** single separating combinator. [Checks.lean](notes/adversarial-proofs/Checks.lean) tests the following independently of `Submission`:

- **Force the wrong order.** [noForcedIndex](notes/adversarial-proofs/Checks.lean#L78) enumerates all terms `Aᵢ`. Swap positions `2i,2i+1` of the base-first Church family exactly when `Aᵢ` sends its even numeral to `c₂ᵢ`. In either case `Aᵢ` fails on that numeral's position. Yet the permutation preserves normality and adequacy, and `flipArgs` separates with the permuted labels. This refutes the identity-label strengthening, not the target.
- **Change presentations.** [noLiteralRange and closureBoundary](notes/adversarial-proofs/Checks.lean#L14) show that two distinct closed expansions of `e₀` cannot both occur literally: `P,Z` force a unique index per class. Replacing an erased closed argument by a free variable leaves conversion intact but exits `B(d)`. [defSix](notes/adversarial-proofs/Checks.lean#L39) still proves both output clauses on any covered set, even allowing open presentations.
- **Poison the base case.** [poisonZero](notes/adversarial-proofs/Checks.lean#L171) replaces a Church predecessor by `λx.Z x Ω (P x)`. All premises hold although its value at zero has no normal form. The discarded branch needs no equation there.
- **Drop only normality.** [duplicateClass](notes/adversarial-proofs/Checks.lean#L110) prepends a distinct redex for Church zero. The family remains closed, syntactically injective and adequate, but two indices now coincide modulo β, defeating injective labels. This is outside the hypothesis; the underlying set remains separable.
- **Test the scope gap.** [outsideNormalScope](notes/adversarial-proofs/Checks.lean#L229) tags each iterate `u` as `λz.z Ω u` and lifts the operations via second projection. The closed β-closure of the new iterates is infinite by `index_unique` and RE by Lemma 11. It is adequate but not representable by any normal family: reduction cannot remove the embedded `Ω`. As an **application** of the submitted equation (1), [onCoveredSet](notes/adversarial-proofs/Audit.lean#L65) proves the set-level arrow even here, without using the judged target.

The saved review files also passed a fresh local Lean replay with only permitted axioms. These checks are separate from the judge. From the repository root, with an existing disposable directory:

```sh
bash targets/open-type-theory/sb_adequate_implies_separable/notes/adversarial-proofs/replay.sh "$SCRATCH_DIR"
```
