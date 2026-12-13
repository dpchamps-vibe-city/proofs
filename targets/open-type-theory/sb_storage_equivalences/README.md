# Storage equivalences

**A sequence of distinct closed β-normal terms admits a proper storage operator if and only if it admits a Krivine storage operator, and if and only if it admits a uniform quoter.** The [Lean proof](Submission.lean) assumes no successor, zero test or λ-enumerator for the family.

```lean
theorem sb_storage_equivalences :
    ∀ d : Nat → Term, IsNormalFamily d →
      (HasStorageOperator d ↔ HasKrivineStorageOperator d) ∧
      (HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q)
```

This compares **existence**, not individual operators. Every proper operator is Krivine, but [the Church example](Support/TronciKrivine.lean#L354) is Krivine and not proper. The proof constructs a proper operator rather than showing that the original one was proper.

## Definitions

For a [normal family](Support/TronciQuote.lean#L46) `d`, a presentation of `dₙ` is **any** `θ =β dₙ`, including open terms. Here `=β` means β-conversion without η, while `≻` means [head reduction](Support/Tronci.lean#L103-L117). Once the head is a variable `f`, head reduction cannot change its argument.

* **[Proper storage](Support/Tronci.lean#L164):** one closed `O` and, for each `n`, one closed `τₙ =β dₙ` such that `O θ f ≻ f τₙ` for every presentation `θ` and every `f` fresh for `θ`.
* **[Krivine storage](Support/TronciKrivine.lean#L45):** one closed `O` and, for each `n`, one possibly open template `τₙ =β dₙ` **before substitution**. For every presentation `θ` and every `f` fresh for **both** `θ` and `τₙ`, there exists a simultaneous substitution `σ` with `O θ f ≻ f (σ(τₙ))`. Its images may contain `f`.
* **[Uniform quotation](Support/TronciQuote.lean#L184):** one closed `Q` with `Q θ =β syntaxCode(dₙ)` for every `n` and presentation `θ`. This is the [Church-encoded de Bruijn syntax tree](Support/TronciQuote.lean#L127-L137) of the normal form, not of `θ` or `τₙ`. Quotation requires conversion, not head reduction to a literal tree.

This project extension uses [Nour’s proper-storage definition, §3.1](https://arxiv.org/html/0905.0574#S3.SS1) and the open-template definition in [*On Storage Operators*, §§3–5](https://arxiv.org/html/0905.1099#S3). The syntax code and equivalence are project constructions, not statements of Statman & Barendregt (2005).

## 1. Pass from proper to Krivine storage

Keep the operator and its representatives. The [identity substitution](Support/TronciKrivine.lean#L60-L71) witnesses the Krivine condition.

## 2. Quote from Krivine storage without numeral operations

The reader from [Krivine storage ⇒ adequacy](../tronci_krivine_storage_implies_adequacy/README.md) does not require a numeral system.

1. **Justify the observer.** The reader tests storage on [marked, open presentations](Submission/KTwin.lean#L178-L195). It uses `var 0` as the continuation, although `0` need not be fresh. [The continuation lemma](Support/TronciKrivine.lean#L76-L112) starts with a genuinely fresh `f` and abstracts it in the substitution images. For each `θ` it gives contexts `u` chosen **before** the continuation `K`, with `O θ K ≻ K (τₙ.subst (fun i => (u i).inst K))` for every `K`. Now `K = var 0` is legal even if that name occurs in `θ` or `τₙ`.
2. **Read and re-encode.** Given only `O` and its closedness, [`KRead.reader`](Submission/KReader.lean#L10-L27) supplies one `Q₀` in the β-quotient `V` before quantifying over the term and template. Templates and runs prove `Q₀ ⊙ v (d n) = Quote.text (d n)`; they are not program inputs. The reader already normalizes its partial syntax. [`Tree.recode_eq`](Submission/Recode.lean#L77) converts the resulting binary tree to the required code. It uses [Church successor for syntax indices](Submission/Recode.lean#L14-L27), not a successor for `d`.
3. **Close once, then transport.** [`close₁`](Submission/Algebra.lean#L23-L35) chooses a representative of the composite β-class and substitutes the identity for its free variables. This gives one closed `Q : Term` before choosing `n` or `θ`. Since `dₙ` and its code are closed, `Q dₙ =β syntaxCode(dₙ)`. For an arbitrary presentation, [`Conv.map`](Support/Tronci.lean#L304) with `Beta.appR Q` gives `Q θ =β Q dₙ`; transitivity finishes. The proof uses classical choice and does not extract an executable Lean evaluator.

## 3. Store the program reconstructed from a quotation

[`Storage.storage_of_quoter`](Submission/StoreTree.lean#L100-L113) builds `Storage.fromQuoter Q`. The [tree traversal](Submission/StoreTree.lean#L89-L95) delivers exactly `f (payload (d n))` by head reduction on every presentation. The [payload](Submission/Environment.lean#L98-L103) is fixed, closed and convertible to `dₙ`; it need not itself be normal.

This direction also appears in [proper storage ⇔ quotation](../tronci_storage_iff_quotation/README.md). The [diagonal check](notes/adversarial-proofs/Checks.lean#L123) exhibits a family with all three properties but neither a λ-enumerator nor a successor.

## Proof and verification

From the repository root:

```sh
ws=targets/open-type-theory/sb_storage_equivalences
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect ba092d8e2dcaba95e1930414f18cfec8692a895fa93eb9a674ec0b079254a5b4 "$ws"
bash "$ws/notes/adversarial-proofs/check.sh"
```

The pinned judge **ACCEPTED** the [submission](Submission.lean) against the [challenge](Challenge.lean) on 2026-12-13 UTC (statement comparison, permitted axioms, Lean default and NanoDa). The last command separately runs the import audit and six [adversarial proofs](notes/adversarial-proofs/Checks.lean) on a temporary copy. The judge does not import them.

The [shared proof library](../shared/Proofs/Tronci/Submission/) is canonical; `Submission/` contains physical copies maintained by [sync.sh](../shared/Proofs/sync.sh). See the [research notes](notes/research.md) and [independent review](independent-review.md).
