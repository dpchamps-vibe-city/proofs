# Storage equivalences

**For every family of distinct closed β-normal terms, the existence of a proper storage operator, the existence of a Krivine storage operator, and the existence of a uniform quotation are the same property.** This is a project extension of the accepted `tronci_storage_iff_quotation` and `tronci_krivine_storage_implies_adequacy` targets, not a literature problem: it compares existence, not equality of operators (Nour 1997 §3.1; *On Storage Operators* §§3–5).

```lean
theorem sb_storage_equivalences :
    ∀ d : Nat → Term, IsNormalFamily d →
      (HasStorageOperator d ↔ HasKrivineStorageOperator d) ∧
      (HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q)
```

## Definitions

All trusted definitions live in [`Support/StatmanBarendregt.lean`](Support/StatmanBarendregt.lean) and its imports.

* A **normal family** ([`IsNormalFamily`](Support/TronciQuote.lean)) is a sequence of terms, each β-normal form, closed, with all indices distinct as terms (and hence pairwise non-convertible).
* **Proper storage** ([`IsStorageOperator`](Support/Tronci.lean), Nour 1997 §3.1): one closed operator `O` with, for each `n`, a fixed **closed** representative `τₙ =β dₙ` such that `O θ f ≻ f τₙ` for every presentation `θ =β dₙ`, with `f` fresh.
* **Krivine storage** ([`IsKrivineStorageOperator`](Support/TronciKrivine.lean), Nour 1997 §3.1 remark; *On Storage Operators* §§3–4): same shape, but the representative `τₙ =β dₙ` may be **open**, and for each presentation `θ =β dₙ` the output is `f (σ(τₙ))` for some substitution `σ`.
* **Uniform quotation** ([`IsQuoter`](Support/TronciQuote.lean)): one closed `Q` with `Q θ =β code(dₙ)` for every presentation `θ =β dₙ`, where `code(t) = syntaxCode(t)` is the fixed Church-encoded syntax tree of the numeral `dₙ` — the code of the normal form, not of the presentation or of the template.

No successor, zero test or enumeration is required in any of the three predicates. The target makes no claim about equality of the operators or about efficiency of the algorithms hidden inside the existence proofs.

## Proof idea

The three existence predicates coincide on normal families:

* **Proper ⇒ Krivine.** A proper representative is closed, so the identity substitution witnesses the Krivine condition (`HasStorageOperator.krivine`, `Support.TronciKrivine`).
* **Krivine ⇒ quotation.** The KRead reader ([`Submission/KReader.lean`](Submission/KReader.lean), from the accepted Krivine-storage-implies-adequacy proof) turns an operator `O` and its Krivine representatives (`τ =β dₙ`) into a machine program `Q₀` with `Q₀ dₙ = Quote.text(dₙ)`, where `Quote.text(t)` is the reader's binary-word encoding of the syntax of `t`. [Re-encoding](Submission/Recode.lean) converts the reader's tree to the fixed Church syntax code: `recode ⊙ text t = v (syntaxCode(t))`. Folding the two stages (`fn 1 (val Tree.recode ◇ (val Q₀ ◇ arg 0))`) and closing the result once per closure (`close₁`, `Submission/Algebra.lean`) yields a closed term `Q` with `Q dₙ =β syntaxCode(dₙ)`. Transporting along `θ =β dₙ` (`applyConv`/kernel β-conversion) gives `Q θ =β syntaxCode(dₙ)` for every presentation.
* **Quotation ⇒ proper.** The accepted quotation⇒storage construction (`Storage.storage_of_quoter`, `Submission/StoreTree.lean` from the accepted storage-iff-quotation proof) builds a proper storage operator `fromQuoter Q` from any quoter `Q`.
* **Krivine ⇒ proper.** Chain the two steps: Krivine ⇒ quotation, then quotation ⇒ proper.
* **Proper ⇒ Krivine.** Directly (above).

Together: `(HasStorageOperator d ↔ HasKrivineStorageOperator d)` and, since proper storage also gives the quotation, `(HasKrivineStorageOperator d ↔ ∃ Q, IsQuoter d Q)` — the latter with the reverse direction also via quotation ⇒ proper ⇒ Krivine.

The main file `Submission.lean` assembles the four implications. Nothing new about storage, quotation or the reader is proved there: the machinery is the accepted library from `shared/Proofs/Tronci/Submission/` (synced into `Submission/`), and the only new code is the assembly — the `fn 1`-stage quoter built from the reader's word out of `Q₀`, closed by `close₁`, and transported to presentation `θ`.

## Citations vs. mechanized claims

* Nour, *Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés*, RAIRO 31(6) (1997), §3.1, and *On Storage Operators*, §§3–5: the definitions of proper and Krivine storage (transcribed in the trusted `Support/Tronci.lean` and `Support/TronciKrivine.lean`).
* Statman & Barendregt (2005), Def. 6 and Def. 17(iii): target definitions of separator/discriminator, not required here. (Quotation, not Def. 6, is the right notion for *uniform* normal-form output.)
* The reader, the re-encoder and the `close₁`/tree machinery are project constructions (accept no literature claim). The `storage_of_quoter` construction is the accepted proof from `tronci_storage_iff_quotation`.
* The Lean proof mechanizes the equivalence of *existence* for normal families. It does not give an algorithm to recover the normal form from an operator in practice beyond the programs it constructs (the quoter exists as a β-class; no predecessor, zero test or enumeration is used).

## Verification

From the repository root:

```sh
bash targets/lean.sh targets/open-type-theory/sb_storage_equivalences
bash targets/judge.sh --expect ba092d8e2dcaba95e1930414f18cfec8692a895fa93eb9a674ec0b079254a5b4 targets/open-type-theory/sb_storage_equivalences
```

The pinned judge accepted `sb_storage_equivalences` on 2026-12-13 UTC (statement comparison, permitted-axiom check, Lean default and NanoDa all passed). Workspaces share the canonical proof library in `shared/Proofs/Tronci/Submission/`; `Submission/` files are physical copies, refreshed by `bash targets/open-type-theory/shared/Proofs/sync.sh`.

See [`notes/research.md`](notes/research.md) for the working log.
