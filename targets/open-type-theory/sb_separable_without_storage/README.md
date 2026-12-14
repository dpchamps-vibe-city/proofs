# Separability without proper storage

**An infinite family of distinct closed β-normal terms can admit a single closed program returning each term’s Church index, yet have no proper storage operator.**

The judge checks one declaration, imported by [Submission.lean](Submission.lean) from [SeparableWithoutStorage.lean](Submission/SeparableWithoutStorage.lean):

```lean
theorem sb_separable_without_storage :
    ∃ d : Nat → Term, IsNormalFamily d ∧ Separable d ∧ ¬ HasStorageOperator d
```

## Definitions and scope

[Statman–Barendregt, Definition 6](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L140) asks for a definable injection into the Church numerals modulo β. The [Lean definition](Support/StatmanBarendregt.lean#L145) allows any injective labels, but here the label of `dᵢ` is `i` itself. By `isSeparator_iff` this works on the entire β-closure among closed terms.

[Proper storage](Support/Tronci.lean#L164) requires one closed `O` and, for each `i`, a fixed closed `τᵢ =β dᵢ` such that `O θ f` head-reduces to `f τᵢ` for **every** presentation `θ =β dᵢ`, even open ones, and every fresh variable `f`. The syntax of `τᵢ` cannot depend on `θ`, but need not be normal. This is [Nour’s §3.1 condition](../sources/nour-arxiv-0905.0574.txt#L283) without assuming numeral-system operations.

This project result strengthens [the δ-without-storage witness](../sb_delta_without_storage/README.md). It does not assume the [λ-enumerator of Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237). The source definitions are the reference for the predicates; no classification theorem from the literature is assumed.

## 1. Separate every selection by the same projection

Use [Church pairs and step-first numerals](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L26). Row `i` offers two closed β-normal forms:

```text
sᵢ = λk.k cᵢ (λx.x)          tᵢ = λk.k cᵢ (λx y.x y).
```

Select one term per row. The choice of payload is invisible to `D = λx.x T`, where `T = λa b.a`:

```text
D (λk.k cᵢ p)  →  (λk.k cᵢ p) T  →  T cᵢ p  →  (λb.cᵢ) p  →  cᵢ.
```

[`Tagged.family` and `Tagged.project`](Submission/TaggedIdentity.lean) establish normality, closedness, injectivity and the inner projection. [`Tagged.separator`](Submission/SeparableWithoutStorage.lean) supplies the closed `D` and identity labelling before any diagonal choice.

## 2. Show that every operator misses a column in each row

The payloads differ by η-expansion, **not** β-conversion. Suppose a candidate stores both terms in one row. Run it on `tᵢ` and two presentations of `sᵢ` whose payloads are `λx.(λ_.x) T` and `λx.(λ_.x) F`. Both presentations reduce to `sᵢ`, so they must deliver identical arguments to `f`.

[`EtaStorage.Marked`](Submission/EtaStorage.lean) tracks all three runs through substitution. Whenever the expanded payload consumes an argument, each marked run contracts its dummy redex instead. An unused marker would leave different syntax (`T` versus `F`) in the two answers. Thus their agreement forces the expanded run to give the same answer too (`Marked.output`). That answer would be convertible to both `sᵢ` and `tᵢ`, impossible for [distinct β-normal forms](Support/Tronci.lean#L518). This is [`Tagged.missed`](Submission/TaggedIdentity.lean#L63).

## 3. Choose the missed column

[List all finite terms](Submission/TermListing.lean) as `O₀,O₁,…`. At row `i`, choose a column missed by `Oᵢ`. The selection is classical; no λ-program for it is needed. Every closed candidate occurs somewhere on the list. If it stored the family, [the continuation form of storage](Support/Tronci.lean#L389) would give precisely the pointwise property it fails at that row. Step 1 still separates the resulting family.

## Proof and verification

[Challenge.lean](Challenge.lean) · [Proof](Submission/SeparableWithoutStorage.lean) · [Research notes](notes/research.md)

On 2026-12-14 UTC the pinned judge **ACCEPTED** `sb_separable_without_storage`. Statement comparison, the permitted-axiom check (`propext`, `Quot.sound`, `Classical.choice`), the Lean default kernel and NanoDa all passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_separable_without_storage
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 9dd24c726a1f17ebfcb909152db5364a8eb3ba40a985403e4df2bd2d323d0bc4 "$ws"
```
