# Proper storage without λ-enumeration

**An injective family of closed β-normal terms can have proper storage but no λ-enumerator.** The [submission](Submission.lean) imports the [shared proof](Submission/StorageWithoutEnumeration.lean).

```lean
theorem sb_storage_without_enumeration :
    ∃ d : Nat → Term, IsNormalFamily d ∧ HasStorageOperator d ∧ ¬ LambdaEnumerable d
```

This is a project witness, not a claim from Statman–Barendregt. `LambdaEnumerable` uses the λ-term side of [their Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.pdf): one closed term must hit exactly the family's β-classes on step-first Church inputs. Repeated outputs and any order are allowed. Proper storage is Nour’s [§3.1](https://arxiv.org/html/0905.0574#S3.SS1) condition, including open presentations and a fixed closed payload per class. See [the trusted definitions](Support/StatmanBarendregt.lean).

## 1. Choose one numeral from each pair

List all finite λ-term expressions as `Eᵢ`. Put `dᵢ = church (2i+1)` if `Eᵢ` ever outputs something convertible to `church (2i)` on a Church input; otherwise put `dᵢ = church (2i)`. Disjoint pairs make the family injective. The choice is classical; the proof does not hide a computable enumeration in the construction.

## 2. Inherit storage and rule out each candidate

The [proper Church operator](Submission/Church.lean) stores every numeral in the ambient Church family. Restrict it to the chosen indices; the operator need not recognize membership in the subfamily. In the odd-selection case `Eᵢ` has an output outside the family. In the even-selection case it misses `dᵢ`. This argument comes from [`beyondNumeralSystems`](../sb_storage_equivalences/notes/adversarial-proofs/Checks.lean#L123); the judged proof needs only the proper-storage clause and uses the Church operator directly.

## Proof and verification

The pinned judge **ACCEPTED** the submission on 2026-12-14 UTC: [statement comparison](Challenge.lean), permitted axioms, Lean and NanoDa all passed. The [independent review](independent-review.md) replayed the judgment and tested alternative enumerators. From the repository root:

```bash
bash targets/judge.sh --expect bee67fd82751f245f4202ca2f31f970dc67b60caa94ec0d5f95e5d7da46254b7 targets/open-type-theory/sb_storage_without_enumeration
```
