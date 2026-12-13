# Statement review: `Support.TronciQuote`

**2026-12-13 UTC · Verdict: PASS.** [TronciQuote.lean](../shared/Support/TronciQuote.lean) and the three challenges below faithfully express the intended extensions of Tronci’s conjecture. I found no discrepancy requiring a change to the trusted definitions. This review checks the **statements**, not proofs of the extensions. All three submissions were still starters at review time. For the later accepted proofs and current source manifests, see the [post-cleanup verification](tronci.md#shared-proof-modules-and-post-cleanup-verification).

## Common hypotheses

[Karim Nour, §§2.1 and 3.1 (1997)](https://arxiv.org/html/0905.0574#S3.SS1) requires a sequence of distinct closed β-normal terms, a closed successor and a closed zero test. [`IsNormalFamily`](../shared/Support/TronciQuote.lean#L46) retains just the sequence conditions. None of the three targets assumes a zero test; only (b) assumes a successor. Normality is for β alone, not βη.

All three reuse [Nour’s proper storage condition](../shared/Support/Tronci.lean#L164). One closed operator `O` works for the family. For each `n` there is one closed `τₙ =β dₙ` such that, for **every** `θ =β dₙ` and fresh `f`, `O θ f` head-reduces to `f τₙ`. The input may be open. The payload must be the same syntax each time, modulo α, but need not be normal. Neither mere β-conversion of the result nor Krivine’s variant with substituted open representatives is being used.

## (a) [Proper storage implies a Church discriminator](../tronci_storage_implies_discriminator/Challenge.lean)

[Statman–Barendregt (2005), Definitions 1, 10, 16 and 17(iii)](https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf) use β-conversion for equality. One `Δ` must return `T` on equal inputs and `F` on unequal inputs. The paper states this for a recursively enumerable, β-closed set of closed terms. The project takes the **equations** without assuming recursive enumerability; it does not invoke Theorem 20 outside its hypotheses.

[`IsDiscriminator`](../shared/Support/TronciQuote.lean#L65) tests `m = n` in the specification, but the λ-term receives only `dₘ` and `dₙ`. By uniqueness of β-normal forms and injectivity, `dₘ =β dₙ` iff `m = n`. `isDiscriminator_iff` then extends the equations to the β-closure of the range among closed terms. This is one uniform test, not a separate separator for each pair.

## (b) [Successor and proper storage imply full adequacy](../tronci_storage_successor_implies_full_adequacy/Challenge.lean)

Statman–Barendregt Definition 9 asks for combinators generating and operating on a set. The challenge fixes the **given order**: with `O = d₀` and the supplied successor `S`, we have `Sⁿ O =β dₙ`. [`fullAdequacy_iff_iter`](../shared/Support/TronciQuote.lean#L109) verifies the predecessor and zero-test equations for these iterates. No equation is imposed on `P d₀`.

The conclusion really does require both operations. The imported `IsAdequate d` alone means only that a predecessor exists, since Nour starts with a numeral system that already has a zero test. Under this challenge’s family and successor hypotheses, its conclusion is equivalent to `IsNumeralSystem d ∧ IsAdequate d`.

## (c) [Proper storage iff uniform quotation](../tronci_storage_iff_quotation/Challenge.lean)

This is a project extension, not a theorem attributed to either paper. [`IsQuoter`](../shared/Support/TronciQuote.lean#L184) requires one closed `Q` per family with `Q θ =β ⌜dₙ⌝` for every `θ =β dₙ`. The [Church-encoded de Bruijn tree](../shared/Support/TronciQuote.lean#L127) is closed, β-normal and injective even modulo β. Thus the equation entails actual β-reduction to the code of the input’s normal form. It does not specify a head-reduction strategy for quotation.

The distinction from the [accepted proof’s comparison of stored terms](../tronci_storage_implies_adequacy/Submission/Observed.lean#L56) matters. For example, `churchSucc (church 0) =β church 1`, but their codes are **not** β-convertible: the former term contains a redex. Comparing codes of fixed `τₙ` therefore does not by itself establish quotation of `dₙ`. Quoting the raw presentation `θ` would instead be impossible, as `not_quote_raw` shows.

## Verification

- Additional Lean checks in scratch confirmed that the discriminator equations extend to open presentations and that allowing an open discriminator would not change existence: substitute `d₀` for its free variables. They also confirmed the two adequacy formulations above and the reduction characterization of quotation.
- The same Church family satisfies all the hypotheses of (a) and (b) and both sides of (c), using [`church_hasStorageOperator`](../tronci_adequacy_implies_storage/Submission/Church.lean#L114) and [`church_quoter`](../shared/Support/TronciQuote.lean#L205). The audited lemmas used only `propext`, `Classical.choice` and `Quot.sound` or no axioms.
- `judge.sh --check` returned `CHECKED` for all three pinned scratch copies. Each challenge exported and the comparator rejected its incomplete starter for `sorryAx`. This is the expected negative control, **not** proof acceptance.

Reviewed `TronciQuote.lean` SHA-256: `dc47726aa69d570512a31f230d3d57a7af9b944357c06fffc6490827a33a975e`.

To repeat these **starter-rejection** checks from the repository root, use scratch copies: `--check` overwrites `.judge/` in the workspace it checks. For proof acceptance instead, use the [pinned judge commands in the proof notes](tronci.md#rejudge-the-synced-submissions).

```bash
(
  set -eu
  base=targets/open-type-theory
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  while read -r target pin; do
    mkdir "$tmp/$target"
    cp -rL "$base/$target"/{Challenge.lean,config.json,Support} "$tmp/$target/"
    bash targets/judge.sh --check --expect "$pin" "$tmp/$target"
  done <<'EOF'
tronci_storage_implies_discriminator aaa53d7e0c5ae4cc09b399f39dcb429c9026f4c587e28f278a6f0558318adf69
tronci_storage_successor_implies_full_adequacy 5f9e73dcddb7de91d9f2d89d666848bfe50f37e979976c7077dc9a99fba7dd0f
tronci_storage_iff_quotation d6cae7b0e4056deb117199283e3a5be8fe3674c1307d72235df7dd2915450171
EOF
)
```
