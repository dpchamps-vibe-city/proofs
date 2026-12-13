# First independent review: `tronci_storage_iff_quotation`

- **Reviewer:** Claude (Fable 5.2), in a session separate from the proving agent. I contributed nothing to the statement or to the proof as first accepted. The addendum discloses my part in the later cleanup.
- **Date:** 2026-12-13 UTC (2026-12-12 local).
- **Stance:** adversarial. Each check below is an attempt to break the claim.
- **Sibling records:** [`tronci_storage_implies_discriminator`](../tronci_storage_implies_discriminator/first-independent-review.md), [`tronci_storage_successor_implies_full_adequacy`](../tronci_storage_successor_implies_full_adequacy/first-independent-review.md).
- **Status:** re-certified on 2026-12-13 after the helper-module cleanup. The body describes the proof as first accepted. The [addendum](#addendum-re-certification-after-the-helper-module-cleanup) gives the current source manifest.

> **Post-cleanup note (2026-12-13 UTC):** The certification below covers the original source manifest. The pinned judge accepted the [synced 27-module submission](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification); that run is not a new independent certification. Follow-up notes below distinguish resolved findings from the original observations.

## Claim under review

> In the pure untyped λ-calculus, an injective family of closed β-normal terms has a proper storage operator if and only if it has a uniform quoter: one closed `Q` with `Q θ =β ⌜dₙ⌝` for every `θ =β dₙ`, where `⌜t⌝` is a fixed Church-encoded syntax tree of `t`.

Formally, in [`Submission.lean`](Submission.lean):

```lean
theorem tronci_storage_iff_quotation :
    ∀ d : Nat → Term, IsNormalFamily d → (HasStorageOperator d ↔ ∃ Q, IsQuoter d Q)
```

All definitions come from the trusted files [`Support/Tronci.lean`](../shared/Support/Tronci.lean) and [`Support/TronciQuote.lean`](../shared/Support/TronciQuote.lean).

## Certification

**Certified. I could not break it.**

For the files identified under [Artifacts reviewed](#artifacts-reviewed), I certify that:

1. The acceptance reproduces from sources on a clean copy, and the fresh `report.json` is byte-identical to the one in the workspace.
2. The judged statement is the `Challenge.lean` statement, and it mentions only trusted and core constants.
3. The proof depends on `propext`, `Classical.choice` and `Quot.sound` and nothing else. No proof file contains `sorry`, an extra axiom, `unsafe`, `native_decide`, `opaque`, `partial`, `set_option`, a macro or an elaborator.
4. The judge rejects the unsolved starter and the four cheats I tried.
5. The trusted definitions are sound for their purpose, the hypotheses are satisfiable, and neither side of the equivalence is automatic.
6. I read all 27 helper modules and found no step that leans on a weakness of a definition.

Not certified: the Lean kernel, NanoDa and the comparator themselves; novelty or priority ([§5](#5-literature)); and the published results behind [finding 3](#3-low--no-machine-checked-family-on-which-both-sides-fail), which are not in Lean.

For the result to be wrong, one of these would have to hold:

1. Both the Lean kernel and NanoDa accept an invalid proof, or the export and comparison tooling has a fault my negative controls did not reach.
2. A trusted definition differs from the intended notion in a way that the proving agent, the [statement review](../notes/tronci-quote-review.md) and I all missed.

I consider both unlikely. For this target the second is a judgement about two project definitions, `syntaxCode` and `IsQuoter`, which have no published source to compare against.

## Artifacts reviewed

| Item | Value |
|---|---|
| Proof | `Submission.lean` plus 27 modules in [`Submission/`](Submission/) (28 files, 2,885 lines) |
| Source manifest | `a55b56cedb0775aed21a8a6554fc9584143eb9f71f07f2e98e45284e44168fd0` |
| Trusted-input digest (`judge.sh --pin`) | `d6cae7b0e4056deb117199283e3a5be8fe3674c1307d72235df7dd2915450171` |
| `Challenge.lean` | `5fd08a6cfb3a8a6f631f36096f7e9ec09b5b60b31cf053de3663e79476e00fb9` |
| `config.json` | `bc73bc68bcbc2fee75eaa56a19391cebef2ca2cb1ad084b7fe33a47c5fcb62bd` |
| `Support/TronciQuote.lean` | `dc47726aa69d570512a31f230d3d57a7af9b944357c06fffc6490827a33a975e` |
| `Support/Tronci.lean` | `f4c41ab33797384f24169942d62667df6d732db6cb0826f1f2d06013d223569a` |
| `.judge/report.json` | `208446c2d35323e6c9384651fbd54e5927bd6575283be56d4bca0594edb94a86` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Judge image | `proof-harness:numerics-v1`, id `sha256:ec78ee06ecc93ae8f68055f3555326f8a3899e806e3cf858243af887e273614a` |

The source manifest is `(export LC_ALL=C; cd "$ws" && sha256sum Submission.lean Submission/*.lean | sha256sum)`. It was the same at the start and at the end of the review.

Also read: the [proving notes](../notes/tronci.md#extension-c-proper-storage-iff-uniform-quotation), the [statement review](../notes/tronci-quote-review.md), [`notes/scratch/tronci_quotation.py`](../notes/scratch/tronci_quotation.py) and [`targets/judge.sh`](../../judge.sh). All checks ran on scratch copies. I changed nothing in the workspace except to add this file.

## 1. Findings

None of these affects the verdict.

### 1. Medium — The helper modules have forked

> **Resolved for (a), (b), (c) and the calibration.** Option A below was adopted: [the sync script](../shared/Proofs/sync.sh) gives each workspace exactly its import closure from [the canonical library](../shared/Proofs/Tronci/Submission/). The judge was not changed, and the original conjecture's 44-module proof and reviews remain separate. The measurements, scratch tests and recommendations below describe the pre-cleanup state, not the active layout.

**Resolved on 2026-12-13 for four of the five workspaces.** See the [addendum](#addendum-re-certification-after-the-helper-module-cleanup). The text below is the finding as first written.

This finding covers all five Tronci workspaces. It is recorded here because this workspace's modules are the base of the proposed single set.

**State.**

| Workspace | Modules | Lines |
|---|---|---|
| `tronci_storage_implies_adequacy` (original conjecture) | 44 | 6,096 |
| `tronci_adequacy_implies_storage` (calibration) | 2 | 225 |
| `tronci_storage_implies_discriminator` (a) | 20 | 2,202 |
| `tronci_storage_successor_implies_full_adequacy` (b) | 21 | 2,239 |
| `tronci_storage_iff_quotation` (c) | 27 | 2,868 |
| **Total** | **114** | **13,630** |

- There are 55 module names. Twenty-two occur in more than one workspace and 19 of those have diverged.
- (b) is (a)'s 20 modules byte-for-byte plus `Predecessor.lean`.
- This workspace repeats 17 of those byte-for-byte, has a third version of `Algebra.lean` (`close₁` in place of `close₂`), goes back to the original `Standard.lean`, copies `Meter.reader` out of (a)'s `Discriminator.lean` into its own `Reader.lean`, and carries a cut-down copy of the calibration's `Church.lean`.
- All 17 module names that the original workspace shares with (a) have different content there.
- `Recode.lean` names two unrelated modules, one in the original workspace and one here.

**Why it matters.**

1. The forks cannot be combined by import. Every fork declares the same fully qualified names (`Tronci.Machine.*`, `Tronci.Queries.*`). A later target that needs both `discriminatorFor` and `quoterFor` has to copy and merge again.
2. Fixes and reviews do not carry over. A review certifies one source manifest.
3. Trimming breaks reuse. The sanity checks of (a) and (b) could not be rebuilt directly because a trimmed copy had lost a lemma that a sibling file needed.

**Tested cleanup.** I assembled one module set in scratch and ran the pinned judge on scratch copies of all five workspaces, each with that same set as `Submission/`.

| Target | Pinned digest | Verdict with the single set |
|---|---|---|
| original conjecture | `04aa9cd6…314663` | **ACCEPTED**, with a new 13-line `Submission.lean` |
| calibration | `302d9012…2c9049` | **ACCEPTED**, `Submission.lean` unchanged |
| (a) | `aaa53d7e…8adf69` | **ACCEPTED**, `Submission.lean` unchanged |
| (b) | `5f9e73dc…a7dd0f` | **ACCEPTED**, `Submission.lean` unchanged |
| (c) | `d6cae7b0…450171` | **ACCEPTED**, `Submission.lean` unchanged |

The set is 30 modules and 2,989 lines. It replaces 13,630 lines. It is this workspace's 27 modules with these changes:

1. `Algebra.lean`: keep `close₁` and restore `close₂` from (a).
2. `Reader.lean`: drop the unneeded `import Support.TronciQuote`.
3. New `Equality.lean` (69 lines): `equalityFor` and `search`. These are the discriminator construction and the successor search, stated with `Support.Tronci` predicates only, so the original conjecture's workspace can import them.
4. `Discriminator.lean` (15 lines) and `Predecessor.lean` (13 lines) become restatements of those two with the `TronciQuote` predicates.
5. `Church.lean`: the calibration's version with `open₂` made public. This keeps `church_storage`, which this workspace's copy dropped.
6. Optional `Checks.lean`: the sanity checks of the three reviews. No `Submission.lean` imports it. It compiles in every workspace.

The original conjecture's proof becomes:

```lean
theorem tronci_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d := by
  rintro d hd ⟨O, ho⟩
  obtain ⟨Δ, -, test⟩ := Machine.equalityFor O
  obtain ⟨S, hs⟩ := hd.successor
  exact Machine.search (test d hd.normal hd.closed hd.distinct ho) hd.closed hs
```

**How to share the files.**

- Symlinks do not work today. I tested it: the judge rejects a workspace whose `Submission/*.lean` are symlinks (`submission_build_or_export`, file not found). [`judge.sh`](../../judge.sh#L191) copies `Submission` without `-L`, while `Support` is copied with `-L`.
- **Option A, no change to the judge.** One canonical directory, for example `shared/Proofs/Tronci/`, and physical copies in each workspace made by a sync script, with a guard that fails when a copy differs. This is what I tested.
- **Option B, one flag in the judge.** Add `-L` to that `copy_lean` call so that `Submission/*.lean` can be symlinks, as `Support/*.lean` already are. The pinned digests do not cover `judge.sh` or `Submission/`, so no digest changes. This is a change to a trusted tool and is the maintainer's decision.

**Recommended order.**

1. Commit the current accepted state first. The three new workspaces are untracked, so an in-place cleanup has no undo otherwise.
2. Unify (a), (b), (c) and the calibration on the single set. Their `Submission.lean` files do not change.
3. Decide separately whether to re-base the original conjecture. Its two independent reviews and `notes/modules.md` identify the 44-module proof by manifest, so either keep that proof as the historical record or mark those documents as describing it.
4. Re-run the five pinned judges and record the new source manifests in these reviews.
5. For later targets, add modules to the shared set instead of trimming a copy. [`skills/ott-prove/SKILL.md`](../../../skills/ott-prove/SKILL.md) forbids a prover from editing other workspaces, so the cleanup is a maintainer step between proving tasks, and the skill needs a sentence saying where shared proof modules live.

The tested set (manifest of its 31 files, `Checks.lean` included: `85dce24c5fc417b8b2539612ead037446e0940174f4a83f649e4160aa1b330c3`) was applied unchanged. It is now [`shared/Proofs/Tronci/Submission/`](../shared/Proofs/Tronci/Submission/).

### 2. Low — The Lean sanity checks cited in the notes are not in the tree

> **Resolved.** `quoter_roundTrip`, `payload_code_differs` and `normalize_recode` are in the [canonical sanity suite](../shared/Proofs/Tronci/Submission/Checks.lean). The suite is standalone and is not imported by any judged submission.

**Resolved on 2026-12-13.** See the [addendum](#addendum-re-certification-after-the-helper-module-cleanup).

The notes cite a scratch Lean check that goes from `church_quoter` to a storage operator and back to a quoter, and that shows the payload's code differs from the numeral's. It is not in the tree. It rebuilds in this workspace as it stands; the theorems are in the [appendix](#appendix-the-rebuilt-sanity-checks). **Suggested fix:** keep them as `Submission/Checks.lean`, which `Submission.lean` does not import.

### 3. Low — No machine-checked family on which both sides fail

> **Not addressed by the cleanup.** The new sanity suite checks positive examples and the distinction between payload and numeral codes; it does not formalize one of the negative examples below.

An equivalence is only informative if both sides can be false. That they can rests on published results that are not in Lean:

- `λx.x` and `λx.λy.x y` are distinct closed β-normal forms with the same βη-normal form, so no combinator separates them (Böhm's theorem as stated in Statman–Barendregt 2005, Thm 2). A quoter for a family containing both would separate them by comparing codes.
- Nour's `aₙ = λx₁…λxₙ.I` has no zero test (Nour 1997b, Thm 2). A quoter would give one.

So these normal families have neither a quoter nor, by this theorem, a proper storage operator. Formalizing one witness needs βη-confluence or Nour's argument. I would not block on it.

### 4. Low — Stale status text

> **Documentation updated.** The catalogue records acceptance, and the statement review now runs `--check` on scratch copies. The pinned `Challenge.lean` header was intentionally left unchanged.

- At review time, the local `CATALOGUE.md` still said "Formalized, proofs pending" under "Extensions of the accepted storage result".
- The original "repeat the checks" block of the [statement review](../notes/tronci-quote-review.md) used `judge.sh --check` on the live workspace. Running it there would replace the ACCEPTED `.judge/report.json` with the starter's failure report.
- The `Challenge.lean` header says "OPEN as a project extension". It is a trusted input; editing it would change the pinned digest, so leave it.

### 5. Informational — The proof gives more than the statement

I confirmed each of these by compiling a direct use ([appendix](#appendix-the-rebuilt-sanity-checks)).

- Neither direction uses injectivity.
- Storage ⇒ quoter needs normal and closed terms. Quoter ⇒ storage needs closed terms only.
- `Machine.quoterFor (O)` chooses `Q` **before** the family. One quoter serves every family of closed normal terms stored by `O`.

## 2. Verification performed

| Check | Result |
|---|---|
| Trusted-input digest equals the documented pin | PASS |
| Clean-copy pinned judge run, no cached `.olean` or `.judge/` | **ACCEPTED** |
| Lean default kernel and NanoDa; statement comparison; axiom check | PASS |
| Fresh `report.json` byte-identical to the workspace's | PASS |
| Build log empty | PASS |
| Unsolved starter rejected (`judge.sh --check`) | CHECKED |
| Statement text of `Submission.lean` equals `Challenge.lean` | PASS |
| Constants in the statement's definitional closure that come from `Submission.*` | none of 99 |
| `Submission.*` declarations placed directly in `Tronci` or the root namespace | only the target theorem |
| Axioms in the dependency closure of the target | `propext`, `Classical.choice`, `Quot.sound` |
| Unsafe, opaque or non-safe submission constants in the closure | none |
| Source scan for `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `implemented_by`, `set_option`, `macro`, `elab`, `syntax`, `#eval`, `decide` | none |
| Declarations unreachable from the target | 5 of 452: two `rfl` simp lemmas and three short leftovers (`eval0`, `sapp`, `tc`, `fc`, `StdRed.to_var`) |
| `tronci_quotation.py` rerun | `337 closed normal terms, 1011 traces, developments 5 to 23`, as the notes say |
| Sanity checks cited in the notes | rebuilt, PASS |
| All 48 relative links and 9 line anchors in `notes/tronci.md` and the statement review | resolve to the named declarations |

**Negative controls.** Each ran through the pinned judge on a scratch copy.

| Cheat | Verdict |
|---|---|
| Local predicates named `IsQuoter` and `HasStorageOperator`, trivially true, so the statement prints identically | REJECTED (`compare_statements`) |
| One extra axiom stating the theorem | REJECTED (`check_axioms`) |
| Only the forward implication, stated with `→` | REJECTED (`compare_statements`) |
| `IsQuoter` weakened inside `Support/TronciQuote.lean` | judge refused to run (trusted-input digest changed) |

The experiment script is supporting evidence only. It tests the handler idea and the normalization strategy on small terms, not the Lean constructions.

## 3. The statement

| Definition | Source | Assessment |
|---|---|---|
| [`IsStorageOperator`](../shared/Support/Tronci.lean#L164) | Nour 1997a, §3.1 | One closed `O`; for each `n` one **closed** `τₙ =β dₙ`; for **every** `θ =β dₙ`, open ones included, actual head reduction `O θ f ≻ f τₙ`. This is proper storage, not the variant with a substitution. |
| [`IsNormalFamily`](../shared/Support/TronciQuote.lean#L46) | Nour 1997a, §3.1 | Normal, closed, injective. |
| [`syntaxCode`](../shared/Support/TronciQuote.lean#L137) | project definition | Fold encoding of the de Bruijn tree under three binders, with indices as Church numerals. Proved closed, β-normal, injective, and injective modulo β (`syntaxCode_conv_iff`). |
| [`IsQuoter`](../shared/Support/TronciQuote.lean#L184) | project definition | One closed `Q` with `Q θ =β ⌜dₙ⌝` for every `θ =β dₙ`. By the trusted `isQuoter_iff` this is the same as `Q dₙ =β ⌜dₙ⌝` for all `n`. |

**The right thing is quoted.** The quoter must return the code of the normal form `dₙ`. It is not asked for the code of `θ`, which is impossible even on one β-class (`not_quote_raw`), nor for the code of the stored `τₙ`, which may contain redexes.

**Not too weak.** `syntaxCode` separates any two different terms even up to β, so a quoter determines `dₙ` exactly. `Conv` is β alone; there is no η.

**Not vacuous.** The trusted Church quoter gives a storage operator, which gives back one quoter for every `church ∘ g` ([appendix](#appendix-the-rebuilt-sanity-checks)).

**Looked for and not found.** A code that is not injective; a quoter allowed to depend on `n`; an open `Q`; an η step in `Conv`; a storage definition that only asks for β-conversion; a difference between `Challenge.lean` and `Submission.lean`.

## 4. The proof

### Storage ⇒ quoter

Route: the reader of sibling (a), then `normalize`, then `recode`. `Q θ = recode (normalize (R θ))`, closed by `close₁`. Here `[t]` is the reader's binary-word code of `t`.

| Possible failure | Result |
|---|---|
| The code of the stored payload is returned instead of the code of `dₙ` | `normalize_eq : Conv t n → n.Normal → normalize [t] = [n]`. The rebuilt check `payload_code_differs` shows that the two codes really differ for every Church numeral. |
| The normalizer stops at a stable term that is not normal, such as Ω | It is applied only to codes that reach a normal form. `normalize_eq` is an induction on `Reaches`; stability is the exit test, never the proof of normality. |
| Iterated complete development misses the normal form | `Reaches.back` and `reaches_normal`, from the trusted `Parallel.triangle` (Takahashi 1995). |
| Substitution on codes captures a variable | `replace_eq` is proved against the trusted `Term.subst` for an arbitrary substitution, with the binder case through `liftEnv`. `contract` is its instance for the trusted `inst`. |
| Development on codes is not Takahashi's | `dev_eq : dev [t] = [t.develop]`, with the trusted `Term.develop`. |
| The result is the right tree only up to η, or in another encoding | `recode_eq : recode [t] = ⌜t⌝` in the β-quotient, with the trusted `syntaxCode`. |
| Open presentations are not handled | Discharged by the trusted `isQuoter_iff`. |
| `Q` depends on the family | `quoterFor (O) : ∃ Q, ∀ d, …`. |

### Quoter ⇒ storage

Route: `O θ f` runs `Q θ` on three continuation-passing handlers and hands `f` the closed environment program `payload dₙ = program dₙ I`.

| Possible failure | Result |
|---|---|
| The stored term depends on the presentation | `payload dₙ` is defined by recursion on the syntax of `dₙ` alone. |
| The stored term is open or not convertible to `dₙ` | `payload_closed`; `payload_conv`, which uses that `dₙ` is closed. |
| Only β-conversion to `f τ` is shown, not head reduction | `tree_run` proves the trusted `HeadRed`. `Q θ =β ⌜dₙ⌝` is turned into reductions by standardization to a normal form (`StdRed.of_conv`). Then `open₃`, `unary` and `binary` expose one handler at a time, and `body_run` inducts on the syntax. |
| A variable index leaks the presentation into the payload | The index goes through the Church storage operator (`store_run`), which delivers exactly `skipⁱ first`. |
| The operator is open | `fromQuoter Q` is closed when `Q` is. |
| Arbitrary continuation versus fresh variable | The trusted `isStorageOperator_iff`. |

The informal proof in the notes agrees with the Lean. `N c = eq c (D c) c (N (D c))` is `normalize`. The four terms `Z`, `S`, `A`, `L` are `first`, `skip`, `applyAt`, `abstractAt`.

## 5. Literature

Two search agents ran about 215 lookups (web search in English and French, arXiv, HAL, Numdam, zbMATH, OpenAlex, Crossref, Semantic Scholar). I then opened the primary texts behind each claim used here. **Read** means I read the passage myself. **Reported** means an agent quoted it and I did not open it.

### Nothing found contradicts the theorem

| Published fact | Source | Consequence here | Consistent? |
|---|---|---|---|
| Church numerals have a proper storage operator. | Nour 1997a, §3.1 example (read) | They have a quoter: the trusted `church_quoter`. | yes |
| Every finite set of β-normal terms has a storage operator, under a definition that asks only `τ ≃βη t` and allows a substitution. | David–Nour 1995, final definition and Thm 5.4.3 (read) | `{λx.x, λxλy.x y}` has such an operator and cannot have a quoter. This does not touch the theorem: `IsStorageOperator` asks for a closed `τ =β dₙ`. | yes |
| The set of all projections has no storage operator and is not separable. | David–Nour 1995, remark after Thm 5.4.3; Statman–Barendregt 2005, Remark 8(ii) (read) | It has no quoter, since a quoter would separate it. | yes |
| No term quotes every λ-term: `Q(II) = QI` would force `⌜II⌝ = ⌜I⌝`. | Barendregt 1991, Remark 3(ii) (reported) | The same idea as the trusted `not_quote_raw`. The theorem quotes normal forms of one family, which avoids it. | yes |

### Is it already known?

**Not found.** No source relates storage operators to quotation in either direction.

| Nearest result | Source | Difference |
|---|---|---|
| For an infinite recursively enumerable βη-closed set of normalizable terms: adequate numeral system ⇔ the map to the Gödel number of the βη-normal form is representable. | Statman, arXiv:1809.08169v1, Thm 9.1 (read). A text search of v2, v3 and the published version does not find the sentence. | The closest relative. Needs recursive enumerability, uses βη and Gödel numbers, and says nothing about storage. |
| A λ-definable reducer on codes, `R⌜M⌝ = ⌜nf M⌝`. | Mogensen 1992 (reported, from a capsule review) | The classical counterpart of `normalize`. A different encoding. |
| Storage operators for data types. | Krivine 1991; Nour, *On storage operators*, Thm 6.1 (reported) | Related to quoter ⇒ storage, which stores a syntax tree. That direction is the less surprising half. |
| For an infinite recursively enumerable β-closed set: adequate numeral system ⇔ Church discriminator ⇔ separable. | Statman–Barendregt 2005, Thm 20 (read) | No storage operators and no quotation. |

Storage ⇒ quoter implies sibling (a) by comparing codes, and (a) for numeral systems is equivalent to Tronci's conjecture. Nour 1997a says "La conjecture de E. Tronci reste sans solution en λ-calcul pur" (read), and his habilitation of January 2000 says "Cette question est toujours ouverte" (read). Nothing later was found. So this direction could not have been in the literature while the conjecture was open.

For recursively enumerable families, combining this theorem and (a) with Statman–Barendregt Thm 20 and Nour's Thm 8 would make storage, discriminator and quoter equivalent. That is my inference and is not checked here.

### Scope

- **Proper storage only.** Nour 1997a states the conjecture with a closed `τₙ` (read). Nour's habilitation, §6.2, restates it with a substitution `σ(τₙ)` (read). This theorem concerns the first form.
- **Relative to one code.** `⌜t⌝` is the project's `syntaxCode`. The theorem is not stated for Gödel numbers or for Mogensen's encoding.
- **β only.** Nothing is claimed for βη.

### Not found, and not accessed

- Not found: any statement "storage operator iff quoter"; any link between storage operators and reification or normalization by evaluation; any theorem characterizing which sets of normal forms admit a definable quote, beyond the results above.
- Not accessed: Berarducci–Böhm 1992; Krivine, *Arch. Math. Logic* 30 (1990); Nour's 1993 thesis; Barendregt's 1984 book; Google Scholar and DBLP citation lists. Mogensen 1992 and Barendregt 1991 are reported, not read.

A search like this cannot establish novelty. It shows that I looked in the obvious places and found neither a prior proof nor a contradiction.

## 6. Reproduction

Run from the project root. The judge replaces a workspace's `.judge/` directory, so this uses a scratch copy. I ran this block as written.

```bash
t=tronci_storage_iff_quotation; o=targets/open-type-theory; tmp=$(mktemp -d)
mkdir -p "$tmp/$t"
cp -rL "$o/$t"/{Challenge.lean,config.json,Submission.lean,Submission,Support} "$tmp/$t/"
find "$tmp/$t" -name '*.olean' -delete
bash targets/judge.sh --expect \
  d6cae7b0e4056deb117199283e3a5be8fe3674c1307d72235df7dd2915450171 "$tmp/$t"
cmp "$tmp/$t/.judge/report.json" "$o/$t/.judge/report.json"
(export LC_ALL=C; cd "$o/$t" && sha256sum Submission.lean Submission/*.lean | sha256sum)
```

For the original snapshot it printed `ACCEPTED tronci_storage_iff_quotation`, `cmp` was silent, and the last line was the original source manifest above. With the synced sources the final line gives the [post-cleanup manifest](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification).

## Appendix: the rebuilt sanity checks

> **Current reproduction:** the first three checks are in the [canonical sanity suite](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification). The appendix additionally contains the two direct uses that check the weaker hypotheses for the two directions.

Save the text below as `$tmp/$t/Submission/Checks.lean` in the scratch copy above and run `bash targets/lean.sh "$tmp/$t" Submission/Checks.lean`. No other file is needed. `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound` for each theorem.

```lean
import Submission.Quoter
import Submission.StoreTree

namespace Tronci.Checks
open Tronci

/-- Round trip: the trusted Church quoter gives a storage operator, which gives one new
quoter for every `church ∘ g`. No injectivity is needed in either direction. -/
theorem quoter_roundTrip : ∃ Q, ∀ g : Nat → Nat, IsQuoter (church ∘ g) Q := by
  have st : IsStorageOperator church (Storage.fromQuoter churchQuoter) :=
    Storage.storage_of_quoter church_closed church_quoter
  obtain ⟨Q, hQ⟩ := Machine.quoterFor (Storage.fromQuoter churchQuoter)
  exact ⟨Q, fun g => hQ _ (fun _ => church_normal _) (fun _ => church_closed _)
    ⟨st.1, fun n => st.2 (g n)⟩⟩

/-- The stored payload is different syntax from the numeral it converts to, so quoting it
without normalising would return the wrong code… -/
theorem payload_code_differs (n : Nat) :
    ¬ Conv (syntaxCode (Storage.payload (church n))) (syntaxCode (church n)) := by
  intro h
  have e := syntaxCode_conv_iff.mp h
  simp [Storage.payload, Storage.program, church] at e

/-- …whereas normalising the reader's word and re-encoding returns the code of the numeral. -/
theorem normalize_recode (n : Nat) :
    Machine.act Machine.Tree.recode (Machine.act Machine.Tree.normalize
      (Machine.Quote.text (Storage.payload (church n)))) = Machine.v (syntaxCode (church n)) := by
  rw [Machine.Tree.normalize_eq (Storage.payload_conv (church_closed n)) (church_normal n),
    Machine.Tree.recode_eq]

/-- Storage ⇒ quoter needs only normal and closed terms. -/
theorem quoter_of_storage (d : Nat → Term) (hn : ∀ n, (d n).Normal) (hc : ∀ n, (d n).Closed)
    (h : HasStorageOperator d) : ∃ Q, IsQuoter d Q := by
  obtain ⟨O, ho⟩ := h
  obtain ⟨Q, hQ⟩ := Machine.quoterFor O
  exact ⟨Q, hQ d hn hc ho⟩

/-- Quoter ⇒ storage needs only closed terms. -/
theorem storage_of_quoter (d : Nat → Term) (hc : ∀ n, (d n).Closed) (h : ∃ Q, IsQuoter d Q) :
    HasStorageOperator d := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨_, Storage.storage_of_quoter hc hQ⟩

end Tronci.Checks
```

## Sources

- (Nour 1997a) K. Nour, *Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés*, RAIRO Theor. Inform. Appl. 31(6): <https://arxiv.org/abs/0905.0574>
- (Nour 1997b) K. Nour, *A conjecture on numeral systems*, Notre Dame J. Formal Logic 38: <https://arxiv.org/abs/0905.0755>
- K. Nour, *Programmation en lambda-calcul pur et typé*, habilitation, Université de Savoie, 2000: <https://theses.hal.science/tel-00415534>
- K. Nour, *On storage operators*: <https://arxiv.org/abs/0905.1099>
- R. David and K. Nour, *Storage operators and directed lambda-calculus*, J. Symbolic Logic 60(4), 1995: <https://hal.science/hal-00385174>
- R. Statman and H. Barendregt, *Böhm's Theorem, Church's Delta, Numeral Systems, and Ershov Morphisms*, 2005: <https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf>
- R. Statman, arXiv:1809.08169v1 (2018): <https://arxiv.org/abs/1809.08169v1>; published with A. Polonsky in LMCS 18(3), 2022
- H. Barendregt, *Self-interpretation in lambda calculus*, J. Funct. Programming 1(2), 1991: <https://doi.org/10.1017/S0956796800020062>
- T. Mogensen, *Efficient self-interpretation in lambda calculus*, J. Funct. Programming 2(3), 1992: <https://doi.org/10.1017/S0956796800000423>
- J.-L. Krivine, *Lambda-calcul, évaluation paresseuse et mise en mémoire*, RAIRO Theor. Inform. Appl. 25(1), 1991: <https://www.numdam.org/item/ITA_1991__25_1_67_0/>
- M. Takahashi, *Parallel reductions in λ-calculus*, Information and Computation 118, 1995, 120–127

## Addendum: re-certification after the helper-module cleanup

**Date:** 2026-12-13 UTC. **Verdict unchanged: certified.**

At the maintainer's request the proving agent applied the cleanup proposed in [finding 1 of the `tronci_storage_iff_quotation` review](../tronci_storage_iff_quotation/first-independent-review.md#1-medium--the-helper-modules-have-forked). The statement, `Submission.lean` and every trusted file are unchanged. Only the helper modules changed.

**What changed in this workspace.**

- `Submission/` now holds exactly the 27 modules that `Submission.lean` imports, each a byte-identical copy of the file in [`shared/Proofs/Tronci/Submission/`](../shared/Proofs/Tronci/Submission/). [`shared/Proofs/sync.sh`](../shared/Proofs/sync.sh) makes the copies, and `sync.sh --check` fails if one drifts.
- `Algebra.lean` gained `close₂`. `Reader.lean` lost an unneeded import. No statement on this target's path changed.
- `Church.lean` is now the calibration workspace's version. It adds `church_storage`, `church_hasStorageOperator` and `storage_nonvacuous`, declared directly in the `Tronci` namespace. None shares a name with a trusted declaration, and none occurs in the judged statement.

**Disclosure.** I assembled this module set in scratch to test that the cleanup was feasible, and the proving agent applied it unchanged. `Equality.lean` and the short `Discriminator.lean` and `Predecessor.lean` are therefore my rearrangement of the agent's proof. The kernel, NanoDa and the comparator checked them, but I am not an independent reader of those three files. A second reviewer should read them.

**Current artifacts.**

| Item | Value |
|---|---|
| Proof | `Submission.lean` plus 27 modules (28 files, 2,909 lines) |
| Source manifest | `bbca1e6ed09a07946301f8771b9bbe29c0073db241d104c910245b564e0b33a2` |
| Shared library manifest (31 files, `Checks.lean` included) | `85dce24c5fc417b8b2539612ead037446e0940174f4a83f649e4160aa1b330c3` |
| Trusted-input digest | unchanged: `d6cae7b0e4056deb117199283e3a5be8fe3674c1307d72235df7dd2915450171` |
| `.judge/report.json` | unchanged: `208446c2d35323e6c9384651fbd54e5927bd6575283be56d4bca0594edb94a86` |

**Checks re-run on the cleaned-up tree.**

| Check | Result |
|---|---|
| `sync.sh --check` | PASS |
| My own check that `Submission/` is exactly the import closure, byte-identical to the shared library, with no symlinks | PASS |
| `Challenge.lean`, `config.json`, `Submission.lean` and `Support/` identical to the first review; digest equals the pin | PASS |
| Clean-copy pinned judge run, no cached `.olean` or `.judge/` | **ACCEPTED** |
| Lean default kernel and NanoDa; statement comparison; axiom check | PASS |
| Fresh `report.json` byte-identical to the workspace's | PASS |
| Build log empty | PASS |
| Axioms in the dependency closure of the target | `propext`, `Classical.choice`, `Quot.sound` |
| Constants in the statement's definitional closure that come from `Submission.*` | none of 99 |
| Unsafe, opaque or non-safe submission constants in the closure | none |
| Source scan of the shared library for `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `set_option`, `macro`, `elab`, `#eval`, `decide` | none |
| Declarations unreachable from the target | 9 of 456: two `rfl` simp lemmas, the three Church theorems above, and four helpers that sibling targets use or that were already unused (`close₂`, `tc`, `fc`, `StdRed.to_var`) |
| The shared library compiles as a whole, `Checks.lean` included | PASS |

Not re-run: the four negative controls. They exercise the judge and the trusted inputs, and neither changed.

**Findings after the cleanup.**

- **Finding 1 is resolved for four workspaces.** The table below gives their state. The original conjecture's workspace was deliberately left alone and still has its own 44 modules.
- **Finding 2 is resolved.** The checks are in `Submission/Checks.lean` of the shared library. Compile them with `bash targets/lean.sh targets/open-type-theory/shared/Proofs/Tronci Submission/Checks.lean`.
- Findings 3, 4 and 5 stand.

**Record keeping.** The sources of the first accepted proof, which the body of this review identifies by manifest, were never committed and are no longer in the tree. A copy is in `/tmp/claude-1000/s/592007154509/scratchpad/pre-cleanup-backup-2026-12-13.tar.gz` (SHA-256 `71da983ee9c3e337bbc7787d2876ba1ec76274fb725e1a01b557915ffb715e95`). That path is temporary.

The reproduction block in §6 still works as written. Its last line now prints the source manifest given in this addendum.

**State of the shared library after the cleanup.** The applied layout differs from my test in one respect, which I re-tested before it was applied: each workspace holds only the modules its own `Submission.lean` imports, not the whole set.

| Workspace | Modules | Source manifest | Pinned judge on a clean copy |
|---|---|---|---|
| `tronci_storage_implies_discriminator` | 22 | `70d786c0302e5f80b223c055ff6a212f03f73502bd5829ebb8ff8f5133e90718` | **ACCEPTED** |
| `tronci_storage_successor_implies_full_adequacy` | 23 | `41cc1edd8acd384f35593ddaccd05fad2a12d4544c72fbebc9d803f48d37e142` | **ACCEPTED** |
| `tronci_storage_iff_quotation` | 27 | `bbca1e6ed09a07946301f8771b9bbe29c0073db241d104c910245b564e0b33a2` | **ACCEPTED** |
| `tronci_adequacy_implies_storage` | 2 | `a668937f0f1421be91c5b9930ccf3e67936fb2868a8b31ef14efd7896869c974` | **ACCEPTED** (pin `302d901271d11d3e7d0cf4d97d667b4e762ec49e390bf6d47ef0c747332c9049`) |
| `tronci_storage_implies_adequacy` | 44 | unchanged | not re-run; untouched |

The shared library is 30 modules and 2,989 lines, plus the 65-line `Checks.lean`. The only change to a tracked proof file is one word in the calibration's `Church.lean`: `open₂` is no longer `private`.

Of the recommended order in finding 1, steps 2, 4 and 5 are done. Step 1 (commit) and step 3 (whether to re-base the original conjecture) are open and are the maintainer's.
