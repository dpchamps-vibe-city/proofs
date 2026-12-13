# First independent review: `tronci_storage_implies_discriminator`

- **Reviewer:** Claude (Fable 5.2), in a session separate from the proving agent. I contributed nothing to the statement or to the proof as first accepted. The addendum discloses my part in the later cleanup.
- **Date:** 2026-12-13 UTC (2026-12-12 local).
- **Stance:** adversarial. Each check below is an attempt to break the claim.
- **Sibling records:** [`tronci_storage_successor_implies_full_adequacy`](../tronci_storage_successor_implies_full_adequacy/first-independent-review.md), [`tronci_storage_iff_quotation`](../tronci_storage_iff_quotation/first-independent-review.md).
- **Status:** re-certified on 2026-12-13 after the helper-module cleanup. The body describes the proof as first accepted. The [addendum](#addendum-re-certification-after-the-helper-module-cleanup) gives the current source manifest.

> **Post-cleanup note (2026-12-13 UTC):** The certification below covers the original source manifest. The pinned judge accepted the [synced 22-module submission](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification); that run is not a new independent certification. Follow-up notes below distinguish resolved findings from the original observations.

## Claim under review

> In the pure untyped λ-calculus, every injective family of closed β-normal terms that has a proper storage operator has a Church discriminator: one closed `Δ` with `Δ dₘ dₙ =β T` when `m = n` and `=β F` otherwise.

Formally, in [`Submission.lean`](Submission.lean):

```lean
theorem tronci_storage_implies_discriminator :
    ∀ d : Nat → Term, IsNormalFamily d → HasStorageOperator d → ∃ Δ, IsDiscriminator d Δ
```

All definitions come from the trusted files [`Support/Tronci.lean`](../shared/Support/Tronci.lean) and [`Support/TronciQuote.lean`](../shared/Support/TronciQuote.lean).

## Certification

**Certified. I could not break it.**

For the files identified under [Artifacts reviewed](#artifacts-reviewed), I certify that:

1. The acceptance reproduces from sources on a clean copy, and the fresh `report.json` is byte-identical to the one in the workspace.
2. The judged statement is the `Challenge.lean` statement, and it mentions only trusted and core constants.
3. The proof depends on `propext`, `Classical.choice` and `Quot.sound` and nothing else. No proof file contains `sorry`, an extra axiom, `unsafe`, `native_decide`, `opaque`, `partial`, `set_option`, a macro or an elaborator.
4. The judge rejects the unsolved starter and the four cheats I tried.
5. The trusted definitions match the quoted sources, the hypotheses are satisfiable, and the conclusion is not automatic.
6. I read all 20 helper modules and found no step that leans on a weakness of a definition.

Not certified: the Lean kernel, NanoDa and the comparator themselves; novelty or priority ([§5](#5-literature)); and the published results behind [finding 3](#3-low--no-machine-checked-family-on-which-the-conclusion-fails), which are not in Lean.

For the result to be wrong, one of these would have to hold:

1. Both the Lean kernel and NanoDa accept an invalid proof, or the export and comparison tooling has a fault my negative controls did not reach.
2. A trusted definition differs from the intended notion in a way that the proving agent, the [statement review](../notes/tronci-quote-review.md) and I all missed.

I consider both unlikely. The second is the one for a λ-calculus specialist to confirm.

## Artifacts reviewed

| Item | Value |
|---|---|
| Proof | `Submission.lean` plus 20 modules in [`Submission/`](Submission/) (21 files, 2,213 lines) |
| Source manifest | `429d19fc7fae8a84f1b1497f0544f7c13bd565802bcdf50c9e1a0ec279a4d1eb` |
| Trusted-input digest (`judge.sh --pin`) | `aaa53d7e0c5ae4cc09b399f39dcb429c9026f4c587e28f278a6f0558318adf69` |
| `Challenge.lean` | `18a0df184e18d1040e201bcef516ff91cc0378bff0bcf055d92e75272d2a433f` |
| `config.json` | `4d53cc851852f53103a58cee5bba4aea52e5b9c3ddd7b9c2140af2dc35d80014` |
| `Support/TronciQuote.lean` | `dc47726aa69d570512a31f230d3d57a7af9b944357c06fffc6490827a33a975e` |
| `Support/Tronci.lean` | `f4c41ab33797384f24169942d62667df6d732db6cb0826f1f2d06013d223569a` |
| `.judge/report.json` | `473ff3203dc83fffb03f0e6fe54d7be38e8cb9181cdccca499ebefc0058a2c4c` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Judge image | `proof-harness:numerics-v1`, id `sha256:ec78ee06ecc93ae8f68055f3555326f8a3899e806e3cf858243af887e273614a` |

The source manifest is `(export LC_ALL=C; cd "$ws" && sha256sum Submission.lean Submission/*.lean | sha256sum)`. It was the same at the start and at the end of the review.

Also read: the [proving notes](../notes/tronci.md#extension-a-storage-implies-a-church-discriminator), the [statement review](../notes/tronci-quote-review.md), [`notes/scratch/tronci_window.py`](../notes/scratch/tronci_window.py) and [`targets/judge.sh`](../../judge.sh). All checks ran on scratch copies. I changed nothing in the workspace except to add this file.

## 1. Findings

None of these affects the verdict.

### 1. Medium — The helper modules are a forked copy

> **Resolved for the synced workspaces.** This workspace, (b), (c) and the calibration now take physical copies from [one canonical library](../shared/Proofs/Tronci/Submission/). The original conjecture workspace was not migrated.

**Resolved on 2026-12-13.** See the [addendum](#addendum-re-certification-after-the-helper-module-cleanup).

The 20 modules are a trimmed copy of the proof of `tronci_storage_implies_adequacy`. All 17 module names shared with that workspace now have different content. The same 20 files are repeated byte-for-byte in sibling (b), and 17 of them in sibling (c). The forks declare the same fully qualified names, so no two can be imported together.

A single set of 30 modules passes the pinned judge on this target and on the four other Tronci targets, with this `Submission.lean` unchanged. The test and the proposed cleanup are recorded in [sibling (c)'s review](../tronci_storage_iff_quotation/first-independent-review.md#1-medium--the-helper-modules-have-forked).

### 2. Low — The non-vacuity check cited in the notes is not in the tree

> **Resolved.** `Tronci.Checks.discriminator_church` is in the [canonical sanity suite](../shared/Proofs/Tronci/Submission/Checks.lean). No workspace helpers need to be copied or replaced to run it.

**Resolved on 2026-12-13.** See the [addendum](#addendum-re-certification-after-the-helper-module-cleanup).

The notes cite a scratch Lean build that combines `discriminatorFor` with Church storage. It is not in the tree. Rebuilding it needs a step the notes do not mention: `church_storage` lives in the calibration workspace's `Church.lean`, which needs `Queries.toHead`, and this workspace's trimmed `Standard.lean` no longer has it.

I rebuilt it. The statement, proof and exact steps are in the [appendix](#appendix-the-rebuilt-sanity-check). **Suggested fix:** keep it as `Submission/Checks.lean`, which `Submission.lean` does not import.

### 3. Low — No machine-checked family on which the conclusion fails

> **Not addressed by the cleanup.** The new sanity suite checks positive examples; it does not formalize one of the negative examples below.

The trusted `not_discriminator_of_conv` shows that a discriminator cannot exist when two indices carry convertible terms. That is the injectivity hypothesis doing its job. It does not show that a genuine normal family can lack a discriminator. That the conclusion is not automatic rests on published results that are not in Lean:

- **Two η-related normal forms.** `λx.x` and `λx.λy.x y` are distinct closed β-normal forms with the same βη-normal form. By Böhm's theorem as stated in Statman–Barendregt 2005 (Thm 2), a combinator `F` with `F M₁ = λxy.x` and `F M₂ = λxy.y` exists only if `M₁` and `M₂` have distinct βη-normal forms. A discriminator `Δ` would give `F = Δ (λx.x)`.
- **Nour's `aₙ = λx₁…λxₙ.I`.** It has a successor and a predecessor and no zero test (Nour 1997b, Thm 2). A discriminator would give the zero test `Δ a₀`.
- **Nour's `b₀ = ⟨T,I⟩`, `bₙ₊₁ = ⟨F,aₙ⟩`.** It has a successor and a zero test and no predecessor (Nour 1997b, Thm 3). A discriminator would give a predecessor by search.

So each of these normal families has no discriminator, and by this theorem no proper storage operator. Formalizing one witness needs βη-confluence or Nour's argument. I would not block on it.

### 4. Low — Stale status text

> **Documentation updated.** The catalogue records acceptance, and the statement review now runs `--check` on scratch copies. The pinned `Challenge.lean` header was intentionally left unchanged.

- At review time, the local `CATALOGUE.md` still said "Formalized, proofs pending" under "Extensions of the accepted storage result".
- The original "repeat the checks" block of the [statement review](../notes/tronci-quote-review.md) ran `judge.sh --check` on the live workspace. `--check` replaces `.judge/`. I confirmed on a scratch copy that the ACCEPTED `report.json` becomes the starter's `check_axioms` failure report.
- The `Challenge.lean` header says "OPEN as a project extension". It is a trusted input; editing it would change the pinned digest, so leave it.

### 5. Informational — The proof gives more than the statement

`Machine.discriminatorFor (O) : ∃ Δ, ∀ d, IsNormalFamily d → IsStorageOperator d O → IsDiscriminator d Δ` chooses `Δ` **before** the family. One discriminator serves every normal family stored by `O`.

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
| Constants in the statement's definitional closure that come from `Submission.*` | none of 112 |
| `Submission.*` declarations placed directly in `Tronci` or the root namespace | only the target theorem |
| Axioms in the dependency closure of the target | `propext`, `Classical.choice`, `Quot.sound` |
| Unsafe, opaque or non-safe submission constants in the closure | none |
| Source scan for `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `implemented_by`, `set_option`, `macro`, `elab`, `syntax`, `#eval`, `decide` | none |
| Declarations unreachable from the target | 2 of 333, both `rfl` simp lemmas (`eval0`, `sapp`) |
| `tronci_window.py` rerun | 6,408 / 10,239 / 10,839 in-bound tests pass; 1,955 / 114 / 0 out-of-bound failures at widths 0, 1, 2, as the notes say |
| Non-vacuity check cited in the notes | rebuilt, PASS |
| Source quotations in the trusted files | match Nour 1997a and Statman–Barendregt 2005 |

**Negative controls.** Each ran through the pinned judge on a scratch copy.

| Cheat | Verdict |
|---|---|
| A local predicate named `IsDiscriminator`, trivially true, so the statement prints identically | REJECTED (`compare_statements`) |
| One extra axiom stating the theorem | REJECTED (`check_axioms`) |
| The real proof under a statement with an added successor hypothesis | REJECTED (`compare_statements`) |
| `IsDiscriminator` weakened inside `Support/TronciQuote.lean` | judge refused to run (trusted-input digest changed) |

The experiment script is supporting evidence only.

## 3. The statement

| Definition | Source | Assessment |
|---|---|---|
| [`IsStorageOperator`](../shared/Support/Tronci.lean#L164) | Nour 1997a, §3.1 | One closed `O`; for each `n` one **closed** `τₙ =β dₙ`; for **every** `θ =β dₙ`, open ones included, actual head reduction `O θ f ≻ f τₙ`. The quantifier order is right. This is proper storage, not the variant with a substitution. |
| [`IsNormalFamily`](../shared/Support/TronciQuote.lean#L46) | Nour 1997a, §3.1, "suite de λ-termes normaux clos distincts" | Normal, closed, injective. Exactly `IsNumeralSystem` without the two operations. |
| [`IsDiscriminator`](../shared/Support/TronciQuote.lean#L65) | Statman–Barendregt 2005, Def. 17(iii) | One closed `Δ` for all pairs. The trusted `isDiscriminator_iff` proves it equal to Def. 17(iii) on the β-closure of the range among closed terms, so indexing by `Nat` is not a weakening. |

**Not too weak.** `IsDiscriminator` fails on any family with a repeated β-class. `Conv` is β alone, including under λ; there is no η.

**Not vacuous.** One `Δ` discriminates `church ∘ g` for every injective `g` ([appendix](#appendix-the-rebuilt-sanity-check)). No computability assumption on `g` is needed.

**Beyond the accepted conjecture.** The statement has no successor and no zero test. A family `church ∘ g` with `g` injective and not computable has a storage operator and no closed successor, so this theorem applies where the conjecture has no hypothesis to start from. That inference is mine; it is not in Lean.

**Looked for and not found.** An η step in `Conv`; a storage definition that only asks for β-conversion; a stored term allowed to depend on `θ`; an open `Δ`; a `Δ` allowed to depend on the pair; a difference between `Challenge.lean` and `Submission.lean`.

## 4. The proof

Route: `Meter.reader O` gives one program `Q` with `Q dₙ =β code(uₙ)`, where `uₙ` is the stored closed representative. Then `Δ x y = eq (Q x) (Q y)`, closed by `close₂`.

| Possible failure | Result |
|---|---|
| `Δ` depends on the family or on the chosen payloads | `Δ` is fixed before `d`. Choice picks `uₙ` inside the proof of the equations only; `uₙ` is not a parameter of the program. |
| The reader inspects its input as syntax | The input is the native term. In the proof the two head-reduction traces of `O` are on a painted open presentation and on the fixed stored representative `uₙ`. |
| Equal codes for different indices | Equal codes give identical `uₙ` (`Quote.lit_inj`), hence `dₘ =β dₙ`, hence `m = n` by normality and injectivity. The reader also uses normality to bound the painted trace. |
| Different codes for the same index | `uₙ` is a function of `n`. |
| η or extensionality enters through the quotient `V = Term/Conv` | `Machine.veq : v s = v t ↔ Conv s t`, with the trusted `Conv`. |
| `Δ` is open, or closing it changes its behaviour | `close₂` substitutes `I` for the free variables of one representative. The equations survive because inputs and answers are closed. |
| A successor or zero test on `d` is used | The statement has no such hypothesis. `IsSuccessor` occurs in the proof only for the reader's internal Church counter (`church_successor`). |

The module set is a trimmed copy of the proof of `tronci_storage_implies_adequacy` up to the reader. That proof has [two independent reviews](../tronci_storage_implies_adequacy/second-independent-review.md), which cover the metering, replay and window arguments in detail. I re-read the trimmed modules. The trimming removed unused lemmas and changed no statement on the path. The informal proof in the notes agrees with the Lean: the bound `p + w + 2` is `Hit`'s `p + 1 + (w + 1)`, and `R(w) = M_w (G M_w (R(w+1)))` is `repeatTrial`.

## 5. Literature

Two search agents ran about 215 lookups (web search in English and French, arXiv, HAL, Numdam, zbMATH, OpenAlex, Crossref, Semantic Scholar). I then opened the primary texts behind each claim used here. **Read** means I read the passage myself. **Reported** means an agent quoted it and I did not open it.

### Nothing found contradicts the theorem

A published storage operator for a family without a discriminator would refute it, so this was the search that mattered.

| Published fact | Source | Consequence here | Consistent? |
|---|---|---|---|
| Every finite set of β-normal terms with pairwise distinct βη-normal forms has a storage operator. The operator built passes `f` the term itself, so it is proper. | David–Nour 1995, Thm 5.4.2 (read) | Such a set must be discriminable. It is: Böhm–Dezani–Peretti–Ronchi, cited there as Thm 5.4.1. | yes |
| **Every** finite set of β-normal terms has a storage operator, under a definition that asks only `τ ≃βη t` and allows a substitution. | David–Nour 1995, final definition and Thm 5.4.3 (read) | `{λx.x, λxλy.x y}` has such an operator and no discriminator. This does not touch the theorem: `IsStorageOperator` asks for a closed `τ =β dₙ`. | yes |
| The set of all projections `λx₁…λxₙ.xᵢ` has no storage operator. | David–Nour 1995, remark after Thm 5.4.3 (read) | The projections are not separable (Statman–Barendregt 2005, Remark 8(ii), read), so this theorem also predicts no proper storage operator. | yes |
| Church numerals have a proper storage operator. | Nour 1997a, §3.1 example (read) | They have a discriminator. | yes |

### Is it already known?

**Not found.** No source states "storage operator ⇒ discriminator" or "storage operator ⇒ equality test" in any form. Statman–Barendregt 2005, Barendregt 2020, Polonsky–Statman 2022 and Mackie 2019 do not mention storage operators (reported: full-text search).

| Nearest result | Source | Difference |
|---|---|---|
| For an infinite recursively enumerable β-closed set: adequate numeral system ⇔ Church discriminator ⇔ separable. | Statman–Barendregt 2005, Thm 20 (read) | Needs recursive enumerability. No storage operators. |
| Discriminable finite set ⇒ storage operator. | David–Nour 1995, Thm 5.4.2 (read) | The converse direction, finite sets only. |
| Adequate ⇒ storage operator. | Nour 1997a, Thm 8 (read) | The converse of the parent conjecture. |

For numeral systems this theorem is equivalent to Tronci's conjecture: a discriminator and a successor give a predecessor by search, which is `IsDiscriminator.predecessor` in sibling (b). Nour 1997a says "La conjecture de E. Tronci reste sans solution en λ-calcul pur" (read), and his habilitation of January 2000 says "Cette question est toujours ouverte" (read). Nothing later was found. So the theorem could not have been in the literature while the conjecture was open. What it adds to the conjecture is that it needs no successor, no zero test and no recursive enumerability.

### Scope: proper storage only

- Nour 1997a states the conjecture right after the definition with a **closed** `τₙ` (read). That is the form formalized here.
- Nour's habilitation, §6.2, restates the conjecture with a substitution: "il existe un λ-terme τₙ ≃β dₙ, tel que, pour tout θₙ ≃β dₙ, il existe une substitution σ telle que (O_d)θₙ f ≻ (f)σ(τₙ)" (read). That hypothesis is weaker, so that statement is stronger. This theorem does not cover it.
- Under David–Nour's definition (`τ ≃βη t` with a substitution), the discriminator statement is **false** on `{λx.x, λxλy.x y}` by their Thm 5.4.3. Whoever formalizes the catalogue's Krivine item should use `τ ≃β`, as the habilitation and *On storage operators* do.
- The reader does not transfer to a substitution variant as it stands. Its key step is that the painted presentation and the plain one deliver the very same stored term, and a substitution depending on `θ` breaks that step.

### Not found, and not accessed

- Not found: any resolution or partial result on the pure λ-calculus conjecture after 2000; any theorem "if a set has a storage operator then …" beyond head-normal-form shape, β-stability, η-stability and time bounds (David–Nour); any result on discriminators for families that are not recursively enumerable.
- Not accessed: Krivine, *Arch. Math. Logic* 30 (1990); Nour's 1993 thesis; Barendregt's 1984 book; Google Scholar and DBLP citation lists.

A search like this cannot establish novelty. It shows that I looked in the obvious places and found neither a prior proof nor a contradiction.

## 6. Reproduction

Run from the project root. The judge replaces a workspace's `.judge/` directory, so this uses a scratch copy. I ran this block as written.

```bash
t=tronci_storage_implies_discriminator; o=targets/open-type-theory; tmp=$(mktemp -d)
mkdir -p "$tmp/$t"
cp -rL "$o/$t"/{Challenge.lean,config.json,Submission.lean,Submission,Support} "$tmp/$t/"
find "$tmp/$t" -name '*.olean' -delete
bash targets/judge.sh --expect \
  aaa53d7e0c5ae4cc09b399f39dcb429c9026f4c587e28f278a6f0558318adf69 "$tmp/$t"
cmp "$tmp/$t/.judge/report.json" "$o/$t/.judge/report.json"
(export LC_ALL=C; cd "$o/$t" && sha256sum Submission.lean Submission/*.lean | sha256sum)
```

For the original snapshot it printed `ACCEPTED tronci_storage_implies_discriminator`, `cmp` was silent, and the last line was the original source manifest above. With the synced sources the final line gives the [post-cleanup manifest](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification).

## Appendix: the rebuilt sanity check

> **Current reproduction:** run the [canonical sanity suite](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification). The instructions below describe the original scratch build only.

To compile it, continue from the scratch copy above. Copy `tronci_storage_implies_adequacy/Submission/Standard.lean` (it has `toHead`) and `tronci_adequacy_implies_storage/Submission/Church.lean` into `$tmp/$t/Submission/`, save the text below as `$tmp/$t/Submission/Checks.lean`, and run `bash targets/lean.sh "$tmp/$t" Submission/Checks.lean`. `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound`.

```lean
import Submission.Discriminator
import Submission.Church

namespace Tronci.Checks
open Tronci

/-- One discriminator for every injective re-enumeration of the Church numerals. -/
theorem discriminator_church : ∃ Δ, ∀ g : Nat → Nat, Function.Injective g →
    IsDiscriminator (church ∘ g) Δ := by
  obtain ⟨Δ, h⟩ := Machine.discriminatorFor (Storage.store churchSucc (church 0))
  exact ⟨Δ, fun g hg => h _ ⟨fun _ => church_normal _, fun _ => church_closed _,
    church_injective.comp hg⟩ ⟨church_storage.1, fun n => church_storage.2 (g n)⟩⟩

end Tronci.Checks
```

## Sources

- (Nour 1997a) K. Nour, *Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés*, RAIRO Theor. Inform. Appl. 31(6): <https://arxiv.org/abs/0905.0574>
- (Nour 1997b) K. Nour, *A conjecture on numeral systems*, Notre Dame J. Formal Logic 38: <https://arxiv.org/abs/0905.0755>
- K. Nour, *Programmation en lambda-calcul pur et typé*, habilitation, Université de Savoie, 2000: <https://theses.hal.science/tel-00415534>
- K. Nour, *On storage operators*: <https://arxiv.org/abs/0905.1099>
- R. David and K. Nour, *Storage operators and directed lambda-calculus*, J. Symbolic Logic 60(4), 1995: <https://hal.science/hal-00385174>
- R. Statman and H. Barendregt, *Böhm's Theorem, Church's Delta, Numeral Systems, and Ershov Morphisms*, 2005: <https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf>
- H. Barendregt, *Gems of Corrado Böhm*, LMCS 16(3), 2020: <https://arxiv.org/abs/1812.02243>
- A. Polonsky and R. Statman, LMCS 18(3), 2022: <https://arxiv.org/abs/1809.08169>

## Addendum: re-certification after the helper-module cleanup

**Date:** 2026-12-13 UTC. **Verdict unchanged: certified.**

At the maintainer's request the proving agent applied the cleanup proposed in [finding 1 of the `tronci_storage_iff_quotation` review](../tronci_storage_iff_quotation/first-independent-review.md#1-medium--the-helper-modules-have-forked). The statement, `Submission.lean` and every trusted file are unchanged. Only the helper modules changed.

**What changed in this workspace.**

- `Submission/` now holds exactly the 22 modules that `Submission.lean` imports, each a byte-identical copy of the file in [`shared/Proofs/Tronci/Submission/`](../shared/Proofs/Tronci/Submission/). [`shared/Proofs/sync.sh`](../shared/Proofs/sync.sh) makes the copies, and `sync.sh --check` fails if one drifts.
- `Discriminator.lean` is now a 15-line restatement of `Machine.equalityFor` from the new `Equality.lean`. The proof body is the one reviewed in §4, stated with `Support.Tronci` predicates only.
- `Meter.reader` moved from `Discriminator.lean` to `Reader.lean`. `Algebra.lean` has both `close₁` and `close₂`. `Standard.lean` is the original version, which has `toHead`.

**Disclosure.** I assembled this module set in scratch to test that the cleanup was feasible, and the proving agent applied it unchanged. `Equality.lean` and the short `Discriminator.lean` and `Predecessor.lean` are therefore my rearrangement of the agent's proof. The kernel, NanoDa and the comparator checked them, but I am not an independent reader of those three files. A second reviewer should read them.

**Current artifacts.**

| Item | Value |
|---|---|
| Proof | `Submission.lean` plus 22 modules (23 files, 2,292 lines) |
| Source manifest | `70d786c0302e5f80b223c055ff6a212f03f73502bd5829ebb8ff8f5133e90718` |
| Shared library manifest (31 files, `Checks.lean` included) | `85dce24c5fc417b8b2539612ead037446e0940174f4a83f649e4160aa1b330c3` |
| Trusted-input digest | unchanged: `aaa53d7e0c5ae4cc09b399f39dcb429c9026f4c587e28f278a6f0558318adf69` |
| `.judge/report.json` | unchanged: `473ff3203dc83fffb03f0e6fe54d7be38e8cb9181cdccca499ebefc0058a2c4c` |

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
| Constants in the statement's definitional closure that come from `Submission.*` | none of 112 |
| Unsafe, opaque or non-safe submission constants in the closure | none |
| Source scan of the shared library for `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `set_option`, `macro`, `elab`, `#eval`, `decide` | none |
| Declarations unreachable from the target | 7 of 339: two `rfl` simp lemmas and five helpers that sibling targets use (`close₁`, `search`, `toHead`, `StdRed.conv`, `StdRed.to_var`) |
| The shared library compiles as a whole, `Checks.lean` included | PASS |

Not re-run: the four negative controls. They exercise the judge and the trusted inputs, and neither changed.

**Findings after the cleanup.**

- **Finding 1 is resolved** for this workspace. The modules are no longer a hand-trimmed fork.
- **Finding 2 is resolved.** The check is `Tronci.Checks.discriminator_church` in the shared library. Compile it with `bash targets/lean.sh targets/open-type-theory/shared/Proofs/Tronci Submission/Checks.lean`. The rebuild steps in the appendix are no longer needed.
- Findings 3, 4 and 5 stand.

**Record keeping.** The sources of the first accepted proof, which the body of this review identifies by manifest, were never committed and are no longer in the tree. A copy is in `/tmp/claude-1000/s/592007154509/scratchpad/pre-cleanup-backup-2026-12-13.tar.gz` (SHA-256 `71da983ee9c3e337bbc7787d2876ba1ec76274fb725e1a01b557915ffb715e95`). That path is temporary.

The reproduction block in §6 still works as written. Its last line now prints the source manifest given in this addendum.
