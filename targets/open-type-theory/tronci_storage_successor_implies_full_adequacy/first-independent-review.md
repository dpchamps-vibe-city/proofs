# First independent review: `tronci_storage_successor_implies_full_adequacy`

- **Reviewer:** Claude (Fable 5.2), in a session separate from the proving agent. I contributed nothing to the statement or to the proof as first accepted. The addendum discloses my part in the later cleanup.
- **Date:** 2026-12-13 UTC (2026-12-12 local).
- **Stance:** adversarial. Each check below is an attempt to break the claim.
- **Sibling records:** [`tronci_storage_implies_discriminator`](../tronci_storage_implies_discriminator/first-independent-review.md), [`tronci_storage_iff_quotation`](../tronci_storage_iff_quotation/first-independent-review.md).
- **Status:** re-certified on 2026-12-13 after the helper-module cleanup. The body describes the proof as first accepted. The [addendum](#addendum-re-certification-after-the-helper-module-cleanup) gives the current source manifest.

> **Post-cleanup note (2026-12-13 UTC):** The certification below covers the original source manifest. The pinned judge accepted the [synced 23-module submission](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification); that run is not a new independent certification. Follow-up notes below distinguish resolved findings from the original observations.

## Claim under review

> In the pure untyped λ-calculus, every injective family of closed β-normal terms that has a closed successor and a proper storage operator also has a closed predecessor and a closed zero test, in the given order.

Formally, in [`Submission.lean`](Submission.lean):

```lean
theorem tronci_storage_successor_implies_full_adequacy :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ S, IsSuccessor d S) → HasStorageOperator d →
      ∃ P Z, IsPredecessor d P ∧ IsZeroTest d Z
```

All definitions come from the trusted files [`Support/Tronci.lean`](../shared/Support/Tronci.lean) and [`Support/TronciQuote.lean`](../shared/Support/TronciQuote.lean). Tronci's conjecture, as recorded by Nour, assumes the zero test and concludes only the predecessor. Here the zero test is a conclusion.

## Certification

**Certified. I could not break it.**

For the files identified under [Artifacts reviewed](#artifacts-reviewed), I certify that:

1. The acceptance reproduces from sources on a clean copy, and the fresh `report.json` is byte-identical to the one in the workspace.
2. The judged statement is the `Challenge.lean` statement, and it mentions only trusted and core constants.
3. The proof depends on `propext`, `Classical.choice` and `Quot.sound` and nothing else. No proof file contains `sorry`, an extra axiom, `unsafe`, `native_decide`, `opaque`, `partial`, `set_option`, a macro or an elaborator.
4. The judge rejects the unsolved starter and the four cheats I tried.
5. The trusted definitions match the quoted sources, the hypotheses are satisfiable, and the conclusion is not automatic.
6. I read all 21 helper modules and found no step that leans on a weakness of a definition.

Not certified: the Lean kernel, NanoDa and the comparator themselves; novelty or priority ([§5](#5-literature)); and the published results cited in [§5](#5-literature) for families on which the conclusion fails, which are not in Lean.

For the result to be wrong, one of these would have to hold:

1. Both the Lean kernel and NanoDa accept an invalid proof, or the export and comparison tooling has a fault my negative controls did not reach.
2. A trusted definition differs from the intended notion in a way that the proving agent, the [statement review](../notes/tronci-quote-review.md) and I all missed.

I consider both unlikely. The second is the one for a λ-calculus specialist to confirm.

## Artifacts reviewed

| Item | Value |
|---|---|
| Proof | `Submission.lean` plus 21 modules in [`Submission/`](Submission/) (22 files, 2,254 lines) |
| Source manifest | `02e6ed2fd0f37295ee6dc9cb8f097d888784e8cf56bfe582dcd50476db3856f0` |
| Trusted-input digest (`judge.sh --pin`) | `5f9e73dcddb7de91d9f2d89d666848bfe50f37e979976c7077dc9a99fba7dd0f` |
| `Challenge.lean` | `7114b0bc2443992ab2d3a33b0992ff1c8dbca2be24a13c05589257aff3556090` |
| `config.json` | `b1dfd2a7fe42294a4b9b9d9b4405c67f3777b35e6a3c4bcf8351e1269ba29d8d` |
| `Support/TronciQuote.lean` | `dc47726aa69d570512a31f230d3d57a7af9b944357c06fffc6490827a33a975e` |
| `Support/Tronci.lean` | `f4c41ab33797384f24169942d62667df6d732db6cb0826f1f2d06013d223569a` |
| `.judge/report.json` | `51694cae900d47cab7c6fa4822ead9e4024a14a714cfe159ba7e277f51749680` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Judge image | `proof-harness:numerics-v1`, id `sha256:ec78ee06ecc93ae8f68055f3555326f8a3899e806e3cf858243af887e273614a` |

The source manifest is `(export LC_ALL=C; cd "$ws" && sha256sum Submission.lean Submission/*.lean | sha256sum)`. It was the same at the start and at the end of the review.

Also read: the [proving notes](../notes/tronci.md#extension-b-successor-and-proper-storage-imply-full-adequacy), the [statement review](../notes/tronci-quote-review.md), [`notes/scratch/tronci_successor.py`](../notes/scratch/tronci_successor.py) and [`targets/judge.sh`](../../judge.sh). All checks ran on scratch copies. I changed nothing in the workspace except to add this file.

## 1. Findings

None of these affects the verdict.

### 1. Medium — Twenty of the 21 helper modules are copies

> **Resolved as a maintenance issue.** The judge still needs physical copies, but all 23 current helpers are synced from [one canonical library](../shared/Proofs/Tronci/Submission/); the overlap with (a) is no longer independently maintained.

**Resolved on 2026-12-13.** See the [addendum](#addendum-re-certification-after-the-helper-module-cleanup).

Twenty modules are byte-for-byte the modules of sibling (a). The only new file is [`Predecessor.lean`](Submission/Predecessor.lean) (37 lines). The copies cannot be replaced by an import today, because each workspace must carry its own `Submission/` and the judge does not follow symlinks there.

A single set of 30 modules passes the pinned judge on this target and on the four other Tronci targets, with this `Submission.lean` unchanged. The test and the proposed cleanup are recorded in [sibling (c)'s review](../tronci_storage_iff_quotation/first-independent-review.md#1-medium--the-helper-modules-have-forked).

### 2. Low — The non-vacuity check cited in the notes is not in the tree

> **Resolved.** `Tronci.Checks.fullAdequacy_church_tail` is in the [canonical sanity suite](../shared/Proofs/Tronci/Submission/Checks.lean), which uses the shared Church reader and `Standard.lean` directly.

**Resolved on 2026-12-13.** See the [addendum](#addendum-re-certification-after-the-helper-module-cleanup).

The notes cite a scratch Lean proof on every tail `church (a + n)`. It is not in the tree. Rebuilding it needs a step the notes do not mention: `church_storage` lives in the calibration workspace's `Church.lean`, which needs `Queries.toHead`, and this workspace's trimmed `Standard.lean` no longer has it.

I rebuilt it. The statement, proof and exact steps are in the [appendix](#appendix-the-rebuilt-sanity-checks). **Suggested fix:** keep it as `Submission/Checks.lean`, which `Submission.lean` does not import.

### 3. Low — Stale status text

> **Documentation updated.** The catalogue records acceptance, and the statement review now runs `--check` on scratch copies. The pinned `Challenge.lean` header was intentionally left unchanged.

- At review time, the local `CATALOGUE.md` still said "Formalized, proofs pending" under "Extensions of the accepted storage result".
- The original "repeat the checks" block of the [statement review](../notes/tronci-quote-review.md) used `judge.sh --check` on the live workspace. Running it there would replace the ACCEPTED `.judge/report.json` with the starter's failure report.
- The `Challenge.lean` header says "OPEN as a project extension". It is a trusted input; editing it would change the pinned digest, so leave it.

### 4. Informational — This theorem implies the original conjecture

Both directions below compile, with only the three permitted axioms ([appendix](#appendix-the-rebuilt-sanity-checks)).

- **This theorem ⇒ the conjecture.** A numeral system is a normal family with a successor, and the `P` returned here is the predecessor that `IsAdequate` asks for. So `tronci_storage_implies_adequacy` follows from this target in three lines. Its 44-module proof is redundant given this workspace's 21 modules.
- **(a) and the conjecture ⇒ this theorem.** The discriminator of (a) gives the zero test `Δ d₀`. The family is then a numeral system, and the conjecture gives the predecessor.

Also, `IsDiscriminator.predecessor` needs only a discriminator, closed terms and a successor. Storage enters this proof only through (a).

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
| Constants in the statement's definitional closure that come from `Submission.*` | none of 94 |
| `Submission.*` declarations placed directly in `Tronci` or the root namespace | only the target theorem |
| Axioms in the dependency closure of the target | `propext`, `Classical.choice`, `Quot.sound` |
| Unsafe, opaque or non-safe submission constants in the closure | none |
| Source scan for `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `implemented_by`, `set_option`, `macro`, `elab`, `syntax`, `#eval`, `decide` | none |
| Declarations unreachable from the target | 2 of 334, both `rfl` simp lemmas (`eval0`, `sapp`) |
| `tronci_successor.py` rerun | 102 zero-test and 96 predecessor checks pass, as the notes say |
| Non-vacuity check cited in the notes | rebuilt, PASS |
| Source quotations in the trusted files | match Nour 1997a and Statman–Barendregt 2005 |

**Negative controls.** Each ran through the pinned judge on a scratch copy.

| Cheat | Verdict |
|---|---|
| Local predicates named `IsPredecessor` and `IsZeroTest`, trivially true, so the statement prints identically | REJECTED (`compare_statements`) |
| One extra axiom stating the theorem | REJECTED (`check_axioms`) |
| The real proof under a statement that concludes only the predecessor | REJECTED (`compare_statements`) |
| `IsZeroTest` weakened inside `Support/Tronci.lean` | judge refused to run (trusted-input digest changed) |

The experiment script is supporting evidence only. It tests the search on Scott numerals given an equality test, not the construction of equality from storage.

## 3. The statement

| Definition | Source | Assessment |
|---|---|---|
| [`IsStorageOperator`](../shared/Support/Tronci.lean#L164) | Nour 1997a, §3.1 | One closed `O`; for each `n` one **closed** `τₙ =β dₙ`; for **every** `θ =β dₙ`, open ones included, actual head reduction `O θ f ≻ f τₙ`. This is proper storage, not the variant with a substitution. |
| [`IsNormalFamily`](../shared/Support/TronciQuote.lean#L46) | Nour 1997a, §3.1 | Normal, closed, injective. |
| [`IsSuccessor`](../shared/Support/Tronci.lean#L135), [`IsZeroTest`](../shared/Support/Tronci.lean#L139), [`IsPredecessor`](../shared/Support/Tronci.lean#L151) | Nour 1997a, §3.1 | Closed terms with `S dₙ =β dₙ₊₁`, `P dₙ₊₁ =β dₙ`, `Z d₀ =β T`, `Z dₙ₊₁ =β F`. No equation for `P d₀`, as in the source. |
| [`fullAdequacy_iff_iter`](../shared/Support/TronciQuote.lean#L109) | Statman–Barendregt 2005, Def. 9 | The three operations in the given order are exactly Def. 9 with `O = d₀` and `Sⁿ O =β dₙ`. |

**Not too weak.** The conclusion asks for closed `P` and `Z` that work for all `n`. It is stated for the given enumeration, which is stronger than adequacy under some re-enumeration.

**Not vacuous.** For every `a`, the tail `n ↦ church (a + n)` satisfies the hypotheses, and the theorem yields a zero test that recognises `church a`, not Church zero ([appendix](#appendix-the-rebuilt-sanity-checks)).

**Not automatic.** Nour's `aₙ = λx₁…λxₙ.I` is a normal family with a successor and no zero test (Nour 1997b, Thm 2). The successor hypothesis alone does not give the conclusion.

**Looked for and not found.** A zero test hidden in the hypotheses; an open `P` or `Z`; a `P` allowed to depend on `n`; an η step in `Conv`; a difference between `Challenge.lean` and `Submission.lean`.

## 4. The proof

Route: `Δ` from sibling (a). `Z = Δ d₀`. `L x y = Δ (S x) y x (L (S x) y)` and `P = L d₀`, closed by `close₂`.

| Possible failure | Result |
|---|---|
| The search stops early or runs past the answer | The discriminator equations give `F` for `k < n` and `T` at `k = n`. `advance` inducts on `k ≤ n` to show that each miss advances one candidate without changing the result of the search. At `k = n` the search returns `dₙ`. |
| `P` is wrong or undefined at `d₀` | No equation is required there, as in Nour and in Def. 9. |
| `P` or `Z` is open | `P = R d₀` with `R` closed and `d₀` closed. `Z` is closed by the trusted `IsDiscriminator.zeroTest`. |
| The zero test is assumed | It is a conclusion. `IsNumeralSystem` does not occur in the proof. |
| The fixed point is only an equation up to η | `fix_eq` is an equation in the β-quotient `V = Term/Conv`, and `Machine.veq` identifies equality there with the trusted `Conv`. |
| The discriminator is unsound | That is sibling (a). The 20 modules it uses here are byte-identical to the ones reviewed [there](../tronci_storage_implies_discriminator/first-independent-review.md#4-the-proof). |

The informal proof in the notes agrees with the Lean.

## 5. Literature

Two search agents ran about 215 lookups (web search in English and French, arXiv, HAL, Numdam, zbMATH, OpenAlex, Crossref, Semantic Scholar). I then opened the primary texts behind each claim used here. **Read** means I read the passage myself. **Reported** means an agent quoted it and I did not open it.

### Nothing found contradicts the theorem

| Published fact | Source | Consequence here | Consistent? |
|---|---|---|---|
| `aₙ = λx₁…λxₙ.I` has a successor and a predecessor and no zero test. | Nour 1997b, Thm 2 (read) | This family has no proper storage operator. I found no claim that it has one. | yes |
| `b₀ = ⟨T,I⟩`, `bₙ₊₁ = ⟨F,aₙ⟩` has a successor and a zero test and no predecessor. Nour 1996 gives another such system. | Nour 1997b, Thm 3; Nour 1996 (read) | These systems have no proper storage operator. No contrary claim found. | yes |
| Nour's System F counterexample has a typed storage operator and no typed predecessor. | Nour 1997a, §4 (read) | It must have an untyped predecessor. Nour's closing remark gives one, "non typable dans le système F". | yes |
| Church numerals have a proper storage operator. | Nour 1997a, §3.1 example (read) | They have a predecessor and a zero test. | yes |

### Is it already known?

**Not found.** No source states "successor and storage operator ⇒ zero test" or "⇒ predecessor and zero test".

| Nearest result | Source | Difference |
|---|---|---|
| Tronci's conjecture: a numeral system with a storage operator is adequate. | Nour 1997a, §3.1 (read) | Assumes the zero test. Concludes only the predecessor. Open when recorded. |
| A numeral system can have a successor and a predecessor without a zero test, or a successor and a zero test without a predecessor. | Nour 1997b, Thms 2 and 3 (read) | No storage operators. This theorem says that neither can happen once a proper storage operator exists. |
| For an infinite recursively enumerable β-closed set: adequate numeral system ⇔ Church discriminator. | Statman–Barendregt 2005, Thm 20 (read) | Needs recursive enumerability, and adequacy there is under some enumeration, not the given one. |

Status of the parent conjecture: "La conjecture de E. Tronci reste sans solution en λ-calcul pur" (Nour 1997a, read); "Cette question est toujours ouverte" (Nour's habilitation, January 2000, read). Nothing later was found. The RAIRO paper has no recorded citations in OpenAlex, Crossref or Semantic Scholar (reported). No written statement of the conjecture by Tronci was found; Nour is the only source.

### Scope: proper storage only

- Nour 1997a states the conjecture right after the definition with a **closed** `τₙ` (read). That is the form formalized here.
- Nour's habilitation, §6.2, restates the conjecture with a substitution: "il existe un λ-terme τₙ ≃β dₙ, tel que, pour tout θₙ ≃β dₙ, il existe une substitution σ telle que (O_d)θₙ f ≻ (f)σ(τₙ)" (read). That hypothesis is weaker, so that statement is stronger. Neither this theorem nor the accepted conjecture covers it. The catalogue's Krivine item is the one that would.

### Not found, and not accessed

- Not found: any resolution or partial result on the pure λ-calculus conjecture after 2000; any use of storage operators in later work on numeral systems.
- Not accessed: Krivine, *Arch. Math. Logic* 30 (1990); Nour's 1993 thesis; Intrigila 1994; Barendregt's 1984 book, including the exercise 6.8.21 that Nour cites for his Thm 2; Google Scholar and DBLP citation lists.

A search like this cannot establish novelty. It shows that I looked in the obvious places and found neither a prior proof nor a contradiction.

## 6. Reproduction

Run from the project root. The judge replaces a workspace's `.judge/` directory, so this uses a scratch copy. I ran this block as written.

```bash
t=tronci_storage_successor_implies_full_adequacy; o=targets/open-type-theory; tmp=$(mktemp -d)
mkdir -p "$tmp/$t"
cp -rL "$o/$t"/{Challenge.lean,config.json,Submission.lean,Submission,Support} "$tmp/$t/"
find "$tmp/$t" -name '*.olean' -delete
bash targets/judge.sh --expect \
  5f9e73dcddb7de91d9f2d89d666848bfe50f37e979976c7077dc9a99fba7dd0f "$tmp/$t"
cmp "$tmp/$t/.judge/report.json" "$o/$t/.judge/report.json"
(export LC_ALL=C; cd "$o/$t" && sha256sum Submission.lean Submission/*.lean | sha256sum)
```

For the original snapshot it printed `ACCEPTED tronci_storage_successor_implies_full_adequacy`, `cmp` was silent, and the last line was the original source manifest above. With the synced sources the final line gives the [post-cleanup manifest](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification).

## Appendix: the rebuilt sanity checks

> **Current reproduction:** run the [canonical sanity suite](../notes/tronci.md#shared-proof-modules-and-post-cleanup-verification) for the Church-tail check instead of replacing helpers. The two corollaries below are separate from that suite and still use `import Submission` in a scratch copy of (b).

To compile the first check, continue from the scratch copy above. Copy `tronci_storage_implies_adequacy/Submission/Standard.lean` (it has `toHead`) and `tronci_adequacy_implies_storage/Submission/Church.lean` into `$tmp/$t/Submission/`, save the text below as `$tmp/$t/Submission/Checks.lean`, and run `bash targets/lean.sh "$tmp/$t" Submission/Checks.lean`. The two corollaries need no extra files; they compile in a file that imports `Submission`. `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound` for all three.

```lean
import Submission.Discriminator
import Submission.Predecessor
import Submission.Church

namespace Tronci.Checks
open Tronci

/-- Every tail `church (a + n)` is fully adequate in the given order (Statman–Barendregt
Def. 9 via `fullAdequacy_iff_iter`). The zero test must recognise `church a`. -/
theorem fullAdequacy_church_tail (a : Nat) : ∃ S P Z, S.Closed ∧ P.Closed ∧ Z.Closed ∧
    (∀ n, Conv (iter S (church a) n) (church (a + n))) ∧
    (∀ n, Conv (P ⬝ iter S (church a) (n + 1)) (iter S (church a) n)) ∧
    Conv (Z ⬝ church a) T ∧ ∀ n, Conv (Z ⬝ iter S (church a) (n + 1)) F := by
  let d : Nat → Term := fun n => church (a + n)
  have hd : IsNormalFamily d := ⟨fun _ => church_normal _, fun _ => church_closed _,
    fun m n e => Nat.add_left_cancel (church_injective e)⟩
  have hs : IsSuccessor d churchSucc := ⟨church_successor.1, fun n => church_successor.2 (a + n)⟩
  obtain ⟨Δ, test⟩ := Machine.discriminatorFor (Storage.store churchSucc (church 0))
  have hΔ := test d hd ⟨church_storage.1, fun n => church_storage.2 (a + n)⟩
  obtain ⟨P, hp⟩ := hΔ.predecessor hd.closed hs
  exact ⟨churchSucc, P, Δ ⬝ d 0, (fullAdequacy_iff_iter (d := d) (church_closed _) churchSucc P _).mp
    ⟨hs, hp, hΔ.zeroTest (hd.closed 0)⟩⟩

end Tronci.Checks
```

```lean
import Submission
open Tronci

/-- This target gives the original conjecture. -/
theorem conjecture_of_b (d : Nat → Term) (hd : IsNumeralSystem d) (h : HasStorageOperator d) :
    IsAdequate d := by
  obtain ⟨P, _, hp, _⟩ :=
    tronci_storage_successor_implies_full_adequacy d hd.normalFamily hd.successor h
  exact ⟨P, hp⟩

/-- Conversely its statement follows from the statements of (a) and of the conjecture. -/
theorem b_of_a_and_conjecture
    (ha : ∀ d : Nat → Term, IsNormalFamily d → HasStorageOperator d → ∃ Δ, IsDiscriminator d Δ)
    (hadq : ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d) :
    ∀ d : Nat → Term, IsNormalFamily d → (∃ S, IsSuccessor d S) → HasStorageOperator d →
      ∃ P Z, IsPredecessor d P ∧ IsZeroTest d Z := by
  intro d hd hs ho
  obtain ⟨Δ, hΔ⟩ := ha d hd ho
  have hz := hΔ.zeroTest (hd.closed 0)
  obtain ⟨P, hp⟩ := hadq d ⟨hd.normal, hd.closed, hd.distinct, hs, ⟨_, hz⟩⟩ ho
  exact ⟨P, _, hp, hz⟩
```

## Sources

- (Nour 1997a) K. Nour, *Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés*, RAIRO Theor. Inform. Appl. 31(6): <https://arxiv.org/abs/0905.0574>
- (Nour 1997b) K. Nour, *A conjecture on numeral systems*, Notre Dame J. Formal Logic 38: <https://arxiv.org/abs/0905.0755>
- (Nour 1996) K. Nour, *An example of a non adequate numeral system*, C. R. Acad. Sci. 323: <https://arxiv.org/abs/0905.0551>
- K. Nour, *Programmation en lambda-calcul pur et typé*, habilitation, Université de Savoie, 2000: <https://theses.hal.science/tel-00415534>
- R. Statman and H. Barendregt, *Böhm's Theorem, Church's Delta, Numeral Systems, and Ershov Morphisms*, 2005: <https://cs.ru.nl/~henk/2005.Statman-Barendregt.pdf>

## Addendum: re-certification after the helper-module cleanup

**Date:** 2026-12-13 UTC. **Verdict unchanged: certified.**

At the maintainer's request the proving agent applied the cleanup proposed in [finding 1 of the `tronci_storage_iff_quotation` review](../tronci_storage_iff_quotation/first-independent-review.md#1-medium--the-helper-modules-have-forked). The statement, `Submission.lean` and every trusted file are unchanged. Only the helper modules changed.

**What changed in this workspace.**

- `Submission/` now holds exactly the 23 modules that `Submission.lean` imports, each a byte-identical copy of the file in [`shared/Proofs/Tronci/Submission/`](../shared/Proofs/Tronci/Submission/). [`shared/Proofs/sync.sh`](../shared/Proofs/sync.sh) makes the copies, and `sync.sh --check` fails if one drifts.
- `Predecessor.lean` is now a 13-line restatement of `Machine.search` from the new `Equality.lean`. The proof body is the one reviewed in §4, stated for a bare equality test.
- `Discriminator.lean` is a 15-line restatement of `Machine.equalityFor`. `Meter.reader` moved to `Reader.lean`. `Algebra.lean` has both `close₁` and `close₂`. `Standard.lean` is the original version, which has `toHead`.

**Disclosure.** I assembled this module set in scratch to test that the cleanup was feasible, and the proving agent applied it unchanged. `Equality.lean` and the short `Discriminator.lean` and `Predecessor.lean` are therefore my rearrangement of the agent's proof. The kernel, NanoDa and the comparator checked them, but I am not an independent reader of those three files. A second reviewer should read them.

**Current artifacts.**

| Item | Value |
|---|---|
| Proof | `Submission.lean` plus 23 modules (24 files, 2,309 lines) |
| Source manifest | `41cc1edd8acd384f35593ddaccd05fad2a12d4544c72fbebc9d803f48d37e142` |
| Shared library manifest (31 files, `Checks.lean` included) | `85dce24c5fc417b8b2539612ead037446e0940174f4a83f649e4160aa1b330c3` |
| Trusted-input digest | unchanged: `5f9e73dcddb7de91d9f2d89d666848bfe50f37e979976c7077dc9a99fba7dd0f` |
| `.judge/report.json` | unchanged: `51694cae900d47cab7c6fa4822ead9e4024a14a714cfe159ba7e277f51749680` |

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
| Constants in the statement's definitional closure that come from `Submission.*` | none of 94 |
| Unsafe, opaque or non-safe submission constants in the closure | none |
| Source scan of the shared library for `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `set_option`, `macro`, `elab`, `#eval`, `decide` | none |
| Declarations unreachable from the target | 6 of 340: two `rfl` simp lemmas and four helpers that sibling targets use (`close₁`, `toHead`, `StdRed.conv`, `StdRed.to_var`) |
| The shared library compiles as a whole, `Checks.lean` included | PASS |

Not re-run: the four negative controls. They exercise the judge and the trusted inputs, and neither changed.

**Findings after the cleanup.**

- **Finding 1 is resolved.** This workspace and sibling (a) now take the same files from one place.
- **Finding 2 is resolved.** The check is `Tronci.Checks.fullAdequacy_church_tail` in the shared library. Compile it with `bash targets/lean.sh targets/open-type-theory/shared/Proofs/Tronci Submission/Checks.lean`. The rebuild steps in the appendix are no longer needed.
- Finding 3 stands. Finding 4 stands: the original conjecture's workspace still has its own 44 modules and was not touched.

**Record keeping.** The sources of the first accepted proof, which the body of this review identifies by manifest, were never committed and are no longer in the tree. A copy is in `/tmp/claude-1000/s/592007154509/scratchpad/pre-cleanup-backup-2026-12-13.tar.gz` (SHA-256 `71da983ee9c3e337bbc7787d2876ba1ec76274fb725e1a01b557915ffb715e95`). That path is temporary.

The reproduction block in §6 still works as written. Its last line now prints the source manifest given in this addendum.
