# sb_delta_without_storage — working notes

Status: solved (`sb_delta_without_storage`, pinned judge ACCEPTED 2026-12-14 UTC).

## Current plan

Diagonalize against all terms at once. The row at `i` consists of just two pairs
`⟨cᵢ,I⟩`, `⟨cᵢ,c₁⟩`, where `I = λx.x` and `c₁ = λx y.x y`. The catalogue
suggests an infinite row of padded identities and a reduction via storage ⇒ δ.
Here the two columns are β-distinct but differ by η-expansion. A direct
three-run simulation proves the local obstruction, without that implication,
βη-confluence, or the infinite-row argument. Picking only one column per row
leaves the Church tag available as a complete invariant.

## Lemmas proved (Submission/…)

- [`EtaStorage.lean`](../Submission/EtaStorage.lean): `StoresAt` is the
  pointwise clause of `isStorageOperator_iff`. `Marked` relates two copies
  carrying opposite dummy arguments and a third carrying η-expansions instead.
  `ren`, `sub`, `inst` preserve this relation through binders and duplication.
  `step` matches one spine step of the third term by one on each marked term;
  `replay` iterates. `output` uses `steps_of_head` from the shared `Runs.lean`
  and `HeadRed.output_unique` to get exact equality of the two marked outputs.
  By `collapse` their agreement forces equality with the third output.
  `conv_of_stores` transfers this to β-conversion of the stored inputs.
- [`TaggedIdentity.lean`](../Submission/TaggedIdentity.lean): `trial_conv`
  contracts the two marked versions of `I` under binders. `missed` rules out
  storing both columns using normal form uniqueness. `family` proves normality,
  closure and injectivity for every choice. `project` recovers `cᵢ`;
  `discriminator` uses shared [`Delta.lean`](../Submission/Delta.lean)'s
  `eqNum_conv` (zero tests of both truncated differences).
- [`Submission.lean`](../Submission.lean): `Countable` for raw finite syntax,
  `exists_surjective_nat`, and `Classical.skolem` give the diagonal. Listing
  even open terms costs nothing: a genuine closed operator must occur.

## Experiments (what, bounds, result, script)

Disposable scratch script `sb-eta.py` (Python, de Bruijn trees). Enumerated the
2,622 closed terms `O` of sizes 1–9 inclusive, one node per variable, λ and
application, allowing redexes. For `i = 0,1,2`, weak-head reduced
`O ⟨cᵢ,c₁⟩ f` for at most 30 contractions. Of 7,866 trials, 7,100 stopped
without `f` applied to exactly one argument, 23 hit the bound, 743 returned
`f u`. For each success, ran the same operator with `c₁` replaced by
`λx.(λ_.x) B` for `B = T,F`: both runs also returned unary `f` in exactly
the same number of steps. The marked answers differed in 401 trials. In the
other 342, both answers were syntactically equal to `u`. Also checked
`λd f.d F f I` at tag 2: it forces the payload and returns `f I` in seven
steps on all three presentations. These checks test the simulation invariant,
not universal storage, and are not part of the proof.

## Dead ends

None needed. Directly identifying the β classes of `I` and `c₁` by η would
be invalid. Instead the expansion is only a rule of the auxiliary relation;
its application contracts by genuine β in the matched trace.

## Literature

- [Statman–Barendregt (2005)](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L26),
  Def. 1(iv–v) for numerals and pairs, [Remark 3, item 4](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L82)
  for `I =βη c₁`, [Defs. 16–17](../../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L368)
  and Theorem 20 for the RE restriction. This target keeps the δ equations but
  drops enumerability, and adds storage. It is not a refutation of Theorem 20.
- [Nour (1997), §3.1](../../sources/nour-arxiv-0905.0574.txt#L283): proper
  storage has a fixed closed representative *before* the presentation is given.
- TheoremSearch (`both`, first `cs.LO`, then author Nour) located [*On Storage
  Operators*, Theorem 4.2(3)](../../sources/nour-arxiv-0905.1099.txt#L343):
  a sufficient condition for finite sets with **distinct** βη-normal forms.
  It concerns the more general substitution-based notion and does not supply
  the obstruction proved here. No external storage or separation theorem is assumed.

## Definition issues

None found on rereading the trusted definitions after acceptance.

- `IsNormalFamily` requires full β-normality, no free variables and syntactic
  injectivity modulo α, not η-normality. `Conv` has no η-rule. `I` and `c₁`
  are therefore genuinely different; they compete **within** each row, never
  both appearing at the same tag in the final family. The tags of different
  rows are β-distinct. The single closed `delta` meets both boolean equations
  for all indices, hence the closed-range formulation by `discriminator_iff`.
- `IsStorageOperator` fixes one closed representative per index before ranging
  over presentations. `StoresAt` uses exactly the arbitrary-continuation
  formulation proved by `isStorageOperator_iff`, and `conv_of_stores` needs
  only the continuation `var 0`. Both marked presentations and the expanded
  input are closed, so this variable is fresh for each. No assumption of
  normality of the output or of reduction inside `f τ` enters: `HeadStep`
  cannot reduce an argument there, and `HeadRed.output_unique` is syntactic.
- `HasStorageOperator` quantifies over one closed term for the whole family;
  a surjection onto *all* terms covers every such candidate. The choice of
  columns is in Lean, not a presumed λ-computation. No enumerability condition
  or successor is present in the target. This result concerns proper storage,
  not the substitution-based `HasKrivineStorageOperator`.

## Log

- 2026-12-14 UTC: Tested the two-column invariant and proved the simulation,
  tag comparison and diagonal. `lean.sh` and `sync.sh --check` passed; pinned
  judge ACCEPTED (statement, axioms, Lean default, NanoDa). Reread definitions
  and wrote the [proof guide](../README.md).
