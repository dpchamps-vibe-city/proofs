# Church’s delta without proper storage

**There is an injective family of closed β-normal terms with a single λ-definable equality test but no proper storage operator.**

The judge checks this declaration in [Submission.lean](Submission.lean):

```lean
theorem sb_delta_without_storage :
    ∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ HasStorageOperator d
```

## Definitions and scope

[The family and discriminator](Support/TronciQuote.lean#L46) use β-conversion, **not** βη-conversion. One closed `Δ` must return Church `T` on `dₘ,dₙ` when `m = n` and `F` otherwise. [The trusted equivalence](Support/StatmanBarendregt.lean#L88) extends this test to the β-closure of the range among closed terms.

[Proper storage](Support/Tronci.lean#L164) requires one closed `O` and, for each index, a fixed closed `τᵢ =β dᵢ` such that for **every** `θ =β dᵢ` and fresh `f`, head reduction takes `O θ f` to `f τᵢ`. The argument delivered to `f` must be the same syntax for every presentation, even if it contains redexes. This is [Nour’s §3.1 condition](../sources/nour-arxiv-0905.0574.txt#L283) without requiring numeral-system operations.

This is a project extension. It retains the equations of [Statman–Barendregt (2005), Def. 17(iii)](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L368) but drops the [enumerator of Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237). It does not contradict Theorem 20, which assumes an infinite V-set. The source results provide context, not proof premises.

## 1. Give each tag two possible payloads

Use [Def. 1(iv–v)](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L26) for Church numerals `cᵢ = λf x.fⁱ x` and pairs `⟨a,b⟩ = λs.s a b`. At each tag `i` consider

```text
sᵢ = ⟨cᵢ, λx.x⟩          tᵢ = ⟨cᵢ, λx y.x y⟩.
```

The payloads are `I` and `c₁` from [Remark 3, item 4](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L82). They differ by η-expansion, yet are distinct β-normal forms. Both pairs are [closed and β-normal](Submission/TaggedIdentity.lean#L29). Only **one** will be selected at each tag.

## 2. Show that no operator stores both pairs at one tag

Assume `O` stores both. Besides the expanded input `tᵢ`, run `O` on [two presentations of `sᵢ`](Submission/TaggedIdentity.lean#L56) whose payloads are

```text
λx.(λ_.x) T             λx.(λ_.x) F.
```

Each reduces to `I` under the binder. Proper storage therefore requires the *same* answer `f τ` on these two presentations. Call the answer on `tᵢ` instead `f υ`.

[Marked](Submission/EtaStorage.lean#L21) relates the three runs. It respects variables, application and abstraction. Its extra rule relates `(λ_.a) T`, `(λ_.b) F` and `λw.c w` whenever `a,b,c` are related and the new binder is fresh. The relation survives simultaneous substitution, including any duplication of markers. A run ending at `f υ` [cannot enter a leading λ](Submission/Runs.lean#L86), so it suffices to match spine steps. The only special case in [the simulation](Submission/EtaStorage.lean#L78) is

```text
(λ_.a) T x  →  a x       (λ_.b) F y  →  b y       (λw.c w) z  →  c z.
```

Each arrow is one β-step. Replaying the expanded run gives related outputs headed by `f`. By [uniqueness of the delivered argument](Support/Tronci.lean#L573), the first two arguments must both be `τ`. No marker can remain: its two copies would have different arguments `T` and `F`. Thus [the third argument is also `τ`](Submission/EtaStorage.lean#L106). This implies `sᵢ =β τ =β tᵢ`, contradicting [uniqueness of β-normal forms](Support/Tronci.lean#L518). Hence [every candidate misses at least one column](Submission/TaggedIdentity.lean#L63).

## 3. Choose the family and compare its tags

[Enumerate all finite terms](Submission/TermListing.lean) as `O₀,O₁,…`, including every closed operator. At `i` choose a pair missed by `Oᵢ` and call it `dᵢ`. The choice is classical; no program for it is required. If any closed operator stored the family, it would occur at some `i` and store `dᵢ`, contrary to the choice.

For **every** choice, [`dᵢ T =β cᵢ`](Submission/TaggedIdentity.lean#L73). Distinct tags make the family injective. The [same closed discriminator](Submission/TaggedIdentity.lean#L85) works independently of the payloads:

```text
Δ = λx y.eqNum (x T) (y T).
```

[Church equality](Submission/Delta.lean#L204) tests that both truncated differences are zero. Thus equality needs only the tag even though storage must recover the entire pair.

## Proof and verification

The pinned judge **ACCEPTED** [Submission.lean](Submission.lean) against [Challenge.lean](Challenge.lean) on 2026-12-14 UTC. Statement comparison, the permitted-axiom check (`propext`, `Quot.sound`, `Classical.choice`), Lean default and NanoDa all passed. From the repository root:

```sh
ws=targets/open-type-theory/sb_delta_without_storage
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 9468072b380940bb6a2a239c0de0942c402cc172db41d9ce27176ea33d055a6d "$ws"
```

See [research notes](notes/research.md) for the finite experiment and definition checks.
