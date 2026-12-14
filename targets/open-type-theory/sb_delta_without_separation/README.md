# Church’s delta need not give a separator

**An infinite family of distinct closed β-normal terms can have one λ-definable equality test but no λ-definable injection into the Church numerals.**

The single judged declaration in [Submission.lean](Submission.lean) is

```lean
theorem sb_delta_without_separation :
    ∃ d : Nat → Term, IsNormalFamily d ∧ (∃ Δ, IsDiscriminator d Δ) ∧ ¬ Separable d
```

## Definitions and scope

[Statman–Barendregt, Theorem 20](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L414) equates (iii) and (v) for an infinite **V-set**, which by [Definition 16](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L368) is recursively enumerable and β-closed. Here we keep the [discriminator equations](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L378) and [Definition 6](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L140) but drop the enumeration hypothesis. This answers a project question. It does not contradict Theorem 20.

* [IsNormalFamily and IsDiscriminator](Support/TronciQuote.lean#L46) require distinct closed normal representatives and a **single closed** Δ returning `T = λa b.a` on equal indices and `F = λa b.b` on unequal ones.
* [Separable](Support/StatmanBarendregt.lean#L145) requires one closed D with `D dᵢ =β c_{label(i)}` where `cₖ = λf z.fᵏ z`. Any injective labels are allowed; they need not exhaust ℕ or follow the order of the family.
* All equations use [β-conversion](Support/Tronci.lean#L98), not η. [discriminator_iff](Support/StatmanBarendregt.lean#L88) and [isSeparator_iff](Support/StatmanBarendregt.lean#L153) extend the tests to the whole β-closure among closed terms. The enumeration in [Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237) would give a separator by the [separately proved search theorem](../sb_delta_implies_separable/README.md), so this family cannot have such an enumeration. That consequence and the paper's computability bridge are context, not premises of the judged proof.

**Literature.** We have found no earlier proof, but the check is incomplete.

* S. Gaborovič, *Discriminators in Lambda Calculus*, J. Computing and Information Technology 3(4), 1995, pp. 255–277 ([local scan](../sources/gaborovic-1995-discriminators-lambda-calculus.pdf)). On p. 256 it lists "numeral system ⇒ separable ⇒ completely discriminable ⇒ discriminable" and asserts "The preceding implications are proper", with no proof or example of a completely discriminable set that is not separable.
* Gaborovič's separability asks for a bijection onto the numerals (p. 255, Example 5.9, Prop. 5.8), which is stronger than Definition 6. A family with no injective separator has no separator in his sense either. So this result proves his claim for closed β-normal families, and in the stronger form with injective labels.
* S. Ronchi Della Rocca, *Discriminability of infinite sets of terms in the D∞-models of the λ-calculus*, CAAP '81, LNCS 112, pp. 350–364, studies complete discriminability of non-uniform sets. Only its two-page preview (pp. 350–351) has been read, so priority against it has not been checked.

## 1. Reduce the construction to a graph of applications

A vertex is a pair of closed normal terms `(M,N)` with `M N =β T`. Call M a lock and N its key. Join two vertices when **both** crossed applications return F. A colouring is one closed P returning a Church numeral on every vertex and different numerals at the ends of each edge. There is no condition on other inputs. See [Fits and Paints](Submission/Handshake.lean#L14).

We will show that every P numeric on this domain has a monochromatic edge. This does not mean that the entire graph is a discriminator family: some crossed applications need not even terminate. Step 5 chooses at most two vertices per tag to obtain the actual family.

## 2. Find two keys with the same label at a common lock

Write `I = λx.x`, `Wᵣ(t) = λ_₁ … _ᵣ.t`, and `u^[r]` for r separate arguments equal to u. Two results about nonlinear λ-terms from the project's Tronci work are reused **with their proofs**:

* [Guards.inseparable](Submission/Barrier.lean#L48) compares I with `Qₙ`. In any fixed open context whose value at I is a bare variable, for sufficiently large n any bare-variable answer at `Qₙ` is the same variable.
* [Checkpoint.limit](Submission/Double.lean#L102) implies the same statement for `Dₘ`, a two-stage guard. Its conclusion synchronizes the exposed head and argument list; use the case of an empty list.

Why these results apply to arbitrary programs, even ones that duplicate their input, is important. The [simulation for Q](Submission/Bridge.lean#L152) inducts on a successful run at I. At a call to the guard it also runs the argument on [fresh variables](Submission/Probes.lean#L132), using no more steps than the remaining computation. An argument returning the first variable with the right number of pending arguments passes the [nested frames](Submission/Guards.lean#L129) unchanged. Other responses leave too many lambdas or too many pending arguments to be a bare answer. The [simulation for D](Submission/Double.lean#L45) uses two widths instead of repeated frames. It tracks [a particular stack slot](Submission/Wall.lean#L9) even when a nested call returns more arguments than the outer width. The larger, inner checkpoint then detects the imbalance.

Neither theorem promises convergence. Here convergence follows from totality of the proposed colouring on vertices. To compare a label to `cₖ`, apply [Church equality](Submission/Delta.lean#L204) and supply two distinct free variables as branches. The guard results then apply to the two possible answers; see [Blind.lean](Submission/Blind.lean).

The [two keys](Submission/LockRun.lean) are `P₀ = I` and `P_d = Qₙ`, with `d = n+1`. Each satisfies `Pᵣ I =β I` and, for **every** h,

```text
Pᵣ h =β h A₁ … Aᵣ.
```

The arguments may depend on h. The common lock `B = λx.x I T` accepts both keys. Fix the label of `(B,I)`. By the first guard result applied to `P B [·]`, choose n so that `(B,Qₙ)` has that very label. From now on **n is fixed**.

## 3. Change the locks separately, preserving the label

Balance a key of excess r by `Xᵣ(x) = λh.Wᵣ(x h)`. Change the common lock using the context

```text
Cᵣ(z) = λx. z (Xᵣ(x)) I^[r+1] T.
```

With z = I this reduces to B. With z = `Dₘ`, for `m ≥ r`, it reduces to the following lock with `U = Jₘ`, the outer padding of the checkpoint. Here `Kₘ` is the checkpoint's [inner test](Submission/Checkpoint.lean#L12).

```text
Lᵣ,ₘ,U = λx. x (Wₘ(λk.k (Xᵣ(x)))) U^[m−r] Kₘ U^[m] I^[r+1] T.
```

[Interlock.lean](Submission/Interlock.lean) defines these terms; [via_base, via_armed and right_body](Submission/LockRun.lean) verify the equations. The r missing slots before `Kₘ` come from applying `Xᵣ(x)` inside the checkpoint: its r unused binders consume the first r padding slots.

**The right key works for every U.** When `x = Pᵣ`, the r emitted arguments and the next `m−r` slots are exactly what the first `Wₘ` discards. Its body therefore receives `Kₘ`, which in turn receives `Xᵣ(Pᵣ)` and drops the next m slots. Inside, the wider test does the same calculation at width `Checkpoint.B m ≥ m`, using its own fixed padding. It returns `Xᵣ(Pᵣ)`. The final `I^[r+1] T` gives `Pᵣ I T =β T`. Every closed normal U gives a [closed](Submission/LockRun.lean) and [normal](Submission/LockForm.lean) lock.

For each fixed r, the second guard theorem now compares `P (Cᵣ(I)) Pᵣ` with `P (Cᵣ(Dₘ)) Pᵣ`. Both are numeric, since the corresponding locks reduce to valid vertices. Pick m beyond **both** cutoffs and at least d. This order avoids assuming a uniform cutoff across changing contexts.

## 4. Make the wrong keys fail without affecting either label

For fixed r,m, the label of `(Lᵣ,ₘ,U,Pᵣ)` is independent of U. Indeed the equality observation of Step 2 is total to bare variables for **all closed normal U**. [Pull back](Submission/Probes.lean#L24) one successful spine computation through substitution for U. The open computation cannot first demand U with a finite stack: substituting a closed normal term with more unused binders than that stack would leave a λ at the head. So it exposes the same bare variable independently of U. This is the [blindAll](Submission/Blind.lean) step of [stable](Submission/Unpaintable.lean).

Now put the wrong key `Pₛ` into `Lᵣ,ₘ,U`, where `s ≠ r` and `s ≤ m`. After the s emitted arguments, the wait consumes `m−s` more. The next slot is a U **before** `Kₘ` if `s > r`, and a U **after** it if `s < r`. Counting the latch's argument and the final suffix, that U receives exactly `m+s+3` arguments. Set `U = W_{m+s+3}(F)` to obtain F. See [wrong_body](Submission/LockMiss.lean).

Thus with a different choice of padding for each lock we get

| | `I` | `Qₙ` |
|---|---|---|
| `L₀,ₘ,W_{m+d+3}(F)` | T | F |
| `L_d,ₘ,W_{m+3}(F)` | F | T |

The diagonal labels are still equal. This contradicts proper colouring ([impossible](Submission/Unpaintable.lean)).

## 5. Diagonalize against all candidate separators

[HandshakeDiagonal.lean](Submission/HandshakeDiagonal.lean) lists all terms `Dᵢ`. For each closed candidate take the program `λM N.Dᵢ ⟨c₂ᵢ,M,N⟩`, where `⟨a,b,c⟩ = λs.s a b c`. It fails to colour the graph.

* If it fails to be numeric somewhere, take that vertex with tag `2i`, and a filler with tag `2i+1`.
* Otherwise choose a monochromatic edge. Give **both** endpoints tag `2i`. This is why projection onto the tag does not separate the family.

Open candidates merely get fillers. Choice of the two entries per row need not be effective. All triples are closed normal forms. One fixed Δ compares tags and returns F on mismatch; on a match it applies the first lock to the second key. The vertex and edge equations prove the required truth table, which itself forces distinctness. Each closed candidate fails at its own row. This proves the [challenge](Challenge.lean).

## Proof and verification

From the repository root:

```sh
ws=targets/open-type-theory/sb_delta_without_separation
bash targets/lean.sh "$ws"
bash targets/judge.sh --expect 660e326049f92f21ac56c41417ef55f2e1682b82ede446eeec98eb79c30cc674 "$ws"
```

On 2026-12-14 UTC the pinned judge **ACCEPTED** `sb_delta_without_separation` against [Challenge.lean](Challenge.lean). Statement comparison and the axiom check (`propext`, `Quot.sound`, `Classical.choice` allowed) passed. Both the Lean default kernel and NanoDa reported success. The [opposite statement](../sb_delta_implies_separable_unconditional/Challenge.lean) is therefore false.

See [research notes](notes/research.md) for the construction history, bounded experiments and definition checks. The judge checks the formal statement and proof, not the literature interpretation.
