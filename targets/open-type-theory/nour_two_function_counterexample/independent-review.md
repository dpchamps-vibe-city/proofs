# Independent review: Nour’s two-function counterexample

- **Date:** 2026-12-13 UTC
- **Target:** `nour_two_function_counterexample`
- **Reviewer:** GPT-6.3 Astra. I reviewed the existing submission and ran additional Lean checks outside it.

**Verdict: PASS for the adequacy formulation.** The mathematical refutation follows from the checked result and [Nour’s Theorem 1](https://arxiv.org/html/0905.0755#S3). The judge did not check the all-arities implication of that theorem. Two low-severity documentation findings remain open.

## What the submission proves

The [challenge](Challenge.lean) and [submission](Submission.lean) fix the same primitive recursive functions `f,g` **before** quantifying over numeral systems `d`. They prove

```text
(Rep d f ∧ Rep d g) ↔ Adequate d
```

and derive the existential version with `Computable f` and `Computable g`. Only the representing λ-terms can vary with `d`. This is the quantifier order required to refute [Nour’s §4 conjecture](https://arxiv.org/html/0905.0755#S4.p12).

I checked the following possible sources of a false positive against [Nour, §§2–3](https://arxiv.org/html/0905.0755#S2):

| Objection | Review result |
|---|---|
| Successor or zero test is already assumed. | [`Nour.IsNumeralSystem`](../shared/Support/Nour.lean#L39) requires only injectivity, closedness and βη-normality. Unlike [`Tronci.IsNumeralSystem`](../shared/Support/Tronci.lean#L143), it assumes no operations. [Barendregt’s example](../shared/Support/Nour.lean#L137) witnesses nonvacuity. |
| Closed representatives change the question. | [`rep_iff`](../shared/Support/Nour.lean#L109) closes an open representative by substitution, leaving every input and output numeral unchanged. The equations use [β-conversion alone](../shared/Support/Tronci.lean#L98). |
| The two generators are merely set-theoretic. | [`prim_f` and `prim_g`](Submission/Pair.lean#L23) prove primitive recursiveness of the explicit pair without assuming any effective form of Sierpiński’s theorem. |
| A numeric test is silently identified with a Church boolean. | The [root proof](Submission.lean#L12) composes representatives and invokes [Böhm separation](../nour_bohm_separation/independent-review.md) on `d₀,d₁`. [`boolean_of_numeric`](Submission/Represent.lean#L36) postcomposes with that one closed separator. |
| The converse needs a value for `P d₀` or assumes the all-arities result. | [Doubling](Submission/Represent.lean#L87), [parity splitting](Submission/Represent.lean#L111) and [truncated predecessor](Submission/Represent.lean#L43) guard the predecessor calls. The discarded branches need no equation at zero. The proof constructs just this pair. |

The arithmetic checks out independently. The [four cases](Submission/Pair.lean#L12) partition ℕ into odd numbers, `4n+2`, `8n+4` and `8n`. Since `t(n) = g(f³(n)) = 2n+1`, the three words `g ∘ t`, `g ∘ f ∘ t` and `g ∘ f² ∘ t` give successor, truncated predecessor and the numeric zero test. There is no conflict with Nour’s Theorems 2–4. They show that no two of the three standard operations suffice. The generators `f,g` are a different pair.

## Findings

### Low — The numeric zero test can already return Church booleans

[README §2](README.md#2-recover-adequacy-by-composition) says the last word returns `d₀` or `d₁`, “not a boolean.” I checked the following counterexample to that wording in Lean. Let `I = λx.x` and define:

```text
Q       = λu v.F
box(p)  = λa b.a Q p
d₀      = T
d₁      = F
dₙ₊₂    = box(dₙ₊₁)

Z = λx.x I (λu.F) T
P = λx.x F T
S = λx.Z x F (λa b.a Q x)
```

The sequence is injective, closed and βη-normal. `box(p) A B =β A Q p`, so `P` removes the outer box and `Z` returns `F` on every box. On the first two terms, `Z T =β T`, `Z F =β F` and `P F =β T`. Thus `S` maps `T` to `F` and wraps every positive numeral in a box.

I verified adequacy, representability of the pair, and that **every closed representative of the numeric test on this system is already a zero test**. This is not a counterexample to the theorem. The general construction still needs to work when `d₀,d₁` are not the required booleans.

**Suggested replacement:** “The last word returns `d₀` or `d₁`, which need not be `T` and `F`, respectively.”

### Low — The pair adapts Sierpiński’s construction

I compared [README §1](README.md#1-encode-three-operations-in-two-functions) with [Sierpiński, 1935, pp. 209–211](https://doi.org/10.4064/fm-24-1-209-212) and [Banach, 1935, pp. 5–6](https://doi.org/10.4064/fm-25-1-5-6). Both composition formulas are correctly attributed.

Sierpiński’s auxiliary shift maps every block `Eᵢ` of a disjoint countable partition to `Eᵢ₊₁`. Such a shift cannot fix a point, whereas doubling fixes `0`. The three-map argument needs only the first three blocks and the remainder: `2n+1`, `4n+2`, `8n+4`, and `8n`. Doubling sends the first two blocks onto the next ones, and its third iterate maps ℕ bijectively onto the remainder. The words work exactly as claimed without a shift on the whole infinite partition.

**Suggested replacement:** “The checked pair adapts Sierpiński’s three-function construction, retaining his composition words.” This review makes no claim of novelty or priority.

## What remains for a literal Lean refutation

[Nour, §3](https://arxiv.org/html/0905.0755#S3) allows any finite arity `p`. For each total recursive `h : ℕᵖ → ℕ`, a **single** term `H` must work on every tuple:

```text
H (d n₁) … (d nₚ) =β d (h(n₁,…,nₚ)).
```

Write `AllRec d` for representability of every such function. The literal refutation replaces `Adequate d` on the right of the accepted equivalence by `AllRec d`.

- `AllRec d → Rep d f ∧ Rep d g` follows by specializing to arity one. The checked pair theorem then gives `Adequate d`.
- `Rep d f ∧ Rep d g → Adequate d` is already checked. **Only `Adequate d → AllRec d` needs the external theorem.** The README correctly discloses this dependency.

I compiled the following check against the submission in a temporary workspace. It proves nullary representability, agreement with `Rep` at arity one, `AllRec d → Adequate d`, and the exact equivalence between the all-arities claim for this fixed pair and the missing implication. `refute` takes that implication as an explicit argument; it does not prove it. None of these review lemmas is a judged target.

<details>
<summary>Reproduce the all-arities check as AllArities.lean</summary>

```lean
import Submission

namespace Nour.Review
open Tronci

def RepN (d : ℕ → Term) {p : ℕ} (h : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ H : Term, ∀ ns : Fin p → ℕ,
    Conv ((List.ofFn fun i => d (ns i)).foldl Term.app H) (d (h ns))

def AllRec (d : ℕ → Term) : Prop :=
  ∀ (p : ℕ) (h : (Fin p → ℕ) → ℕ), Computable h → RepN d h

def Conjecture : Prop :=
  ¬ ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    ∀ d, IsNumeralSystem d → ((Rep d f ∧ Rep d g) ↔ AllRec d)

theorem nullary (d : ℕ → Term) (h : (Fin 0 → ℕ) → ℕ) : RepN d h := by
  refine ⟨d (h Fin.elim0), fun ns => ?_⟩
  have e : ns = Fin.elim0 := funext (fun i => i.elim0)
  subst ns
  simp only [List.ofFn_zero,List.foldl_nil]; exact Conv.refl _

theorem unary {d : ℕ → Term} (hd : IsNumeralSystem d) (h : ℕ → ℕ) :
    Rep d h ↔ RepN d (fun ns : Fin 1 → ℕ => h (ns 0)) := by
  rw [rep_iff hd]
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H, fun ns => by simpa [List.ofFn_succ] using hH (ns 0)⟩
  · rintro ⟨H, hH⟩
    exact ⟨H, fun n => by simpa [List.ofFn_succ] using hH (fun _ => n)⟩

theorem AllRec.unary_rep {d : ℕ → Term} (a : AllRec d) (hd : IsNumeralSystem d)
    {h : ℕ → ℕ} (c : Computable h) : Rep d h := by
  apply (unary hd h).mpr
  apply a 1
  exact c.comp (Computable.fin_app.comp Computable.id (Computable.const (0 : Fin 1)))

theorem all_to_adequate {d : ℕ → Term} (hd : IsNumeralSystem d) (a : AllRec d) : Adequate d := by
  obtain ⟨cf, cg, eqv⟩ := nour_explicit_pair
  exact (eqv d hd).mp ⟨a.unary_rep hd cf.to_comp, a.unary_rep hd cg.to_comp⟩

theorem fixed_pair_iff : (∀ d, IsNumeralSystem d → ((Rep d f ∧ Rep d g) ↔ AllRec d)) ↔
    (∀ d, IsNumeralSystem d → Adequate d → AllRec d) := by
  have eqv := nour_explicit_pair.2.2
  exact ⟨fun pf d hd ad => (pf d hd).mp ((eqv d hd).mpr ad),
    fun bridge d hd => (eqv d hd).trans ⟨bridge d hd, all_to_adequate hd⟩⟩

theorem refute (bridge : ∀ d, IsNumeralSystem d → Adequate d → AllRec d) :
    ¬ Conjecture := by
  obtain ⟨f, g, cf, cg, h⟩ := nour_two_function_counterexample
  exact fun no => no ⟨f, g, cf, cg, fun d hd =>
    ⟨fun pair => bridge d hd ((h d hd).mp pair),
     fun a => ⟨a.unary_rep hd cf, a.unary_rep hd cg⟩⟩⟩

#print axioms all_to_adequate
#print axioms fixed_pair_iff
#print axioms refute
end Nour.Review
```

Save the block as `AllArities.lean` beside `Submission.lean` in a scratch copy. From the repository root run `bash targets/lean.sh "$ws" AllArities.lean` with `ws` pointing to that copy.

</details>

## Independent verification

On a clean source copy, `targets/lean.sh` succeeded and the [pinned judge](README.md#proof-and-verification) returned **ACCEPTED** for both named theorems. Statement comparison, the axiom check, Lean default and NanoDa passed. The report matched the workspace report byte-for-byte. On a separate copy, `judge.sh --check` rejected the incomplete starter at the axiom check. `#print axioms` for the two submitted theorems and the additional review checks reported only `propext`, `Classical.choice` and `Quot.sound`.

| SHA-256 | Value |
|---|---|
| Trusted inputs (`judge.sh --pin`) | `76efeb053471cbb399fe608d2c8c1f2656d1a6e77f0e5a7fe202d973b1e72b5c` |
| Submission source manifest | `582ebc8104fbb9ef05765764ea323c0deec4dbeddbc3192c46a86fd42de65534` |
| Judge report | `6029b0b66f073599066125574f7418170d0a67cb1ea101d55a1ab19d018d5482` |

The pin covers trusted inputs, not the submitted proof. In the workspace, the manifest command is `(export LC_ALL=C; sha256sum Submission.lean Submission/*.lean | sha256sum)`. The [Böhm module](Submission/Bohm.lean) matched both the [separately judged copy](../nour_bohm_separation/Submission/Bohm.lean) and the [shared source](../shared/Proofs/Nour/Submission/Bohm.lean) byte-for-byte.
