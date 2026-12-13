# First independent review: `tronci_storage_implies_adequacy`

- **Reviewer:** Claude (Fable 5.2), in a session separate from the proving agent.
- **Date:** 2026-12-12 (local time; the judge's acceptance is logged as 2026-12-13 UTC).
- **Stance:** adversarial. Each section below is an attempt to break the claim, followed by what happened.
- **Independence:** I contributed nothing to the proof. Earlier the same day the proving agent asked me to explore the counterexample direction; I had only read background material when the proof was accepted, and I sent nothing back.

## Claim under review

> Tronci's conjecture holds in the pure untyped λ-calculus: every numeral system that has a storage operator is adequate (has a closed predecessor).

Formally, in `Submission.lean`:

```lean
theorem tronci_storage_implies_adequacy :
    ∀ d : Nat → Term, IsNumeralSystem d → HasStorageOperator d → IsAdequate d
```

with all definitions taken from the trusted file `Support/Tronci.lean`.

## Verdict

**I could not break it.** The acceptance is reproducible from sources, the judge rejects the cheats I tried, the trusted definitions are unmodified and match Nour's 1997 paper, the hypothesis is satisfiable, and the result is consistent with the literature I could find. The informal argument is coherent as I read it.

For the result to be wrong, one of the following would have to hold:

1. both the Lean kernel and NanoDa accept an invalid proof, or the export and comparison tooling has a bug that my negative controls did not expose;
2. the definitions in `Support/Tronci.lean` differ from the intended ones in a way that I and the proving agent both missed;
3. the conjecture intended by Tronci differs from the one Nour records.

I consider all three unlikely, and the second and third are the ones a human specialist should confirm.

## Artifacts reviewed

| Item | Value |
|---|---|
| Proof | `Submission.lean` plus 44 modules in `Submission/` (45 files, 6,107 lines) |
| SHA-256 of `cat Submission.lean Submission/*.lean` | `07c52f6f27062dff9c6d63f8ca8552b3b069801a0ad3d158e01133cab6534b7c` |
| Trusted definitions | `Support/Tronci.lean` (symlink to `shared/Support/Tronci.lean`), SHA-256 `f4c41ab33797384f24169942d62667df6d732db6cb0826f1f2d06013d223569a` |
| `Challenge.lean` SHA-256 | `99e3aecc7071e24c93b53f8b5d40e9438d24c3a976a77d7ac7da4568e24c5d9d` |
| Trusted-input digest (`judge.sh --pin`) | `04aa9cd699dceaf9ba8b19244381b50eb24ce873244f7ab5243339ff76314663` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Judge image | `proof-harness:numerics-v1`, id `sha256:ec78ee06ecc93ae8f68055f3555326f8a3899e806e3cf858243af887e273614a` |

The proof hash was the same at the start and at the end of this review.

## Attack 1: is the acceptance real?

I copied only the `.lean` sources, `Challenge.lean` and `config.json` to an empty directory (no cached `.olean` files, no prior `.judge/` output) and ran `targets/judge.sh` on the copy. The copy has the same trusted-input digest as the live workspace.

**Result: ACCEPTED, exit code 0, about 18 seconds.** `compare_statements` and `check_axioms` succeeded, and both the Lean kernel and NanoDa reported success.

The steps marked `skipped` in `report.json` are expected. The script builds and exports the challenge and the submission in separate networkless containers, then hands both exports to the comparator, so the comparator's own build and export steps do not run.

## Attack 2: can this judge say no?

A judge that accepts everything proves nothing, so I ran three altered copies through it.

| Alteration | Verdict |
|---|---|
| Replaced the last line of `Meter.gate` (a helper deep in the chain) with `sorry` | REJECTED at `check_axioms` |
| Declared `axiom cheat` with the target statement and proved the theorem from it | REJECTED at `check_axioms` |
| Kept the theorem name but proved a different, trivial statement | REJECTED at `compare_statements` |

## Attack 3: hidden assumptions and escape hatches

- A separate `#print axioms tronci_storage_implies_adequacy`, compiled with the local toolchain rather than the judge, reports only `propext`, `Classical.choice` and `Quot.sound`.
- A scan of all 45 files found no `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`, `macro`, `elab`, `syntax`, `notation`, `instance`, `attribute`, `set_option`, `run_cmd` or `initialize`. The only matches were ordinary words inside comments.
- Every `import` is either `Submission.*` or `Support.Tronci`.
- No submission file redefines a trusted name (`Term`, `Beta`, `Conv`, `HeadRed`, `IsStorageOperator`, and so on).

## Attack 4: were the trusted inputs changed?

- The workspace's `Support/Tronci.lean` is a symlink to the shared file, and the two have the same hash.
- The shared file was last modified at 14:47:25. The earliest proof file is from 15:12:19 and the last from 20:44:42. `judge.sh` dates from 14:06:44.
- The judge copies `Support/` over the submission's files, so a submission cannot shadow the trusted module.

The digest in the table above covers this workspace alone. The pinned command covers this workspace and `tronci_counterexample` together; see the addendum, where that digest is checked and matches.

## Attack 5: does the Lean statement say what the paper says?

I had §2.1 and §3.1 of Nour's paper (arXiv 0905.0574) fetched and compared them with `Support/Tronci.lean`, which I read in full.

| Notion | Paper | Lean | Match |
|---|---|---|---|
| Numeral system | "une suite de λ-termes normaux clos distincts" with closed `S_d`, `Z_d` | `IsNumeralSystem`: `Normal`, `Closed`, `Injective`, closed `S` and `Z` | yes |
| Successor, zero test | `(S_d dₙ) ≃β dₙ₊₁`, `(Z_d d₀) ≃β T`, `(Z_d dₙ₊₁) ≃β F` | `IsSuccessor`, `IsZeroTest`, with `T = λx.λy.x`, `F = λx.λy.y` | yes |
| Adequate | closed `P_d` with `(P_d dₙ₊₁) ≃β dₙ` for all n | `IsAdequate`, `IsPredecessor`; nothing required at `d₀` | yes |
| Storage operator | closed `O_d`; "pour tout n, il existe un λ-terme clos τₙ ≃β dₙ, tel que, pour tout θₙ ≃β dₙ, (O_d θₙ f) ≻ (f τₙ)" | `IsStorageOperator`: same quantifier order, closed `τ`, all `θ`, exact head reduction to `f τ` | yes |
| `≻` | "après quelques pas de réductions de tête" | reflexive-transitive closure of `HeadStep` | yes |
| `≃β` | β only, no η | `EqvGen Beta` | yes |
| Conjecture | "Un système numérique est adéquat s'il possède un opérateur de mise en mémoire." | storage ⟹ adequate | yes |

Points of interpretation, none of which I found to matter:

- **Open presentations.** The paper says "pour tout θₙ ≃β dₙ" without restricting to closed terms, and the Lean definition allows open `θ`. This makes the Lean hypothesis look stronger, but the two readings are equivalent (argument below, mine and not machine-checked).
- **Zero steps.** The paper does not say whether `≻` allows zero steps. It is irrelevant here: `O θ f` is never syntactically `f τ`.
- **Krivine's variant.** The paper notes that Krivine lets `τₙ` contain free variables. The paper's own definition, and the Lean one, use closed `τₙ`. The theorem is about the paper's definition.
- **Arbitrary sequences.** `d : Nat → Term` is any function, computable or not, as in the paper.

**Closed-only storage implies storage on open presentations.** Let `O` and `τ` be closed and suppose `O θ f ≻ f τ` for every closed `θ ≃β dₙ`. Take an open `θ ≃β dₙ` with free variables `x⃗`, none equal to `f`. For any closed substitution `σ` on `x⃗`, `θσ` is closed and convertible to `dₙ`, so `O θσ f ≻ f τ`. Head reduction is deterministic and commutes with substitution, so follow the head reduction of `O θ f`:

- it cannot be infinite, since its image under `σ` would be an infinite head reduction of `O θσ f`;
- it cannot stop at a term whose head is some `xᵢ`, since choosing `σ(xᵢ) = Ω` would make `O θσ f` diverge;
- it cannot stop under a leading λ, since its image would never be `f τ`;
- so it stops at `f A` with `Aσ = τ` for every closed `σ`. Two substitutions with terms of different sizes show that no `xᵢ` occurs in `A`, hence `A = τ`.

## Attack 6: is the theorem vacuous?

If no numeral system had a storage operator under these definitions, the theorem would be true and worthless.

- **Literature.** Krivine's operator for Church numerals is the classical example, and Nour's §3.1 gives it for his convention. Nour's Theorem 8 gives a storage operator for every adequate system.
- **Spot check.** I ran `O = λn.λf. n δ G f`, with `δ = λk.k 0̄` and `G = λx.λy.x (λz.y (S z))`, against the Church numerals and successor of `Support/Tronci.lean`. For n = 0 to 12 and seven or eight presentations each (normal form, painted with a free marker, painted twice, an open vacuous redex, a vacuous redex holding Ω, `I I c`, unreduced `Sⁿ 0̄`, and `S` applied to a painted predecessor), all 103 runs head-reduce exactly to `f (Sⁿ 0̄)`. The script is in Appendix B. This is finite evidence, not a proof.
- **Not machine-checked.** The calibration target `tronci_adequacy_implies_storage` is still the `sorry` starter, so non-vacuity is not established in Lean in this repository.

The theorem also has content in the contrapositive: non-adequate numeral systems exist (Nour 1996), so it says they have no storage operator.

## Attack 7: does it contradict known results?

- **Nour's Theorem 9** gives a typed numeral system with a storage operator and no *typable* predecessor. The paper's own remark after it exhibits an untyped predecessor for that system, which is what the new theorem predicts.
- **Nour's 1996 non-adequate system** would be a counterexample if it had a storage operator. The proving agent's notes record a formal proof that it does not (`no_storage_nour`); I did not check that lemma separately.
- **Search.** Two web searches found only Nour's papers, which describe the untyped conjecture as open, and no later resolution or counterexample. The search was brief.

## Attack 8: is the mathematical argument coherent?

I read the informal proof in `notes/tronci.md` (§§1–4), the final module `MeterReplay.lean` in full, and the kernel-checked statements of the lemmas it uses. I looked for a step that does not follow.

1. **Two runs.** Run A is `O` on the painted input; run B is `O` on its own output `u`. B is legitimate because `u` is itself a presentation of `dₙ`. Let `p` be the maximum spine height on B. A is simulated by B, with a painted node matched by the weak-head steps that expose the same constructor, so heights on A are at most `p + 1`. This bounds the branching of every input spine that A visits. The direction of the simulation is the right one. Lean: `Meter.bound_first`, `Meter.peak`.
2. **Gate trials.** A trial at width `w` instruments every application in `O`'s code to replace stack slot `w` with a gate `g`. Either no gate is demanded and the sentinel survives, which forces `p ≤ w`; or a gate is demanded with `k ≤ p + w + 2` arguments. I checked the point that matters most: `k` is the same for every `g`, because the run with `g` as a free variable is a single head reduction and substitution preserves it. Lean: `Meter.two`, with `Outcome` and `Hit` stated exactly this way.
3. **Recursion.** `R(w) = M_w(G M_w (R(w+1)))`. At `w = p + 1` only the first case is possible, so the equation holds without evaluating the recursive call; this is why an apparently non-terminating definition yields a finite chain of β-equations. Below that, the gate replays the trial with a list-reading gate of width `2b + 2`, counts `k`, discards exactly `k` arguments and returns `b`. The width suffices because `k ≤ p + w + 2 ≤ 2b + 2` when `w ≤ p ≤ b`. The replay uses a different gate from the one being defined, so there is no circularity. Lean: `Meter.gate`, `Meter.search`, both of which I read line by line.
4. **Read-back.** With a bound `b ≥ p`, a sliding-window reader simulates A on the raw input and returns the syntax code of `u`. The output is closed, so it cannot contain input fragments, each of which carries the free marker. Equal indices give equal codes because `u` is the same for every presentation; distinct indices give distinct codes. Searching along the successor from `d₀` gives the predecessor. Lean: `Window.width_bound`, `Meter.observed`, `Meter.sufficient`.

I found no gap. This is a reading of the argument and of statements, not a line-by-line check of the proofs.

## What I did not verify

- I did not read the proofs in roughly 40 of the 45 modules. I rely on the two kernels for those.
- I did not audit the Lean kernel, NanoDa, the exporter or the comparator beyond the three negative controls.
- I did not check the proofs of Nour's Theorems 8 and 9.
- I could not confirm the original wording of Tronci's conjecture; I only have Nour's statement of it.
- My literature search was two queries.

## Recommendations

1. Prove `HasStorageOperator church` in Lean (or the full calibration target) so that non-vacuity is machine-checked.
2. Ask a λ-calculus specialist, ideally one familiar with storage operators, to confirm that the definitions in `Support/Tronci.lean` are the intended ones and that the conjecture is correctly attributed and stated.
3. Archive the sources together with the hashes, toolchain, Mathlib revision and image id listed above.
4. Optionally re-check the export with a third independent checker.

## Addendum (2026-12-12, 21:30 local)

Two things changed or became known after the review above was written at 21:12. The original text is otherwise left as it was.

- **Pinned digest confirmed.** The pinned attack command is recorded in `CATALOGUE.md`. It runs `judge.sh --any --expect 158f44b6b8f95b283229b543a2446831292cd4bf33dc4af8d5e2c8a5167e2566` over `tronci_storage_implies_adequacy` and `tronci_counterexample` together. I recomputed the digest for that pair and it matches, so the trusted inputs of both workspaces are unchanged since the pin.
- **The calibration target now has a proof.** Between 21:23 and 21:28 a proof of `tronci_adequacy_implies_storage` (Nour's Theorem 8) appeared in its workspace, and the live judge accepted it at 21:28:05. I did not write it. I judged a clean copy of the sources (SHA-256 prefix `bf3dc140d5a1f871`) and got ACCEPTED, with only the three standard axioms. It includes `Tronci.church_hasStorageOperator : HasStorageOperator church` and `Tronci.storage_nonvacuous`, which I audited separately with `#print axioms`.

This supersedes the "not machine-checked" bullet in Attack 6, the matching line under "What I did not verify", and Recommendation 1. Non-vacuity and the converse are now kernel-checked against the same definitions file, so both directions of the equivalence are.

Files that appeared in this workspace after 21:12 (`README.md`, `second-independent-review.md`, `ClosedOnly.lean`, `notes/`) are not mine and are not covered by this review.

## Appendix A: how to reproduce

```sh
# From the repository root. Copy sources only, following the Support symlink.
W=/some/empty/dir/tronci_storage_implies_adequacy
SRC=targets/open-type-theory/tronci_storage_implies_adequacy
mkdir -p "$W/Submission" "$W/Support"
cp "$SRC/Challenge.lean" "$SRC/config.json" "$SRC/Submission.lean" "$W/"
cp "$SRC"/Submission/*.lean "$W/Submission/"
cp -L "$SRC/Support/Tronci.lean" "$W/Support/"

bash targets/judge.sh --pin "$W"      # expect 04aa9cd6...6314663
bash targets/judge.sh "$W"            # expect ACCEPTED

# Axiom audit outside the judge
printf 'import Submission\n#print axioms tronci_storage_implies_adequacy\n' > "$W/Audit.lean"
bash targets/lean.sh "$W" Audit.lean
```

The negative controls are the three edits in the Attack 2 table, each applied to a fresh copy.

## Appendix B: Church storage spot check

```python
r"""Non-vacuity spot check: Krivine-style storage operator on Nour's Church numerals
(base first: church n = \x.\f. f^n x), using the same de Bruijn conventions as
Support/Tronci.lean. Free variable k at depth 0 is index k. Head reduction is exact
substitution; outputs are compared as syntax."""
import sys
sys.setrecursionlimit(100000)
V=lambda i:('v',i); A=lambda t,u:('a',t,u); L=lambda t:('l',t)
def apps(t,*us):
    for u in us: t=A(t,u)
    return t
def shift(t,d,c=0):
    if t[0]=='v': return V(t[1]+d) if t[1]>=c else t
    if t[0]=='a': return A(shift(t[1],d,c),shift(t[2],d,c))
    return L(shift(t[1],d,c+1))
def subst(t,v,k=0):           # t[v/k], lowering indices above k (Term.inst at k=0)
    if t[0]=='v':
        if t[1]==k: return shift(v,k)
        return V(t[1]-1) if t[1]>k else t
    if t[0]=='a': return A(subst(t[1],v,k),subst(t[2],v,k))
    return L(subst(t[1],v,k+1))
def head_step(t):             # HeadStep: under leading lambdas, down the spine
    if t[0]=='l':
        r=head_step(t[1]); return None if r is None else L(r)
    return spine_step(t)
def spine_step(t):
    if t[0]!='a': return None
    f,x=t[1],t[2]
    if f[0]=='l': return subst(f[1],x)
    r=spine_step(f); return None if r is None else A(r,x)
def head_nf(t,fuel=200000):
    for i in range(fuel):
        r=head_step(t)
        if r is None: return t,i
        t=r
    raise RuntimeError('fuel')
def closed(t,d=0):
    if t[0]=='v': return t[1]<d
    if t[0]=='a': return closed(t[1],d) and closed(t[2],d)
    return closed(t[1],d+1)
def it(s,z,n):
    for _ in range(n): z=A(s,z)
    return z
church=lambda n: L(L(it(V(0),V(1),n)))
SUCC=L(L(L(A(V(0),apps(V(2),V(1),V(0))))))          # Tronci.churchSucc
DELTA=L(A(V(0),church(0)))                           # \k. k 0
G=L(L(A(V(1),L(A(V(1),A(SUCC,V(0)))))))              # \x.\y. x (\z. y (S z))
O=L(L(apps(V(1),DELTA,G,V(0))))                      # \n.\f. n delta G f
assert all(map(closed,(SUCC,DELTA,G,O)))
def paint(t,m,d=0):           # wrap every node as (\_.node) marker, marker = free var m
    if t[0]=='v': body=t
    elif t[0]=='a': body=A(paint(t[1],m,d),paint(t[2],m,d))
    else: body=L(paint(t[1],m,d+1))
    return A(L(shift(body,1)),V(d+m))
I=L(V(0)); OMEGA=A(L(A(V(0),V(0))),L(A(V(0),V(0))))
def presentations(n):
    c=church(n)
    yield 'normal form',c
    yield 'painted (free marker 1)',paint(c,1)
    yield 'painted twice',paint(paint(c,1),2)
    yield '(\\_.c) y  (open)',A(L(c),V(3))
    yield '(\\_.c) Omega',A(L(c),OMEGA)
    yield 'I I c',apps(I,I,c)
    yield 'S^n 0 (unreduced)',it(SUCC,church(0),n)
    if n: yield 'S (painted c_{n-1})',A(SUCC,paint(church(n-1),1))
ok=True
for n in range(0,13):
    tau=it(SUCC,church(0),n); assert closed(tau)
    want=A(V(0),tau)
    for name,th in presentations(n):
        got,steps=head_nf(apps(O,th,V(0)))
        good=(got==want); ok&=good
        if not good or n in (0,5,12):
            print(f'n={n:2d} {name:28s} steps={steps:5d} exact f tau_n: {good}')
print('ALL EXACT' if ok else 'MISMATCH')
```

Output ends with `ALL EXACT`.

## Sources

- Karim Nour, *Une réponse négative à la conjecture de E. Tronci pour les systèmes numériques typés*, RAIRO 31(6), 1997: <https://arxiv.org/pdf/0905.0574>, <https://numdam.org/item/ITA_1997__31_6_539_0/>, <https://hal.archives-ouvertes.fr/hal-00381049>
- Karim Nour, *A conjecture on numeral systems*: <https://arxiv.org/pdf/0905.0755>
- Karim Nour, *On Storage Operators*: <https://ar5iv.arxiv.org/html/0905.1099>
