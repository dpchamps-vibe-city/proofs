# Tronci experiments

[Overview](../README.md) · [Informal proof](tronci.md) · [Lean module guide](modules.md) · [Research history](research.md)

These finite searches informed the proof. Neither a cutoff nor a lack of counterexamples proves a general result. The seven Python scripts remain together in the [shared experiment directory](../../notes/scratch/) so that their imports and the original commands still work. From the project root, for example:

```sh
python3 -B targets/open-type-theory/notes/scratch/tronci_window.py
```

## Round one: storage tests

[tronci_frames.py](../../notes/scratch/tronci_frames.py) uses de Bruijn indices and weak head/spine reduction.

- Enumerated all 42,446 β-normal open bodies with two free slots (input, observer) of size 1–10, 2,000 machine transitions/test, no timeouts. Required different single-argument observer results at 0..4, syntactically stable under three outer delays. Nour: 31 passed that weak filter, **zero** after recursively marking all nodes. Tower below: zero even in weak filter. These are necessary conditions only; the program space excludes many actual storage operators.
- Tower `D_0=I`, `D_{m+1} x=x H_m J_m^m`, `J_m=λ^(2m+1).I`, `H_m a u₁...u_m = D_m a`. Verified for 0..25 that `D_n (λz t.z R) f g` returns `f R` for zero and `g R` for positives, where `R=w w`, `w=λs z.z (s s)`. The extra pop shifts the marker, so this does not obstruct zero testing.
- Explicit unbounded example `D_n x = x G G W W H^n` (n repeated arguments), `H=λa.a I F`, `G=λs u v.u v (λx.x s s u v H)`, `W=λw a z.z (λu v q.w w (λx.a x H)) (λf.f a)`. `R=λg h u v f.f D₀`. Here `H D_n →* G G W W H^n F`; `G G W W` starts a loop at D₁ and each H increments the accumulator until the sentinel F. Verified exact marked storage at 0..18 (10,000 machine transitions/test), and all 190 triangular comparisons of the `Append` argument. This provides *evidence against* requiring bounded branching; the example has utterly clean generated closures despite feeding unboundedly many arguments to R.

## Round two: two-copy tests and guards

- [tronci_twice.py](../../notes/scratch/tronci_twice.py) passed 935 normal and 935 delayed flat length tests (base 0..4 with up to 16 additional slots including unrelated handlers). For `d x=x a[x]`, a β-normal body of size ≤8 and `d I ≻ I`, 43 probe hits; the length test at k=0 was right on only 3, wrong on 33, with 7 cutoffs (100 transitions), first failure `a[x]=x`.
- [tronci_guard.py](../../notes/scratch/tronci_guard.py) runs a Krivine stack evaluator with a lazy implementation of K^width and 5,000 transitions, enumerating all 30,534 β-normal open contexts size ≤9 with two observers plus input, in three outer stacks. Of 2,580 runs returning a naked observer at I, 25 selected the other observer for a single width-6 frame; none did with 12 additional width-6 or width-28 frames. Timeouts and other returns do not count as separations. The asymptotic theorem for a particular growing choice of widths, **not** these finite instances, is proved in [Barrier.lean](../Submission/Barrier.lean).

## Round three: lazy head extraction

[tronci_lazy.py](../../notes/scratch/tronci_lazy.py): all closed normal terms of sizes 2..9, apply b=number of λs plus 0..2 copies of I, retaining the cases returning I. For each possible head slot i, fill only that slot with an abstract receiver in D_i. Supply as the ith simultaneous probe a lazy computation of length via `Twice` on D_i with consumer I. At hit k, return λ^k.i (free index) so the probe consumes exactly its stack. For testing, unroll to the true k and then diverge. At 5,000 transitions: 1182/1182 correct with a single head occurrence (even if other variables nonlinear); with repeated head, 1177 runs, 688 wrong, 440 cutoffs. This tests head extraction, not a full tree comparator. `trees` uses single receiver and single occurrence recursively and is formally verified independently of this experiment.

## Round four: sliding windows

- [tronci_window.py](../../notes/scratch/tronci_window.py): direct λ-terms on all closed normal terms of size 2..10 with 0, 1 or 4 extra selectors; 5,000 machine transitions per observation. Replaced the difference list by a free observer applied to each collected slot so both selected head and length are observable. For w=0,1,2 respectively, all 6,408 / 10,239 / 10,839 cases with head degree ≤w+1 correct. Above bound: 2,479/4,434, 489/603, 3/3 correct; zero cutoffs. The smallest w=0 failure `λx.x x (λy.x)` returned 1 instead of 2 children. Verified w=0 on `λx.x K x…x` for 1..49 repeated x and as many extra probes (20,000 fuel; 5,000 insufficient from 28).
- Pi DeepSeek wave `43d84423-8fa2-4080-ba4f-b13004d841c9` completed all three lanes. Replayed the finite pin and padding collisions in `tronci_window.py`: `λa.a T F` cannot distinguish T from `λp q.T` though I,I distinguish them. This defeats only that test. With selector `λabc.c a b`, varying padding to reach *exactly* two slots loses the distinction between `λx.x K` and `λx.x K I` (and substituting x I for K). The new sliding window distinguishes both pairs. The third lane's nested `O x (λa.O y (λb.f a b))` indeed produces an exact pair of representatives; observing that pair by β-conversion alone is equivalent to observing the original two inputs. No general theorem is inferred from these finite tests.

## Round five: forwarded slots

- DeepSeek wave `ba173030-2ce1-4c6b-9ff3-a110d8f9d886` completed both lanes. Testing `z^n y` for η-agreement with y admits the n-cycle permutation of the next n slots; a one-step `z L(z,y)` can be bypassed by `λ_.y` if y is captured. The second lane showed the conflicting demands on a first-slot decoder: if `X h J J = h A B` for free h, this same expression cannot return a pack lambda independently of h, even for known length 2. Installing the decoder itself at h works but presupposes control of that slot.
- [tronci_slots.py](../../notes/scratch/tronci_slots.py): test each of w forwarded slots individually. For each i, apply X to a w-ary selector that calls its ith slot with w copies of I, then w slots of tall junk except a w-pop continuation at i. For `X = λf x₁…xₖ.f x_{m₁}…x_{mₖ}` with k≤w this forces m to be identity (a wrong slot gets stuck at junk). Exhaustive w=1..6, all 50,070 routers at w=6, passes exactly k=0..6 identity. For the 1,065 closed normal terms of size 2..9, 19,12,12 passes at w=2,4,8 (5,000 transitions). `λf x.f (λz.x I)` passes w=1..11, since it replaces the first dummy by I, but does not forward correctly. **Proposed follow-up at the time:** use a recursive path probe that tests children of children instead of all-I dummy lists. Must handle reuse of an ancestor variable and the possibility of a long escaping stack in nested queries. A finite-depth path test is not a uniform η-check.

## Round six: two-use checkpoints

[tronci_checkpoint.py](../../notes/scratch/tronci_checkpoint.py) (5,000 transitions, all 124,268 open normal contexts of sizes 1..10 with 3 free slots, 3 stacks). Among 9,439 naked observer returns on I, for outer n=4 and b=4,24,120 respectively, opposite returns 1,0,0; timeouts 0,0,4; same observer 3,101,3,101,3,097. Confirms that the small inner checkpoint is unsafe. The [formal theorem](../Submission/Double.lean) is asymptotic with B=big(2n+2) and taller junk, not about these finite tests.
