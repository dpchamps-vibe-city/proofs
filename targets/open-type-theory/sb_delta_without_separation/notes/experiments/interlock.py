#!/usr/bin/env python3
"""Independent compact Krivine-machine check of Interlock lock equations.

Terms are de Bruijn.  `wait k x` is represented as a single node W(k,x) and
is unfolded only as arguments arrive, so deep `J n` and `wait` padding are
cheap.  We test the observable consequence of E = T/F by running E A B in
normal order, with A=Var(100) and B=Var(101); T returns Var100 and F returns
Var101. This is not a check of beta-convertibility itself.

No Lean: this is a semantic replay of Submission/Interlock.lean together with
Submission/Guards.lean and Submission/Checkpoint.lean.
"""
import sys, time
from collections import deque

# constructors: ('v',i) ('l',body) ('a',f,arg) ('w',n,body)
def V(i): return ('v', i)
def L(b): return ('l', b)
def A(f, a): return ('a', f, a)
def W(n, x): return ('w', n, x)
def apps(x, *args):
    for a in args: x = A(x, a)
    return x
def appsl(x, l):
    for a in l: x = A(x, a)
    return x

I = L(V(0))
T = L(L(V(1)))
F = L(L(V(0)))

def wait(n, x):
    return x if n == 0 else W(n, x)

def rename_succ(t):
    """rename with rho(i)=i+1, lifting under binders"""
    def go(t, d):
        k = t[0]
        if k == 'v':
            i = t[1]
            return ('v', i if i < d else i + 1)
        if k == 'a': return ('a', go(t[1], d), go(t[2], d))
        if k == 'l': return ('l', go(t[1], d + 1))
        # wait binders are dummy; they do not scope over the body's de Bruijn indices
        if k == 'w': return ('w', t[1], go(t[2], d))
        raise ValueError(t)
    return go(t, 0)

# ---------------- Guards / Checkpoint terms ----------------
def big(n): return n * (n + 1) + n + 2
def reps(n): return 4 * big(n) + 4
def depth(n): return (reps(n) + 10) * (big(n) + 1)
def J(n): return wait(depth(n), I)

def frame(n, w, x, y): return appsl(A(x, wait(w, y)), [J(n)] * w)
def many(n, x, r):
    y = x
    for _ in range(r):
        y = frame(n, big(n), x, y)
    return y
def shell(n, x): return frame(n, n, x, many(n, x, reps(n)))
def Q(n): return L(shell(n, V(0)))

def Cw(n): return 2 * n + 2
def CB(n): return big(Cw(n))
def junk(n): return J(Cw(n))
def row(n, b, k, h):
    return [junk(n)] * (b - k) + [h] + [junk(n)] * b
def inner(n, x):
    return appsl(A(x, wait(CB(n), I)), row(n, CB(n), 0, wait(CB(n), x)))
def ckey(n): return L(wait(n, inner(n, V(0))))
def latch(x): return L(A(V(0), rename_succ(x)))
def outer(n, x):
    return appsl(A(x, wait(n, latch(x))), row(n, n, 0, ckey(n)))
def D(n): return L(outer(n, V(0)))

# ---------------- Interlock terms ----------------
def base(): return L(apps(V(0), I, T))

def balanced(r, x): return L(wait(r, A(rename_succ(x), V(0))))
def finish(r): return [I] + [I] * r + [T]
def via(r, z):
    # Both choices of z in the suite are closed: shifting z is the identity.
    return L(appsl(A(z, balanced(r, V(0))), finish(r)))
def deck(r, m, u):
    return [u] * (m - r) + [ckey(m)] + [u] * m
def body(r, m, u, x):
    return appsl(A(x, wait(m, latch(balanced(r, x)))), deck(r, m, u) + finish(r))
def armed(r, m, u):
    return L(body(r, m, rename_succ(u), V(0)))

# ---------------- Krivine machine ----------------
class StepLimit(Exception):
    def __init__(self, steps=0):
        self.steps = steps

def whnf(t, env, args, budget=2_000_000, deadline=None):
    """args: deque of closures (term, env) in application order.
    Returns a tuple whose first entry is 'lam' or 'neutral'."""
    steps = 0
    while True:
        steps += 1
        if steps > budget:
            raise StepLimit(steps)
        if deadline is not None and (steps & 4095) == 0 and time.time() > deadline:
            raise StepLimit(steps)
        k = t[0]
        if k == 'v':
            i = t[1]
            if i < len(env):
                t, env = env[i]
                # keep args; the looked-up closure is applied to them
                continue
            return ('neutral', t, env, list(args), steps)
        if k == 'a':
            args.appendleft((t[2], env))
            t = t[1]
            continue
        if k == 'l':
            if args:
                t, env = t[1], (args.popleft(),) + env
                continue
            return ('lam', t[1], env, steps)
        if k == 'w':
            n, b = t[1], t[2]
            if n == 0:
                t = b
                continue
            if not args:
                return ('lam', t, env, steps)   # a waiting lambda
            # `wait` binders are dummy: consume arguments but do not bind them.
            take = min(n, len(args))
            for _ in range(take): args.popleft()
            n -= take
            t = b if n == 0 else ('w', n, b)
            continue
        raise ValueError(t)

def budget_result(e, budget=2_000_000, timeout=10.0):
    """Evaluate e A B; return (answer, transitions, seconds)."""
    deadline = time.time() + timeout
    t0 = time.time()
    args = deque([(V(100), ()), (V(101), ())])
    try:
        r = whnf(e, (), args, budget, deadline)
    except StepLimit as z:
        return ('LIMIT', z.steps, time.time() - t0)
    steps = r[-1]
    kind = r[0]
    if kind == 'neutral':
        _, tt, ee, rest, _ = r
        if not rest:
            if tt == V(100): return ('T', steps, time.time() - t0)
            if tt == V(101): return ('F', steps, time.time() - t0)
            return ('NEUTRAL ' + str(tt), steps, time.time() - t0)
        return ('STUCK ' + str(tt) + ' +' + str(len(rest)), steps, time.time() - t0)
    return ('LAMBDA (not T/F)', steps, time.time() - t0)

def show_test(name, e, **kw):
    res, steps, dt = budget_result(e, **kw)
    print(f'{name:48s} {res:28s} {steps:9d} steps {dt:7.3f}s')
    return res, steps

def check_suite(ns, ms, budget=2_000_000, timeout=10.0):
    ok = True
    maxsteps = 0
    cases = 0
    for n in ns:
        d = n + 1
        P = {0: I, d: Q(n)}
        for m in ms:
            if m < d: continue
            for r in (0, d):
                s = d if r == 0 else 0
                Lr = armed(r, m, wait(m + s + 3, F))
                results = []
                for tag, e in [
                    ('L_r P_r', A(Lr, P[r])),
                    ('L_r P_s', A(Lr, P[s])),
                    ('via r I P_r', apps(via(r, I), P[r])),
                    ('via r D_m P_r', apps(via(r, D(m)), P[r])),
                ]:
                    a, st = show_test(f'n={n} m={m} r={r}: {tag}', e,
                                      budget=budget, timeout=timeout)
                    results.append(a); maxsteps = max(maxsteps, st)
                good = results == ['T', 'F', 'T', 'T']
                ok &= good; cases += 1
                print('  ->', 'OK' if good else 'FAIL')
    print(f'cases={cases} all_ok={ok} max_transitions={maxsteps}')
    return ok

if __name__ == '__main__':
    # sanity checks
    print('sanity: T A B =', budget_result(T)[0], ' F A B =', budget_result(F)[0])
    ns = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [0]
    ms = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else [1]
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else 2_000_000
    timeout = float(sys.argv[4]) if len(sys.argv) > 4 else 10.0
    print('suite n=', ns, 'm=', ms, 'budget=', budget, 'timeout=', timeout)
    ok = check_suite(ns, ms, budget, timeout)
    print('ALL OK' if ok else 'SOME FAIL')
    sys.exit(0 if ok else 1)
