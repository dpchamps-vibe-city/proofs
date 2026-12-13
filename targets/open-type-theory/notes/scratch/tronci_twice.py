"""Replay a prefix of an unknown flat lambda stack twice; see Submission/Twice.lean."""
from tronci_frames import app, lam, whnf, normal, I, K, F, p, delay, shift, subst
from random import Random


def term(k, d, probe):
    # Check whether n=k or n>k, given n>=k, d x=x L, probe L = I.
    # P = probe a_1 ... a_{k+1}
    # d (lambda a_1 ... a_{k+1}. d (K^{k+1} P) (lambda_.P) (lambda_.T)) I F
    # Here K^{k+1} means k+1 dummy lambdas, not syntactic K application.
    a = app(probe, *reversed(range(k+1)))
    g = lam(k+1, app(d,lam(k+1,shift_by(k+1,a)),lam(1,shift(a)),lam(1,K)))
    return app(d,g,I,F)


def shift_by(n,t):
    for _ in range(n):
        t = shift(t)
    return t


def test(free=False):
    # outer length n, inner residual has n-1 unrelated blind slots. The first
    # slot contains a handler which consumes the residue. Probe does not
    # depend on n. No common prefix after the optional 0..4 leading slots.
    rng = Random(2240)
    count = 0
    for base in range(5):
        for n in range(17):
            pfx = [p(rng.randrange(6)) for _ in range(base)]
            probe = lam(base,I)
            args = pfx
            if n:
                args += [lam(n-1,I)]+[delay(p(rng.randrange(10))) if free else p(rng.randrange(10)) for _ in range(n-1)]
            d = lam(1,app(0,*(shift(x) for x in args)))
            if free:
                # Close the intentionally delayed args before probing.
                d = subst(subst(subst(d,I),I),I)
            assert whnf(app(d,probe)) == I
            for k in range(len(args)+1):
                assert whnf(term(k,d,probe)) == (K if k == len(args) else F)
                count += 1
    print('delayed' if free else 'normal', count, 'prefix tests OK')


def nested():
    # Necessary control: try to extend the swap argument to nonlinear stacks.
    # d = lambda x.x a[x] always has apparent length 1. Some d reduce to I on
    # probe I, but a depends on x and replacing two copies can change behavior.
    total = ok = wrong = cutoff = 0
    example = None
    for s in range(1,9):
        for a in normal(1,s):
            d = lam(1,app(0,a))
            try:
                if whnf(app(d,I),100) != I:
                    continue
                total += 1
                if whnf(term(0,d,I),100) == F:
                    ok += 1
                else:
                    wrong += 1
                    if example is None:
                        example = a
            except (TimeoutError,RecursionError):
                cutoff += 1
    print('nonlinear length-one probe I:',total, 'probe hits;',ok,'correct;',wrong,'wrong;',cutoff,'cutoffs; first failure a[x]=',example)


if __name__ == '__main__':
    test(); test(True); nested()
