"""Test the two-paint erasure criterion on small storage candidates.
The common template is the structural intersection (independent holes).
Run with python3 -B from any directory. No cutoff counts as success.
"""
from tronci_frames import I, K, F, app, lam, normal, shift, subst, whnf


def paint(t, alt, i=1):
    if isinstance(t, int):
        u = t
    elif len(t) == 1:
        u = lam(1, paint(t[0], alt, i+1))
    else:
        u = app(*(paint(a, alt, i) for a in t))
    k = lam(1, shift(u))
    return app(app(I, k) if alt else k, i)


def common(a, b, n=0):
    if isinstance(a, int) or isinstance(b, int) or len(a) != len(b):
        return a if isinstance(a, int) and a == b and a < n else n+1
    return tuple(common(x, y, n+(len(a)==1)) for x, y in zip(a, b))


def strip(t, n=0):
    if isinstance(t, int):
        assert t <= n
        return n+1 if t == n else t
    if len(t) == 2 and t[1] == n+1:
        return n+1
    return tuple(strip(a, n+(len(t)==1)) for a in t)


def nf(t):
    # Bounded external check only; do not normalize erased arguments.
    s = whnf(t, 100)
    return s if isinstance(s, int) else tuple(nf(a) for a in s)


def run():
    total = ended = stored = dirty = missed = timeout = 0
    for t in [I, K, F, lam(1, app(0, 0))]:
        a, b = (paint(t, alt) for alt in [False, True])
        for size in range(1, 10):
            for body in normal(2, size):
                total += 1
                try:
                    r = whnf(subst(body, a), 100)
                    if isinstance(r, int) or len(r) != 2 or r[0] != 0:
                        continue
                    s = whnf(subst(body, b), 200)
                    assert s[0] == 0
                    ended += 1
                    for x, y in [(r[1], s[1]),
                                 (app(lam(1, shift(r[1])), app(a, 0)),
                                  app(lam(1, shift(s[1])), app(b, 0)))]:
                        u = strip(x)
                        if nf(common(x, y)) == t:
                            stored += 1
                            dirty += u != x
                            missed += nf(u) != t
                except (TimeoutError, RecursionError):
                    timeout += 1
        # Intentionally leave raw input and f in discarded positions.
        def garbage(x):
            return app(lam(1, shift(t)), app(x, 0))
        assert nf(common(garbage(paint(t, False)), garbage(paint(t, True)))) == t
        assert nf(strip(garbage(paint(t, False)))) == t
    print('total, ended, common stores, dirty, missed, cutoffs:',
          total, ended, stored, dirty, missed, timeout)
    assert missed == 0


if __name__ == '__main__':
    run()
