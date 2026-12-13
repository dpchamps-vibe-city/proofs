"""Sliding selector tests: de Bruijn terms, weak head, no oracle.
Use a free variable applied to each received child instead of building
its Scott list: observe directly reports selected index and child count.
"""
from functools import lru_cache
from tronci_frames import I, K, F, app, lam, normal, whnf
from tronci_guard import observe
from tronci_lazy import shape


@lru_cache(None)
def window(w):
    left, right, code = [lam(3, i) for i in [2, 1, 0]]
    pack = lam(4, app(0, 3, 2, 1))
    d = lam(w+2, app(w+1, left, code))
    end = lam(w+2, app(w+1, right))
    # slide s k x0..xw z = z (pack x0 k (s s (k x0) x1..xw z)) I^w D
    s, k, first = w+3, w+2, w+1
    rest = app(s, s, app(k, first), *reversed(range(w+1)))
    slide = lam(w+4, app(0, app(pack, first, k, rest), *[I]*w, d))
    sel = app(slide, slide)
    return sel, [app(sel, I)]*(w+1) + [end]


def expose(t, w, extra, fuel=5000):
    m, i, k, _ = shape(t)
    sel, pad = window(w)
    probes = [app(sel, j) for j in range(m+extra)]
    return observe(app(t, *probes, *pad), fuel), (i, k+extra)


def stress():
    # The two finite collisions from the Pi wave. Neither refutes windowed
    # decoding: padding is fixed, not selected to complete the true arity.
    pin = lam(1, app(0, lam(1, app(0, K, F))))
    tag = lam(2, K)
    for v in [K, tag]:
        assert whnf(app(pin, lam(1, app(0, v)))) == K
    assert whnf(app(tag, I, I)) == K and whnf(app(K, I, I)) == I
    s = lam(3, app(0, 2, 1))
    for a in [K, app(0, I)]:
        one, two = lam(1, app(0, a)), lam(1, app(0, a, I))
        assert whnf(app(one, s, I, 0)) == whnf(app(two, s, 0))
        assert expose(one, 1, 0)[0] == (0, 1)
        assert expose(two, 1, 0)[0] == (0, 2)
    for n in range(1, 50):
        t = lam(1, app(0, K, *[0]*n))
        got, want = expose(t, 0, n, 20000)
        assert got == want
    print('pin, padding and variable-suffix checks passed')


def test():
    for w in range(3):
        ok = bad = mis = limit = 0
        first = None
        for size in range(2, 11):
            for t in normal(0, size):
                k = shape(t)[2]
                for extra in [0, 1, 4]:
                    got, want = expose(t, w, extra)
                    if k <= w+1:
                        assert got == want, (t, got, want)
                        ok += 1
                    elif got == want:
                        mis += 1
                    elif got == 'timeout':
                        limit += 1
                    else:
                        bad += 1
                        first = first or (t, extra, got, want)
        print('w',w,'within',ok,'beyond: correct',mis,'wrong',bad,'cutoff',limit,'first',first)


if __name__ == '__main__':
    stress()
    test()
