"""Bounded head-reduction tests on untyped de Bruijn terms (indices >= depth are free).
Use `python3 targets/open-type-theory/notes/scratch/tronci_frames.py`.
"""
from functools import lru_cache as cache


def lam(n, t):
    for _ in range(n):
        t = (t,)
    return t


def app(t, *args):
    for a in args:
        t = t, a
    return t


@cache(None)
def shift(t, k=0):
    if isinstance(t, int):
        return t + (t >= k)
    if len(t) == 1:
        return (shift(t[0], k+1),)
    return (shift(t[0], k), shift(t[1], k))


@cache(None)
def subst(t, v, k=0):
    if isinstance(t, int):
        return v if t == k else t - (t > k)
    if len(t) == 1:
        return (subst(t[0], shift(v), k+1),)
    return subst(t[0], v, k), subst(t[1], v, k)


def whnf(t, fuel=2000):
    stack = []
    for _ in range(fuel):
        if isinstance(t, int) or (len(t) == 1 and not stack):
            return app(t, *reversed(stack))
        if len(t) == 2:
            stack.append(t[1])
            t = t[0]
        else:
            t = subst(t[0], stack.pop())
    raise TimeoutError()


I = lam(1, 0)
K = lam(2, 1)
F = lam(2, 0)


def p(n):
    return lam(n, I)


def delay(t, z=2):
    return app(lam(1, shift(t)), z)


def mark(t, z):
    # Add a free-variable tag at every node, including nested arguments.
    if isinstance(t, int):
        return delay(t, z)
    if len(t) == 1:
        return delay(lam(1, mark(t[0], z+1)), z)
    return delay(app(mark(t[0], z), mark(t[1], z)), z)


def nour(n):
    return lam(1, app(0, K if not n else F, p(n)))


@cache(None)
def normal(k, size, neutral=False):
    if size == 1:
        return tuple(range(k))
    res = [] if neutral else [lam(1, t) for t in normal(k+1, size-1)]
    for i in range(1, size-1):
        res.extend(app(a, b) for a in normal(k, i, True) for b in normal(k, size-1-i))
    return tuple(res)


def probe(d, n=5, size=10):
    """A necessary condition only: open bodies M[theta,f] in beta-normal form,
    output f u, same u on four presentations and different u for each n.
    """
    total = weak = matches = timeout = 0
    for s in range(1, size+1):
        for t in normal(2, s):
            total += 1
            seen = set()
            try:
                for i in range(n):
                    def result(a):
                        return whnf(subst(t, shift(a)))
                    u = result(d(i))
                    if u in seen or not isinstance(u, tuple) or len(u) != 2 or u[0] != 0:
                        break
                    if any(result(delay(d(i), z)) != u for z in range(3)):
                        break
                    seen.add(u)
                else:
                    weak += 1
                    if all(whnf(subst(t,shift(mark(d(i),3)))) == whnf(subst(t,shift(d(i))))
                           for i in range(n)):
                        matches += 1
            except (TimeoutError, RecursionError):
                timeout += 1
    print(d.__name__, 'total', total, 'outer', weak, 'fully-marked', matches, 'timeouts', timeout)


@cache(None)
def tower(n):
    # D_0 = I, D_{m+1} x = x H_m J_m^m, H_m a u_1 ... u_m = D_m a.
    if n == 0:
        return I
    m = n-1
    # D_m a normalized by substitution
    h = lam(n, subst(tower(m)[0], m))
    return lam(1, app(0, h, *[p(2*m+1)]*m))


def tower_check():
    # R = lambda z.z R, X = lambda z t.z R. X drops one extra slot.
    w = lam(2, app(0, app(1,1)))
    R = app(w,w)
    X = lam(2, app(1,R))
    for n in range(26):
        a = whnf(app(tower(n), X, 0, 1))
        assert a == app(0 if not n else 1,R)
        assert whnf(app(tower(n), X, lam(1,K), lam(1,F))) == (K if not n else F)
    print('tower D_0..D_25: one extra pop separates 0 from all positives')


def append_check():
    # H a = a I F. G G W W -> W W D1. W W a H -> W W (lambda x.a x H),
    # W W a F -> lambda f.f a. Without a sentinel F, G G -> Q D1 loops!
    H = lam(1, app(0,I,F))
    G = lam(3, app(1,0,lam(1,app(0,3,3,2,1,H))))
    W = lam(3, app(0,lam(3,app(5,5,lam(1,app(5,0,H)))),lam(1,app(0,2))))
    def d(n):
        return lam(1,app(0,G,G,W,W,*[H]*n))
    R = lam(5,app(0,d(0)))
    for n in range(19):
        a = d(min(n,1))
        for _ in range(1,n):
            a = lam(1,app(a,0,H))
        assert whnf(app(mark(d(n),1),R,0),10000) == app(0,a)
        for k in range(n+1):
            # Remove one more than the number of arguments expected at k;
            # restart from the exact state for k+1 if n is large enough.
            skip = lam(4+k+1,app(d(k+1),R))
            result = whnf(app(d(n),skip,lam(2,F),lam(1,K)),10000)
            assert result == (K if n == k else F)
    print('append: exact marked storage for n=0..18; 190 triangular tests')


if __name__ == '__main__':
    append_check()
    tower_check()
    for d in (nour, tower):
        probe(d)
