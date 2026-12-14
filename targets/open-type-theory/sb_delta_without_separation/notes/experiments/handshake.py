"""Bounded two-colour experiment on the application graph (no external libs).

Enumerate beta-normal *open* expressions C in M,N,yes,no, with de Bruijn
indices 0..3 at top level. Test C on vertices of the application graph. A
necessary condition for a Church colouring is the existence of an observer
returning a bare yes/no everywhere and separating I,T from not,F. Such an
observer need not be beta-normal or small. A timeout is not a proof of failure.
"""
from collections import Counter
from functools import cache
import sys

# Integer = variable; one-tuple = lambda; two-tuple = application.
I = (0,)
T = ((1,),)
F = ((0,),)
neg = (((0, F), T),)


def apps(x, *args):
    for a in args:
        x = (x, a)
    return x


def pad(n, x):
    for _ in range(n):
        x = (x,)
    return x


@cache
def normal(size, depth, neutral=False):
    if size == 1:
        return tuple(range(depth))
    terms = []
    if not neutral:
        terms.extend((t,) for t in normal(size - 1, depth + 1))
    for i in range(1, size - 1):
        terms.extend((f, x) for f in normal(i, depth, True)
                     for x in normal(size - 1 - i, depth))
    return tuple(terms)


def head(t, env, stack, fuel):
    for _ in range(fuel):
        if isinstance(t, int):
            if t < 0:
                return t if not stack else 0
            t, env = env[t]
        elif len(t) == 1:
            if not stack:
                return 0
            env = (stack.pop(),) + env
            t = t[0]
        else:
            stack.append((t[1], env))
            t = t[0]
    return None


def suite():
    # The first two are adjacent: I F = F and neg T = F.
    yield I, T
    yield neg, F
    # Any key fits a constant lock.
    for x in (I, T, F, pad(30, I)):
        yield (T,), x
    # Projections, with and without an additional test on a second stack.
    for n in (0, 1, 2, 3, 9, 24):
        for b in (T, F):
            k = pad(n, b)
            junk = pad(70, I)
            args = [junk] * n
            end = (T, F) if b == T else (F, T)
            body = apps(0, *args, *end)
            yield (body,), k
            for w in (1, 8, 16):
                guard = pad(w, apps(w, *args, *end))
                markers = (guard, junk) if b == T else (junk, guard)
                yield (apps(0, *args, *markers, *([junk] * w)),), k


def search(limit, fuel):
    vertices = list(suite())
    inputs = [((m, ()), (n, ()), (-1, ()), (-2, ())) for m, n in vertices]
    for j, env in enumerate(inputs):
        assert head(apps(0, 1, 2, 3), env, [], fuel) == -1, j
    for i, j in ((0, 1), (1, 0)):
        assert head(apps(0, 1, 2, 3), (inputs[i][0], *inputs[j][1:]), [], fuel) == -2
    print(len(inputs), 'vertices, fuel', fuel)
    for size in range(1, limit + 1):
        counts = Counter()
        for t in normal(size, 4):
            counts['tested'] += 1
            for j, env in enumerate(inputs):
                ans = head(t, env, [], fuel)
                if ans is None:
                    counts['timeout'] += 1
                    break
                if ans == 0:
                    break
                if j == 0:
                    first = ans
                elif j == 1:
                    if ans == first:
                        break
                    counts['edge'] += 1
                elif j == 5:
                    counts['constant-lock tests passed'] += 1
            else:
                counts['survived'] += 1
                if counts['survived'] <= 3:
                    print('survivor', t)
        print(size, dict(counts), flush=True)
        normal.cache_clear()


if __name__ == '__main__':
    search(int(sys.argv[1]) if len(sys.argv) > 1 else 10, 2000)
