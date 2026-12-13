"""Test tree storage on raw, tagged and beta-expanded tree presentations.
The syntax produced at the continuation must agree literally. Then iterate
complete developments and compare with the original normal form.
"""
from tronci_frames import normal, app, lam, I, K, F, mark, subst, whnf

# Environment is a chain of pairs. z looks up the head, step drops a cell.
z = lam(1, app(0, K))
step = lam(2, app(1, app(0, F)))
pair = lam(3, app(0, 2, 1))
a = lam(3, app(2, 0, app(1, 0)))
l = lam(3, app(2, app(pair, 0, 1)))
# Handler for indices: Church storage into the closed lookup program.
hv = lam(2, app(1, 0, lam(2, app(1, app(step, 0))), z))
ha = lam(3, app(2, lam(1, app(2, lam(1, app(2, app(a, 1, 0)))))))
hl = lam(2, app(1, lam(1, app(1, app(l, 0)))))
finish = lam(1, app(1, app(0, I)))  # free var 0 is the final continuation


def body(t):
    if isinstance(t, int):
        n = 1
        for _ in range(t):
            n = app(0, n)
        return app(2, lam(2, n))
    if len(t) == 1:
        return app(0, body(t[0]))
    return app(1, body(t[0]), body(t[1]))


def develop(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return lam(1, develop(t[0]))
    x, y = t
    if isinstance(x, tuple) and len(x) == 1:
        return subst(develop(x[0]), develop(y))
    return app(develop(x), develop(y))


def test(t):
    c = lam(3, body(t))
    def read(x):
        return whnf(app(x, hv, ha, hl, finish), 10000)
    ans = read(c)
    assert ans[0] == 0 and ans == read(mark(c, 7)) == read(app(I, c))
    u = ans[1]
    for i in range(100):
        v = develop(u)
        if u == v:
            assert v == t
            return i
        u = v
    raise TimeoutError()


if __name__ == '__main__':
    counts = [test(t) for size in range(2, 9) for t in normal(0, size)]
    print(len(counts), 'closed normal terms,', 3*len(counts), 'traces, developments',
          min(counts), 'to', max(counts))
