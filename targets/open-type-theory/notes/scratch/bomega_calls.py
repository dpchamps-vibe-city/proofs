"""Bounded experiments for the call-state invariant. M denotes ω."""
from collections import Counter
from functools import cache


class Node:
    def __init__(self, left=None, right=None, label=None):
        self.left, self.right, self.label = left, right, label
        self.xs = int(label == 'x') if label else left.xs + right.xs
        self.size = 1 if label else 1 + left.size + right.size
        self.end_x = (label == 'x') if label else right.end_x


B, M, x = (Node(label=s) for s in 'BMx')


@cache
def closed(n):
    if n == 1:
        return [B, M]
    return [Node(f, a) for i in range(1, n) for f in closed(i) for a in closed(n-i)]


class Timeout(Exception):
    pass


def run(term, budget=100):
    calls, trace = 0, []

    def app(f, a, k=0, prev=None):
        nonlocal calls
        calls += 1
        if calls > budget:
            raise Timeout
        rank = a.size, f.end_x, -f.size
        if prev is not None:
            assert a.end_x and rank > prev
        if not a.end_x:
            rank = None
        if f is M:
            trace.append((a.xs, k))
            b = app(a, a, k, rank)
        elif f.left and f.left.left is B:
            u, v = f.left.right, f.right
            c = app(v, a, k + u.xs, rank)
            b = app(u, c, k, rank)
        else:
            b = Node(f, a)
        assert b.size > a.size and b.end_x == a.end_x
        return b

    def norm(t):
        return t if t.label else app(norm(t.left), norm(t.right))

    phase = 'Y timeout'
    try:
        p = norm(term)
        assert p.xs == 0 and all(q == k == 0 for q, k in trace)
        trace.clear()
        phase = 'P x timeout'
        calls = 0
        b = app(p, x)
        assert b.xs != Node(x, b).xs
        phase = 'normal'
    except Timeout:
        pass
    if phase == 'Y timeout':
        assert all(q == k == 0 for q, k in trace)
    else:
        assert all(q < r for (q, _), (r, _) in zip(trace, trace[1:]))
    return phase, trace


if __name__ == '__main__':
    for n in range(1, 8):
        print(n, Counter(run(y)[0] for y in closed(n)))
    near = Node(Node(B, M), Node(Node(B, Node(B, M)), B))
    print('BM(B(BM)B):', run(near))
