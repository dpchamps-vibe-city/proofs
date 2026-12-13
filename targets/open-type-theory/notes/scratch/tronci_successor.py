"""Test the discriminator-to-adequacy construction on shifted Scott progressions."""
from tronci_frames import K, F, app, lam, whnf, mark


def fix(body):
    # body has its recursion variable bound outside the other arguments.
    w = lam(1, app(body, app(0, 0)))
    return app(w, w)


def scott(n):
    t = K
    for _ in range(n):
        t = lam(2, app(0, t))
    return t


# eq x y = x (y T (λ_.F)) (λp.y F (λq.eq p q))
eq = fix(lam(3, app(1, app(0, K, lam(1, F)), lam(1, app(1, F, lam(1, app(4, 1, 0)))))))
succ = lam(3, app(0, 2))


def check(offset, stride, bound):
    def d(i):
        return scott(offset + i * stride)

    nxt = 1  # current candidate x under λr x y
    for _ in range(stride):
        nxt = app(succ, nxt)
    loop = fix(lam(3, app(eq, nxt, 0, 1, app(2, nxt, 0))))
    pred = app(loop, d(0))
    zero = app(eq, d(0))
    for n in range(bound + 1):
        for y in (d(n), mark(d(n), 7)):
            assert whnf(app(zero, y), 100000) == (K if n == 0 else F)
            if n:
                # The candidate contains successor redexes: compare modulo β.
                assert whnf(app(eq, app(pred, y), d(n-1)), 100000) == K
    print(f'Scott({offset} + {stride}n): {2*(bound+1)} zero and {2*bound} predecessor tests passed')


if __name__ == '__main__':
    for offset, stride in [(0, 1), (3, 2), (1, 3)]:
        check(offset, stride, 16)
