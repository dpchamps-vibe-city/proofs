"""Check forwarding by a sequence of independent slot challenges. No syntax oracle."""
from itertools import product
from tronci_frames import lam, app, I, normal
from tronci_guard import observe


def select(w,i):
    # the i-th argument receives w disposable arguments
    return lam(w,app(w-1-i,*[I]*w))


def guard(w):
    # probe 0; success = free variable 0 after popping probe
    z = 1
    junk = lam(w*8+8,I)
    for i in reversed(range(w)):
        slots = [junk]*w
        slots[i] = ('drop',w,z)
        z = app(0,select(w,i),*slots)
    return lam(1,z)


def router(m):
    k = len(m)
    return lam(k+1,app(k,*(k-1-i for i in m)))


def run():
    for w in range(1,7):
        challenge = guard(w)
        total = passed = 0
        for k in range(w+1):
            for m in product(range(k),repeat=k):
                total += 1
                o = observe(app(challenge,router(m)))
                assert (o == (0,0)) == (m == tuple(range(k))), (w,m,o)
                passed += o == (0,0)
        print(w,total,passed)
    # Independent tests; counter to the inference for arbitrary children.
    for w in [2,4,8]:
        records = []
        for s in range(2,10):
            for t in normal(0,s):
                o = observe(app(guard(w),t))
                if o == (0,0): records.append(t)
        print('w',w,'pass',len(records),'first',records[:6])
    # The arguments here are all I; priming one with I and using the
    # rest verbatim breaks forwarding on other incoming arguments.
    fake = lam(2,app(1,lam(1,app(2-1,I))))
    for w in range(1,12):
        assert observe(app(guard(w),fake)) == (0,0)
    assert observe(app(fake,I,0,1)) == (0,1)
    assert observe(app(fake,I,lam(1,0),0,1)) != observe(app(I,I,lam(1,0),0,1))


if __name__ == '__main__': run()
