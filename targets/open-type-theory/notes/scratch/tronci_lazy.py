"""Test lazy discovery of a selected head slot with an unused divergent probe.
Run python3 targets/open-type-theory/notes/scratch/tronci_lazy.py.
"""
from tronci_frames import app,lam,shift,subst,whnf,normal,I
from tronci_guard import observe
from tronci_twice import term


def check(t, B, i, k, fuel=5000):
    # Known draining vector: B copies of I. For each possible head i
    # construct D_i(x) substituting x only in that slot. A correct head
    # i with k args returns i and k. Use the recurrence
    #   skip(d,p,b=0,r=I,w=i) = if testLen(d,I,b) then (r i)
    #                         else skip(d,p,b+1,K^1 o r,w)
    # Here unfold finitely, ending with divergence. This suffices on
    # the bounded sample and enforces laziness for all non-head slots.
    def probe(j):
        d = lam(1,app(t,*[0 if p == j else I for p in range(B)]))
        delta = lam(1,app(0,0))
        q = app(delta,delta)
        for b in range(k,-1,-1):
            q = app(term(b,d,I),lam(b,j+b),q)
        return q
    ans = observe(app(t,*(probe(j) for j in range(B))),fuel)
    if ans == 'timeout':
        raise TimeoutError
    return ans == (i,0)


def shape(t):
    m = k = 0
    while isinstance(t,tuple) and len(t) == 1:
        t, = t
        m += 1
    u = t
    while not isinstance(u,int):
        u = u[0]
        k += 1

    def count(t,i):
        if isinstance(t,int):
            return int(i == t)
        if len(t) == 1:
            return count(t[0],i+1)
        return count(t[0],i)+count(t[1],i)
    return m,m-1-u,k,count(t,u)==1


if __name__ == '__main__':
    hits = [0,0]
    fails = [0,0]
    timeouts = [0,0]
    for sz in range(2,10):
        shift.cache_clear(); subst.cache_clear()
        for t in normal(0,sz):
            m,i,k,linear=shape(t)
            for extra in range(3):
                if whnf(app(t,*[I]*(m+extra))) != I:
                    continue
                hits[linear] += 1
                try:
                    if not check(t,m+extra,i,k+extra):
                        fails[linear] += 1
                except (TimeoutError,RecursionError):
                    timeouts[linear] += 1
    print('nonlinear,linear: hits',hits,'wrong',fails,'cutoffs',timeouts)
    assert fails[1] == timeouts[1] == 0
