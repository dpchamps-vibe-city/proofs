"""Bounded multiplicity, two-stage nonlinear guards. Only ordinary λ-terms."""
from tronci_frames import normal,app,lam,I,K,F
from tronci_guard import observe


def checkpoint(n,b):
    # D x = x (lambda u0...un.un x) J^n H J^n .
    # H v = K^n (v (lambda u0...ub.ub) J^b (K^b v) J^b).
    junk = lam(10*(b+1),I)
    inside = app(n,lam(b+1,0),*[junk]*b,lam(b,b+n),*[junk]*b)
    h = lam(n+1,inside)
    return lam(1,app(0,lam(n+1,app(0,n+1)),*[junk]*n,h,*[junk]*n))


def run():
    ds = [checkpoint(4,b) for b in (4,24,120)]
    for d in ds:
        assert observe(app(d,I,0))==(0,0)
    total = hits = 0
    counts = [[0]*4 for _ in ds]
    example = [None]*len(ds)
    for sz in range(1,11):
        for t in normal(3,sz):
            total += 1
            for l in [(),(0,1),(K,F,0,1)]:
                base = observe(app(lam(1,t),I,*l))
                if base not in ((0,0),(1,0)): continue
                hits += 1
                for i,d in enumerate(ds):
                    a = observe(app(lam(1,t),d,*l))
                    if a == base: j = 0
                    elif a == (1-base[0],0):
                        j = 1
                        example[i] = example[i] or (t,l)
                    elif a == 'timeout': j = 2
                    else: j = 3
                    counts[i][j]+=1
    print(total,hits,counts,example)


if __name__ == '__main__': run()
