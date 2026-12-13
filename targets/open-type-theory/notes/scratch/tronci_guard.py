"""Check the nonlinear guard argument using a lazy Krivine machine.
Each computation costs one transition per variable, application or pop.
"""
from tronci_frames import I, K, F, lam, app, normal


def guard(a, b, count, junk):
    j = lam(junk, I)
    z = 0
    for width in [b]*count + [a]:
        # The drop instruction denotes K^width z, lifting the previous body
        # past width binders. Its closure runs z in the unchanged environment.
        z = app(0, ('drop', width, z), *[j]*width)
    return (z,)


def observe(t, fuel=5000):
    env = []
    stk = []
    for _ in range(fuel):
        if isinstance(t, int):
            if t >= len(env):
                return t-len(env), len(stk)
            t,env = env[t]
        elif len(t) == 2:
            stk.append((t[1],env))
            t = t[0]
        elif len(t) == 3:
            _,q,t = t
            if len(stk) < q:
                return 'lambda'
            del stk[-q:]
        elif stk:
            t = t[0]
            env = [stk.pop()] + env
        else:
            return 'lambda'
    return 'timeout'


def search():
    single = guard(6, 6, 0, 400)
    same = guard(6, 6, 12, 400)
    full = guard(6, 28, 12, 900)
    regs = [single,same,full]
    for q in regs:
        assert observe(app(q,I,0)) == (0,0)
    # Cases: q variable 0, two observers at 1 and 2. Include all normal
    # bodies and an outer stack of observer and primitive constants.
    total = ok = 0
    failed = [0]*3
    example = [None]*3
    for sz in range(1,10):
        for u in normal(3,sz):
            total += 1
            for rest in [(), (0,1), (K,F,0,1)]:
                v = observe(app(lam(1,u),I,*rest))
                if v not in ((0,0),(1,0)):
                    continue
                ok += 1
                for i,q in enumerate(regs):
                    w = observe(app(lam(1,u),q,*rest))
                    if w == (1-v[0],0):
                        failed[i] += 1
                        if example[i] is None:
                            example[i] = u,rest
    print(total,'normal bodies;',ok,'bare returns on I (3 stacks);',failed,'opposite returns; first examples:',example)


if __name__ == '__main__':
    search()
