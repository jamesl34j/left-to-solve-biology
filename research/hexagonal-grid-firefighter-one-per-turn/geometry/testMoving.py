"""Direct finite sanity checks for Moving.md. Standard-library Python 3."""
from itertools import combinations
from random import Random
from functools import lru_cache

@lru_cache(None)
def nei(v):
    return [tuple(c + (1-2*sum(v) if i==j else 0) for i,c in enumerate(v)) for j in range(3)]

@lru_cache(None)
def sig(v):
    x,y,z=v
    return (x,-z,y,-x,z,-y)

@lru_cache(None)
def h(v):
    b=sum(v)
    return tuple(2*a+(-b if i%2==0 else b) for i,a in enumerate(sig(v)))

def maxvec(u,V,fun):
    return tuple(max(col) for col in zip(u,*map(fun,V)))

def sums(xs):
    a=[0]*64
    for i,x in enumerate(xs):
        for k in range(1<<i):a[k+(1<<i)]=a[k]+x
    return a

def unions(xs):
    a=[frozenset()]*64
    for i,x in enumerate(xs):
        for k in range(1<<i):a[k+(1<<i)]=a[k]|x
    return [len(x) for x in a]

O=(0,0,0)
Z=(0,)*6
neighbors=frozenset(nei(O))
start=(frozenset([O]),neighbors,Z,Z,0,0,(0,0,0),True)
calls=0
minactive=6


def step(s,p):
    global calls,minactive
    C,edge,H,M,t0,g0,acc,prior=s
    t=t0+1
    assert set(p)<=edge and g0+len(p)<=t
    g=g0+len(p)
    new=edge-set(p)
    C=C|new
    edge=frozenset(y for x in new for y in nei(x) if y not in C)
    # Caller's explicit blocked set is removed before the following step.
    G=maxvec(H,new,h)
    N=maxvec(M,new,sig)
    act=[i for i in range(6) if G[i]>H[i]]
    minactive=min(minactive,len(act))
    U=[{x for x in new if h(x)[i]>H[i]} for i in range(6)]
    V=[{y for x in U[i] for y in nei(x) if h(y)[i]>G[i]} for i in range(6)]
    delta=[x-y for x,y in zip(N,M)]
    assert all(delta[i]==int(i in act and (t+i)%2==1) for i in range(6))
    assert all(v>=u+d for u,v,d in zip(unions(U),unions(V),sums(delta)))
    assert all(V[i]<=edge for i in range(6))
    assert len(set().union(*U))>=sum(M)+3-g
    cap = 0
    level = [(G[i]+(1-2*(i%2))*(t%2))//2 for i in range(6)]
    for i in act:
        assert len(U[i])<=N[i-1]+N[(i+1)%6]-M[i]+1-i%2
        j,k = (i+1)%6,(i+5)%6
        total = level[i] - (1-2*(i%2))*(t%2)
        hi = min(level[j], total+level[(k+3)%6])
        lo = max(-level[(j+3)%6], total-level[k])
        n = hi-lo+1
        assert n == 1 + min(level[j]+level[k]-total,
                            total+level[(j+3)%6]+level[(k+3)%6],
                            level[j]+level[(j+3)%6],level[k]+level[(k+3)%6])
        assert len(U[i])<=n
        cap += n - int(j in act)
    assert len(set().union(*U))<=cap
    A=tuple(acc[i]+len([k for k in act if k%3!=i])-2 for i in range(3))
    if prior and len(act)<=2:
        assert len(act)==2 and act[1]-act[0]!=3
        assert min(acc)<=0
        prior=False
    calls+=1
    return C,edge,G,N,t,g,A,prior

def play(s,p,blocked):
    q=step(s,p)
    blocked=blocked|frozenset(p)
    return (q[0],q[1]-blocked,*q[2:]),blocked

def walk(s,blocked,left):
    if not left:return
    for r in range(1+min(len(s[1]),s[4]+1-s[5])):
        for p in combinations(s[1],r):
            q,b=play(s,p,blocked)
            walk(q,b,left-1)

if __name__=='__main__':
    walk(start,frozenset(),5)
    print('All deadline-set prefixes through turn 5:',calls)
    rng=Random(5841)
    for trial in range(140):
        s=start;blocked=frozenset()
        for _ in range(50):
            r=min(len(s[1]),rng.randrange(s[4]+2-s[5]))
            s,blocked=play(s,rng.sample(sorted(s[1]),r),blocked)
    print('Checks including 140 random 50-turn plays:',calls)
    print('Minimum active directions seen:',minactive)
