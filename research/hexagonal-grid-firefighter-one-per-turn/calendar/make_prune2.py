from pathlib import Path
from hashlib import sha256

# npnelson's unaltered Markdown at d88aced9afdee3e1bcffbb7c9489e31b4876cea6.
s = Path("np1.md").read_text(encoding="utf8").split("~~~c\n")[1].split("~~~")[0]
assert sha256(s.encode()).hexdigest() == "e43dab96e3477c21582b2c159994b9f0f1274f932953b74094797e9ccbbc9149"
lines = s.splitlines(True)
edits = [
    (15,16,r'''static int coord[CELLS][3], assigned[CELLS]; long long mark[CELLS], tick;
'''),
    (18,19,r'''static long long calls,deep; static long long visits[DEP], kept[DEP], rejected[DEP];
'''),
    (22,23,r'''    int base, split, slack, share, dir, gamma[6];
'''),
    (28,29,r'''    Fan fan[6]; int num[6],d[6];
'''),
    (76,76,r'''        if(nc>limit || nw>limit)continue;
        if(mode>0 && d>=2 && __builtin_popcount((unsigned)done)==f->count-2){
            int i=__builtin_ctz((unsigned)((1<<f->count)-1-done-(1<<j)));
            Fan b=f->fan[i];
            int p=__builtin_popcount((unsigned)b.share);
            int X=L-t-2+b.base-p+b.split*a.split;
            int impossible=0;
            if(X>=1)for(int z=0;z<6;z++)if((z<3)!=(b.dir<3) && z%3!=b.dir%3 && z!=a.dir){
                int q=f->num[z];
                int M=0;
                if(q>=0){
                    const Fan *v=&f->fan[q];
                    M=mx((stack[t].d[q]+v->split)/2,__builtin_popcount((unsigned)v->share)-v->base);
                }
                int Z=L-t-2+(1-b.split)*a.split-mx(b.slack+2,M+1);
                int U=X-b.gamma[z]-p-2;
                if(Z>=0){
                    int r=t+d+5+2*(X+Z+(X<Z?X:Z));
                    if(Z>=1){
                        int u=d0+2*U+2-d;
                        r=mx(r,t+d+5+4*X+2*Z+mx(0,u<6*Z+4?u:6*Z+4));
                    }
                    if(r>limit)impossible=1;
                }
            }
            if(impossible)continue;
        }
        stack[t].d[j]=d;
'''),
    (94,95,r'''    int top[6], shared[6]={0}; int *num=f->num;
'''),
    (106,107,r'''        assert(tick<INT64_MAX);
'''),
    (137,138,r'''        Fan *v=f->fan+f->count++;
        *v=(Fan){u.n-split-old,split,f->lo[j]-top[j],0,j,{0}};
        for(int b=0;b<6;b++)if((j<3)!=(b<3) && b%3!=j%3){
            int m0=DEP;
            for(int a=0;a<u.n;a++)if(axis(u.a[a],b)<m0)m0=axis(u.a[a],b);
            v->gamma[b]=f->lo[b]-m0+1-v->base;
            assert(v->gamma[b]>=0);
        }
'''),
    (217,218,r'''    visits[t]+=mult; if(++calls%1000000==0){printf("calls %lld at depth %d, max=%lld\n",calls,t,deep);fflush(stdout);}if(t>deep)deep=t;
'''),
]

for lo,hi,addition in reversed(edits):
    lines[lo:hi] = addition.splitlines(True)
result = ''.join(lines).encode()
assert sha256(result).hexdigest() == "d02dba18d7d80944bea97d98a35109914946062a3f83b9d80b345dfaca458233"
Path("prune2.c").write_bytes(result)
