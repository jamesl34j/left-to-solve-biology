from pathlib import Path
from hashlib import sha256

# npnelson's unaltered Markdown at d88aced9afdee3e1bcffbb7c9489e31b4876cea6.
s = Path("np1.md").read_text(encoding="utf8").split("~~~c\n")[1].split("~~~")[0]
assert sha256(s.encode()).hexdigest() == "e43dab96e3477c21582b2c159994b9f0f1274f932953b74094797e9ccbbc9149"
lines = s.splitlines(True)
edits = [
    (0,1,r'''// Necessary guard budgets on the hexagonal grid. Adapted from npnelson #4283.
'''),
    (2,3,r'''// DP on fan subsets, conditional side costs from sturdy4days #8044.
// Ordinary calendar only. New branch for simultaneous opposing sides.
'''),
    (15,17,r'''static int coord[CELLS][3], assigned[CELLS]; long long mark[CELLS], tick;
static int bound, mode, symmetry;
'''),
    (18,19,r'''static long long calls,deep; static long long visits[DEP], kept[DEP], rejected[DEP];
'''),
    (22,23,r'''    int base, split, slack, share, dir, gamma[6];
'''),
    (28,29,r'''    Fan fan[6]; int num[6];
'''),
    (46,54,r'''
// For a prefix with stored cost t+z, previous stored depth = max(1,z).
// Appending a fan without a calendar exception.
static inline int advance(int z,int x,int split){
    int l=z+x;
    return mx(z,mx(l+split,2*l+split-1));
}
static inline int bit(int mask){return __builtin_ctz((unsigned)mask);}
static inline int pop(int mask){return __builtin_popcount((unsigned)mask);}
static inline int mn(int a,int b){return a<b?a:b;}

// Only use increasing lower bounds, dropping the separate width check.
// Rows z[m] are costs above t for a processed set m.
// Row r[m][v] bounds (u_v at actual closure) minus uncharged slack.
static int fits(const Frame *f,int t,int limit,int w){
    (void)w;
    if(f->width>limit || f->guards.n>limit)return 0;
    int c=f->count, all=(1<<c)-1, rem=limit-t;
    int z[64], r[64][6];
    z[0]=f->guards.n-t;
    if(c<=1)return !c || advance(z[0],f->fan[0].base,f->fan[0].split)<=rem;
    for(int m=1;m<=all;m++){
        if(pop(m)>c-2)continue;
        int best=limit+1, cut[6];
        for(int v=m;v;v&=v-1)cut[bit(v)]=-10000;
        for(int v=m;v;v&=v-1){
            int j=bit(v), p=m^(1<<j);
            if(z[p]>rem)continue;
            const Fan *a=&f->fan[j];
            int next=advance(z[p],a->base-pop(a->share&p),a->split);
            if(next>rem)continue;
            best=mn(best,next);
            cut[j]=mx(cut[j],(mx(1,next)+a->split)/2-next);
            for(int h=p;h;h&=h-1){
                int k=bit(h);
                cut[k]=mx(cut[k],r[p][k]-next);
            }
        }
        z[m]=best;
        if(best<=rem)for(int v=m;v;v&=v-1)r[m][bit(v)]=cut[bit(v)]+best;
'''),
    (55,61,r'''    for(int j=0;j<c;j++)for(int i=0;i<c;i++){
        if(i==j)continue;
        const Fan *a=&f->fan[j],*b=&f->fan[i];
        int m=all^(1<<j)^(1<<i);
        if(z[m]>rem)continue;
        int x=a->base-pop(a->share&m), y=b->base-pop(b->share);
        int l=z[m]+x, d0=2*l-1+a->split;
        int d=mx(1,advance(z[m],x,a->split));
        if(advance(advance(z[m],x,a->split),y,b->split)>rem)continue;
        int X=l-2+y+b->split*a->split;
        if(X<1 || d<2)return 1;
        int bad=0, rr[3]={X+1,0,0}, n=1;
        for(int v=(b->dir<3?3:0), last=v+3; v<last;v++){
            if(v==a->dir || v%3==b->dir%3)continue;
            int q=f->num[v], M=0;
            if(q>=0){
                assert(m&(1<<q));
                M=mx(r[m][q],pop(f->fan[q].share)-f->fan[q].base);
            }
            int Z=l-2+(1-b->split)*a->split-mx(b->slack+2,M+1);
            if(Z<0)continue;
            rr[n++]=Z+1;
            if(d+6+2*(X+Z+mn(X,Z))>rem)bad=1;
            if(Z>=1 && mode){
                int U=X-b->gamma[v]-pop(b->share)-2;
                if(d+5+4*X+2*Z+mx(0,mn(6*Z+4,d0+2*U+2-d))>rem)bad=1;
            }
'''),
    (62,83,r'''        if(n==3){
            int lo=mn(rr[0],mn(rr[1],rr[2])), hi=mx(rr[0],mx(rr[1],rr[2]));
            if(d+4*(rr[0]+rr[1]+rr[2])+4*lo-2*hi>rem)bad=1;
'''),
    (84,84,r'''        if(!bad)return 1;
'''),
    (88,93,r''''''),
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
    (220,221,r'''        
'''),
    (224,228,r'''
'''),
    (268,272,r'''    assert(argc==3 || (argc==4 && !strcmp(argv[3],"sym")));
    symmetry=argc==4;
    bound=atoi(argv[1]);mode=atoi(argv[2]);
    assert(10<=bound && bound<=800 && 0<=mode && mode<=1);
'''),
    (286,287,r'''    printf("closed budget %d mode %d visits %lld improved %lld\n",bound,mode,total,improved);
'''),
]

for lo,hi,addition in reversed(edits):
    lines[lo:hi] = addition.splitlines(True)
result = ''.join(lines).encode()
assert sha256(result).hexdigest() == "819ac7cb053eff36291aca02d01b7c46f23e80515a1f52aef091543330e31aa3"
Path("honey.c").write_bytes(result)
