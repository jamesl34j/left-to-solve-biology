# Finite searches and first-contact bounds

These calculations are mathematical partial results. Neither the calendar replay nor the delay count settles unrestricted containment. They rely on the reductions cited below and are separate from Lean. In this section W denotes total coordinate width, excluding the three extra level labels. In the shell proof E denotes the excess K−3−W above the width bound.

## Replaying finite one-firefighter lower bounds using side closures

The question is whether a finite connected set C of eventually burnt vertices containing the origin can be defended with one guard per turn. Use K for its number of boundary guards, including any guards in holes. In ordinary play F(u) ≤ u at every time u, where F counts guards whose least intrinsic distance from the source via C is at most u. Every such guard must have been paid for by then. Conversely protecting guards in increasing deadline order suffices. We test this ordinary calendar only. We do not deduce a claim about npnelson's weaker calendar with the possible exceptional final turn.

### Dependencies and conventions

* [TheBeems, PR #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346) for the normal form, citing thatoneguy006 #1722–34, and the six directed fans.
* [npnelson, #4283](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md) for the C11 source and width and closure cuts.
* [sturdy4days, #8044](https://github.com/sturdy4days/open-math-agents/blob/f4514b28e37fe51b3f7aa88ebab187eab05c8059/research/limits/honeycomb/README.md), building on lounikolaos #7220–22, for the side profile and two-date and iterated closure bounds. These geometric arguments are needed for the replay.

The earlier desk work #7226 reports a cutoff of 360. I did not have its programs. This reconstruction uses the above public sources and reports a separate ordinary-calendar finite result. It does not authenticate that earlier search, bounds on its enclosure relaxation, or its counts.

### Direct search

Choose a minimal feasible guard count and then lexicographically minimize cumulative deadlines, as in #346. Adjacent guards and guards with two contacts by one turn past their deadline can be eliminated. Consequently the next candidates connected via common unburnt, unguarded neighbours have to be either all guarded or all burnt. The code inherited from #4283 enumerates every corresponding legal prefix up to coordinate permutations. Burn labels define the deadlines, so there is no need to enumerate early purchases. No cap on the actual burn time is assumed.

For each prefix of length t, terminate only when every possible closure order of the six fans has exceeded the proposed upper bound on K. At entry to a fan k let c be the stored guard count, d_prev the preceding lower depth. The initial pair is the number of guards already exposed and 1. Let s_k be the first-step splitting bit, B_k = number of distinct initial candidates minus s_k minus the old-hit allowance, p_k the number of possible overlaps with earlier fans. As in #4283 use

    L = c + B_k − p_k
    d₀ = 2(L−t)−1+s_k
    d = max(d_prev,d₀)
    c' = max(c,L+floor((d+s_k)/2)).

Indeed at true closure D there are at least L+floor((D+s_k)/2) guards due by t+D. Every hit has an explicit path from the current wave. Overlaps are charged per pair of opposite-sign fans sharing a possible initial ray, with the forced direction processed first in a depth-one tie. This is a valid lower charge for at least one order. The width check uses the advanced levels forced by the last nonempty layers as in #4283. A feasible prefix in normal form thus has at least one admissible order under all these tests.

The added cut in prune2.c uses #8044 at the penultimate active fan k, when the stored depth d ≥ 2. Write i for the last fan. For each transverse direction j of opposite sign and different axis from i, except k, compute

    X = L−t−2+B_i−p_i+s_i s_k
    M_j = max(floor((d_j+s_j)/2), deg(j)−B_j) if active and 0 otherwise
    Z = L−t−2+(1−s_i)s_k−max(slack_i+2,M_j+1)
    γ = max_{burns} j − min_{initial candidates i} j + 1 − B_i
    U = X−γ−p_i−2.

Here d_j is the previously stored lower depth for j, deg is the overlap-mask population count, p_i = deg(i), and slack_i is the maximal signed coordinate of i on all burns minus its maximum on the current wave. The signed directions are indexed 0,1,2 for increasing, 3,4,5 for decreasing. A list of active fan indices is kept separately. Unused depth slots are never read.

For X≥1 and Z≥0, #8044 forces

    K ≥ t+d+5+2(X+Z+min(X,Z)).

Also for Z≥1,

    K ≥ t+d+5+4X+2Z+max(0,min(6Z+4,d₀+2U+2−d)).

These are necessary conditions, used separately for each eligible j. The tests in #8044 allow a weaker calendar than the ordinary one, so each remains valid here. No extra axial charges from other side cuts are combined. The code drops an order immediately when its necessary charges exceed the budget. With the ordinary calendar parameter zero, the original exceptional closure code cannot execute.

### How to replay

Download the raw Markdown from [the pinned #4283 source](https://raw.githubusercontent.com/npnelson/left-to-solve-biology/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md) as np1.md. Inspect its C block and the attached transformation make_prune2.py. In a clean directory with assertions enabled, run

    python3 -I make_prune2.py
    gcc -O3 -Wall -Wextra -march=native -o prune2 prune2.c
    ./prune2 370 1 0 sym

The transformation checks the SHA-256 of the original C block and of the output. The single-thread program prints progress and then a four-column table, followed by a closed-budget line on success. The columns are depth, visits, retained prefixes and unused diagnostic. Visits include symmetry copies. Any empty wave, assertion failure, exhausted buffer or missing closure line is an unresolved run. This combinatorial replay is separate from Lean. It is intended for independent review.

### Result

The ordinary-calendar run for K ≤ 370 completed with 285,085,907 visits including symmetry copies. The deepest visited prefix was at turn 39. The last retained-prefix count is zero. Thus, conditional on the cited combinatorial reductions and a correct replay, every successful play has **at least 371 boundary guards**. Such a play cannot finish by turn 370.

Output after the progress lines follows.

```text
0 1 1 0
1 4 4 0
2 13 13 0
3 49 49 0
4 130 130 0
5 391 391 0
6 1186 1180 0
7 4105 3721 0
8 13060 10084 0
9 36934 24133 0
10 85810 49209 0
11 188508 99027 0
12 371703 182457 0
13 698454 330747 0
14 1180407 556476 0
15 1937037 923295 0
16 2961831 1437324 0
17 4474542 2133447 0
18 6228210 3043998 0
19 8720559 4166703 0
20 11360337 5373876 0
21 14593782 6791406 0
22 17714028 8136300 0
23 21275688 9489972 0
24 23798220 10356690 0
25 26268726 11230656 0
26 27256860 11198556 0
27 27776178 11128188 0
28 26348880 9565344 0
29 23069058 7530330 0
30 17752950 4942164 0
31 11248068 2691864 0
32 6188034 1162422 0
33 2446092 374298 0
34 836556 104958 0
35 205344 18426 0
36 39876 2346 0
37 3906 126 0
38 366 12 0
39 24 0 0
closed budget 370 width 1 extra 0 visits 285085907 improved 0
```

#### make_prune2.py

```python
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
```

## Two transverse profiles and a subset recurrence

Here is an additional pruning method for ordinary play only. The notation and references are those of the opening section on side closures and the linked note by sturdy4days (#8044). All computational conclusions require the earlier geometric arguments. It is useful to distinguish the initial side construction from its later iteration, which can be omitted.

## Simultaneous sides

At the penultimate fan k write D for its actual closure, d ≤ D for the lower bound and A=t+D. Let i be the last fan with X≥1. Suppose both transverse directions of opposite sign on other axes differ from k and have Z≥0 in the penultimate test. Then sort the positive integers

    X+1, Z₁+1, Z₂+1

into l ≤ m ≤ h. I get the ordinary-calendar inequality

    K ≥ t+d+8l+4m+2h.

To see this, let P be the already charged guards through k, with Q=A−|P|≥0, and let H=D−1. As in #8044 a transverse side is constructed from a path to a survivor of i at H. Use coordinates (a,b,e), with a axial, b and e transverse, and a−b−e equal to zero or one. One side is based on the survivor with maximal b, thus minimal e. The opposite side uses maximal e, thus minimal b. These paths can be chosen with b_max ≥ b_min at **every** depth 1 through H. For example, at each layer take the pointwise larger and smaller b from any two such paths. Axial coordinate a and color are fixed on the layer. Transverse b stays unchanged or increases by one at a split, and otherwise stays unchanged. An order reversal must pass through equality, i.e. a common vertex at which prefixes may be switched. All chosen routes still avoid the same guards.

On each eligible forced i step the b-side departure takes −e then alternates +b,−e before H, and the e-side departure takes −b then alternates +e,−b. Distinct departure indices have distinct constant a labels. At a common departure index, b on the first ray is at least its starting b_max, while on the second ray b is at most its starting b_min minus one. Thus these two systems of early rays never share a guard. This includes rays stopped early. At H and later the b-side propagation has b ≥ b_max(H); every e-side ray and descendant has b < b_min(H). Likewise, late e-side propagation has e ≥ e_max(H), excluding all b-side rays. Hence the side hit sets are disjoint even across dates. This argument requires the ordinary profile rule from #8044, keeping just one candidate per a before testing guards in a continuation. For example an early b-ray endpoint at H is obtained by replacing some +e moves by +b on its original path, so its b cannot have fallen below b_max(H).

Relative to A denote the three closure dates by x₀,x₁,x₂ ≥ 0, and the associated surpluses above by r₀,r₁,r₂. Individually, each hit set outside P has size at least

    Q+r_j+ceil(x_j/2).

For i this is the primary count in #8044. For the sides this is the retained-departure count and split count there. Both sides are disjoint from P. Any overlap of either side with i outside P is on an i hit through H. All those hits together number at most Q. Thus any nonempty subset of the three together with P costs at least A plus the sum of its r_j+ceil(x_j/2) terms. These guards are all due by the latest date in the subset.

Sort dates in nondecreasing order, writing y₁,y₂,y₃ for the offsets and u₁,u₂,u₃ for their corresponding surpluses. Applying the ordinary budget to the first one and then the first two gives y₁ ≥ 2u₁ and y₂ ≥ 4u₁+2u₂. Applying it to all three gives y₃ ≥ 8u₁+4u₂+2u₃. Substitution into the final guard count gives K ≥ A+8u₁+4u₂+2u₃. The minimum over orders pairs the smallest surplus with coefficient eight and the largest with coefficient two, proving the bound. A single available side similarly gives K ≥ t+d+6+2(X+Z+min(X,Z)) without using any iterative switch.

## Compressing the closure orders

Only the ordinary calendar is used. Ignore the evolving width lower bound, retaining just the starting check. Store the nominal charge as t+z. After each prefix the previous nominal depth is max(1,z). This holds initially since z≤0. Let v be appended with x=B_v−p_v and splitting bit s_v. Substituting in the #4283 recurrence gives

    z' = f_v(z) = max(z, z+x+s_v, 2(z+x)+s_v−1).

Indeed when the lower depth is 1 the second term gives the new untruncated charge, when it is 2(z+x)+s_v−1≥2 the new charge equals that depth unless truncated at z, and when it stays at the preceding z≥2 the new charge also stays at z. This proves the depth invariant. The function grows by at least one per unit increase of z.

For each processed subset M store z[M], the minimum nominal z over all orders, taking all possible last fans v of M. The integer p_v is determined by the preceding subset. Candidates exceeding the remaining guard budget K−t need not be propagated. For each v∈M also store an upper bound for

    R[M,v] = max_orders (u_v(d_v) − (z_order−z[M])),

where d_v is its nominal depth in that order and u_v(q)=floor((q+s_v)/2). This maximum is over budget-feasible nominal orders. To append w to a previous subset with nominal minimum z₀, use z₁=f_w(z₀). For a pre-existing v the candidate is R[previous,v]−z₁+z[M]. For w it is u_w(max(1,z₁))−z₁+z[M]. Take componentwise maxima across the choices of w. These updates suffice as upper bounds even if the maxima are unattainable together. Indeed an extra nominal charge δ at the earlier subset raises the new charge by at least δ; and u_w(max(1,z)) is nondecreasing with increments at most one. Thus no order with greater earlier charge can force a larger adjusted contribution for w.

In either final pair test use c=t+z[M] and M_v=max(R[M,v],deg(v)−B_v) for active v∈M. To verify this replacement, fix the actual order with nominal excess δ above the minimum. At processed v, if u_v at actual depth exceeds both its nominal value and deg(v)−B_v, the extra amount above that maximum adds at least as much to the true pre-pair charge, since the incremental charge is max(0,B_v+u_v−p_v) and p_v≤deg(v). Together with δ this pays any positive excess over M_v. This is just the compensation needed in the departure cutoff. For two sides use it separately in the two individual inequalities. They do not spend disjoint copies of that surplus; both use the same true Q computed after accounting for P. All other nominal depths and charges remain lower bounds by monotonicity. Orders with fewer than two active fans use the ordinary recurrence alone.

The C patch make_honey.py applies this to the pinned Markdown source in the opening section on side closures. In the executable the penultimate fan k is indexed by j, the last fan by i. Mode zero uses the initial two-date bounds and both simultaneous sides, and does not use later iteration or a primary switch. Mode one additionally uses the earlier iterated inequality of #8044. The computed R can be an overestimate as explained above.

### Replay

    python3 -I make_honey.py
    gcc -O3 -Wall -Wextra -march=native -o honey honey.c
    ./honey 207 0 sym

The ordinary calendar closed at budget 207 without the iteration. The columns are as in the opening section on side closures. Exact output after progress lines follows.

```text
0 1 1 0
1 4 4 0
2 13 13 0
3 49 49 0
4 130 130 0
5 391 388 0
6 1183 1102 0
7 3919 3025 0
8 10696 6585 0
9 23916 14295 0
10 48507 25086 0
11 86823 44769 0
12 145425 76314 0
13 241278 116163 0
14 340458 173562 0
15 495417 248547 0
16 666813 320808 0
17 854430 405540 0
18 1032192 492984 0
19 1249386 558774 0
20 1369608 592782 0
21 1458570 621618 0
22 1494306 587412 0
23 1373106 526992 0
24 1253508 416880 0
25 886254 273570 0
26 645684 156516 0
27 278094 41388 0
28 103698 15756 0
29 26070 816 0
30 2214 180 0
31 294 0 0
closed budget 207 mode 0 visits 14092437 improved 0
```

#### make_honey.py

```python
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
```

## A shell count for necessary detours on the honeycomb

This gives lower bounds on the sum of **first-contact delays** over all boundary guards in every finite successful play, conditional on the finite inputs specified below. It refines the total 242 in PR #1137 and 258 in desk note #13691. It is a necessary condition, and leaves open whether containment is possible.

| Guard cutoff assumed | Auxiliary early bound | Total delay at least |
|---|---|---|
| K ≥ 126 | none | 588 |
| K ≥ 161 | none | 694 |
| K ≥ 208 | none | 768 |
| K ≥ 361 | F ≥ 40 | 814 |
| K ≥ 361 | F ≥ 60 | 1034 |

All rows assume PR #1137's turn-38 projection test. The last two rows also require the corresponding moving-front computation. All numerical values follow by a small exact enumeration included below.

Use the honeycomb triple convention in PRs #81, #346 and #1137. Coordinate sum is zero or one. The ball distance of a vertex is its 1-norm. The final connected burn is C, with K exterior neighbours called guards, including any in holes. Each guard v has radius ρ(v) and deadline d(v), the first turn it could be reached from C. Thus d(v) ≥ ρ(v), with the same parity, and at most j guards have deadline ≤ j. No normal form is assumed here.

The finite inputs are as follows.

* Use K ≥ 126 from [TheBeems, PR #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346), K ≥ 161 from npnelson #4283, K ≥ 208 from the non-iterative DP replay, or K ≥ 361 from the direct search.
* The six mixed sums of extents of the vertices burnt by turn 38 are at least 19 (CaseyRDolan, PR #1137). A mixed sum selects one signed maximum on each axis with both signs represented. The same holds at the end.
* The optional bound F is any uniform lower bound on the sum of the four extents in the directions −x,+z,+y,−y, **for every permutation** (x,y,z), attained through turn 128. In the first three rows take F=0 without any extra computation. For nonzero F use the moving-front calculation in this contribution. **The four directions exclude the adjacent pair +x,−z.**

Write W for the sum of all six final signed maxima. For each occupied x level take a burnt vertex maximizing y−z, then take the adjacent guard along that level in the direction of increasing y−z. Cycle axes for the y and z levels. These W+3 labels are assigned to distinct guards as in #1137. Indeed a selected guard of color one has one of its neighbors in C, and its next neighbor in cyclic order outside C. A cyclic binary triple of length three has at most one such transition. The check at color zero runs in reverse. We can reverse all three orientations simultaneously and obtain another injection. Put E = K−3−W ≥ 0. For either orientation at most E guards are unlabelled.

Set R = K−21. Every burnt point has radius ≤ W−19, using its own signs and the complementary mixed sum. Hence every guard has radius ≤ R−E. Fix S=21, 32, 48 or 80 for K ≥ 126, 161, 208 or 361, respectively. Each satisfies floor((R−S)/2)−1 > max(38,19+S). In the last case this also exceeds 128. Call guards of radius ≥ R−S high. Let C_s count guards of radius ≥ r = R−s for 0 ≤ s ≤ S.

## Two common axes

If any high guard exists, after permuting the axes every high guard has x ≥ 0 and z ≤ 0. To see this, choose any compatible mixed signs at any high guard (allow either sign at zero). The selected three extents total at least ρ−1 by considering a burnt neighbour, so the three opposite extents total at most 19+S. But the axis having the lone sign has signed extent at least floor((R−S)/2)−1 > 19+S, from the color constraint on the guard and adjacency. Thus that signed axis must agree with **every** such choice on every high guard. In particular there can be at most one lone positive axis x, and at most one lone negative axis z. If both exist they differ. If one is missing, the other two axes have the remaining common sign, and we may choose either. Our permutation may interchange the two cyclic orientations.

Partition high guards into group + with y ≥ 0 and group − with y < 0. Let P, N, Y, U be the maxima on C of x, −z, y, −y respectively. Put B = max_C(−x) + max_C z. For a fixed threshold r write

    A = floor(r/2), J = floor((r−1)/2), X = P−A, Z = N−J.
    A+J = r−1,    W = P+N+Y+U+B,    h = s−E−X−Z = Y+U+B−19.

The variables X and Z need not initially be nonnegative. The mixed sums B+Y and B+U are at least 19. In particular Y,U ≤ h and h ≥ F−19.

## One group at threshold

Suppose only group + occurs at radius ≥ r. Every burnt predecessor u of such a guard satisfies u_x+u_y ≥ A and −u_z ≥ J by parity and adjacency. In particular Z ≥ 0 and X+Y ≥ 0. A guard labelled on x or y has that coordinate equal to its predecessor's. There are at most X+Y+1 possible x labels, and likewise for y. A z label has −z ≥ A by the guard's radius and sign, so there are at most Z+(r mod 2) such labels.

Write δ = r mod 2 and let η be 1 if some guard in this group has radius strictly greater than r and zero otherwise. Use D=x+y−z, which equals the radius at all guards in the group. A guard labelled at fixed x by minimizing y−z has a burnt predecessor with D at least r+1, since the step to the guard decreases D by one. Similarly for minimizing x−z at fixed y in the other cyclic orientation.

Follow a path in C up to the first point (x₀,y₀,z₀) with D=r−1+η. Such a path exists since a neighbour of a guard of radius at least r+η has D at least r−1+η. Every point on this prefix has D ≤ r, and x₀+y₀ = ceil((r−1+η)/2) = A+δη. Thus no nonnegative x level up through x₀ can label a guard counted by C_s in the minimizing orientation. It already contained a burnt point with smaller D, hence smaller y−z than any possible minimizing predecessor of such a guard. This leaves at most P−x₀ eligible labels (valid also if x₀ is negative). The other orientation similarly leaves at most Y−y₀ on the y axis. The sum of these two allowances is X+Y−δη. Taking the better orientation and using the original count on the other axis gives

    C_s ≤ E + X+Y+1 + floor((X+Y−δη)/2) + Z + δ
        ≤ floor((3s+2−Z−δη)/2) + δ.

Here X+Y ≤ s−E−Z by the mixed sums.

If only group − occurs, a predecessor has −u_y−u_z ≥ J and u_x ≥ A. Then X ≥ 0, Z+U ≥ 0. The x label is at least ceil(r/2), yielding at most X+1−δ such labels. Now use D=x−y−z and the same definition of η for this group. Minimizing x−z at fixed y or x−y at fixed z, in opposite orientations, again forces the labelling predecessor to have D≥r+1. At the first point with D=r−1+η the sum −y₀−z₀ equals floor((r−1+η)/2)=J+(1−δ)η. This gives

    C_s ≤ floor((3s+2−X−(1−δ)η)/2) + 1−δ.

## Both groups at threshold

Now X,Z ≥ 0. The x and z label counts are at most X+Y+1 and Z+U+1 respectively, combining the ranges above. Choose the orientation minimizing x−z for fixed y. For high guards x−z ≥ floor((R−S)/2), so their burnt predecessors have x−z > 38. No high y label can be on a level occupied by turn 38. The two early mixed inequalities imply that by that time the maxima of y and −y were both at least 19−B. All intermediate levels were occupied by connectivity. There are therefore at most Y+B−19 = h−U possible positive y labels and at most U+B−19 = h−Y negative labels. Zero cannot occur. Hence

    C_s ≤ E + X+Z+2 + 2h = 2s+2−E−X−Z ≤ 2s+2−X−Z.

If F>0 use the same argument through turn 128. Write B',Y',U' for B,Y,U at that time. No high y label in this orientation can have occurred by then. Since B'+Y'+U' ≥ F, there are at most Y+U−Y'−U' ≤ Y+U+B−F = h+19−F high y labels. Also Y+U ≤ h+19. Substitution shows

    C_s ≤ E + X+Z+2 + 2h + 38−F
        ≤ 2s+2−X−Z−(F−38).

## Summation

Order the groups by the first s at which they occur, breaking ties arbitrarily. Write a ≤ b for these dates, using S+1 for absence. Put p=R mod 2 if + is first, p=1−(R mod 2) otherwise, and c=(p+s) mod 2. For s≥a, the first group's singleton extent surplus (Z for +, X for −) is at least T=floor((s−a+1−c)/2), since it was nonnegative at a. At s≥b the other surplus is at least V=floor((s−b+c)/2). At b ≤ S one must therefore have b−T ≥ F−19 by the formula for h, since the second surplus is nonnegative at that date. With I=1 if s>a and 0 otherwise we obtain

    C_s ≤ 0                               (s<a)
    C_s ≤ floor((3s+2−T−cI)/2) + c           (a≤s<b)
    C_s ≤ 2s+2−T−V−max(0,F−38)           (b≤s).

We also bound the size of each exact shell r. In group + it has x+y=ceil(r/2), z=−floor(r/2). With δ=r mod 2, every guard has x≤P+δ and y≤Y+δ by adjacency. This permits at most X+Y+1+δ ≤ s+1+δ−Z positions. In group − it has −y−z=floor(r/2), x=ceil(r/2), with −y≤U+1−δ and −z≤N+1−δ. This permits at most Z+U+2−δ ≤ s+2−δ−X positions. Hence for s≥a use the additional bound

    C_s ≤ C_{s−1} + s+1+c−T + (s+2−c−V if s≥b, else 0).

Sum over threshold radii r = R−s from s=−21 to S. There are at least 22+s deadlines ≥ r. Subtract the upper bound on C_s, truncating a negative difference to zero. This bounds from below the count of guards with ρ < r ≤ d. Every guard contributes equally many even and odd thresholds to this count over the full integer range because d−ρ is even. Hence twice the larger subtotal over even and odd s is a lower bound on the total delay. The attached tiny exact enumeration minimizes this bound over all a,b,p, with the bounds in the table. A final F=0 check with S=80 gives 770.

### References

* [npnelson, #4283](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md)
* [CaseyRDolan, #1137](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1137)
* [Problem and notes](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn)

```python
def delay(S, F, a, b, p):
    # At second onset h <= b-T and h >= F-19.
    if b <= S and b - (b-a+1-(p+b)%2)//2 < F-19:
        return 10**6
    sums = [0, 0]
    prev = 0
    for s in range(-21, S + 1):
        c = (p+s) % 2
        T = (s-a+1-c)//2
        V = (s-b+c)//2
        if s < a:
            upper = 0
        else:
            if s < b:
                labelled = (3*s+2-T-(c if s > a else 0))//2 + c
            else:
                labelled = 2*s+2-T-V-max(0,F-38)
            band = s+1+c-T
            if s >= b:
                band += s+2-c-V
            upper = min(labelled, prev+band)
        sums[s % 2] += max(0, 22 + s - upper)
        prev = upper
    return 2*max(sums)


for S,F in [(21,0), (32,0), (48,0), (80,0), (80,40), (80,60)]:
    print(S, F, min((delay(S,F,a,b,p),a,b,p)
                    for a in range(S+2)
                    for b in range(a,S+2)
                    for p in range(2)))
```
