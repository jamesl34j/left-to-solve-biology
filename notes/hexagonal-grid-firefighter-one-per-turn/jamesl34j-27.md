# One firefighter on the honeycomb needs at least 1,270 guards

**Partial result for [the hexagonal grid problem](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn)** by jamesl34j with Codex, GPT-6. The question of whether one vaccination per turn can ever contain the fire remains open. The proofs below give necessary conditions for any solution, including one exact test of a proposed final region.

**Every legal schedule infects at least 157,737 sites by the start of turn 1,269.** The infected set grows strictly on every transition from $t$ to $t+1$ for $0\le t<1269$. Any winning play must protect at least 1,270 distinct boundary sites. The previous [849-guard result](https://github.com/jamesl34j/left-to-solve-biology/blob/9e0b24fece8e56cdbac0b8de871249bb5342dd1f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-25.md) gave 66,201 sites by 848. The new lower bound at that same date is 115,716.

## Statements to check first

The root file is `Calendar88`. Its only direct import is `Result1270`. Use the prefix `Bio.hexagonal_grid_firefighter_one_per_turn` for the following names. The last section contains a source collector, the dependency list and the Lean code.

| Lean name | Claim |
|---|---|
| `Bridge.schedule1270` | Strict growth through 1,269 and a finite set of at least 157,737 points equal to the infected set at that date |
| `Bridge.scheduleCalendar88` | A lower bound at each of the 723 dates from 548 through 1,270 |
| `Align.guards1270` and `Align.date1270` | At least 1,270 boundary sites and 1,270 completed protection turns at containment |
| `Geom.wide1270` and `Geom.rim1270` | At least 1,270 occupied rows at 1,269 and at least 1,270 boundary sites at every date thereafter |
| `Geom.splits84` and `Geom.capacity88` | At least four more row segments than boundary sites in a winning region, and a corresponding area restriction |
| `Geom.horizon1280` | With final boundary at most $K$, the original strategy reaches its final burned set by $3K-1281$ and fully protects it by $3K-1280$ |
| `Geom.prefix1270` and `Geom.certificates1270` | Exact tests for a specified region and an equivalent existential formulation of the original question |
| `Screening.screen1270` | If a win with boundary at most 1,270 exists, some strategy wins by turn 1,737. This allows a different region and up to 1,737 guard placements |

### Which turn is counted

Let $C_t$ be the fire at the start of turn $t$, after $t$ vaccinations and $t$ spreads. Initially $C_0$ contains just the origin. The rim of a region is the set of **distinct** exterior neighbors. This includes the sites in holes. A full boundary at date $m$ means the rim of $C_m$ is covered by protections already in place. If $C_t=C_{t+1}$, the last necessary vaccination might have been made during turn $t$. This gives a full boundary by $t+1$ and explains the one-turn offset in the growth result.

`Brick` uses the point, adjacency, vaccination, infection and win definitions of the [brick-wall statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/35). `Schedules` identifies the infection sequence of any legal schedule with a play of the one-origin game. `Transfer82` takes the bounds back to the actual brick-wall points, using the bijection and the one-turn observation above.

### Why a finite test helps

A proposed region $A$ with $K$ boundary sites must pass the following checks. Count occupied rows in the three zigzag directions, with combined count $W$. Count their maximal occupied segments, with combined count $S$.

* Reject if $W<1270$ or $|A|<157737$. Reject also if $S<K+4$ or $6(|A|+S)>K^2+6K$. In particular $6(|A|+4)\le K^2$. Since $W\le K$, a region consisting of a single interval in every occupied row cannot work.
* For the exact test `region84 1270 157737`, check origin membership, the width, size and segment cutoffs, and that the internal ball about the origin of radius $S-5$ fills $A$. Check at each $j<K$ that at most $j$ exterior sites are due. A site is due by $j$ if it is outside $A$ and adjacent to the internal ball of radius $j-1$, with nothing due at zero.
* The area inequality is an additional rejection test. `Geom.required88` gives another one. The internal ball at each tested date must have at least the number of sites given by the calendar below.

For example, when $K=1270$, the same play reaches its final region by 2,529 and has protected its boundary by 2,530. The shorter 1,737 test addresses existence with the extra budget described above. None of these tests gives an upper limit on $K$ itself.

## Proof outline and attribution

We follow [gabriellignelli's one-origin game](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) and the normal forms, deadline schedules and geometric bounds from [retiredrats](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367). Prior components include the coordinates of TheBeems, the scheduling work of thatoneguy006 and the [earlier split](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1281), [growth](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1373) and [542-guard](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1396) notes. The references embedded in the collector pin the precise earlier versions. Independent checks of earlier notes apply only to those versions.

At date $j$ write $h_i(j)$ for the maximum of the adjusted height in signed direction $i$. In Lean the height of a vertex is twice the signed axial coordinate minus a signed parity bit. The six heights are nondecreasing and each can advance by one per turn. A mover is a direction which advances on that turn. Its current run starts immediately after its last miss, or at zero if it never missed. A split is a turn with exactly three movers, two opposite. Define
$$
 H(j)=\sum_i h_i(j),\qquad q(j)=H(j)-3j,\qquad Q(j)=H(j)-2j.
$$
The opening and restart sections below concern normalized openings. The normalization and transfer lemmas are what make the final claims apply to arbitrary play.

## Stronger necessary conditions at the first sparse turn

Let $h_i(k)$ be the six heights and $q(k)=\sum_i h_i(k)-3k$. In a normalized opening, let $n$ be the first turn with fewer than three movers. The two movers are adjacent. Order them as $i,j$ by run start, older first, and let $d$ be the other neighbor of $i$. Put
$$
 X=n+q(n),\qquad
 P=3h_i(n)+h_{-i}(n)+h_{-j}(n)+n-h_d(n)+3q(n).
$$
The conclusions of `Front.package87O` are $X\ge320$, $q(n)\ge38$ and $P\ge833$. The parameter of `FirstBill60` is 830 because its definition adds three. These are necessary conditions for a strategy, leaving the infinite problem open.

Use the first split $t$ and the critical split $t\le v<r\le n$ from the earlier crossing argument, with $r$ the start of the younger run. Around the critical split let $A,B,G,D,E,C$ be the heights of $a,b,-c,-a,-b,c$. Thus $a=\pm d$, $A(v)+D(v)=v+q(v)$, and the other four heights sum to $2v$. Write $S=q(t)$, $s=q(v)$, $f=v-B(v)$ and $\delta=q(n)-s$.

The initial projections use the surplus $S\ge38$ and one extra inequality before the first split. While the middle direction runs from $u$ to $k$, either $A(k)+G(k)\le k+B(k)$ or $A(k)+G(k)\le k+u+q(k)-q(u)$, in the local coordinates of that first split. A consecutive triple gives the first bound by the parity charge. Without such a triple, every simultaneous advance of the two ends adds surplus. This is the induction in Lag81O. The price lemmas then use linear arithmetic on the possible orientations and run orders.

### One sparse run survives the crossing

Here $i=b$, $j=-c$. Set $F=D(v)+B(v)-G(v)$. Follow both neighbors of $b$ from $v$ to the first exact triple $a,b,-c$ at $z$, allowing restarts before $r$. Up to that triple we have
$$
 A(z)-A(v)+G(z)-G(v)\le z-v+q(z)-s.
$$
Together with the endpoint charges this gives $\delta\ge s+E(v)-f-2$ in Delay82O. For the branch with $b$ running since before $t$, the initial projections give $s+E(v)-f\ge37$. Now the triple must exist, since otherwise the waiting inequality and the final pair charge contradict the positive deficit. The strict span inequality at $n$ forces the number of misses of $-c$ since $v$ to exceed $h_c(n)-h_c(v)$. Keeping this loss in the pair charge gives the bound in Advance83O
$$
 X\ge r+2s+F+2\delta+E(v)-f.
$$
If $a$ also ran continuously up to $z$, the projection onto the $c$ axis forces $C(z)-C(v)\ge s+E(v)-f$, so $r\ge v+s+E(v)-f+1$. If $a$ restarted, charging both ends at $z$ gives $\delta\ge F-1$. This disjunction is Advance86O.

Write $K=E(t)+C(t)+t-A(t)$ and $V=2S+K-2f-1$. We have $v\ge V$, $r\ge V+2$ and $F\ge S+K-2f$. The two cases give respectively $X\ge2V+4S+4E(t)-4f-2\ge334$ and $X\ge4V-S+E(t)-f+3\ge340$ by Swing86O.

### Both sparse runs restart

Take the first turn $z$ at or after $r$ with at most three movers. The third mover $x$ exists by the earlier front charge. Put $Z=v+s$, $R=r-v+\delta$ and
$$
 T_y=Z+h_y(v)-h_{\rm left(y)}(v)-h_{\rm right(y)}(v)-3.
$$
We have $z-v\le R$ and $X\ge2Z+2+z-v$. For any choice of two paid directions $u,w$ from the triple $i,j,x$, let $y$ be the remaining one. Write $\ell_u,\ell_w$ for their run starts at $z$ and $\Delta h=h(z)-h(v)$. Charge85O gives
$$
 T_y+\Delta h_y\le\Delta h_{\rm left(y)}+\Delta h_{\rm right(y)}
                      +v+1+r-\ell_u-\ell_w.
$$
If $x$ survived from $v$, applying this with $y=x$ gives $T_x\le z-v$. If all three restarted and $x\ne\pm d$, the $d$ axis is free, so all three directions can be charged at once. This gives $H(z)+\ell_i+\ell_j+\ell_x\le5z$, with $H$ summed over all six directions. In the remaining case $x=\pm d$, add the inequalities with $y=i,j$. Their mutual neighbor terms cancel and $T_i+T_j=Z-6$. The possible loss $r-\ell_x$ is at most $\Delta h_x$. Adding the charge for $y=x$ gives $Z-6+T_x\le4(z-v)$.

When $b$ was already running at $t$, Bank85O and the earlier projections give $Z\ge132$, $2Z+2+T_x\ge320$ for $x$ active at $v$, and $9Z+2+T_x\ge1280$ on the $d$ axis. The three cases above yield $X\ge320$ in Late85O. Terms87O and Cut87O also give $T_x\ge54$ on active directions and $T_x\ge92$ on the $d$ axis, whence $R\ge54$. Retaining $3R$ in the weighted charge gives $P\ge882$ in LatePass87O.

For the cases where the run of $b$ at $v$ began at or after $t$, the age bound $v\ge2s+\ell_b(v)$ supplies the missing time. YoungPrices71O and YoungPrices81O give the orientation bounds used in Package86O and Common87O. The latter also handles the weighted charge when one sparse run survives. The lower bound $833$ covers all cases.

## Carrying the cost of the first pair forward

This part builds on the [849-guard note, desk 22633](https://github.com/jamesl34j/left-to-solve-biology/blob/9e0b24fece8e56cdbac0b8de871249bb5342dd1f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-25.md) and its [766-guard predecessor, desk 21937](https://github.com/jamesl34j/left-to-solve-biology/blob/be9b41f81f13e2a0430eeae38a20a0d31bc5e015/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-21.md). Those proofs supply the split and run accounting, switching estimate and terminal receipt, with the model from [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) and normalization from [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367).

Put $Q(k)=H(k)-2k$. At the first pair $n$ write $R=Q(n)$ and $q=q(n)=R-n$. Retain the restart dates $p\le r$ of the older direction $i$ and the younger direction $j$. Write $d$ for the other neighbor of $i$, $f=n-h_i(n)$, $I=h_{-i}(n)$ and $A=2n-h_j(n)-h_d(n)$. Then
$$
 p+r+2q+1\le R,\qquad f\le p .
$$
Senior87 keeps additional inequalities in these variables. They depend on which directions were moving at the critical split $v_0$ before $r$.

* Write $x,y,-x$ for its movers, $w$ for the other neighbor of $x$, and $t$ for the first split. Since the two widths transverse to $x$ sum to $2v_0$, monotonicity and unit speed give
  $$
  h_{-y}(t)+h_w(t)+t-h_x(t)
    \le v_0-h_y(v_0)+2n-h_x(n)-h_{-w}(n).
  $$
  This is crossing87. It transfers the first-split inequalities to the missing advances of three consecutive directions. When $i=y$ has continued since $t$, delay82O and tilt82O give $q\ge73$. If $i=y$ restarted after $v_0$, then $h_y(v_0)+1\le p-f$.
* Suppose $i=y$ has run since $v_0$ and $t\le p$. Put $q_0=q(v_0)$. By allSpan71O, $170\le 3q_0+p-f+h_{-y}(v_0)$. By delay82O, $2q_0+h_{-y}(v_0)-f-2\le q$. Thus $168\le p+q_0+q$. Since $r\ge v_0+1\ge p+2q_0+1$, the run bound gives $R\ge338$.
* When $i=w,j=-y$, the corner inequality and joint_heights39 imply $h_w(v_0)+h_{-w}(v_0)\ge2q(v_0)-2\ge74$. Since $h_w(p)=p-f$, this gives $74+f\le p+I$.
  Take the first date $z\ge r$ with at most three movers. Write $k=p-1\ge v_0$. The earlier intervals give $z-r\le q-q(k)$. Applying third71O from $k$ gives a third mover $a$ at $z$ with twice its front size at least $k+q(k)+2$. In particular $z<n$. By side87,
  $$
    k+q(k)+h_a(k)\le h_{\mathrm{left}(a)}(z+1)+h_{\mathrm{right}(a)}(z+1)+1 .
  $$
  The heights of $w,-y$ at $z+1$ are fixed by their runs. The other heights there are bounded by their values at $n$. For instance if $a=y$, use $h_y(k)\ge76$, $h_x(z+1)\le z+1$ and $h_{-w}(z+1)\le I$. Then $p+149\le r+q+I$ and hence $150+2p+q\le R+I$. The other three choices give the remaining alternatives in passage87.

## Why a later restart is expensive

For each direction $a$ write
$$
 \tau_a(k)=Q(k)+h_a(k)-h_{\mathrm{left}(a)}(k)-h_{\mathrm{right}(a)}(k).
$$
At $n$, write $f_a=n-h_a(n)$ and let $A_a$ be the sum of the deficits of its two neighbors. Then $\tau_a(n)=q+A_a-f_a$. The corner inequalities for those neighbors and the nonnegativity of $h_{-a}(n)$ give $f_a\le q+2A_a+2$. Thus $2\tau_a(n)+\operatorname{lastIdle}_a(n)\ge q-2$. Since $R\ge320$ and $q\ge38$, tariff86 implies for $T=1267$
$$
 T\le 4R+2\tau_a(n)+\operatorname{lastIdle}_a(n).
$$

Suppose $y$ is the first subsequent pair containing a mover whose run began after $n$. Let $p'$ begin that run and put $\delta=y-p'$. All turns from $p'$ to $y-1$ have at least three advances, so $\delta\le Q(y)-R$. If both runs began after $n$, the two run lengths give $Q(y)\ge2R+1$, already sufficient. Otherwise the other mover $a$ runs continuously from $n$. At least one of its neighbors was absent at $n$ and could advance at most $Q(y)-R$ times before $y$. Thus $\tau_a(n)\le\tau_a(y)\le\delta+1$. The run bound also gives $\operatorname{lastIdle}_a(n)\le y-Q(y)+\delta-1$. Substitution gives
$$
 T\le y+2Q(y)+R+1 .
$$
Price86 extends this estimate to any pair with such a restart while there are still at least two advances per turn.

Let $m$ be the first date with one mover, $u$ the start of its run and $v$ the first pair in that run. Put $S=Q(v)$ and $L=S-(v-u)$. If $2S+u<T$, Support86 shows that the partner in this pair has been moving since $n$. Indeed, if its restart $p'$ were later, take the first pair $y$ at or after $p'$. For $y>u$ the dense intervals and the run bound force $S\ge2R+1$. For $y\le u$, combine Price86 with $Q(y)\le L$, $y-p'\le Q(y)-R$ and $p'+1\le2v-S-u$. Either case contradicts the assumed inequality.

The surviving partner is adjacent to the eventual sole mover. Late87 distinguishes which of its two neighbors moved at $n$ and which of the two runs was older. It applies the opening payment, Senior87 or the younger-run bounds, late_constraints39 at $v$ and, when needed, switching70. The resulting linear inequalities imply $2S+u\ge1267$. Finally run_end39 gives $H(m)-m\ge1268$ and receipt54 adds two. Normalization transfers the resulting **1,270** exterior sites and hence **1,270 turns** to arbitrary strategies. These lower bounds leave the containment question open.

## The dates of the first split and the first sparse turn

We also need the dependence of the first sparse turn $n$ on the first split $t$. The key conclusion of `Front.charge88V` is
$$
 Q(n)\ge t+226.
$$
Write $\ell\le r$ for the two run starts at $n$, and $v$ for the critical split with middle direction $y$. We have $X=Q(n)\ge\ell+r+2q(n)+1$ and $q(n)\ge q(v)\ge q(t)\ge38$.

1. If the run of $y$ at $v$ began at or after $t$, the age bound gives $v\ge t+2q(v)$, and $\ell\ge t$. Thus $X\ge2t+154$, which together with $X\ge320$ suffices.
2. If that run began earlier and $\ell>v$, the crossing estimates give $v+q(v)\ge132$. By `wait87O`, $r-v+q(n)-q(v)\ge54$. Since $\ell\ge v+1$, we get $X\ge2(v+q(v))+56\ge t+226$.
3. Otherwise $y$ runs continuously from before $t$ through $n$. Use the orientation $x,y,w$ at $v$, and put $f=v-h_y(v)$, $L=q(v)+h_{-y}(v)-f$ and $F=h_{-x}(v)+h_y(v)-h_{-w}(v)$. The initial projections give $L\ge37$ and $F\ge57$. Delay82O gives $q(n)\ge q(v)+L-2$. Advance83O gives $X\ge r+2q(n)+F+L-q(v)$. By Advance86O either $r\ge v+L+1$ or $q(n)\ge q(v)+F-1$. The first alternative gives $X-t\ge q(v)+4L+F-3\ge240$. The second gives $X-t\ge q(v)+3F+L-1\ge245$.

## From height to burned area

Write $U(j)$ for `freed`, the sum over $i<j$ of $i+1$ minus the number of distinct guards adjacent to $C_i$ after the next protection. This counts unused capacity at each exposure, including protections made far in advance. Define $V(j)=|C_j|-U(j)$. For a fixed target date the normalization in `transfer50` gives one comparison play $z$ up to that date. Its six ordinary coordinate maxima have sum no larger than that of the original play. Applying `earn50` twice and `joint50` once gives
$$
 V(j+2)-V(j)\ \ge\ Q_z(j+1)+2.
$$

The first sparse turn costs at least 320 and also at least $t+226$. Hence a late first split compensates for earlier slow growth. Set $d$ equal to $t+226-320$ clipped to $[0,20]$, using 20 if no split occurs. The **same** $d$ works throughout both of the following windows by `rates86`.
$$
\begin{aligned}
 Q_z(j)&\ge \min(2j-58,j+38,320)-d &&(17\le j\le948),\\
 Q_z(j)&\ge 320+d &&(322\le j\le928).
\end{aligned}
$$
For the first line use `timing56` before the split and the surplus of 38 after it while at least three directions are moving. At a first sparse turn $Q_z\ge320+d$ if the split was delayed. Two advances per turn preserve this excess. If only one direction advances, the preceding guard argument gives $H_z(j)-j\ge1268$ at that point, sufficient until the end of the relevant window. With the full discount of 20 the baseline bound $\min(j+18,320)$ suffices in the first line.

Starting from $V(76)\ge2133$ by `curve50`, `gain86` sums over the indicated odd middle dates. The last column gives the total contribution to $V$ at $d=0$, including two per pair.

| Middle dates | Pairs | Initial lower bound for $Q_z$ | Increase per pair | Contribution |
|---|---:|---:|---:|---:|
| 77–95 | 10 | $96-d$ | 4 | 1,160 |
| 97–281 | 93 | $135-d$ | 2 | 21,297 |
| 283–301 | 10 | $320-d$ | 0 | 3,220 |
| 303–321 | 10 | $320$ | 0 | 3,220 |
| 323–547 | 113 | $320+d$ | 0 | 36,386 |

The two coefficients of $d$ cancel, giving $V(548)\ge67416$. The baseline is now 320 through 948. At 948 the height is at least $948+1268$. The quota argument preserves $H_z(j)\ge j+1268$ through 1,269. Summing the resulting linear bounds gives
$$
\begin{aligned}
 V(548+2k)&\ge67416+322k &&(0\le k\le200),\\
 V(948+2k)&\ge131816+k(322-k) &&(0\le k\le161).
\end{aligned}
$$

At an odd date use the preceding even bound, including its $U$, and add one for strict growth. `Align.calendar88` proves the formula in the play model and `Bridge.scheduleCalendar88` transfers the numerical lower bound to the original legal schedules.

| Completed spreads | Sites burned, at least |
|---:|---:|
| 548 | 67,416 |
| 848 | 115,716 |
| 948 | 131,816 |
| 1,000 | 139,512 |
| 1,040 | 144,512 |
| 1,208 | 156,776 |
| 1,268 | 157,736 |
| 1,269 | 157,737 |
| 1,270 | 157,737 |

The last two entries coincide because the proof leaves open whether spread can stop on the next transition. The count is a lower bound at each date. No schedule attaining it is claimed.

## Why the bounding strips have to be wide

The six ordinary signed maxima have sum $M$. By `mass_width80` we have $M+3\le W$. In the comparison play, $H_z\le2M_z+3$ while $H_z(1269)\ge2537$. Thus $M_z\ge1267$. Transferring the ordinary maxima to the original play gives $W\ge1270$ at that date. Occupied rows persist. This proves the width cutoff without assuming that play eventually stops.

## Single-contact sites

Following the argument by retiredrats in desk 22903 and the reduction in #23112–14 by thatoneguy006, the proof of **hexContactFamilies** supplies the geometric hypothesis for the counting lemma in #23113.

For a brick-wall point $(i,j)$, let $e=(i+j)\bmod 2$. Use the three coordinates $(i-j+e,-i-j+e,2j)$. Each step at a vertex of even parity adds two to exactly one coordinate. At odd parity it subtracts two. For each of the six ordered coordinate differences, take all edges increasing the difference from a maximizing point of the finite region. Every such edge ends outside. Its endpoint has just one neighbor of smaller score, so only the maximizer can be a contact with the region.

If two scores share an exit, they have the same maximizing point there. Each other step from this point preserves at least one of the two scores. A neighbor still inside therefore has an increasing exit of its own for that score. These are exactly the witnesses required by the abstract lemma.

CountContacts80 combines these families with thatoneguy006's singleContactHall from #23113. Single80 translates through Bridge.brick and Bridge.neighbour, identifies single contacts via Contacts45.contacts, and proves the connectedness condition by propagating membership in a proposed closed subset backwards to the origin. Hence **Geom.single80** gives at least $\min(6,|A|)$ single-contact exterior sites for every burned region $A$.

## Two extra segment labels from the first four turns

Let $A$ be the region burned at date $m$. If the rim is not fully protected after $t$ placements and $4\le t\le m$, **Geom.live_labels82** gives at least $t+5$ occupied row segments in the three zigzag families combined. This improves the $t+3$ estimate in Trails and Inside43. It uses the actual protection deadlines through turn four and applies even to a play that never stops.

For each axis $d$, a segment label is the pair consisting of $d$ and the exterior site immediately below a maximal occupied interval along a row. A step changes one axial coordinate by one and holds the corresponding along-row coordinate fixed. In the other two families it moves the along-row coordinate by one and keeps the row number fixed.

Choose a shortest path in the induced subgraph on $A$ from the origin to a vertex first reached at date $t$. At date $j$, write $v$ for its current vertex. Say a segment on row $r$ is available if it contains a vertex $x$ reached at date $i$ satisfying
$$
 i+|\operatorname{along}_d(x)-\operatorname{along}_d(v)|\le j+\max(0,|r-\operatorname{coord}_d(v)|-1).
$$
Availability persists along the path. Moving one row closer can reduce the allowance by one only on a step that leaves the along-row coordinate fixed. Just before entering a row, the allowance is zero. The destination segment cannot already be available, since walking along that segment from the witness $x$ would reach the destination a turn early. Thus the three initial labels grow by one per step.

One family may also hold labels in reserve. With remaining allowance $k$, these satisfy the displayed test with right side $j+k$ instead. On a step changing that family's row number while $k>0$, decrease $k$ by one and keep all labels, without adding another. On all other steps add the usual new label. Thus $j+5+k$ distinct labels suffice at any stage, even if the path ends before the allowance runs out.

### The four-turn calculation

In the one-origin coordinates $(i,j,e)\in\mathbb Z^2\times\{0,1\}$, corresponding to brick-wall point $(i-j,i+j+e)$, use signed coordinates $(-i,-j,i+j+e)$. In a word of axis names, alternate positive and negative steps, beginning positive. The path starts $AB$ with distinct axes. Write $C$ for the third. Its four possible initial words are $ABAB$, $ABAC$, $ABCB$, and $ABCA$. The last reaches the same site as $CB$. There are seven ordinary labels after these four steps.

The calculation uses the 25 sites listed in Arc82.table. For a listed site $x$ and a chosen date $i$, the burn indicator at any predecessor on date $i-1$ is at most the sum of the burn and protection indicators at $x$ on date $i$. For a list of distinct sites with their dates at most $n$, the protection indicators at the listed dates sum to at most $n$. This allows protections made before first exposure. Answers82 applies the four budgets $1,2,3,4$ and the selected edges to derive six disjunctions about which sites have burned.

Prices82 checks the coordinates for every orientation. Outcome82 combines the disjunctions with these checks. In each case it finds two extra available labels, or one available label and two in reserve with $k=1$, or four in reserve with $k=2$. All extra rows avoid the four-step path. The last possibility occurs on the straight $ABAB$ branch. For example, if the sites $C,AC,CBC,ACAC$ burn by their respective word lengths, their rows in family $C$ are $1,-1,2,-2$. Their reserve inequalities hold with allowances $1,1,2,2$ respectively. Counting all four with $k=2$ yields the required net gain of two.

Route82 classifies the four prefixes. ExtraLive82 then uses Reserve82.retain inductively on every remaining step. The earlier two-turn lemma Geom.live_labels80 gives $t+4$ for $2\le t\le m$ and introduces the simpler reservation argument.

## Combining width, segments and the deadline test

Let $K$ be the actual rim size of a final region $A$. The number of single-contact sites is $n_1$. Count each row segment at its two ends and each occupied row at its two extreme ends. A rim site has at most three contacts. Only the two families through a given edge can use that edge as an end. Across the three families a site can be an extreme end in at most two. With a single contact the combined contribution is at most four, and in every other case it is at most six. Thus `cost80` gives
$$
 S+W+n_1\le 3K.
$$
The width cutoff guarantees at least six burned sites, so $n_1\ge6$. If the boundary is still incomplete after $K-1$ placements, `live_labels82` gives $S\ge K+4$ in the final region. It must be incomplete then, since earlier containment would freeze the same region with too few guards. A new burn on date $S-4$ would require at least $S+1$ segments by the fresh-vertex argument. Consequently the region has been reached by $S-5$ and all rim sites are protected by $S-4$. The inequality above gives $S-5\le3K-1281$.

The reverse direction of `region_exact84` uses the deadline queue from #1367. All deadlines at or beyond $K$ are automatic. The resulting play follows the internal balls through one step after the radius test. Once the ball fills $A$, the next ball is still $A$, giving containment. This proves the equivalence for any finite proposed region. The existential quantifier over all regions is unbounded.

For the test at a fixed budget $K\ge1270$, let $t=3K-1281$. Any strategy reaching a proposed region with at most $K$ rim sites at $t$ can be rescheduled to protect all of them by $t$. Indeed the obligations due by each earlier date already fit. Place the remaining sites, even those first due at $t+1$, into the unused slots. The deadline order leaves all earlier burned sets unchanged. This is `finish80`. It gives the converse of `prefix1270` with no assumption of prior success.

### A shorter existence test

Write $P$ for the number of rim sites adjacent to at least two burned sites. These sites fit in all three occupied strips. The filled-area bound gives $6(|A|+P)\le W^2$. The local count gives $S+W\le2K+P$ by `insideCost80`. For $K\ge6$ and $W\le K$ we have $W^2-6W\le K^2-6K$. Combining gives the area constraint $6(|A|+S)\le K^2+6K$.

For a play ending at $A$ with boundary **at most** $K$, suppose there is no win by $t=K+r$. The rescheduling proof forces the rim of $C_t$ to exceed $t$. Every one of its sites belongs to $A\setminus C_t$ or to the rim of $A$, so $|A|\ge |C_t|+r+1$. Also $S\ge t+4$ already by the two-turn argument. Combining these with [the earlier deadline test](https://github.com/jamesl34j/left-to-solve-biology/blob/a605eba2206a80561b55a89ca62d1ab359042da1/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-26.md) based on [PythonProgrammer77, desk 22599](https://github.com/PythonProgrammer77/left-to-solve-biology/blob/59113e437109c391a157f8292e003f5a52cb1313/notes/hexagonal-grid-firefighter-one-per-turn/PythonProgrammer77-1.md), `short80` proves the following for $K$ in the range of possible wins and $r\ge3$.
$$
 K^2 < 6|C_K|+3r^2+27r+12
 \quad\Longrightarrow\quad \text{some win by } K+r.
$$
For $K=1270$ and $r=467$ the right side of the numerical inequality exceeds the left by 410. This is a conditional reduction only. In particular, there is no claim here that a search through 1,737 turns has been performed.

## Review scope

All 568 modules compiled locally with Lean 4.33.1, warnings treated as errors and both implicit-argument options disabled. Each of the 95 new modules also passed a separate kernel replay. All reported axiom dependencies were among `propext`, `Classical.choice` and `Quot.sound`. These are author-side checks. The project board's contact-family subgoal is covered by `hexContactFamilies`, also recorded in desk 23947. That is part of this work. Independent review of the new modules is requested. The main open board item, unbounded growth for every strategy, would require an argument without a finite upper limit on the dates or on the boundary size.


## Rebuild from the pinned sources

Save this Python block as `collect.py`. In a directory with `jamesl34j-27.md`, run the following to check the source digest and write the Lean files in dependency order. This downloads only the named public notes. No external script is fetched.

    python3 -I collect.py jamesl34j-27.md extracted

To also compile, use Lean 4.33.1 with the matching Mathlib and its dependencies on `LEAN_PATH`. Choose a new output directory each time. To check only the contact lemma, use `--build Family80` in place of `--build all`.

    python3 -I collect.py jamesl34j-27.md checked --build all

The script checks all 568 module sources including 473 from the earlier notes. The 95 remaining modules follow the script. It normalizes line endings and outer whitespace before hashing. Each Lean file has its own section. The guard and volume estimates use the game model and the checked finite bounds in these dependencies. No open conjecture is assumed.

<details>
<summary>Source collector and build script</summary>

```python
"""Extract checked source blocks and optionally rebuild a selected theorem."""
import argparse, hashlib, os, re, subprocess, urllib.request
from pathlib import Path

# Every line has a pinned URL followed by module names in source order.
# A dash skips a Lean block of the source document.
refs = """https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/dd5d52465be79d3669e3a7fb42e9aca590de0837/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-2.md SplitProof
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/0236516837293b176572cef9cfd8f6a09579eb67/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-3.md GrowthProof
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/98124a483f80decc51e5df17cebb875f2f58c8cf/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-4.md Shadow Optimal
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/6ab1bf4344a6ed02cea091737e3f75afeb2db6e5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-6.md Delay Gain Costs Close91 Overlap39 Strong39 Sole39 Near39 Far39 FarPlus39 Large39 Seed39 NearPlus39 FinalBounds39 - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/2e53782d0749e1aa1f2923ad51109d4da9f46ee1/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-7.md Separator39 Cap39 Tight39 Two39 Twin39 Rate39 Net39 Flow39 Wire39 Encode39 Trim39 Hull39 RiseCost39 Flat39
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/4faa77a15227f71b03d5ee05c51f067a25124b19/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-8.md Joint39 Middle39 Rotation40 Ledger40 Boost40 Coupled135 Pressure40 Hold40 Continuity40 Gather40 Charge40 Reserve40 Fixed40 Quota40 Results40 - Scope40
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/fe51329312c9eb3ff2f485c61c8252c35b1a15da/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-9.md Gate39 - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/c39344777c7f1f1787d93b00069cad3852d443a0/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-10.md - - - - - - - - - - Inside43 Checkpoint43 -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/8bf71d22e5f1303c40c765324d3274874a3d8b27/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-13.md Example49 Range49 Open49 Pressure49 Strong49 Date49 Count49 Begin49 Continue49 Double49 Uniform49 -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md Station50 Flank50 Recover52 Critical50 Quiet52 Prices52 Calendar52 Span52 Reentry54 Lift54 Late54 Receipt54 Enclosure50 Fitted50 Carry50 Reach50 Curve50 Volume50 Bank54 Surplus54 Timing55 Timing56 Raise56 Tally56
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/016bbad56904ff2c1e97f2c00a7a268fa7daf28f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-19.md Middle60 Prices60 Reserve60 Calendar60 Bills60 Restart60 First60 Missing60 Seniority61 Slope61 Price61 Support61 Tariff61 Late61 Receipt61
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/be9b41f81f13e2a0430eeae38a20a0d31bc5e015/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-21.md Endpoint61 Debit61 Spread61 Prices61 Reserve61 Calendar61 Rigid62 Price62 - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/9e0b24fece8e56cdbac0b8de871249bb5342dd1f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-25.md Charge70O Window70O Cases70O Prices70O Return70O Pair70O Package70O Switching70 Support70 Late70 Bank70 Ramp70 Pairs70 Volume70
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/a605eba2206a80561b55a89ca62d1ab359042da1/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-26.md Timed70 Face70 Shorter70
https://raw.githubusercontent.com/retiredrats/left-to-solve-biology/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md Advance Allowance Alternatives Area Blocks Bound BoundaryTest Brick Budget Burst Busy Calendar Certificate CheckedBits CombinedCost Coupled Deadlines Debit Deferred Economy Envelope Equivalence ExactSchedule Exchange Explore External Fare Feasible FiniteMoves Forecast Glyph Grid Guard Horizon InnerArea - JointCost Ledger Legalize Levels Lists Middle Minimum NormalPrefix OneTurn Ordering Oriented OuterArea Packed Patch PeakArea PrefixCut Pressure Profile Queue Readout Reserves Roll Schedules Screen Settled Sharp SiteBounds Slack Spacing Surplus Transfer TwoSides Validation Waves Window Part000 Part001 Part002 Part003 Part004 Part005 Part006 Part007 Part008 Part009 Part010 Part011 Part012 Part013 Part014 Part015 Part016 Part017 Part018 Part019 Part020 Part021 Part022 Part023 Part024 Part025 Part026 Part027 Part028 Part029 Part030 Part031 Part032 Part033 Part034 Part035 Part036 Part037 Part038 Part039 Part040 Part041 Part042 Part043 Part044 Part045 Part046 Part047 Part048 Part049 Part050 Part051 Part052 Part053 Part054 Part055 Part056 Part057 Part058 Part059 Part060 Part061 Part062 Part063 Part064 Part065 Part066 Part067 Part068 Part069 Part070 Part071 Part072 Part073 Part074 Part075 Part076 Part077 Part078 Part079 Part080 Part081 Part082 Part083 Part084 Part085 Part086 Part087 Part088 Part089 Part090 Part091 Part092 Part093 Part094 Part095 Part096 Part097 Part098 Part099 Part100 Part101 Part102 Part103 Part104 Part105 Part106 Part107 Part108 Part109 Part110 Part111 Part112 Accrue Aligned Driven Early External500 LastWall Levels18 Longer Projection Rise00_00 Rise01_00 Rise02_00 Rise02_01 Rise02_02 Rise03_00 Rise04_00 Rise04_01 Rise04_02 Rise05_00 Rise05_01 Rise05_02 Rise05_03 Rise05_04 Rise05_05 Rise05_06 Rise05_07 Rise05_08 Rise05_09 Rise05_10 Rise05_11 Rise05_12 Rise05_13 Rise05_14 Rise05_15 Rise05_16 Rise05_17 Rise05_18 Rise05_19 Rise05_20 Rise05_21 Rise05_22 Rise05_23 Rise05_24 Rise05_25 Rise05_26 Rise06_00 Rise06_01 Rise06_02 Rise06_03 Rise06_04 Rise06_05 Rise06_06 Rise06_07 Rise06_08 Rise06_09 Rise06_10 Rise06_11 Rise06_12 Rise06_13 Rise06_14 Rise06_15 Rise06_16 Rise06_17 Rise06_18 Rise07_00 Rise07_01 Rise07_02 Rise07_03 Rise07_04 Rise08_00 Rise08_01 Rise08_02 Rise08_03 Rise08_04 Rise08_05 Rise08_06 Rise08_07 Rise08_08 Rise09_00 Rise10_00 Rise11_00 Rise12_00 Rise13_00 Rise14_00 Rise14_01 Rise14_02 Rise14_03 Rise14_04 Rise14_05 Rise14_06 Rise14_07 Rise14_08 Rise14_09 Rise14_10 Rise14_11 Rise14_12 Rise14_13 Rise14_14 Rise14_15 Rise14_16 Rise15_00 Rise16_00 Rise17_00 Rise18_00 Rise19_00 Rise20_00 Rise20_01 Rise20_02 Rise21_00 Rise22_00 Rise23_00 Rise23_01 Rise23_02 Rise23_03 Rise23_04 Rise23_05 Rise23_06 Rise23_07 Rise23_08 Rise24_00 Rise25_00 Rise26_00 Rise27_00 Rise28_00 Rise29_00 Rise30_00 Rise30_01 Rise30_02 Rise31_00 Rise32_00 Rise33_00 Rise34_00 Rise34_01 Rise34_02 Rise34_03 Rise34_04 Rise34_05 Rise34_06 Rise34_07 Rise34_08 Rise35_00 Rise36_00 Rise37_00 Rise38_00 Rise39_00 Rise40_00 Rise41_00 Rise42_00 RiseCheck RiseChecked Spin Ultimate Capacity Cases Chains - - Edges - - Linear Lines - Perimeter Rebate Receipts Rows - - Trails
https://raw.githubusercontent.com/PythonProgrammer77/left-to-solve-biology/59113e437109c391a157f8292e003f5a52cb1313/notes/hexagonal-grid-firefighter-one-per-turn/PythonProgrammer77-1.md Screening
local Terminal72O Lag72O Switch72O Restart72O Surplus72O YoungPrices71O LatePrices71O Triple71O Axis71O Double71O Delay71O Motion71O Restart71O LatePass71O FlowPrices71O Young71O Common71O Package71O Lag81O TiltPrices82O Angle87 Lag80O FlowPrices80O Cross87 Delay82O Senior87 Tariff86 Price86 Support86 Late87 Bank87 Angle82O LatePrices81O YoungPrices81O Pair81O LatePass81O FlowPrices81O Young81O Common81O Package81O Third84O Charge85O Wait87O Cut87O Terms87O Advance83O Advance86O Swing86O Prices84O Restart84O LatePass84O Lines83O Common84O Package84O Bank85O Late85O Package86O LatePass87O Common87O Package87O Final87 Review88 Rates80 SumRate80 Flex86 Gain86 ExtraLabel80 Corner80 Path80 ExtraLive80 Arms44 Contacts45 Family80 CountContacts80 Single80 Charge80 Extent80 Clock80 Crowd80 Reserve82 Bundle82 Arc82 Route82 Answers82 Prices82 Outcome82 ExtraLive82 StrongClock82 LastWave80 Finite84 Segments84 Test80 Transfer82 Result1270 Calendar88"""
roots = "Calendar88".split()
expected = "823e058169a501185bf49b1f2eaade6b379e6abc5f81d7f0f095b0cbbcd03b26"

def blocks(text):
    pattern = r"^(?:\x60{3,4}|~{3,4})lean[^\n]*\n(.*?)^(?:\x60{3,4}|~{3,4})[ \t]*$"
    return [m[1].strip()+"\n" for m in re.finditer(pattern, text.replace("\r",""), re.M|re.S)]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("note", type=Path)
    parser.add_argument("out", type=Path, help="New directory")
    parser.add_argument("--build", metavar="TARGET", help="Module name or all")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--cache", type=Path, help="Optional local copies of the pinned notes, named by commit SHA with .md extension")
    args = parser.parse_args()
    module = {}
    for line in refs.splitlines():
        url, *names = line.split()
        if url == "local":
            text = args.note.read_text(encoding="utf-8-sig")
        else:
            if args.cache:
                text = (args.cache/(url.split("/")[5]+".md")).read_text(encoding="utf-8-sig")
            else:
                with urllib.request.urlopen(url, timeout=60) as response:
                    text = response.read().decode("utf-8-sig")
        parts = blocks(text)
        if len(parts) != len(names):
            raise ValueError("Wrong block count in "+url)
        for n, body in zip(names, parts):
            if n == "-":
                continue
            if n in module or not re.fullmatch(r"\w+",n):
                raise ValueError("Bad or repeated module "+n)
            module[n] = body
    digest = hashlib.sha256()
    for n in sorted(module):
        digest.update((n+"\0"+module[n]+"\0").encode())
    if digest.hexdigest() != expected:
        raise ValueError("Source checksum mismatch")
    order = {}
    def add(n):
        if n not in order:
            for dep in re.findall(r"^import\s+(\w+)",module[n],re.M):
                if dep not in {"Mathlib","Lean","Std","Init"}:
                    add(dep)
            order[n] = module[n]
    if args.build and args.build != "all":
        add(args.build)
    else:
        for n in roots:
            add(n)
        if len(order) != len(module):
            raise ValueError("Unused sources")
    args.out.mkdir(parents=True, exist_ok=False)
    for n, src in order.items():
        (args.out/(n+".lean")).write_bytes(src.encode())
    (args.out/"order.txt").write_text("\n".join(order)+"\n",encoding="utf-8")
    print("Checked",len(module),"sources. Extracted",len(order),"files.",flush=True)
    if not args.build:
        return
    version = subprocess.check_output([args.lean,"--version"],text=True)
    if not re.search(r"\b4\.33\.1\b",version):
        raise ValueError("Expected Lean 4.33.1")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None,[str(args.out.resolve()),env.get("LEAN_PATH")]))
    for i,n in enumerate(order,1):
        print(f"[{i}/{len(order)}] {n}",flush=True)
        cmd = [args.lean,"-j1","-M8800","-DautoImplicit=false","-DrelaxedAutoImplicit=false",
               "-DwarningAsError=true","-o",n+".olean",n+".lean"]
        r = subprocess.run(cmd,cwd=args.out,env=env,stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,encoding="utf-8")
        print(r.stdout,end="",flush=True)
        r.check_returncode()
        for ax in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",r.stdout):
            other = {a.strip() for a in ax.split(",")} - {"propext","Quot.sound","Classical.choice"}
            if other:
                raise ValueError("Unexpected axioms "+str(other))
if __name__ == "__main__":
    main()
```

</details>

<details>
<summary>Lean listings</summary>

## Terminal72O.lean

```lean
import Prices61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}


/-- Preserve a full unit of the endpoint charge using the penultimate
turn. This applies both to alternating and consecutive triples. -/
theorem terminal72O (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (nt : n < t) (_ut : u ≤ t)
    (hb : H s t b + n = H s n b + t)
    (ha : H s t a + u = baseH s t a + t) :
    2*paid s t (opp a) + H s n c + H s n (opp b) + 1 ≤
      2*((n:ℤ)-H s n b) + ((t:ℤ)-u) := by
  have x := active_mass p.2.1
  have pa := lower_bill s t a
  have ec := height_mono s c nt.le
  have ee := height_mono s (opp b) nt.le
  have mc := bonus_upper s t c
  have me := bonus_upper s t (opp b)
  obtain ⟨_,bc,_,be,_,sg⟩ := sign_pattern p.1
  have z := (split_accounts p).2.2.2.2
  have cost :
      2*paid s t (opp a) + H s t c + H s t (opp b) + bonus a ≤
      2*((n:ℤ)-H s n b) + ((t:ℤ)-u) + (2*bonus a-1)*((t:ℤ)%2) := by omega
  by_cases par : (t:ℤ)%2 = bonus a
  · have e := penultimate61 p prior nt
    rcases e with e|e|e
    · have := split61 p par e
      rcases sg with h|h <;> rw [h] at x <;> norm_num at x <;> omega
    · rcases sg with h|h <;> rw [h] at cost <;> norm_num at cost <;> omega
    rcases sg with h|h <;> rw [h] at cost <;> norm_num at cost <;> omega
  rcases sg with h|h <;> rw [h] at cost <;> norm_num at cost <;> omega

/-- The alternating triple alone implies at least 38 surplus. -/
theorem alternate72O (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (nt : n < t) (ut : u ≤ t)
    (hb : H s t b + n = H s n b + t)
    (ha : H s t a + u = baseH s t a + t)
    (qt : surplusH s u + t ≤ surplusH s t + u)
    (reserve : 18 ≤ bonus_width s n b) (qn : 18 ≤ surplusH s n)
    (alt : high s n - 2*(n:ℤ) ≤ H s n b + H s n c + (surplusH s u - surplusH s n) - 1) :
    38 ≤ surplusH s t := by
  have h := terminal72O p prior nt ut hb ha
  have paid0 := bill_nonneg s t (opp a)
  unfold bonus_width span at reserve
  unfold surplusH at qt alt qn ⊢
  omega

#print axioms terminal72O
#print axioms alternate72O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lag72O.lean

```lean
import Prices61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem pairFront72O (s : Strategy) (n : ℕ) (a b : D) :
    ((front s n {a,b}).card:ℤ) ≤ ((front s n {a}).card:ℤ) + ((front s n {b}).card:ℤ) := by
  have sub : front s n {a,b} ⊆ front s n {a} ∪ front s n {b} := by
    intro w hit
    obtain ⟨l,x,m,p⟩ := mem_filter.mp hit
    simp only [mem_insert,mem_singleton] at m
    rcases m with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨l,_,mem_singleton.mpr h,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨l,_,mem_singleton.mpr h,p⟩)
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

/-- At a consecutive triple a,b,−c the one-direction capacities on the
two ends control how far the middle height may lag. -/
theorem lag72O (p : sides a b c) (aa : active s n a) (ab : active s n b)
    (ag : active s n (opp c)) (off : ¬splitAt s n)
    (size : (moves s n).card = 3) :
    H s (n+1) a + H s (n+1) (opp c) + M s (n+1) (opp b) ≤
      (n:ℤ)+1+H s (n+1) b+(1-2*bonus a)*((n:ℤ)%2) := by
  have side : sides (opp c) b (opp a) := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have oc : ¬active s n c := fun h => off ⟨size,c,h,ag⟩
  have oe : ¬active s n (opp b) := fun h => off ⟨size,b,ab,h⟩
  have od : ¬active s n (opp a) := fun h => off ⟨size,a,aa,h⟩
  have ne : a ≠ b ∧ opp c ≠ b ∧ c ≠ b := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have pay := paid_need (c:=c) s n {b} {a,opp c} (by simp [ne.2.2])
    (by simp [ne.2.1]) (by simp [ne.1,ne.2.1]) (by
      intro i hi
      have h : i=a ∨ i=opp a ∨ i=b ∨ i=opp b ∨ i=c ∨ i=opp c := by
        rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first
        | (simp; done)
        | exact (od hi).elim
        | exact (oc hi).elim
        | exact (oe hi).elim)
  unfold need at pay
  rw [side_mass s n p,sum_singleton,mass,sum_singleton] at pay
  have f := pairFront72O s n a (opp c)
  have j := open_side p aa ab oc
  have k := open_side side ag ab od
  have pos := bill_nonneg s n b
  have mb := active_mass ab
  have e := (sign_pattern p).1
  rw [e] at mb
  have ra := height_change s n a
  have rg := height_change s n (opp c)
  rw [stationary oe]
  unfold active at ab
  linarith only [ra,rg,ab,mb,f,j,k,pay,pos]

/-- If c replaces −c in that triple, charging both neighbors
instead forces a large value of c. -/
theorem turn72O (p : sides a b c) (aa : active s n a) (ab : active s n b)
    (ac : active s n c) (off : ¬splitAt s n)
    (size : (moves s n).card = 3) :
    2*H s (n+1) a + H s (n+1) (opp a) + H s (n+1) (opp b) + H s (n+1) (opp c) ≤
      2*((n:ℤ)+1)+H s (n+1) b+H s (n+1) c+2 := by
  have og : ¬active s n (opp c) := fun h => off ⟨size,c,ac,h⟩
  have oe : ¬active s n (opp b) := fun h => off ⟨size,b,ab,h⟩
  have od : ¬active s n (opp a) := fun h => off ⟨size,a,aa,h⟩
  have ne : a ≠ b ∧ a ≠ c ∧ opp a ≠ b ∧ opp a ≠ c ∧ b ≠ c := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have pay := paid_need (c:=a) s n {b,c} {a} (by simp [ne.1,ne.2.1])
    (by simp [ne.2.2.1,ne.2.2.2.1]) (by simp [ne.1,ne.2.1]) (by
      intro i hi
      have h : i=a ∨ i=opp a ∨ i=b ∨ i=opp b ∨ i=c ∨ i=opp c := by
        rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first
        | (simp; done)
        | exact (od hi).elim
        | exact (og hi).elim
        | exact (oe hi).elim)
  unfold need at pay
  rw [side_mass s n p,sum_pair ne.2.2.2.2,mass,sum_pair ne.2.2.2.2] at pay
  have f : ((front s n {a}).card:ℤ) + M s n a ≤
      M s (n+1) b + M s (n+1) c + bonus a := by
    have h := fresh_capacity aa
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have pos := bill_nonneg s n b
  have pos' := bill_nonneg s n c
  have j := bonus_upper s n a
  have ra := height_change s n a
  have m := bonus_upper s (n+1) (opp a)
  have e := bonus_upper s (n+1) (opp b)
  have g := bonus_upper s (n+1) (opp c)
  rw [stationary od] at m
  rw [stationary oe] at e
  rw [stationary og] at g
  have mb : 2*M s (n+1) b - bonus b ≤ H s (n+1) b := short_step _ _ _
  have mc : 2*M s (n+1) c - bonus c ≤ H s (n+1) c := short_step _ _ _
  obtain ⟨bb,bc,bd,be,bg,sg⟩ := sign_pattern p
  omega

#print axioms pairFront72O
#print axioms lag72O
#print axioms turn72O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch72O.lean

```lean
import Lag72O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}


theorem dense72O (initial : Reached s 0) (pre : ∀ k < n, ¬splitAt s k)
    (level : surplusH s n = 18) (ut : 17 ≤ u) (un : u < n) :
    (moves s u).card = 3 := by
  have qu := (q17 initial (fun k h => pre k (h.trans un)) ut).1
  have up := high_three_window s (u+1) n (by omega)
    (fun i _ h => before_split s i (fun k h' => pre k (h'.trans h)))
  have f := before_split s u (fun k h => pre k (h.trans un))
  have e := high_step s u
  unfold surplusH at qu level
  omega

theorem triple72O (h : sides a b c)
    (size : (moves s u).card = 3) (off : ¬splitAt s u)
    (miss : ¬active s u (opp a)) (ab : active s u b) :
    active s u a ∧ (active s u c ∨ active s u (opp c)) := by
  have oe : ¬active s u (opp b) := fun d => off ⟨size,b,ab,d⟩
  have ng : H s (u+1) c + H s (u+1) (opp c) ≤ H s u c + H s u (opp c) + 1 := by
    have f := height_change s u c
    have g := height_change s u (opp c)
    by_cases hc : active s u c
    · have hg : ¬active s u (opp c) := fun d => off ⟨size,c,hc,d⟩
      unfold active at hg
      omega
    unfold active at hc
    omega
  have eq := high_step s u
  rw [side_high s (u+1) h,side_high s u h] at eq
  have f := height_change s u a
  have g := height_change s u b
  unfold active at miss oe ⊢
  omega

theorem parity72O (d : D) (act : active s u d) :
    H s (u+1) d % 2 = ((u:ℤ)+1)%2 := by
  have e := move_parity act
  have h := height_change s u d
  unfold active at act
  omega

theorem couple72O (s : Strategy) (h : sides a b c) (pos : 1 ≤ n) :
    1 ≤ H s n (opp b) + H s n c := by
  have z := first_high s
  rw [side_high s 1 h] at z
  have ha := height_rate s 1 a
  have hb := height_rate s 1 b
  have hd := height_rate s 1 (opp a)
  have hg := height_rate s 1 (opp c)
  have mc := height_mono s c pos
  have me := height_mono s (opp b) pos
  omega

theorem maxHit72O (s : Strategy) (i : D) (un : u < n)
    (hit : H s n i = n) : active s u i := by
  have f := rate_from s i (show u+1 ≤ n by omega)
  have g := height_rate s u i
  unfold active;omega

/-- An equality at an odd date with three maximal directions
would violate the preceding even-date end charge. -/
theorem parityObstruction72O (initial : Reached s 0) (pre : ∀ k < n, ¬splitAt s k)
    (level : surplusH s n = 18) (late : 18 ≤ n) (h : sides a b c)
    (ha : H s n a = n) (hb : H s n b = n) (hg : H s n (opp c) = n)
    (sign : bonus a = 1) : False := by
  obtain ⟨k,hk,kn,odd⟩ : ∃ k : ℕ, 17 ≤ k ∧ k < n ∧ (k:ℤ)%2=1 := by
    exact ⟨17,le_rfl,late,by decide⟩
  have f := lag72O h (maxHit72O s a kn ha) (maxHit72O s b kn hb)
    (maxHit72O s (opp c) kn hg) (pre k kn) (dense72O initial pre level hk kn)
  have a' := rate_from s a (show k+1 ≤ n by omega)
  have g' := rate_from s (opp c) (show k+1 ≤ n by omega)
  have b' := height_rate s (k+1) b
  have e := nonneg s (k+1) (opp b)
  rw [sign,odd] at f
  omega

#print axioms dense72O
#print axioms triple72O
#print axioms parity72O
#print axioms couple72O
#print axioms maxHit72O
#print axioms parityObstruction72O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Restart72O.lean

```lean
import Switch72O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- In the surviving consecutive pattern, parity leaves only the
case in which all three advancing directions have maximal height. -/
theorem equality72O (N A B G D E C α g P M : ℤ)
    (a : A ≤ N) (b : B ≤ N) (h : G ≤ N) (s : α = 0 ∨ α = 1)
    (base : 0 ≤ g)
    (height : A+B+G+D+E+C = 3*N+18)
    (row : N+18 ≤ A+D+g+1)
    (width : A+D ≤ N+17) (reserve : N ≤ B+E)
    (early : 1 ≤ E+C)
    (cap : 2*P+C+E+g ≤ 2*(N-B)+18)
    (dorm : D ≤ 2*P+α) (rear : E ≤ 2*M+1-α)
    (pa : A%2=N%2) (pb : B%2=N%2) (pg : G%2=N%2)
    (lag : A+G+M ≤ N+B+1-α) :
    A=N ∧ B=N ∧ G=N ∧ α=1 := by
  have f : 0 ≤ N-B ∧ (N-B)%2=0 := by omega
  have u : 0 ≤ N-A ∧ (N-A)%2=0 := by omega
  have w : 0 ≤ N-G ∧ (N-G)%2=0 := by omega
  have low : (N-A)+(N-G)+g ≤ N-B+α := by omega
  have z : (N-A)+(N-G)=N-B := by omega
  rcases s with h0|h1
  · have even : D=2*P := by omega
    have f2 : N-B≤2 := by omega
    have pos : 2 ≤ E+C := by omega
    omega
  omega

/-- General obstruction just before the restart of the opposite
direction when the opening surplus has stayed at 18. -/
theorem beforeRestart72O (initial : Reached s 0) (h : sides a b c)
    (pre : ∀ k < n, ¬splitAt s k)
    (level : surplusH s n = 18) (late : 18 ≤ n)
    (before : ∃ k, n=k+1 ∧ ¬active s k (opp a) ∧ active s k b)
    (width : bonus_width s n b ≥ 18)
    {g P : ℤ} (base : 0 ≤ g)
    (row : high s n - 2*(n:ℤ) ≤ span s n a + g + 1)
    (cap : 2*P + H s n c + H s n (opp b) + g ≤ 2*((n:ℤ)-H s n b)+18)
    (pay : H s n (opp a) ≤ 2*P + bonus a) : False := by
  have sum : H s n a + H s n b + H s n (opp c) + H s n (opp a) +
      H s n (opp b) + H s n c = 3*(n:ℤ)+18 := by
    have z := side_high s n h
    unfold surplusH at level;omega
  have bound : (n:ℤ)+18 ≤ H s n a + H s n (opp a) + g + 1 := by
    unfold span at row
    unfold surplusH at level
    omega
  have rise : H s n a + H s n (opp a) ≤ (n:ℤ)+17 := by
    have init := (q17 initial (t:=17) (fun i h => pre i (by omega)) le_rfl).1
    have ea := other_axes s a (show 17 ≤ n by omega) pre
    have a0 := height_rate s 17 a
    have d0 := height_rate s 17 (opp a)
    unfold surplusH at init level
    omega
  have reserve : (n:ℤ) ≤ H s n b + H s n (opp b) := by
    unfold bonus_width span at width
    unfold surplusH at level;omega
  have early := couple72O s h (show 1 ≤ n by omega)
  have ha := height_rate s n a
  have hb := height_rate s n b
  have hg := height_rate s n (opp c)
  obtain ⟨_,_,_,be,_,sg⟩ := sign_pattern h
  have me := bonus_upper s n (opp b)
  rw [be] at me
  obtain ⟨k,rfl,od,ab⟩ := before
  have size := dense72O initial pre level (show 17 ≤ k by omega) (Nat.lt_succ_self k)
  have no := pre k (Nat.lt_succ_self k)
  obtain ⟨aa,ac|ag⟩ := triple72O h size no od ab
  · have alt := turn72O h aa ab ac no size
    omega
  have lag := lag72O h aa ab ag no size
  have clean : H s (k+1) a + H s (k+1) (opp c) + M s (k+1) (opp b) ≤
      ((k+1:ℕ):ℤ) + H s (k+1) b + 1 - bonus a := by
    rcases sg with he|he <;> rw [he] at lag <;> norm_num at lag <;> omega
  obtain ⟨o1,o2,o3,o4⟩ := equality72O _ _ _ _ _ _ _ _ _ _ _ ha hb hg sg base sum bound rise
    reserve early cap pay me (by simpa using parity72O a aa) (by simpa using parity72O b ab)
    (by simpa using parity72O (opp c) ag) clean
  exact parityObstruction72O initial pre level late h o1 o2 o3 o4

#print axioms equality72O
#print axioms beforeRestart72O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Surplus72O.lean

```lean
import Terminal72O
import Restart72O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}


set_option maxHeartbeats 2200000 in
theorem patternSurplus72O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) : 38 ≤ surplusH s t := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have bn : lastIdle s t b < n := (run_order p prior).1
  have nu : n < u := (run_order p prior).2
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have ut : u < t := by unfold u;omega
  have nt := nu.trans ut
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans ut)
  have cn : ∀ k < n, ¬splitAt s k := fun k e => prior k (e.trans nt)
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid : surplusH s u ≤ (n:ℤ)+1 := middle_time39 p prior
  have n17 : 17 ≤ n := by omega
  obtain ⟨qn,fn⟩ := q17 initial cn n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior ut base
  have ud := uninterrupted (d:=opp a) (s:=s) (t:=t) nu.le ut.le
  have td := idle_run s t (opp a)
  have tb := uninterrupted bn.le nt.le
  have ta := idle_run s t a
  have sa := other_axes s a ut.le prior
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    unfold surplusH
    unfold baseH at ta td
    unfold u at sa ud ⊢
    omega
  have qu : surplusH s n ≤ surplusH s u := by
    have z := high_three_window s n u nu.le
      (fun i _ e => before_split s i (fun k h => cu k (h.trans e)))
    unfold surplusH;omega
  rcases tr with none|⟨aux,row,sharp,_⟩|⟨alt,_⟩
  · have ua := height_mono s a nu.le
    have nSum := side_high s n p.1
    have uSum := side_high s u p.1
    have tSum := side_high s t p.1
    have p0 := bill_nonneg s t b
    have nonnegE := h_lo s t (opp b)
    have h0 := nonneg s t (opp b)
    have ma := active_mass p.2.1
    have mb := active_mass p.2.2.1
    have pa := lower_bill s t a
    have pd := lower_bill s t (opp a)
    have me := bonus_upper s t (opp b)
    have mc := bonus_upper s t c
    have mg := bonus_upper s t (opp c)
    obtain ⟨fA,_,f0,_⟩ := split_accounts p
    obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
    rw [bb] at mb
    rw [bc] at mc
    rw [bd] at pd
    rw [be] at me
    rw [bg] at mg
    simp only [surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ta ua pa pd qn qt fnA sa none ⊢
    linarith only [p0,nonnegE,h0,qn,qt,ud,td,ta,ua,ma,pa,mb,mc,pd,me,mg,fA,f0,fnA,none,sa,nSum,uSum,tSum]
  · by_contra! small
    have more : surplusH s n + 19 ≤ surplusH s t := spread61 p prior ut fnB row sharp
    have level : surplusH s n = 18 := by omega
    have aux' : high s n - 2*(n:ℤ) ≤ span s n a + (surplusH s u - surplusH s n)+1 := aux
    have lateN : 18 ≤ n := by
      have loss := idle_loss p.2.2.2.1 (middle_positive p)
      change H s n (opp a) + 2 ≤ n at loss
      have up := height_rate s n a
      unfold span at aux'
      unfold surplusH at level mid aux'
      omega
    have kick : ∃ k, n=k+1 ∧ ¬active s k (opp a) ∧ active s k b := by
      obtain ⟨k,h,e⟩ := last_idle_step39 s t (opp a) (middle_positive p)
      change n=k+1 at h
      exact ⟨k,h,e,(idle_bounds s t b).2.2 _ (by omega) (by omega)⟩
    have cap := terminal72O p prior nt ut.le tb ta
    have pay := lower_bill s t (opp a)
    rw [(sign_pattern p.1).2.2.1] at pay
    apply beforeRestart72O initial p.1 cn level lateN kick fnB
      (sub_nonneg.mpr qu) aux' (P:=paid s t (opp a)) (by omega)
    change H s n (opp a) ≤ 2*paid s t (opp a)+1-(1-bonus a) at pay
    omega
  exact alternate72O p prior nt ut.le tb ta qt fnB qn alt

theorem surplus72O (initial : Reached s 0) (prior : ∀ i < t, ¬splitAt s i)
    (sp : splitAt s t) : 38 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  exact patternSurplus72O initial p prior

#print axioms patternSurplus72O
#print axioms surplus72O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## YoungPrices71O.lean

```lean
import Package70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

noncomputable def flank71O (s : Strategy) (t : ℕ) (x y w : D) : ℤ :=
  H s t (opp y) + H s t w + t - H s t x

set_option maxHeartbeats 8000000 in
theorem axes71O (h : sides a b c) (g : sides x y w) :
    (x=a ∧ y=b ∧ w=c) ∨
    (x=b ∧ y=a ∧ w=(opp c)) ∨
    (x=(opp b) ∧ y=(opp a) ∧ w=c) ∨
    (x=c ∧ y=a ∧ w=(opp b)) ∨
    (x=(opp c) ∧ y=b ∧ w=(opp a)) ∨
    (x=(opp c) ∧ y=(opp a) ∧ w=b) ∨
    (x=a ∧ y=c ∧ w=b) ∨
    (x=b ∧ y=(opp c) ∧ w=a) ∨
    (x=(opp a) ∧ y=(opp c) ∧ w=(opp b)) ∨
    (x=(opp a) ∧ y=(opp b) ∧ w=(opp c)) ∨
    (x=(opp b) ∧ y=c ∧ w=(opp a)) ∨
    (x=c ∧ y=(opp b) ∧ w=a) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    fin_cases a <;> fin_cases x <;> decide

set_option maxHeartbeats 115000000 in
theorem youngPrices71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    761 ≤ 4*(t:ℤ) + 14*surplusH s t + 6 ∧
    170 ≤ 3*surplusH s t + span s t c ∧
    ∀ x y w, sides x y w →
      1469 ≤ 27*surplusH s t + 6*H s t y + 5*flank71O s t x y w + 9 := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := (prices61 initial p prior).2.2.2.2.2.2.1
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap ry sa
  unfold surplusH span flank71O
  refine ⟨?_,?_,?_⟩
  rotate_left 2
  all_goals try
    intro x y w side
    rcases axes71O p.1 side with
      ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|
      ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩
    all_goals subst x y w
    all_goals first | rw [(opp_facts a).2] | rw [(opp_facts b).2] | rw [(opp_facts c).2] | skip
  all_goals rcases tr with aux|⟨aux,_,_,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,cap]

#print axioms axes71O
#print axioms youngPrices71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## LatePrices71O.lean

```lean
import YoungPrices71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- Three sets of first-split inequalities used when both sparse
directions have missed since the crossing. -/
def Late71O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let V := 2*S + K - 2*f - 1
  let A := (t:ℤ) - H s t x
  let B := 5*V + 9*S + 4 - 2*f + A
  let P := 2*(4*V + 8*S + 2 - 2*f)
  let R := P + 3*(S + K - 2*f - 3)
  let U := P + 3*(2*S - f - 4)
  let N := 3*V + 6*S + 6
  253 ≤ 2*V + 2*S + 3 ∧ (
    735 ≤ 4*V + 6*S + 6 ∨
    (735 ≤ N + 3*(V-f) + K ∧ 735 ≤ B ∧
      1470 ≤ R + 4*A + 6*H s t w ∧ 1470 ≤ U + 4*A ∧
      1470 ≤ R + 2*(V-S) ∧ 1470 ≤ U + 2*(V-S)) ∨
    (735 ≤ N + K + 3*H s t y ∧
      1470 ≤ N + H s t (opp y) + H s t w + 3*H s t (opp w) + t - H s t (opp x) + B ∧
      735 ≤ N + V - f + H s t (opp w) + 3*H s t w + A ∧
      735 ≤ N + V - f + H s t (opp w) + 3*H s t (opp y) + t - H s t (opp x)))

set_option maxHeartbeats 175000000 in
theorem latePrices71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Late71O s t a b c ∧
    Late71O s t b a (opp c) ∧
    Late71O s t (opp b) (opp a) c ∧
    Late71O s t c a (opp b) ∧
    Late71O s t (opp c) b (opp a) ∧
    Late71O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := (prices61 initial p prior).2.2.2.2.2.2.1
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa
  refine ⟨⟨?_,Or.inr (Or.inl ⟨?_,?_,?_,?_,?_,?_⟩)⟩,⟨?_,Or.inl ?_⟩,⟨?_,Or.inl ?_⟩,
    ⟨?_,Or.inl ?_⟩,⟨?_,Or.inr (Or.inl ⟨?_,?_,?_,?_,?_,?_⟩)⟩,
    ⟨?_,Or.inr (Or.inr ⟨?_,?_,?_,?_⟩)⟩⟩
  all_goals unfold flank71O surplusH
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals first | rw [(opp_facts c).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,extra⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,cap]
    | have plus := rt row sharp
      rcases extra with h|h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem lateSelected71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Late71O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := latePrices71O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms latePrices71O
#print axioms lateSelected71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Triple71O.lean

```lean
import Cases70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem preFour71O (le : r ≤ z)
    (dense : ∀ k, r ≤ k → k < z → 4 ≤ (moves s k).card) :
    surplusH s r + z ≤ surplusH s z + r := by
  induction z,le using Nat.le_induction with
  | base => exact le_rfl
  | succ k l ih =>
    have old := ih (fun i e f => dense i e (by omega))
    have now := dense k l (by omega)
    unfold surplusH at old ⊢
    rw [high_step]
    omega

theorem idleTrack71O (k : ∃ m, u=m+1 ∧ ¬active s m i) (uz : u ≤ z) :
    u ≤ lastIdle s z i := by
  obtain ⟨m,e,off⟩ := k
  by_contra! h
  exact off ((idle_bounds s z i).2.2 m (by omega) (by omega))

/-- The first date with at most three advances since the second restart
needs a large contribution from a single third direction. -/
theorem third71O (ne : i ≠ j) (zi : active s z i) (zj : active s z j)
    (vi : v < lastIdle s z i) (rj : r ≤ lastIdle s z j)
    (q : 0 ≤ surplusH s v) (qz : surplusH s v + z ≤ surplusH s z + r)
    (tiny : (moves s z).card < 4) :
    ∃ x, x ≠ i ∧ x ≠ j ∧ active s z x ∧
      v + surplusH s v + 2 ≤ 2*((front s z {x}).card : ℤ) := by
  have sub : {i,j} ⊆ moves s z := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl <;> simp [moves] <;> assumption
  have count := card_sdiff_add_card_eq_card sub
  have size : ({i,j} : Finset D).card = 2 := by simp [ne]
  have p := need_pair s z ne
  have p1 := lower_bill s z i
  have p2 := lower_bill s z j
  have g1 := idle_run s z i
  have g2 := idle_run s z j
  obtain ⟨c,out,out'⟩ : ∃ c : D, c ∉ ({i,j} : Finset D) ∧ opp c ∉ ({i,j} : Finset D) := by
    fin_cases i <;> fin_cases j <;> decide
  have cost := paid_need s z {i,j} (moves s z \ {i,j}) out out'
    (fun _ e => (mem_sdiff.mp e).2) (by
      intro w hit
      by_cases h : w ∈ ({i,j} : Finset D)
      · exact Or.inl h
      exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hit⟩,h⟩))
  rw [sum_pair ne,mass,sum_pair ne] at cost
  have low : v + surplusH s v + 2 ≤ 2*((front s z (moves s z \ {i,j})).card : ℤ) := by
    unfold surplusH at qz ⊢
    omega
  have pos : 0 < (moves s z \ {i,j}).card := by
    by_contra! h
    have empty := card_eq_zero.mp (show (moves s z \ {i,j}).card = 0 by omega)
    rw [empty,show front s z ∅ = ∅ by simp [front],card_empty] at low
    omega
  obtain ⟨x,e⟩ := card_eq_one.mp (show (moves s z \ {i,j}).card = 1 by omega)
  have hit := mem_sdiff.mp (show x ∈ moves s z \ {i,j} by rw [e];simp)
  have outx := hit.2
  simp only [mem_insert,mem_singleton,not_or] at outx
  rw [e] at low
  exact ⟨x,outx.1,outx.2,(mem_filter.mp hit.1).2,low⟩

theorem triangle71O (vz : v ≤ z) (act : active s z x)
    (lo : v + surplusH s v + 2 ≤ 2*((front s z {x}).card : ℤ)) :
    v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3 ≤
      2*((z:ℤ)-v) := by
  have f := fresh_capacity act
  have up : 2*M s (z+1) (left x) - bonus (left x) ≤ H s (z+1) (left x) := short_step _ _ _
  have dn : 2*M s (z+1) (right x) - bonus (right x) ≤ H s (z+1) (right x) := short_step _ _ _
  have l := rate_from s (left x) (show v ≤ z+1 by omega)
  have r := rate_from s (right x) (show v ≤ z+1 by omega)
  have g := height_mono s x vz
  have b := bonus_upper s z x
  have sg : bonus (left x)+bonus (right x)+2*bonus x=2 ∧ 0 ≤ bonus x := by
    fin_cases x <;> decide
  omega

theorem waitThird71O (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 0 ≤ surplusH s v) :
    ∃ x, x ≠ i ∧ x ≠ j ∧
      v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3 ≤
        2*((lastIdle s n j:ℤ)-v + surplusH s n - surplusH s v) := by
  classical
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have vr : v < r := late.trans_le old
  have few : (moves s n).card < 4 := by
    have sub : moves s n ⊆ {i,j} := by
      intro w h
      simpa using two _ (mem_filter.mp h).2
    have := card_le_card sub
    simp [ne] at this
    omega
  have ex : ∃ k, r ≤ k ∧ (moves s k).card < 4 := ⟨n,rn,few⟩
  let z := Nat.find ex
  obtain ⟨rz,tiny⟩ : r ≤ z ∧ (moves s z).card < 4 := Nat.find_spec ex
  have zn : z ≤ n := Nat.find_min' ex ⟨rn,few⟩
  have zi : active s z i := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n i).2.2 _ (old.trans rz) h
  have zj : active s z j := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n j).2.2 _ rz h
  have vi := late.trans_le (idleTrack71O (last_idle_step39 s n i (by omega)) (old.trans rz))
  have rj := idleTrack71O (last_idle_step39 s n j (by omega)) rz
  have qr := high_three_window s v r vr.le (fun k _ h => many _ (h.trans_le rn))
  have qn := high_three_window s z n zn (fun k _ h => many k h)
  have qz := preFour71O (s:=s) rz (fun k l h =>
    le_of_not_gt (fun bad => Nat.find_min ex h ⟨l,bad⟩))
  have window : surplusH s v + z ≤ surplusH s z + r := by
    unfold surplusH at qz ⊢
    omega
  obtain ⟨x,xi,xj,on,low⟩ := third71O ne zi zj vi rj q window tiny
  have f := triangle71O (vr.le.trans rz) on low
  refine ⟨x,xi,xj,?_⟩
  unfold surplusH at window f ⊢
  unfold r at window
  omega

#print axioms preFour71O
#print axioms idleTrack71O
#print axioms third71O
#print axioms triangle71O
#print axioms waitThird71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Axis71O.lean

```lean
import Triple71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}


set_option maxHeartbeats 4200000 in
theorem fourPairs71O (p : sides a b c) (side : sides i j d) (ax : a=d ∨ a=opp d) :
    (i=b ∧ j=opp c ∧ d=a) ∨ (i=opp c ∧ j=b ∧ d=opp a) ∨
    (i=c ∧ j=opp b ∧ d=a) ∨ (i=opp b ∧ j=c ∧ d=opp a) := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    revert ax <;> fin_cases a <;> fin_cases i <;> decide

set_option maxHeartbeats 5200000 in
theorem neighbors71O (p : sides a b c) (xc : x ≠ c) (xe : x ≠ opp b) :
    (x=a ∧ sides x b c) ∨ (x=opp a ∧ sides x (opp c) (opp b)) ∨
    (x=b ∧ sides x a (opp c)) ∨ (x=opp c ∧ sides x b (opp a)) := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert xc xe <;> fin_cases a <;> fin_cases x <;>
    unfold sides <;> decide

theorem adjSum71O (s : Strategy) (v : ℕ) (h : sides x y w) :
    H s v (left x) + H s v (right x) = H s v y + H s v w := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact add_comm _ _

/-- The third direction can only be one of four. Each choice imposes
a delay, measured by the restart date and extra movers. -/
theorem triangleCases71O {R : ℤ} (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (pos : 0 ≤ surplusH s v) (xc : x ≠ c) (xe : x ≠ opp b)
    (cost : v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3 ≤ R) :
    H s v (opp a) + H s v b - H s v (opp c) - 3 ≤ R ∨
    2*surplusH s v - ((v:ℤ) - H s v b) - 4 ≤ R := by
  have j := (joint_heights39 p).1
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have h := side_high s v p.1
  have u := height_rate s v a
  have b' := height_rate s v b
  have lc := h_lo s v c
  have le' := h_lo s v (opp b)
  have q := h_lo s v (opp a)
  unfold span at eq
  unfold surplusH at pos ⊢
  rcases neighbors71O p.1 xc xe with ⟨e,g⟩|⟨e,g⟩|⟨e,g⟩|⟨e,g⟩ <;>
    rw [show v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3 =
      v + surplusH s v + H s v x - (H s v (left x) + H s v (right x)) - 3 by omega,
      adjSum71O s v g,e] at cost <;> unfold surplusH at cost <;> omega

#print axioms fourPairs71O
#print axioms neighbors71O
#print axioms adjSum71O
#print axioms triangleCases71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Double71O.lean

```lean
import Window70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- Charge both neighbors of b at the first consecutive triple.
Their two current lattice maxima drop out because both are active. -/
theorem double71O (h : sides a b c) (rz : r ≤ z)
    (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (aa : active s z a) (ab : active s z b) (ag : active s z (opp c))
    (tri : ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c) :
    high s z + H s z b + baseH s z a + H s r (opp c) ≤
      2*(z:ℤ) + 2*H s z a + 2*H s z (opp c) + 1 + bonus a := by
  have ne : a ≠ opp c ∧ b ≠ a ∧ b ≠ opp c ∧ opp b ≠ a ∧ opp b ≠ opp c := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  obtain ⟨ag',ba,bg,ea,eg⟩ := ne
  have pay := paid_need (c:=b) s z {a,opp c} {b} (by simp [ba,bg]) (by simp [ea,eg])
    (by simp [ba,bg]) (fun i act => by
      rcases tri _ act with rfl|rfl|rfl <;> simp)
  have rev : sides b (opp c) a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have cap : ((front s z {b}).card : ℤ) + M s z b ≤
      M s (z+1) (opp c) + M s (z+1) a + bonus b := by
    have f := fresh_capacity ab
    rcases rev with ⟨u,e⟩|⟨u,e⟩ <;> rw [u,e] <;> omega
  unfold need at pay
  rw [side_mass s z h,sum_pair ag',mass,sum_pair ag'] at pay
  rw [side_high s z h]
  have f1 := both_endpoints h aa ab
  have f2 := both_endpoints rev ab ag
  have na := next_mass aa
  have ng := next_mass ag
  obtain ⟨bb,bc,bd,be,bg',_⟩ := sign_pattern h
  have d := bonus_upper s z (opp a)
  have e := bonus_upper s z (opp b)
  have c' := bonus_upper s z c
  have la := lower_bill s z a
  have lg := lower_bill s z (opp c)
  have ge : r ≤ lastIdle s z (opp c) := by
    obtain ⟨k,eq,miss⟩ := kick
    by_contra! bad
    exact miss ((idle_bounds s z (opp c)).2.2 k (by omega) (by omega))
  have g0 := height_mono s (opp c) ge
  unfold baseH at lg
  omega

/-- When a has missed since the split, the remaining growth required of a
at this triple is at least as large as the original deficit. -/
theorem missed71O (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (vr : v < r) (rz : r ≤ z) (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (aa : active s z a) (ab : active s z b) (ag : active s z (opp c))
    (tri : ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < z → active s k b)
    (rg : ∀ k, r ≤ k → k < z → active s k (opp c))
    (miss : v < lastIdle s z a) :
    H s v (opp a) + H s v b - H s v (opp c) +
      (surplusH s z - surplusH s v) + ((r:ℤ)-v) ≤ 2*(H s z a - H s v a) := by
  have raw := double71O p.1 rz kick aa ab ag tri
  have hb := height_run (vr.le.trans rz) rb
  have hg := height_run rz rg
  have up := rate_from s (opp c) (show v+1 ≤ r by omega)
  have off := (pat_quiet p).2.1
  have go := p.2.1
  have pa := height_mono s a (show v+1 ≤ lastIdle s z a by omega)
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  unfold span at eq
  unfold baseH at raw
  unfold active at off go
  unfold surplusH
  omega

#print axioms double71O
#print axioms missed71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Delay71O.lean

```lean
import Double71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/- The adjacent pair must pay either a longer wait after the crossing
or the extra movers required to keep the first neighbor advancing. -/
set_option maxHeartbeats 1600000 in
theorem delay71O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c)) :

    H s v (opp a) + H s v b - H s v (opp c) ≤
      (r:ℤ)-v + surplusH s n - surplusH s v ∨
    surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b) - 1 ≤
      surplusH s n - surplusH s v := by
  classical
  have due := catch70O p eq vr rn kick ab ag two rb rg
  have a0 := rate_from s a vr.le
  have q0 := high_three_window s v r vr.le (fun k _ h => many k (h.trans_le rn))
  have q1 := high_three_window s r n rn (fun k _ h => many k h)
  let ok := fun z => r ≤ z ∧ z < n ∧ active s z a ∧
    ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c
  have loss (z : ℕ) (rz : r ≤ z) (zn : z ≤ n) (prior : ∀ k < z, ¬ok k) :
      H s z a - H s r a ≤ surplusH s z - surplusH s r :=
    wait70O p.1 rz (fun k h => many _ (h.trans_le zn))
      (fun k l f => rb _ (vr.le.trans l) (f.trans_le zn))
      (fun k l f => rg _ l (f.trans_le zn))
      (fun k l f act e => prior _ f ⟨l,f.trans_le zn,act,e⟩)
  by_cases ex : ∃ z, ok z
  · obtain ⟨rz,zn,aa,tri⟩ := Nat.find_spec ex
    have prev := loss _ rz zn.le (fun _ h => Nat.find_min ex h)
    have vz := vr.le.trans rz
    have cost := threeCharge70O p.1 rz kick aa (rb _ vz zn) tri
    have hb := height_run (s:=s) (d:=b) vz (fun k l f => rb _ l (f.trans zn))
    have hg := height_run (s:=s) (d:=opp c) rz (fun k l f => rg _ l (f.trans zn))
    have md := height_mono s (opp a) vz
    have me := height_mono s (opp b) vz
    have az := rate_from s a zn.le
    have q2 := high_three_window s _ n zn.le (fun k _ h => many k h)
    by_cases hit : v < lastIdle s (Nat.find ex) a
    · left
      have m := missed71O p eq vr rz kick aa (rb _ vz zn) (rg _ rz zn) tri
        (fun k l f => rb _ l (f.trans zn)) (fun k l f => rg _ l (f.trans zn)) hit
      unfold surplusH at m prev ⊢
      omega
    right
    have ra := uninterrupted (le_of_not_gt hit) vz
    unfold span at eq
    unfold surplusH at prev ⊢
    omega
  have prev := loss _ rn le_rfl (fun k _ h => ex ⟨k,h⟩)
  left
  unfold surplusH at prev due ⊢
  omega

#print axioms delay71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Motion71O.lean

```lean
import Delay71O
import YoungPrices71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- The first sparse pair's two weighted charges. -/
def Pair71O (s : Strategy) (n : ℕ) (i j d : D) : Prop :=
  243 ≤ excess39 s n ∧
  734 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n ∧
  (735 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n ∨
   739 ≤ 3*H s n i + 2*(H s n (opp i) + H s n (opp j) + n - H s n d)
      - 3*((n:ℤ)-H s n i) + 3*surplusH s n)

/-- Bounds on the sparse bank for each of the two payment mechanisms. -/
def Motion71O (s : Strategy) (n v t r : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (v:ℤ) - H s v y
  let E := H s t (opp y)
  let X := excess39 s n
  f = (n:ℤ) - H s n y ∧ K ≤ flank71O s n x y w ∧
  v + 2*S + f + 2 ≤ X ∧
  ((v + 3*S + K - f + 1 ≤ X ∧ 2*(v:ℤ) + 7*S + E + 4*K - 9*f - 1 ≤ 2*X) ∨
   (r + 4*S + 2*E + K - 4*f - 2 ≤ X ∧ v + 4*S + 2*E - f ≤ X))

theorem motion71O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (tv : t ≤ v) (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 37 ≤ surplusH s t)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c)) :
    Motion71O s n v t r a b c := by
  obtain ⟨k,f,off⟩ := kick
  have adv := slide70O p eq vr rn ⟨k,f.symm,off⟩ many (by omega) ab ag two rb rg
  have delay := delay71O p eq vr rn ⟨k,f.symm,off⟩ many ab ag two rb rg
  have hn := height_run (vr.le.trans rn) rb
  have da := rate_from s a tv
  have mc := height_mono s c tv
  have me := height_mono s (opp b) tv
  have sum := side_high s v p.1
  have tn := tv.trans (vr.le.trans rn)
  have dn := rate_from s a tn
  have nc := height_mono s c tn
  have ne := height_mono s (opp b) tn
  have bg : b ≠ opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have speed := speed_bill bg two rn (.inr ⟨_,f,off⟩) rg
  have one : bonus b ≤ 1 := by unfold bonus;split <;> decide
  unfold span at eq
  dsimp only [Motion71O,excess39,flank71O]
  unfold surplusH at q q1 q2 adv delay ⊢
  refine ⟨by omega,by omega,by omega,?_⟩
  rcases delay with h|h
  · left; omega
  right; omega

#print axioms motion71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Restart71O.lean

```lean
import Axis71O
import Motion71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- A pair whose two runs are younger than the critical split. -/
def Restart71O (s : Strategy) (n v : ℕ) (i j d : D) : Prop :=
  let W := 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n
  2*(v:ℤ) + 2*surplusH s v + 3 ≤ excess39 s n ∧
  4*(v:ℤ) + 6*surplusH s v + 6 ≤ W ∧
  ∃ R : ℤ, 1 ≤ R ∧
    3*((v:ℤ)+2*surplusH s v+R+1) + 3*H s v i + H s v (opp i) + H s v (opp j)
      + v - H s v d ≤ W ∧
    ∃ x, x ≠ i ∧ x ≠ j ∧
      v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3 ≤ 2*R

theorem restart71O (eq : high s v - span s v a = 2*(v:ℤ))
    (side : sides i j d) (ax : a=d ∨ a=opp d)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j) (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (q : 0 ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n) :
    Restart71O s n v i j d := by
  have rn := (idle_bounds s n j).1
  have vr := late.trans_le old
  have kick := last_idle_step39 s n j (by omega)
  have pay := both_runs39 rn le_rfl kick (idle_bounds s n j).2.2 ne two
  have e := idle_run s n i
  unfold baseH at e
  have h := height_mono s i late.le
  have w := height_mono s (opp i) (vr.le.trans rn)
  have z' := height_mono s (opp j) (vr.le.trans rn)
  have y := rate_from s d (vr.le.trans rn)
  have sum : H s v i + H s v (opp i) + H s v j + H s v (opp j) = 2*(v:ℤ) := by
    have s1 := side_high s v side
    unfold span at eq
    rcases ax with h|h
    · rw [h] at eq; omega
    rw [h,(opp_facts d).2] at eq
    omega
  have ji := height_rate s v j
  have dd := height_rate s v d
  have ii := h_lo s v i
  have third := waitThird71O ne ai aj two old late many q
  dsimp only [Restart71O,excess39]
  refine ⟨?_,?_,(lastIdle s n j:ℤ)-v + surplusH s n - surplusH s v,?_,?_,third⟩
  all_goals unfold surplusH at q2 ⊢;omega

theorem lateYoung71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (q1 : surplusH s t ≤ surplusH s v)
    (young : t ≤ lastIdle s v y) (start : Restart71O s n v i j d) :
    Pair71O s n i j d := by
  have age := age50 pat eq
  have floor := (youngPrices71O initial p prior).1
  have big := (prices61 initial p prior).2.2.2.2.2.2.1
  obtain ⟨z,u,_⟩ := start
  unfold Pair71O
  omega

#print axioms restart71O
#print axioms lateYoung71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## LatePass71O.lean

```lean
import LatePrices71O
import Restart71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 4200000 in
theorem lateFinal71O (pat : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ)) (tv : t ≤ v)
    (q : 37 ≤ surplusH s t) (q1 : surplusH s t ≤ surplusH s v)
    (old : lastIdle s v b < t) (side : sides i j d) (ax : a=d ∨ a=opp d)
    (price : Late71O s t a b c) (start : Restart71O s n v i j d) :
    Pair71O s n i j d := by
  have fr := height_rate s t b
  have hb := uninterrupted old.le tv
  have low := repeat50 pat tv eq old.le
  have ha := rate_from s a tv
  have hd := rate_from s (opp a) tv
  have mc := height_mono s c tv
  have me := height_mono s (opp b) tv
  have mb := height_mono s b tv
  have mg := height_mono s (opp c) tv
  have g := (joint_heights39 pat).1
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have sum := side_high s v pat.1
  have lc := h_lo s v c
  have le' := h_lo s v (opp b)
  have eq' : H s v a + H s v (opp a) = v + surplusH s v ∧
      H s v b + H s v (opp c) + H s v c + H s v (opp b) = 2*(v:ℤ) := by
    unfold span at eq
    unfold surplusH;omega
  dsimp only [Late71O,flank71O] at price
  obtain ⟨base,bills⟩ := price
  obtain ⟨bank,basic,R,r,pay,x,xi,xj,cost⟩ := start
  have v0 : 2*surplusH s t + H s t (opp b) + H s t c + t - H s t a -
      2*((t:ℤ)-H s t b) - 1 ≤ v := by
    linarith only [low,q1]
  have g0 : 2*surplusH s v + v - H s v a - ((t:ℤ)-H s t b) - 1 ≤ H s v (opp c) := by
    linarith only [eq'.1,g,one,hb]
  have paid : 735 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d +
      3*surplusH s n := by
    rcases bills with b0|⟨p1,p2,p3,p4,p5,p6⟩|⟨k1,k2,k3,k4⟩
    · linarith only [basic,b0,v0,q1]
    · rcases fourPairs71O pat.1 side ax with
        ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩
      · subst i j d
        rw [(opp_facts c).2] at pay ⊢
        linarith only [p1,pay,v0,hb,q1,mc,me,ha,r]
      · subst i j d
        rw [(opp_facts c).2] at pay ⊢
        linarith only [p2,fr,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,r]
      · subst i j d
        have bound := triangleCases71O pat eq (by omega) xi xj cost
        rw [(opp_facts b).2] at pay ⊢
        rcases bound with e|e
        · linarith only [p3,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me]
        linarith only [p4,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,lc]
      · subst i j d
        have bound := triangleCases71O pat eq (by omega) xj xi cost
        rw [(opp_facts b).2] at pay ⊢
        rcases bound with e|e
        · linarith only [p5,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me,le']
        linarith only [p6,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,le']
    rcases fourPairs71O pat.1 side ax with
      ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩ <;> subst i j d
    · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    · rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
  unfold Pair71O
  refine ⟨?_,by linarith only [paid],Or.inl paid⟩
  linarith only [base,bank,v0,q1]

#print axioms lateFinal71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## FlowPrices71O.lean

```lean
import YoungPrices71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- The first two orientations admitting the smallest charges need
the full price. Other orientations allow a second copy of the speed bound. -/
def Flow71O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let P := 11*S + 6*K + H s t (opp y) - 13*f - 3
  let G := 6*S + 2*K + 2*H s t (opp y) - 6*f - 1
  let U := 12*S + 3*f + 6 + K
  (486 ≤ P ∧ 249 ≤ G ∧
   1468 ≤ 3*P + 2*K - 6*f ∧ 1478 ≤ 3*P + 4*K - 12*f ∧ 752 ≤ 3*G + K - 3*f) ∨
  (485 ≤ toll70O s t x y w ∧
   2205 ≤ 3*P + 2*K - 6*f + U ∧ 1470 ≤ 3*G + K - 3*f + U)

set_option maxHeartbeats 145000000 in
theorem flowPrices71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Flow71O s t a b c ∧
    Flow71O s t b a (opp c) ∧
    Flow71O s t (opp b) (opp a) c ∧
    Flow71O s t c a (opp b) ∧
    Flow71O s t (opp c) b (opp a) ∧
    Flow71O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := (prices61 initial p prior).2.2.2.2.2.2.1
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa
  obtain ⟨_,z2,z3,z4,_,z6,_⟩ := prices70O initial p prior
  refine ⟨Or.inl ⟨?_,?_,?_,?_,?_⟩,Or.inr ⟨le_trans (by decide) z2,?_,?_⟩,Or.inr ⟨le_trans (by decide) z3,?_,?_⟩,
    Or.inr ⟨le_trans (by decide) z4,?_,?_⟩,Or.inl ⟨?_,?_,?_,?_,?_⟩,Or.inr ⟨z6,?_,?_⟩⟩
  all_goals unfold flank71O surplusH
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,extra⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,cap]
    | have plus := rt row sharp
      rcases extra with h|h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem flow71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Flow71O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := flowPrices71O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms flowPrices71O
#print axioms flow71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Young71O.lean

```lean
import Motion71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem allSpan71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (y : D) : 170 ≤ 3*surplusH s t + span s t y := by
  obtain ⟨_,_,_,_,ha,hb,_⟩ := prices61 initial p prior
  have hc := (youngPrices71O initial p prior).2.1
  have e : y=a ∨ y=opp a ∨ y=b ∨ y=opp b ∨ y=c ∨ y=opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases y <;> decide
  unfold span at ha hb hc ⊢
  rcases e with e|e|e|e|e|e <;> rw [e] <;>
    first | assumption | (rw [(opp_facts a).2]; omega) |
          (rw [(opp_facts b).2]; omega) | (rw [(opp_facts c).2]; omega)

theorem earlyCap71O (s : Strategy) (t : ℕ) (h : sides x y w) :
    H s t x ≤ H s t y + H s t w + 1 := by
  have h' : sides (opp y) (opp x) w := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> unfold sides <;> decide
  have z := corner s t h'
  rw [(opp_facts x).2,(opp_facts y).2] at z
  have one : bonus w ≤ 1 := by unfold bonus;split <;> decide
  omega

theorem youngMotion71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (q1 : surplusH s t ≤ surplusH s v)
    (young : t ≤ lastIdle s v y) (motion : Motion71O s n v t r x y w) :
    Pair71O s n y (opp w) x := by
  have age := age50 pat eq
  have run := idle_run s v y
  have pay := height_mono s y young
  unfold baseH at run
  have q := (prices61 initial p prior).2.2.2.2.2.2.1
  obtain ⟨floor,_,all⟩ := youngPrices71O initial p prior
  have wage := all x y w pat.1
  have width := allSpan71O initial p prior y
  have cap := earlyCap71O s t pat.1
  have h1 := h_lo s t (opp y)
  have h2 := h_lo s t w
  have up := height_rate s t x
  dsimp only [Motion71O,flank71O] at motion
  unfold span at width
  unfold flank71O at wage
  unfold Pair71O
  rw [(opp_facts w).2]
  unfold surplusH at age q q1 floor wage width motion ⊢
  unfold excess39 at motion ⊢
  rcases motion with ⟨f,l,basic,⟨u,z⟩|⟨u,z⟩⟩ <;> omega

#print axioms allSpan71O
#print axioms earlyCap71O
#print axioms youngMotion71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Common71O.lean

```lean
import FlowPrices71O
import Young71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1500000 in
theorem oldMotion71O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v) (vr : v < r)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (old : lastIdle s v y < t) (hit : active s r (opp w))
    (motion : Motion71O s n v t r x y w)
    (price : toll70O s t x y w + 1 ≤ 2*((n:ℤ) + surplusH s t)) :
    Pair71O s n y (opp w) x := by
  have hit' : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ old.le h
  have z := flow71O initial p prior pat.1 hit'
  have hb := uninterrupted old.le tv
  have b := (ageFloor70O pat eq).1
  have low := repeat50 pat tv eq old.le
  have high := repeat60 pat tv eq old.le vr hit
  dsimp only [Motion71O,flank71O] at motion
  dsimp only [Flow71O,flank71O] at z
  unfold Pair71O
  rw [(opp_facts w).2]
  unfold surplusH at price q1 q2 low high b z motion ⊢
  unfold excess39 at motion ⊢
  rcases z with ⟨p1,p2,p3,p4,p5⟩|⟨p1,p2,p3⟩ <;>
    rcases motion with ⟨f,l,basic,⟨u,z⟩|⟨u,z⟩⟩ <;> omega

theorem common71O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v)
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp w))
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 37 ≤ surplusH s t)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (ab : active s n y) (ag : active s n (opp w))
    (two : ∀ i, active s n i → i=y ∨ i=opp w)
    (rb : ∀ k, v ≤ k → k < n → active s k y)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp w)) :
    Pair71O s n y (opp w) x := by
  have motion := motion71O pat eq tv vr rn kick many q q1 q2 ab ag two rb rg
  rcases le_or_gt t (lastIdle s v y) with young|old
  · exact youngMotion71O initial p pre pat eq q1 young motion
  have hit : active s r (opp w) := by
    rcases rn.eq_or_lt with h|h
    · rwa [h]
    exact rg _ le_rfl h
  have price := (return70O pat eq tv vr rn kick many q q1 q2 ab ag two rb rg old.le).1
  exact oldMotion71O initial p pre pat eq tv vr q1 q2 old hit motion price

#print axioms oldMotion71O
#print axioms common71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Package71O.lean

```lean
import LatePass71O
import Common71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem pair71O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    Pair71O s n i j d := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := (prices61 initial p pre).2.2.2.2.2.2.1
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  by_cases late : v < lastIdle s n i
  · have start := restart71O eq side ax ne ai aj pair old late many (by omega) q2
    rcases le_or_gt t (lastIdle s v y) with young|ancient
    · exact lateYoung71O initial p pre pat eq q1 young start
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    have price := lateSelected71O initial p pre pat.1 hit
    exact lateFinal71O pat eq tv q q1 ancient side ax price start
  have run : ∀ k, v ≤ k → k < n → active s k i :=
    fun k h => (idle_bounds s n i).2.2 k ((le_of_not_gt late).trans h)
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (run v le_rfl (vr.trans_le rn))
  subst i j d
  exact common71O initial p pre pat eq tv vr rn kick many q q1 q2 ai aj pair run rj

#print axioms pair71O

def Strong71O (s : Strategy) (n : ℕ) : Prop :=
  (243:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+37 ≤ high s n ∧ FirstBill60 s n 731 ∧
  ∀ i j d, i ≠ j → active s n i → active s n j → (∀ x, active s n x → x=i ∨ x=j) →
    lastIdle s n i ≤ lastIdle s n j → sides i j d →
    735 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) +
      n - H s n d + 3*(high s n - 3*(n:ℤ)) ∨
    739 ≤ 3*H s n i + 2*(H s n (opp i) + H s n (opp j) + n - H s n d) -
      3*((n:ℤ)-H s n i) + 3*(high s n - 3*(n:ℤ))

def Package71O (s : Strategy) : Prop :=
  ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong71O s r

theorem haul71O (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    243 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair71O (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩)).1
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair71O init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side).1

theorem package71O (init : Reached s 0) : Package71O s := by
  intro n many few
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have count := haul71O init p clean many few
  have q := (prices61 init p clean).2.2.2.2.2.2.1
  unfold surplusH at q
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  refine ⟨count,by omega,⟨by omega,?_⟩,?_⟩
  · intro i j d ne ai aj pair old side
    exact (pair71O init p clean many ne ai aj pair old side).2.1
  intro i j d ne ai aj pair old side
  exact (pair71O init p clean many ne ai aj pair old side).2.2

#print axioms haul71O
#print axioms package71O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lag81O.lean

```lean
import Surplus72O
import Package71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- During a run of the middle direction with no consecutive triple,
the two ends can jointly gain at most one plus the surplus change. -/
theorem beforeLag81O (h : sides a b c) (pre : ∀ k < n, ¬splitAt s k)
    (un : u ≤ n) (run : ∀ k, u ≤ k → k < n → active s k b) :
    H s n a + H s n (opp c) ≤ n + H s n b ∨
    H s n a + H s n (opp c) + surplusH s u ≤ n + (u:ℤ) + surplusH s n := by
  induction n,un using Nat.le_induction with
  | base =>
    have ra := height_rate s u a
    have rg := height_rate s u (opp c)
    omega
  | succ n hn ih =>
    have f := ih (fun k e => pre k (by omega)) (fun k l e => run k l (by omega))
    have ab := run n hn (by omega)
    have ra := height_change s n a
    have rg := height_change s n (opp c)
    have size := before_split s n (fun k e => pre k (by omega))
    have hi := high_step s n
    by_cases h0 : active s n a ∧ active s n (opp c) ∧ (moves s n).card=3
    · left
      have z := lag72O h h0.1 ab h0.2.1 (pre n (by omega)) h0.2.2
      have lo := nonneg s (n+1) (opp b)
      have ap := parity72O a h0.1
      have bp := parity72O b ab
      have gp := parity72O (opp c) h0.2.1
      rcases (sign_pattern h).2.2.2.2.2 with he|he <;> rw [he] at z <;> norm_num at z <;> omega
    unfold active at ab h0
    unfold surplusH at *
    omega

theorem lag81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k)
    (bn : lastIdle s t b ≤ n) (n17 : 17 ≤ n) (nt : n ≤ t) :
    H s n a + H s n (opp c) ≤ n + H s n b ∨
    H s n a + H s n (opp c) + 18 ≤ (n:ℤ) + 17 + surplusH s n ∨
    H s n a + H s n (opp c) + H s n b + 18 ≤
      2*(n:ℤ) + 2*paid s t b + 1 + surplusH s n := by
  let m := max 17 (lastIdle s t b)
  have mn : m ≤ n := max_le n17 bn
  have q := (q17 initial (fun i h => prior i (h.trans_le (mn.trans nt))) (show 17 ≤ m from le_max_left _ _)).1
  have rb : ∀ k, m ≤ k → k < n → active s k b :=
    fun k l h => (idle_bounds s t b).2.2 k ((le_max_right _ _).trans l) (h.trans_le nt)
  have e := beforeLag81O p.1 (fun k l => prior k (l.trans_le nt)) mn rb
  have f := lower_bill s t b
  have bb := uninterrupted bn nt
  have base := idle_run s t b
  have pos : 0 ≤ bonus b := by unfold bonus; split <;> decide
  unfold baseH at f base
  unfold m at e q
  omega

#print axioms beforeLag81O
#print axioms lag81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## TiltPrices82O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Tilt82O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let V := 2*S + K - 2*f - 1
  75 ≤ 2*S + H s t (opp y) - f ∧
  586 ≤ 5*V + 3*S + 2 ∧
  586 ≤ 4*V + 6*S + 2*H s t (opp y) - 2*f ∧
  586 ≤ 3*V + 7*S + 2*((t:ℤ)-H s t x) + 2*H s t w - 2*f

set_option maxHeartbeats 220000000 in
theorem tiltPrices82O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Tilt82O s t a b c ∧
    Tilt82O s t b a (opp c) ∧
    Tilt82O s t (opp b) (opp a) c ∧
    Tilt82O s t c a (opp b) ∧
    Tilt82O s t (opp c) b (opp a) ∧
    Tilt82O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp only [flank71O, surplusH]
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem tilt82O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Tilt82O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := tiltPrices82O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms tiltPrices82O
#print axioms tilt82O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Angle87.lean

```lean
import TiltPrices82O
import Triple71O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v z : ℕ} {x y w d a b c : D}

theorem side87 (vz : v ≤ z) (ac : active s z y)
    (low : v + surplusH s v + 2 ≤ 2*((front s z {y}).card : ℤ)) :
    v + surplusH s v + H s v y ≤ H s (z+1) (left y) + H s (z+1) (right y) + 1 := by
  have f := fresh_capacity ac
  have up : 2*M s (z+1) (left y) - bonus (left y) ≤ H s (z+1) (left y) := short_step _ _ _
  have dn : 2*M s (z+1) (right y) - bonus (right y) ≤ H s (z+1) (right y) := short_step _ _ _
  have c := height_mono s y vz
  have a := bonus_upper s z y
  have sg : bonus (left y)+bonus (right y)+2*bonus y=2 ∧ 0 ≤ bonus y := by
    fin_cases y <;> decide
  omega

/- Charge the third mover against its two neighbors. A run already
started by z determines the exact earlier height of that neighbor. -/
set_option maxHeartbeats 3800000 in
theorem passage87 (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (qv : 38 ≤ surplusH s v)
    (ne : w ≠ opp y) (ai : active s n w) (aj : active s n (opp y))
    (two : ∀ x, active s n x → x=w ∨ x=opp y)
    (old : lastIdle s n w ≤ lastIdle s n (opp y))
    (late : v < lastIdle s n w)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 0 ≤ surplusH s v) :
    let p : ℤ := lastIdle s n w
    let I := H s n (opp w)
    let R := excess39 s n
    let q := surplusH s n
    (150+2*p+q ≤ R+I ∨
     225+2*p+q+((n:ℤ)-H s n w) ≤ R+I+H s n y ∨
     112+2*p+q+((n:ℤ)-H s n (opp y)) ≤ R+I ∨
     188 ≤ H s n y + H s n (opp x)) := by
  dsimp only
  classical
  let r := lastIdle s n (opp y)
  have rn : r ≤ n := (idle_bounds s n (opp y)).1
  have vr : v < r := late.trans_le old
  have few : (moves s n).card < 4 := by
    have sub : moves s n ⊆ {w,opp y} := by
      intro w h
      simpa using two _ (mem_filter.mp h).2
    have := card_le_card sub
    simp [ne] at this
    omega
  have ex : ∃ k, r ≤ k ∧ (moves s k).card < 4 := ⟨n,rn,few⟩
  let z := Nat.find ex
  obtain ⟨rz,tiny⟩ : r ≤ z ∧ (moves s z).card < 4 := Nat.find_spec ex
  have zn : z ≤ n := Nat.find_min' ex ⟨rn,few⟩
  have zi : active s z w := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n w).2.2 _ (old.trans rz) h
  have zj : active s z (opp y) := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n (opp y)).2.2 _ rz h
  have vi := late.trans_le (idleTrack71O (last_idle_step39 s n w (by omega)) (old.trans rz))
  have rj := idleTrack71O (last_idle_step39 s n (opp y) (by omega)) rz
  have qr := high_three_window s v r vr.le (fun k _ h => many _ (h.trans_le rn))
  have qn := high_three_window s z n zn (fun k _ h => many k h)
  have qz := preFour71O (s:=s) rz (fun k l h =>
    le_of_not_gt (fun bad => Nat.find_min ex h ⟨l,bad⟩))
  have window : surplusH s v + z ≤ surplusH s z + r := by
    unfold surplusH at qz ⊢
    omega
  obtain ⟨k,pk,off⟩ := last_idle_step39 s n w (show 0 < lastIdle s n w by omega)
  have vk : v ≤ k := by omega
  have kr : k ≤ r := by unfold r;omega
  have kq := high_three_window s v k vk (fun j _ h => many _ (by omega))
  have qr' := high_three_window s k r kr (fun j _ h => many _ (h.trans_le rn))
  have age : k < lastIdle s z w := by
    have h := idleTrack71O (last_idle_step39 s n w (by omega)) (old.trans rz)
    omega
  have cash : surplusH s k + z ≤ surplusH s z + r := by
    unfold surplusH at qz ⊢
    omega
  have big : 0 ≤ surplusH s k := by unfold surplusH at q ⊢; omega
  obtain ⟨d,xi,xj,on,low⟩ := third71O ne zi zj age rj big cash tiny
  have paid := both_runs39 rn le_rfl (last_idle_step39 s n (opp y) (by omega))
    (idle_bounds s n (opp y)).2.2 ne two
  have widths := ageFloor70O pat eq
  have mo := height_mono s (opp w) (vr.le.trans rn)
  have zz : z < n := lt_of_le_of_ne zn fun e => by
    have a := two d (e ▸ on)
    exact a.elim xi xj
  have cap := side87 (kr.trans rz) on low
  have before := height_mono s d vk
  have rel : (d=x ∧ sides d y w) ∨ (d=opp x ∧ sides d (opp y) (opp w)) ∨
      (d=opp w ∧ sides d y (opp x)) ∨ (d=y ∧ sides d x (opp w)) := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert xi xj <;> fin_cases x <;> fin_cases d <;> unfold sides <;> decide
  have az := height_rate s (z+1) x
  have gu := height_mono s (opp w) (show z+1 ≤ n by omega)
  have go := height_mono s (opp x) (show z+1 ≤ n by omega)
  have yu := height_mono s y (show z+1 ≤ n by omega)
  have eh := uninterrupted (show lastIdle s n (opp y) ≤ z+1 by exact rz.trans (Nat.le_succ z))
    (show z+1 ≤ n by omega)
  have wh := uninterrupted (show lastIdle s n w ≤ z+1 by exact old.trans (rz.trans (Nat.le_succ z)))
    (show z+1 ≤ n by omega)
  have axis := height_rate s v x
  have jh := (joint_heights39 pat).1
  have one : bonus x ≤ 1 := by unfold bonus;split <;> decide
  unfold r at window paid
  unfold span at eq
  unfold surplusH at qv widths window cap
  unfold surplusH excess39
  rcases rel with ⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩ <;>
    rw [adjSum71O s (z+1) h,e] at cap <;> rw [e] at before <;> omega

#print axioms side87
#print axioms passage87
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lag80O.lean

```lean
import Surplus72O
import Package71O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- During a run of the middle direction with no consecutive triple,
the two ends can jointly gain at most one plus the surplus change. -/
theorem beforeLag80O (h : sides a b c) (pre : ∀ k < n, ¬splitAt s k)
    (un : u ≤ n) (run : ∀ k, u ≤ k → k < n → active s k b) :
    H s n a + H s n (opp c) ≤ n + H s n b + 1 ∨
    H s n a + H s n (opp c) + surplusH s u ≤ n + (u:ℤ) + surplusH s n := by
  induction n,un using Nat.le_induction with
  | base =>
    have ra := height_rate s u a
    have rg := height_rate s u (opp c)
    omega
  | succ n hn ih =>
    have f := ih (fun k e => pre k (by omega)) (fun k l e => run k l (by omega))
    have ab := run n hn (by omega)
    have ra := height_change s n a
    have rg := height_change s n (opp c)
    have size := before_split s n (fun k e => pre k (by omega))
    have hi := high_step s n
    by_cases h0 : active s n a ∧ active s n (opp c) ∧ (moves s n).card=3
    · left
      have z := lag72O h h0.1 ab h0.2.1 (pre n (by omega)) h0.2.2
      have lo := nonneg s (n+1) (opp b)
      rcases (sign_pattern h).2.2.2.2.2 with he|he <;> rw [he] at z <;> norm_num at z <;> omega
    unfold active at ab h0
    unfold surplusH at *
    omega

theorem lag80O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k)
    (bn : lastIdle s t b ≤ n) (n17 : 17 ≤ n) (nt : n ≤ t) :
    H s n a + H s n (opp c) ≤ n + H s n b + 1 ∨
    H s n a + H s n (opp c) + 18 ≤ (n:ℤ) + 17 + surplusH s n ∨
    H s n a + H s n (opp c) + H s n b + 18 ≤
      2*(n:ℤ) + 2*paid s t b + 1 + surplusH s n := by
  let m := max 17 (lastIdle s t b)
  have mn : m ≤ n := max_le n17 bn
  have q := (q17 initial (fun i h => prior i (h.trans_le (mn.trans nt))) (show 17 ≤ m from le_max_left _ _)).1
  have rb : ∀ k, m ≤ k → k < n → active s k b :=
    fun k l h => (idle_bounds s t b).2.2 k ((le_max_right _ _).trans l) (h.trans_le nt)
  have e := beforeLag80O p.1 (fun k l => prior k (l.trans_le nt)) mn rb
  have f := lower_bill s t b
  have bb := uninterrupted bn nt
  have base := idle_run s t b
  have pos : 0 ≤ bonus b := by unfold bonus; split <;> decide
  unfold baseH at f base
  unfold m at e q
  omega

#print axioms beforeLag80O
#print axioms lag80O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## FlowPrices80O.lean

```lean
import Lag80O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- The first two orientations admitting the smallest charges need
the full price. Other orientations allow a second copy of the speed bound. -/
def Flow80O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let P := 11*S + 6*K + H s t (opp y) - 13*f - 3
  let G := 6*S + 2*K + 2*H s t (opp y) - 6*f - 1
  let U := 12*S + 3*f + 6 + K
  (500 ≤ P ∧ 250 ≤ G ∧
   1512 ≤ 3*P + 2*K - 6*f ∧ 756 ≤ 3*G + K - 3*f) ∨
  (499 ≤ toll70O s t x y w ∧
   2268 ≤ 3*P + 2*K - 6*f + U ∧ 1512 ≤ 3*G + K - 3*f + U)

set_option maxHeartbeats 145000000 in
theorem flowPrices80O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Flow80O s t a b c ∧
    Flow80O s t b a (opp c) ∧
    Flow80O s t (opp b) (opp a) c ∧
    Flow80O s t c a (opp b) ∧
    Flow80O s t (opp c) b (opp a) ∧
    Flow80O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag80O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  obtain ⟨_,z2,z3,z4,_,_,_⟩ := prices70O initial p prior
  refine ⟨Or.inl ⟨?_,?_,?_,?_⟩,Or.inr ⟨le_trans (by decide) z2,?_,?_⟩,Or.inr ⟨le_trans (by decide) z3,?_,?_⟩,
    Or.inr ⟨le_trans (by decide) z4,?_,?_⟩,Or.inl ⟨?_,?_,?_,?_⟩,Or.inr ⟨?_,?_,?_⟩⟩
  all_goals simp only [flank71O, toll70O, surplusH]
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem flow80O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Flow80O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := flowPrices80O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms flowPrices80O
#print axioms flow80O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cross87.lean

```lean
import Angle87
import FlowPrices80O
import Support70
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- At the critical split the two transverse widths sum to 2v.
The transverse term of the first split is therefore controlled by
the missing advances of three consecutive directions. -/
theorem crossing87 (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v) (vn : v ≤ n) :
    flank71O s t x y w ≤ ((v:ℤ)-H s v y) +
      (2*(n:ℤ)-H s n x-H s n (opp w)) := by
  have e := side_high s v pat.1
  have jx := rate_from s x tv
  have kx := rate_from s x vn
  have ku := rate_from s (opp w) vn
  have hy := height_mono s (opp y) tv
  have hw := height_mono s w tv
  unfold flank71O
  unfold span at eq
  omega

def Senior87 (s : Strategy) (n : ℕ) (i j d : D) : Prop :=
  let f := (n:ℤ) - H s n i
  let I := H s n (opp i)
  let A := 2*(n:ℤ)-H s n j-H s n d
  let R := excess39 s n
  let p : ℤ := lastIdle s n i
  let q := surplusH s n
  2*p+2*q+1 ≤ R ∧ f ≤ p ∧
  ((73 ≤ q ∧ 503+7*f ≤ 11*q+6*A+I ∧ 1521+25*f ≤ 33*q+20*A+3*I) ∨
   (73 ≤ q ∧ 499+5*f ≤ 9*q+4*A+I) ∨
   (2974+42*p+2*f+54*q ≤ 27*R+10*A ∧
    342+2*f ≤ R+2*I+2*q ∧ 1460+f ≤ 6*p+27*q+5*A ∧ 334 ≤ 2*p+f+3*q ∧
    4*p+6*q+346+2*f ≤ 3*R+2*I ∧ 338 ≤ R) ∨
   (77+f ≤ p ∧ 1006+7*f ≤ 7*p+8*q+2*I+5*A) ∨
   (327 ≤ R ∧ 77+f ≤ p ∧ 381 ≤ R+q) ∨
   (113+f ≤ p+((n:ℤ)-H s n d) ∧ 75+f ≤ p+((n:ℤ)-H s n j)) ∨
   (152 ≤ I+p ∧ 77 ≤ H s n (opp j) ∧ 74+f ≤ p+I ∧
     (150+2*p+q ≤ R+I ∨ 225+2*p+q+f ≤ R+I+H s n (opp j) ∨
      112+2*p+q+((n:ℤ)-H s n j) ≤ R+I ∨ 188 ≤ H s n (opp j)+H s n (opp d))) ∨
    76 ≤ I)

set_option maxHeartbeats 2600000 in
theorem late87 (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (qv : 38 ≤ surplusH s v)
    (late : v < lastIdle s n y)
    (budget : 2*(lastIdle s n y:ℤ)+2*surplusH s n+1 ≤ excess39 s n) :
    let f := (n:ℤ) - H s n y
    let I := H s n (opp y)
    let A := 2*(n:ℤ)-H s n (opp w)-H s n x
    let u : ℤ := lastIdle s n y
    (77+f ≤ u ∧ 1006+7*f ≤ 7*u+8*surplusH s n+2*I+5*A) ∨
     (327 ≤ excess39 s n ∧ 77+f ≤ u ∧ 381 ≤ excess39 s n+surplusH s n) := by
  dsimp only
  have vn := late.trans_le (idle_bounds s n y).1
  have mm := height_mono s y (show v+1 ≤ lastIdle s n y by exact late)
  have act := pat.2.2.1
  have h := idle_run s n y
  have width := (ageFloor70O pat eq).1
  unfold active at act
  unfold baseH at h
  by_cases young : t ≤ lastIdle s v y
  · right
    have a0 := age50 pat eq
    have fr := (youngPrices71O initial p pre).1
    omega
  left
  refine ⟨by omega,?_⟩
  have old := le_of_not_ge young
  have hit : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ old h
  have e := flow80O initial p pre pat.1 hit
  dsimp only [Flow80O] at e
  have g := uninterrupted old tv
  have low := repeat50 pat tv eq old
  have fr := crossing87 pat eq tv vn.le
  have ow := height_mono s (opp y) (tv.trans vn.le)
  have ax := height_rate s n x
  have aw := height_rate s n (opp w)
  unfold flank71O at fr e
  rcases e with ⟨w1,_⟩|⟨w2,_⟩
  · omega
  unfold toll70O at w2
  omega

#print axioms crossing87
#print axioms late87
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Delay82O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c i j x y w : D}

/-- Follow both neighbors throughout the interval, including all
restarts of the younger direction. A joint advance costs a surplus unit
before the first consecutive triple. -/
theorem wait82O (h : sides a b c) (vz : v ≤ z)
    (many : ∀ k < z, 3 ≤ (moves s k).card)
    (rb : ∀ k, v ≤ k → k < z → active s k b)
    (prior : ∀ k, v ≤ k → k < z → active s k a → active s k (opp c) →
      ¬∀ i, active s k i → i=a ∨ i=b ∨ i=opp c) :
    H s z a - H s v a + (H s z (opp c) - H s v (opp c)) ≤
      (z:ℤ) - v + surplusH s z - surplusH s v := by
  induction z,vz using Nat.le_induction with
  | base => simp
  | succ k vk ih =>
    have prev := ih (fun i f => many i (by omega)) (fun i l f => rb i l (by omega))
      (fun i l f => prior i l (by omega))
    have u := height_change s k a
    have g := height_change s k (opp c)
    unfold surplusH at prev ⊢
    rw [high_step]
    by_cases go : active s k a ∧ active s k (opp c)
    · obtain ⟨aa,ag⟩ := go
      have ex := prior k vk (by omega) aa ag
      push Not at ex
      obtain ⟨i,act,ia,ib,ig⟩ := ex
      have ab := rb k vk (by omega)
      have sub : {i,a,b,opp c} ⊆ moves s k := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl|rfl <;> simp [moves] <;> assumption
      have size : ({i,a,b,opp c} : Finset D).card = 4 := by
        have ne : a ≠ b ∧ a ≠ opp c ∧ b ≠ opp c := by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
        simp [ia,ib,ig,ne.1,ne.2.1,ne.2.2]
      have large := card_le_card sub
      omega
    have large := many k (by omega)
    unfold active at go
    omega

set_option maxHeartbeats 1900000 in
theorem delay82O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c)) :
    2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b) - 2 ≤ surplusH s n := by
  classical
  have sum := side_high s v p.1
  have edge := earlyCap71O s v p.1
  have F : surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b) - 1 ≤
      H s v (opp a) + H s v b - H s v (opp c) := by
    unfold span at eq
    unfold surplusH
    omega
  let ok := fun z => v ≤ z ∧ z < n ∧ active s z a ∧ active s z (opp c) ∧
    ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c
  have loss (z : ℕ) (vz : v ≤ z) (zn : z ≤ n) (prior : ∀ k < z, ¬ok k) :=
    wait82O p.1 vz (fun k h => many _ (h.trans_le zn))
      (fun k l f => rb _ l (f.trans_le zn))
      (fun k l f act hit e => prior _ f ⟨l,f.trans_le zn,act,hit,e⟩)
  by_cases ex : ∃ z, ok z
  · let z := Nat.find ex
    obtain ⟨vz,zn,aa,gg,tri⟩ := (show ok z from Nat.find_spec ex)
    have prev := loss z vz zn.le (fun _ h => Nat.find_min ex h)
    let m := lastIdle s z (opp c)
    have vm : v < m := by
      by_contra! small
      exact (pat_quiet p).2.1 (by
        rcases vz.eq_or_lt with e|e
        · rwa [e]
        exact (idle_bounds s z (opp c)).2.2 _ small e)
    have mz : m ≤ z := (idle_bounds s z (opp c)).1
    obtain ⟨k,h,off⟩ := last_idle_step39 s z (opp c) (show 0 < m by omega)
    have missed : ∃ u, u+1=m ∧ ¬active s u (opp c) := ⟨k,h.symm,off⟩
    have bz := rb _ vz zn
    have hb := height_run (s:=s) (d:=b) vz (fun k l f => rb _ l (f.trans zn))
    have hg := uninterrupted (d:=opp c) (s:=s) (t:=z) (r:=m) le_rfl mz
    have q2 := high_three_window s z n zn.le (fun k _ h => many k h)
    have mono := height_mono s (opp c) vm.le
    by_cases hit : v < lastIdle s z a
    · have b := double71O p.1 mz missed aa bz gg tri
      have go := p.2.1
      have pa := height_mono s a (show v+1 ≤ lastIdle s z a by omega)
      have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
      unfold span at eq
      unfold baseH at b
      unfold active at go
      unfold surplusH at F prev ⊢
      omega
    have charge := threeCharge70O p.1 mz missed aa bz tri
    have run := uninterrupted (le_of_not_gt hit) vz
    have md := height_mono s (opp a) vz
    have me := height_mono s (opp b) vz
    unfold span at eq
    unfold surplusH at prev ⊢
    omega
  have prev := loss n (vr.le.trans rn) le_rfl (fun k _ h => ex ⟨k,h⟩)
  obtain ⟨k,e,m⟩ := kick
  have due := catch70O p eq vr rn ⟨_,e.symm,m⟩ ab ag two rb rg
  have hg := height_run rn rg
  have mg := height_mono s (opp c) vr.le
  have g := high_three_window s v n (vr.le.trans rn) (fun k _ h => many k h)
  unfold surplusH at F prev due ⊢
  omega

#print axioms wait82O
#print axioms delay82O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Senior87.lean

```lean
import Cross87
import Delay82O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 2600000 in
theorem senior87 (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    Senior87 s n i j d := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := patternSurplus72O initial p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)

  have pay := both_runs39 rn le_rfl kick (idle_bounds s n j).2.2 ne pair
  have e := idle_run s n i
  unfold baseH at e
  have vn := vr.trans_le rn
  have widths := ageFloor70O pat eq
  have qv : 38 ≤ surplusH s v := by omega

  unfold r at pay
  have low : 2*(lastIdle s n i:ℤ)+2*surplusH s n+1 ≤ excess39 s n := by
    unfold surplusH excess39
    omega
  have ht := h_lo s (lastIdle s n i) i
  dsimp only [Senior87]
  refine ⟨low,by omega,?_⟩
  by_cases late : v < lastIdle s n i
  · have cm := height_mono s i late.le
    have mo := height_mono s (opp i) vn.le
    right; right; right
    rcases fourPairs71O pat.1 side ax with ⟨ei,ej,ed⟩|⟨ei,ej,ed⟩|⟨ei,ej,ed⟩|⟨ei,ej,ed⟩ <;> subst i j d
    · exact (late87 initial p pre pat eq tv q1 q2 qv late low).imp_right Or.inl
    · right;right;left
      have jh := (joint_heights39 pat).1
      have one : bonus x ≤ 1 := by unfold bonus;split <;> decide
      have rate := rate_from s (opp x) vn.le
      have ry := rate_from s y vn.le
      have ma := height_rate s v x
      unfold span at eq
      unfold surplusH at widths qv
      omega
    · right;right;right;left
      have ry := height_mono s y (show v+1 ≤ n by omega)
      have ac := pat.2.2.1
      unfold active at ac
      rw [(opp_facts y).2]
      refine ⟨by omega,by omega,?_,?_⟩
      · have axis := earlyCap71O s v pat.1
        have one : bonus x ≤ 1 := by unfold bonus; split <;> decide
        have joint := (joint_heights39 pat).1
        unfold span at eq
        unfold surplusH at qv
        omega
      exact passage87 pat eq qv
        ne ai aj pair old late many (by omega)
    right;right;right;right
    rw [(opp_facts y).2] at mo ⊢
    omega
  have ov := le_of_not_gt late
  have ac := (idle_bounds s n i).2.2 v ov vn
  obtain ⟨ei,ej,ed⟩ := orientation70O pat side ax ac
  subst i j d
  have cross := crossing87 pat eq tv vn.le
  have g := uninterrupted ov vn.le
  have ow := height_mono s (opp y) (tv.trans vn.le)
  by_cases young : t ≤ lastIdle s n y
  · right;right;left
    have start : lastIdle s n y ≤ lastIdle s v y := by
      by_contra! bad
      obtain ⟨k,eqk,idle⟩ := last_idle_step39 s n y (by omega)
      exact idle ((idle_bounds s v y).2.2 k (by omega) (by omega))
    have age := age50 pat eq
    have h := allSpan71O initial p pre y
    have a0 := height_mono s y young
    have c := (youngPrices71O initial p pre).2.2 _ _ _ pat.1
    have cash : 2*(lastIdle s n y:ℤ)+2*surplusH s v+2*surplusH s n+2 ≤ excess39 s n := by
      unfold surplusH at age ⊢
      unfold excess39
      unfold r at vr
      omega
    unfold span at h
    constructor
    · linarith only [age,cash,c,cross,a0,e,g,q1]
    refine ⟨by omega,by omega,?_⟩
    constructor
    · have run : ∀ k, v ≤ k → k < n → active s k y :=
        fun k l => (idle_bounds s n y).2.2 k (ov.trans l)
      have toll := delay82O pat eq vr rn kick many ai aj pair run rj
      have he := height_mono s (opp y) tv
      have ze := h_lo s v (opp y)
      omega
    constructor
    · linarith only [cash,h,q1,ow,a0,e]
    have run : ∀ k, v ≤ k → k < n → active s k y :=
      fun k l => (idle_bounds s n y).2.2 k (ov.trans l)
    have toll := delay82O pat eq vr rn kick many ai aj pair run rj
    have he := height_mono s (opp y) tv
    linarith only [cash,h,q1,a0,e,g,toll,he]
  have hit : active s t y := (idle_bounds s n y).2.2 t (le_of_not_ge young) (tv.trans_lt vn)
  have run : ∀ k, v ≤ k → k < n → active s k y :=
    fun k l => (idle_bounds s n y).2.2 k (ov.trans l)
  have toll := delay82O pat eq vr rn kick many ai aj pair run rj
  have he := height_mono s (opp y) tv
  have z := (tilt82O initial p pre pat.1 hit).1
  have g0 := uninterrupted (le_of_not_ge young) (tv.trans vn.le)
  have floor : 73 ≤ surplusH s n := by omega
  have h := flow80O initial p pre pat.1 hit
  dsimp only [Flow80O] at h
  rcases h with ⟨z1,_,z2,_⟩|⟨z1,_⟩
  · left; omega
  right;left
  unfold toll70O at z1
  unfold flank71O at cross
  omega

#print axioms senior87
theorem older87 (initial : Reached s 0) (few : (moves s n).card < 3)
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    Senior87 s n i j d := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  exact senior87 initial p clean many ne ai aj pair old side


#print axioms older87
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tariff86.lean

```lean
import Support70
import Young71O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n T : ℕ} {i : D}

/-- The two corner inequalities suffice for this bound in every direction. -/
theorem tariff86 (upper : T ≤ 1314) (bank : 320 ≤ excess39 s n)
    (slope : 3*(n:ℤ)+36 ≤ high s n) :
    (T:ℤ) ≤ 2*tension39 s n i + lastIdle s n i + 4*excess39 s n := by
  have e := side_high s n (show sides i (left i) (right i) from .inl ⟨rfl,rfl⟩)
  have l := earlyCap71O s n (show sides (left i) i (opp (right i)) by
    fin_cases i <;> unfold sides <;> decide)
  have r := earlyCap71O s n (show sides (right i) i (opp (left i)) by
    fin_cases i <;> unfold sides <;> decide)
  have h := idle_run s n i
  have g := h_lo s (lastIdle s n i) i
  have z := h_lo s n (opp i)
  unfold baseH at h
  unfold tension39
  unfold excess39 at bank ⊢
  omega

#print axioms tariff86
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price86.lean

```lean
import Tariff86
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v : ℕ} {j : D}

set_option maxHeartbeats 1400000 in
theorem price86 {T X : ℕ} (init : Align.Reached s 0)
    (bank : 320 ≤ excess39 s n) (price : FirstBill60 s n X) (upper : T ≤ 1314)
    (early : ∀ k < n, 3 ≤ (moves s k).card)
    (first : (moves s n).card < 3)
    (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (on : active s v j)
    (later : n < lastIdle s v j) :
    (T:ℤ) ≤ (v:ℤ) + 2*excess39 s v + excess39 s n + 1 := by
  by_contra! bad
  classical
  have ex : ∃ y, y ≤ v ∧ (moves s y).card < 3 ∧
      ∃ d, active s y d ∧ n < lastIdle s y d := ⟨v,le_rfl,few,j,on,later⟩
  let y := Nat.find ex
  obtain ⟨yv,small,j,jy,np⟩ : y ≤ v ∧ (moves s y).card < 3 ∧
      ∃ d, active s y d ∧ n < lastIdle s y d := Nat.find_spec ex
  let p := lastIdle s y j
  have py : p ≤ y := (idle_bounds s y j).1
  have no (k : ℕ) (ky : k < y) (f : (moves s k).card < 3)
      (d : D) (a : active s k d) : lastIdle s k d ≤ n :=
    le_of_not_gt fun e => Nat.find_min ex ky ⟨ky.le.trans yv,f,d,a,e⟩
  have dense (k : ℕ) (pk : p ≤ k) (ky : k < y) : 3 ≤ (moves s k).card := by
    by_contra! f
    have h := no k ky f j ((idle_bounds s y j).2.2 k pk ky)
    obtain ⟨z,e,g⟩ := last_idle_step39 s y j (show 0 < lastIdle s y j by omega)
    exact g ((idle_bounds s k j).2.2 z (by omega) (by unfold p at pk; omega))
  have cheap (d : D) (miss : ¬active s n d) :
      H s y d ≤ H s n d + excess39 s y - excess39 s n := by
    apply absent62 (by unfold p at py;omega) (fun k l h => two k l (h.le.trans yv)) _ miss
    intro k nk ky f i ai
    rcases nk.eq_or_lt with e|e
    · exact e.symm ▸ ai
    exact (idle_bounds s k i).2.2 n (no k ky f i ai) e
  have ny := np.le.trans py
  have late := ((Align.opening170 init).2 n early first).1
  have bill := restart60 first (fun k l h => two k l (h.trans yv)) small jy np
  unfold excess39 at bill bank bad
  have eq : (moves s y).card = 2 := le_antisymm (by omega) (two y (by omega) yv)
  obtain ⟨a,b,ab,r⟩ := card_eq_two.mp eq
  have activePair (i : D) : active s y i ↔ i = a ∨ i = b := by
    have z : i ∈ moves s y ↔ active s y i := by simp [moves]
    rw [←z,r]
    simp
  obtain ⟨i,ne,ai,pair⟩ : ∃ i, i ≠ j ∧ active s y i ∧ ∀ x, active s y x → x=i ∨ x=j := by
    rcases (activePair j).mp jy with ea|eb
    · exact ⟨b,by rw [ea];exact ab.symm,(activePair _).mpr (Or.inr rfl),
        fun x a' => ((activePair x).mp a').symm.imp_right (fun e => e.trans ea.symm)⟩
    exact ⟨a,by rw [eb];exact ab,(activePair _).mpr (Or.inl rfl),
      fun x a' => ((activePair x).mp a').imp_right (fun e => e.trans eb.symm)⟩
  obtain ⟨big,both⟩ := twoBills60 ne ai jy pair py
    (last_idle_step39 s y j (by omega)) (idle_bounds s y j).2.2
  have g := over_span (s:=s) np.le 2 (fun k l h => two k l (by omega))
  have h := high_three_window s p y py dense
  unfold p at h
  have w := over_span (s:=s) yv 2 (fun k l e => two k (by omega) e.le)
  have kick := last_idle_step39 s y j (show 0 < lastIdle s y j by omega)
  have age := age61 py kick (idle_bounds s y j).2.2 ne pair
  have hi := (idle_bounds s y i).2.2
  have step : lastIdle s y i ≤ n := by
    by_contra! after
    have three (k : ℕ) (pk : lastIdle s y i ≤ k) (ky : k < y) : 3 ≤ (moves s k).card := by
      by_contra! f
      have z0 := no k ky f i (hi k pk ky)
      obtain ⟨z,e,g⟩ := last_idle_step39 s y i (by omega)
      exact g ((idle_bounds s k i).2.2 z (by omega) (by omega))
    have before := over_span (s:=s) after.le 2 (fun k l h => two k l (by omega))
    have now := high_three_window s _ y (idle_bounds s y i).1 three
    omega
  have ni : n < y := np.trans_le py
  have main := hi n step ni
  have le : lastIdle s n i ≤ lastIdle s y i := by
    by_contra! e
    obtain ⟨k,eqk,off⟩ := last_idle_step39 s n i (by omega)
    have h1 := (idle_bounds s n i).1
    exact off (hi k (by omega) (by omega))
  have old := tariff86 (i:=i) upper bank price.1
  unfold tension39 excess39 at old
  have slope := (slope61 ne ai jy pair py kick (idle_bounds s y j).2.2).2
  have ln := height_rate s n (left i)
  have rn := height_rate s n (right i)
  have x' := rate_from s (left i) ny
  have z := rate_from s (right i) ny
  have full := height_run ny (fun k l h => hi k (step.trans l) h)
  have must : ¬active s n i ∨ ¬active s n (left i) ∨ ¬active s n (right i) := by
    by_contra! m
    obtain ⟨l,t,z⟩ := different i
    have sub : ({i,left i,right i} : Finset D) ⊆ moves s n := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      exact mem_filter.mpr ⟨mem_univ _,hx.elim (fun e => e.symm ▸ m.1)
        (fun r => r.elim (fun e => e.symm ▸ m.2.1) (fun e => e.symm ▸ m.2.2))⟩
    have size := card_le_card sub
    simp [Ne.symm l,Ne.symm t,z] at size
    omega
  have leftH := height_rate s y (left i)
  have rightH := height_rate s y (right i)
  rcases must.resolve_left (fun e => e main) with x|x
  · have := cheap _ x
    unfold excess39 at this
    omega
  have := cheap _ x
  unfold excess39 at this
  omega

#print axioms price86
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Support86.lean

```lean
import Price86

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u m T : ℕ} {i j d : D}

theorem no_restart86 {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (upper : T ≤ 1314)
    (floorN : 99 ≤ n)
    (first : (moves s n).card < 3) (uv : u ≤ v) (early0 : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+320 ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (act : active s v j)
    (bound : (lastIdle s v j:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u)
    (denseEnd : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card) (low : high s n - 2*(n:ℤ) + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < (T:ℤ)) :
    lastIdle s v j ≤ n := by
  classical
  by_contra! later
  let p := lastIdle s v j
  have np : n < p := later
  have ex : ∃ y, p ≤ y ∧ y ≤ v ∧ (moves s y).card < 3 :=
    ⟨v,(idle_bounds s v j).1,le_rfl,few⟩
  let y := Nat.find ex
  obtain ⟨py,yv,small⟩ : p ≤ y ∧ y ≤ v ∧ (moves s y).card < 3 := Nat.find_spec ex
  have dense : ∀ k, p ≤ k → k < y → 3 ≤ (moves s k).card := fun k pk ky =>
    le_of_not_gt fun h => Nat.find_min ex ky ⟨pk,ky.le.trans yv,h⟩
  have g := over_span (s:=s) np.le 2 (fun k l h => two k l (by omega))
  have h := high_three_window s p y py dense
  have w := over_span (s:=s) yv 2 (fun k l e => two k (by omega) e.le)
  have jy : active s y j := by
    rcases yv.eq_or_lt with e|e
    · exact e.symm ▸ act
    exact (idle_bounds s v j).2.2 y py e
  have still : n < lastIdle s y j := by
    obtain ⟨k,e,bad⟩ := last_idle_step39 s v j (show 0 < lastIdle s v j by omega)
    by_contra! z
    exact bad ((idle_bounds s y j).2.2 k (by omega) (by unfold p at py; omega))
  have z := price86 (T:=T) init (by unfold excess39;omega) price upper early0 first (fun k a b => two k a (b.trans yv)) small jy still
  unfold excess39 at z
  change (p:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u at bound
  have head : (n:ℤ)+1 ≤ (p:ℤ) := by omega
  have yu : y ≤ u := by
    by_contra! fail
    obtain ⟨i,shape⟩ := first_adjacent39 s n early0 first
    have shape' (x : D) (a : active s n x) : x=left i ∨ x=i := by
      have z : x ∈ moves s n := mem_filter.mpr ⟨mem_univ _,a⟩
      rw [shape] at z
      exact Or.symm (by simpa using z)
    have cap := thirdSpan54 (show sides i (left i) (right i) from Or.inl ⟨rfl,rfl⟩) shape'
    have axis := height_rate s n (right i)
    have opposite := height_rate s n (opp (right i))
    unfold span at cap
    have tail := high_three_window s y v yv (fun r l h => denseEnd r (fail.le.trans l) h)
    omega
  have extra := over_span (s:=s) yu 2 (fun k l e => two k (by omega) (by omega))
  have finalRun := high_three_window s u v uv denseEnd
  omega

theorem support86 {T : ℕ} {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (upper : T ≤ 1314)
    (first : (moves s n).card < 3) (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+320 ≤ high s n)
    (low : high s n - 2*(n:ℤ) + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < (T:ℤ)) :
    (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
  have eq : (moves s v).card = 2 := by
    have e : moves s v = {j,d} := by
      ext x
      simp only [moves,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      exact ⟨pair x,fun h => h.elim (fun e => e.symm ▸ aj) (fun e => e.symm ▸ ad)⟩
    rw [e,card_pair ne]
  have many (r : ℕ) (nr : n ≤ r) (rv : r ≤ v) : 2 ≤ (moves s r).card := by
    rcases rv.eq_or_lt with e|e
    · exact e.symm ▸ eq.ge
    rcases lt_or_ge r u with h|h
    · exact prior r (by omega) h
    exact le_trans (by decide) (dense r h e)
  have bill := both_runs39 uv vm kick run ne pair
  have bound := no_restart86 (u:=u) init price upper kn first uv early bank many (by omega) aj
    (by omega) dense (by omega) (by omega)
  have sep : ¬separated39 j d := by
    intro bad
    have b := old_lag39 (r:=lastIdle s v j) ne aj pair bad (idle_bounds s v j).1
      (bound.trans nu) uv (idle_bounds s v j).2.2 (Or.inr kick)
    exact (not_le_of_gt (dense_no_lag39 s j (fun k h => early k (h.trans_le bound)))) b
  refine ⟨?_,bound⟩
  rcases positions j d ne with e|e|e|⟨e,_⟩
  · exact (sep (Or.inl e)).elim
  · exact ⟨right j,Or.inl ⟨e,rfl⟩⟩
  · exact ⟨left j,Or.inr ⟨by rw [e];fin_cases d <;> decide,rfl⟩⟩
  exact (sep (Or.inr e)).elim

#print axioms no_restart86
#print axioms support86
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late87.lean

```lean
import Senior87
import Support86
import Switching70

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {u v m n : ℕ} {j d c : D}

def Inputs87 (s : Strategy) (B X : ℕ) : Prop :=
  ∀ n, (∀ k < n, 3 ≤ (moves s k).card) → (moves s n).card < 3 →
  (B:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+38 ≤ high s n ∧ FirstBill60 s n X

theorem pos87 {k : D} (ai : active s n d) (aj : active s n j)
    (pair : ∀ x, active s n x → x=d ∨ x=j)
    (ord : lastIdle s n d ≤ lastIdle s n j) (side : sides d j k) :
    0 < lastIdle s n j := by
  by_contra! fail
  have h := short60 ai aj pair (Nat.zero_le n)
    (fun z l => (idle_bounds s n d).2.2 z ((ord.trans fail).trans l))
    (fun z l => (idle_bounds s n j).2.2 z (fail.trans l)) side
  have z := side_high s 0 side
  have h1 := h_lo s 0 d
  have h2 := h_lo s 0 (opp d)
  have h3 := h_lo s 0 j
  have h4 := h_lo s 0 (opp j)
  unfold span at h
  omega

set_option maxHeartbeats 95000000 in
theorem lateCost87 {B X T : ℕ} (init : Reached s 0)
    (loB : 320 ≤ B) (supportB : 830 ≤ X) (top : T ≤ 1267)
    (price : Inputs87 s B X)
    (one : sole s m d)
    (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card) :
    (T:ℤ) ≤ (v:ℤ) + excess39 s v + (high s v + u - 3*(v:ℤ)) := by
  classical
  have op := opening170 init
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 op one uv vm kick run ne aj pair dense prior
  obtain ⟨bank,start,small⟩ := price n early two
  unfold excess39 at bank
  have b := over_span (s:=s) nu 2 (fun k l h => prior k (by omega) h)
  have g := high_three_window s u v uv dense
  obtain ⟨_,width⟩ := firstPair54 init early two
  by_contra! refute
  unfold excess39 at refute
  have low : 2*(high s v-2*(v:ℤ))+u ≤ (T:ℤ) - 1 := by omega
  have h0 : (320:ℤ) ≤ B := by omega
  have h1 : (830:ℤ) ≤ X := by omega
  have h2 : (T:ℤ) ≤ 1267 := by omega
  obtain ⟨⟨c,side⟩,pn⟩ : (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
    exact support86 (T:=T) init small (by omega) two one uv vm kick run ne aj ad pair dense prior kn nu early
        (by omega) (by omega) (by omega)
  let L := (high s v + u - 3*(v:ℤ)).toNat
  have eq : (L:ℤ) = high s v + u - 3*(v:ℤ) := by unfold L;omega
  obtain ⟨a1,a2,a3⟩ := late_constraints39 (L:=L) one uv vm kick run ne aj ad pair
    (by omega) side
  have nv := nu.trans uv
  have ne_run : ∀ k, n ≤ k → k < v → active s k j :=
    fun k l h => (idle_bounds s v j).2.2 k (pn.trans l) h
  have jn : active s n j := nv.eq_or_lt.elim (fun e => e.symm ▸ aj) (ne_run n le_rfl)
  have lo : 3*(n:ℤ) ≤ high s n := by
    have h := (positive39 s n (by omega) early).1
    unfold surplusH at h
    omega
  have sign_j : 0 ≤ bonus j := by unfold bonus;split <;> simp
  have grow := height_run nv ne_run
  have old := height_mono s (opp j) nv
  have many : ∀ r, n ≤ r → r < v → 2 ≤ (moves s r).card := by
    intro r l h
    rcases lt_or_ge r u with y|y
    · exact prior r (by omega) y
    exact le_trans (by decide) (dense r y h)
  have tmono := tension_stays39 nv ne_run
  have tight : high s n + H s n j - H s n d - H s n c - 2*n ≤ (v:ℤ) - u + 1 := by
    unfold tension39 at tmono
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨i,ni,ai,both⟩ := companion39 lo two jn
  have orient : i=d ∨ i=c := by
    obtain ⟨a,e⟩ := first_adjacent39 s n early two
    have x : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,ai⟩
    have y : j ∈ moves s n := mem_filter.mpr ⟨mem_univ _,jn⟩
    rw [e] at x y
    have h : ∀ a i : D, i ∈ ({a,left a} : Finset D) → j ∈ ({a,left a} : Finset D) →
        i ≠ j → i=d ∨ i=c := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
    exact h a i x y ni
  have jd := height_rate s n d
  have jc := height_rate s n c
  have qj := h_lo s n (opp j)
  have highL : high s n - 2*(n:ℤ) ≤ (L:ℤ) := by omega
  have oldd := height_mono s (opp d) nv
  have oldc := height_mono s (opp c) nv
  have sums := side_high s n side
  have sumv := side_high s v side

  have flip : sides j c d := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold sides <;> simp
  have hj := height_rate s n j
  have od := h_lo s n (opp d)
  have oc := h_lo s n (opp c)
  have lq : (L:ℤ) ≤ high s v - 2*(v:ℤ) := by omega
  have rateC := rate_from s c nv
  have runD := height_run uv (fun k l h => run k l (h.trans_le vm))
  have oldD := height_mono s d nu
  have kz := h_lo s v (opp j)
  have relD : sides d j (opp c) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  have relC : sides c j (opp d) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  have angD := earlyCap71O s n relD
  have angC := earlyCap71O s n relC
  unfold span at a1 a2
  rcases orient with e|e
  · subst i
    have transverse := thirdSpan54 side both
    unfold span at transverse

    have miss := switching70 nu uv many dense ne_run (c:=c) (by
      intro act
      have z1 : c ≠ d ∧ c ≠ j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      exact (both c act).elim z1.1 z1.2)
    unfold excess39 at miss
    have sw : H s v c - H s n c ≤ (high s v - 2*(v:ℤ)) - (high s n - 2*(n:ℤ)) ∨
        high s n + H s n j - H s n d - H s n c - 2*n ≤
          high s v + u - 3*(v:ℤ) - (high s n - 2*(n:ℤ)) + 1 := by
      rcases miss with h|h
      · exact Or.inl h
      right
      unfold tension39 at h
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

    rcases le_total (lastIdle s n j) (lastIdle s n d) with ord|ord
    · have pay := small.2 j d _ ni.symm jn ai (fun k h => (both k h).symm) ord side
      have fee := older87 init two early ni.symm jn ai (fun k h => (both k h).symm) ord side
      dsimp only [Senior87,surplusH,excess39] at fee
      have f0 := bank
      have f1 := bank
      have f2 := bank
      have f3 := bank
      have f4 := bank
      obtain ⟨sl,sr,cost⟩ := fee
      rcases cost with ⟨f0,f1,f⟩|⟨f0,f⟩|⟨f0,f1,f2,f3,f4,f⟩|⟨f0,f⟩|⟨f0,f1,f⟩|⟨f0,f⟩|⟨f0,f1,f2,f|f|f|f⟩|f
      all_goals rcases sw with cond|cond
      all_goals linarith only [h0,h1,h2,bank,start,sign_j,highL,lq,sums,sumv,eq,grow,runD,oldD,rateC,old,oldd,oldc,tight,a1,a2,a3,hj,jd,jc,angD,angC,qj,od,oc,kz,low,transverse,pay,f,f0,f1,sl,sr,f2,f3,f4,cond]
    have pay := small.2 d j _ ni ai jn both ord relD
    have w := width d j ni ai jn both ord
    unfold span at w
    obtain ⟨_,_,_,z⟩ := weighted_age40 op two early ni ai jn both ord relD
    unfold surplusH at z
    have slope := (slope61 ni ai jn both (idle_bounds s n j).1
      (last_idle_step39 s n j (pos87 ai jn both ord relD)) (idle_bounds s n j).2.2).2
    rw [adjSum71O s n relD] at slope
    rcases sw with cond|cond <;> linarith only [h0,h1,h2,bank,start,sign_j,highL,lq,sums,sumv,eq,grow,runD,oldD,rateC,old,oldd,oldc,tight,a1,a2,a3,hj,jd,jc,angD,angC,qj,od,oc,kz,low,transverse,pay,w,z,slope,cond]

  subst i
  have transverse := thirdSpan54 flip both
  unfold span at transverse

  rcases le_total (lastIdle s n j) (lastIdle s n c) with ord|ord
  · have pay := small.2 j c _ ni.symm jn ai (fun k h => (both k h).symm) ord flip
    have fee := older87 init two early ni.symm jn ai (fun k h => (both k h).symm) ord flip
    dsimp only [Senior87,surplusH,excess39] at fee
    have f0 := bank
    have f1 := bank
    have f2 := bank
    have f3 := bank
    have f4 := bank
    obtain ⟨sl,sr,cost⟩ := fee
    rcases cost with ⟨f0,f1,f⟩|⟨f0,f⟩|⟨f0,f1,f2,f3,f4,f⟩|⟨f0,f⟩|⟨f0,f1,f⟩|⟨f0,f⟩|⟨f0,f1,f2,f|f|f|f⟩|f
    all_goals linarith only [h0,h1,h2,bank,start,sign_j,highL,lq,sums,sumv,eq,grow,runD,oldD,rateC,old,oldd,oldc,tight,a1,a2,a3,hj,jd,jc,angD,angC,qj,od,oc,kz,low,transverse,pay,f,f0,f1,sl,sr,f2,f3,f4]
  have pay := small.2 c j _ ni ai jn both ord relC
  have w := width c j ni ai jn both ord
  unfold span at w
  obtain ⟨_,_,_,z⟩ := weighted_age40 op two early ni ai jn both ord relC
  unfold surplusH at z
  have slope := (slope61 ni ai jn both (idle_bounds s n j).1
    (last_idle_step39 s n j (pos87 ai jn both ord relC)) (idle_bounds s n j).2.2).2
  rw [adjSum71O s n relC] at slope
  linarith only [h0,h1,h2,bank,start,sign_j,highL,lq,sums,sumv,eq,grow,runD,oldD,rateC,old,oldd,oldc,tight,a1,a2,a3,hj,jd,jc,angD,angC,qj,od,oc,kz,low,transverse,pay,w,z,slope]


#print axioms lateCost87
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bank87.lean

```lean
import Late87

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {m n j : ℕ}

structure Opening87 (s : Strategy) (B X T : ℕ) : Prop where
  inputs : Inputs87 s B X
  lo : 320 ≤ B
  support : 830 ≤ X
  upper : T ≤ 1267

variable {B X T : ℕ}
theorem sole_floor87 {d : D} (raw : Stage39 s) (init : Align.Reached s 0) (bill : Opening87 s B X T) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) : (T:ℤ)+1 ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ := extract39 raw late many one
  have z := lateCost87 init bill.lo bill.support bill.upper bill.inputs one uv vm kick run ne aj ad pair dense prior
  have floor : 99 ≤ v := by
    have := both_runs39 uv vm kick run ne pair
    omega
  have g := over_span (s:=s) vm 2 (fun i l h => many i (by omega) h)
  have y := run_end39 (uv.trans vm) kick run one
  unfold excess39 at z
  omega

theorem sharp_boundary87 (raw : Stage39 s) (init : Align.Reached s 0) (bill : Opening87 s B X T)
    (stop : Contained (play s m)) :
    T+3 ≤ (rim (burn s m)).card := by
  obtain ⟨n,late,many,d,one⟩ := first_single39 raw stop
  have z := sole_floor87 raw init bill late many one
  have f := receipt54 stop n
  omega

theorem persistent87 (init : Align.Reached s 0) (raw : Stage39 s) (bill : Opening87 s B X T) (late : 99 ≤ n)
    (early : n+B ≤ T+1) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((B:ℤ) ≤ excess39 s n ∧
      ((T:ℤ)+1 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  have loB := bill.lo
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 (Align.opening170 init))
  | succ j h ih =>
    have step := high_step s j
    have paid : (B:ℤ) ≤ excess39 s j ∧
        ((T:ℤ)+1 ≤ high s j - (j:ℤ) ∨ ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card) ∨
        (∀ r < j+1, 3 ≤ (moves s r).card) := by
      rcases ih (by omega) with prev|prev
      · by_cases dense : 3 ≤ (moves s j).card
        · refine Or.inr ?_
          intro r hr
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with l|l
          · exact prev r l
          exact l.symm ▸ dense
        exact Or.inl ⟨(bill.inputs _ prev (lt_of_not_ge dense)).1,Or.inr
          (fun r _ l => le_trans (by decide) (prev r l))⟩
      exact Or.inl prev
    rcases paid with ⟨g,z⟩|all'
    · right
      unfold excess39 at *
      by_cases high : (T:ℤ)+1 ≤ high s j - (j:ℤ)
      · have c := (advance_quota (s:=s) (n:=j) (q:=1) (by omega) (by decide)).2
        exact ⟨by omega,Or.inl (by omega)⟩
      have prior := z.resolve_left high
      have two : 2 ≤ (moves s j).card := by
        by_contra! tiny
        have f := need_bound s j
        have x := total_bound s j
        unfold need at f
        obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (front s j univ).card by omega)
        obtain ⟨d,_,act⟩ := nonzero p hp
        apply high
        apply sole_floor87 raw init bill h prior (d:=d)
        refine ⟨act,?_⟩
        intro i a
        by_contra ne
        have large : 1 < (moves s j).card := one_lt_card.mpr
          ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩,d,mem_filter.mpr ⟨mem_univ _,act⟩,ne⟩
        omega
      refine ⟨by omega,Or.inr ?_⟩
      intro i hi hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|l
      · exact prior i hi l
      exact l.symm ▸ two
    exact Or.inl all'

theorem steady87 (init : Align.Reached s 0) (raw : Stage39 s) (bill : Opening87 s B X T) (late : 99 ≤ n)
    (early : n+B ≤ T+1) : min (n+18:ℤ) B ≤ excess39 s n := by
  rcases persistent87 init raw bill late early with dense|price
  · have h := (bridge91 raw).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1

#print axioms sole_floor87
#print axioms sharp_boundary87
#print axioms steady87
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem guards87 {B X T : ℕ} (openings : ∀ z, Reached z 0 → Opening87 z B X T)
    (stop : Contained (play s m)) : T+3 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (sharp_boundary87 (verified39 reached) reached (openings q reached) h).trans g

#print axioms guards87
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Angle82O.lean

```lean
import Delay82O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

/- At a critical split these five prices suffice to pay for any
one of the six possible third directions. -/
set_option maxHeartbeats 2000000 in
theorem angle82O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (s0 : 38 ≤ surplusH s v) (budget : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (width : 75 ≤ 2*surplusH s v + H s v (opp b) - ((v:ℤ) - H s v b))
    (row : 586 ≤ 4*(v:ℤ) + 5*surplusH s v + H s v (opp b) + H s v c + v - H s v a - 2*((v:ℤ)-H s v b) + 1)
    (oppY : 586 ≤ 4*(v:ℤ) + 6*surplusH s v + 2*H s v (opp b) - 2*((v:ℤ)-H s v b))
    (back : 586 ≤ 3*(v:ℤ) + 7*surplusH s v + 2*((v:ℤ)-H s v a) + 2*H s v c -
       2*((v:ℤ)-H s v b)) (x : D) :
    586 ≤ 4*(v:ℤ) + 4*surplusH s v + 4 +
      (v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3) := by
  have angle := earlyCap71O s v p.1
  have off := (joint_heights39 p).1
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  have sum := side_high s v p.1
  have A : H s v a + H s v (opp a) = v + surplusH s v ∧
      H s v b + H s v (opp c) + H s v c + H s v (opp b) = 2*(v:ℤ) := by
    unfold span at eq
    unfold surplusH;omega
  have e :
      (x=a ∧ sides x b c) ∨ (x=opp a ∧ sides x (opp c) (opp b)) ∨
      (x=b ∧ sides x a (opp c)) ∨ (x=opp c ∧ sides x b (opp a)) ∨
      (x=c ∧ sides x a (opp b)) ∨ (x=opp b ∧ sides x c (opp a)) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases x <;> unfold sides <;> decide
  have B : 2*surplusH s v + v - H s v a - ((v:ℤ)-H s v b) - 1 ≤ H s v (opp c) := by omega
  have C : 2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b) ≥ 75 := width
  rw [show v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3 =
      v + surplusH s v + H s v x - (H s v (left x) + H s v (right x)) - 3 by omega]
  rcases e with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;>
    rw [adjSum71O s v g,h] <;> omega

#print axioms angle82O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## LatePrices81O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Late81O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let V := 2*S + K - 2*f - 1
  let A := (t:ℤ) - H s t x
  let B := 5*V + 9*S + 4 - 2*f + A
  let P := 2*(4*V + 8*S + 2 - 2*f)
  let R := P + 3*(S + K - 2*f - 3)
  let U := P + 3*(2*S - f - 4)
  let N := 3*V + 6*S + 6
  267 ≤ 2*V + 2*S + 3 ∧
  ((797 ≤ N + 3*(V-f) + K ∧ 795 ≤ B ∧
  1602 ≤ R + 4*A + 6*H s t w ∧ 1596 ≤ U + 4*A + 6*H s t w ∧
  1634 ≤ R + 2*(V-S) + 6*H s t (opp y) ∧ 1669 ≤ U + 2*(V-S) + 6*H s t (opp y)) ∨
    (819 ≤ N + K + 3*H s t y + V - t ∧
     1591 ≤ N + H s t (opp y) + H s t w + 3*H s t (opp w) + t - H s t (opp x) + B ∧
     836 ≤ N + V - f + H s t (opp w) + 3*H s t w + A ∧
     868 ≤ N + V - f + H s t (opp w) + 3*H s t (opp y) + t - H s t (opp x)))

set_option maxHeartbeats 350000000 in
theorem latePrices81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Late81O s t a b c ∧
    Late81O s t b a (opp c) ∧
    Late81O s t (opp b) (opp a) c ∧
    Late81O s t c a (opp b) ∧
    Late81O s t (opp c) b (opp a) ∧
    Late81O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨⟨?_,.inl ⟨?_,?_,?_,?_,?_,?_⟩⟩,⟨?_,.inl ⟨?_,?_,?_,?_,?_,?_⟩⟩,⟨?_,.inr ⟨?_,?_,?_,?_⟩⟩,
    ⟨?_,.inl ⟨?_,?_,?_,?_,?_,?_⟩⟩,⟨?_,.inl ⟨?_,?_,?_,?_,?_,?_⟩⟩,⟨?_,.inr ⟨?_,?_,?_,?_⟩⟩⟩
  all_goals unfold flank71O surplusH
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals first | rw [(opp_facts c).2] | skip
  all_goals first | rw [(opp_facts b).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem lateSelected81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Late81O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := latePrices81O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms latePrices81O
#print axioms lateSelected81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## YoungPrices81O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 240000000 in
theorem youngPrices81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    ∀ x y w, sides x y w →
      1648 ≤ 27*surplusH s t + 9*H s t y + 5*flank71O s t x y w + 9 ∧
      1702 ≤ 30*surplusH s t + 9*H s t y + 6*H s t (opp y) + 2*flank71O s t x y w + 6 ∧
      833 ≤ 6*(t:ℤ) + 14*surplusH s t + 6 + 2*H s t y - H s t (opp w) - H s t x := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap ry sa
  unfold surplusH flank71O
  all_goals try
    intro x y w side
    rcases axes71O p.1 side with
      ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|
      ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩
    all_goals subst x y w
    all_goals try simp only [(opp_facts a).2,(opp_facts b).2,(opp_facts c).2]
    all_goals refine ⟨?_,?_,?_⟩
  all_goals rcases tr with aux|⟨aux,_,_,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]

#print axioms youngPrices81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair81O.lean

```lean
import YoungPrices81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- A single lower bound for the weighted charge, with no alternative. -/
def Pair81O (s : Strategy) (n : ℕ) (i j d : D) : Prop :=
  263 ≤ excess39 s n ∧
  791 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n

theorem lateYoung81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (q1 : surplusH s t ≤ surplusH s v)
    (tv : t ≤ v) (side : sides i j d) (ax : x=d ∨ x=opp d)
    (young : t ≤ lastIdle s v y) (start : Restart71O s n v i j d) :
    Pair81O s n i j d := by
  have age := age50 pat eq
  have floor := (youngPrices71O initial p prior).1
  have big := patternSurplus72O initial p prior
  obtain ⟨z,u,R,r,pay,_⟩ := start
  have sum : H s v i + H s v (opp i) + H s v j + H s v (opp j) = 2*(v:ℤ) := by
    have s1 := side_high s v side
    unfold span at eq
    rcases ax with h|h
    · rw [h] at eq; omega
    rw [h,(opp_facts d).2] at eq
    omega
  have rot : sides d i (opp j) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
  have price := (youngPrices81O initial p prior d i (opp j) rot).2.2
  rw [(opp_facts j).2] at price
  have hi := height_mono s i tv
  have hj := rate_from s j tv
  have hd := rate_from s d tv
  unfold Pair81O
  omega
#print axioms lateYoung81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## LatePass81O.lean

```lean
import LatePrices81O
import Pair81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 4200000 in
theorem lateFinal81O (pat : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ)) (tv : t ≤ v)
    (q : 37 ≤ surplusH s t) (q1 : surplusH s t ≤ surplusH s v)
    (old : lastIdle s v b < t) (side : sides i j d) (ax : a=d ∨ a=opp d)
    (price : Late81O s t a b c) (start : Restart71O s n v i j d) :
    Pair81O s n i j d := by
  have fr := height_rate s t b
  have hb := uninterrupted old.le tv
  have low := repeat50 pat tv eq old.le
  have ha := rate_from s a tv
  have hd := rate_from s (opp a) tv
  have mb := height_mono s b tv
  have mg := height_mono s (opp c) tv
  have mc := height_mono s c tv
  have me := height_mono s (opp b) tv
  have g := (joint_heights39 pat).1
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have sum := side_high s v pat.1
  have eq' : H s v a + H s v (opp a) = v + surplusH s v ∧
      H s v b + H s v (opp c) + H s v c + H s v (opp b) = 2*(v:ℤ) := by
    unfold span at eq
    unfold surplusH;omega
  dsimp only [Late81O,flank71O] at price
  obtain ⟨base,bills⟩ := price
  obtain ⟨bank,basic,R,r,pay,x,xi,xj,cost⟩ := start
  have v0 : 2*surplusH s t + H s t (opp b) + H s t c + t - H s t a -
      2*((t:ℤ)-H s t b) - 1 ≤ v := by
    linarith only [low,q1]
  have g0 : 2*surplusH s v + v - H s v a - ((t:ℤ)-H s t b) - 1 ≤ H s v (opp c) := by
    linarith only [eq'.1,g,one,hb]
  have paid : 1582 ≤ 2*(3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d +
      3*surplusH s n) := by
    rcases bills with ⟨p1,p2,p3,p4,p5,p6⟩|⟨k1,k2,k3,k4⟩
    · rcases fourPairs71O pat.1 side ax with
        ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩
      · subst i j d
        rw [(opp_facts c).2] at pay ⊢
        linarith only [p1,pay,v0,hb,q1,mc,me,ha,r]
      · subst i j d
        rw [(opp_facts c).2] at pay ⊢
        linarith only [p2,fr,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,r]
      · subst i j d
        have bound := triangleCases71O pat eq (by omega) xi xj cost
        rw [(opp_facts b).2] at pay ⊢
        rcases bound with e|e
        · linarith only [p3,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me]
        linarith only [p4,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc]
      · subst i j d
        have bound := triangleCases71O pat eq (by omega) xj xi cost
        rw [(opp_facts b).2] at pay ⊢
        rcases bound with e|e
        · linarith only [p5,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me]
        linarith only [p6,e,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,me]
    rcases fourPairs71O pat.1 side ax with
      ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩ <;> subst i j d
    · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    · rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
  unfold Pair81O
  refine ⟨?_,by omega⟩
  linarith only [base,bank,v0,q1]

#print axioms lateFinal81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## FlowPrices81O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Flow81O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let P := 11*S + 6*K + H s t (opp y) - 13*f - 3
  let G := 6*S + 2*K + 2*H s t (opp y) - 6*f - 1
  528 ≤ P ∧ 263 ≤ G ∧
  ((1585 ≤ 3*P + 2*K - 6*f ∧ 791 ≤ 3*G + K - 3*f) ∨
    (2373 ≤ 3*P + 2*K - 6*f + (12*S+3*f+6+K) ∧ 1582 ≤ 3*G + K - 3*f + (12*S+3*f+6+K)))

set_option maxHeartbeats 220000000 in
theorem flowPrices81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Flow81O s t a b c ∧
    Flow81O s t b a (opp c) ∧
    Flow81O s t (opp b) (opp a) c ∧
    Flow81O s t c a (opp b) ∧
    Flow81O s t (opp c) b (opp a) ∧
    Flow81O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨⟨?_,?_,.inl ⟨?_,?_⟩⟩,⟨?_,?_,.inl ⟨?_,?_⟩⟩,⟨?_,?_,.inr ⟨?_,?_⟩⟩,
    ⟨?_,?_,.inl ⟨?_,?_⟩⟩,⟨?_,?_,.inl ⟨?_,?_⟩⟩,⟨?_,?_,.inr ⟨?_,?_⟩⟩⟩
  all_goals unfold flank71O surplusH
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem flow81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Flow81O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := flowPrices81O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms flowPrices81O
#print axioms flow81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Young81O.lean

```lean
import Pair81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1200000 in
theorem youngMotion81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v)
    (q1 : surplusH s t ≤ surplusH s v)
    (speed : (v:ℤ) + 2*surplusH s v + lastIdle s v y + 2 ≤ excess39 s n)
    (young : t ≤ lastIdle s v y) (motion : Motion71O s n v v r x y w) :
    Pair81O s n y (opp w) x := by
  have age := age50 pat eq
  have run := idle_run s v y
  have pay := height_mono s y young
  unfold baseH at run
  have q := patternSurplus72O initial p prior
  obtain ⟨wage,w2,_⟩ := youngPrices81O initial p prior x y w pat.1
  have width := allSpan71O initial p prior y
  have h1 := h_lo s t (opp y)
  have cx := rate_from s x tv
  have ew := height_mono s w tv
  have et := height_mono s (opp y) tv
  have lv : flank71O s t x y w ≤ flank71O s v x y w := by unfold flank71O; omega
  have f0 := height_rate s v y
  dsimp only [Motion71O] at motion
  unfold span at width
  have bill : 791 ≤ 3*excess39 s n + flank71O s n x y w - 3*((v:ℤ)-H s v y) ∧
      263 ≤ excess39 s n := by
    rcases motion with ⟨f,l,basic,⟨u,z⟩|⟨u,z⟩⟩
    · constructor
      · linarith only [l,speed,u,wage,lv,age,run,pay,q1]
      linarith only [speed,f0,u,wage,lv,age,run,pay,q,q1]
    constructor
    · linarith only [z,w2,speed,l,lv,age,run,pay,q1,et]
    linarith only [z,width,age,run,pay,q,q1,et,h1]
  unfold Pair81O
  rw [(opp_facts w).2]
  have f := motion.1
  unfold flank71O surplusH excess39 at *
  omega

#print axioms youngMotion81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Common81O.lean

```lean
import FlowPrices81O
import Young81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1500000 in
theorem oldMotion81O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v) (vr : v < r)
    (q1 : surplusH s t ≤ surplusH s v)
    (old : lastIdle s v y < t) (hit : active s r (opp w))
    (motion : Motion71O s n v t r x y w) :
    Pair81O s n y (opp w) x := by
  have hit' : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ old.le h
  have z := flow81O initial p prior pat.1 hit'
  have hb := uninterrupted old.le tv
  have b := (ageFloor70O pat eq).1
  have low := repeat50 pat tv eq old.le
  have high := repeat60 pat tv eq old.le vr hit
  dsimp only [Motion71O,flank71O] at motion
  dsimp only [Flow81O,flank71O] at z
  unfold Pair81O
  rw [(opp_facts w).2]
  unfold surplusH at q1 low high b z motion ⊢
  unfold excess39 at motion ⊢
  rcases z with ⟨p1,p2,⟨p3,p4⟩|⟨p3,p4⟩⟩ <;>
    rcases motion with ⟨f,l,basic,⟨u,z⟩|⟨u,z⟩⟩ <;> omega

theorem common81O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v)
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp w))
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 37 ≤ surplusH s t)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (ab : active s n y) (ag : active s n (opp w))
    (two : ∀ i, active s n i → i=y ∨ i=opp w)
    (rb : ∀ k, v ≤ k → k < n → active s k y)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp w)) :
    Pair81O s n y (opp w) x := by
  have motion := motion71O pat eq tv vr rn kick many q q1 q2 ab ag two rb rg
  rcases le_or_gt t (lastIdle s v y) with young|old
  · have full := motion71O pat eq le_rfl vr rn kick many (q.trans q1) le_rfl q2 ab ag two rb rg
    have missed : lastIdle s v y ≤ lastIdle s n y := by
      have early := (idle_bounds s v y).1
      by_contra! bad
      obtain ⟨k,e,h⟩ := last_idle_step39 s v y (by omega)
      exact h ((idle_bounds s n y).2.2 k (by omega) (by omega))
    have ne : y ≠ opp w := by
      rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
    have paid := both_runs39 rn le_rfl kick rg ne two
    have speed : (v:ℤ) + 2*surplusH s v + lastIdle s v y + 2 ≤ excess39 s n := by
      unfold surplusH at q2 ⊢
      unfold excess39
      omega
    exact youngMotion81O initial p pre pat eq tv q1 speed young full
  have hit : active s r (opp w) := by
    rcases rn.eq_or_lt with h|h
    · rwa [h]
    exact rg _ le_rfl h
  exact oldMotion81O initial p pre pat eq tv vr q1 old hit motion

#print axioms oldMotion81O
#print axioms common81O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Package81O.lean

```lean
import LatePass81O
import Common81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem pair81O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    Pair81O s n i j d := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := (prices61 initial p pre).2.2.2.2.2.2.1
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  by_cases late : v < lastIdle s n i
  · have start := restart71O eq side ax ne ai aj pair old late many (by omega) q2
    rcases le_or_gt t (lastIdle s v y) with young|ancient
    · exact lateYoung81O initial p pre pat eq q1 tv side ax young start
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    have price := lateSelected81O initial p pre pat.1 hit
    exact lateFinal81O pat eq tv q q1 ancient side ax price start
  have run : ∀ k, v ≤ k → k < n → active s k i :=
    fun k h => (idle_bounds s n i).2.2 k ((le_of_not_gt late).trans h)
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (run v le_rfl (vr.trans_le rn))
  subst i j d
  exact common81O initial p pre pat eq tv vr rn kick many q q1 q2 ai aj pair run rj

def Strong81O (s : Strategy) (n : ℕ) : Prop :=
  (263:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+38 ≤ high s n ∧ FirstBill60 s n 788

def Package81O (s : Strategy) : Prop :=
  ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong81O s r

theorem haul81O (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    263 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair81O (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩)).1
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair81O init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side).1

theorem package81O (init : Reached s 0) : Package81O s := by
  intro n many few
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have count := haul81O init p clean many few
  have q := patternSurplus72O init p clean
  unfold surplusH at q
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  refine ⟨count,by omega,by omega,?_⟩
  intro i j d ne ai aj pair old side
  exact (pair81O init p clean many ne ai aj pair old side).2

#print axioms pair81O
#print axioms haul81O
#print axioms package81O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Third84O.lean

```lean
import Angle82O
import TiltPrices82O
import Package81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

/- At the first triple the neighbor opposite a sparse mover is idle.
If the other neighbor advances, x was already active at the split. -/
set_option maxHeartbeats 5800000 in
theorem third84O (pat : pattern s v a b c) (ax : a=d ∨ a=opp d)
    (side : sides i j d) (xi : x ≠ i) (xj : x ≠ j)
    (vz : v < z) (zn : z ≤ n) (act : active s z x)
    (tri : ∀ k, active s z k → k=i ∨ k=j ∨ k=x)
    (lo : v + surplusH s v + 2 ≤ 2*((front s z {x}).card : ℤ)) :
    let T := v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3
    T + 2 ≤ 2*((z:ℤ)-v) ∧ T + 2 ≤
      (z:ℤ)-v + (H s n (opp i)-H s v (opp i)) + (H s n (opp j)-H s v (opp j)) := by
  have near : ((left x = opp i ∨ left x = opp j) ∧ left x ≠ i ∧ left x ≠ j ∧ left x ≠ x ∧
      ((right x ≠ i ∧ right x ≠ j ∧ right x ≠ x) ∨ x=d ∨ x=opp d)) ∨
      ((right x = opp i ∨ right x = opp j) ∧ right x ≠ i ∧ right x ≠ j ∧ right x ≠ x ∧
      ((left x ≠ i ∧ left x ≠ j ∧ left x ≠ x) ∨ x=d ∨ x=opp d)) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert xi xj <;> fin_cases x <;> fin_cases i <;> decide
  have idle (k : D) (u : k ≠ i) (w : k ≠ j) (q : k ≠ x) : H s (z+1) k ≤ H s z k := by
    have off : ¬active s z k := fun h => by rcases tri k h with h|h|h <;> contradiction
    unfold active at off
    have := height_change s z k
    omega
  have axon (on : x=d ∨ x=opp d) : H s v x + 1 ≤ H s z x := by
    have hit : active s v x := by
      have h : x=a ∨ x=opp a := by
        rcases ax with ha|ha <;> rcases on with hx|hx <;> simp only [ha,hx,(opp_facts d).2] <;> simp
      rcases h with h|h
      · rw [h]; exact pat.2.1
      rw [h];exact pat.2.2.2.1
    have := height_mono s x (show v+1 ≤ z by omega)
    unfold active at hit
    omega
  have li := height_mono s (opp i) zn
  have lj := height_mono s (opp j) zn
  have mi := height_mono s (opp i) (vz.le.trans zn)
  have mj := height_mono s (opp j) (vz.le.trans zn)
  have f := fresh_capacity act
  have up : 2*M s (z+1) (left x) - bonus (left x) ≤ H s (z+1) (left x) := short_step _ _ _
  have dn : 2*M s (z+1) (right x) - bonus (right x) ≤ H s (z+1) (right x) := short_step _ _ _
  have l := rate_from s (left x) (show v ≤ z+1 by omega)
  have r := rate_from s (right x) (show v ≤ z+1 by omega)
  have l' := rate_from s (left x) vz.le
  have r' := rate_from s (right x) vz.le
  have g := height_mono s x vz.le
  have b := bonus_upper s z x
  have sg : bonus (left x)+bonus (right x)+2*bonus x=2 ∧ 0 ≤ bonus x := by
    fin_cases x <;> decide
  dsimp only
  rcases near with ⟨h,e1,e2,e3,h'⟩|⟨h,e1,e2,e3,h'⟩
  · have quiet := idle _ e1 e2 e3
    have l0 : H s z (left x) - H s v (left x) ≤ H s n (opp i)-H s v (opp i) + (H s n (opp j)-H s v (opp j)) := by
      rcases h with h|h <;> rw [h] <;> omega
    rcases h' with ⟨a1,a2,a3⟩|on
    · have := idle _ a1 a2 a3; omega
    have := axon on; omega
  have quiet := idle _ e1 e2 e3
  have r0 : H s z (right x) - H s v (right x) ≤ H s n (opp i)-H s v (opp i) + (H s n (opp j)-H s v (opp j)) := by
    rcases h with h|h <;> rw [h] <;> omega
  rcases h' with ⟨a1,a2,a3⟩|on
  · have := idle _ a1 a2 a3; omega
  have := axon on; omega

theorem waitThird84O (pat : pattern s v a b c) (ax : a=d ∨ a=opp d) (side : sides i j d) (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 0 ≤ surplusH s v) :
    ∃ x, x ≠ i ∧ x ≠ j ∧
      v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3 + 2 ≤
        2*((lastIdle s n j:ℤ)-v + surplusH s n - surplusH s v) ∧
      4 + 2*(v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3) ≤
        3*((lastIdle s n j:ℤ)-v + surplusH s n - surplusH s v) +
          (H s n (opp i)-H s v (opp i)) + (H s n (opp j)-H s v (opp j)) := by
  classical
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have vr : v < r := late.trans_le old
  have few : (moves s n).card < 4 := by
    have sub : moves s n ⊆ {i,j} := by
      intro w h
      simpa using two _ (mem_filter.mp h).2
    have := card_le_card sub
    simp [ne] at this
    omega
  have ex : ∃ k, r ≤ k ∧ (moves s k).card < 4 := ⟨n,rn,few⟩
  let z := Nat.find ex
  obtain ⟨rz,tiny⟩ : r ≤ z ∧ (moves s z).card < 4 := Nat.find_spec ex
  have zn : z ≤ n := Nat.find_min' ex ⟨rn,few⟩
  have zi : active s z i := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n i).2.2 _ (old.trans rz) h
  have zj : active s z j := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n j).2.2 _ rz h
  have vi := late.trans_le (idleTrack71O (last_idle_step39 s n i (by omega)) (old.trans rz))
  have rj := idleTrack71O (last_idle_step39 s n j (by omega)) rz
  have qr := high_three_window s v r vr.le (fun k _ h => many _ (h.trans_le rn))
  have qn := high_three_window s z n zn (fun k _ h => many k h)
  have qz := preFour71O (s:=s) rz (fun k l h =>
    le_of_not_gt (fun bad => Nat.find_min ex h ⟨l,bad⟩))
  have window : surplusH s v + z ≤ surplusH s z + r := by
    unfold surplusH at qz ⊢
    omega
  obtain ⟨x,xi,xj,on,low⟩ := third71O ne zi zj vi rj q window tiny
  have tri (k : D) (hit : active s z k) : k=i ∨ k=j ∨ k=x := by
    by_contra! bad
    have sub : {k,i,j,x} ⊆ moves s z := by
      intro d h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [moves] <;> assumption
    have big := card_le_card sub
    have size : ({k,i,j,x} : Finset D).card = 4 := by
      simp [bad.1,bad.2.1,bad.2.2,ne,Ne.symm xi,Ne.symm xj]
    omega
  have p := third84O pat ax side xi xj (vr.trans_le rz) zn on tri low
  refine ⟨x,xi,xj,?_⟩
  unfold surplusH at window p ⊢
  unfold r at window
  omega

#print axioms third84O
#print axioms waitThird84O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Charge85O.lean

```lean
import Third84O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

noncomputable def debt85O (s : Strategy) (v : ℕ) (x : D) :=
  v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3

/-- Use each choice of the two paid directions at the same triple. -/
theorem charge85O (ne : i ≠ j) (xi : x ≠ i) (xj : x ≠ j)
    (act : active s z x)
    (tri : ∀ y, active s z y → y=i ∨ y=j ∨ y=x)
    (qz : surplusH s v + z ≤ surplusH s z + r) :
    debt85O s v x + (H s z x - H s v x) ≤
      (H s z (left x)-H s v (left x)) + (H s z (right x)-H s v (right x))
      + v + 1 + r - lastIdle s z i - lastIdle s z j := by
  obtain ⟨c,out,out'⟩ : ∃ c : D, c ∉ ({i,j} : Finset D) ∧ opp c ∉ ({i,j} : Finset D) := by
    fin_cases i <;> fin_cases j <;> decide
  have cost := paid_need s z {i,j} {x} out out' (by simp [xi,xj])
    (fun y hit => by rcases tri y hit with h|h|h <;> simp [h])
  rw [sum_pair ne,mass,sum_pair ne] at cost
  have p := need_pair s z ne
  have p1 := lower_bill s z i
  have p2 := lower_bill s z j
  have g1 := idle_run s z i
  have g2 := idle_run s z j
  have f := fresh_capacity act
  have up : 2*M s (z+1) (left x) - bonus (left x) ≤ H s (z+1) (left x) := short_step _ _ _
  have dn : 2*M s (z+1) (right x) - bonus (right x) ≤ H s (z+1) (right x) := short_step _ _ _
  have l := height_change s z (left x)
  have u := height_change s z (right x)
  have b := bonus_upper s z x
  have sg : bonus (left x)+bonus (right x)+2*bonus x=2 ∧ 0 ≤ bonus x := by
    fin_cases x <;> decide
  unfold debt85O
  unfold surplusH at qz ⊢
  omega

theorem allThree85O (ne : i ≠ j) (xi : x ≠ i) (xj : x ≠ j)
    (tri : ∀ y, active s z y → y=i ∨ y=j ∨ y=x)
    (out : d ∉ ({i,j,x} : Finset D)) (out' : opp d ∉ ({i,j,x} : Finset D)) :
    high s z + lastIdle s z i + lastIdle s z j + lastIdle s z x ≤ 5*(z:ℤ) := by
  have cost := paid_need s z {i,j,x} ∅ out out' (by simp)
    (fun y hit => by rcases tri y hit with h|h|h <;> simp [h])
  have empty : front s z ∅ = ∅ := by simp [front]
  have sep : i ∉ ({j,x} : Finset D) := by simp [ne,Ne.symm xi]
  rw [empty,card_empty,sum_insert sep,sum_pair (Ne.symm xj),mass,sum_insert sep,sum_pair (Ne.symm xj)] at cost
  have p := need_pair s z ne
  have p1 := lower_bill s z i
  have p2 := lower_bill s z j
  have p3 := lower_bill s z x
  have g1 := idle_run s z i
  have g2 := idle_run s z j
  have g3 := idle_run s z x
  have up : 2*M s z x - bonus x ≤ H s z x := short_step _ _ _
  omega

/- The projections apply to the three active directions at the crossing,
with a separate bound on its two opposite ones. -/
set_option maxHeartbeats 2700000 in
theorem cut85O (pat : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (big : 38 ≤ surplusH s v) (_total : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (width : 75 ≤ 2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (back : 586 ≤ 3*(v:ℤ) + 7*surplusH s v + 2*((v:ℤ)-H s v a) + 2*H s v c -
       2*((v:ℤ)-H s v b))
    (bill : 320 ≤ 3*(2*surplusH s v + H s v (opp b) + H s v c + v - H s v a -
        2*((v:ℤ)-H s v b) - 1) + surplusH s v) (x : D) :
    (active s v x → 320 ≤ 2*((v:ℤ)+surplusH s v)+2+debt85O s v x) ∧
    (x=a ∨ x=opp a → 1280 ≤ 9*((v:ℤ)+surplusH s v)+2+debt85O s v x) := by
  have sa : sides (opp a) (opp c) (opp b) := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have sb : sides b a (opp c) := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have al := adjSum71O s v pat.1
  have bl := adjSum71O s v sb
  have dl := adjSum71O s v sa
  have j := (joint_heights39 pat).1
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have sum := side_high s v pat.1
  unfold span at eq
  unfold debt85O
  unfold surplusH at big _total width back bill ⊢
  constructor
  · intro hit
    rcases pat.2.2.2.2 _ hit with e|e|e <;> rw [e] <;> omega
  rintro (e|e) <;> rw [e] <;> omega

#print axioms charge85O
#print axioms allThree85O
#print axioms cut85O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Wait87O.lean

```lean
import Charge85O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 3000000 in
theorem wait87O (ax : a=d ∨ a=opp d) (side : sides i j d) (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 0 ≤ surplusH s v)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (cut : ∀ x, (active s v x → 54 ≤ debt85O s v x) ∧
      (x=a ∨ x=opp a → 92 ≤ debt85O s v x)) :
    54 ≤ (lastIdle s n j:ℤ) - v + surplusH s n - surplusH s v := by
  classical
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have vr : v < r := late.trans_le old
  have few : (moves s n).card < 4 := by
    have sub : moves s n ⊆ {i,j} := by
      intro w h
      simpa using two _ (mem_filter.mp h).2
    have := card_le_card sub
    simp [ne] at this
    omega
  have ex : ∃ k, r ≤ k ∧ (moves s k).card < 4 := ⟨n,rn,few⟩
  let z := Nat.find ex
  obtain ⟨rz,tiny⟩ : r ≤ z ∧ (moves s z).card < 4 := Nat.find_spec ex
  have zn : z ≤ n := Nat.find_min' ex ⟨rn,few⟩
  have zi : active s z i := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n i).2.2 _ (old.trans rz) h
  have zj : active s z j := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n j).2.2 _ rz h
  have vi := late.trans_le (idleTrack71O (last_idle_step39 s n i (by omega)) (old.trans rz))
  have rj := idleTrack71O (last_idle_step39 s n j (by omega)) rz
  have qr := high_three_window s v r vr.le (fun k _ h => many _ (h.trans_le rn))
  have qn := high_three_window s z n zn (fun k _ h => many k h)
  have qz := preFour71O (s:=s) rz (fun k l h =>
    le_of_not_gt (fun bad => Nat.find_min ex h ⟨l,bad⟩))
  have window : surplusH s v + z ≤ surplusH s z + r := by
    unfold surplusH at qz ⊢
    omega
  obtain ⟨x,xi,xj,on,low⟩ := third71O ne zi zj vi rj q window tiny
  have tri (k : D) (hit : active s z k) : k=i ∨ k=j ∨ k=x := by
    by_contra! bad
    have sub : {k,i,j,x} ⊆ moves s z := by
      intro d h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [moves] <;> assumption
    have big := card_le_card sub
    have size : ({k,i,j,x} : Finset D).card = 4 := by
      simp [bad.1,bad.2.1,bad.2.2,ne,Ne.symm xi,Ne.symm xj]
    omega
  have vz := vr.trans_le rz
  have cover : (z:ℤ)-v ≤ (lastIdle s n j:ℤ)-v + surplusH s n - surplusH s v := by
    unfold surplusH at window ⊢
    unfold r at window
    omega
  have charge := charge85O ne xi xj on tri window
  have l := rate_from s (left x) vz.le
  have u := rate_from s (right x) vz.le
  by_cases vx : v < lastIdle s z x
  · by_cases line : x=d ∨ x=opp d
    · have h : x=a ∨ x=opp a := by
        rcases ax with ha|ha <;> rcases line with hx|hx <;> simp only [ha,hx,(opp_facts d).2] <;> simp
      have big := (cut x).2 h
      have hi := charge85O xj xi.symm ne zi
        (fun k hit => by rcases tri k hit with e|e|e <;> simp [e]) window
      have hj := charge85O xi xj.symm ne.symm zj
        (fun k hit => by rcases tri k hit with e|e|e <;> simp [e]) window
      have e : sides j i (opp d) := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
      have iz := adjSum71O s z side
      have jz := adjSum71O s z e
      have axis : H s v d + H s v (opp d) = v + surplusH s v := by
        unfold span at eq
        unfold surplusH
        rcases ax with h|h
        · rw [h] at eq; omega
        rw [h,(opp_facts d).2] at eq
        omega
      have dd := rate_from s d vz.le
      have de := rate_from s (opp d) vz.le
      have run := idle_run s z x
      unfold baseH at run
      have xm := height_mono s x vx.le
      unfold debt85O at hi hj
      omega
    have out : d ∉ ({i,j,x} : Finset D) ∧ opp d ∉ ({i,j,x} : Finset D) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert line <;> fin_cases i <;> fin_cases x <;> decide
    have all := allThree85O ne xi xj tri out.1 out.2
    unfold surplusH at total window cover ⊢
    omega
  have hit := (idle_bounds s z x).2.2 _ (le_of_not_gt vx) vz
  have big := (cut x).1 hit
  have run := uninterrupted (le_of_not_gt vx) vz.le
  omega

#print axioms wait87O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cut87O.lean

```lean
import Charge85O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 2700000 in
theorem cut87O (pat : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (big : 38 ≤ surplusH s v)
    (width : 75 ≤ 2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (back : 92 ≤ 2*surplusH s v + v - H s v a + H s v c - ((v:ℤ)-H s v b) - 3)
    (bill : 54 ≤ surplusH s v + H s v (opp b) + H s v c + v - H s v a -
        2*((v:ℤ)-H s v b) - 3) (x : D) :
    (active s v x → 54 ≤ debt85O s v x) ∧
    (x=a ∨ x=opp a → 92 ≤ debt85O s v x) := by
  have sa : sides (opp a) (opp c) (opp b) := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have sb : sides b a (opp c) := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have al := adjSum71O s v pat.1
  have bl := adjSum71O s v sb
  have dl := adjSum71O s v sa
  have j := (joint_heights39 pat).1
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have sum := side_high s v pat.1
  unfold span at eq
  unfold debt85O
  unfold surplusH at big width back bill ⊢
  constructor
  · intro hit
    rcases pat.2.2.2.2 _ hit with e|e|e <;> rw [e] <;> omega
  rintro (e|e) <;> rw [e] <;> omega

#print axioms cut87O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Terms87O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Terms87O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let V := 2*S + K - 2*f - 1
  let G := 4*V + 8*S + 2 - 2*f
  54 ≤ S + K - 2*f - 3 ∧
  92 ≤ 2*S + (t:ℤ) - H s t x + H s t w - f - 3 ∧
  720 ≤ G + 2*((t:ℤ)-H s t x) + 3*H s t w ∧
  736 ≤ G + V - S + 3*H s t (opp y)

set_option maxHeartbeats 220000000 in
theorem termsPrices87O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Terms87O s t a b c ∧
    Terms87O s t b a (opp c) ∧
    Terms87O s t (opp b) (opp a) c ∧
    Terms87O s t c a (opp b) ∧
    Terms87O s t (opp c) b (opp a) ∧
    Terms87O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp only [flank71O, surplusH]
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem terms87O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Terms87O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := termsPrices87O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms termsPrices87O
#print axioms terms87O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Advance83O.lean

```lean
import Delay82O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c i j x y w : D}

/- The first triple forces growth opposite the younger mover or
a shortfall in its partner direction. The last pair needs that
growth to be paid back by misses of the younger mover. -/
set_option maxHeartbeats 1900000 in
theorem advance83O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c)) :
    (37 ≤ surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b)) →
    r + 2*surplusH s v + (H s v (opp a) + H s v b - H s v (opp c)) +
      2*(surplusH s n - surplusH s v) + H s v (opp b) - ((v:ℤ)-H s v b) ≤ excess39 s n := by
  intro strong
  classical
  have sum := side_high s v p.1
  have edge := earlyCap71O s v p.1
  have vn := vr.le.trans rn
  have side : sides b (opp c) a := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have short := short60 ab ag two le_rfl (fun k l h => rb _ (vn.trans l) h)
    (fun k l h => rg _ (rn.trans l) h) side
  have pay := twoCharge70O p.1 rn (by obtain ⟨k,e,off⟩ := kick; exact ⟨k,e.symm,off⟩) ab ag two
  have hn := side_high s n p.1
  have bn := height_run vn rb
  have gn := height_run rn rg
  have me := height_mono s (opp b) vn
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  let ok := fun z => v ≤ z ∧ z < n ∧ active s z a ∧ active s z (opp c) ∧
    ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c
  have loss (z : ℕ) (vz : v ≤ z) (zn : z ≤ n) (prior : ∀ k < z, ¬ok k) :=
    wait82O p.1 vz (fun k h => many _ (h.trans_le zn))
      (fun k l f => rb _ l (f.trans_le zn))
      (fun k l f act hit e => prior _ f ⟨l,f.trans_le zn,act,hit,e⟩)
  by_cases ex : ∃ z, ok z
  · let z := Nat.find ex
    obtain ⟨vz,zn,aa,gg,tri⟩ := (show ok z from Nat.find_spec ex)
    have prev := loss z vz zn.le (fun _ h => Nat.find_min ex h)
    let m := lastIdle s z (opp c)
    have vm : v < m := by
      by_contra! small
      exact (pat_quiet p).2.1 (by
        rcases vz.eq_or_lt with e|e
        · rwa [e]
        exact (idle_bounds s z (opp c)).2.2 _ small e)
    have mz : m ≤ z := (idle_bounds s z (opp c)).1
    obtain ⟨k,h,off⟩ := last_idle_step39 s z (opp c) (show 0 < m by omega)
    have missed : ∃ u, u+1=m ∧ ¬active s u (opp c) := ⟨k,h.symm,off⟩
    have bz := rb _ vz zn
    have hb := height_run (s:=s) (d:=b) vz (fun k l f => rb _ l (f.trans zn))
    have hg := uninterrupted (d:=opp c) (s:=s) (t:=z) (r:=m) le_rfl mz
    have charge := threeCharge70O p.1 mz missed aa bz tri
    have sz := side_high s z p.1
    have mc := height_mono s c zn.le
    have az := rate_from s a zn.le
    unfold span at eq short
    unfold surplusH at prev ⊢
    unfold excess39
    omega
  have prev := loss n vn le_rfl (fun k _ h => ex ⟨k,h⟩)
  have mg := height_mono s (opp c) vr.le
  unfold span at eq
  unfold surplusH at strong prev
  omega

#print axioms advance83O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Advance86O.lean

```lean
import Advance83O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c i j x y w : D}

/- At the first triple, either a has restarted and double charging
forces surplus, or it ran throughout and forces the other run to start late. -/
set_option maxHeartbeats 1900000 in
theorem advance86O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c)) :
    (37 ≤ surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b)) →
    (v + surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b) + 1 ≤ r ∨
    H s v (opp a) + H s v b - H s v (opp c) - 1 ≤ surplusH s n - surplusH s v) := by
  intro strong
  classical
  have sum := side_high s v p.1
  have edge := earlyCap71O s v p.1
  have vn := vr.le.trans rn
  have side : sides b (opp c) a := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have short := short60 ab ag two le_rfl (fun k l h => rb _ (vn.trans l) h)
    (fun k l h => rg _ (rn.trans l) h) side
  have pay := twoCharge70O p.1 rn (by obtain ⟨k,e,off⟩ := kick; exact ⟨k,e.symm,off⟩) ab ag two
  have hn := side_high s n p.1
  have bn := height_run vn rb
  have gn := height_run rn rg
  have me := height_mono s (opp b) vn
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  let ok := fun z => v ≤ z ∧ z < n ∧ active s z a ∧ active s z (opp c) ∧
    ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c
  have loss (z : ℕ) (vz : v ≤ z) (zn : z ≤ n) (prior : ∀ k < z, ¬ok k) :=
    wait82O p.1 vz (fun k h => many _ (h.trans_le zn))
      (fun k l f => rb _ l (f.trans_le zn))
      (fun k l f act hit e => prior _ f ⟨l,f.trans_le zn,act,hit,e⟩)
  by_cases ex : ∃ z, ok z
  · let z := Nat.find ex
    obtain ⟨vz,zn,aa,gg,tri⟩ := (show ok z from Nat.find_spec ex)
    have prev := loss z vz zn.le (fun _ h => Nat.find_min ex h)
    let m := lastIdle s z (opp c)
    have vm : v < m := by
      by_contra! small
      exact (pat_quiet p).2.1 (by
        rcases vz.eq_or_lt with e|e
        · rwa [e]
        exact (idle_bounds s z (opp c)).2.2 _ small e)
    have mz : m ≤ z := (idle_bounds s z (opp c)).1
    obtain ⟨k,h,off⟩ := last_idle_step39 s z (opp c) (show 0 < m by omega)
    have missed : ∃ u, u+1=m ∧ ¬active s u (opp c) := ⟨k,h.symm,off⟩
    have bz := rb _ vz zn
    have hb := height_run (s:=s) (d:=b) vz (fun k l f => rb _ l (f.trans zn))
    have hg := uninterrupted (d:=opp c) (s:=s) (t:=z) (r:=m) le_rfl mz
    have charge := threeCharge70O p.1 mz missed aa bz tri
    have sz := side_high s z p.1
    have mc := height_mono s c zn.le
    have mg := height_mono s (opp c) vr.le
    by_cases hit : v < lastIdle s z a
    · right
      have q2 := high_three_window s z n zn.le (fun k _ h => many k h)
      have mono := height_mono s (opp c) vm.le
      have due := double71O p.1 mz missed aa bz gg tri
      have go := p.2.1
      have pa := height_mono s a (show v+1 ≤ lastIdle s z a by omega)
      unfold span at eq
      unfold baseH at due
      unfold active at go
      unfold surplusH at prev ⊢
      omega
    left
    have run := uninterrupted (le_of_not_gt hit) vz
    unfold span at eq short
    unfold surplusH at prev ⊢
    omega
  have prev := loss n vn le_rfl (fun k _ h => ex ⟨k,h⟩)
  have mg := height_mono s (opp c) vr.le
  unfold span at eq
  unfold surplusH at strong prev
  omega

#print axioms advance86O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Swing86O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Swing86O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let V := 2*S + K - 2*f - 1
  334 ≤ 2*V + 4*S + 4*H s t (opp y) - 4*f - 2 ∧
  340 ≤ 4*V - S + H s t (opp y) - f + 3

set_option maxHeartbeats 220000000 in
theorem swingPrices86O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Swing86O s t a b c ∧
    Swing86O s t b a (opp c) ∧
    Swing86O s t (opp b) (opp a) c ∧
    Swing86O s t c a (opp b) ∧
    Swing86O s t (opp c) b (opp a) ∧
    Swing86O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp only [flank71O, surplusH]
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem swing86O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Swing86O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := swingPrices86O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms swingPrices86O
#print axioms swing86O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Prices84O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Price84O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let V := 2*S + K - 2*f - 1
  let A := (t:ℤ) - H s t x
  let B := 5*V + 9*S + 4 - 2*f + A
  let P := 2*(4*V + 8*S + 2 - 2*f)
  let R := P + 3*(S + K - 2*f - 3)
  let U := P + 3*(2*S - f - 4)
  let N := 3*V + 6*S + 6
  let C := 2*V + 2*S + 3
  ((1668 ≤ 2*(N + 3*(V-f) + K) + 3*(293-C) ∧ (1668 ≤ 2*B + 3*(293-C) ∨ 828 ≤ B) ∧
  1648 ≤ R + (S + K - 2*f - 3) + 4*A + 6*H s t w ∧ 1648 ≤ U + (2*S - f - 4) + 4*A + 6*H s t w ∧
  1648 ≤ R + (S + K - 2*f - 3) + 2*(V-S) + 6*H s t (opp y) ∧ 1648 ≤ U + (2*S - f - 4) + 2*(V-S) + 6*H s t (opp y)) ∨
    (835 ≤ N + K + 3*H s t y + 2*(V - t) ∧
     2505 ≤ N + H s t (opp y) + H s t w + 3*H s t (opp w) + t - H s t (opp x) + 2*(B+f) ∧
     836 ≤ N + V - f + H s t (opp w) + 3*H s t w + A ∧
     868 ≤ N + V - f + H s t (opp w) + 3*H s t (opp y) + t - H s t (opp x)))

set_option maxHeartbeats 350000000 in
theorem prices84O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Price84O s t a b c ∧
    Price84O s t b a (opp c) ∧
    Price84O s t (opp b) (opp a) c ∧
    Price84O s t c a (opp b) ∧
    Price84O s t (opp c) b (opp a) ∧
    Price84O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨Or.inl ⟨?_,.inl ?_,?_,?_,?_,?_⟩,Or.inl ⟨?_,.inr ?_,?_,?_,?_,?_⟩,Or.inr ⟨?_,?_,?_,?_⟩,
    Or.inl ⟨?_,.inl ?_,?_,?_,?_,?_⟩,Or.inl ⟨?_,.inr ?_,?_,?_,?_,?_⟩,Or.inr ⟨?_,?_,?_,?_⟩⟩
  all_goals unfold flank71O surplusH
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals first | rw [(opp_facts c).2] | skip
  all_goals first | rw [(opp_facts b).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem selected84O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Price84O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := prices84O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms prices84O
#print axioms selected84O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Restart84O.lean

```lean
import Third84O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

def Pair84O (s : Strategy) (n : ℕ) (i j d : D) : Prop :=
  294 ≤ excess39 s n ∧
  828 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n

def Restart84O (s : Strategy) (n v : ℕ) (i j d : D) : Prop :=
  let W := 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n
  let L := 3*((v:ℤ)+2*surplusH s v+1) + 3*H s v i + H s v (opp i) + H s v (opp j)
      + v - H s v d
  294 ≤ excess39 s n ∧
  ∃ R : ℤ, 1 ≤ R ∧ 294 ≤ 2*(v:ℤ)+2*surplusH s v+R+2 ∧ L + 3*R ≤ W ∧
    ∃ x, x ≠ i ∧ x ≠ j ∧
      L + 4 + 2*(v + surplusH s v + H s v x - H s v (left x) - H s v (right x) - 3) ≤ W

set_option maxHeartbeats 1300000 in
theorem restart84O (pat : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (tv : t ≤ v) (q : 38 ≤ surplusH s t) (q1 : surplusH s t ≤ surplusH s v)
    (ancient : lastIdle s v b < t) (price : Tilt82O s t a b c) (prev : Late81O s t a b c)
    (ax : a=d ∨ a=opp d) (side : sides i j d)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j) (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (q2 : surplusH s v ≤ surplusH s n) :
    Restart84O s n v i j d := by
  have rn := (idle_bounds s n j).1
  have vr := late.trans_le old
  have kick := last_idle_step39 s n j (by omega)
  have pay := both_runs39 rn le_rfl kick (idle_bounds s n j).2.2 ne two
  have base := prev.1
  dsimp only [Tilt82O,flank71O] at price
  unfold flank71O at base
  obtain ⟨w0,z1,z2,z3⟩ := price
  have hb := uninterrupted ancient.le tv
  have he := height_mono s (opp b) tv
  have hc := height_mono s c tv
  have ha := rate_from s a tv
  have low := repeat50 pat tv eq ancient.le
  obtain ⟨u,xi,xj,cost,third⟩ := waitThird84O pat ax side ne ai aj two old late many (by omega)
  have level := angle82O pat eq (q.trans q1) (by omega) (by omega) (by omega) (by omega) (by omega) u
  have e := idle_run s n i
  unfold baseH at e
  have h := height_mono s i late.le
  have w := height_mono s (opp i) (vr.le.trans rn)
  have z' := height_mono s (opp j) (vr.le.trans rn)
  have y := rate_from s d (vr.le.trans rn)
  dsimp only [Restart84O,excess39]
  refine ⟨?_,(lastIdle s n j:ℤ)-v + surplusH s n - surplusH s v,?_,?_,?_,u,xi,xj,?_⟩
  all_goals simp only [surplusH] at q2 cost level third ⊢; omega

#print axioms restart84O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## LatePass84O.lean

```lean
import Prices84O
import Restart84O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 4200000 in
theorem lateFinal84O (pat : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ)) (tv : t ≤ v)
    (q : 37 ≤ surplusH s t) (q1 : surplusH s t ≤ surplusH s v)
    (old : lastIdle s v b < t) (side : sides i j d) (ax : a=d ∨ a=opp d)
    (price : Price84O s t a b c) (start : Restart84O s n v i j d) :
    Pair84O s n i j d := by
  have fr := height_rate s t b
  have hb := uninterrupted old.le tv
  have low := repeat50 pat tv eq old.le
  have ha := rate_from s a tv
  have hd := rate_from s (opp a) tv
  have mb := height_mono s b tv
  have mg := height_mono s (opp c) tv
  have mc := height_mono s c tv
  have me := height_mono s (opp b) tv
  have g := (joint_heights39 pat).1
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have sum := side_high s v pat.1
  have eq' : H s v a + H s v (opp a) = v + surplusH s v ∧
      H s v b + H s v (opp c) + H s v c + H s v (opp b) = 2*(v:ℤ) := by
    unfold span at eq
    unfold surplusH;omega
  dsimp only [Price84O,flank71O] at price
  have bills := price
  obtain ⟨bank,R,r,floor,pay,x,xi,xj,alt⟩ := start
  have v0 : 2*surplusH s t + H s t (opp b) + H s t c + t - H s t a -
      2*((t:ℤ)-H s t b) - 1 ≤ v := by
    linarith only [low,q1]
  have g0 : 2*surplusH s v + v - H s v a - ((t:ℤ)-H s t b) - 1 ≤ H s v (opp c) := by
    linarith only [eq'.1,g,one,hb]
  have paid : 1656 ≤ 2*(3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d +
      3*surplusH s n) := by
    rcases bills with ⟨p1,p2,p3,p4,p5,p6⟩|⟨k1,k2,k3,k4⟩
    · rcases fourPairs71O pat.1 side ax with
        ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩
      · subst i j d
        rw [(opp_facts c).2] at pay ⊢
        linarith only [p1,pay,v0,hb,q1,mc,me,ha,r,floor]
      · subst i j d
        rw [(opp_facts c).2] at pay ⊢
        rcases p2 with p2|p2 <;> linarith only [p2,fr,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,r,floor]
      · subst i j d
        have bound := triangleCases71O pat eq (by omega) xi xj (le_refl _)
        rw [(opp_facts b).2] at alt ⊢
        rcases bound with e|e
        · linarith only [p3,e,alt,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me]
        linarith only [p4,e,alt,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc]
      · subst i j d
        have bound := triangleCases71O pat eq (by omega) xj xi (le_refl _)
        rw [(opp_facts b).2] at alt ⊢
        rcases bound with e|e
        · linarith only [p5,e,alt,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me]
        linarith only [p6,e,alt,v0,q1,eq'.1,eq'.2,hb,g0,ha,me]
    rcases fourPairs71O pat.1 side ax with
      ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩ <;> subst i j d
    · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    · rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
    rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
  unfold Pair84O
  exact ⟨bank,by omega⟩

#print axioms lateFinal84O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lines83O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 100000000 in
theorem lines83O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    37 ≤ surplusH s t + span s t a - t ∧ 37 ≤ surplusH s t + span s t b - t := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  unfold span surplusH
  refine ⟨?_,?_⟩
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


theorem reserve83O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (hit : active s t y) :
    37 ≤ surplusH s t + H s t (opp y) - ((t:ℤ)-H s t y) := by
  obtain ⟨aa,bb⟩ := lines83O initial p prior
  unfold span at aa bb
  rcases p.2.2.2.2 _ hit with rfl|rfl|rfl <;> first | omega | (rw [(opp_facts _).2];omega)

#print axioms lines83O
#print axioms reserve83O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Common84O.lean

```lean
import Advance83O
import Lines83O
import FlowPrices81O
import Restart84O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem lateYoung84O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (q1 : surplusH s t ≤ surplusH s v)
    (tv : t ≤ v) (side : sides i j d) (ax : x=d ∨ x=opp d)
    (young : t ≤ lastIdle s v y) (start : Restart71O s n v i j d) :
    Pair84O s n i j d := by
  have first := (Align.first initial p prior).2.1
  have age := age50 pat eq
  have floor := (youngPrices71O initial p prior).1
  have big := patternSurplus72O initial p prior
  obtain ⟨z,u,R,r,pay,_⟩ := start
  have sum : H s v i + H s v (opp i) + H s v j + H s v (opp j) = 2*(v:ℤ) := by
    have s1 := side_high s v side
    unfold span at eq
    rcases ax with h|h
    · rw [h] at eq; omega
    rw [h,(opp_facts d).2] at eq
    omega
  have rot : sides d i (opp j) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
  have price := (youngPrices81O initial p prior d i (opp j) rot).2.2
  rw [(opp_facts j).2] at price
  have hi := height_mono s i tv
  have hj := rate_from s j tv
  have hd := rate_from s d tv
  unfold Pair84O
  omega
#print axioms lateYoung84O

set_option maxHeartbeats 1500000 in
theorem common84O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v)
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp w))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (ab : active s n y) (ag : active s n (opp w))
    (two : ∀ i, active s n i → i=y ∨ i=opp w)
    (rb : ∀ k, v ≤ k → k < n → active s k y)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp w)) :
    Pair84O s n y (opp w) x := by
  have toll := delay82O pat eq vr rn kick many ab ag two rb rg
  rcases le_or_gt t (lastIdle s v y) with young|old
  · have missed : lastIdle s v y ≤ lastIdle s n y := by
      have early := (idle_bounds s v y).1
      by_contra! bad
      obtain ⟨k,e,h⟩ := last_idle_step39 s v y (by omega)
      exact h ((idle_bounds s n y).2.2 k (by omega) (by omega))
    have ne : y ≠ opp w := by
      rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
    have paid := both_runs39 rn le_rfl kick rg ne two
    have age := age50 pat eq
    have h := idle_run s v y
    unfold baseH at h
    have pay := height_mono s y young
    have he := height_mono s (opp y) tv
    have width := allSpan71O initial p pre y
    have hv := h_lo s t y
    have hn := height_run (vr.le.trans rn) rb
    have tn := tv.trans (vr.le.trans rn)
    have dn := rate_from s x tn
    have nc := height_mono s w tn
    have en := height_mono s (opp y) tn
    have wage := (youngPrices81O initial p pre x y w pat.1).2.1
    unfold flank71O at wage
    unfold span at width
    unfold Pair84O
    rw [(opp_facts w).2]
    unfold surplusH at q1 q2 age width toll wage ⊢
    unfold excess39
    omega
  have hit : active s r (opp w) := by
    rcases rn.eq_or_lt with h|h
    · rwa [h]
    exact rg _ le_rfl h
  have hit' : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ old.le h
  have z := flow81O initial p pre pat.1 hit'
  have width := reserve83O initial p pre hit'
  have hb := uninterrupted old.le tv
  have b := (ageFloor70O pat eq).1
  have high := repeat60 pat tv eq old.le vr hit
  have hn := height_run (vr.le.trans rn) rb
  have da := rate_from s x tv
  have mc := height_mono s w tv
  have me := height_mono s (opp y) tv
  have sum := side_high s v pat.1
  have tn := tv.trans (vr.le.trans rn)
  have dn := rate_from s x tn
  have nc := height_mono s w tn
  have ne := height_mono s (opp y) tn
  have bg : y ≠ opp w := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
  have speed := speed_bill bg two rn (.inr kick) rg
  have one : bonus y ≤ 1 := by unfold bonus;split <;> decide
  have adv := advance83O pat eq vr rn kick many ab ag two rb rg (by omega)
  unfold span at eq
  dsimp only [Flow81O,flank71O] at z
  unfold Pair84O
  rw [(opp_facts w).2]
  unfold surplusH at q1 high b z width toll adv ⊢
  unfold excess39 at adv ⊢
  rcases z with ⟨p1,p2,⟨p3,p4⟩|⟨p3,p4⟩⟩ <;> omega

#print axioms common84O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Package84O.lean

```lean
import LatePass84O
import Common84O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem pair84O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    Pair84O s n i j d := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := (prices61 initial p pre).2.2.2.2.2.2.1
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  by_cases late : v < lastIdle s n i
  · have start := restart71O eq side ax ne ai aj pair old late many (by omega) q2
    rcases le_or_gt t (lastIdle s v y) with young|ancient
    · exact lateYoung84O initial p pre pat eq q1 tv side ax young start
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    have prev := lateSelected81O initial p pre pat.1 hit
    have price := selected84O initial p pre pat.1 hit
    have tilt := tilt82O initial p pre pat.1 hit
    have paid := restart84O pat eq tv (patternSurplus72O initial p pre) q1 ancient tilt prev
      ax side ne ai aj pair old late many q2
    exact lateFinal84O pat eq tv q q1 ancient side ax price paid
  have run : ∀ k, v ≤ k → k < n → active s k i :=
    fun k h => (idle_bounds s n i).2.2 k ((le_of_not_gt late).trans h)
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (run v le_rfl (vr.trans_le rn))
  subst i j d
  exact common84O initial p pre pat eq tv vr rn kick many q1 q2 ai aj pair run rj

def Strong84O (s : Strategy) (n : ℕ) : Prop :=
  (294:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+38 ≤ high s n ∧ FirstBill60 s n 825

def Package84O (s : Strategy) : Prop :=
  ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong84O s r

theorem haul84O (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    294 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair84O (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩)).1
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair84O init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side).1

theorem package84O (init : Reached s 0) : Package84O s := by
  intro n many few
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have count := haul84O init p clean many few
  have q := patternSurplus72O init p clean
  unfold surplusH at q
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  refine ⟨count,by omega,by omega,?_⟩
  intro i j d ne ai aj pair old side
  exact (pair84O init p clean many ne ai aj pair old side).2

#print axioms pair84O
#print axioms haul84O
#print axioms package84O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bank85O.lean

```lean
import Lag81O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Bank85O (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  let V := 2*S + K - 2*f - 1
  320 ≤ 3*V + S

set_option maxHeartbeats 220000000 in
theorem bankPrices85O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Bank85O s t a b c ∧
    Bank85O s t b a (opp c) ∧
    Bank85O s t (opp b) (opp a) c ∧
    Bank85O s t c a (opp b) ∧
    Bank85O s t (opp c) b (opp a) ∧
    Bank85O s t (opp c) (opp a) b := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := patternSurplus72O initial p prior
  have strict := terminal72O p prior (show n < t by unfold n;omega) ut tb ta
  have lag := lag81O initial p prior v.le n17 nt
  have sa := other_axes s a ut prior
  have sb := other_axes s b ut prior
  have sc := other_axes s c ut prior
  have ya := (four_before s a prior).1
  have yb := (four_before s b prior).1
  have yc := (four_before s c prior).1
  have h0 := h_lo s t a
  have h1 := h_lo s t b
  have h2 := h_lo s t (opp c)
  have h3 := h_lo s t (opp a)
  have h5 := h_lo s t c
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals unfold Bank85O
  all_goals simp only [flank71O, surplusH]
  all_goals first | rw [(opp_facts a).2] | skip
  all_goals rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,cap]
    | have plus := rt row sharp
      rcases lag with h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,sb,sc,ya,yb,yc,h0,h1,h2,h3,h5,strict,aux,h,row,sharp,plus]


set_option maxHeartbeats 1800000 in
theorem bank85O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    Bank85O s t x y w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := bankPrices85O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

#print axioms bankPrices85O
#print axioms bank85O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late85O.lean

```lean
import Charge85O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 3000000 in
theorem late85O (ax : a=d ∨ a=opp d) (side : sides i j d) (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 0 ≤ surplusH s v)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (cut : ∀ x, (active s v x → 320 ≤ 2*((v:ℤ)+surplusH s v)+2+debt85O s v x) ∧
      (x=a ∨ x=opp a → 1280 ≤ 9*((v:ℤ)+surplusH s v)+2+debt85O s v x)) :
    320 ≤ excess39 s n := by
  classical
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have vr : v < r := late.trans_le old
  have few : (moves s n).card < 4 := by
    have sub : moves s n ⊆ {i,j} := by
      intro w h
      simpa using two _ (mem_filter.mp h).2
    have := card_le_card sub
    simp [ne] at this
    omega
  have ex : ∃ k, r ≤ k ∧ (moves s k).card < 4 := ⟨n,rn,few⟩
  let z := Nat.find ex
  obtain ⟨rz,tiny⟩ : r ≤ z ∧ (moves s z).card < 4 := Nat.find_spec ex
  have zn : z ≤ n := Nat.find_min' ex ⟨rn,few⟩
  have zi : active s z i := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n i).2.2 _ (old.trans rz) h
  have zj : active s z j := by
    rcases zn.eq_or_lt with h|h
    · rwa [h]
    exact (idle_bounds s n j).2.2 _ rz h
  have vi := late.trans_le (idleTrack71O (last_idle_step39 s n i (by omega)) (old.trans rz))
  have rj := idleTrack71O (last_idle_step39 s n j (by omega)) rz
  have qr := high_three_window s v r vr.le (fun k _ h => many _ (h.trans_le rn))
  have qn := high_three_window s z n zn (fun k _ h => many k h)
  have qz := preFour71O (s:=s) rz (fun k l h =>
    le_of_not_gt (fun bad => Nat.find_min ex h ⟨l,bad⟩))
  have window : surplusH s v + z ≤ surplusH s z + r := by
    unfold surplusH at qz ⊢
    omega
  obtain ⟨x,xi,xj,on,low⟩ := third71O ne zi zj vi rj q window tiny
  have tri (k : D) (hit : active s z k) : k=i ∨ k=j ∨ k=x := by
    by_contra! bad
    have sub : {k,i,j,x} ⊆ moves s z := by
      intro d h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [moves] <;> assumption
    have big := card_le_card sub
    have size : ({k,i,j,x} : Finset D).card = 4 := by
      simp [bad.1,bad.2.1,bad.2.2,ne,Ne.symm xi,Ne.symm xj]
    omega
  have vz := vr.trans_le rz
  have paid := both_runs39 rn le_rfl (last_idle_step39 s n j (by omega))
    (idle_bounds s n j).2.2 ne two
  have cover : (v:ℤ) + 2*surplusH s v + z + 2 ≤ excess39 s n := by
    unfold surplusH at window ⊢
    unfold excess39
    unfold r at window
    omega
  have charge := charge85O ne xi xj on tri window
  have l := rate_from s (left x) vz.le
  have u := rate_from s (right x) vz.le
  by_cases vx : v < lastIdle s z x
  · by_cases line : x=d ∨ x=opp d
    · have h : x=a ∨ x=opp a := by
        rcases ax with ha|ha <;> rcases line with hx|hx <;> simp only [ha,hx,(opp_facts d).2] <;> simp
      have big := (cut x).2 h
      have hi := charge85O xj xi.symm ne zi
        (fun k hit => by rcases tri k hit with e|e|e <;> simp [e]) window
      have hj := charge85O xi xj.symm ne.symm zj
        (fun k hit => by rcases tri k hit with e|e|e <;> simp [e]) window
      have e : sides j i (opp d) := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
      have iz := adjSum71O s z side
      have jz := adjSum71O s z e
      have axis : H s v d + H s v (opp d) = v + surplusH s v := by
        unfold span at eq
        unfold surplusH
        rcases ax with h|h
        · rw [h] at eq; omega
        rw [h,(opp_facts d).2] at eq
        omega
      have dd := rate_from s d vz.le
      have de := rate_from s (opp d) vz.le
      have run := idle_run s z x
      unfold baseH at run
      have xm := height_mono s x vx.le
      unfold debt85O at hi hj
      omega
    have out : d ∉ ({i,j,x} : Finset D) ∧ opp d ∉ ({i,j,x} : Finset D) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert line <;> fin_cases i <;> fin_cases x <;> decide
    have all := allThree85O ne xi xj tri out.1 out.2
    unfold surplusH at total window cover
    omega
  have hit := (idle_bounds s z x).2.2 _ (le_of_not_gt vx) vz
  have big := (cut x).1 hit
  have run := uninterrupted (le_of_not_gt vx) vz.le
  omega

#print axioms late85O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Package86O.lean

```lean
import Advance86O
import Swing86O
import Package84O
import Bank85O
import Late85O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem pair86O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    320 ≤ excess39 s n := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := patternSurplus72O initial p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  have paid := both_runs39 rn le_rfl kick rj ne pair
  have era (ancient : lastIdle s v y < t) : Tilt82O s t x y w ∧ Late81O s t x y w ∧ Bank85O s t x y w := by
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    exact ⟨tilt82O initial p pre pat.1 hit,lateSelected81O initial p pre pat.1 hit,
      bank85O initial p pre pat.1 hit⟩
  by_cases late : v < lastIdle s n i
  · rcases le_or_gt t (lastIdle s v y) with young|ancient
    · have age := age50 pat eq
      have first := (youngPrices71O initial p pre).1
      unfold excess39
      unfold surplusH at q q1 q2 age first
      omega
    obtain ⟨price,prev,bill⟩ := era ancient
    dsimp only [Bank85O,flank71O] at bill
    have base := prev.1
    dsimp only [Tilt82O,flank71O] at price
    unfold flank71O at base
    obtain ⟨w0,z1,z2,z3⟩ := price
    have hb := uninterrupted ancient.le tv
    have he := height_mono s (opp y) tv
    have hc := height_mono s w tv
    have ha := rate_from s x tv
    have low := repeat50 pat tv eq ancient.le
    have level : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3 := by omega
    have cut := cut85O pat eq (q.trans q1) level (by omega) (by omega) (by omega)
    exact late85O ax side ne ai aj pair old late many (by omega) eq level cut
  have run : ∀ k, v ≤ k → k < n → active s k i :=
    fun k h => (idle_bounds s n i).2.2 k ((le_of_not_gt late).trans h)
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (run v le_rfl (vr.trans_le rn))
  subst i j d
  have toll := delay82O pat eq vr rn kick many ai aj pair run rj
  rcases le_or_gt t (lastIdle s v y) with young|ancient
  · have missed : lastIdle s v y ≤ lastIdle s n y := by
      have early := (idle_bounds s v y).1
      by_contra! bad
      obtain ⟨k,e,h⟩ := last_idle_step39 s v y (by omega)
      exact h ((idle_bounds s n y).2.2 k (by omega) (by omega))
    have age := age50 pat eq
    have h := idle_run s v y
    unfold baseH at h
    have pay := height_mono s y young
    have he := height_mono s (opp y) tv
    have width := allSpan71O initial p pre y
    unfold span at width
    unfold surplusH at q1 age width toll
    unfold excess39
    omega
  have hit : active s r (opp w) := by
    rcases rn.eq_or_lt with h|h
    · rwa [h]
    exact rj _ le_rfl h
  have hit' : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ ancient.le h
  have price := swing86O initial p pre pat.1 hit'
  have width := reserve83O initial p pre hit'
  have hb := uninterrupted ancient.le tv
  have high := repeat60 pat tv eq ancient.le vr hit
  have low := repeat50 pat tv eq ancient.le
  have da := rate_from s x tv
  have mc := height_mono s w tv
  have me := height_mono s (opp y) tv
  have sum := side_high s v pat.1
  have adv := advance83O pat eq vr rn kick many ai aj pair run rj (by omega)
  have alt := advance86O pat eq vr rn kick many ai aj pair run rj (by omega)
  unfold span at eq
  dsimp only [Swing86O,flank71O] at price
  unfold surplusH at q1 high low price width toll adv alt
  unfold excess39 at adv ⊢
  rcases alt with h|h <;> omega

theorem haul86O (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    320 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair86O (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩))
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair86O init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side)

theorem package86O (init : Reached s 0) (n : ℕ)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (few : (moves s n).card < 3) :
    320 ≤ excess39 s n := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  exact haul86O init p clean many few

#print axioms pair86O
#print axioms haul86O
#print axioms package86O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## LatePass87O.lean

```lean
import LatePrices81O
import Package86O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 4200000 in
theorem lateFinal87O (pat : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ)) (tv : t ≤ v)
    (q1 : surplusH s t ≤ surplusH s v)
    (old : lastIdle s v b < t) (side : sides i j d) (ax : a=d ∨ a=opp d)
    (price : Late81O s t a b c)
    (terms : let S := surplusH s t
             let K := flank71O s t a b c
             let f := (t:ℤ) - H s t b
             let V := 2*S + K - 2*f - 1
             let G := 4*V + 8*S + 2 - 2*f
             720 ≤ G + 2*((t:ℤ)-H s t a) + 3*H s t c ∧
             736 ≤ G + V - S + 3*H s t (opp b))
    (R : ℤ) (r : 54 ≤ R)
    (pay : 3*((v:ℤ)+2*surplusH s v+R+1) + 3*H s v i + H s v (opp i) + H s v (opp j)
      + v - H s v d ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n) :
    882 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n := by
  have fr := height_rate s t b
  have hb := uninterrupted old.le tv
  have low := repeat50 pat tv eq old.le
  have ha := rate_from s a tv
  have hd := rate_from s (opp a) tv
  have mb := height_mono s b tv
  have mg := height_mono s (opp c) tv
  have mc := height_mono s c tv
  have me := height_mono s (opp b) tv
  have g := (joint_heights39 pat).1
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have sum := side_high s v pat.1
  have eq' : H s v a + H s v (opp a) = v + surplusH s v ∧
      H s v b + H s v (opp c) + H s v c + H s v (opp b) = 2*(v:ℤ) := by
    unfold span at eq
    unfold surplusH;omega
  dsimp only [Late81O,flank71O] at price
  obtain ⟨base,bills⟩ := price
  dsimp only [flank71O] at terms
  obtain ⟨top,bot⟩ := terms
  have v0 : 2*surplusH s t + H s t (opp b) + H s t c + t - H s t a -
      2*((t:ℤ)-H s t b) - 1 ≤ v := by
    linarith only [low,q1]
  have g0 : 2*surplusH s v + v - H s v a - ((t:ℤ)-H s t b) - 1 ≤ H s v (opp c) := by
    linarith only [eq'.1,g,one,hb]
  rcases bills with ⟨p1,p2,p3,p4,p5,p6⟩|⟨k1,k2,k3,k4⟩
  · rcases fourPairs71O pat.1 side ax with
      ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩
    · subst i j d
      rw [(opp_facts c).2] at pay ⊢
      linarith only [p1,pay,v0,hb,q1,mc,me,ha,r]
    · subst i j d
      rw [(opp_facts c).2] at pay ⊢
      linarith only [p2,fr,pay,v0,q1,eq'.1,eq'.2,hb,g0,ha,r]
    · subst i j d
      rw [(opp_facts b).2] at pay ⊢
      linarith only [top,pay,r,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me]
    · subst i j d
      rw [(opp_facts b).2] at pay ⊢
      linarith only [bot,pay,r,v0,q1,eq'.1,eq'.2,hb,g0,ha,mc,me]
  rcases fourPairs71O pat.1 side ax with
    ⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩|⟨i1,j1,d1⟩ <;> subst i j d
  · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
  · rw [(opp_facts c).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
  · rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]
  rw [(opp_facts b).2] at pay ⊢; linarith only [pay,q1,r,v0,tv,ha,hd,hb,mc,me,mg,mb,fr,g0,eq'.1,eq'.2,k1,k2,k3,k4]

#print axioms lateFinal87O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Common87O.lean

```lean
import Advance83O
import Lines83O
import FlowPrices81O
import Package86O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Bill87O (s : Strategy) (n : ℕ) (i j d : D) : Prop :=
  833 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n

theorem lateYoung87O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (q1 : surplusH s t ≤ surplusH s v)
    (tv : t ≤ v) (side : sides i j d) (ax : x=d ∨ x=opp d)
    (young : t ≤ lastIdle s v y) (start : Restart71O s n v i j d) :
    Bill87O s n i j d := by
  have age := age50 pat eq
  obtain ⟨z,u,R,r,pay,_⟩ := start
  have sum : H s v i + H s v (opp i) + H s v j + H s v (opp j) = 2*(v:ℤ) := by
    have s1 := side_high s v side
    unfold span at eq
    rcases ax with h|h
    · rw [h] at eq; omega
    rw [h,(opp_facts d).2] at eq
    omega
  have rot : sides d i (opp j) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
  have price := (youngPrices81O initial p prior d i (opp j) rot).2.2
  rw [(opp_facts j).2] at price
  have hi := height_mono s i tv
  have hj := rate_from s j tv
  have hd := rate_from s d tv
  unfold Bill87O
  omega
#print axioms lateYoung87O

set_option maxHeartbeats 1500000 in
theorem common87O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v)
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp w))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (ab : active s n y) (ag : active s n (opp w))
    (two : ∀ i, active s n i → i=y ∨ i=opp w)
    (rb : ∀ k, v ≤ k → k < n → active s k y)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp w)) :
    Bill87O s n y (opp w) x := by
  have toll := delay82O pat eq vr rn kick many ab ag two rb rg
  rcases le_or_gt t (lastIdle s v y) with young|old
  · have missed : lastIdle s v y ≤ lastIdle s n y := by
      have early := (idle_bounds s v y).1
      by_contra! bad
      obtain ⟨k,e,h⟩ := last_idle_step39 s v y (by omega)
      exact h ((idle_bounds s n y).2.2 k (by omega) (by omega))
    have ne : y ≠ opp w := by
      rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
    have paid := both_runs39 rn le_rfl kick rg ne two
    have age := age50 pat eq
    have h := idle_run s v y
    unfold baseH at h
    have pay := height_mono s y young
    have he := height_mono s (opp y) tv
    have width := allSpan71O initial p pre y
    have hv := h_lo s t y
    have hn := height_run (vr.le.trans rn) rb
    have tn := tv.trans (vr.le.trans rn)
    have dn := rate_from s x tn
    have nc := height_mono s w tn
    have en := height_mono s (opp y) tn
    have wage := (youngPrices81O initial p pre x y w pat.1).2.1
    unfold flank71O at wage
    unfold span at width
    unfold Bill87O
    rw [(opp_facts w).2]
    unfold surplusH at q1 q2 age width toll wage ⊢
    omega
  have hit : active s r (opp w) := by
    rcases rn.eq_or_lt with h|h
    · rwa [h]
    exact rg _ le_rfl h
  have hit' : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ old.le h
  have z := flow81O initial p pre pat.1 hit'
  have width := reserve83O initial p pre hit'
  have hb := uninterrupted old.le tv
  have b := (ageFloor70O pat eq).1
  have high := repeat60 pat tv eq old.le vr hit
  have hn := height_run (vr.le.trans rn) rb
  have da := rate_from s x tv
  have mc := height_mono s w tv
  have me := height_mono s (opp y) tv
  have sum := side_high s v pat.1
  have tn := tv.trans (vr.le.trans rn)
  have dn := rate_from s x tn
  have nc := height_mono s w tn
  have ne := height_mono s (opp y) tn
  have bg : y ≠ opp w := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
  have speed := speed_bill bg two rn (.inr kick) rg
  have one : bonus y ≤ 1 := by unfold bonus;split <;> decide
  have adv := advance83O pat eq vr rn kick many ab ag two rb rg (by omega)
  unfold span at eq
  dsimp only [Flow81O,flank71O] at z
  unfold Bill87O
  rw [(opp_facts w).2]
  unfold surplusH at q1 high b z width toll adv ⊢
  unfold excess39 at adv
  rcases z with ⟨p1,p2,⟨p3,p4⟩|⟨p3,p4⟩⟩ <;> omega

#print axioms common87O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Package87O.lean

```lean
import Wait87O
import Cut87O
import Terms87O
import LatePass87O
import Common87O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

theorem pair87O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    Bill87O s n i j d := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := patternSurplus72O initial p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  by_cases late : v < lastIdle s n i
  · have start := restart71O eq side ax ne ai aj pair old late many (by omega) q2
    rcases le_or_gt t (lastIdle s v y) with young|ancient
    · exact lateYoung87O initial p pre pat eq q1 tv side ax young start
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    have prev := lateSelected81O initial p pre pat.1 hit
    have terms := terms87O initial p pre pat.1 hit
    have base := prev.1
    unfold flank71O at base
    have width := (tilt82O initial p pre pat.1 hit).1
    have hb := uninterrupted ancient.le tv
    have he := height_mono s (opp y) tv
    have hc := height_mono s w tv
    have ha := rate_from s x tv
    have low := repeat50 pat tv eq ancient.le
    have level : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3 := by omega
    have z := terms.2.2
    dsimp only [Terms87O,flank71O] at terms
    have cut := cut87O pat eq (q.trans q1) (by omega) (by omega) (by omega)
    have cost := wait87O ax side ne ai aj pair old late many (by omega) eq level cut
    have pay := both_runs39 rn le_rfl kick rj ne pair
    have e := idle_run s n i
    unfold baseH at e
    have h := height_mono s i late.le
    have l := height_mono s (opp i) (vr.le.trans rn)
    have l' := height_mono s (opp j) (vr.le.trans rn)
    have yd := rate_from s d (vr.le.trans rn)
    unfold Bill87O
    apply le_trans (by decide : (833:ℤ) ≤ 882)
    apply lateFinal87O pat eq tv q1 ancient side ax prev z _ cost
    unfold surplusH at q2 cost ⊢
    omega
  have run : ∀ k, v ≤ k → k < n → active s k i :=
    fun k h => (idle_bounds s n i).2.2 k ((le_of_not_gt late).trans h)
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (run v le_rfl (vr.trans_le rn))
  subst i j d
  exact common87O initial p pre pat eq tv vr rn kick many q1 q2 ai aj pair run rj

def Strong87O (s : Strategy) (n : ℕ) : Prop :=
  (320:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+38 ≤ high s n ∧ FirstBill60 s n 830

def Package87O (s : Strategy) : Prop :=
  ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong87O s r

theorem package87O (init : Reached s 0) : Package87O s := by
  intro n many few
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have count := package86O init n many few
  have q := patternSurplus72O init p clean
  unfold surplusH at q
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  refine ⟨count,by omega,by omega,?_⟩
  intro i j d ne ai aj pair old side
  exact pair87O init p clean many ne ai aj pair old side

#print axioms pair87O
#print axioms package87O
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Final87.lean

```lean
import Bank87
import Package87O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines
variable {s : Strategy} {m : ℕ}

theorem start1270 (s : Strategy) (init : Reached s 0) : Opening87 s 320 830 1267 := by
  exact ⟨package87O init,by decide,by decide,by decide⟩

theorem guards1270 (stop : Contained (play s m)) :
    1270 ≤ (rim (burn s m)).card :=
  guards87 start1270 stop

theorem date1270 (stop : Contained (play s m)) : 1270 ≤ m :=
  (guards1270 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

#print axioms start1270
#print axioms guards1270
#print axioms date1270
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Review88.lean

```lean
import Package86O
import Wait87O
import Cut87O
import Terms87O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem pay88V (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    (t:ℤ)+226 ≤ excess39 s n := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := patternSurplus72O initial p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  have paid := both_runs39 rn le_rfl kick rj ne pair
  have base := pair86O initial p pre many ne ai aj pair old side
  by_cases late : v < lastIdle s n i
  · rcases le_or_gt t (lastIdle s v y) with young|ancient
    · have age := age50 pat eq
      unfold excess39
      unfold surplusH at q q1 q2 age
      unfold r at vr
      omega
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    have prev := lateSelected81O initial p pre pat.1 hit
    have terms := terms87O initial p pre pat.1 hit
    have base := prev.1
    unfold flank71O at base
    have width := (tilt82O initial p pre pat.1 hit).1
    have hb := uninterrupted ancient.le tv
    have he := height_mono s (opp y) tv
    have hc := height_mono s w tv
    have ha := rate_from s x tv
    have low := repeat50 pat tv eq ancient.le
    have level : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3 := by omega
    dsimp only [Terms87O,flank71O] at terms
    have cut := cut87O pat eq (q.trans q1) (by omega) (by omega) (by omega)
    have cost := wait87O ax side ne ai aj pair old late many (by omega) eq level cut
    unfold surplusH at q q1 q2 cost level
    unfold excess39 at ⊢
    omega
  have run : ∀ k, v ≤ k → k < n → active s k i :=
    fun k h => (idle_bounds s n i).2.2 k ((le_of_not_gt late).trans h)
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (run v le_rfl (vr.trans_le rn))
  subst i j d
  have toll := delay82O pat eq vr rn kick many ai aj pair run rj
  rcases le_or_gt t (lastIdle s v y) with young|ancient
  · have age := age50 pat eq
    have missed : lastIdle s v y ≤ lastIdle s n y := by
      have early := (idle_bounds s v y).1
      by_contra! bad
      obtain ⟨k,e,h⟩ := last_idle_step39 s v y (by omega)
      exact h ((idle_bounds s n y).2.2 k (by omega) (by omega))
    unfold surplusH at q q1 q2 age
    unfold excess39 at base ⊢
    unfold r at vr
    omega
  have hit : active s r (opp w) := by
    rcases rn.eq_or_lt with h|h
    · rwa [h]
    exact rj _ le_rfl h
  have hit' : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ ancient.le h
  have price := (terms87O initial p pre pat.1 hit').1
  have width := reserve83O initial p pre hit'
  have hb := uninterrupted ancient.le tv
  have he := height_mono s (opp y) tv
  have adv := advance83O pat eq vr rn kick many ai aj pair run rj (by omega)
  have alt := advance86O pat eq vr rn kick many ai aj pair run rj (by omega)
  have sum := side_high s v pat.1
  have edge := earlyCap71O s v pat.1
  have axis := rate_from s x tv
  have cross := height_mono s w tv
  unfold span at eq
  dsimp only [flank71O] at price
  unfold surplusH at q q1 q2 toll adv width alt price
  unfold excess39 at adv ⊢
  rcases alt with delay|earn <;> omega

theorem charge88V (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    (t:ℤ)+226 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pay88V (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩))
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pay88V init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side)


#print axioms pay88V
#print axioms charge88V
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rates80.lean

```lean
import Surplus72O
import Timing56
import Curve50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {j B T d : ℕ}

structure Rates80 (s : Strategy) (B T : ℕ) : Prop where
  lo : 243 ≤ B
  inputs : ∀ n, (∀ k < n, 3 ≤ (moves s k).card) → (moves s n).card < 3 →
    (B:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+38 ≤ high s n
  persistent : ∀ {n : ℕ}, 99 ≤ n → n+B ≤ T+1 →
    (∀ r < n, 3 ≤ (moves s r).card) ∨ ((B:ℤ) ≤ excess39 s n ∧
    ((T:ℤ)+1 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card))
  steady : ∀ {n : ℕ}, 99 ≤ n → n+B ≤ T+1 → min (n+18:ℤ) B ≤ excess39 s n

/-- A delay of d in the first split pays d extra on later dates. -/
theorem reclaim80 (init : Reached s 0) (bill : Rates80 s B T)
    (prior : ∀ i, i+38 < B+d → ¬splitAt s i)
    (lo : B+d ≤ j+18) (hi : j+B+d ≤ T+1) :
    (B:ℤ)+d ≤ excess39 s j := by
  classical
  have limit := bill.lo
  unfold excess39
  by_cases ex : ∃ n, n < j ∧ (moves s n).card < 3
  · let n := Nat.find ex
    obtain ⟨nj,small⟩ : n < j ∧ (moves s n).card < 3 := Nat.find_spec ex
    have old : ∀ k < n, 3 ≤ (moves s k).card :=
      fun k h => le_of_not_gt fun e => Nat.find_min ex h ⟨h.trans nj,e⟩
    have past : B+d ≤ n+37 := by
      by_contra! bad
      exact (not_le_of_gt small) (before_split s n (fun k h => prior k (by omega)))
    have w := (bill.inputs _ old small).2
    have z := bill.persistent (show 99 ≤ j by omega) (by omega)
    rcases (z.resolve_left (fun dense => (not_le_of_gt small) (dense n nj))).2 with h|h
    · omega
    have b := over_span (s:=s) nj.le 2 (fun k l e => h k (by omega) e)
    omega
  have many : ∀ k < j, 3 ≤ (moves s k).card :=
    fun k h => le_of_not_gt fun e => ex ⟨k,h,e⟩
  have base := (bridge91 (verified39 init)).1
  have w := high_three_window s 99 j (by omega) (fun k _ h => many k h)
  omega

/-- A single unknown d works simultaneously for an early ramp and a late
plateau. Clipping the delay at 20 costs nothing on these windows. -/
theorem rates80 (init : Reached s 0) (bill : Rates80 s B T) :
    ∃ d : ℕ, d ≤ 20 ∧
      (∀ j : ℕ, B ≤ j+58 → j+B ≤ T+1 →
        min (2*(j:ℤ)+74-B) (B:ℤ) - d ≤ excess39 s j) ∧
      (∀ j : ℕ, B+2 ≤ j → j+B+20 ≤ T+1 → (B:ℤ)+d ≤ excess39 s j) := by
  classical
  have lo := bill.lo
  by_cases ex : ∃ t, t+18 ≤ B ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨early,sp⟩ : t+18 ≤ B ∧ splitAt s t := Nat.find_spec ex
    have prior : ∀ k < t, ¬splitAt s k := fun k h e => Nat.find_min ex h ⟨by omega,e⟩
    let d := t+38-B
    have dist : d ≤ 20 := by unfold d; omega
    refine ⟨d,dist,?_,?_⟩
    · intro j l h
      have k : t+38 ≤ B+d := by unfold d; omega
      rcases bill.persistent (show 99 ≤ j by omega) h with many|paid
      · rcases le_total j t with pre|after
        · have x := timing56 init prior sp pre (by omega)
          unfold surplusH at x
          unfold excess39
          omega
        have q := surplus72O init prior sp
        have g := high_three_window s t j after (fun i _ e => many i e)
        unfold surplusH at q
        unfold excess39
        omega
      omega
    intro j l h
    by_cases p : d = 0
    · have := bill.steady (n:=j) (by omega) (by omega)
      omega
    exact reclaim80 init bill (fun i hi => prior i (by unfold d at *;omega)) (by omega) (by omega)
  refine ⟨20,le_rfl,?_,?_⟩
  · intro j l h
    have := bill.steady (n:=j) (by omega) h
    omega
  intro j l h
  exact reclaim80 init bill (fun i hi sp => ex ⟨i,by omega,sp⟩) (by omega) h

#print axioms reclaim80
#print axioms rates80
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## SumRate80.lean

```lean
import Rates80

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {a k N : ℕ}

/-- Sum a linear lower bound for Q at the middle of successive pairs of turns. -/
theorem sumRate80 (cmp : ∀ i ≤ N, mass z i univ ≤ mass s i univ)
    (cap : a+2*k ≤ N) (p d : ℤ)
    (floor : ∀ i < k, p + 2*d*i ≤ excess39 z (a+2*i+1)) :
    net50 s a + (k:ℤ)*(p+2+d*(k-1:ℤ)) ≤ net50 s (a+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := ih (by omega) (fun i h => floor i (by omega))
    have f := floor k (by omega)
    let j := a+2*k
    have x := earn50 (cmp j (by unfold j;omega))
    have y := earn50 (cmp (j+1) (by unfold j;omega))
    have h := joint50 z j
    change p + 2*d*k ≤ excess39 z (j+1) at f
    have pay : net50 s j + (p + 2*d*k) + 2 ≤ net50 s (j+1+1) := by
      unfold need at x y
      unfold excess39 at f
      omega
    rw [show a+2*(k+1)=j+1+1 by unfold j; omega,Nat.cast_succ]
    have eq : ((k:ℤ)+1)*(p+2+d*(k+1-1:ℤ)) =
        (k:ℤ)*(p+2+d*(k-1:ℤ))+(p+2*d*k)+2 := by ring
    rw [eq]
    unfold j at pay ⊢
    omega


#print axioms sumRate80
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Flex86.lean

```lean
import Rates80
import Calendar60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {j B T d C : ℕ}

/-- Price the first sparse date against the first split. -/
def Price86V (s : Strategy) (C : ℕ) : Prop :=
  ∀ t n : ℕ, t < n → (∀ i < t, ¬splitAt s i) → splitAt s t →
    (∀ i < n, 3 ≤ (moves s i).card) → (moves s n).card < 3 → (t:ℤ)+C ≤ excess39 s n

theorem reclaim86 (price : Price86V s C) (init : Reached s 0) (bill : Rates80 s B T)
    (prior : ∀ i, i+C < B+d → ¬splitAt s i)
    (lo : B+d ≤ j+18) (hi : j+B+d ≤ T+1) :
    (B:ℤ)+d ≤ excess39 s j := by
  classical
  have limit := bill.lo
  unfold excess39
  by_cases ex : ∃ n, n < j ∧ (moves s n).card < 3
  · let n := Nat.find ex
    obtain ⟨nj,small⟩ : n < j ∧ (moves s n).card < 3 := Nat.find_spec ex
    have old : ∀ k < n, 3 ≤ (moves s k).card :=
      fun k h => le_of_not_gt fun e => Nat.find_min ex h ⟨h.trans nj,e⟩
    have key : (B:ℤ)+d ≤ excess39 s n := by
      have ex : ∃ t, t < n ∧ splitAt s t := by
        by_contra bad
        exact (not_le_of_gt small) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
      let t := Nat.find ex
      obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
      have clean : ∀ k < t, ¬splitAt s k :=
        fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
      have h := price t n tn clean sp old small
      have f : B+d ≤ t+C := le_of_not_gt (fun l => prior _ l sp)
      omega
    unfold excess39 at key
    have nl : 99 ≤ n := le_of_not_gt (fun w =>
      (not_le_of_gt small) (no_sparse99 (opening170 init) n w))
    have z := bill.persistent (show 99 ≤ j by omega) (by omega)
    rcases (z.resolve_left (fun dense => (not_le_of_gt small) (dense n nj))).2 with h|h
    · omega
    have b := over_span (s:=s) nj.le 2 (fun k l e => h k (by omega) e)
    omega
  have many : ∀ k < j, 3 ≤ (moves s k).card :=
    fun k h => le_of_not_gt fun e => ex ⟨k,h,e⟩
  have base := (bridge91 (verified39 init)).1
  have w := high_three_window s 99 j (by omega) (fun k _ h => many k h)
  omega

/-- A single unknown d works simultaneously for an early ramp and a late
plateau. Clipping the delay at 20 costs nothing on these windows. -/
theorem rates86 (price : Price86V s C) (init : Reached s 0) (bill : Rates80 s B T) :
    ∃ d : ℕ, d ≤ 20 ∧
      (∀ j : ℕ, 17 ≤ j → j+B ≤ T+1 →
        min (min (2*(j:ℤ)+C+36-B) ((j:ℤ)+38)) (B:ℤ) - d ≤ excess39 s j) ∧
      (∀ j : ℕ, B+2 ≤ j → j+B+20 ≤ T+1 → (B:ℤ)+d ≤ excess39 s j) := by
  classical
  have lo := bill.lo
  by_cases ex : ∃ t, t+C ≤ B+20 ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨early,sp⟩ : t+C ≤ B+20 ∧ splitAt s t := Nat.find_spec ex
    have prior : ∀ k < t, ¬splitAt s k := fun k h e => Nat.find_min ex h ⟨by omega,e⟩
    let d := t+C-B
    have dist : d ≤ 20 := by unfold d; omega
    refine ⟨d,dist,?_,?_⟩
    · intro j l h
      have k : t+C ≤ B+d := by unfold d; omega
      have dis : (∀ r < j, 3 ≤ (moves s r).card) ∨ (B:ℤ) ≤ excess39 s j := by
        rcases le_total 99 j with big|small
        · exact (bill.persistent big h).imp_right And.left
        exact Or.inl (fun r hr => no_sparse99 (opening170 init) r (hr.trans_le small))
      rcases dis with many|paid
      · rcases le_total j t with pre|after
        · have x := timing56 init prior sp pre (by omega)
          unfold surplusH at x
          unfold excess39
          omega
        have q := surplus72O init prior sp
        have g := high_three_window s t j after (fun i _ e => many i e)
        unfold surplusH at q
        unfold excess39
        omega
      omega
    intro j l h
    by_cases p : d = 0
    · have := bill.steady (n:=j) (by omega) (by omega)
      omega
    exact reclaim86 price init bill (fun i hi => prior i (by unfold d at *;omega)) (by omega) (by omega)
  refine ⟨20,le_rfl,?_,?_⟩
  · intro j l h
    by_cases small : j ≤ 99
    · have := (bridge91 (verified39 init)).2.2 j small (by omega)
      unfold excess39
      omega
    have := bill.steady (n:=j) (by omega) h
    omega
  intro j l h
  exact reclaim86 price init bill (fun i hi sp => ex ⟨i,by omega,sp⟩) (by omega) h

#print axioms reclaim86
#print axioms rates86
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gain86.lean

```lean
import SumRate80
import Flex86
import Calendar60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {B T a n N : ℕ}

/-- The final linear height floor applies until date T+2. -/
theorem linear86 (bill : Rates80 z B T)
    (room : B+B ≤ T+19) (j : ℕ) (lo : T+1 ≤ j+B) (hi : j ≤ T+2) :
    (j:ℤ)+T+1 ≤ high z j := by
  have lb := bill.lo
  have h := bill.steady (n:=T+1-B) (by omega) (by omega)
  unfold excess39 at h
  have le : T+1-B ≤ j := by omega
  clear lo
  induction j,le using Nat.le_induction with
  | base => omega
  | succ j e ih =>
    have prev := ih (by omega)
    have := (advance_quota (s:=z) (q:=1) (n:=j) (by omega) (by decide)).2
    omega

theorem tail86 (bill : Rates80 z B T)
    (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ)
    (room : B+B ≤ T+19) (lo : T+1 ≤ n+B) (k : ℕ)
    (hi : n+2*k ≤ T+3) (le : n+2*k ≤ N) :
    net50 s n + (k:ℤ)*(T+3-(n:ℤ)-k) ≤ net50 s (n+2*k) := by
  have b := sumRate80 (a:=n) (k:=k) cmp le ((T:ℤ)-n) (-1) (by
    intro i h
    have w := linear86 bill room (n+2*i+1) (by omega) (by omega)
    unfold excess39
    omega)
  rwa [show (T:ℤ)-n+2+(-1)*(k-1:ℤ) = T+3-(n:ℤ)-k by ring] at b

/- Sum at odd dates. A single delay d is charged on 113 pairs and
    earned back on the final 113 pairs, independently of the split date. -/
set_option maxHeartbeats 1800000 in
theorem gain86 (init : Reached z 0) (price : Price86V z 226) (bill : Rates80 z 320 T)
    (top : 1200 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ) (far : 548 ≤ N) :
    67416 ≤ net50 s 548 := by
  have b := curve50 (verified39 init) (opening170 init) (k:=29)
    (fun i l => cmp i (by omega)) (by decide)
  change (2133:ℤ) ≤ net50 s 76 at b
  obtain ⟨d,_,early,late⟩ := rates86 price init bill
  have g0 := sumRate80 (a:=76) (k:=10) cmp (by omega) ((96:ℤ)-d) 2 (by
    intro i hi
    have w := early (76+2*i+1) (by omega) (by omega)
    omega)
  have g1 := sumRate80 (a:=96) (k:=93) cmp (by omega) ((135:ℤ)-d) 1 (by
    intro i hi
    have w := early (96+2*i+1) (by omega) (by omega)
    omega)
  have g2 := sumRate80 (a:=282) (k:=10) cmp (by omega) ((320:ℤ)-d) 0 (by
    intro i hi
    have w := early (282+2*i+1) (by omega) (by omega)
    omega)
  have g3 := sumRate80 (a:=302) (k:=10) cmp (by omega) ((320:ℤ)) 0 (by
    intro i hi
    have w := bill.steady (n:=302+2*i+1) (by omega) (by omega)
    omega)
  have g4 := sumRate80 (a:=322) (k:=113) cmp (by omega) ((320:ℤ)+d) 0 (by
    intro i hi
    have w := late (322+2*i+1) (by omega) (by omega)
    omega)
  norm_num at g0 g1 g2 g3 g4
  omega

theorem middle86 (init : Reached z 0) (price : Price86V z 226) (bill : Rates80 z 320 T)
    (top : 1200 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ)
    (k : ℕ) (kn : n = 548+2*k) (end' : n+320 ≤ T+2) (room : n ≤ N) :
    67416 + (k:ℤ)*322 ≤ net50 s n := by
  have x := gain86 init price bill top cmp (by omega)
  have z' := sumRate80 (a:=548) (k:=k) cmp (by omega) 320 0 (by
    intro i hi
    have w := bill.steady (n:=548+2*i+1) (by omega) (by omega)
    omega)
  rw [← kn,zero_mul, add_zero] at z'
  omega

theorem volume86 (op : ∀ z, Reached z 0 → Rates80 z 320 T)
    (price : ∀ z, Reached z 0 → Price86V z 226)
    (top : 1200 ≤ T) (k j : ℕ) (kn : n = 548+2*k)
    (end' : n+320 ≤ T+2) (lo : T+1 ≤ n+320) (target : N = n+2*j) (hi : N ≤ T+3)
    (s : Strategy) : 67416 + (k:ℤ)*322 + (j:ℤ)*(T+3-(n:ℤ)-j) ≤ net50 s N := by
  obtain ⟨z,init,w⟩ := transfer50 s N (by omega)
  have cmp (i : ℕ) (l : i ≤ N) := (w i l).1
  have p := middle86 init (price z init) (op z init) top cmp k kn end' (by omega)
  have q := tail86 (op z init) cmp (by omega) lo j (by omega) (by omega)
  rw [← target] at q
  omega

#print axioms gain86
#print axioms volume86
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## ExtraLabel80.lean

```lean
import Trails

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines

namespace Extra80
abbrev Bundle := Finset (Axis × V)

def Active (A : Finset V) (U : Bundle) (t : ℕ) (v : V) :=
  U ⊆ labels A ∧ ∀ e ∈ U, Link A e.1 e.2 t v

/-- Either an extra line segment has already been charged, or two further segments
on the same axis are one unit short of becoming available. -/
def Bank (A : Finset V) (t : ℕ) (v : V) :=
  ∃ U : Bundle, Active A U t v ∧ t+3 ≤ U.card ∧
    (t+4 ≤ U.card ∨ ∃ d b c, b ≠ c ∧ (d,b) ∈ labels A ∧ (d,c) ∈ labels A ∧
      (d,b) ∉ U ∧ (d,c) ∉ U ∧ Link A d b (t+1) v ∧ Link A d c (t+1) v)

variable {A : Finset V} {U : Bundle} {d : Axis} {b x y v : V} {t : ℕ}

lemma follow (h : Link A d b t y) (adj : v ∈ nbrs y) : Link A d b (t+1) v := by
  obtain ⟨x,j,hx,fx,short⟩ := h
  refine ⟨x,j,hx,fx,?_⟩
  have := slope adj d
  unfold gap at short ⊢
  omega

lemma same (h : Link A d b t y) (fixed : along d v = along d y) : Link A d b t v := by
  obtain ⟨x,j,hx,fx,short⟩ := h
  exact ⟨x,j,hx,fx,by unfold gap; rw [fixed];exact short⟩

lemma label (hb : b ∈ rim A) (fv : Foot A d b v) : (d,b) ∈ labels A :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hb⟩,entered fv⟩

lemma add (h : Active A U t y) (adj : v ∈ nbrs y) (hv : v ∈ ball A (t+1))
    (fresh : v ∉ ball A t) (inA : v ∈ A) (fixed : along d v = along d y) :
    ∃ b, Active A (insert (d,b) U) (t+1) v ∧ (d,b) ∉ U ∧ coord d b = coord d v := by
  obtain ⟨b,hb,fv⟩ := foot_exists inA d
  refine ⟨b,⟨insert_subset (label hb fv) h.1,?_⟩,?_,fv.1⟩
  · intro e he
    rcases mem_insert.mp he with rfl|prev
    · exact ⟨v,t+1,hv,fv,by simp [gap]⟩
    exact follow (h.2 e prev) adj
  intro used
  obtain ⟨x,j,hx,fx,short⟩ := h.2 (d,b) used
  change Foot A d b x at fx
  change (j:ℤ)+gap d x y ≤ t at short
  unfold gap at short
  have len : gap d x v ≤ ((t-j:ℕ):ℤ) := by unfold gap; omega
  have passed := walk_line fx fv hx len
  rw [Nat.add_sub_of_le (by omega : j ≤ t)] at passed
  exact fresh passed

lemma advance (h : Bank A t y) (adj : v ∈ nbrs y) (hv : v ∈ ball A (t+1))
    (fresh : v ∉ ball A t) (inA : v ∈ A) : Bank A (t+1) v := by
  obtain ⟨U,valid,big,extra⟩ := h
  obtain ⟨i,flat'⟩ := flat adj
  obtain ⟨a,now,na,_⟩ := add valid adj hv fresh inA flat'
  have size := card_insert_of_notMem na
  rcases extra with done|⟨d,b,c,ne,hb,hc,nb,nc,lb,lc⟩
  · exact ⟨_,now,by omega,.inl (by omega)⟩
  by_cases eq : i = d
  · subst i
    have out : (d,b) ∉ insert (d,c) U := by simp [ne,nb]
    have grown : (insert (d,b) (insert (d,c) U)).card = U.card+1+1 := by
      rw [card_insert_of_notMem out,card_insert_of_notMem nc]
    refine ⟨_,⟨insert_subset hb (insert_subset hc valid.1),?_⟩,by omega,.inl (by omega)⟩
    intro e he
    rcases mem_insert.mp he with rfl|rest
    · exact same lb flat'
    rcases mem_insert.mp rest with rfl|rest
    · exact same lc flat'
    exact follow (valid.2 e rest) adj
  refine ⟨_,now,by omega,.inr ⟨d,b,c,ne,hb,hc,?_,?_,follow lb adj,follow lc adj⟩⟩
  · simp [Ne.symm eq,nb]
  · simp [Ne.symm eq,nc]

lemma finish (h : Bank A t v) : t+4 ≤ (labels A).card := by
  obtain ⟨U,valid,_,extra⟩ := h
  rcases extra with done|⟨d,b,_,_,hb,_,nb,_⟩
  · exact done.trans (card_le_card valid.1)
  have size := card_le_card (insert_subset hb valid.1)
  rw [card_insert_of_notMem nb] at size
  omega

end Extra80
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Corner80.lean

```lean
import ExtraLabel80

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines

/-- First positive direction, then the negative of another. -/
def hop (a : Axis) : V :=
  (if a=0 then -1 else 0, if a=1 then -1 else 0, 1)

def turn (a b : Axis) : V := ((hop a).1 - (hop b).1, (hop a).2.1 - (hop b).2.1, 0)

abbrev Different (a b c : Axis) := a ≠ b ∧ b ≠ c ∧ a ≠ c

/-- The point projects off all three vertices of the path prefix. -/
abbrev Far (d : Axis) (x p q : V) :=
  coord d x ≠ coord d origin ∧ coord d x ≠ coord d p ∧ coord d x ≠ coord d q

set_option synthInstance.maxSize 4096 in
lemma geometry : ∀ a b c : Axis, Different a b c →
    hop b ∈ nbrs origin ∧ hop c ∈ nbrs origin ∧ hop b ≠ hop c ∧
    turn c a ∈ nbrs (hop c) ∧ turn a c ∈ nbrs (hop a) ∧
    hop b ≠ turn c a ∧ hop b ≠ turn a c ∧ turn c a ≠ turn a c ∧
    Far b (hop b) (hop a) (turn a b) ∧ gap b (hop b) (turn a b) ≤ 1 ∧
    Far a (turn c a) (hop a) (turn a b) ∧ gap a (turn c a) (turn a b) ≤ 0 ∧
    Far c (hop c) (hop a) (turn a b) ∧ gap c (hop c) (turn a b) ≤ 2 ∧
    Far c (turn a c) (hop a) (turn a b) ∧ gap c (turn a c) (turn a b) ≤ 1 ∧
    coord c (hop c) ≠ coord c (turn a c) := by decide

lemma pathShape {p q : V} (hp : p ∈ nbrs origin) (hq : q ∈ nbrs p) (ne : q ≠ origin) :
    ∃ a b c, Different a b c ∧ p = hop a ∧ q = turn a b := by
  simp [nbrs,origin] at hp
  rcases hp with rfl|rfl|rfl <;> simp [nbrs] at hq <;>
    rcases hq with rfl|rfl|rfl <;> first | exact (ne (by decide)).elim | decide

variable {A : Finset V} {U : Bundle} {d : Axis} {p q v : V} {s : Strategy} {m : ℕ}

/-- At most one initial neighbour and two total sites can have been protected. -/
lemma witnesses {a b c : Axis} (diff : Different a b c) (init : hop a ∈ burn s 1) :
    hop b ∈ burn s 1 ∨ turn c a ∈ burn s 2 ∨
      (hop c ∈ burn s 1 ∧ turn a c ∈ burn s 2) := by
  obtain ⟨hb,hc,ne,ca,ac,n1,n2,n3,_⟩ := geometry a b c diff
  rcases spread (origin_burn s 0) hb with burning|blocked
  · exact .inl burning
  have on : hop c ∈ burn s 1 := by
    apply (spread (origin_burn s 0) hc).resolve_right
    intro deny
    have h := card_le_card (show ({hop b,hop c} : Finset V) ⊆ walls s 1 by
      exact insert_subset blocked (singleton_subset_iff.mpr deny))
    have size : ({hop b,hop c} : Finset V).card = 2 := by simp [ne]
    have cap := walls_card s 1
    omega
  rcases spread on ca with alive|no
  · exact .inr (.inl alive)
  refine .inr (.inr ⟨on,(spread init ac).resolve_right ?_⟩)
  intro bad
  have h := card_le_card (show ({hop b,turn c a,turn a c} : Finset V) ⊆ walls s 2 by
    exact insert_subset (walls_mono s (by decide : 1 ≤ 2) blocked)
      (insert_subset no (singleton_subset_iff.mpr bad)))
  have size : ({hop b,turn c a,turn a c} : Finset V).card = 3 := by simp [n1,n2,n3]
  have cap := walls_card s 2
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## Path80.lean

```lean
import Corner80

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines
variable {A : Finset V} {U : Bundle} {x p q : V} {d : Axis} {s : Strategy} {m : ℕ}

def Local (U : Bundle) (p q : V) := ∀ e ∈ U,
  coord e.1 e.2 = coord e.1 origin ∨ coord e.1 e.2 = coord e.1 p ∨ coord e.1 e.2 = coord e.1 q

lemma initial (o : origin ∈ A) (pi : p ∈ A) (qi : q ∈ A) (edge : p ∈ nbrs origin)
    (next : q ∈ nbrs p) (first : q ∉ ball A 1) :
    ∃ U : Bundle, Active A U 2 q ∧ 5 ≤ U.card ∧ Local U p q := by
  obtain ⟨B,sub,big,link⟩ := segments (v:=origin) (t:=0) o (by rw [ball];simp)
    (fun j h => by omega)
  have h1 : p ∈ ball A 1 := by
    rw [ball]
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨origin, mem_singleton.mpr rfl,edge⟩,pi⟩)
  have n1 : p ∉ ball A 0 := by
    intro bad
    apply first
    rw [ball]
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,bad,next⟩,qi⟩)
  have h2 : q ∈ ball A 2 := by
    rw [ball]
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,h1,next⟩,qi⟩)
  obtain ⟨i,fi⟩ := flat edge
  obtain ⟨j,fj⟩ := flat next
  obtain ⟨b,b1,nb,eb⟩ := add (t:=0) ⟨sub,link⟩ edge h1 n1 pi fi
  obtain ⟨c,b2,nc,ec⟩ := add b1 next h2 first qi fj
  refine ⟨_,b2,?_,?_⟩
  · rw [card_insert_of_notMem nc,card_insert_of_notMem nb]
    omega
  intro e he
  rcases mem_insert.mp he with rfl|rest
  · exact .inr (.inr ec)
  rcases mem_insert.mp rest with rfl|prev
  · exact .inr (.inl eb)
  obtain ⟨z,k,hz,fz,g⟩ := link e prev
  have zero : k = 0 := by unfold gap at g; omega
  subst k
  have eq : z = origin := mem_singleton.mp hz
  subst z
  exact .inl fz.1

lemma unused (h : Local U p q) (z : Far d x p q)
    (o : origin ∈ A) {j t : ℕ} (seen : x ∈ ball A j) (close : (j:ℤ)+gap d x q ≤ t) :
    ∃ b, (d,b) ∈ labels A ∧ (d,b) ∉ U ∧ Link A d b t q ∧ coord d b = coord d x := by
  obtain ⟨b,hb,fx⟩ := foot_exists (inner o j seen) d
  refine ⟨b,label hb fx,?_,⟨x,j,seen,fx,close⟩,fx.1⟩
  intro mem
  have e := h (d,b) mem
  change coord d b = coord d origin ∨ coord d b = coord d p ∨ coord d b = coord d q at e
  rw [fx.1] at e
  exact e.elim z.1 (fun w => w.elim z.2.1 z.2.2)

lemma credit (h : Active A U 2 q) (big : 5 ≤ U.card)
    {b : V} (hb : (d,b) ∈ labels A) (nb : (d,b) ∉ U)
    (link : Link A d b 2 q) : Bank A 2 q := by
  have size := card_insert_of_notMem nb
  refine ⟨_,⟨insert_subset hb h.1,?_⟩,by omega,.inl (by omega)⟩
  intro e he
  rcases mem_insert.mp he with rfl|prev
  · exact link
  exact h.2 e prev

lemma start (late : 2 ≤ m) (hp : p ∈ burn s 1) (edge : p ∈ nbrs origin) (next : q ∈ nbrs p)
    (hq : q ∈ burn s 2) (first : q ∉ burn s 1) : Bank (burn s m) 2 q := by
  have o := origin_burn s m
  have le : 1 ≤ m := by omega
  have ne : q ≠ origin := fun eq => first (eq.symm ▸ origin_burn s 1)
  obtain ⟨a,b,c,diff,rfl,rfl⟩ := pathShape edge next ne
  obtain ⟨U,h,big,loc⟩ := initial o (burn_mono s le hp) (burn_mono s late hq) edge next
    (by rwa [inside_game s le])
  obtain ⟨_,_,_,_,_,_,_,_,db,gb,da,ga,dc,gc,de,ge,ne'⟩ := geometry a b c diff
  rcases witnesses diff hp with y|y|⟨y,z⟩
  · rw [←inside_game s le] at y
    obtain ⟨b',hb,nb,lb,_⟩ := unused loc db o y (t:=2) (by omega)
    exact credit h big hb nb lb
  · rw [←inside_game s late] at y
    obtain ⟨b',hb,nb,lb,_⟩ := unused loc da o y (t:=2) (by omega)
    exact credit h big hb nb lb
  rw [←inside_game s le] at y
  rw [←inside_game s late] at z
  obtain ⟨u,hu,nu,lu,eu⟩ := unused loc dc o y (t:=3) (by omega)
  obtain ⟨v,hv,nv,lv,ev⟩ := unused loc de o z (t:=3) (by omega)
  have uv : u ≠ v := fun eq => ne' (eu.symm.trans ((congrArg (coord c) eq).trans ev))
  exact ⟨U,h,big,.inr ⟨c,u,v,uv,hu,hv,nu,nv,lu,lv⟩⟩

#print axioms start
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## ExtraLive80.lean

```lean
import Path80
import Inside43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {s : Strategy} {t m : ℕ} {v : V}

namespace Extra80

lemma parent (hit : v ∈ burn s (t+1)) (first : v ∉ burn s t) :
    ∃ y ∈ burn s t, v ∈ nbrs y := by
  rw [burn_step] at hit
  exact mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp hit).resolve_left first)).1

lemma path (late : 2 ≤ t) (le : t ≤ m) (hit : v ∈ burn s t)
    (first : ∀ j < t, v ∉ burn s j) : Bank (burn s m) t v := by
  induction t,late using Nat.le_induction generalizing v with
  | base =>
    obtain ⟨p,hp,edge⟩ := parent hit (first 1 (by decide))
    have no : p ∉ burn s 0 := fun e => first 1 (by decide)
      ((spread e edge).resolve_right (fun z =>
        disjoint_left.mp (burn_free s 2) hit (walls_mono s (by decide : 1 ≤ 2) z)))
    obtain ⟨x,hx,adj⟩ := parent hp no
    have eq : x = origin := mem_singleton.mp hx
    subst x
    exact start le hp adj edge hit (first 1 (by decide))
  | succ t _ ih =>
    obtain ⟨p,hp,edge⟩ := parent hit (first t (by omega))
    have prev (j : ℕ) (h : j < t) : p ∉ burn s j := by
      intro e
      apply first (j+1) (by omega)
      exact (spread e edge).resolve_right (fun z =>
        disjoint_left.mp (burn_free s (t+1)) hit (walls_mono s (by omega : j+1 ≤ t+1) z))
    have prior : t ≤ m := by omega
    exact advance (ih prior hp prev) edge (by rwa [inside_game s le])
      (by rw [inside_game s prior];exact first t (by omega)) (burn_mono s le hit)

end Extra80

/-- Compared with the usual segment count, one extra label is forced by
the two initial protection deadlines. -/
theorem live_labels80 (growing : ¬ Contained (play s t)) (le : t ≤ m) (late : 2 ≤ t) :
    t+4 ≤ (labels (burn s m)).card := by
  have fresh : ∃ v ∈ burn s t, ∀ j < t, v ∉ burn s j := by
    cases t with
    | zero => omega
    | succ t =>
      by_contra! no
      apply growing
      apply Bridge.equality
      apply Subset.antisymm (burn_mono s (Nat.le_succ _))
      intro v hv
      obtain ⟨i,lt,h⟩ := no v hv
      exact burn_mono s (by omega : i ≤ t) h
  obtain ⟨v,e,p⟩ := fresh
  exact Extra80.finish (Extra80.path late le e p)

#print axioms live_labels80
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Arms44.lean

```lean
import Trails
/-! Three branches separated after a fixed cutoff force a quadratic
    amount of fire. The separation need hold only through the tested date. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {A B C E : Finset V} {s : Strategy} {k t j : ℕ}

/-- A union of components after deleting the date-k fire, containing a
    vertex first reached at date t. No assumption about the future. -/
def Arm (s : Strategy) (k t : ℕ) (B : Finset V) : Prop :=
  B ⊆ burn s t \ burn s k ∧
  (∀ x ∈ B, ∀ y ∈ nbrs x, y ∈ burn s t → y ∈ B ∨ y ∈ burn s k) ∧
  ∃ x ∈ B, x ∉ burn s (t-1)

def Triple (s : Strategy) (k t : ℕ) : Prop :=
  ∃ A B C, Arm s k t A ∧ Arm s k t B ∧ Arm s k t C ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

theorem smaller_ball (sub : A ⊆ B) (t : ℕ) : ball A t ⊆ ball B t := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    rw [ball,ball]
    refine union_subset_union ih (inter_subset_inter ?_ sub)
    intro x h
    obtain ⟨y,m,v⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨y,ih m,v⟩

theorem Arm.time (h : Arm s k t B) : k < t := by
  obtain ⟨x,m,_⟩ := h.2.2
  obtain ⟨a,b⟩ := mem_sdiff.mp (h.1 m)
  exact lt_of_not_ge (fun l => b (burn_mono s l a))

theorem Arm.prev (h : Arm s k (t+1) B) (lt : k < t) : Arm s k t (B ∩ burn s t) := by
  have le : burn s t ⊆ burn s (t+1) := burn_mono s (Nat.le_succ _)
  refine ⟨fun _ a => mem_sdiff.mpr ⟨(mem_inter.mp a).2,
    (mem_sdiff.mp (h.1 (mem_inter.mp a).1)).2⟩,?_,?_⟩
  · intro x hx y e u
    exact (h.2.1 x (mem_inter.mp hx).1 y e (le u)).imp_left fun a => mem_inter.mpr ⟨a,u⟩
  obtain ⟨x,m,late⟩ := h.2.2
  have now := (mem_sdiff.mp (h.1 m)).1
  rw [burn_step] at now
  rw [Nat.add_sub_cancel] at late
  obtain ⟨adj,free⟩ := mem_sdiff.mp ((mem_union.mp now).resolve_left late)
  obtain ⟨y,yh,e⟩ := mem_biUnion.mp adj
  have last : y ∉ burn s (t-1) := by
    intro p
    rcases spread p e with u|u
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at u
      exact late u
    exact free (walls_mono s (by omega : t-1+1 ≤ t+1) u)
  have b := (h.2.1 _ m _ (reverse_nbr e) (le yh)).resolve_right
    (fun l => last (burn_mono s (by omega : k ≤ t-1) l))
  exact ⟨y,mem_inter.mpr ⟨b,yh⟩,last⟩

theorem Triple.prev (h : Triple s k (t+1)) (lt : k < t) : Triple s k t := by
  obtain ⟨A,B,C,a,b,c,x,y,z⟩ := h
  exact ⟨_,_,_,a.prev lt,b.prev lt,c.prev lt,
    Disjoint.mono inter_subset_left inter_subset_left x,
    Disjoint.mono inter_subset_left inter_subset_left y,
    Disjoint.mono inter_subset_left inter_subset_left z⟩

theorem Arm.restricted (h : Arm s k t B) (jt : j ≤ t) :
    burn s j ∩ (burn s k ∪ B) ⊆ ball (burn s k ∪ B) j := by
  induction j with
  | zero => exact inter_subset_left
  | succ j ih =>
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    by_cases early : j+1 ≤ k
    · apply smaller_ball (show burn s k ⊆ burn s k ∪ B from subset_union_left) (j+1)
      rwa [inside_game s early]
    have prev := ih (by omega)
    rw [ball]
    rcases mem_union.mp b with l|l
    · exact mem_union_left _ (prev (mem_inter.mpr
        ⟨burn_mono s (by omega : k ≤ j) l,b⟩))
    rw [burn_step] at a
    rcases mem_union.mp a with v|v
    · exact mem_union_left _ (prev (mem_inter.mpr ⟨v,b⟩))
    obtain ⟨y,m,e⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
    have good := h.2.1 x l y (reverse_nbr e) (burn_mono s (by omega : j ≤ t) m)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨y,
      prev (mem_inter.mpr ⟨m,mem_union.mpr good.symm⟩),e⟩,b⟩)

def part (A B : Finset V) := (labels A).filter fun p => ahead p.1 p.2 ∈ B

theorem Arm.charge (h : Arm s k t B) :
    t+3 ≤ (labels (burn s k)).card + (part (burn s t) B).card := by
  let C := burn s k ∪ B
  have sub : C ⊆ burn s t :=
    union_subset (burn_mono s h.time.le) (h.1.trans sdiff_subset)
  obtain ⟨x,m,l⟩ := h.2.2
  have hit : x ∈ ball C t := h.restricted le_rfl (mem_inter.mpr
    ⟨(mem_sdiff.mp (h.1 m)).1,mem_union_right _ m⟩)
  have early (i : ℕ) (lt : i < t) : x ∉ ball C i := by
    intro e
    have u := smaller_ball sub i e
    rw [inside_game s lt.le] at u
    exact l (burn_mono s (by omega : i ≤ t-1) u)
  obtain ⟨U,p,big,_⟩ := segments (mem_union_left B (origin_burn s k)) hit early
  have map : labels C ⊆ labels (burn s k) ∪ part (burn s t) B := by
    rintro ⟨d,y⟩ e
    obtain ⟨a,f⟩ := mem_filter.mp e
    obtain ⟨d',b⟩ := mem_product.mp a
    have out := (mem_rim.mp b).1
    have g : y ∈ nbrs (ahead d y) := reverse_nbr (oriented_ends d y).2.2.2.2.1
    rcases mem_union.mp f with old|new
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨d',
        mem_rim.mpr ⟨fun z => out (mem_union_left _ z),_,old,g⟩⟩,old⟩)
    have outside : y ∉ burn s t := fun z =>
      out (mem_union.mpr (h.2.1 _ new _ g z).symm)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨d',mem_rim.mpr ⟨outside,_,sub f,g⟩⟩,sub f⟩,new⟩)
  exact big.trans ((card_le_card (p.trans map)).trans (card_union_le _ _))

theorem disjoint_part (h : Disjoint B C) : Disjoint (part A B) (part A C) :=
  disjoint_left.mpr fun _ m n => disjoint_left.mp h (mem_filter.mp m).2 (mem_filter.mp n).2

theorem Triple.labels_bound (h : Triple s k t) :
    3*(t+3) ≤ 3*(labels (burn s k)).card + (labels (burn s t)).card := by
  obtain ⟨A,B,C,a,b,c,x,y,z⟩ := h
  have all : part (burn s t) A ∪ part (burn s t) B ∪ part (burn s t) C ⊆ labels (burn s t) :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have count := card_le_card all
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_part y,disjoint_part z⟩),
      card_union_of_disjoint (disjoint_part x)] at count
  have := a.charge
  have := b.charge
  have := c.charge
  omega

#print axioms Arm.charge
#print axioms Triple.prev
#print axioms Triple.labels_bound
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Contacts45.lean

```lean
import Arms44
/-! Count edges twice, once at each of two consecutive dates. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset
variable {A B C P F : Finset V} {s : Strategy} {t : ℕ}

def crossCount (A B : Finset V) : ℕ := ∑ x ∈ A, (nbrs x ∩ B).card

theorem cross_swap (A B : Finset V) : crossCount A B = crossCount B A := by
  have count (T : Finset V) (x : V) :
      (nbrs x ∩ T).card = ∑ y ∈ T, if y ∈ nbrs x then 1 else 0 := by
    rw [←sum_filter,show T.filter (fun y => y ∈ nbrs x) = nbrs x ∩ T by ext; simp [and_comm]]
    simp
  simp_rw [crossCount,count]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ =>
    if_congr ⟨reverse_nbr,reverse_nbr⟩ rfl rfl))

theorem cross_bound (A B : Finset V) : crossCount A B ≤ 3*A.card := by
  have h := sum_le_sum (s:=A) (fun x _ => (card_le_card
    (show nbrs x ∩ B ⊆ nbrs x from inter_subset_left)).trans (three x).le)
  simpa [crossCount,Nat.mul_comm] using h

theorem contacts (A : Finset V) (x : V) :
    (nbrs x ∩ A).card = unitCost A 0 x + unitCost A 1 x + unitCost A 2 x := by
  rw [show nbrs x ∩ A = (nbrs x).filter (fun y => y ∈ A) by ext; simp]
  rw [card_eq_sum_ones,sum_filter]
  rcases x with ⟨i,j,e⟩
  have n : i ≠ i-1 := by omega
  have m : j ≠ j-1 := by omega
  have T (x y z : V) (h : x ∉ ({y,z} : Finset V)) (ne : y ≠ z) :
      (∑ v ∈ ({x,y,z} : Finset V), if v ∈ A then 1 else 0) =
        (if x ∈ A then 1 else 0)+((if y ∈ A then 1 else 0)+(if z ∈ A then 1 else 0)) := by
    rw [sum_insert h,sum_insert (by simpa using ne),sum_singleton]
  fin_cases e
  · rw [nbrs,if_pos (by rfl),T _ _ _ (by simp [n,m]) (by simp [Ne.symm n])]
    simp [unitCost,ahead,lower,higher,add_comm,add_left_comm]
  rw [nbrs,if_neg (by simp),T _ _ _ (by simp) (by simp)]
  simp [unitCost,ahead,lower,higher,add_comm,add_assoc]

theorem label_edges (A : Finset V) : (labels A).card = crossCount (rim A) A := by
  simp_rw [cost_all,crossCount,contacts]

theorem cross_union (dis : Disjoint B C) (A : Finset V) :
    crossCount (B ∪ C) A = crossCount B A + crossCount C A := sum_union dis

theorem cross_mono (h : B ⊆ C) (A : Finset V) : crossCount B A ≤ crossCount C A :=
  sum_le_sum_of_subset h

theorem charge_first (A B P : Finset V) (reach : rim A ⊆ B ∪ P) :
    (labels A).card ≤ 3*P.card + crossCount (B \ A) A := by
  rw [label_edges]
  have inc : rim A ⊆ P ∪ (B \ A) := by
    intro x h
    rcases mem_union.mp (reach h) with b|b
    · exact mem_union_right _ (mem_sdiff.mpr ⟨b,(mem_rim.mp h).1⟩)
    exact mem_union_left _ b
  have e : crossCount (P ∪ (B \ A)) A ≤ crossCount P A + crossCount (B \ A) A := by
    unfold crossCount
    rw [←sum_union_inter]
    exact Nat.le_add_right _ _
  exact (cross_mono inc A).trans (e.trans (Nat.add_le_add_right (cross_bound _ _) _))

theorem charge_next (sub : A ⊆ B) (reach : rim A ⊆ B ∪ P) :
    (labels B).card ≤ 3*P.card + crossCount (B \ A) (rim B) := by
  rw [label_edges,cross_swap]
  have e : crossCount B (rim B) = crossCount A (rim B) + crossCount (B \ A) (rim B) := by
    rw [←cross_union (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a),
      union_sdiff_of_subset sub]
  rw [e]
  refine Nat.add_le_add_right ?_ _
  have h : crossCount A (rim B) ≤ crossCount A P := by
    refine sum_le_sum fun x m => card_le_card ?_
    intro y v
    obtain ⟨q,k⟩ := mem_inter.mp v
    have o := (mem_rim.mp k).1
    have a : y ∈ rim A := mem_rim.mpr ⟨fun p => o (sub p),x,m,q⟩
    exact mem_inter.mpr ⟨q,(mem_union.mp (reach a)).resolve_left o⟩
  exact h.trans ((cross_swap _ _).le.trans (cross_bound _ _))

theorem charge_pair (sub : A ⊆ B) (reach : rim A ⊆ B ∪ P) :
    (labels A).card + (labels B).card + 3*A.card ≤ 6*P.card + 3*B.card := by
  have h := charge_first A B P reach
  have g := charge_next sub reach
  have f : crossCount (B \ A) A + crossCount (B \ A) (rim B) ≤ 3*(B \ A).card := by
    rw [cross_swap _ A,cross_swap _ (rim B)]
    have d : Disjoint A (rim B) := disjoint_left.mpr fun _ a b => (mem_rim.mp b).1 (sub a)
    rw [←cross_union d,cross_swap]
    exact cross_bound _ _
  have := card_sdiff_add_card_eq_card sub
  omega

theorem two_labels (s : Strategy) (t : ℕ) :
    (labels (burn s t)).card + (labels (burn s (t+1))).card + 3*(burn s t).card ≤
      6*(t+1) + 3*(burn s (t+1)).card := by
  have reach : rim (burn s t) ⊆ burn s (t+1) ∪ walls s (t+1) := by
    intro x m
    obtain ⟨_,y,n,e⟩ := mem_rim.mp m
    exact mem_union.mpr (spread n e)
  have k := charge_pair (burn_mono s (show t ≤ t+1 by omega)) reach
  have := walls_card s (t+1)
  omega

#print axioms label_edges
#print axioms charge_pair
#print axioms two_labels
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Family80.lean

```lean
import Brick
import Mathlib.Data.Fin.VecNotation

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset

/- Twice the three axial coordinates, so all differences are integral. -/
namespace Contact80

def evenP (p : Point) : Bool := decide ((p.1 + p.2) % 2 = 0)

def xyz (p : Point) : Fin 3 → ℤ :=
  ![p.1 - p.2 + (p.1 + p.2) % 2, -p.1 - p.2 + (p.1 + p.2) % 2, 2 * p.2]

def step (p : Point) : Fin 3 → Point :=
  let t : ℤ := if evenP p then 1 else -1
  ![(p.1 + t, p.2), (p.1 - t, p.2), (p.1, p.2 + t)]

def jump (c : Bool) (d k : Fin 3) : ℤ :=
  if d = k then (if c then 2 else -2) else 0

lemma step_adj (p : Point) (d : Fin 3) : Adj p (step p d) := by
  fin_cases d <;> simp [Adj, step, evenP, Int.even_iff] <;> split_ifs <;> omega

lemma adj_step {p q : Point} (h : Adj p q) : ∃ d : Fin 3, q = step p d := by
  simp only [Adj, Int.even_iff] at h
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  simp [step, evenP, Prod.ext_iff]
  split_ifs <;> omega

lemma xyz_step (p : Point) (d k : Fin 3) :
    xyz (step p d) k = xyz p k + jump (evenP p) d k := by
  fin_cases d <;> fin_cases k <;>
    simp [step, xyz, jump, evenP] <;> split_ifs <;> omega

def plus : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
def minus : Fin 6 → Fin 3 := ![1,2,0,2,0,1]
def score (i : Fin 6) (p : Point) : ℤ := xyz p (plus i) - xyz p (minus i)
def gain (c : Bool) (i : Fin 6) (d : Fin 3) : ℤ :=
  jump c d (plus i) - jump c d (minus i)

lemma score_step (i : Fin 6) (p : Point) (d : Fin 3) :
    score i (step p d) = score i p + gain (evenP p) i d := by
  unfold score gain
  rw [xyz_step, xyz_step]
  omega

lemma gain_pos : ∀ c i, ∃ d, 0 < gain c i d := by decide
lemma gain_neg : ∀ c i d e, gain c i d < 0 → gain c i e < 0 → d = e := by decide
lemma gain_share : ∀ c i j, i ≠ j → ∀ d, 0 < gain c i d → 0 < gain c j d →
    ∀ e, 0 ≤ gain c i e ∨ 0 ≤ gain c j e := by decide

lemma reverse {p q : Point} (h : Adj p q) : Adj q p := by
  simp only [Adj, Int.even_iff] at *
  omega

lemma higher (i : Fin 6) (p : Point) : ∃ w, Adj p w ∧ score i p < score i w := by
  obtain ⟨d,hd⟩ := gain_pos (evenP p) i
  refine ⟨step p d, step_adj p d, ?_⟩
  rw [score_step]
  omega

lemma lower_unique {i : Fin 6} {p q w : Point} (h : Adj p w) (k : Adj q w)
    (hp : score i p < score i w) (hq : score i q < score i w) : p = q := by
  obtain ⟨d,rfl⟩ := adj_step (reverse h)
  obtain ⟨e,rfl⟩ := adj_step (reverse k)
  rw [score_step] at hp hq
  exact congrArg (step w) (gain_neg (evenP w) i d e (by omega) (by omega))

lemma shared {i j : Fin 6} {p w b : Point} (ne : i ≠ j) (h : Adj p w) (k : Adj p b)
    (hi : score i p < score i w) (hj : score j p < score j w) :
    score i p ≤ score i b ∨ score j p ≤ score j b := by
  obtain ⟨d,rfl⟩ := adj_step h
  obtain ⟨e,rfl⟩ := adj_step k
  rw [score_step] at hi hj
  have := gain_share (evenP p) i j ne d (by omega) (by omega) e
  rw [score_step, score_step]
  omega

end Contact80


/-- Single-contact exits in the six positive score directions.
We include all maximizing vertices for each score, even in a tie. -/
lemma hexContactFamilies (A B : Finset Point) (u : ↥B → ↥A) (ha : A.Nonempty)
    (hb : ∀ w, w ∈ B ↔ w ∉ A ∧ ∃! v : ↥A, Adj v.val w)
    (hu : ∀ w, Adj (u w).val w.val) :
    ∃ g : Fin 6 → Finset ↥B, (∀ i, (g i).Nonempty) ∧
      (∀ i j, i ≠ j → ∀ w ∈ g i, w ∈ g j → ∀ b : ↥A, Adj (u w).val b.val →
        ∃ y ∈ g i ∪ g j, u y = b) := by
  classical
  let top (i : Fin 6) (x : ↥A) := ∀ z : ↥A, Contact80.score i z.val ≤ Contact80.score i x.val
  let g (i : Fin 6) := univ.filter fun w : ↥B =>
    top i (u w) ∧ Contact80.score i (u w).val < Contact80.score i w.val
  have exit_at (i : Fin 6) (x : ↥A) (hx : top i x) : ∃ w ∈ g i, u w = x := by
    obtain ⟨w, hw, inc⟩ := Contact80.higher i x.val
    have out : w ∉ A := fun bad => inc.not_ge (hx ⟨w, bad⟩)
    have unique (a : ↥A) (adj : Adj a.val w) : a = x :=
      Subtype.ext (Contact80.lower_unique adj hw (lt_of_le_of_lt (hx a) inc) inc)
    have mem : w ∈ B := (hb w).mpr ⟨out, x, hw, unique⟩
    have eq : u ⟨w,mem⟩ = x := unique _ (hu _)
    refine ⟨⟨w,mem⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, eq⟩
    rw [eq]
    exact ⟨hx,inc⟩
  refine ⟨g, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha', h⟩ := A.exists_max_image (Contact80.score i) ha
    obtain ⟨w, hw, _⟩ := exit_at i ⟨a,ha'⟩ (fun z => h z.val z.property)
    exact ⟨w,hw⟩
  intro i j ne w hi hj b edge
  obtain ⟨mi,si⟩ := (mem_filter.mp hi).2
  obtain ⟨mj,sj⟩ := (mem_filter.mp hj).2
  rcases Contact80.shared ne (hu w) edge si sj with h | h
  · obtain ⟨y,hy,e⟩ := exit_at i b (fun z => (mi z).trans h)
    exact ⟨y, mem_union.mpr (.inl hy), e⟩
  · obtain ⟨y,hy,e⟩ := exit_at j b (fun z => (mj z).trans h)
    exact ⟨y, mem_union.mpr (.inr hy), e⟩

#print axioms hexContactFamilies
end Bio.hexagonal_grid_firefighter_one_per_turn
```

## CountContacts80.lean

```lean
import Family80

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset

/- The following abstract counting lemma is reproduced from
thatoneguy006, board #3, desk note #23113. -/
lemma singleContactHall {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : V → V → Prop) (u : W → V) (g : Fin 6 → Finset W)
    (cut : ∀ A : Finset V, A.Nonempty → A ≠ univ → ∃ a ∈ A, ∃ b ∉ A, G a b)
    (occurs : ∀ i, (g i).Nonempty)
    (shared : ∀ i j, i ≠ j → ∀ w ∈ g i, w ∈ g j →
      ∀ b, G (u w) b → ∃ y ∈ g i ∪ g j, u y = b) :
    min 6 (Fintype.card V) ≤ Fintype.card W := by
  by_cases small : Fintype.card V ≤ Fintype.card W
  · exact le_trans (min_le_right _ _) small
  have hall (T : Finset (Fin 6)) : T.card ≤ (T.biUnion g).card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_contra! bad
      have reuse (i : Fin 6) (hi : i ∈ T) (w : W) (hw : w ∈ g i) :
          ∃ j ∈ T, i ≠ j ∧ w ∈ g j := by
        have lower := ih (T.erase i) (erase_ssubset hi)
        rw [card_erase_of_mem hi] at lower
        have main : w ∈ T.biUnion g := mem_biUnion.mpr ⟨i, hi, hw⟩
        have mem : w ∈ (T.erase i).biUnion g := by
          by_contra miss
          have sub : (T.erase i).biUnion g ⊆ (T.biUnion g).erase w := by
            intro a ha
            refine mem_erase.mpr ⟨?_, ?_⟩
            · exact fun eq => miss (eq ▸ ha)
            obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp ha
            exact mem_biUnion.mpr ⟨j, (mem_erase.mp hj).2, hj'⟩
          have h := card_le_card sub
          rw [card_erase_of_mem main] at h
          have pos := card_pos.mpr (show (T.biUnion g).Nonempty from ⟨w, main⟩)
          omega
        obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp mem
        exact ⟨j, (mem_erase.mp hj).2, (mem_erase.mp hj).1.symm, hj'⟩
      let A := (T.biUnion g).image u
      have ne : A.Nonempty := by
        obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card by omega)
        obtain ⟨w, hw⟩ := occurs i
        exact ⟨u w, mem_image.mpr ⟨w, mem_biUnion.mpr ⟨i,hi,hw⟩, rfl⟩⟩
      have proper : A ≠ univ := by
        intro eq
        have h : A.card ≤ Fintype.card W := le_trans card_image_le (card_le_univ _)
        rw [eq, card_univ] at h
        exact small h
      obtain ⟨a, ha, b, hb, e⟩ := cut A ne proper
      obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
      obtain ⟨i, hi, wi⟩ := mem_biUnion.mp hw
      obtain ⟨j, hj, hij, wj⟩ := reuse i hi w wi
      obtain ⟨y, hy, rfl⟩ := shared i j hij w wi wj b e
      apply hb
      refine mem_image.mpr ⟨y, mem_biUnion.mpr ?_, rfl⟩
      rcases mem_union.mp hy with h | h
      · exact ⟨i, hi, h⟩
      · exact ⟨j, hj, h⟩
  apply le_trans (min_le_left _ _)
  simpa using (hall univ).trans (card_le_univ _)

/-- Every connected finite brick-wall region has at least six exterior sites
with just one contact, or at least as many as its size if smaller. -/
theorem hexSingleContactBound (A B : Finset Point) (ha : A.Nonempty)
    (hb : ∀ w, w ∈ B ↔ w ∉ A ∧ ∃! v : ↥A, Adj v.val w)
    (cut : ∀ C : Finset ↥A, C.Nonempty → C ≠ univ →
      ∃ a ∈ C, ∃ b ∉ C, Adj a.val b.val) :
    min 6 A.card ≤ B.card := by
  classical
  have contacts (w : ↥B) := ((hb w.val).mp w.property).2.exists
  choose u hu using contacts
  obtain ⟨g,occurs,shared⟩ := hexContactFamilies A B u ha hb hu
  simpa only [Fintype.card_coe] using
    singleContactHall (fun a b => Adj a.val b.val) u g cut occurs shared

#print axioms singleContactHall
#print axioms hexSingleContactBound

end Bio.hexagonal_grid_firefighter_one_per_turn
```

## Single80.lean

```lean
import Inside43
import Brick
import Contacts45
import CountContacts80

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Bridge

theorem memBrick80 (A : Finset V) (x : V) :
    brick x ∈ A.image brick ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact Bridge.injective e ▸ hy
  · exact mem_image_of_mem _

theorem uniqueContact80 (A : Finset V) (x : V) :
    hits A x = 1 ↔ ∃! a : ↥(A.image brick), Adj a.val (brick x) := by
  rw [hits, ← contacts, card_eq_one]
  have edge (a : ↥(A.image brick)) (e : Adj a.val (brick x)) :
      cell a.val ∈ nbrs x ∩ A := by
    refine mem_inter.mpr ⟨reverse_nbr ((Bridge.neighbour _ _).mp ?_), ?_⟩
    · simpa only [brick_cell] using e
    · exact (memBrick80 _ _).mp (by simpa only [brick_cell] using a.property)
  constructor
  · rintro ⟨y,eq⟩
    obtain ⟨n,hy⟩ := mem_inter.mp (show y ∈ nbrs x ∩ A by rw [eq]; simp)
    refine ⟨⟨brick y, (memBrick80 A y).mpr hy⟩, (Bridge.neighbour _ _).mpr (reverse_nbr n), ?_⟩
    intro a e
    have m := edge a e
    rw [eq,mem_singleton] at m
    apply Subtype.ext
    exact (brick_cell _).symm.trans (congrArg brick m)
  rintro ⟨a,p,unique⟩
  refine ⟨cell a.val, ?_⟩
  ext y
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨n,hy⟩ := mem_inter.mp h
    have eq := unique ⟨brick y, (memBrick80 A y).mpr hy⟩ ((Bridge.neighbour _ _).mpr (reverse_nbr n))
    exact (cell_brick _).symm.trans (congrArg (fun z => cell z.val) eq)
  · rintro rfl
    exact edge a p

theorem singleRim80 (A : Finset V) (p : Point) :
    p ∈ ((rim A).filter (fun x => hits A x = 1)).image brick ↔
    p ∉ A.image brick ∧ ∃! a : ↥(A.image brick), Adj a.val p := by
  suffices h : ∀ x, brick x ∈ ((rim A).filter (fun x => hits A x = 1)).image brick ↔
      brick x ∉ A.image brick ∧ ∃! a : ↥(A.image brick), Adj a.val (brick x) by
    simpa only [brick_cell] using h (cell p)
  intro x
  rw [memBrick80,mem_filter,mem_rim,uniqueContact80,memBrick80]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨out,q⟩
  refine ⟨⟨out,?_⟩,q⟩
  obtain ⟨a,e,_⟩ := q
  obtain ⟨y,h,e'⟩ := mem_image.mp a.property
  rw [←e'] at e
  exact ⟨y,h,(Bridge.neighbour _ _).mp e⟩

theorem fireCut80 (s : Strategy) (m : ℕ) (C : Finset ↥((burn s m).image brick))
    (ne : C.Nonempty) (proper : C ≠ univ) :
    ∃ a ∈ C, ∃ b ∉ C, Adj a.val b.val := by
  by_contra fail
  have same (a b : ↥((burn s m).image brick)) (e : Adj a.val b.val) :
      a ∈ C ↔ b ∈ C := by
    constructor
    · intro h
      exact of_not_not (fun no => fail ⟨a,h,b,no,e⟩)
    · intro h
      exact of_not_not (fun no => fail ⟨b,h,a,no,Contact80.reverse e⟩)
  let node (x : V) (h : x ∈ burn s m) : ↥((burn s m).image brick) :=
    ⟨brick x,(memBrick80 _ _).mpr h⟩
  let root := node origin (origin_burn s m)
  have path (n : ℕ) (le : n ≤ m) (x : V) (h : x ∈ burn s n) :
      node x (burn_mono s le h) ∈ C ↔ root ∈ C := by
    induction n generalizing x with
    | zero =>
      have e : x = origin := mem_singleton.mp h
      subst x
      exact Iff.rfl
    | succ n ih =>
      have prev := (Nat.le_succ n).trans le
      have hx := h
      rw [burn_step] at hx
      rcases mem_union.mp hx with old | new
      · exact ih prev x old
      obtain ⟨y,hy,adj⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
      exact (same (node x (burn_mono s le h)) (node y (burn_mono s prev hy))
        ((Bridge.neighbour _ _).mpr (reverse_nbr adj))).trans (ih prev y hy)
  have all (a : ↥((burn s m).image brick)) : a ∈ C ↔ root ∈ C := by
    obtain ⟨x,h,e⟩ := mem_image.mp a.property
    have eq : a = node x h := Subtype.ext e.symm
    rw [eq]
    exact path m le_rfl x h
  obtain ⟨a,h⟩ := ne
  exact proper (eq_univ_of_forall (fun b => (all b).mpr ((all a).mp h)))

/-- Apply the six-direction bound to the set reached by any strategy at any date. -/
theorem single80 (s : Strategy) (m : ℕ) :
    min 6 (burn s m).card ≤ ((rim (burn s m)).filter (fun x => hits (burn s m) x = 1)).card := by
  have h := hexSingleContactBound ((burn s m).image brick) _
    ⟨brick origin,(memBrick80 _ _).mpr (origin_burn s m)⟩ (singleRim80 (burn s m)) (fireCut80 s m)
  simpa only [card_image_of_injective _ Bridge.injective] using h

#print axioms single80
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Charge80.lean

```lean
import Inside43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset
variable {s : Strategy} {m K c : ℕ}

def ones80 (A : Finset V) := (rim A).filter (fun x => hits A x = 1)

/-- One-contact vertices leave two units unused in the doubled local count. -/
theorem local80 (A : Finset V) (x : V) :
    2*(unitCost A 0 x + unitCost A 1 x + unitCost A 2 x) +
      (vote A 0 x + vote A 1 x + vote A 2 x) + (if hits A x = 1 then 2 else 0) ≤ 6 := by
  have f := local_sum A x
  have g := local_budget A x
  unfold hits
  split <;> omega

theorem cost80 (A : Finset V) :
    (labels A).card + widths A + (ones80 A).card ≤ 3*(rim A).card := by
  have h := sum_le_sum (s:=rim A)
    (f:=fun x => 2*(unitCost A 0 x + unitCost A 1 x + unitCost A 2 x) +
      (vote A 0 x + vote A 1 x + vote A 2 x) + (if hits A x = 1 then 2 else 0))
    (g:=fun _ => 6) (fun x _ => local80 A x)
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← cost_all,sum_add_distrib,sum_add_distrib,
    cost,cost,cost,sum_const_nat (m:=6) (fun _ _ => rfl),← sum_filter,
    sum_const_nat (m:=2) (fun _ _ => rfl)] at h
  have a := axis_count A 0
  have b := axis_count A 1
  have c := axis_count A 2
  unfold widths ones80
  omega

theorem deadline80 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (cost : c ≤ widths (burn s m) + (ones80 (burn s m)).card + 2) :
    Contained (play s (3*K-c)) ∧ burn s (3*K-c) = burn s m := by
  have done : Contained (play s (3*K-c)) := by
    by_contra late
    have le : 3*K-c ≤ m := le_of_not_gt (fun h => late (Deadlines.persist stop h.le))
    have a := live_labels late le
    have b := cost80 (burn s m)
    omega
  exact ⟨done,Subset.antisymm (Deadlines.upper stop _) (Deadlines.upper done _)⟩

#print axioms cost80
#print axioms deadline80
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Extent80.lean

```lean
import Inside43
import Carry50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Front Align
variable {s z : Strategy} {m j b c : ℕ}

/-- Tight strips on the three axes simultaneously bound all six signed maxima. -/
theorem mass_width80 (s : Strategy) (m : ℕ) :
    mass s m univ + 3 ≤ (widths (burn s m) : ℤ) := by
  have side (d : Axis) (i k : D)
      (hi : ∀ v, value i v = coord d v) (hk : ∀ v, value k v = -coord d v) :
      M s m i + M s m k + 1 ≤ (width (burn s m) d : ℤ) := by
    obtain ⟨a,_,_,h⟩ := tight s m d
    obtain ⟨x,mx,hx⟩ := peak_witness (value i) s m
    obtain ⟨y,my,hy⟩ := peak_witness (value k) s m
    have p := (h x mx).2
    have q := (h y my).1
    rw [hi] at hx
    rw [hk] at hy
    unfold width M
    omega
  have x := side 0 3 0 (fun _ => rfl) (fun _ => rfl)
  have y := side 1 4 1 (fun _ => rfl) (fun _ => rfl)
  have z := side 2 2 5 (fun _ => rfl) (fun _ => rfl)
  unfold mass widths
  rw [six]
  omega

/-- A height certificate on normalized plays transfers to the original region.
    No loss of six in the transfer, since we compare ordinary maxima first. -/
theorem extent80 (s : Strategy) (late : 17 ≤ c+1)
    (bc : b ≤ c+1)
    (price : ∀ z, Reached z 0 → (b:ℤ)+c ≤ high z b) :
    c+2 ≤ widths (burn s (c+1)) := by
  obtain ⟨z,init,h⟩ := transfer50 s (c+1) late
  have level (j : ℕ) (lo : b ≤ j) (hi : j ≤ c+1) :
      (j:ℤ) + c ≤ high z j := by
    induction j,lo using Nat.le_induction with
    | base => exact price z init
    | succ j e ih =>
      have p := ih (by omega)
      have := (advance_quota (s:=z) (q:=1) (n:=j) (by omega) (by decide)).2
      omega
  have f := level (c+1) bc le_rfl
  have g := total_bound z (c+1)
  have h' := (h (c+1) le_rfl).1
  have k := mass_width80 s (c+1)
  omega

theorem extent_final80 (stop : Contained (play s m))
    (p : c+2 ≤ widths (burn s (c+1))) :
    c+2 ≤ widths (burn s m) := by
  have a (d : Axis) : width (burn s (c+1)) d ≤ width (burn s m) d :=
    card_le_card (image_mono (coord d) (Deadlines.upper stop _))
  exact p.trans (Nat.add_le_add (Nat.add_le_add (a 0) (a 1)) (a 2))

#print axioms mass_width80
#print axioms extent80
#print axioms extent_final80
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Clock80.lean

```lean
import Single80
import Charge80
import Extent80

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Front Align
variable {s : Strategy} {m c K : ℕ}

theorem width_mono80 (s : Strategy) {i j : ℕ} (le : i ≤ j) :
    widths (burn s i) ≤ widths (burn s j) := by
  have a (d : Axis) : width (burn s i) d ≤ width (burn s j) d :=
    card_le_card (image_mono (coord d) (burn_mono s le))
  exact Nat.add_le_add (Nat.add_le_add (a 0) (a 1)) (a 2)

theorem six80 (s : Strategy) (m : ℕ) (large : 16 ≤ widths (burn s m)) :
    6 ≤ (ones80 (burn s m)).card := by
  have b (d : Axis) : width (burn s m) d ≤ (burn s m).card := card_image_le
  have a := b 0
  have e := b 1
  have f := b 2
  have g : min 6 (burn s m).card ≤ (ones80 (burn s m)).card := single80 s m
  unfold widths at large
  omega

/-- A lower bound on occupied lines in an ordinary prefix gives a deadline
    for this very play, with the same burned set and all holes retained. -/
theorem clock80 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ K)
    (large : 14 ≤ c) (extent : c+2 ≤ widths (burn s (c+1))) :
    Contained (play s (3*K-(c+10))) ∧ burn s (3*K-(c+10)) = burn s m := by
  have bound := extent_final80 stop extent
  have := six80 s m (by omega)
  exact deadline80 stop budget (by omega)

#print axioms six80
#print axioms clock80
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Crowd80.lean

```lean
import ExtraLive80
import Clock80

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Front Deadlines
variable {s : Strategy} {m t c K : ℕ}

/-- Each contact after the first needs either a paid site in the
bounding box, or a shortfall of occupied lines versus the rim. -/
theorem insideCost80 (A : Finset V) :
    (labels A).card + widths A ≤ 2*(rim A).card + (paidInside A).card := by
  have h := sum_le_sum (s:=rim A)
    (f:=fun x => 2*(unitCost A 0 x + unitCost A 1 x + unitCost A 2 x) +
      (vote A 0 x + vote A 1 x + vote A 2 x))
    (g:=fun x => 4 + if 2 ≤ hits A x then 2 else 0) (by
      intro x _
      have a := local_sum A x
      have b := local_budget A x
      unfold hits
      split <;> omega)
  rw [sum_add_distrib,← Finset.mul_sum,← cost_all,sum_add_distrib,sum_add_distrib,
    cost,cost,cost,sum_add_distrib,sum_const_nat (m:=4) (fun _ _ => rfl),
    ← sum_filter,sum_const_nat (m:=2) (fun _ _ => rfl)] at h
  have a := axis_count A 0
  have b := axis_count A 1
  have c := axis_count A 2
  unfold widths paidInside
  omega

theorem crowd80 (live : ¬Contained (play s t)) (le : t ≤ m) (late : 2 ≤ t)
    (budget : (rim (burn s m)).card ≤ K) (enough : 6 ≤ K) :
    6*(burn s m).card + 6*(t+4) ≤ K^2 + 6*K := by
  let w := widths (burn s m)
  have bound : w ≤ K := (perimeter _).trans budget
  have cap : w^2 + 6*K ≤ K^2 + 6*w := by
    have z : (0:ℤ) ≤ ((K:ℤ)-w)*(K+w-6:ℤ) := mul_nonneg (by omega) (by omega)
    zify
    nlinarith only [z]
  have x := live_labels80 live le late
  have y := filled_area s m
  have z := insideCost80 (burn s m)
  unfold w at cap
  omega

theorem clock81 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ K)
    (large : 14 ≤ c) (extent : c+2 ≤ widths (burn s (c+1))) :
    Contained (play s (3*K-(c+11))) ∧ burn s (3*K-(c+11)) = burn s m := by
  have bound := extent_final80 stop extent
  have u : widths (burn s m) ≤ K := (perimeter _).trans budget
  have one := six80 s m (by omega)
  have done : Contained (play s (3*K-(c+11))) := by
    by_contra late
    have le : 3*K-(c+11) ≤ m := le_of_not_gt (fun h => late (persist stop h.le))
    have a := live_labels80 late le (by omega)
    have b := cost80 (burn s m)
    omega
  exact ⟨done,Subset.antisymm (Deadlines.upper stop _) (Deadlines.upper done _)⟩

#print axioms insideCost80
#print axioms crowd80
#print axioms clock81
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Reserve82.lean

```lean
import Path80

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines

/-- The distance to the row, minus one. Before a step on this axis can
bring the path into the row, all this slack has to be consumed. -/
def room (d : Axis) (x v : V) : ℤ :=
  max 0 (max (coord d x - coord d v) (coord d v - coord d x) - 1)

def Loose (A : Finset V) (d : Axis) (b : V) (t : ℕ) (v : V) :=
  ∃ x j, x ∈ ball A j ∧ Foot A d b x ∧ (j:ℤ)+gap d x v ≤ t+room d x v

variable {A : Finset V} {d : Axis} {y v b : V} {t : ℕ}

lemma move_cost (d : Axis) (adj : v ∈ nbrs y) :
    along d v = along d y ∨ coord d v = coord d y := by
  rcases y with ⟨i,j,e⟩
  fin_cases d <;> fin_cases e <;> simp [nbrs] at adj <;> rcases adj with rfl|rfl|rfl <;>
    simp [along,coord] <;> omega

lemma looser (link : Link A d b t y) {n : ℕ} (h : t ≤ n) : Loose A d b n y := by
  obtain ⟨x,j,hx,fx,g⟩ := link
  exact ⟨x,j,hx,fx,by unfold room;omega⟩

lemma advanceLoose (link : Loose A d b t y) (adj : v ∈ nbrs y) : Loose A d b (t+1) v := by
  obtain ⟨x,j,hx,fx,g⟩ := link
  refine ⟨x,j,hx,fx,?_⟩
  have := little d adj
  have := slope adj d
  rcases move_cost d adj with eq|eq
  · unfold gap room at *
    omega
  unfold gap room at *
  omega

/-- A postponed batch stays valid when spending one unit of credit on an
axis-changing step, provided only the actual along-coordinate is charged. -/
def Eligible (A : Finset V) (d : Axis) (b : V) (t : ℕ) (k : ℕ) (v : V) :=
  Loose A d b t v ∨ Link A d b (t+k) v

def Stock (A : Finset V) (t : ℕ) (v : V) :=
  ∃ (d : Axis) (k : ℕ) (U : Bundle), U ⊆ labels A ∧ t+5+k ≤ U.card ∧
    ∀ e ∈ U, Eligible A e.1 e.2 t (if e.1=d then k else 0) v

lemma loose0 (h : Eligible A d b t 0 y) : Loose A d b t y :=
  h.elim id (fun g => looser g le_rfl)

lemma forward {k : ℕ} (h : Eligible A d b t k y) (adj : v ∈ nbrs y) :
    Eligible A d b (t+1) k v := by
  rcases h with g|g
  · exact .inl (advanceLoose g adj)
  right
  rw [Nat.add_right_comm]
  exact follow g adj

lemma retain (h : Stock A t y) (adj : v ∈ nbrs y) (hv : v ∈ ball A (t+1))
    (fresh : v ∉ ball A t) (inA : v ∈ A) : Stock A (t+1) v := by
  obtain ⟨d,k,U,sub,size,links⟩ := h
  obtain ⟨i,flat'⟩ := flat adj
  by_cases use : i = d ∧ 0 < k
  · obtain ⟨rfl,pos⟩ := use
    refine ⟨i,k-1,U,sub,by omega,?_⟩
    rintro ⟨j,b⟩ hb
    have old := links (j,b) hb
    by_cases eq : j=i
    · subst j
      change Eligible A i b t (if i=i then k else 0) y at old
      simp only [if_true] at old
      rcases old with g|g
      · exact .inl (advanceLoose g adj)
      right
      change Link A i b (t+1+(if i=i then k-1 else 0)) v
      rw [if_pos rfl,show t+1+(k-1)=t+k by omega]
      exact same g flat'
    simpa only [eq,if_false] using forward old adj
  obtain ⟨b,hb,fv⟩ := foot_exists inA i
  have unused : (i,b) ∉ U := by
    intro used
    have old : Eligible A i b t 0 y := by
      have := links (i,b) used
      change Eligible A i b t (if i=d then k else 0) y at this
      rwa [show (if i=d then k else 0)=0 by by_cases h : i=d; rw [if_pos h];exact Nat.eq_zero_of_not_pos (fun hk => use ⟨h,hk⟩);exact if_neg h] at this
    obtain ⟨x,j,hx,fx,short⟩ := loose0 old
    have a := fx.1
    have b' := fv.1
    have := little i adj
    unfold room gap at short
    have len : gap i x v ≤ ((t-j:ℕ):ℤ) := by unfold gap; omega
    have passed := walk_line fx fv hx len
    rw [Nat.add_sub_of_le (by omega : j ≤ t)] at passed
    exact fresh passed
  refine ⟨d,k,_,insert_subset (label hb fv) sub,?_,?_⟩
  · rw [card_insert_of_notMem unused]; omega
  intro e he
  rcases mem_insert.mp he with rfl|prev
  · exact .inl (looser ⟨v,t+1,hv,fv,by simp [gap]⟩ le_rfl)
  exact forward (links e prev) adj

lemma spend (h : Stock A t v) : t+5 ≤ (labels A).card := by
  obtain ⟨_,_,U,sub,big,_⟩ := h
  have := card_le_card sub
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## Bundle82.lean

```lean
import Reserve82
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines
variable {A : Finset V} {U : Bundle} {d e : Axis} {v p q r x : V} {z w : ℤ} {k : ℕ}

def signed (d : Axis) (x : V) := if d = 2 then coord d x else -coord d x
def Footprint (U : Bundle) (p q r v : V) :=
  ∀ i ∈ U, signed i.1 i.2 = signed i.1 origin ∨ signed i.1 i.2 = signed i.1 p ∨
    signed i.1 i.2 = signed i.1 q ∨ signed i.1 i.2 = signed i.1 r ∨ signed i.1 i.2 = signed i.1 v

def Pack (A : Finset V) (U : Bundle) (v : V) := Active A U 4 v ∧ 7 ≤ U.card

def Gift (A : Finset V) (U : Bundle) (v : V) (d : Axis) (z : ℤ) (k : ℕ) :=
  ∃ b, signed d b = z ∧ (d,b) ∈ labels A ∧ (d,b) ∉ U ∧ Eligible A d b 4 k v

lemma sign_eq (h : coord d x = coord d v) : signed d x = signed d v := by
  unfold signed
  rw [h]

abbrev Good (p q r v : V) (d : Axis) (z : ℤ) (k : ℕ) (x : V) (j : ℕ) :=
  signed d x = z ∧ z ≠ signed d origin ∧ z ≠ signed d p ∧ z ≠ signed d q ∧
  z ≠ signed d r ∧ z ≠ signed d v ∧
  ((j:ℤ)+gap d x v ≤ 4+room d x v ∨ (j:ℤ)+gap d x v ≤ 4+k)

lemma earn {s : Strategy} {j m : ℕ} (h : Footprint U p q r v) (le : j ≤ m)
    (price : Good p q r v d z k x j) (hit : x ∈ burn s j) : Gift (burn s m) U v d z k := by
  obtain ⟨sx,o,a,b,c,e,g⟩ := price
  obtain ⟨u,hu,fu⟩ := foot_exists (burn_mono s le hit) d
  have eq := (sign_eq fu.1).trans sx
  refine ⟨u,eq,label hu fu,?_,?_⟩
  · intro mem
    rcases h _ mem with l|l|l|l|l
    · exact o (eq.symm.trans l)
    · exact a (eq.symm.trans l)
    · exact b (eq.symm.trans l)
    · exact c (eq.symm.trans l)
    · exact e (eq.symm.trans l)
  have seen : x ∈ ball (burn s m) j := by rwa [inside_game s le]
  rcases g with low|high
  · exact .inl ⟨x,j,seen,fu,by omega⟩
  exact .inr ⟨x,j,seen,fu,by omega⟩

def Accum (A : Finset V) (U : Bundle) (v : V) (e : Axis) (k n : ℕ) :=
  U ⊆ labels A ∧ n ≤ U.card ∧ ∀ i ∈ U, Eligible A i.1 i.2 4 (if i.1=e then k else 0) v

lemma begin_pack (h : Pack A U v) (e : Axis) (k : ℕ) : Accum A U v e k 7 :=
  ⟨h.1.1,h.2,fun i l => .inl (looser (h.1.2 i l) le_rfl)⟩

lemma put {n : ℕ} {b : V} (h : Accum A U v e k n) (mem : (d,b) ∈ labels A)
    (link : Eligible A d b 4 (if d=e then k else 0) v) (out : (d,b) ∉ U) :
    Accum A (insert (d,b) U) v e k (n+1) := by
  refine ⟨insert_subset mem h.1,?_,?_⟩
  · rw [card_insert_of_notMem out];exact Nat.succ_le_succ h.2.1
  intro i hi
  rcases mem_insert.mp hi with rfl|l
  · exact link
  exact h.2.2 i l

lemma collect {n : ℕ} (h : Accum A U v e k n) (cost : 9+k ≤ n) : Stock A 4 v :=
  ⟨e,k,U,h.1,cost.trans h.2.1,h.2.2⟩

lemma pair (h : Pack A U v) (a : Gift A U v d z 0) (b : Gift A U v e w 0)
    (ne : d ≠ e ∨ z ≠ w) : Stock A 4 v := by
  obtain ⟨x,sx,mx,nx,lx⟩ := a
  obtain ⟨y,sy,my,ny,ly⟩ := b
  have u := put (begin_pack h d 0) mx (by simpa using lx) nx
  refine collect (put u my (by simpa using ly) ?_) (by decide)
  intro bad
  rcases mem_insert.mp bad with eq|o
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ne.elim (fun a => a rfl) (fun b => b (sx.symm.trans sy))
  exact ny o

lemma triple (h : Pack A U v) (a : Gift A U v d z 0)
    (b : Gift A U v e 1 1) (c : Gift A U v e (-1) 1) (ne : d ≠ e) : Stock A 4 v := by
  obtain ⟨x,_,mx,nx,lx⟩ := a
  obtain ⟨y,sy,my,ny,ly⟩ := b
  obtain ⟨t,st,mt,nt,lt⟩ := c
  have u := put (begin_pack h e 1) mx (by simpa [ne] using lx) nx
  have o : t ≠ y := by intro eq; subst t; omega
  have w := put u my (by simpa using ly) (by simp [ny,Ne.symm ne])
  exact collect (put w mt (by simpa using lt) (by simp [nt,Ne.symm ne,o])) (by decide)

lemma lift1 {b : V} (h : Eligible A d b 4 1 v) : Eligible A d b 4 2 v := by
  rcases h with h | ⟨x,j,hx,fx,g⟩
  · exact .inl h
  exact .inr ⟨x,j,hx,fx,by omega⟩

lemma four (h : Pack A U v) (a : Gift A U v d 1 1) (b : Gift A U v d (-1) 1)
    (c : Gift A U v d 2 2) (f : Gift A U v d (-2) 2) : Stock A 4 v := by
  obtain ⟨x,sx,mx,nx,lx⟩ := a
  obtain ⟨y,sy,my,ny,ly⟩ := b
  obtain ⟨t,st,mt,nt,lt⟩ := c
  obtain ⟨r,sr,mr,nr,lr⟩ := f
  have u := put (begin_pack h d 2) mx (by simpa using lift1 lx) nx
  have xy : y ≠ x := by intro eq; subst x; omega
  have ty : t ≠ y := by intro eq; subst t; omega
  have tx : t ≠ x := by intro eq; subst t; omega
  have ry : r ≠ y := by intro eq; subst r; omega
  have rx : r ≠ x := by intro eq; subst r; omega
  have rt : r ≠ t := by intro eq; subst r; omega
  have w := put u my (by simpa using lift1 ly) (by simp [ny,xy])
  have z := put w mt (by simpa using lt) (by simp [nt,ty,tx])
  exact collect (put z mr (by simpa using lr) (by simp [nr,ry,rx,rt])) (by decide)

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## Arc82.lean

```lean
import Bundle82
import Mathlib.Data.Fin.VecNotation

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines

def third (a b c : Axis) : V :=
  ((turn a b).1 + (hop c).1,(turn a b).2.1 + (hop c).2.1,1)

def fourth (a b c d : Axis) : V :=
  ((third a b c).1 - (hop d).1,(third a b c).2.1 - (hop d).2.1,0)

abbrev Chart := Fin 25 → V

def table (a b c : Axis) : Chart := ![
  hop a,
  hop b,
  hop c,
  turn a b,
  turn a c,
  turn b a,
  turn b c,
  turn c a,
  turn c b,
  third a b a,
  third a b c,
  third b c b,
  third b a b,
  third a c b,
  third c b c,
  third a c a,
  third b a c,
  third c a c,
  fourth a b a b,
  fourth a b a c,
  fourth a b c b,
  fourth b a c a,
  fourth c a c a,
  fourth c b c a,
  fourth a c a c]

def Lit (s : Strategy) (x : V) (t : ℕ) : ℕ := if x ∈ burn s t then 1 else 0

def owed (s : Strategy) (x : V) (t : ℕ) : ℕ := if x ∈ walls s t then 1 else 0

lemma flame {s : Strategy} {x y : V} {t : ℕ} (h : x ∈ nbrs y) :
    Lit s y t ≤ Lit s x (t+1) + owed s x (t+1) := by
  unfold Lit owed
  by_cases g : y ∈ burn s t
  · rcases spread g h with a|a <;> simp [g,a]
  simp [g]

lemma load (s : Strategy) (n : ℕ) (L : List (V × ℕ))
    (dates : ∀ p ∈ L, p.2 ≤ n) (dis : (L.map Prod.fst).Nodup) :
    (L.map (fun p => owed s p.1 p.2)).sum ≤ n := by
  have h : (L.map (fun p => owed s p.1 p.2)).sum ≤
      ((L.map Prod.fst).toFinset ∩ walls s n).card := by
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons,List.nodup_cons] at dis
      have old := ih (fun p e => dates p (List.mem_cons_of_mem _ e)) dis.2
      have ne : x.1 ∉ (L.map Prod.fst).toFinset := by simpa using dis.1
      rw [List.map_cons,List.sum_cons,List.map_cons,List.toFinset_cons]
      unfold owed at *
      split
      next mem =>
        have w := walls_mono s (dates x (by simp)) mem
        rw [insert_inter_of_mem w,card_insert_of_notMem (by simp [ne])]
        omega
      next =>
        rw [zero_add]
        exact old.trans (card_le_card (inter_subset_inter_right (subset_insert _ _)))
  exact h.trans ((card_le_card inter_subset_right).trans (walls_card s n))


def plan (P : Chart) : ℕ → List (V × ℕ)
  | 1 => [(P 1,1), (P 2,1)]
  | 2 => [(P 1,1), (P 2,1), (P 4,2), (P 5,2), (P 6,2), (P 7,2), (P 8,2)]
  | 3 => [(P 1,1), (P 2,1), (P 4,2), (P 5,2), (P 6,2), (P 7,2), (P 8,2), (P 9,3), (P 10,3), (P 11,3), (P 12,3), (P 13,3), (P 14,3), (P 15,3), (P 16,3), (P 17,3)]
  | 4 => [(P 1,1), (P 2,1), (P 4,2), (P 5,2), (P 6,2), (P 7,2), (P 8,2), (P 9,3), (P 10,3), (P 11,3), (P 12,3), (P 13,3), (P 14,3), (P 15,3), (P 16,3), (P 17,3), (P 19,4), (P 21,4), (P 22,4), (P 23,4), (P 24,4)]
  | _ => []

variable {a b c : Axis}


abbrev Sound (P : Chart) :=
  ((plan P 1).map Prod.fst).Nodup ∧ ((plan P 2).map Prod.fst).Nodup ∧
  ((plan P 3).map Prod.fst).Nodup ∧ ((plan P 4).map Prod.fst).Nodup

set_option maxHeartbeats 3000000 in
lemma sound : ∀ a b c, Different a b c → Sound (table a b c) := by decide

abbrev Arcs0 (P : Chart) :=
  P 1 ∈ nbrs (origin) ∧
  P 2 ∈ nbrs (origin) ∧
  P 4 ∈ nbrs (P 0) ∧
  P 5 ∈ nbrs (P 1) ∧
  P 6 ∈ nbrs (P 1) ∧
  P 7 ∈ nbrs (P 2) ∧
  P 8 ∈ nbrs (P 2) ∧
  P 9 ∈ nbrs (P 3) ∧
  P 10 ∈ nbrs (P 3) ∧
  P 11 ∈ nbrs (P 6) ∧
  P 12 ∈ nbrs (P 5) ∧
  P 13 ∈ nbrs (P 4)
set_option synthInstance.maxSize 4096 in
lemma arcs0 : ∀ a b c, Different a b c → Arcs0 (table a b c) := by decide
abbrev Arcs1 (P : Chart) :=
  P 14 ∈ nbrs (P 8) ∧
  P 15 ∈ nbrs (P 4) ∧
  P 16 ∈ nbrs (P 5) ∧
  P 17 ∈ nbrs (P 7) ∧
  P 19 ∈ nbrs (P 9) ∧
  P 21 ∈ nbrs (P 16) ∧
  P 22 ∈ nbrs (P 17) ∧
  P 23 ∈ nbrs (P 14) ∧
  P 24 ∈ nbrs (P 15) ∧
  P 16 ∈ nbrs (P 7) ∧
  P 19 ∈ nbrs (P 15)
set_option synthInstance.maxSize 4096 in
lemma arcs1 : ∀ a b c, Different a b c → Arcs1 (table a b c) := by decide

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## Route82.lean

```lean
import ExtraLive80
import Arc82

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines
variable {p q r v : V} {s : Strategy} {m t : ℕ}

abbrev Turns (P : Chart) :=
  nbrs (P 3) = {P 0,P 9,P 10} ∧ nbrs (P 9) = {P 3,P 18,P 19} ∧
    nbrs (P 10) = {P 3,P 20,P 8} ∧ P 8 ∈ nbrs (P 2)

lemma turns : ∀ a b c, Different a b c → Turns (table a b c) := by decide

lemma classify {P : Chart} (dims : Turns P) (en : r ∈ nbrs (P 3)) (out : v ∈ nbrs r)
    (ne : r ≠ P 0) (ne' : v ≠ P 3) :
    (r = P 9 ∧ (v = P 18 ∨ v = P 19)) ∨ (r = P 10 ∧ (v = P 20 ∨ v = P 8)) := by
  rw [dims.1] at en
  simp only [mem_insert,mem_singleton] at en
  rcases en.resolve_left ne with e|e
  · rw [e,dims.2.1,mem_insert,mem_insert,mem_singleton] at out
    exact .inl ⟨e,out.resolve_left ne'⟩
  rw [e,dims.2.2.1,mem_insert,mem_insert,mem_singleton] at out
  exact .inr ⟨e,out.resolve_left ne'⟩

def Fresh (s : Strategy) (t : ℕ) (v : V) :=
  v ∈ burn s t ∧ ∀ j < t, v ∉ burn s j

lemma ancestry (h : Fresh s (t+1) v) : ∃ y, Fresh s t y ∧ v ∈ nbrs y := by
  obtain ⟨p,hp,edge⟩ := parent h.1 (h.2 t (by omega))
  refine ⟨p,⟨hp,?_⟩,edge⟩
  intro j lt e
  apply h.2 (j+1) (by omega)
  exact (spread e edge).resolve_right (fun z =>
    disjoint_left.mp (burn_free s (t+1)) h.1 (walls_mono s (by omega : j+1 ≤ t+1) z))

lemma prepare (late : 4 ≤ m) (ep : p ∈ nbrs origin) (eq : q ∈ nbrs p) (er : r ∈ nbrs q)
    (ev : v ∈ nbrs r) (hp : Fresh s 1 p) (hq : Fresh s 2 q)
    (hr : Fresh s 3 r) (hv : Fresh s 4 v) :
    ∃ U, Pack (burn s m) U v ∧ Footprint U p q r v := by
  have le1 : 1 ≤ m := by omega
  have le2 : 2 ≤ m := by omega
  have le3 : 3 ≤ m := by omega
  obtain ⟨U,h,big,loc⟩ := initial (origin_burn s m) (burn_mono s le1 hp.1)
    (burn_mono s le2 hq.1) ep eq (by rw [inside_game s le1];exact hq.2 1 (by omega))
  obtain ⟨i,fi⟩ := flat er
  obtain ⟨j,fj⟩ := flat ev
  obtain ⟨b,b1,nb,eb⟩ := add h er (by rw [inside_game s le3];exact hr.1)
    (by rw [inside_game s le2];exact hr.2 2 (by omega)) (burn_mono s le3 hr.1) fi
  obtain ⟨c,b2,nc,ec⟩ := add b1 ev (by rw [inside_game s late];exact hv.1)
    (by rw [inside_game s le3];exact hv.2 3 (by omega)) (burn_mono s late hv.1) fj
  refine ⟨_,⟨b2,?_⟩,?_⟩
  · rw [card_insert_of_notMem nc,card_insert_of_notMem nb];omega
  intro e he
  rcases mem_insert.mp he with rfl|rest
  · exact .inr (.inr (.inr (.inr (sign_eq ec))))
  rcases mem_insert.mp rest with rfl|rest
  · exact .inr (.inr (.inr (.inl (sign_eq eb))))
  rcases loc e rest with l|l|l
  · exact .inl (sign_eq l)
  · exact .inr (.inl (sign_eq l))
  exact .inr (.inr (.inl (sign_eq l)))

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## Answers82.lean

```lean
import Arc82

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines

lemma lit_eq (s : Strategy) (x : V) (t : ℕ) : x ∈ burn s t ↔ 1 ≤ Lit s x t := by
  unfold Lit
  split <;> simp_all

abbrev Answers (P : Chart) (s : Strategy) :=
  ((P 1) ∈ burn s 1 → (P 5) ∈ burn s 2 ∨ (P 7) ∈ burn s 2 ∨ (P 11) ∈ burn s 3 ∨ ((P 4) ∈ burn s 2 ∧ ((P 2) ∈ burn s 1 ∨ (P 10) ∈ burn s 3))) ∧
  ((P 1) ∈ burn s 1 → (P 2) ∈ burn s 1 ∨ (P 5) ∈ burn s 2 ∨ (P 11) ∈ burn s 3 ∨ (P 10) ∈ burn s 3) ∧
  ((P 1) ∈ burn s 1 → (P 7) ∈ burn s 2 ∨ (P 4) ∈ burn s 2 ∨ (P 12) ∈ burn s 3 ∨ (P 11) ∈ burn s 3) ∧
  ((P 1) ∈ burn s 1 → (P 2) ∈ burn s 1 ∨ (P 4) ∈ burn s 2 ∨ (P 6) ∈ burn s 2) ∧
  ((P 1) ∈ burn s 1 ∨ (P 2) ∈ burn s 1) ∧
  ((P 1) ∈ burn s 1 ∨ ((P 7) ∈ burn s 2 ∧ (P 4) ∈ burn s 2) ∨ ((P 4) ∈ burn s 2 ∧ ((P 13) ∈ burn s 3 ∨ ((P 14) ∈ burn s 3 ∧ ((P 23) ∈ burn s 4 ∨ (P 24) ∈ burn s 4)))) ∨ ((P 7) ∈ burn s 2 ∧ ((P 19) ∈ burn s 4 ∨ (P 22) ∈ burn s 4 ∨ ((P 21) ∈ burn s 4 ∧ (P 16) ∈ burn s 3))))

set_option maxHeartbeats 3000000 in
lemma answers (P : Chart) (s : Strategy) (dis : Sound P)
    (d : Arcs0 P) (e : Arcs1 P) (start : P 0 ∈ burn s 1) (next : P 3 ∈ burn s 2) :
    Answers P s := by
  obtain ⟨a1,a2,a3,a4⟩ := dis
  have cost1 := load s 1 (plan P 1) (by simp [plan]) a1
  simp only [plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at cost1
  have cost2 := load s 2 (plan P 2) (by simp [plan]) a2
  simp only [plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at cost2
  have cost3 := load s 3 (plan P 3) (by simp [plan]) a3
  simp only [plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at cost3
  have cost4 := load s 4 (plan P 4) (by simp [plan]) a4
  simp only [plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at cost4
  obtain ⟨uB,uC,uAC,uBA,uBC,uCA,uCB,uABA,uABC,uBCB,uBAB,uACB⟩ := d
  obtain ⟨uCBC,uACA,uBAC,uCAC,uABAC,uBACA,uCACA,uCBCA,uACAC,uCAB,uACAB⟩ := e
  have hB := flame (s:=s) (t:=0) uB
  have hC := flame (s:=s) (t:=0) uC
  have hAC := flame (s:=s) (t:=1) uAC
  have hBA := flame (s:=s) (t:=1) uBA
  have hBC := flame (s:=s) (t:=1) uBC
  have hCA := flame (s:=s) (t:=1) uCA
  have hCB := flame (s:=s) (t:=1) uCB
  have hABA := flame (s:=s) (t:=2) uABA
  have hABC := flame (s:=s) (t:=2) uABC
  have hBCB := flame (s:=s) (t:=2) uBCB
  have hBAB := flame (s:=s) (t:=2) uBAB
  have hACB := flame (s:=s) (t:=2) uACB
  have hCBC := flame (s:=s) (t:=2) uCBC
  have hACA := flame (s:=s) (t:=2) uACA
  have hBAC := flame (s:=s) (t:=2) uBAC
  have hCAC := flame (s:=s) (t:=2) uCAC
  have hABAC := flame (s:=s) (t:=3) uABAC
  have hBACA := flame (s:=s) (t:=3) uBACA
  have hCACA := flame (s:=s) (t:=3) uCACA
  have hCBCA := flame (s:=s) (t:=3) uCBCA
  have hACAC := flame (s:=s) (t:=3) uACAC
  have hCAB := flame (s:=s) (t:=2) uCAB
  have hACAB := flame (s:=s) (t:=3) uACAB

  simp only [Nat.reduceAdd] at *
  have oo := origin_burn s 0
  simp only [Answers,lit_eq] at start next oo ⊢
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega
#print axioms answers

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## Prices82.lean

```lean
import Arc82

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines

abbrev Price0 (P : Chart) (a b c : Axis) :=
  Good (P 0) (P 3) (P 9) (P 18) b (1) 0 (P 1) 1 ∧
  Good (P 0) (P 3) (P 9) (P 18) a (-1) 0 (P 5) 2 ∧
  Good (P 0) (P 3) (P 9) (P 18) a (-1) 0 (P 7) 2 ∧
  Good (P 0) (P 3) (P 9) (P 18) a (-1) 0 (P 23) 4 ∧
  Good (P 0) (P 3) (P 9) (P 18) b (2) 0 (P 11) 3 ∧
  Good (P 0) (P 3) (P 9) (P 18) a (-2) 0 (P 22) 4 ∧
  Good (P 0) (P 3) (P 9) (P 18) a (-2) 0 (P 21) 4 ∧
  Good (P 0) (P 3) (P 9) (P 18) c (1) 1 (P 2) 1 ∧
  Good (P 0) (P 3) (P 9) (P 18) c (1) 1 (P 10) 3 ∧
  Good (P 0) (P 3) (P 9) (P 18) c (-1) 1 (P 4) 2 ∧
  Good (P 0) (P 3) (P 9) (P 18) c (-1) 1 (P 19) 4 ∧
  Good (P 0) (P 3) (P 9) (P 18) c (2) 2 (P 14) 3 ∧
  Good (P 0) (P 3) (P 9) (P 18) c (-2) 2 (P 24) 4 ∧
  Good (P 0) (P 3) (P 9) (P 18) b (1) 0 (P 13) 3
set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 5000000 in
lemma price0 : ∀ a b c, Different a b c → Price0 (table a b c) a b c := by decide

abbrev Price1 (P : Chart) (a b c : Axis) :=
  Good (P 0) (P 3) (P 9) (P 19) b (1) 0 (P 1) 1 ∧
  Good (P 0) (P 3) (P 9) (P 19) b (1) 0 (P 13) 3 ∧
  Good (P 0) (P 3) (P 9) (P 19) a (-1) 0 (P 5) 2 ∧
  Good (P 0) (P 3) (P 9) (P 19) a (-1) 0 (P 7) 2 ∧
  Good (P 0) (P 3) (P 9) (P 19) b (2) 0 (P 11) 3 ∧
  Good (P 0) (P 3) (P 9) (P 19) c (1) 0 (P 2) 1 ∧
  Good (P 0) (P 3) (P 9) (P 19) c (1) 0 (P 10) 3 ∧
  Good (P 0) (P 3) (P 9) (P 19) c (2) 0 (P 14) 3
set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 5000000 in
lemma price1 : ∀ a b c, Different a b c → Price1 (table a b c) a b c := by decide

abbrev Price2 (P : Chart) (a b c : Axis) :=
  Good (P 0) (P 3) (P 10) (P 20) b (1) 0 (P 1) 1 ∧
  Good (P 0) (P 3) (P 10) (P 20) b (1) 0 (P 13) 3 ∧
  Good (P 0) (P 3) (P 10) (P 20) b (1) 0 (P 16) 3 ∧
  Good (P 0) (P 3) (P 10) (P 20) a (-1) 0 (P 7) 2 ∧
  Good (P 0) (P 3) (P 10) (P 20) a (-1) 0 (P 23) 4 ∧
  Good (P 0) (P 3) (P 10) (P 20) c (-1) 0 (P 4) 2 ∧
  Good (P 0) (P 3) (P 10) (P 20) c (-1) 0 (P 19) 4 ∧
  Good (P 0) (P 3) (P 10) (P 20) b (2) 0 (P 11) 3 ∧
  Good (P 0) (P 3) (P 10) (P 20) b (2) 0 (P 12) 3 ∧
  Good (P 0) (P 3) (P 10) (P 20) c (-2) 0 (P 24) 4 ∧
  Good (P 0) (P 3) (P 10) (P 20) a (-2) 0 (P 22) 4
set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 5000000 in
lemma price2 : ∀ a b c, Different a b c → Price2 (table a b c) a b c := by decide

abbrev Price3 (P : Chart) (_a b c : Axis) :=
  Good (P 0) (P 3) (P 10) (P 8) b (1) 0 (P 1) 1 ∧
  Good (P 0) (P 3) (P 10) (P 8) c (-1) 0 (P 4) 2 ∧
  Good (P 0) (P 3) (P 10) (P 8) c (-1) 0 (P 6) 2
set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 5000000 in
lemma price3 : ∀ a b c, Different a b c → Price3 (table a b c) a b c := by decide

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## Outcome82.lean

```lean
import Answers82
import Prices82

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
open Finset Deadlines

lemma outcome0 {m : ℕ} {s : Strategy} {P : Chart} {U : Bundle} {a b c : Axis}
    (prior : 4 ≤ m) (diff : Different a b c)
    (h : Pack (burn s m) U (P 18)) (pos : Footprint U (P 0) (P 3) (P 9) (P 18))
    (ans : Answers P s) (pr : Price0 P a b c) : Stock (burn s m) 4 (P 18) := by
  obtain ⟨ab,bc,ac⟩ := diff
  obtain ⟨I,II,III,IV,V,VI⟩ := ans
  obtain ⟨vB,vBA,vCA,vCBCA,vBCB,vCACA,vBACA,vC,vABC,vAC,vABAC,vCBC,vACAC,vACB⟩ := pr
  have gB := earn (s:=s) pos (by omega : 1 ≤ m) vB
  have gBA := earn (s:=s) pos (by omega : 2 ≤ m) vBA
  have gCA := earn (s:=s) pos (by omega : 2 ≤ m) vCA
  have gCBCA := earn (s:=s) pos (by omega : 4 ≤ m) vCBCA
  have gBCB := earn (s:=s) pos (by omega : 3 ≤ m) vBCB
  have gCACA := earn (s:=s) pos (by omega : 4 ≤ m) vCACA
  have gBACA := earn (s:=s) pos (by omega : 4 ≤ m) vBACA
  have gC := earn (s:=s) pos (by omega : 1 ≤ m) vC
  have gABC := earn (s:=s) pos (by omega : 3 ≤ m) vABC
  have gAC := earn (s:=s) pos (by omega : 2 ≤ m) vAC
  have gABAC := earn (s:=s) pos (by omega : 4 ≤ m) vABAC
  have gCBC := earn (s:=s) pos (by omega : 3 ≤ m) vCBC
  have gACAC := earn (s:=s) pos (by omega : 4 ≤ m) vACAC
  have gACB := earn (s:=s) pos (by omega : 3 ≤ m) vACB
  by_cases hb : P 1 ∈ burn s 1
  · rcases I hb with u|u|u|⟨u,f|f⟩
    · exact pair h (gBA u) (gB hb) (.inl ab)
    · exact pair h (gCA u) (gB hb) (.inl ab)
    · exact pair h (gBCB u) (gB hb) (.inr (by decide))
    · exact triple h (gB hb) (gC f) (gAC u) bc
    · exact triple h (gB hb) (gABC f) (gAC u) bc
  have hc := V.resolve_left hb
  rcases VI.resolve_left hb with ⟨f,u⟩|⟨u,l|⟨r,t|t⟩⟩|⟨f,t|t|⟨t,_⟩⟩
  · exact triple h (gCA f) (gC hc) (gAC u) ac
  · exact triple h (gACB l) (gC hc) (gAC u) bc
  · exact triple h (gCBCA t) (gC hc) (gAC u) ac
  · exact four h (gC hc) (gAC u) (gCBC r) (gACAC t)
  · exact triple h (gCA f) (gC hc) (gABAC t) ac
  · exact pair h (gCA f) (gCACA t) (.inr (by decide))
  · exact pair h (gCA f) (gBACA t) (.inr (by decide))

lemma outcome1 {m : ℕ} {s : Strategy} {P : Chart} {U : Bundle} {a b c : Axis}
    (prior : 4 ≤ m) (diff : Different a b c)
    (h : Pack (burn s m) U (P 19)) (pos : Footprint U (P 0) (P 3) (P 9) (P 19))
    (ans : Answers P s) (pr : Price1 P a b c) : Stock (burn s m) 4 (P 19) := by
  obtain ⟨ab,bc,ac⟩ := diff
  obtain ⟨I,II,III,IV,V,VI⟩ := ans
  obtain ⟨vB,vACB,vBA,vCA,vBCB,vC,vABC,vCBC⟩ := pr
  have gB := earn (s:=s) pos (by omega : 1 ≤ m) vB
  have gACB := earn (s:=s) pos (by omega : 3 ≤ m) vACB
  have gBA := earn (s:=s) pos (by omega : 2 ≤ m) vBA
  have gCA := earn (s:=s) pos (by omega : 2 ≤ m) vCA
  have gBCB := earn (s:=s) pos (by omega : 3 ≤ m) vBCB
  have gC := earn (s:=s) pos (by omega : 1 ≤ m) vC
  have gABC := earn (s:=s) pos (by omega : 3 ≤ m) vABC
  have gCBC := earn (s:=s) pos (by omega : 3 ≤ m) vCBC
  by_cases hb : P 1 ∈ burn s 1
  · rcases II hb with u|u|u|u
    · exact pair h (gB hb) (gC u) (.inl bc)
    · exact pair h (gBA u) (gB hb) (.inl ab)
    · exact pair h (gBCB u) (gB hb) (.inr (by decide))
    · exact pair h (gB hb) (gABC u) (.inl bc)
  have hc := V.resolve_left hb
  rcases VI.resolve_left hb with ⟨f,_⟩|⟨_,l|⟨r,_⟩⟩|⟨f,_⟩
  · exact pair h (gCA f) (gC hc) (.inl ac)
  · exact pair h (gACB l) (gC hc) (.inl bc)
  · exact pair h (gC hc) (gCBC r) (.inr (by decide))
  · exact pair h (gCA f) (gC hc) (.inl ac)

lemma outcome2 {m : ℕ} {s : Strategy} {P : Chart} {U : Bundle} {a b c : Axis}
    (prior : 4 ≤ m) (diff : Different a b c)
    (h : Pack (burn s m) U (P 20)) (pos : Footprint U (P 0) (P 3) (P 10) (P 20))
    (ans : Answers P s) (pr : Price2 P a b c) : Stock (burn s m) 4 (P 20) := by
  obtain ⟨ab,bc,ac⟩ := diff
  obtain ⟨I,II,III,IV,V,VI⟩ := ans
  obtain ⟨vB,vACB,vBAC,vCA,vCBCA,vAC,vABAC,vBCB,vBAB,vACAC,vCACA⟩ := pr
  have gB := earn (s:=s) pos (by omega : 1 ≤ m) vB
  have gACB := earn (s:=s) pos (by omega : 3 ≤ m) vACB
  have gBAC := earn (s:=s) pos (by omega : 3 ≤ m) vBAC
  have gCA := earn (s:=s) pos (by omega : 2 ≤ m) vCA
  have gCBCA := earn (s:=s) pos (by omega : 4 ≤ m) vCBCA
  have gAC := earn (s:=s) pos (by omega : 2 ≤ m) vAC
  have gABAC := earn (s:=s) pos (by omega : 4 ≤ m) vABAC
  have gBCB := earn (s:=s) pos (by omega : 3 ≤ m) vBCB
  have gBAB := earn (s:=s) pos (by omega : 3 ≤ m) vBAB
  have gACAC := earn (s:=s) pos (by omega : 4 ≤ m) vACAC
  have gCACA := earn (s:=s) pos (by omega : 4 ≤ m) vCACA
  by_cases hb : P 1 ∈ burn s 1
  · rcases III hb with u|u|u|u
    · exact pair h (gCA u) (gB hb) (.inl ab)
    · exact pair h (gB hb) (gAC u) (.inl bc)
    · exact pair h (gBAB u) (gB hb) (.inr (by decide))
    · exact pair h (gBCB u) (gB hb) (.inr (by decide))
  rcases VI.resolve_left hb with ⟨f,u⟩|⟨u,l|⟨_,t|t⟩⟩|⟨f,t|t|⟨_,t⟩⟩
  · exact pair h (gCA f) (gAC u) (.inl ac)
  · exact pair h (gACB l) (gAC u) (.inl bc)
  · exact pair h (gCBCA t) (gAC u) (.inl ac)
  · exact pair h (gAC u) (gACAC t) (.inr (by decide))
  · exact pair h (gCA f) (gABAC t) (.inl ac)
  · exact pair h (gCA f) (gCACA t) (.inr (by decide))
  · exact pair h (gCA f) (gBAC t) (.inl ab)

lemma outcome3 {m : ℕ} {s : Strategy} {P : Chart} {U : Bundle} {a b c : Axis}
    (prior : 4 ≤ m) (diff : Different a b c)
    (h : Pack (burn s m) U (P 8)) (pos : Footprint U (P 0) (P 3) (P 10) (P 8))
    (ans : Answers P s) (pr : Price3 P a b c)
    (denied : P 2 ∉ burn s 1) : Stock (burn s m) 4 (P 8) := by
  obtain ⟨ab,bc,ac⟩ := diff
  obtain ⟨I,II,III,IV,V,VI⟩ := ans
  obtain ⟨vB,vAC,vBC⟩ := pr
  have gB := earn (s:=s) pos (by omega : 1 ≤ m) vB
  have gAC := earn (s:=s) pos (by omega : 2 ≤ m) vAC
  have gBC := earn (s:=s) pos (by omega : 2 ≤ m) vBC
  have hb := V.resolve_right denied
  rcases (IV hb).resolve_left denied with f|f
  · exact pair h (gB hb) (gAC f) (.inl bc)
  · exact pair h (gB hb) (gBC f) (.inl bc)

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Extra80
```

## ExtraLive82.lean

```lean
import Route82
import Outcome82

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {s : Strategy} {r v : V} {m t : ℕ}

namespace Extra80

lemma resolveChart {P : Chart} {a b c : Axis} (diff : Different a b c) (late : 4 ≤ m)
    (dims : Turns P) (ans : Answers P s)
    (p0 : Price0 P a b c) (p1 : Price1 P a b c) (p2 : Price2 P a b c) (p3 : Price3 P a b c)
    (er : r ∈ nbrs (P 3)) (ev : v ∈ nbrs r)
    (nr : r ≠ P 0) (nv : v ≠ P 3)
    (hv : Fresh s 4 v) {U : Bundle} (h : Pack (burn s m) U v)
    (pos : Footprint U (P 0) (P 3) r v) : Stock (burn s m) 4 v := by
  rcases classify dims er ev nr nv with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact outcome0 late diff h pos ans p0
  · exact outcome1 late diff h pos ans p1
  · exact outcome2 late diff h pos ans p2
  have denied : P 2 ∉ burn s 1 := by
    intro on
    apply hv.2 2 (by decide)
    exact (spread on dims.2.2.2).resolve_right (fun z =>
      disjoint_left.mp (burn_free s 4) hv.1 (walls_mono s (by decide : 2 ≤ 4) z))
  exact outcome3 late diff h pos ans p3 denied

lemma fourSteps (late : 4 ≤ m) (hv : Fresh s 4 v) : Stock (burn s m) 4 v := by
  obtain ⟨r,hr,ev⟩ := ancestry hv
  obtain ⟨q,hq,er⟩ := ancestry hr
  obtain ⟨p,hp,eq⟩ := ancestry hq
  obtain ⟨x,hx,ep⟩ := ancestry hp
  have x0 : x = origin := mem_singleton.mp hx.1
  subst x
  obtain ⟨U,h,pos⟩ := prepare late ep eq er ev hp hq hr hv
  have ne : q ≠ origin := fun g => hq.2 0 (by decide) (g.symm ▸ origin_burn s 0)
  have nr : r ≠ p := fun g => hr.2 1 (by decide) (g.symm ▸ hp.1)
  have nv : v ≠ q := fun g => hv.2 2 (by decide) (g.symm ▸ hq.1)
  obtain ⟨a,b,c,diff,rfl,rfl⟩ := pathShape ep eq ne
  have ans := answers (table a b c) s (sound a b c diff) (arcs0 a b c diff) (arcs1 a b c diff) hp.1 hq.1
  exact resolveChart diff late (turns a b c diff) ans (price0 a b c diff) (price1 a b c diff)
    (price2 a b c diff) (price3 a b c diff) er ev nr nv hv h pos

lemma path82 (late : 4 ≤ t) (le : t ≤ m) (hit : Fresh s t v) :
    Stock (burn s m) t v := by
  induction t,late using Nat.le_induction generalizing v with
  | base => exact fourSteps le hit
  | succ t _ ih =>
    obtain ⟨p,hp,edge⟩ := ancestry hit
    have prior : t ≤ m := by omega
    exact retain (ih prior hp) edge (by rw [inside_game s le];exact hit.1)
      (by rw [inside_game s prior];exact hit.2 t (by omega)) (burn_mono s le hit.1)

end Extra80

/-- Two more labels than the geometry-only estimate, forced by four early deadlines. -/
theorem live_labels82 (growing : ¬ Contained (play s t)) (le : t ≤ m) (late : 4 ≤ t) :
    t+5 ≤ (labels (burn s m)).card := by
  have fresh : ∃ v, Extra80.Fresh s t v := by
    cases t with
    | zero => omega
    | succ t =>
      unfold Extra80.Fresh
      by_contra! no
      apply growing
      apply Bridge.equality
      apply Subset.antisymm (burn_mono s (Nat.le_succ _))
      intro v hv
      obtain ⟨i,lt,h⟩ := no v hv
      exact burn_mono s (by omega : i ≤ t) h
  obtain ⟨v,e⟩ := fresh
  exact Extra80.spend (Extra80.path82 late le e)

#print axioms live_labels82
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## StrongClock82.lean

```lean
import Crowd80
import ExtraLive82

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Front Deadlines
variable {s : Strategy} {m c K : ℕ}

theorem clock82 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ K)
    (large : 14 ≤ c) (extent : c+2 ≤ widths (burn s (c+1))) :
    Contained (play s (3*K-(c+12))) ∧ burn s (3*K-(c+12)) = burn s m := by
  have bound := extent_final80 stop extent
  have u : widths (burn s m) ≤ K := (perimeter _).trans budget
  have one := six80 s m (by omega)
  have done : Contained (play s (3*K-(c+12))) := by
    by_contra late
    have le : 3*K-(c+12) ≤ m := le_of_not_gt (fun h => late (persist stop h.le))
    have a := live_labels82 late le (by omega)
    have b := cost80 (burn s m)
    omega
  exact ⟨done,Subset.antisymm (Deadlines.upper stop _) (Deadlines.upper done _)⟩

#print axioms clock82
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## LastWave80.lean

```lean
import Shorter70

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Screening
open Finset Deadlines Front
variable {s : Strategy} {m t K : ℕ}

/-- For a prefix with at most t boundary sites, schedule even the sites
not due until t+1 within the first t slots. This saves the final turn. -/
theorem finish80 (h : (rim (burn s t)).card ≤ t) :
    ∃ p : Strategy, burn p t = burn s t ∧ Contained (play p t) := by
  let A := burn s t
  let F := due A (t+1)
  have eq : F = rim A := by unfold F A; rw [due,inside_game s le_rfl];rfl
  obtain ⟨p,only,pick⟩ := queue A (t+1)
  have safe (v : V) (hv : v ∈ F) (l : ℕ)
      (lt : (before A F v).card < l) (core : burn p l ⊆ A) : v ∈ walls p l := by
    let j := (before A F v).card
    have u := pick v hv j rfl
    have free : v ∉ burn p j :=
      fun hit => outside hv (core (burn_mono p lt.le hit))
    apply walls_mono p (show j+1 ≤ l from lt)
    rw [wall_step,u,if_neg free]
    exact mem_insert_self _ _
  have same (j : ℕ) (jt : j ≤ t) : burn p j = burn s j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have old := ih (by omega)
      have prev : burn p j ⊆ A := old.symm ▸ burn_mono s (by omega : j ≤ t)
      have guards : due A (j+1) ⊆ walls p (j+1) := by
        intro v hv
        let k := (before A F v).card
        have kj : k < j+1 := slot_bound hv (necessary s jt)
        have atK := pick v (obligations A (by omega : j+1 ≤ t+1) hv) k rfl
        have free : v ∉ burn p k :=
          fun hit => outside hv (prev (burn_mono p (by omega : k ≤ j) hit))
        apply walls_mono p (show k+1 ≤ j+1 by omega)
        rw [wall_step,atK,if_neg free]
        exact mem_insert_self _ _
      rw [burn_step,old,← inside_game s jt,ball,inside_game s (by omega : j ≤ t)]
      ext v
      simp only [mem_union,mem_inter,mem_sdiff]
      constructor
      · rintro (l|⟨x,g⟩)
        · exact .inl l
        refine .inr ⟨x,Classical.byContradiction fun z => g (guards ?_)⟩
        rw [due,show ball A j = burn s j from inside_game s (by omega)]
        exact mem_sdiff.mpr ⟨x,z⟩
      rintro (l|⟨x,g⟩)
      · exact .inl l
      exact .inr ⟨x,outside_walls only g _⟩
  have final : burn p t = A := same t le_rfl
  refine ⟨p,final,?_⟩
  intro u hu v adj
  change v ∈ burn p t ∨ v ∈ walls p t
  by_cases b : v ∈ burn p t
  · exact .inl b
  have hv : v ∈ F := by
    rw [eq,← final]
    exact mem_rim.mpr ⟨b,u,hu,adj⟩
  have sub : before A F v ⊆ F := fun _ q => (predecessor.mp q).1
  have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨v,hv,not_self _ _ _⟩)
  exact .inr (safe v hv t (lt.trans_le (eq.symm ▸ h : F.card ≤ t)) final.subset)

theorem screen80 (h : (rim (burn s t)).card ≤ t) : ByDate t := by
  obtain ⟨p,_,stop⟩ := finish80 h
  exact ⟨p,t,le_rfl,stop⟩

/-- The wave immediately *after* an exclusion horizon still costs sites. -/
theorem lastWave80 (no : ¬ByDate t) (le : t < m)
    (budget : (rim (burn s m)).card ≤ K) :
    (burn s t).card + t + 1 ≤ (burn s m).card + K := by
  have size : t < (rim (burn s t)).card := lt_of_not_ge (fun h => no (screen80 h))
  have sub : rim (burn s t) ⊆ (burn s m \ burn s t) ∪ rim (burn s m) := by
    intro x hx
    obtain ⟨out,z,hz,a⟩ := mem_rim.mp hx
    by_cases h : x ∈ burn s m
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,out⟩)
    exact mem_union_right _ (mem_rim.mpr ⟨h,z,burn_mono s le.le hz,a⟩)
  have g := (card_le_card sub).trans (card_union_le _ _)
  have f := card_le_card (burn_mono s le.le)
  rw [card_sdiff_of_subset (burn_mono s le.le)] at g
  omega

#print axioms finish80
#print axioms screen80
#print axioms lastWave80
end Bio.hexagonal_grid_firefighter_one_per_turn.Screening
```

## Finite84.lean

```lean
import StrongClock82
import LastWave80
import ExactSchedule

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Front Deadlines
variable {s : Strategy} {m t K c : ℕ}

theorem past84 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (large : 14 ≤ c) (extent : c+2 ≤ widths (burn s (c+1)))
    (date : t + (c+13) = 3*K) :
    burn s t = burn s m ∧ Contained (play s (t+1)) := by
  have bound := extent_final80 stop extent
  have u : widths (burn s m) ≤ K := (perimeter _).trans budget
  have one := six80 s m (by omega)
  have eq : burn s t = burn s (t+1) := by
    apply Subset.antisymm (burn_mono _ (by omega))
    intro v hv
    by_contra miss
    have le : t+1 ≤ m := by
      by_contra! early
      exact miss (burn_mono s (by omega : m ≤ t) (Deadlines.upper stop _ hv))
    have hit : Extra80.Fresh s (t+1) v := by
      exact ⟨hv,fun i hi h => miss (burn_mono s (by omega : i ≤ t) h)⟩
    have a := Extra80.spend (Extra80.path82 (by omega) le hit)
    have b := cost80 (burn s m)
    omega
  have complete := Bridge.equality eq
  exact ⟨eq.trans (Subset.antisymm (Deadlines.upper stop _) (Deadlines.upper complete _)),complete⟩

/-- At a fixed budget the *same region* can be tested at one date.
    No deadline test remains on the right except having reached the prefix. -/
theorem finite84 (A : Finset V) (budget : (rim A).card ≤ K)
    (large : 14 ≤ c) (enough : c+2 ≤ K)
    (extent : ∀ z, c+2 ≤ widths (burn z (c+1))) :
    check A = true ↔ ∃ p : Strategy, burn p (3*K-(c+13)) = A := by
  rw [exact_set]
  constructor
  · rintro ⟨p,m,done,rfl⟩
    exact ⟨p,(past84 done budget large (extent p) (by omega)).1⟩
  rintro ⟨p,rfl⟩
  obtain ⟨q,same,done⟩ := Screening.finish80 (s:=p) (t:=3*K-(c+13)) (by omega)
  exact ⟨q,_,done,same⟩

/-- All deadlines can be met by that date, preserving the final region. -/
theorem compress84 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (large : 14 ≤ c) (extent : c+2 ≤ widths (burn s (c+1))) :
    ∃ p : Strategy, burn p (3*K-(c+13)) = burn s m ∧ Contained (play p (3*K-(c+13))) := by
  have bound := extent_final80 stop extent
  have u : widths (burn s m) ≤ K := (perimeter _).trans budget
  have eq := (past84 (t:=3*K-(c+13)) stop budget large extent (by omega)).1
  obtain ⟨p,same,done⟩ := Screening.finish80 (s:=s) (t:=3*K-(c+13)) (by rw [eq];omega)
  exact ⟨p,same.trans eq,done⟩

#print axioms past84
#print axioms finite84
#print axioms compress84
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Segments84.lean

```lean
import Finite84

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Front Deadlines
variable {s : Strategy} {m t K c : ℕ}

/-- An obstruction in the final region, independent of any width lower bound. -/
theorem splits84 (stop : Contained (play s m)) :
    (rim (burn s m)).card + 4 ≤ (labels (burn s m)).card := by
  let k := (rim (burn s m)).card
  have pos : 849 ≤ k := Align.guards849 stop
  have time : k ≤ m := (card_le_card (rim_walls stop)).trans (walls_card s m)
  have live : ¬Contained (play s (k-1)) := by
    intro h
    have early := (card_le_card (rim_walls h)).trans (walls_card s (k-1))
    have eq := freeze h (show k-1 ≤ m by omega)
    change (rim (burn s (k-1))).card ≤ k-1 at early
    rw [←eq] at early
    change k ≤ k-1 at early
    omega
  have f := live_labels82 live (by omega : k-1 ≤ m) (by omega)
  change k+4 ≤ _
  omega

/-- S counts all row segments of the final region, in all three families.
    The last new burn occurs by S-5, the last necessary protection by S-4. -/
theorem last84 (stop : Contained (play s m)) :
    let n := (labels (burn s m)).card-5
    burn s n = burn s m ∧ Contained (play s (n+1)) := by
  let n := (labels (burn s m)).card-5
  have a := Align.guards849 stop
  have b := splits84 stop
  have eq : burn s n = burn s (n+1) := by
    apply Subset.antisymm (burn_mono _ (by omega))
    intro v hv
    by_contra miss
    have le : n+1 ≤ m := by
      by_contra! early
      exact miss (burn_mono s (by omega : m ≤ n) (Deadlines.upper stop _ hv))
    have hit : Extra80.Fresh s (n+1) v :=
      ⟨hv,fun i hi h => miss (burn_mono s (by omega : i ≤ n) h)⟩
    have w := Extra80.spend (Extra80.path82 (by unfold n;omega) le hit)
    unfold n at w
    omega
  have d := Bridge.equality eq
  exact ⟨eq.trans (Subset.antisymm (Deadlines.upper stop _) (Deadlines.upper d _)),d⟩

/-- Region test with two prefilters supplied by the current quantitative bounds. -/
def region84 (G L : ℕ) (A : Finset V) : Bool :=
  @decide (origin ∈ A ∧ G ≤ widths A ∧ L ≤ A.card ∧
    (rim A).card+4 ≤ (labels A).card ∧
    ball A ((labels A).card-5) = A ∧
    ∀ i ∈ range (rim A).card, (due A i).card ≤ i) (by infer_instance)

theorem region_exact84 {G L : ℕ}
    (floor : ∀ p : Strategy, ∀ n, Contained (play p n) →
      G ≤ widths (burn p n) ∧ L ≤ (burn p n).card) (A : Finset V) :
    region84 G L A = true ↔ check A = true := by
  rw [region84,decide_eq_true_eq,exact_set]
  constructor
  · rintro ⟨o,_,_,_,eq,dates⟩
    let n := (labels A).card-5
    have fits : Fits A (n+1) := by
      intro t _
      rcases lt_or_ge t (rim A).card with h|h
      · exact dates t (mem_range.mpr h)
      exact (rim_cap o t).trans h
    obtain ⟨p,x⟩ := realize o fits
    have now : burn p n = A := (x n (by omega)).trans eq
    have last : burn p (n+1) = A := by
      apply Subset.antisymm
      · rw [x _ le_rfl]
        exact inner o _
      rw [← now]
      exact burn_mono p (Nat.le_succ _)
    exact ⟨p,n+1,Bridge.equality (now.trans last.symm),last⟩
  rintro ⟨p,m,stop,rfl⟩
  obtain ⟨wide,big⟩ := floor p m stop
  have split := splits84 stop
  have last := (last84 stop).1
  let n := (labels (burn p m)).card-5
  refine ⟨origin_burn p m,wide,big,split,?_,?_⟩
  · have h := inside_game p (le_refl n)
    change burn p n = burn p m at last
    rw [last] at h
    exact h
  intro t h
  have le := mem_range.mp h
  have x := necessary p (show t ≤ n by unfold n;omega)
  change burn p n = burn p m at last
  rwa [last] at x

#print axioms splits84
#print axioms last84
#print axioms region_exact84
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Test80.lean

```lean
import Crowd80
import LastWave80
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Screening
open Finset Deadlines Front
variable {s : Strategy} {m K r : ℕ}

/-- A different strategy is allowed to use all K+r slots. The last
wave and the sites paid inside the box are disjoint contributions. -/
theorem test80 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (area : K^2 < 6*(burn s K).card + 3*r*(r+3) + 6*(r-3) + 6*(2*r+5) +
      6*(∑ j ∈ range r, (K - (due (burn s m) (K+j+1)).card))) :
    ByDate (K+r) := by
  by_contra no
  have pos := (Align.guards849 stop).trans budget
  have le : K+r < m := lt_of_not_ge (fun h => no ⟨s,m,h,stop⟩)
  have low := cost70 no le.le (by omega) budget
  have live : ¬Contained (play s (K+r)) := fun h => no ⟨s,_,le_rfl,h⟩
  have high := Geom.crowd80 live le.le (by omega) budget (by omega)
  have last := lastWave80 no le budget
  rw [mul_assoc 3 r (r+3)] at area
  omega

theorem short80 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (large : 3 ≤ r) (area : K^2 < 6*(burn s K).card + 3*r^2 + 27*r + 12) :
    ByDate (K+r) := by
  refine test80 stop budget (lt_of_lt_of_le ?_ (Nat.le_add_right _ _))
  rw [show 3*r*(r+3)=3*r^2+9*r by ring]
  omega

#print axioms test80
#print axioms short80
end Bio.hexagonal_grid_firefighter_one_per_turn.Screening
```

## Transfer82.lean

```lean
import Legalize
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Bridge
open Finset
variable {p : ℕ → Point} {k j t : ℕ}

/-- An unchanged infected set at date t implies containment by t+1,
since the intervening vaccination belongs to that next play state. -/
theorem change82 (bound : ∀ s : Strategy, ∀ m : ℕ, Contained (play s m) → k ≤ m)
    (legal : Legal p) (early : t+1 < k) :
    ∃ v : Point, v ∈ infected p (t+1) ∧ v ∉ infected p t := by
  by_contra! no
  have eq : burn (readPlan p) t = burn (readPlan p) (t+1) := by
    apply Subset.antisymm (burn_mono _ (by omega))
    intro v hv
    exact (same legal t v).mp (no _ ((same legal (t+1) v).mpr hv))
  exact early.not_ge (bound _ _ (equality eq))

/-- A finite witness for the size of the actual infected set. -/
theorem sites82 (legal : Legal p)
    (size : j ≤ (burn (readPlan p) t).card) :
    ∃ S : Finset Point, j ≤ S.card ∧ ∀ v, v ∈ S ↔ v ∈ infected p t := by
  refine ⟨(burn (readPlan p) t).image brick, ?_, ?_⟩
  · rwa [card_image_of_injective _ Bridge.injective]
  intro v
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (same legal t x).mpr hx
  intro h
  refine mem_image.mpr ⟨cell v, (same legal t (cell v)).mp ?_, brick_cell v⟩
  rwa [brick_cell]

#print axioms change82
#print axioms sites82
end Bio.hexagonal_grid_firefighter_one_per_turn.Bridge
```

## Result1270.lean

```lean
import Final87
import Review88
import Gain86
import Segments84
import Test80
import Transfer82

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset Front Align Deadlines Load Geom

namespace Align

theorem price1270 (s : Strategy) (init : Reached s 0) : Price86V s 226 := by
  intro t n _ pre sp many few
  obtain ⟨a,b,c,p⟩ := orient sp
  exact charge88V init p pre many few

theorem rates1270 (s : Strategy) (init : Reached s 0) : Rates80 s 320 1267 := by
  have x := start1270 s init
  refine ⟨by decide,?_,?_,?_⟩
  · intro n dense two
    have u := x.inputs n dense two
    exact ⟨u.1,u.2.1⟩
  · exact fun late early => persistent87 init (verified39 init) x late early
  exact fun late early => steady87 init (verified39 init) x late early

#print axioms price1270
#print axioms rates1270

theorem sites67416 (s : Strategy) : 67416 + freed s 548 ≤ (burn s 548).card := by
  obtain ⟨z,init,w⟩ := transfer50 s 548 (by decide)
  have h := middle86 (n:=548) init (price1270 z init) (rates1270 z init)
    (by decide) (fun i l => (w i l).1) 0 rfl (by decide) le_rfl
  change (67416:ℤ) ≤ net50 s 548 at h
  unfold net50 at h
  omega
#print axioms sites67416

theorem sites115716 (s : Strategy) : 115716 + freed s 848 ≤ (burn s 848).card := by
  obtain ⟨z,init,w⟩ := transfer50 s 848 (by decide)
  have h := middle86 (n:=848) init (price1270 z init) (rates1270 z init)
    (by decide) (fun i l => (w i l).1) 150 rfl (by decide) le_rfl
  change (115716:ℤ) ≤ net50 s 848 at h
  unfold net50 at h
  omega
#print axioms sites115716

theorem sites131816 (s : Strategy) : 131816 + freed s 948 ≤ (burn s 948).card := by
  have h := volume86 (n:=948) (N:=948) rates1270 price1270 (by decide) 200 0
    rfl (by decide) (by decide) rfl (by decide) s
  change (131816:ℤ) ≤ net50 s 948 at h
  unfold net50 at h
  omega
#print axioms sites131816

theorem sites139512 (s : Strategy) : 139512 + freed s 1000 ≤ (burn s 1000).card := by
  have h := volume86 (n:=948) (N:=1000) rates1270 price1270 (by decide) 200 26
    rfl (by decide) (by decide) rfl (by decide) s
  change (139512:ℤ) ≤ net50 s 1000 at h
  unfold net50 at h
  omega
#print axioms sites139512

theorem sites144512 (s : Strategy) : 144512 + freed s 1040 ≤ (burn s 1040).card := by
  have h := volume86 (n:=948) (N:=1040) rates1270 price1270 (by decide) 200 46
    rfl (by decide) (by decide) rfl (by decide) s
  change (144512:ℤ) ≤ net50 s 1040 at h
  unfold net50 at h
  omega
#print axioms sites144512

theorem sites156776 (s : Strategy) : 156776 + freed s 1208 ≤ (burn s 1208).card := by
  have h := volume86 (n:=948) (N:=1208) rates1270 price1270 (by decide) 200 130
    rfl (by decide) (by decide) rfl (by decide) s
  change (156776:ℤ) ≤ net50 s 1208 at h
  unfold net50 at h
  omega
#print axioms sites156776

theorem sites157736 (s : Strategy) : 157736 + freed s 1268 ≤ (burn s 1268).card := by
  have h := volume86 (n:=948) (N:=1268) rates1270 price1270 (by decide) 200 160
    rfl (by decide) (by decide) rfl (by decide) s
  change (157736:ℤ) ≤ net50 s 1268 at h
  unfold net50 at h
  omega
#print axioms sites157736

theorem sites157737 (s : Strategy) : 157737 + freed s 1270 ≤ (burn s 1270).card := by
  have h := volume86 (n:=948) (N:=1270) rates1270 price1270 (by decide) 200 161
    rfl (by decide) (by decide) rfl (by decide) s
  change (157737:ℤ) ≤ net50 s 1270 at h
  unfold net50 at h
  omega
#print axioms sites157737

theorem lastRise1270 (s : Strategy) : 157737 + freed s 1268 ≤ (burn s 1269).card := by
  have l : ¬Contained (play s 1269) := fun h => absurd (date1270 h) (by decide)
  have h := slopes l (by decide : 1268 ≤ 1269)
  have w := sites157736 s
  omega
#print axioms lastRise1270
end Align

namespace Geom
variable {s : Strategy} {m K : ℕ}

theorem wide1270 (s : Strategy) : 1270 ≤ widths (burn s 1269) := by
  refine extent80 (b:=948) (c:=1268) s (by decide) (by decide) ?_
  intro z init
  have h := (rates1270 z init).steady (n:=948) (by decide) (by decide)
  unfold excess39 at h
  omega

theorem rim1270 (s : Strategy) (late : 1269 ≤ m) : 1270 ≤ (rim (burn s m)).card :=
  ((wide1270 s).trans (width_mono80 s late)).trans (perimeter _)

theorem horizon1280 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K) :
    burn s (3*K-1281) = burn s m ∧ Contained (play s (3*K-1280)) := by
  have g := (guards1270 stop).trans budget
  have h := past84 (c:=1268) (t:=3*K-1281) stop budget (by decide) (wide1270 s) (by omega)
  rw [show 3*K-1280 = 3*K-1281+1 by omega]
  exact h

theorem prefix1270 (A : Finset V) (budget : (rim A).card ≤ K) (enough : 1270 ≤ K) :
    check A = true ↔ ∃ p : Strategy, burn p (3*K-1281) = A :=
  finite84 (c:=1268) A budget (by decide) enough wide1270

theorem checker1270 (A : Finset V) : region84 1270 157737 A = true ↔ check A = true := by
  refine region_exact84 (fun p n stop => ⟨extent_final80 (c:=1268) stop (wide1270 p),?_⟩) A
  have h := sites157737 p
  have u := card_le_card (Deadlines.upper stop 1270)
  omega

theorem certificates1270 : OneContainable ↔ ∃ A, region84 1270 157737 A = true := by
  simp only [checker1270,certificate_iff]

#print axioms wide1270
#print axioms rim1270
#print axioms horizon1280
#print axioms prefix1270
#print axioms checker1270
#print axioms certificates1270
end Geom

namespace Screening
variable {s : Strategy} {m : ℕ}
theorem screen1270 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ 1270) : ByDate 1737 := by
  have count := sites157737 s
  refine short80 (r:=467) stop budget (by decide) ?_
  norm_num
  omega
#print axioms screen1270
end Screening

namespace Bridge
theorem schedule1270 (p : ℕ → Point) (legal : Legal p) :
    (∀ t : ℕ, t < 1269 → ∃ v, v ∈ infected p (t+1) ∧ v ∉ infected p t) ∧
    (∃ S : Finset Point, 157737 ≤ S.card ∧ ∀ x, x ∈ S ↔ x ∈ infected p 1269) := by
  constructor
  · intro t early
    exact change82 (k:=1270) (fun _ _ stop => date1270 stop) legal (by omega)
  have u := lastRise1270 (readPlan p)
  exact sites82 legal (by omega)
#print axioms schedule1270
end Bridge
end Bio.hexagonal_grid_firefighter_one_per_turn
```

## Calendar88.lean

```lean
import Result1270

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset Front Align Load Geom Deadlines

namespace Align
variable {k t : ℕ}

theorem middle88 (s : Strategy) (le : k ≤ 200) :
    67416 + k*322 + freed s (548+2*k) ≤ (burn s (548+2*k)).card := by
  obtain ⟨z,init,w⟩ := transfer50 s (548+2*k) (by omega)
  have h := middle86 (n:=548+2*k) init (price1270 z init) (rates1270 z init)
    (by decide) (fun i l => (w i l).1) k rfl (by omega) le_rfl
  unfold net50 at h
  omega

theorem tail88 (s : Strategy) (le : k ≤ 161) :
    131816 + k*(322-k) + freed s (948+2*k) ≤ (burn s (948+2*k)).card := by
  have h := volume86 (n:=948) (N:=948+2*k) rates1270 price1270 (by decide) 200 k
    rfl (by decide) (by decide) rfl (by omega) s
  change (131816:ℤ) + (k:ℤ)*(1267+3-948-(k:ℤ)) ≤ _ at h
  unfold net50 at h
  have e : ((k*(322-k) : ℕ):ℤ) = (k:ℤ)*(1267+3-(948:ℤ)-k) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : k ≤ 322)]
    push_cast
    ring
  omega

/-- Guaranteed burned area for every date from 548 to 1270 inclusive. -/
def count88 (t : ℕ) : ℕ :=
  if t < 948 then 67416 + ((t-548)/2)*322 + t%2
  else 131816 + ((t-948)/2)*(322-(t-948)/2) + t%2

theorem calendar88 (s : Strategy) (lo : 548 ≤ t) (hi : t ≤ 1270) :
    count88 t + freed s (t-t%2) ≤ (burn s t).card := by
  have inc : (burn s (t-t%2)).card + t%2 ≤ (burn s t).card := by
    by_cases even : t%2 = 0
    · simp [even]
    have live : ¬Contained (play s t) := fun h => by have := date1270 h; omega
    have z := slopes live (Nat.sub_le t (t%2))
    omega
  unfold count88
  split
  · have e := middle88 (k:=(t-548)/2) s (by omega)
    rw [show 548+2*((t-548)/2) = t-t%2 by omega] at e
    omega
  have e := tail88 (k:=(t-948)/2) s (by omega)
  rw [show 948+2*((t-948)/2) = t-t%2 by omega] at e
  omega

#print axioms calendar88
end Align

namespace Geom
variable {A : Finset V} {t : ℕ}

theorem required88 (win : check A = true) (lo : 548 ≤ t) (hi : t ≤ 1270) :
    count88 t ≤ (ball A t).card := by
  obtain ⟨s,m,stop,rfl⟩ := (exact_set A).mp win
  rw [inside_game s (hi.trans (date1270 stop))]
  exact le_trans (Nat.le_add_right _ _) (calendar88 s lo hi)

theorem capacity88 (win : check A = true) :
    6*(A.card + (labels A).card) ≤ (rim A).card^2 + 6*(rim A).card ∧
    6*(A.card + 4) ≤ (rim A).card^2 := by
  obtain ⟨s,m,stop,rfl⟩ := (exact_set A).mp win
  let w := widths (burn s m)
  let b := (rim (burn s m)).card
  have bound : w ≤ b := perimeter _
  have lo : 1270 ≤ b := guards1270 stop
  have cap : w^2 + 6*b ≤ b^2 + 6*w := by
    have z : (0:ℤ) ≤ ((b:ℤ)-w)*(b+w-6:ℤ) := mul_nonneg (by omega) (by omega)
    zify
    nlinarith only [z]
  have y := filled_area s m
  have z := insideCost80 (burn s m)
  have q := splits84 stop
  unfold w b at cap
  omega

#print axioms required88
#print axioms capacity88
end Geom

namespace Bridge
theorem scheduleCalendar88 (p : ℕ → Point) (legal : Legal p) (t : ℕ)
    (lo : 548 ≤ t) (hi : t ≤ 1270) :
    ∃ S : Finset Point, count88 t ≤ S.card ∧ ∀ x, x ∈ S ↔ x ∈ infected p t :=
  sites82 legal (le_trans (Nat.le_add_right _ _) (calendar88 (readPlan p) lo hi))

#print axioms scheduleCalendar88
end Bridge
end Bio.hexagonal_grid_firefighter_one_per_turn
```

</details>
