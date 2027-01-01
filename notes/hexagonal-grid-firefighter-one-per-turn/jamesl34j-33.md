# At least 1,546 guards and 211,193 infected sites by date 1,545

Partial progress by jamesl34j using Codex, GPT-6, on [one firefighter per turn on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). **Unrestricted containment remains open.** This note improves the first pair and first sole-mover charges from [24010](https://github.com/jamesl34j/left-to-solve-biology/blob/4243a1c2bb3acc3979b0fa893ae7d309b4da2060/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-31.md). It also gives a separate necessary condition on every region attaining the least feasible guard budget.

* By `guards1546` and `date1546` a contained region needs **at least 1,546 exterior neighbours** and at least that many turns.
* In the brick-wall formulation of [#35](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/35), `schedule1546` proves strict growth on each step $t<1545$ and **at least 211,193 infected sites at date 1,545** for every legal schedule.
* For any integer budget $K\ge1546$ the exact single-date test of `search1546` is whether some play has exterior boundary at most $K$ at date
$$h(K)=\min(3K-1557,\lfloor(8K-977)/3\rfloor).$$
This is a reduction. No search up to that date was performed. The other statements of `Budget1546` include a uniform bound holding for every winning play at the least feasible budget.

The earlier [23957](https://github.com/jamesl34j/left-to-solve-biology/blob/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md) and [23966](https://github.com/jamesl34j/left-to-solve-biology/blob/c9785ce8e4555f058455a608793bb24e6c8f71da/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-28.md) contain the prerequisite modules, including the normal forms and deadline checks by [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), the contributions of thatoneguy006 and PythonProgrammer77 and the previous switching and screening estimates. The earlier sources remain unchanged. These estimates can be checked independently of the recent work on the first triple.

## Improving the numerical bounds

Use the six adjusted heights $H_i$, each the maximum of twice a signed coordinate minus its sign times the parity bit. Each advances by zero or one on each turn. Write $H$ for their sum, $W_i=H_i+H_{\bar i}$ for the width in direction $i$, $q(s)=H(s)-3s$, and $Q(s)=H(s)-2s$. At date $s$ a mover is a direction about to advance. Its run starts at the first turn following the last miss, or at zero if there is none.

Work in a normalized play as in the earlier notes. Let $n$ be the first date with fewer than three movers. The two remaining movers $i,j$ are adjacent. Write $u\le r$ for the starts of their final runs up to $n$. A split is a triple containing an opposite pair. Let $t$ be the first split. As in `Package87O` there is a critical split $v$ with $t\le v<r$ at which the width of the third axis equals $Q(v)$. Put $p=q(v)\ge38$.

### Sharpening the critical split charges

Keep the notation of `Pair101`. The older and younger members of the first pair $i,j$ at $n$ have final run starts $u\le r$. Let $t$ be the first split, $v$ a critical split, $p=q(v)$ and $R=Q(n)$.

**If $v<u$**, both moving axes retain width at least $2p-2\ge74$ from $v$. We obtain $R\ge341$. In the young branch this follows from the existing `age50` and `youngPrices71O` estimates. Otherwise $v+p\ge132$ and the earlier debt bounds apply. Write $a,b,\bar a$ for the movers at $v$, with $c$ the neighbour of $a$ other than $b$.

Take the first triple $i,x,y$ after the older restart, at date $z\ge u$. When at least one of $x,y$ restarted since $v$, `charge85O` gives $z-v\ge27$ if the other moved at $v$. If neither moved at $v$, use the stronger debt $92$ for $i$ when it belongs to the doubled axis. Otherwise that axis is absent from the new triple, so `allThree85O` applies. Again $z-v\ge27$.

When both $x,y$ have run continuously since $v$, the pair $a,b$ has combined debt at least $157$ by the width inequality in `cut87O`, and $a,\bar a$ costs at least $184$. Thus $z+p\ge154$ by the front bounds of `Return101`. For the pair $\bar a,b$, charge both projections together. Their neighbours are $\bar b,\bar c$ and $a,\bar c$. Removing two uninterrupted runs from the total growth and counting $\bar c$ twice bounds the sum of neighbour increments by $2(z-v)+q(z)-p$. This yields $v+q(z)\ge143+(z-v)$ alongside $z+p\ge143$. Consequently
$$
(v+p)+\max(z+p,v+q(z))\ge286
$$
in all cases. Since $u+q(n)\ge\max(z+p,v+q(z))$ and $r+q(n)\ge v+p+54$, the two run charges give $R\ge341$ (`Joint108S` and `Two108S`).

**If $t<u\le v$**, let $h$ be the run start of $i$ at $v$. As in `stayed100`,
$$
R\ge6p+2W_i(h)-2,\qquad 2p+W_i(h)-h\le q(n)+2.
$$
At $t$, denote the split by $a,b,\bar a$ with $c$ as above. The projections in `Costs109S` follow the three cases of `Bank85O`. They give $3q(t)+W_d(t)\ge184$ except on the $b$ axis, where the floor is $171$. Hence $R\ge340$.

For the $b$ axis, either $3q(h)+W_b(h)\ge184$ or every turn from $t$ up to $h$ has contributed at least one unit to $q+W_b$. To see this consider the first triple omitting the entire axis. At its date $z$ either the $a$ axis is doubled and `joint_heights39` forces $3(z-t)\ge2W_a(t)-2t+1$, or the $c$ axis is doubled and both of its members have restarted. In the latter case `charge85O` gives $3(z-t)\ge D_x(t)+1$ for $x\in\{a,\bar a\}$ the third mover. The corresponding projections give $3q(t)+W_b(t)+(z-t)\ge184$. Until this triple, the claimed growth holds by counting movers.

If $q(n)\le61$ the second inequality at $h$ and $5q(t)+2W_b(t)-t\ge247$ now imply $3p+W_i(h)\ge184$ in all cases. Thus $R\ge366$ (`Dry109S` through `Stay109S`). When $u\le t$, `stayed93` already gives $R\ge340$ and $q(n)\ge94$.

### Final run

Let $n$ be the first pair, $R=Q(n)=H(n)-2n$ and $q=H(n)-3n$. Set $r_i=\mathrm{lastIdle}_i(n)$, $W_i=H_i+H_{\bar i}$ and $\beta_i=H_{\text{left}(i)}+H_{\text{right}(i)}-H_i$, with all heights here taken at $n$. Write $\tau_i=R-\beta_i$ for the earlier tension (`Pressure40`). If $i,j$ are the moving pair and $d$ is the neighbour of $i$ other than $j$, then
$$
2\tau_i = q+ W_i-n+\beta_j+\beta_d.
$$
Charge the last pause of $i$ and project the remaining front of $j$ (`paid_need` and `open_side`). This gives $\beta_j\ge q+r_i-1$, including when $r_i=0$. Thus $n+W\le W_i+r_i$ gives $2\tau_i\ge2q+W-2$ (`Force106S`).

For $q\ge94$ take $W=0$. Otherwise take $W=74$ when $v<u$ and $W=48$ in the remaining cases by `common101`. Both members have $r_i\ge39$ if $q<94$ by `stayed93`. Consequently
$$
4R+2\tau_i+r_i\ge1543,\qquad 4R+2q+3W/2-5\ge1543.
$$

Use the first inequality in the restart argument of `Price101`. If both runs restart late and their dense intervals overlap, the earlier bill also needs $n\ge185$. This follows from `sparse_certificate` since its deficit must come after a split at date at least 38, and $R\ge340$. In the final switch let $u$ start the eventual sole direction's run and $v$ be the first pair thereafter. Retain the tension of the continuing mover $j$ at $n$, so $v-u\ge\tau_j-1$. With `late_constraints39` and `switching101` the charge $2Q(v)+u$ is at least $4R+2q+3W/2-5$, or at least $4R+5q-4$ when growth of the absent neighbour is bounded by $Q(v)-R$. Both suffice. This yields $H(m)-m\ge1544$ at the first sole date $m$ (`Switch109S`).

### From the rate bounds to the count

With $B=340,T=1543$, `Scale117` extends the two bounds to the intervening dates via `Rates80`. Use the same split timing parameter $0\le d\le20$ as in `rates86`. At the odd dates $j$ in the intervals below the following lower bounds on $Q(j)$ hold simultaneously.

| Odd dates | Lower bound |
| --- | --- |
| 97 through 115 | $2j-78-d$ |
| 117 through 301 | $j+38-d$ |
| 303 through 321 | $340-d$ |
| 323 through 341 | $340$ |
| 343 through 567 | $340+d$ |
| 569 through 1,203 | $340$ |
| 1,205 through 1,543 | $1544-j$ |

Each such date contributes $Q(j)+2$ across its two steps to the lower bound on the number of sites after subtracting the unused exposure allowance. The initial estimate `curve50` gives 3,193 by date 96. On the following 236 pairs the 113 debits of $d$ cancel exactly against 113 later credits. Thus the estimate reaches 73,196 by date 568. Add $318\cdot342$ and $170(1546-1204-170)$ to get 211,192 at date 1,544. The final step costs at least one more site by `linear86` and `earn50`. The mass transfer and projection estimates of `extent80` also give the width sum at least 1,546 at date 1,545. This proves the required inputs for the shorter horizon of `Horizon96` with $b=977$.

## Matching internal guards to later outer guards

This is a necessary condition for a finite win at the least possible guard budget. Existence of a win remains open. The result applies to **every** winner at that budget. The opening dates of the internal guards need not coincide.

Let $A$ be a winning region of minimum rim size $K$. As usual, $C_A(i)$ is the ball of radius $i$ inside $A$, $R_A$ is the exterior vertex boundary including holes, and $D_A(i)$ consists of exterior sites already touching $C_A(i-1)$, empty at zero. Thus $|D_A(i)|\le i$. Fix any finite enlargement $U\supseteq A$ whose rim satisfies $R_U\subseteq R_A$. The internal guards are $H=R_A\cap U$, so $R_U=R_A\setminus H$. Examples include absorbing any collection of isolated holes, or any group of rim sites whose neighbors all lie in $A\cup R_A$.

## The test

For each $x\in H$ run a wave in $U$ that starts at $x$ on its original first deadline. At each subsequent date $i$ retain the previous wave and add its neighbors in $U$ that lie outside $C_A(i)\cup D_A(i)$. A guard $y\in R_U$ is a target of $x$ at $i$ if it touches the previous wave and $y\notin D_A(i)$. Denote this set by $G_x(i)$. These are genuine accelerations, since $G_x(i)\subseteq D_U(i)\setminus D_A(i)$.

Call $x$ active at date $t$ if already due by $t$ and $|G_x(i)|\le1$ at every date $i\le t$. This permits different single targets at different dates. In particular, a guard is active on its own first deadline.

For **every nonempty subset** $X$ of the active guards at $t$ there exists a **single date** $j$ such that

$$t<j,\qquad j+|X|+1\le K,\qquad
 j+|X|+1\le|D_A(j)|+\left|\bigcup_{x\in X}G_x(j)\right|.$$

Since $|D_A(j)|\le j$, at least $|X|+1$ distinct outer guards must be accelerated simultaneously. Even after excluding any one prescribed target, there is an injection from *all* the active guards into the remaining outer guards, each paired to a target it accelerates at some date $t<j\le K-2$. The common date in the inequality can depend on $X$. The dates of the matched pairs need not be the same.

A convenient necessary test counts the active set once and replaces the union of targets by $D_U(j)\setminus D_A(j)$ in the inequality. If no such $j$ exists, the proposed region cannot be a least-budget win. In particular, any one internal guard first due at $d$ forces at least two outer guards to be accelerated on a common date between $d+1$ and $K-2$.

## Proof

Take the union wave $W_i$ of the selected sources, retaining past sites at each step and launching each source at its own deadline. Each site of $W_i$ has a single-source witness, by tracing its first arrival backwards. Every wave site lies in $C_U(i)$ because a source is adjacent to the old ball just before its launch.

Release all of $X$, and also every $h\in H$ that belongs to some $W_i$ before its original deadline, for $i<K$. Call this set $P$. Use the finite replacement region

$$A'=(U\setminus R_A)\cup P.$$

Disconnected pieces cause no problem in the existing deadline criterion, which can realize the reachable part alone. The new rim is contained in $R_A\setminus P$, so a feasible replacement would win with fewer than $K$ guards.

For every $i$, $C_{A'}(i)\subseteq C_A(i)\cup W_i$. In the induction, entering a released guard at its ordinary deadline or later is already covered by its launch or its earlier wave arrival. A step from the wave either reaches an ordinary old site, a released guard at or after its deadline, or a site still ahead of its original time and thus included in the next wave.

At any date $i<K$, a genuinely new obligation must be on $R_U$. An accelerated internal guard would already have been released. A new outer obligation must touch the preceding wave, hence it lies in some $G_x(i)$. Thus

$$|D_{A'}(i)|+|P\cap D_A(i)|
\le |D_A(i)|+\left|\bigcup_{x\in X}G_x(i)\right|.$$

Through $t$ the union costs at most $|X\cap D_A(i)|$, since each launched source contributes at most one and an unlaunched source contributes none. So the first overload is later than $t$. An overload must exist by minimality, and any overload $j$ has $j+1\le|R_{A'}|\le K-|P|$. As $X\subseteq P\cap D_A(j)$, the stated inequalities follow. Taking the union of possible targets over $t<j\le K-2$ gives the strict Hall inequalities. Deleting any one target preserves the ordinary Hall inequalities. Apply the finite marriage theorem.

## Further restrictions

* For a common launch date $d$, one may plant an additional obstacle set $C$ disjoint from $C_A(d)\cup X$, with $|C|<|X|$. Suppress wave propagation through $C$. At some $j>d$ there are at least $|X|+1-|C|$ accelerated outer guards, and $j+|X|+1\le K+|C|$. The proof deletes $C$ from the replacement region and charges at most $|C|$ new guards.
* Suppose $x$ is first due at $d$. A nonnegative integer potential $p$ may decrease by at most one along each step from $U$. If it vanishes on $R_U$ apart from one possible exception, then $d+\max(1,p(x))+2\le K$. Indeed, $x$ remains active through $d+p(x)-1$ when $p(x)>0$. Only the exceptional target can be reached early enough. For instance, one can take the lattice distance to the remaining outer guards.
* Any guard with no neighbor outside $A\cup R_A$ must be due by $K-3$. A guard with all neighbors in $U$ is due by $K-4$ when it is itself internal.

## Lean review map

Names are relative to `Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97`. Use `Temporal97` as the root.

* `Cheapest` combines the original eligibility criterion, rim bound and nonexistence of a cheaper win. `game` constructs it from an actual play.
* `tracking`, `account` and `against` give the replacement argument, including blockers.
* `simultaneous`, `strict_hall` and `resilient` give the simultaneous date and the injection avoiding one target.
* `strict_speedup`, `distinct_targets`, `obstruction` and `late_exits` express the actual changes in the two deadline calendars.
* `blocked`, `depth_limit`, `zero_exit` and `surrounded` give the extra restrictions.

The source depends on the existing `Cap39` chain and on `Mathlib.Combinatorics.Hall.Finite`. The wave construction builds on the earlier `Deadlines.Shadow` replacement test. That test starts one same-date batch in a lexicographically chosen region. Here waves can start on different dates in an arbitrary least-budget winner and the targets must be accelerated outer obligations in the specified enlargement.

## Checking the proof

Save the Python block below as `collect33.py` next to `jamesl34j-33.md`. The first command extracts 643 modules, including 27 new ones, from this note and 19 pinned source notes. It verifies their combined source checksum. The second command also compiles them in order with Lean 4.33.1. Put the matching Mathlib and its dependencies on `LEAN_PATH`. Use fresh output directories.

    python3 -I collect33.py jamesl34j-33.md extracted
    python3 -I collect33.py jamesl34j-33.md checked --build all

The build targets are `Budget1546`, `Temporal97`. To build just one target, replace `all` with its name. The new modules in dependency order are `Joint108S`, `Two108S`, `Pair108S`, `Costs109S`, `Dry109S`, `Gain109S`, `Stay109S`, `Pair109S`, `Force106S`, `Fund107S`, `Fund109S`, `Price109S`, `Switch109S`, `Scale117`, `Volume117`, `Result1546`, `Budget1546`, `Wave97`, `Release97`, `Billing97`, `Against97`, `Concurrent97`, `Distances97`, `Matching97`, `Band97`, `Cut97`, `Temporal97`.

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
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md Terminal72O Lag72O Switch72O Restart72O Surplus72O YoungPrices71O LatePrices71O Triple71O Axis71O Double71O Delay71O Motion71O Restart71O LatePass71O FlowPrices71O Young71O Common71O Package71O Lag81O TiltPrices82O Angle87 Lag80O FlowPrices80O Cross87 Delay82O Senior87 Tariff86 Price86 Support86 Late87 Bank87 Angle82O LatePrices81O YoungPrices81O Pair81O LatePass81O FlowPrices81O Young81O Common81O Package81O Third84O Charge85O Wait87O Cut87O Terms87O Advance83O Advance86O Swing86O Prices84O Restart84O LatePass84O Lines83O Common84O Package84O Bank85O Late85O Package86O LatePass87O Common87O Package87O Final87 Review88 Rates80 SumRate80 Flex86 Gain86 ExtraLabel80 Corner80 Path80 ExtraLive80 Arms44 Contacts45 Family80 CountContacts80 Single80 Charge80 Extent80 Clock80 Crowd80 Reserve82 Bundle82 Arc82 Route82 Answers82 Prices82 Outcome82 ExtraLive82 StrongClock82 LastWave80 Finite84 Segments84 Test80 Transfer82 Result1270 Calendar88
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/c9785ce8e4555f058455a608793bb24e6c8f71da/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-28.md Width88 Support88 Switch88 Absent89 Switch89 Scale89 Price91 Switch91 Scale91 Maximal89 Shortcut89 Burden89 Extend89 Result1319 - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/4243a1c2bb3acc3979b0fa893ae7d309b4da2060/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-31.md Last93 Miss93 Trace93 Stay93 Axes100 Warm100 Return101 TwoDates101 Pair101 Resources101 Price101 Absent101 - - - - Edges96 Corners96 Tree96 Connected96 Euler96 Turns96 Price96 Pair96 Angles96 Sources96 Thin96 TrimPath96 Fill96 Overlap96 Weight96 Restore96 Seams96 Area96 Cut96 Window96 Saving96 Horizon96 -
local Joint108S Two108S Pair108S Costs109S Dry109S Gain109S Stay109S Pair109S Force106S Fund107S Fund109S Price109S Switch109S Scale117 Volume117 Result1546 Budget1546 Wave97 Release97 Billing97 Against97 Concurrent97 Distances97 Matching97 Band97 Cut97 Temporal97"""
roots = "Budget1546 Temporal97".split()
expected = "a0fdc4b74057e4091df14675f05688241081220a07626be73b371fd45b1089f0"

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

## Joint108S.lean

```lean
import TwoDates101
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {x y j : D} {z : ℕ}
open Align

theorem joint108S (h : sides a b c) (av : active s z a) (vz : v ≤ z)
    (held : lastIdle s z a ≤ v) :
    2*((front s z {a}).card:ℤ) + debt85O s v a + z ≤
      surplusH s v + 2*(v:ℤ) + 2 + (H s z b - H s v b) + (H s z c - H s v c) := by
  have f := fresh_capacity av
  have run := uninterrupted held vz
  have ul : 2*M s (z+1) (left a) - bonus (left a) ≤ H s (z+1) (left a) := short_step _ _ _
  have ur : 2*M s (z+1) (right a) - bonus (right a) ≤ H s (z+1) (right a) := short_step _ _ _
  have l := height_change s z (left a)
  have r := height_change s z (right a)
  have sg : bonus (left a)+bonus (right a)+2*bonus a=2 ∧ 0 ≤ bonus a := by
    fin_cases a <;> decide
  have e := bonus_upper s z a
  unfold debt85O
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

set_option maxHeartbeats 1600000 in
theorem twoOld108S (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 267 ≤ 2*(v:ℤ) + 2*surplusH s v + 3)
    (width : 75 ≤ 2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (cut : ∀ d, (active s v d → 54 ≤ debt85O s v d) ∧
      (d=a ∨ d=opp a → 92 ≤ debt85O s v d))
    (vz : v < z) (zx : active s z x) (zy : active s z y) (xy : x ≠ y)
    (hx : lastIdle s z x ≤ v) (hy : lastIdle s z y ≤ v)
    (lo : surplusH s v + z + 1 ≤ 2*((front s z {x}).card:ℤ) + 2*((front s z {y}).card:ℤ)) :
    286 ≤ (v:ℤ) + surplusH s v + max ((z:ℤ) + surplusH s v) ((v:ℤ) + surplusH s z) := by
  have sa : sides (opp a) (opp c) (opp b) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have sb : sides b a (opp c) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have age := age50 p eq
  have se := side_high s v p.1
  have sz := side_high s z p.1
  have al := adjSum71O s v p.1
  have bl := adjSum71O s v sb
  have highD := (cut (opp a)).2 (Or.inr rfl)
  have highA := (cut a).2 (Or.inl rfl)
  have highB := (cut b).1 p.2.2.1
  have hitX := p.2.2.2.2 x ((idle_bounds s z x).2.2 v hx vz)
  have hitY := p.2.2.2.2 y ((idle_bounds s z y).2.2 v hy vz)
  have adj : 157 ≤ debt85O s v a + debt85O s v b := by
    unfold debt85O
    unfold span at eq
    unfold surplusH at age total width ⊢
    omega
  have above (u e : D) (zu : active s z u) (ze : active s z e)
      (hu : lastIdle s z u ≤ v) (he : lastIdle s z e ≤ v)
      (m : surplusH s v + z + 1 ≤ 2*((front s z {u}).card:ℤ) + 2*((front s z {e}).card:ℤ)) :
      143 ≤ surplusH s v + z ∨ debt85O s v u + debt85O s v e < 146 := by
    have c1 := contact101 zu vz.le hu
    have c2 := contact101 ze vz.le he
    omega
  have l := contact101 zx vz.le hx
  have r := contact101 zy vz.le hy
  have nonadj (zu : active s z (opp a)) (ze : active s z b)
      (hu : lastIdle s z (opp a) ≤ v) (he : lastIdle s z b ≤ v)
      (m : surplusH s v + z + 1 ≤ 2*((front s z {opp a}).card:ℤ) + 2*((front s z {b}).card:ℤ)) :
      286 ≤ (v:ℤ) + surplusH s v + max ((z:ℤ) + surplusH s v) ((v:ℤ) + surplusH s z) := by
    have jj := above _ _ zu ze hu he m
    have c1 := joint108S sa zu vz.le hu
    have c2 := joint108S sb ze vz.le he
    have rt := rate_from s (opp c) vz.le
    have hm := height_mono s c vz.le
    have eqD := uninterrupted hu vz.le
    have eqB := uninterrupted he vz.le
    unfold surplusH at jj c1 c2 m ⊢
    omega
  rcases hitX with h|h|h <;> rcases hitY with g|g|g <;> subst x <;> subst y
  · contradiction
  · omega
  · omega
  · omega
  · contradiction
  · exact nonadj zy zx hy hx (by omega)
  · omega
  · exact nonadj zx zy hx hy lo
  · contradiction

#print axioms twoOld108S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Two108S.lean

```lean
import Joint108S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {x y j : D} {z : ℕ}
open Align
set_option maxHeartbeats 2200000 in
theorem alone108S (p : pattern s v a b c) (qv : 38 ≤ surplusH s v) (vz : v < z)
    (vi : v < lastIdle s z i) (zi : active s z i)
    (zx : active s z x) (zy : active s z y)
    (xi : x ≠ i) (yi : y ≠ i) (xy : x ≠ y)
    (tri : ∀ d, active s z d → d=i ∨ d=x ∨ d=y)
    (grow : surplusH s v + z ≤ surplusH s z + lastIdle s z i)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 267 ≤ 2*(v:ℤ) + 2*surplusH s v + 3)
    (width : 75 ≤ 2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (cut : ∀ d, (active s v d → 54 ≤ debt85O s v d) ∧
      (d=a ∨ d=opp a → 92 ≤ debt85O s v d)) :
    286 ≤ (v:ℤ) + surplusH s v + max ((z:ℤ) + surplusH s v) ((v:ℤ) + surplusH s z) ∨ 27 ≤ (z:ℤ)-v := by
  have old (d) (l : lastIdle s z d ≤ v) := (idle_bounds s z d).2.2 v l vz
  have test (d e : D) (di : d ≠ i) (ei : e ≠ i) (ed : e ≠ d)
      (ze : active s z e) (hit : active s v e) (young : v < lastIdle s z d)
      (all : ∀ k, active s z k → k=d ∨ k=i ∨ k=e) : 27 ≤ (z:ℤ)-v := by
    have h := charge85O di ed ei ze all grow
    have lower := (cut e).1 hit
    have f := height_mono s e vz.le
    have l := rate_from s (left e) vz.le
    have r := rate_from s (right e) vz.le
    omega
  have p1 (vy : v < lastIdle s z y) (hit : active s v x) : 27 ≤ (z:ℤ)-v :=
    test _ _ yi xi xy zx hit vy (fun k a => by rcases tri k a with h|h|h <;> simp [h])
  have p2 (vx : v < lastIdle s z x) (hit : active s v y) : 27 ≤ (z:ℤ)-v :=
    test _ _ xi yi xy.symm zy hit vx (fun k a => by rcases tri k a with h|h|h <;> simp [h])
  rcases le_or_gt (lastIdle s z x) v with hx|hx
  · rcases le_or_gt (lastIdle s z y) v with hy|hy
    · exact Or.inl (twoOld108S p eq total width cut vz zx zy xy hx hy
        (contactPair101 xi yi tri le_rfl grow))
    exact Or.inr (p1 hy (old x hx))
  right
  rcases le_or_gt (lastIdle s z y) v with hy|hy
  · exact p2 hx (old y hy)
  by_cases h : active s v x
  · exact p1 hy h
  by_cases g : active s v y
  · exact p2 hx g
  by_cases f : i=a ∨ i=opp a
  · have lo := (cut i).2 f
    have up := charge85O xy xi.symm yi.symm zi
      (fun k a => by rcases tri k a with e|e|e <;> simp [e]) grow
    have l := rate_from s (left i) vz.le
    have r := rate_from s (right i) vz.le
    have c := height_mono s i vz.le
    have u := (idle_bounds s z i).1
    omega
  have off (d) (hit : active s v d) (ne : i ≠ d) : d ∉ ({i,x,y} : Finset D) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl) <;> contradiction
  have all := allThree85O xi.symm yi xy.symm tri
    (off a p.2.1 (fun h => f (Or.inl h))) (off _ p.2.2.2.1 (fun h => f (Or.inr h)))
  have u := (idle_bounds s z i).1
  unfold surplusH at *
  omega

set_option maxHeartbeats 2200000 in
theorem twoDates108S (p : pattern s v a b c) (ax : a=d ∨ a=opp d) (side : sides i j d)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 38 ≤ surplusH s v)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (width : 75 ≤ 2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (cut : ∀ x, (active s v x → 54 ≤ debt85O s v x) ∧
      (x=a ∨ x=opp a → 92 ≤ debt85O s v x)) : 341 ≤ excess39 s n := by
  classical
  have delay := wait87O ax side ne ai aj two old late many (by omega) eq total cut
  let u := lastIdle s n i
  have vn := (late.trans_le old).trans_le (idle_bounds s n j).1
  have un : u ≤ n := (idle_bounds s n i).1
  have paid := both_runs39 (idle_bounds s n j).1 le_rfl (last_idle_step39 s n j (by omega))
    (idle_bounds s n j).2.2 ne two
  have small : (moves s n).card < 4 := by
    have sub : moves s n ⊆ {i,j} := by
      intro w h
      simpa using two _ (mem_filter.mp h).2
    have z := card_le_card sub
    simp [ne] at z
    omega
  have ex : ∃ k, u ≤ k ∧ (moves s k).card < 4 := ⟨n,un,small⟩
  let z := Nat.find ex
  have zn : z ≤ n := Nat.find_min' ex ⟨un,small⟩
  obtain ⟨uz,tiny⟩ : u ≤ z ∧ (moves s z).card < 4 := Nat.find_spec ex
  have q0 := high_three_window s v u late.le (fun k _ h => many k (h.trans_le un))
  have q1 := preFour71O (s:=s) uz (fun k l h =>
    le_of_not_gt (fun bad => Nat.find_min ex h ⟨l,bad⟩))
  have q2 := high_three_window s z n zn (fun k _ h => many k h)
  have grow : surplusH s v + z ≤ surplusH s z + u := by unfold surplusH at *;omega
  have strict : z < n := by unfold surplusH at *;omega
  have zi := (idle_bounds s n i).2.2 z uz strict
  have three := many z strict
  obtain ⟨x,y,zx,zy,xi,yi,xy,tri⟩ := pickTriple101 zi (by omega)
  have vi : u ≤ lastIdle s z i := idleTrack71O (last_idle_step39 s n i (by omega)) uz
  have bill := alone108S p q (late.trans_le uz) (late.trans_le vi) zi zx zy xi yi xy tri
    (by omega) eq total width cut
  unfold surplusH at *
  unfold excess39
  unfold u at grow uz
  omega

#print axioms twoDates108S


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair108S.lean

```lean
import Two108S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem pair108S (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    338 ≤ excess39 s n := by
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

  by_cases late : v < lastIdle s n i
  · rcases le_or_gt t (lastIdle s v y) with young|ancient
    · have age := age50 pat eq
      have first := (youngPrices71O initial p pre).1
      obtain ⟨_,_,_,_,_,_,_,_,low,_⟩ := prices52 initial p pre
      unfold excess39
      unfold surplusH at q q1 q2 age first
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
    have z := terms.2.2
    dsimp only [Terms87O,flank71O] at terms
    have cut := cut87O pat eq (q.trans q1) (by omega) (by omega) (by omega)
    exact le_trans (by decide : (338:ℤ) ≤ 341) (twoDates108S pat ax side ne ai aj pair old late many (q.trans q1) eq level (by omega) cut)
  exact (stayed100 initial p pre many ai aj ne pair old side pat eq tv vr ax (le_of_not_gt late))

theorem haul108S (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    338 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair108S (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩))
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair108S init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side)

theorem package108S (init : Reached s 0) (n : ℕ)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (few : (moves s n).card < 3) :
    338 ≤ excess39 s n := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  exact haul108S init p clean many few

#print axioms pair108S
#print axioms haul108S
#print axioms package108S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Costs109S.lean

```lean
import Pair108S
/- Fixed numerical projections from the three first-split alternatives.
This follows Bank85O, with a charge for how long the b axis can stand still. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
def Costs109S (s : Strategy) (t : ℕ) (a b c : D) : Prop :=
  let q := surplusH s t
  let B := 3*q + span s t b
  184 ≤ 3*q + span s t a ∧
  184 ≤ 3*q + span s t c ∧
  171 ≤ B ∧
  552 ≤ 3*B + 2*span s t a - 2*t + 1 ∧
  552 ≤ 3*B + t + q + H s t a - H s t b - H s t c - 2 ∧
  552 ≤ 3*B + t + q + H s t (opp a) - H s t (opp b) - H s t (opp c) - 2 ∧
  247 ≤ 5*q + 2*span s t b - t

set_option maxHeartbeats 100000000 in
theorem costs109S (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    Costs109S s t a b c := by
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
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap ry sa strict
  dsimp only [Costs109S,span,surplusH]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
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

#print axioms costs109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Dry109S.lean

```lean
import Costs109S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
variable {z : ℕ} {x y w : D}

/- When the b axis first vanishes from a triple, one of two charges applies.
If the doubled axis is a, its width forces an old run on the c axis.
If it is c, both members of that axis restarted and the a face pays. -/
set_option maxHeartbeats 2900000 in
theorem dry109S (p : pattern s t a b c) (cost : Costs109S s t a b c)
    (tz : t ≤ z) (q : surplusH s t ≤ surplusH s z)
    (three : (moves s z).card = 3) (off : ¬active s z b) (other : ¬active s z (opp b)) :
    184 ≤ 3*surplusH s t + span s t b + ((z:ℤ) - t) := by
  have lt : t < z := lt_of_le_of_ne tz (fun h => by subst z; exact off p.2.2.1)
  have sp : splitAt s z := by
    by_contra bad
    exact (axis_present three bad b).elim off other
  obtain ⟨x,y,w,h⟩ := orient sp
  have ne : x ≠ b ∧ x ≠ opp b ∧ y ≠ b ∧ y ≠ opp b := by
    obtain ⟨ax,ay,_⟩ := h.2
    exact ⟨fun g => off (g ▸ ax),fun g => other (g ▸ ax),
      fun g => off (g ▸ ay),fun g => other (g ▸ ay)⟩
  have cases : ((x=a ∨ x=opp a) ∧ (y=c ∨ y=opp c)) ∨
      ((x=c ∨ x=opp c) ∧ (y=a ∨ y=opp a)) := by
    have g := axes71O p.1 h.1
    rcases g with ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|
      ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> tauto
  obtain ⟨_,_,_,h1,h2,h3,_⟩ := cost
  have lc := idleTrack71O (s:=s) (u:=t+1) ⟨_,rfl,(pat_quiet p).1⟩ lt
  have lg := idleTrack71O (s:=s) (u:=t+1) ⟨_,rfl,(pat_quiet p).2.1⟩ lt
  rcases cases with ⟨xa,yc⟩|⟨xc,ya⟩
  · have la : t < lastIdle s z y := by rcases yc with rfl|rfl <;> omega
    have old := (joint_heights39 h).2.2
    have run := idle_run s z y
    have sz : span s t a ≤ H s z x + H s z (opp x) := by
      have wide := span_mono s a tz
      unfold span at wide ⊢
      rcases xa with hx|hx
      · rwa [hx]
      rw [hx,(opp_facts _).2]
      omega
    omega
  have same : ∀ i, active s z i → i=c ∨ i=opp c ∨ i=y := by
    intro i hi
    rcases h.2.2.2.2 i hi with e|e|e
    · exact xc.elim (fun h => .inl (e.trans h)) (fun h => .inr (.inl (e.trans h)))
    · exact .inr (.inr e)
    rcases xc with g|g
    · rw [g] at e;exact .inr (.inl e)
    rw [g,(opp_facts _).2] at e
    exact .inl e
  have neq : c ≠ opp c ∧ y ≠ c ∧ y ≠ opp c := by
    rcases ya with e|e <;> rw [e] <;> rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have bill := charge85O (v:=t) (r:=z) neq.1 neq.2.1 neq.2.2 h.2.2.1 same (by omega)
  have ym := height_mono s y tz
  have l := rate_from s (left y) tz
  have r := rate_from s (right y) tz
  have sa : sides (opp a) (opp b) (opp c) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have m := adjSum71O s t p.1
  have j := adjSum71O s t sa
  unfold debt85O at bill
  rcases ya with f|f <;> rw [f] at bill ym l r <;> omega

#print axioms dry109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gain109S.lean

```lean
import Dry109S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
variable {x y w : D}

/-- Until the strengthened bound holds, every turn increments the width
on the b axis, pays a surplus unit, or both. -/
theorem climb109S (p : pattern s t a b c) (cost : Costs109S s t a b c)
    (tu : t ≤ u) (many : ∀ k < u, 3 ≤ (moves s k).card) :
    184 ≤ 3*surplusH s u + span s u b ∨
      (u:ℤ)-t + surplusH s t + span s t b ≤ surplusH s u + span s u b := by
  induction u,tu using Nat.le_induction with
  | base => right;omega
  | succ n l ih =>
    have before : ∀ k < n, 3 ≤ (moves s k).card := fun k h => many k (by omega)
    have old := ih before
    have m := many n (by omega)
    have s0 := high_three_window s t n l (fun k _ h => before k h)
    have one := high_step s n
    have inc := height_mono s b (show n ≤ n+1 by omega)
    have rev := height_mono s (opp b) (show n ≤ n+1 by omega)
    have pay : 4 ≤ (moves s n).card ∨ active s n b ∨ active s n (opp b) ∨
        184 ≤ 3*surplusH s t + span s t b + ((n:ℤ)-t) := by
      by_cases l : 4 ≤ (moves s n).card
      · exact .inl l
      right
      by_cases on : active s n b
      · exact .inl on
      right
      by_cases go : active s n (opp b)
      · exact .inl go
      exact .inr (dry109S p cost (by omega) (by unfold surplusH;omega) (by omega) on go)
    unfold active at pay
    unfold surplusH span at old pay ⊢
    omega

theorem gain109S (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (tu : t ≤ u)
    (many : ∀ k < u, 3 ≤ (moves s k).card)
    (toll : 2*surplusH s u + span s u i - (u:ℤ) ≤ 63) :
    184 ≤ 3*surplusH s u + span s u i := by
  have cost := costs109S init p pre
  have climb := climb109S p cost tu many
  obtain ⟨a0,c0,_,_,_,_,target⟩ := cost
  have m := span_mono s i tu
  have q : surplusH s t ≤ surplusH s u := by
    have := high_three_window s t u tu (fun k _ h => many k h)
    unfold surplusH
    omega
  have dir : i=a ∨ i=opp a ∨ i=b ∨ i=opp b ∨ i=c ∨ i=opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
  unfold span at m climb target toll a0 c0 ⊢
  rcases dir with e|e|e|e|e|e <;> rw [e] at m toll ⊢ <;>
    first | omega | (rw [(opp_facts _).2] at m toll ⊢; omega)

#print axioms gain109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Stay109S.lean

```lean
import Gain109S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
variable {x y w j : D}

theorem narrow109S (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (y : D) :
    171 ≤ 3*surplusH s t + span s t y := by
  obtain ⟨ha,hc,hb,_⟩ := costs109S initial p prior
  have e : y=a ∨ y=opp a ∨ y=b ∨ y=opp b ∨ y=c ∨ y=opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases y <;> decide
  unfold span at ha hb hc ⊢
  rcases e with e|e|e|e|e|e <;> rw [e] <;> first | omega | (rw [(opp_facts _).2]; omega)

theorem stayed109S (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ai : active s n i) (aj : active s n j) (ne : i ≠ j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d)
    (pat : pattern s v x y w) (eq : high s v - span s v x = 2*(v:ℤ))
    (tv : t ≤ v) (vr : v < lastIdle s n j) (ax : x=d ∨ x=opp d)
    (stay : lastIdle s n i ≤ v) :
    340 ≤ excess39 s n ∧ (366 ≤ excess39 s n ∨ 62 ≤ surplusH s n) := by
  by_cases prev : lastIdle s n i ≤ t
  · have old := stayed93 init p pre many ai aj pair old side prev
    exact ⟨old.2.2.1,.inr (by have := old.1;omega)⟩
  have rn := (idle_bounds s n j).1
  have vn := vr.trans_le rn
  have act : ∀ k, v ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (stay.trans l) h
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (act v le_rfl vn)
  subst i j d
  have early : t ≤ lastIdle s v y := by
    by_contra! bad
    obtain ⟨k,e,h⟩ := last_idle_step39 s n y (by omega)
    exact h ((idle_bounds s v y).2.2 k (by omega) (by omega))
  have ages : lastIdle s v y ≤ lastIdle s n y := by
    by_contra! bad
    obtain ⟨k,e,h⟩ := last_idle_step39 s v y (by omega)
    have m := (idle_bounds s v y).1
    exact h ((idle_bounds s n y).2.2 k (by omega) (by omega))
  have kick := last_idle_step39 s n (opp w) (by omega)
  have run := (idle_bounds s n (opp w)).2.2
  have toll := delay82O pat eq vr rn kick many ai aj pair act run
  have paid := both_runs39 rn le_rfl kick run ne pair
  have age := age50 pat eq
  have warm := narrow109S init p pre y
  have mono := span_mono s y early
  have growth := idle_run s v y
  have back := height_mono s (opp y) (idle_bounds s v y).1
  have rev := idle_run s n y
  have tail := height_run vn.le act
  have base := height_mono s y (show t ≤ lastIdle s n y by omega)
  have q := high_three_window s t v tv (fun k _ h => many k (h.trans vn))
  have q1 : surplusH s (lastIdle s v y) ≤ surplusH s v := by
    have := high_three_window s _ v (idle_bounds s v y).1 (fun k _ h => many k (h.trans vn))
    unfold surplusH
    omega
  have small : 2*surplusH s v + span s (lastIdle s v y) y -
      (lastIdle s v y:ℤ) ≤ surplusH s n + 2 := by
    unfold baseH at growth
    unfold span
    omega
  have val : 184 ≤ 3*surplusH s (lastIdle s v y) + span s (lastIdle s v y) y ∨
      62 ≤ surplusH s n := by
    by_cases huge : 62 ≤ surplusH s n
    · exact .inr huge
    exact .inl (gain109S init p pre early (fun k h => many k (by have := (idle_bounds s v y).1;omega))
      (by omega))
  have due : 6*surplusH s v + 2*span s (lastIdle s v y) y - 2 ≤ excess39 s n := by
    unfold excess39
    unfold surplusH at small age ⊢
    omega
  have qt : surplusH s t ≤ surplusH s v := by unfold surplusH;omega
  omega

#print axioms stayed109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair109S.lean

```lean
import Stay109S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem pair109S (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    340 ≤ excess39 s n ∧ (366 ≤ excess39 s n ∨ 62 ≤ surplusH s n ∨
      (341 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+74 ≤ span s n x + lastIdle s n x)) := by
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

  by_cases late : v < lastIdle s n i
  · have finish (bound : 341 ≤ excess39 s n) : 340 ≤ excess39 s n ∧
        (366 ≤ excess39 s n ∨ 62 ≤ surplusH s n ∨
          (341 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+74 ≤ span s n x + lastIdle s n x)) := by
      obtain ⟨bi,bj⟩ := crossingWidth100 pat eq side ax
      have each (z : D) (age : v < lastIdle s n z) (width : 2*surplusH s v - 2 ≤ span s v z) :
          (n:ℤ)+74 ≤ span s n z + lastIdle s n z := by
        have m := span_mono s z age.le
        have b := height_mono s (opp z) (idle_bounds s n z).1
        have run := idle_run s n z
        unfold baseH at run
        unfold span at m width ⊢
        omega
      refine ⟨by omega,.inr (.inr ⟨bound,?_⟩)⟩
      intro z h
      rcases pair z h with e|e
      · rw [e]; exact each _ late bi
      rw [e]; exact each _ vr bj
    apply finish
    rcases le_or_gt t (lastIdle s v y) with young|ancient
    · have age := age50 pat eq
      have first := (youngPrices71O initial p pre).1
      obtain ⟨_,_,_,_,_,_,_,_,low,_⟩ := prices52 initial p pre
      unfold excess39
      unfold surplusH at q q1 q2 age first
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
    have z := terms.2.2
    dsimp only [Terms87O,flank71O] at terms
    have cut := cut87O pat eq (q.trans q1) (by omega) (by omega) (by omega)
    exact (twoDates108S pat ax side ne ai aj pair old late many (q.trans q1) eq level (by omega) cut)
  have mid := (stayed109S initial p pre many ai aj ne pair old side pat eq tv vr ax (le_of_not_gt late))

  exact ⟨mid.1,mid.2.imp_right Or.inl⟩

theorem haul109S (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    340 ≤ excess39 s n ∧ (366 ≤ excess39 s n ∨ 62 ≤ surplusH s n ∨
      (341 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+74 ≤ span s n x + lastIdle s n x)) := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair109S (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩))
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair109S init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side)

theorem package109S (init : Reached s 0) (n : ℕ)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (few : (moves s n).card < 3) :
    340 ≤ excess39 s n ∧ (366 ≤ excess39 s n ∨ 62 ≤ surplusH s n ∨
      (341 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+74 ≤ span s n x + lastIdle s n x)) := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  exact haul109S init p clean many few

#print axioms pair109S
#print axioms haul109S
#print axioms package109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Force106S.lean

```lean
import Absent101
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


variable {j : D} {W : ℤ}

/-- In a first adjacent pair the neighbouring mover needs a face
of width at least the surplus plus the other mover's last pause.
Retaining this term doubles the old contribution of the surplus. -/
theorem faceForce106S (h : sides i j d) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j) :
    surplusH s n + lastIdle s n i - 1 ≤ H s n i + H s n (opp d) - H s n j := by
  have left : sides j i (opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
  have ne : j ≠ i ∧ d ≠ i ∧ opp d ≠ i ∧ opp d ≠ j := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
  have bill := paid_need (c:=d) s n {i} {j}
    (by simp [ne]) (by simp [ne]) (by simp [ne])
    (fun k a => by rcases pair k a with rfl|rfl <;>simp)
  have cap := open_side left aj ai (by intro z;exact (pair _ z).elim ne.2.2.1 ne.2.2.2)
  have av : 2*M s n i - bonus i ≤ H s n i := short_step s n i
  have age := idle_run s n i
  have pay := lower_bill s n i
  have ma := bonus_upper s n (opp i)
  have mb := bonus_upper s n (opp j)
  have mc := bonus_upper s n d
  unfold need at bill
  rw [side_mass s n h] at bill
  simp only [mass,sum_singleton] at bill
  unfold surplusH
  rw [side_high s n h]
  obtain ⟨bj,bd,bi,bl,br,sg⟩ := sign_pattern h
  omega

theorem force106S (early : ∀ k < n, 3 ≤ (moves s k).card)
    (few : (moves s n).card < 3) (ai : active s n i)
    (warm : (n:ℤ)+W ≤ span s n i + lastIdle s n i) :
    2*surplusH s n + W - 2 ≤ 2*tension39 s n i := by
  obtain ⟨a,eq⟩ := first_adjacent39 s n early few
  have activeAt (x : D) : active s n x ↔ x=a ∨ x=left a := by
    have g : active s n x ↔ x ∈ moves s n := by simp [moves]
    rw [g,eq,mem_insert,mem_singleton]
  obtain ⟨j,d,h,act,pair⟩ : ∃ j d, sides i j d ∧ active s n j ∧
      ∀ x, active s n x → x=i ∨ x=j := by
    rcases (activeAt i).mp ai with rfl|rfl
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,(activeAt _).mpr (.inr rfl),fun x m => (activeAt x).mp m⟩
    have side : sides (left a) a (opp (right a)) := by fin_cases a <;> unfold sides <;> decide
    exact ⟨_,_,side,(activeAt _).mpr (.inl rfl),fun x m => ((activeAt x).mp m).symm⟩
  have face := faceForce106S h ai act pair
  have rel : sides d i (opp j) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
  have side := earlyCap71O s n rel
  have bonus₀ : bonus i ≤ 1 := by fin_cases i <;> decide
  unfold surplusH tension39
  unfold surplusH at face
  unfold span at warm
  rw [side_high s n h] at face ⊢
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

#print axioms force106S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fund107S.lean

```lean
import Force106S
/- Adapted from Resources101. Retain the actual lower bound for
the old width when the surplus stays small at the first pair. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

open Align
variable {i j : D}

/-- If the first pair has small three-direction surplus, neither side may have held
continuously from the first split. This saves the old width on
both axes, including the older of the two sides. -/
theorem common107S (init : Reached s 0)
    (many : ∀ r < n, 3 ≤ (moves s r).card) (few : (moves s n).card < 3)
    (cheap : surplusH s n < 94) (act : active s n i) :
    39 ≤ lastIdle s n i ∧ (n:ℤ)+170-3*surplusH s n ≤ span s n i + lastIdle s n i := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  obtain ⟨a₀,z⟩ := first_adjacent39 s n many few
  have eq : ∀ x, active s n x ↔ x=a₀ ∨ x=left a₀ := by
    intro x
    have g : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←g,z,mem_insert,mem_singleton]
  have other : ∃ j d, j ≠ i ∧ active s n j ∧
      (∀ r, active s n r → r=i ∨ r=j) ∧ sides i j d := by
    rcases (eq i).mp act with rfl|rfl
    · exact ⟨_,_,(different i).1,(eq _).mpr (.inr rfl),fun r => (eq r).mp,
        .inl ⟨rfl,rfl⟩⟩
    have v : ∃ d, sides (left a₀) a₀ d := by
      fin_cases a₀ <;> unfold sides <;> decide
    obtain ⟨d,h⟩ := v
    exact ⟨_,d,(different a₀).1.symm,(eq _).mpr (.inl rfl),
      fun r h => ((eq r).mp h).symm,h⟩
  obtain ⟨j,d,_,aj,pair,side⟩ := other
  have later : t < lastIdle s n i := by
    by_contra! old
    rcases le_total (lastIdle s n j) (lastIdle s n i) with e|e
    · have rel : sides j i (opp d) := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
      exact not_le_of_gt cheap (stayed93 init p clean many aj act
        (fun r a => (pair r a).symm) e rel (e.trans old)).1
    exact not_le_of_gt cheap (stayed93 init p clean many act aj pair e side old).1
  have age := (Align.first init p clean).2.1
  have q : surplusH s t ≤ surplusH s n := by
    have := high_three_window s t n tn.le (fun k _ e => many k e)
    unfold surplusH
    omega
  have w := allSpan71O init p clean i
  have y := span_mono s i later.le
  have m := height_mono s (opp i) (idle_bounds s n i).1
  have run := idle_run s n i
  unfold baseH at run
  unfold span at *
  omega

theorem fund107S (init : Reached s 0) (many : ∀ r < n, 3 ≤ (moves s r).card)
    (few : (moves s n).card < 3) :
    ∃ W : ℤ, 0 ≤ W ∧ 1500 ≤ 4*excess39 s n + 2*surplusH s n + W + 37 ∧
      2*1500 ≤ 8*excess39 s n + 4*surplusH s n + 3*W - 10 ∧
      ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i := by
  have b := package101 init n many few
  have p : 38 ≤ surplusH s n := by
    have e := (package87O init n many few).2.1
    unfold surplusH; omega
  by_cases cheap : excess39 s n < 338
  · exact ⟨74,by decide,by omega,by omega,fun _ act => warm100 init many few cheap act⟩
  by_cases lean : surplusH s n < 94
  · refine ⟨max 48 (170-3*surplusH s n),by omega,by omega,by omega,?_⟩
    intro i act
    have low := common101 init many few lean act
    have extra := (common107S init many few lean act).2
    omega
  refine ⟨0,by decide,by omega,by omega,?_⟩
  intro i _
  have z := idle_run s n i
  have low := h_lo s (lastIdle s n i) i
  have back := h_lo s n (opp i)
  unfold span
  unfold baseH at z
  omega

#print axioms fund107S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fund109S.lean

```lean
import Pair109S
import Fund107S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
theorem fund109S (init : Reached s 0) (many : ∀ r < n, 3 ≤ (moves s r).card)
    (few : (moves s n).card < 3) :
    ∃ W : ℤ, 0 ≤ W ∧ 1543 ≤ 4*excess39 s n + 2*surplusH s n + W + 37 ∧
      2*1543 ≤ 8*excess39 s n + 4*surplusH s n + 3*W - 10 ∧
      ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i := by
  obtain ⟨b,alt⟩ := package109S init n many few
  have p : 38 ≤ surplusH s n := by
    have e := (package87O init n many few).2.1
    unfold surplusH; omega
  by_cases small : surplusH s n < 94
  · rcases alt with plenty|late|⟨big,room⟩
    · exact ⟨48,by decide,by omega,by omega,fun _ act => common101 init many few small act⟩
    · exact ⟨48,by decide,by omega,by omega,fun _ act => common101 init many few small act⟩
    exact ⟨74,by decide,by omega,by omega,room⟩
  refine ⟨0,by decide,by omega,by omega,?_⟩
  intro i _
  have z := idle_run s n i
  have low := h_lo s (lastIdle s n i) i
  have back := h_lo s n (opp i)
  unfold span
  unfold baseH at z
  omega

#print axioms fund109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price109S.lean

```lean
import Fund109S
/- Adapted from jamesl34j's Price101, using both active directions
to double the contribution of the first-pair surplus. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {W : ℤ} {s : Strategy} {n v : ℕ} {j : D}

set_option maxHeartbeats 1400000 in
theorem price109S {T X : ℕ} (lim : T ≤ 1543) (nw : 0 ≤ W) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i)
    (bank : 340 ≤ excess39 s n) (_price : FirstBill60 s n X) (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 37)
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
  have face := force106S early first main (modest i main)
  have ageMin : 39 ≤ lastIdle s n i ∨ 94 ≤ surplusH s n :=
    or_iff_not_imp_right.mpr (fun h => (common107S init early first (by omega) main).1)
  have old : (T:ℤ) ≤ 2*tension39 s n i + lastIdle s n i + 4*excess39 s n := by
    unfold surplusH at face ageMin
    unfold excess39
    omega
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

#print axioms price109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {W : ℤ} {s : Strategy} {n v y p u m T : ℕ} {i j d : D}

theorem no_restart109S {X : ℕ} (lim : T ≤ 1543) (nw : 0 ≤ W) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 37)
    (floorN : 99 ≤ n) (_nu : n ≤ u)
    (first : (moves s n).card < 3) (uv : u ≤ v) (early0 : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+340 ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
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
  have z := price109S (T:=T) lim nw init modest (by unfold excess39;omega) price upper early0 first (fun k a b => two k a (b.trans yv)) small jy still
  unfold excess39 at z
  change (p:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u at bound
  have head : (n:ℤ)+1 ≤ (p:ℤ) := by omega
  have late : 185 ≤ n := by
    have pressure := price.1
    obtain ⟨r,rn,c,short,interval⟩ := sparse_certificate s n (by omega) first
    have ex : ∃ t, t < r ∧ splitAt s t := by
      by_contra bad
      have four := (four_before s c (t:=r) (fun j e g => bad ⟨j,e,g⟩)).1
      unfold span at short
      omega
    obtain ⟨tr,sp⟩ : Nat.find ex < r ∧ splitAt s (Nat.find ex) := Nat.find_spec ex
    obtain ⟨x₁,x₂,x₃,pat⟩ := orient sp
    have age := (Align.first init pat (fun k e g => Nat.find_min ex e ⟨e.trans tr,g⟩)).2.1
    omega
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

theorem support109S {T : ℕ} {X : ℕ} (lim : T ≤ 1543) (nw : 0 ≤ W) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 37)
    (first : (moves s n).card < 3) (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+340 ≤ high s n)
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
  have bound := no_restart109S (u:=u) lim nw init modest price upper kn nu first uv early bank many (by omega) aj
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

#print axioms no_restart109S
#print axioms support109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch109S.lean

```lean
import Price109S
/- Carry the doubled surplus through jamesl34j's Switch101.
The two alternatives in switching101 require different charges.
In the second one retain the first pair's tension to the later pair. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

set_option maxHeartbeats 3000000 in
theorem switch109S (init : Reached s 0) (one : sole s m d)
    (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (n99 : 99 ≤ n) (nu : n ≤ u)
    (early : ∀ k < n, 3 ≤ (moves s k).card)
    (two : (moves s n).card < 3) :
    (1543:ℤ) ≤ 2*(high s v - 2*(v:ℤ)) + u := by
  by_contra! budget
  obtain ⟨_,pressure,price⟩ := package87O init n early two
  have bank := (package109S init n early two).1
  obtain ⟨W,nonnegW,fund,deep,modest⟩ := fund109S init early two
  unfold excess39 surplusH at fund deep
  have und := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  unfold excess39 at bank
  have budgetDue := price.1
  let T := 1543
  have t : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 37 := by
    unfold T
    omega
  have low : (v:ℤ) < 2*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 37 := by omega
  have boundT : T ≤ 1543 := le_rfl
  have fix : (T:ℤ)=1543 := by decide
  obtain ⟨⟨c,side⟩,pn⟩ := support109S (T:=T) boundT nonnegW init modest price t two one uv vm kick run
    ne aj ad pair dense prior n99 nu early (by omega) (by omega) (by omega)
  let L := (high s v + u - 3*(v:ℤ)).toNat
  have eq : (L:ℤ) = high s v + u - 3*(v:ℤ) := by unfold L;omega
  obtain ⟨a1,a2,a3⟩ := late_constraints39 (L:=L) one uv vm kick run ne aj ad pair
    (by omega) side
  have nv := nu.trans uv
  have ne_run : ∀ k, n ≤ k → k < v → active s k j :=
    fun k l h => (idle_bounds s v j).2.2 k (pn.trans l) h
  have jn : active s n j := nv.eq_or_lt.elim (fun e => e.symm ▸ aj) (ne_run n le_rfl)
  have room := modest j jn
  have force := force106S early two jn room
  unfold surplusH tension39 at force
  have force' : 2*(high s n - 3*(n:ℤ))+W-2 ≤
      2*(high s n + H s n j - H s n d - H s n c - 2*(n:ℤ)) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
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
  have width := (width88 init early two jn).1
  unfold excess39 span at width
  have outer : sides (opp c) d (opp j) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  have edge := earlyCap71O s n outer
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
    have miss := switching101 room nu uv many dense ne_run (c:=c) (by
      intro act
      have z1 : c ≠ d ∧ c ≠ j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      exact (both c act).elim z1.1 z1.2)
    unfold excess39 at miss
    have widthD := (width88 init early two ai).1
    unfold excess39 span at widthD
    rcases miss with h|h <;>
      linarith only [h,budget,width,widthD,edge,angC,sign_j,tight,force',a2,a3,eq,highL,grow,old,oldd,runD,oldD,sums,qj,lo,
        (firstPair54 init early two).1,pressure,bank,uv,fund,deep,nonnegW]
  subst i
  have transverse := thirdSpan54 flip both
  unfold span at transverse
  have h : high s n - 2*(n:ℤ) + H s n c ≤ 2*H s n j + H s n (opp d) + H s n (opp j) - W + 1 := by
    unfold span at room
    have off := idle_run s n j
    have z := h_lo s (lastIdle s n j) j
    unfold baseH at off
    rcases Nat.eq_zero_or_pos (lastIdle s n j) with h|h
    · omega
    have slope := (slope61 ni ai jn both (idle_bounds s n j).1
      (last_idle_step39 s n j h) (idle_bounds s n j).2.2).2
    rw [adjSum71O s n relC] at slope
    omega
  linarith only [budget,h,force',a2,eq,highL,grow,oldd,runD,oldD,old,tight,sums,angD,pressure,lo,bank,fund,deep,nonnegW]


theorem soleDelay109S (init : Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) :
    (1544:ℤ) ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ :=
    extract39 (verified39 init) late many one
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 (opening170 init) one uv vm kick run ne aj pair dense prior
  have lower := switch109S init one uv vm kick run ne aj ad pair dense prior kn nu early two
  have tail := over_span (s:=s) vm 2 (fun k l h => many k (by omega) h)
  have stop := run_end39 (uv.trans vm) kick run one
  omega

#print axioms switch109S
#print axioms soleDelay109S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Scale117.lean

```lean
import Switch109S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {T m n j : ℕ}

theorem terminal1543 (init : Reached s 0) : Terminal89 s 1543 := by
  intro m d h many one
  exact soleDelay109S init h many one

theorem persistent117 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+340 ≤ T+1) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((340:ℤ) ≤ excess39 s n ∧
      ((T:ℤ)+1 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 (Align.opening170 init))
  | succ j h ih =>
    have step := high_step s j
    have paid : (340:ℤ) ≤ excess39 s j ∧
        ((T:ℤ)+1 ≤ high s j - (j:ℤ) ∨ ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card) ∨
        (∀ r < j+1, 3 ≤ (moves s r).card) := by
      rcases ih (by omega) with prev|prev
      · by_cases dense : 3 ≤ (moves s j).card
        · refine Or.inr ?_
          intro r hr
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with l|l
          · exact prev r l
          exact l.symm ▸ dense
        exact Or.inl ⟨(package109S init _ prev (lt_of_not_ge dense)).1,Or.inr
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
        apply cost h prior (d:=d)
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

theorem steady117 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+340 ≤ T+1) : min (n+18:ℤ) 340 ≤ excess39 s n := by
  rcases persistent117 init cost late early with dense|price
  · have h := (bridge91 (Align.verified39 init)).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1


theorem ratesFrom117 (init : Reached s 0) (cost : Terminal89 s T) : Rates80 s 340 T := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n dense two
    have u := (start1270 s init).inputs n dense two
    exact ⟨(package109S init _ dense two).1,u.2.1⟩
  · exact fun late early => persistent117 init cost late early
  exact fun late early => steady117 init cost late early

#print axioms terminal1543
#print axioms ratesFrom117
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Volume117.lean

```lean
import Scale117
import Gain86
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {B T a n N : ℕ}

/- Sum at odd dates. A single delay d is charged on 113 pairs and
    earned back on the final 113 pairs, independently of the split date. -/
set_option maxHeartbeats 1800000 in
theorem gain117 (init : Reached z 0) (price : Price86V z 226) (bill : Rates80 z 340 T)
    (top : 1200 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ) (far : 568 ≤ N) :
    73196 ≤ net50 s 568 := by
  have b := curve50 (verified39 init) (opening170 init) (k:=39)
    (fun i l => cmp i (by omega)) (by decide)
  change (3193:ℤ) ≤ net50 s 96 at b
  obtain ⟨d,_,early,late⟩ := rates86 price init bill
  have g0 := sumRate80 (a:=96) (k:=10) cmp (by omega) ((116:ℤ)-d) 2 (by
    intro i hi
    have w := early (96+2*i+1) (by omega) (by omega)
    omega)
  have g1 := sumRate80 (a:=116) (k:=93) cmp (by omega) ((155:ℤ)-d) 1 (by
    intro i hi
    have w := early (116+2*i+1) (by omega) (by omega)
    omega)
  have g2 := sumRate80 (a:=302) (k:=10) cmp (by omega) ((340:ℤ)-d) 0 (by
    intro i hi
    have w := early (302+2*i+1) (by omega) (by omega)
    omega)
  have g3 := sumRate80 (a:=322) (k:=10) cmp (by omega) ((340:ℤ)) 0 (by
    intro i hi
    have w := bill.steady (n:=322+2*i+1) (by omega) (by omega)
    omega)
  have g4 := sumRate80 (a:=342) (k:=113) cmp (by omega) ((340:ℤ)+d) 0 (by
    intro i hi
    have w := late (342+2*i+1) (by omega) (by omega)
    omega)
  norm_num at g0 g1 g2 g3 g4
  omega

theorem middle117 (init : Reached z 0) (price : Price86V z 226) (bill : Rates80 z 340 T)
    (top : 1200 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ)
    (k : ℕ) (kn : n = 568+2*k) (end' : n+340 ≤ T+2) (room : n ≤ N) :
    73196 + (k:ℤ)*342 ≤ net50 s n := by
  have x := gain117 init price bill top cmp (by omega)
  have z' := sumRate80 (a:=568) (k:=k) cmp (by omega) 340 0 (by
    intro i hi
    have w := bill.steady (n:=568+2*i+1) (by omega) (by omega)
    omega)
  rw [← kn,zero_mul, add_zero] at z'
  omega

theorem volume117 (op : ∀ z, Reached z 0 → Rates80 z 340 T)
    (price : ∀ z, Reached z 0 → Price86V z 226)
    (top : 1200 ≤ T) (k j : ℕ) (kn : n = 568+2*k)
    (end' : n+340 ≤ T+2) (lo : T+1 ≤ n+340) (target : N = n+2*j) (hi : N ≤ T+3)
    (s : Strategy) : 73196 + (k:ℤ)*342 + (j:ℤ)*(T+3-(n:ℤ)-j) ≤ net50 s N := by
  obtain ⟨z,init,w⟩ := transfer50 s N (by omega)
  have cmp (i : ℕ) (l : i ≤ N) := (w i l).1
  have p := middle117 init (price z init) (op z init) top cmp k kn end' (by omega)
  have q := tail86 (op z init) cmp (by omega) lo j (by omega) (by omega)
  rw [← target] at q
  omega

#print axioms gain117
#print axioms volume117
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Result1546.lean

```lean
import Volume117
import Extend89

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset Front Align Deadlines Load Geom

namespace Align

theorem rates1546 (s : Strategy) (init : Reached s 0) : Rates80 s 340 1543 :=
  ratesFrom117 init (terminal1543 init)

theorem sites211193 (s : Strategy) : 211193 + freed s 1545 ≤ (burn s 1545).card := by
  have h := volume117 (n:=1204) (N:=1544) rates1546 price1270 (by decide) 318 170
    rfl (by decide) (by decide) rfl (by decide) s
  change (211192:ℤ) ≤ net50 s 1544 at h
  obtain ⟨z,init,cmp⟩ := transfer50 s 1545 (by decide)
  have up := linear86 (rates1546 z init) (by decide) 1544 (by decide) (by decide)
  have cap := total_bound z 1544
  have earn := earn50 (cmp 1544 (by decide)).1
  rw [show (1544:ℕ)+1=1545 by decide] at earn
  unfold need at earn
  unfold net50 at h earn
  omega

#print axioms rates1546
#print axioms sites211193
end Align

namespace Geom
variable {s : Strategy} {m K : ℕ}

theorem wide1546 (s : Strategy) : 1546 ≤ widths (burn s 1545) := by
  refine extent80 (b:=1204) (c:=1544) s (by decide) (by decide) ?_
  intro z init
  have h := (rates1546 z init).steady (n:=1204) (by decide) (by decide)
  unfold excess39 at h
  omega

theorem guards1546 (stop : Contained (play s m)) :
    1546 ≤ (rim (burn s m)).card :=
  (extent_final80 (c:=1544) stop (wide1546 s)).trans (perimeter _)

theorem date1546 (stop : Contained (play s m)) : 1546 ≤ m :=
  (guards1546 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

theorem lastRise1546 (s : Strategy) : 211193 + freed s 1545 ≤ (burn s 1545).card := by
  have l : ¬Contained (play s 1545) := fun h => absurd (date1546 h) (by decide)
  have h := slopes l (by decide : 1545 ≤ 1545)
  have w := sites211193 s
  omega

theorem horizon1556 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K) :
    burn s (3*K-1557) = burn s m ∧ Contained (play s (3*K-1556)) := by
  have g := (guards1546 stop).trans budget
  have h := past84 (c:=1544) (t:=3*K-1557) stop budget (by decide) (wide1546 s) (by omega)
  rw [show 3*K-1556 = 3*K-1557+1 by omega]
  exact h

theorem prefix1546 (A : Finset V) (budget : (rim A).card ≤ K) (enough : 1546 ≤ K) :
    check A = true ↔ ∃ p : Strategy, burn p (3*K-1557) = A :=
  finite84 (c:=1544) A budget (by decide) enough wide1546

theorem checker1546 (A : Finset V) : region84 1546 211193 A = true ↔ check A = true := by
  refine region_exact84 (fun p n stop => ⟨extent_final80 (c:=1544) stop (wide1546 p),?_⟩) A
  have h := lastRise1546 p
  have u := card_le_card (Deadlines.upper stop 1545)
  omega

#print axioms wide1546
#print axioms guards1546
#print axioms date1546
#print axioms lastRise1546
#print axioms horizon1556
#print axioms prefix1546
#print axioms checker1546
end Geom

namespace Screening
variable {s : Strategy} {m : ℕ}
theorem screen1546 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ 1546) : ByDate 2154 := by
  have count := lastRise1546 s
  have mono := card_le_card (burn_mono s (by decide : 1545 ≤ 1546))
  refine short80 (r:=608) stop budget (by decide) ?_
  norm_num
  omega
#print axioms screen1546
end Screening

namespace Bridge
theorem schedule1546 (p : ℕ → Point) (legal : Legal p) :
    (∀ t : ℕ, t < 1545 → ∃ v, v ∈ infected p (t+1) ∧ v ∉ infected p t) ∧
    (∃ S : Finset Point, 211193 ≤ S.card ∧ ∀ x, x ∈ S ↔ x ∈ infected p 1545) := by
  constructor
  · intro t early
    exact change82 (k:=1546) (fun _ _ stop => date1546 stop) legal (by omega)
  have u := lastRise1546 (readPlan p)
  exact sites82 legal (by omega)
#print axioms schedule1546
end Bridge
end Bio.hexagonal_grid_firefighter_one_per_turn
```

## Budget1546.lean

```lean
import Result1546
import Horizon96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Euler96 Align
variable {s : Strategy} {m K J : ℕ}

theorem price1546 : Inputs 1546 211193 977 := by
  refine ⟨by decide,wide1546,?_,by decide,by decide⟩
  intro p
  have := sites211193 p
  change 211193 ≤ (burn p 1545).card
  omega

def limit1546 (K : ℕ) := min (3*K-1557) ((8*K-977)/3)

theorem search1546 (K : ℕ) :
    Barrier.Wins K ↔ 1546 ≤ K ∧ ∃ p : Strategy,
      (rim (burn p (limit1546 K))).card ≤ K :=
  search96 price1546 K

theorem full1546 (K : ℕ) :
    Barrier.Wins K ↔ ∃ p : Strategy, Contained (play p (limit1546 K)) ∧
      (rim (burn p (limit1546 K))).card ≤ K :=
  full96 price1546 K

theorem uniform1546 (stop : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (no : ¬Barrier.Wins (J-1)) :
    let t := min (3*K-1557) ((9*K-(J+977))/3)
    burn s t = burn s m ∧ Contained (play s (t+1)) :=
  by_date96 price1546 stop cap no le_rfl

theorem minimum1546 (stop : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (no : ¬Barrier.Wins (K-1)) :
    burn s (limit1546 K) = burn s m ∧ Contained (play s (limit1546 K+1)) :=
  minimum96 price1546 stop cap no

#print axioms price1546
#print axioms search1546
#print axioms full1546
#print axioms uniform1546
#print axioms minimum1546
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Wave97.lean

```lean
import Cap39

/-! A finite enlargement U may swallow guards without creating new
ones. The wave is a deliberately generous reachability test inside U.
A selected guard launches at its ordinary deadline. Propagation
is confined to sites ahead of their old arrival or deadline, and
obstacles C suppress both launches and onward propagation. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

structure Envelope (A U : Finset V) : Prop where
  contains : A ⊆ U
  boundary : rim U ⊆ rim A

def inside (A U : Finset V) := rim A ∩ U

def wave (A U X C : Finset V) : ℕ → Finset V
  | 0 => ∅
  | j+1 =>
    wave A U X C j ∪ (((X ∩ due A (j+1)) ∪
      (((wave A U X C j).biUnion nbrs ∩ U) \ (ball A (j+1) ∪ due A (j+1)))) \ C)

def pulse (A U X C : Finset V) : ℕ → Finset V
  | 0 => ∅
  | j+1 => (wave A U X C j).biUnion nbrs

def gain (A U X C : Finset V) (j : ℕ) :=
  (pulse A U X C j ∩ rim U) \ due A j

theorem exterior (env : Envelope A U) : rim U = rim A \ U := by
  ext y
  constructor
  · exact fun h => mem_sdiff.mpr ⟨env.boundary h,(mem_rim.mp h).1⟩
  intro h
  obtain ⟨r,off⟩ := mem_sdiff.mp h
  obtain ⟨_,z,a,b⟩ := mem_rim.mp r
  exact mem_rim.mpr ⟨off,_,env.contains a,b⟩

theorem grows (A U X C : Finset V) : Monotone (wave A U X C) := by
  apply monotone_nat_of_le_succ
  intro i
  exact subset_union_left

theorem wave_in (sub : X ⊆ inside A U) (j : ℕ) : wave A U X C j ⊆ U := by
  induction j with
  | zero => exact empty_subset _
  | succ j ih =>
    intro x h
    rcases mem_union.mp h with e|e
    · exact ih e
    rcases mem_union.mp (mem_sdiff.mp e).1 with k|k
    · exact (mem_inter.mp (sub (mem_inter.mp k).1)).2
    exact (mem_inter.mp (mem_sdiff.mp k).1).2

theorem barrier (h : x ∈ wave A U X C j) : x ∉ C := by
  induction j with
  | zero => exact (notMem_empty _ h).elim
  | succ j ih =>
    rcases mem_union.mp h with e|e
    · exact ih e
    exact (mem_sdiff.mp e).2

theorem launch (src : x ∈ X) (old : x ∈ due A j) (off : x ∉ C) :
    x ∈ wave A U X C j := by
  cases j with
  | zero => exact (notMem_empty _ old).elim
  | succ j => exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_inter.mpr ⟨src,old⟩),off⟩)

theorem onward (p : x ∈ pulse A U X C j) (m : x ∈ U) (off : x ∉ C)
    (fast : x ∉ ball A j ∪ due A j) :
    x ∈ wave A U X C j := by
  cases j with
  | zero => exact (notMem_empty _ p).elim
  | succ j => exact mem_union_right _ (mem_sdiff.mpr
    ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨p,m⟩,fast⟩),off⟩)

theorem wave_from (h : y ∈ wave A U X C j) :
    ∃ x ∈ X, y ∈ wave A U {x} C j := by
  induction j generalizing y with
  | zero => exact (notMem_empty _ h).elim
  | succ j ih =>
    rcases mem_union.mp h with m|m
    · obtain ⟨x,e,k⟩ := ih m
      exact ⟨x,e,mem_union_left _ k⟩
    obtain ⟨a,off⟩ := mem_sdiff.mp m
    rcases mem_union.mp a with p|p
    · obtain ⟨src,old⟩ := mem_inter.mp p
      exact ⟨y,src,launch (mem_singleton_self _) old off⟩
    obtain ⟨ep,fast⟩ := mem_sdiff.mp p
    obtain ⟨e,m⟩ := mem_inter.mp ep
    obtain ⟨v,k,u⟩ := mem_biUnion.mp e
    obtain ⟨x,b,f⟩ := ih k
    exact ⟨x,b,onward (mem_biUnion.mpr ⟨v,f,u⟩) m off fast⟩

theorem pulse_from (h : y ∈ pulse A U X C j) :
    ∃ x ∈ X, y ∈ pulse A U {x} C j := by
  cases j with
  | zero => exact (notMem_empty _ h).elim
  | succ j =>
    obtain ⟨v,m,e⟩ := mem_biUnion.mp h
    obtain ⟨x,b,f⟩ := wave_from m
    exact ⟨x,b,mem_biUnion.mpr ⟨v,f,e⟩⟩

theorem gain_from (h : y ∈ gain A U X C j) :
    ∃ x ∈ X, y ∈ gain A U {x} C j := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨p,m⟩ := mem_inter.mp a
  obtain ⟨x,k,e⟩ := pulse_from p
  exact ⟨x,k,mem_sdiff.mpr ⟨mem_inter.mpr ⟨e,m⟩,b⟩⟩

#print axioms grows
#print axioms gain_from

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Release97.lean

```lean
import Wave97

/-! Release every internal guard whose own deadline could be
accelerated by a wave before K. All others remain blocked. The
new region includes the rest of U, even sections disconnected
from the source. Only the actual reachable part can create costs. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

def released (A U X C : Finset V) (K : ℕ) :=
  X ∪ (inside A U).filter fun y =>
    ∃ j ∈ range K, y ∈ wave A U X C j ∧ y ∉ due A j

def enlarged (A U X C : Finset V) (K : ℕ) :=
  ((U \ rim A) ∪ released A U X C K) \ C

structure Choice (A U X C : Finset V) : Prop where
  env : Envelope A U
  src : X ⊆ inside A U
  safe : Disjoint X C

theorem release_sub (h : Choice A U X C) (K : ℕ) :
    released A U X C K ⊆ inside A U :=
  union_subset h.src (filter_subset _ _)

theorem released_off (h : Choice A U X C) (m : x ∈ released A U X C K) : x ∉ C := by
  rcases mem_union.mp m with a|a
  · exact disjoint_left.mp h.safe a
  obtain ⟨_,_,b,_⟩ := (mem_filter.mp a).2
  exact barrier b

theorem released_mem (h : Choice A U X C) (K : ℕ) :
    released A U X C K ⊆ enlarged A U X C K :=
  fun _ m => mem_sdiff.mpr ⟨mem_union_right _ m,released_off h m⟩

theorem group (K : ℕ) (A U X C : Finset V) : X ⊆ released A U X C K := subset_union_left

theorem entered (h : Choice A U X C) (e : x ∈ released A U X C K) (a : x ∈ due A j) :
    x ∈ wave A U X C j := by
  rcases mem_union.mp e with z|z
  · exact launch z a (disjoint_left.mp h.safe z)
  obtain ⟨k,_,m,off⟩ := (mem_filter.mp z).2
  have le : k ≤ j := le_of_not_gt (fun gt => off (obligations _ gt.le a))
  exact grows _ _ _ _ le m

theorem region_sub (h : Choice A U X C) (K : ℕ) :
    enlarged A U X C K ⊆ U := by
  exact sdiff_subset.trans (union_subset sdiff_subset ((release_sub h _).trans inter_subset_right))

theorem old_mem (h : Choice A U X C) (e : x ∈ A) (clear : x ∉ C) (K : ℕ) :
    x ∈ enlarged A U X C K :=
  mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mpr
    ⟨h.env.contains e,fun r => (mem_rim.mp r).1 e⟩),clear⟩

theorem new_rim (h : Choice A U X C) (K : ℕ) :
    rim (enlarged A U X C K) ⊆ (rim A \ released A U X C K) ∪ C := by
  intro x m
  by_cases cut : x ∈ C
  · exact mem_union_right _ cut
  obtain ⟨off,y,a,u⟩ := mem_rim.mp m
  refine mem_union_left _ (mem_sdiff.mpr ⟨?_,fun z => off (released_mem h _ z)⟩)
  by_cases old : x ∈ U
  · exact of_not_not (fun no => off
      (mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨old,no⟩),cut⟩))
  exact h.env.boundary (mem_rim.mpr ⟨old,y,region_sub h _ a,u⟩)

theorem cheap (h : Choice A U X C) (K : ℕ) :
    (rim (enlarged A U X C K)).card + (released A U X C K).card ≤ (rim A).card + C.card := by
  have u := (card_le_card (new_rim h K)).trans (card_union_le _ _)
  have e := card_sdiff_add_card_eq_card ((release_sub h K).trans (show inside A U ⊆ rim A
    from inter_subset_left))
  omega

theorem tracking (h : Choice A U X C) (o : origin ∈ A) (K j : ℕ) :
    ball (enlarged A U X C K) j ⊆ ball A j ∪ wave A U X C j := by
  induction j with
  | zero => exact subset_union_left
  | succ j ih =>
    intro y m
    rw [ball] at m
    rcases mem_union.mp m with old|fresh
    · exact union_subset_union (balls A (Nat.le_succ j)) (grows _ _ _ _ (Nat.le_succ j)) (ih old)
    obtain ⟨a,b⟩ := mem_inter.mp fresh
    obtain ⟨x,e,u⟩ := mem_biUnion.mp a
    rcases mem_union.mp (ih e) with normal|early
    · by_cases was : y ∈ A
      · exact mem_union_left _ (reach_next normal u was)
      have guard : y ∈ rim A := mem_rim.mpr ⟨was,_,inner o _ normal,u⟩
      have chosen := (mem_union.mp (mem_sdiff.mp b).1).resolve_left
        (fun k => (mem_sdiff.mp k).2 guard)
      exact mem_union_right _ (entered h chosen (due_next normal u was))
    have pulse' : y ∈ pulse A U X C (j+1) := mem_biUnion.mpr ⟨x,early,u⟩
    by_cases old : y ∈ ball A (j+1) ∪ due A (j+1)
    · rcases mem_union.mp old with e|e
      · exact mem_union_left _ e
      have r : y ∈ rim A := by
        obtain ⟨z,u,a⟩ := mem_biUnion.mp (mem_sdiff.mp e).1
        exact mem_rim.mpr ⟨outside e,_,inner o _ u,a⟩
      have chosen := (mem_union.mp (mem_sdiff.mp b).1).resolve_left
        (fun k => (mem_sdiff.mp k).2 r)
      exact mem_union_right _ (entered h chosen e)
    exact mem_union_right _ (onward pulse' (region_sub h K b) (mem_sdiff.mp b).2 old)

#print axioms cheap
#print axioms tracking

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Billing97.lean

```lean
import Release97

/-! A new obligation either meets the replacement cut or lies on
the smaller outside rim. Internal guards reached too soon have
already been released. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

def charge (A U X C : Finset V) (j : ℕ) :=
  C ∩ (ball A j ∪ pulse A U X C j)

theorem exit (h : Choice A U X C) (o : origin ∈ A) (bound : j < K) (off : y ∉ enlarged A U X C K)
    (new : y ∉ due A j) (p : y ∈ pulse A U X C j) :
    y ∈ charge A U X C j ∪ gain A U X C j := by
  by_cases cut : y ∈ C
  · exact mem_union_left _ (mem_inter.mpr ⟨cut,mem_union_right _ p⟩)
  have exposed : y ∉ U := by
    intro u
    have r : y ∈ rim A := of_not_not (fun z => off
      (mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨u,z⟩),cut⟩))
    apply off
    apply released_mem h
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨r,u⟩,j,mem_range.mpr bound,onward p u cut (fun e => (mem_union.mp e).elim
        (fun m => (mem_rim.mp r).1 (inner o _ m)) new),new⟩)
  cases j with
  | zero => exact (notMem_empty _ p).elim
  | succ j =>
    obtain ⟨v,m,a⟩ := mem_biUnion.mp p
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨p,mem_rim.mpr ⟨exposed,_,wave_in h.src _ m,a⟩⟩,new⟩)

theorem costs (h : Choice A U X C) (o : origin ∈ A) (bound : j < K) :
    due (enlarged A U X C K) j ⊆
      (due A j \ released A U X C K) ∪ (charge A U X C j ∪ gain A U X C j) := by
  intro y e
  have off := outside e
  by_cases old : y ∈ due A j
  · exact mem_union_left _ (mem_sdiff.mpr ⟨old,fun s => off (released_mem h K s)⟩)
  apply mem_union_right
  cases j with
  | zero => exact (notMem_empty _ e).elim
  | succ j =>
    obtain ⟨x,k,a⟩ := mem_biUnion.mp (mem_sdiff.mp e).1
    rcases mem_union.mp (tracking h o K j k) with normal|early
    · have inA : y ∈ A := of_not_not (fun n => old (due_next normal a n))
      have cut := of_not_not (fun miss => off (old_mem h inA miss K))
      exact mem_union_left _ (mem_inter.mpr ⟨cut,mem_union_left _ (reach_next normal a inA)⟩)
    exact exit h o bound off old (mem_biUnion.mpr ⟨x,early,a⟩)

theorem account (h : Choice A U X C) (o : origin ∈ A) (bound : j < K) :
    (due (enlarged A U X C K) j).card + (released A U X C K ∩ due A j).card ≤
      (due A j).card + (charge A U X C j).card + (gain A U X C j).card := by
  have a := (card_le_card (costs h o bound)).trans (card_union_le _ _)
  have b := card_union_le (charge A U X C j) (gain A U X C j)
  have d := card_sdiff_add_card_inter (due A j) (released A U X C K)
  rw [inter_comm] at d
  omega

structure Before (A U X C : Finset V) (t : ℕ) : Prop where
  dueBy : X ⊆ due A t
  uncut : Disjoint C (ball A t)
  stable : ∀ i ≤ t, (gain A U X C i).card ≤ (X ∩ due A i).card
  clear : ∀ i ≤ t, Disjoint C (pulse A U X C i)

theorem unbilled (pre : Before A U X C t) (le : j ≤ t) : charge A U X C j = ∅ := by
  apply disjoint_iff_inter_eq_empty.mp
  apply disjoint_left.mpr
  intro x m h
  rcases mem_union.mp h with a|a
  · exact disjoint_left.mp pre.uncut m (balls A le a)
  exact disjoint_left.mp (pre.clear j le) m a

theorem deferred (h : Choice A U X C) (o : origin ∈ A)
    (pre : Before A U X C t) (le : j ≤ t) (bound : j < K) :
    (due (enlarged A U X C K) j).card ≤ (due A j).card := by
  have a := account h o bound
  rw [unbilled pre le,card_empty] at a
  have saved := card_le_card (inter_subset_inter (group K A U X C) (Subset.rfl : due A j ⊆ due A j))
  have allowed := pre.stable j le
  omega

#print axioms account
#print axioms deferred

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Against97.lean

```lean
import Billing97

/-! Opening more internal guards than the number of new blockers
would admit a cheaper win unless a later deadline fails. At
that single date all saved obligations must be repaid at once. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

structure Cheapest (A : Finset V) (K : ℕ) : Prop where
  valid : Eligible A K
  cap : (rim A).card ≤ K
  minimum : ¬Barrier.Wins (K-1)

theorem game (s : Strategy) (m : ℕ) (done : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (minimum : ¬Barrier.Wins (K-1)) :
    Cheapest (burn s m) K :=
  ⟨eligible_of done cap,cap,minimum⟩

theorem impossible (best : Cheapest A K) (o : origin ∈ U) (sz : (rim U).card < K) :
    ∃ j, j < (due U j).card := by
  by_contra! ok
  apply best.minimum
  exact Barrier.wins_of (A:=U) ⟨o,fun i => ⟨ok i,(rim_cap o i).trans (by omega)⟩⟩

theorem against (best : Cheapest A K) (h : Choice A U X C)
    (pre : Before A U X C t) (small : C.card < X.card) :
    ∃ j, t < j ∧
      j + 1 + (released A U X C K).card ≤ K + C.card ∧
      j + 1 + (released A U X C K ∩ due A j).card ≤
        (due A j).card + C.card + (gain A U X C j).card ∧
      X.card + 1 ≤ C.card + (gain A U X C j).card := by
  have o := best.valid.1
  have free : origin ∉ C := fun m => disjoint_left.mp pre.uncut m
    (balls A (Nat.zero_le t) (mem_singleton_self _))
  have good := old_mem h o free K
  have sub := card_le_card (group K A U X C)
  have a := cheap h K
  have b := best.cap
  have sz : (rim (enlarged A U X C K)).card < K := by omega
  obtain ⟨j,over⟩ := impossible best good sz
  have top := rim_cap good j
  have bound : j < K := by omega
  have late : t < j := by
    by_contra! early
    exact over.not_ge ((deferred h o pre early bound).trans (best.valid.2 j).1)
  have held : X ⊆ released A U X C K ∩ due A j :=
    subset_inter (group _ _ _ _ _) (pre.dueBy.trans (obligations A late.le))
  have n := card_le_card held
  have cap := (best.valid.2 j).1
  have spent : (charge A U X C j).card ≤ C.card := card_le_card inter_subset_left
  have u := account h o bound
  exact ⟨j,late,by omega,by omega,by omega⟩

theorem stress (best : Cheapest A K) (h : Choice A U X C)
    (pre : Before A U X C t) (small : C.card < X.card) :
    ∃ j, t < j ∧ j+X.card+1 ≤ K+C.card ∧ X.card+1 ≤ C.card+(gain A U X C j).card := by
  obtain ⟨j,late,bound,_,many⟩ := against best h pre small
  have := card_le_card (group K A U X C)
  exact ⟨j,late,by omega,many⟩

#print axioms game
#print axioms against
#print axioms stress

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Concurrent97.lean

```lean
import Against97

/-! An internal guard is included at time t if already due and if,
by every date through t, its individual wave moves at most one
outside obligation forward across that date. The erased guard can
pay this cost. Different launch dates can therefore be combined. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

def active (A U : Finset V) (t : ℕ) :=
  (inside A U ∩ due A t).filter fun x =>
    ∀ j : Fin (t+1), (gain A U {x} ∅ j.val).card ≤ 1

def targets (A U : Finset V) (t K : ℕ) (x : V) :=
  ((range (K-1)).filter fun j => t < j).biUnion fun j => gain A U {x} ∅ j

theorem active_mem (h : x ∈ active A U t) :
    x ∈ inside A U ∧ x ∈ due A t ∧ ∀ j ≤ t, (gain A U {x} ∅ j).card ≤ 1 := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact ⟨(mem_inter.mp a).1,(mem_inter.mp a).2,fun j le => b ⟨j,Nat.lt_succ_of_le le⟩⟩

theorem past (h : y ∈ wave A U {x} C j) : x ∈ due A j := by
  induction j generalizing y with
  | zero => exact (notMem_empty _ h).elim
  | succ j ih =>
    rcases mem_union.mp h with e|e
    · exact obligations A (Nat.le_succ _) (ih e)
    rcases mem_union.mp (mem_sdiff.mp e).1 with m|m
    · obtain ⟨s,q⟩ := mem_inter.mp m
      rwa [mem_singleton.mp s] at q
    obtain ⟨a,_⟩ := mem_inter.mp (mem_sdiff.mp m).1
    obtain ⟨v,u,_⟩ := mem_biUnion.mp a
    exact obligations A (Nat.le_succ _) (ih u)

theorem started (h : y ∈ gain A U {x} C j) : x ∈ due A j := by
  have m := (mem_inter.mp (mem_sdiff.mp h).1).1
  cases j with
  | zero => exact (notMem_empty _ m).elim
  | succ j =>
    obtain ⟨v,u,_⟩ := mem_biUnion.mp m
    exact obligations A (Nat.le_succ _) (past u)

theorem stable (sub : X ⊆ active A U t) : Before A U X ∅ t := by
  refine ⟨fun _ m => (active_mem (sub m)).2.1,disjoint_empty_left _,?_,fun _ _ => disjoint_empty_left _⟩
  intro j le
  have inc : gain A U X ∅ j ⊆ (X ∩ due A j).biUnion (fun x => gain A U {x} ∅ j) := by
    intro v e
    obtain ⟨x,m,a⟩ := gain_from e
    exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨m,started a⟩,a⟩
  apply le_trans ((card_le_card inc).trans card_biUnion_le)
  simpa using sum_le_sum (s:=X ∩ due A j) (fun x h =>
    (active_mem (sub (mem_inter.mp h).1)).2.2 j le)

theorem simultaneous (best : Cheapest A K) (env : Envelope A U)
    (sub : X ⊆ active A U t) (ne : X.Nonempty) :
    ∃ j, t < j ∧ j+X.card+1 ≤ K ∧
      j+X.card+1 ≤ (due A j).card + (X.biUnion fun x => gain A U {x} ∅ j).card ∧
      X.card+1 ≤ (X.biUnion fun x => gain A U {x} ∅ j).card := by
  have set : Choice A U X ∅ :=
    ⟨env,fun _ e => (active_mem (sub e)).1,disjoint_empty_right _⟩
  have pos := card_pos.mpr ne
  obtain ⟨j,late,limit,penalty,paid⟩ := against best set (stable sub) (by simpa using pos)
  have src : X ⊆ released A U X ∅ K ∩ due A j :=
    subset_inter (group _ _ _ _ _) ((stable sub).dueBy.trans (obligations _ late.le))
  have n := card_le_card src
  have k := card_le_card (group K A U X ∅)
  have inc : gain A U X ∅ j ⊆ X.biUnion fun x => gain A U {x} ∅ j :=
    fun _ m => mem_biUnion.mpr (gain_from m)
  have c := card_le_card inc
  rw [card_empty] at limit penalty paid
  exact ⟨j,late,by omega,by omega,by omega⟩

theorem target_mem (h : y ∈ targets A U t K x) :
    y ∈ rim U ∧ y ∉ due A (t+1) ∧
      ∃ j, t < j ∧ j+2 ≤ K ∧ y ∈ gain A U {x} ∅ j := by
  obtain ⟨j,e,m⟩ := mem_biUnion.mp h
  obtain ⟨r,l⟩ := mem_filter.mp e
  rw [mem_range] at r
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  exact ⟨(mem_inter.mp a).2,fun u => b (obligations A (by omega : t+1 ≤ j) u),j,l,by omega,m⟩

theorem strict_hall (best : Cheapest A K) (env : Envelope A U)
    (sub : X ⊆ active A U t) (ne : X.Nonempty) :
    X.card < (X.biUnion (targets A U t K)).card := by
  obtain ⟨j,late,bound,_,many⟩ := simultaneous best env sub ne
  have pos := card_pos.mpr ne
  apply many.trans
  apply card_le_card
  intro y h
  obtain ⟨x,a,b⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨x,a,mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),late⟩,b⟩⟩

#print axioms simultaneous
#print axioms strict_hall

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Distances97.lean

```lean
import Concurrent97

/-! A wave target really is earlier in U. Each step can reduce any
chosen distance potential by at most one. A single choice of index
and of target works for every such potential. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

def FirstDue (A : Finset V) (x : V) (d : ℕ) :=
  x ∈ due A d ∧ ∀ i < d, x ∉ due A i

def Speed (U : Finset V) (p : V → ℕ) :=
  ∀ v ∈ U, ∀ w ∈ nbrs v, p v ≤ p w + 1

theorem in_large (env : Envelope A U) (j : ℕ) : ball A j ⊆ ball U j := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    intro x h
    rw [ball] at h
    rcases mem_union.mp h with e|e
    · exact balls U (Nat.le_succ j) (ih e)
    obtain ⟨a,b⟩ := mem_inter.mp e
    obtain ⟨v,m,h⟩ := mem_biUnion.mp a
    exact reach_next (ih m) h (env.contains b)

theorem earlier (env : Envelope A U) (sub : X ⊆ inside A U) (j : ℕ) :
    wave A U X C j ⊆ ball U j := by
  induction j with
  | zero => exact empty_subset _
  | succ j ih =>
    intro x h
    rcases mem_union.mp h with e|e
    · exact balls U (Nat.le_succ j) (ih e)
    rcases mem_union.mp (mem_sdiff.mp e).1 with m|m
    · obtain ⟨s,p⟩ := mem_inter.mp m
      obtain ⟨v,u,a⟩ := mem_biUnion.mp (mem_sdiff.mp p).1
      exact reach_next (in_large env _ u) a (mem_inter.mp (sub s)).2
    obtain ⟨a,b⟩ := mem_inter.mp (mem_sdiff.mp m).1
    obtain ⟨v,u,f⟩ := mem_biUnion.mp a
    exact reach_next (ih u) f b

theorem strict_speedup (env : Envelope A U) (sub : X ⊆ inside A U)
    (h : y ∈ gain A U X C j) : y ∈ due U j \ due A j := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨p,m⟩ := mem_inter.mp a
  cases j with
  | zero => exact (notMem_empty _ p).elim
  | succ j =>
    obtain ⟨v,n,g⟩ := mem_biUnion.mp p
    exact mem_sdiff.mpr ⟨due_next (earlier env sub _ n) g (mem_rim.mp m).1,b⟩

theorem fast (sub : x ∈ inside A U) (first : FirstDue A x d)
    (h : y ∈ wave A U {x} C j) (p : V → ℕ) (speed : Speed U p) :
    d + p x ≤ j + p y := by
  induction j generalizing y with
  | zero => exact (notMem_empty _ h).elim
  | succ j ih =>
    rcases mem_union.mp h with e|e
    · have := ih e
      omega
    rcases mem_union.mp (mem_sdiff.mp e).1 with m|m
    · obtain ⟨s,q⟩ := mem_inter.mp m
      rw [mem_singleton] at s
      subst y
      have le : d ≤ j+1 := le_of_not_gt (fun lt => first.2 _ lt q)
      omega
    obtain ⟨a,_⟩ := mem_inter.mp (mem_sdiff.mp m).1
    obtain ⟨v,u,f⟩ := mem_biUnion.mp a
    have r := speed _ (wave_in (singleton_subset_iff.mpr sub) _ u) _ f
    have k := ih u
    omega

theorem travel (sub : x ∈ inside A U) (first : FirstDue A x d)
    (h : y ∈ gain A U {x} C j) (p : V → ℕ) (speed : Speed U p) :
    d + p x ≤ j + p y := by
  have a := (mem_inter.mp (mem_sdiff.mp h).1).1
  cases j with
  | zero => exact (notMem_empty _ a).elim
  | succ j =>
    obtain ⟨v,u,e⟩ := mem_biUnion.mp a
    have old := fast sub first u p speed
    have k := speed _ (wave_in (singleton_subset_iff.mpr sub) _ u) _ e
    omega

theorem fresh_active (sub : x ∈ inside A U) (first : FirstDue A x d) : x ∈ active A U d := by
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨sub,first.1⟩,fun j => ?_⟩
  suffices e : gain A U {x} ∅ j.val = ∅ by simp [e]
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  have a := (mem_inter.mp (mem_sdiff.mp h).1).1
  have le := j.isLt
  generalize j.val = i at a le
  cases i with
  | zero => exact notMem_empty _ a
  | succ i =>
    obtain ⟨w,e,_⟩ := mem_biUnion.mp a
    have low := fast sub first e (fun _ => 0) (by intro _ _ _ _; simp)
    omega

theorem depth_active (sub : x ∈ inside A U) (first : FirstDue A x d)
    (p : V → ℕ) (speed : Speed U p) (border : ∀ y ∈ rim U, p y = 0)
    (le : d ≤ t) (short : t < d+p x) : x ∈ active A U t := by
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨sub,obligations A le first.1⟩,fun j => ?_⟩
  suffices e : gain A U {x} ∅ j.val = ∅ by simp [e]
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  have demand := travel sub first h p speed
  rw [border v (mem_inter.mp (mem_sdiff.mp h).1).2] at demand
  have := j.isLt
  omega

#print axioms strict_speedup
#print axioms depth_active

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Matching97.lean

```lean
import Concurrent97
import Mathlib.Combinatorics.Hall.Finite

/-! Hall matching survives removal of any one proposed target. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

theorem resilient (best : Cheapest A K) (env : Envelope A U) (t : ℕ) (avoid : V) :
    ∃ f : ↥(active A U t) → V, Function.Injective f ∧
      ∀ x, f x ≠ avoid ∧ f x ∈ rim U ∧ f x ∉ due A (t+1) ∧
        ∃ j, t < j ∧ j+2 ≤ K ∧ f x ∈ gain A U {x.val} ∅ j := by
  let D := active A U t
  let h : D → Finset V := fun x => (targets A U t K x.val).erase avoid
  have ok (B : Finset D) : B.card ≤ (B.biUnion h).card := by
    rcases eq_empty_or_nonempty B with eq|ne
    · simp [eq]
    let X := B.image Subtype.val
    have sub : X ⊆ active A U t := by
      intro x m
      obtain ⟨y,_,rfl⟩ := mem_image.mp m
      exact y.property
    have n : X.Nonempty := ne.image _
    have sz : X.card = B.card := card_image_of_injective _ Subtype.val_injective
    let Z := X.biUnion (targets A U t K)
    have big : X.card < Z.card := strict_hall best env sub n
    have inc : Z ⊆ insert avoid (B.biUnion h) := by
      intro v m
      by_cases eq : v = avoid
      · exact mem_insert.mpr (Or.inl eq)
      obtain ⟨u,e,g⟩ := mem_biUnion.mp m
      obtain ⟨x,k,rfl⟩ := mem_image.mp e
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,k,mem_erase.mpr ⟨eq,g⟩⟩)
    have w := (card_le_card inc).trans (card_insert_le _ _)
    omega
  obtain ⟨f,inj,works⟩ := (all_card_le_biUnion_card_iff_existsInjective' h).mp ok
  refine ⟨f,inj,fun x => ?_⟩
  have good := mem_erase.mp (works x)
  exact ⟨good.1,target_mem good.2⟩

#print axioms resilient

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Band97.lean

```lean
import Distances97
import Matching97

/-! Admit all guards whose second approach to the boundary is still
pending. The potential and its exceptional boundary point may differ
for each source. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

theorem second (sub : x ∈ inside A U) (first : FirstDue A x d)
    (p : V → ℕ) (speed : Speed U p) (q : V)
    (border : ∀ y ∈ rim U, y ≠ q → p y = 0)
    (le : d ≤ t) (short : t < d+p x) : x ∈ active A U t := by
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨sub,obligations A le first.1⟩,fun j => ?_⟩
  have inc : gain A U {x} ∅ j.val ⊆ {q} := by
    intro v h
    apply mem_singleton.mpr
    by_contra ne
    have demand := travel sub first h p speed
    rw [border v (mem_inter.mp (mem_sdiff.mp h).1).2 ne] at demand
    have := j.isLt
    omega
  simpa using card_le_card inc

def changed (A U : Finset V) (t K : ℕ) :=
  ((range (K-1)).filter fun j => t < j).biUnion fun j => due U j \ due A j

theorem target_changed (env : Envelope A U) (sub : x ∈ inside A U)
    (m : y ∈ targets A U t K x) : y ∈ changed A U t K := by
  obtain ⟨j,h,k⟩ := mem_biUnion.mp m
  exact mem_biUnion.mpr ⟨j,h,strict_speedup env (singleton_subset_iff.mpr sub) k⟩

theorem calendar (best : Cheapest A K) (env : Envelope A U)
    (sub : X ⊆ active A U t) (ne : X.Nonempty) :
    ∃ j, t < j ∧ j+X.card+1 ≤ K ∧
      j+X.card+1 ≤ (due A j).card + (due U j \ due A j).card ∧
      X.card < (due U j \ due A j).card := by
  obtain ⟨j,late,debt,lo,hi⟩ := simultaneous best env sub ne
  have inc : (X.biUnion fun x => gain A U {x} ∅ j) ⊆ due U j \ due A j := by
    intro y m
    obtain ⟨x,e,h⟩ := mem_biUnion.mp m
    exact strict_speedup env (singleton_subset_iff.mpr (active_mem (sub e)).1) h
  have bound := card_le_card inc
  exact ⟨j,late,debt,by omega,by omega⟩

theorem clock (best : Cheapest A K) (env : Envelope A U)
    (sub : X ⊆ active A U t) (ne : X.Nonempty) :
    t + X.card + 2 ≤ K ∧ X.card < (rim U \ due A (t+1)).card := by
  have h := strict_hall best env sub ne
  obtain ⟨j,late,limit,_⟩ := simultaneous best env sub ne
  refine ⟨by omega,h.trans_le (card_le_card ?_)⟩
  intro v e
  obtain ⟨x,_,k⟩ := mem_biUnion.mp e
  obtain ⟨r,off,_⟩ := target_mem k
  exact mem_sdiff.mpr ⟨r,off⟩

theorem depth_limit (best : Cheapest A K) (env : Envelope A U)
    (sub : x ∈ inside A U) (first : FirstDue A x d)
    (p : V → ℕ) (speed : Speed U p) (q : V)
    (border : ∀ y ∈ rim U, y ≠ q → p y = 0) :
    d + max 1 (p x) + 2 ≤ K := by
  let t := d + max 1 (p x) - 1
  have mem : x ∈ active A U t := by
    by_cases pos : p x = 0
    · rw [show t = d by unfold t;omega]
      exact fresh_active sub first
    exact second sub first p speed q border (by unfold t;omega) (by unfold t;omega)
  have bound := (clock best env (singleton_subset_iff.mpr mem) (singleton_nonempty _)).1
  rw [card_singleton] at bound
  unfold t at bound
  omega

#print axioms calendar
#print axioms depth_limit

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Cut97.lean

```lean
import Band97

/-! A single launch date tolerates a further spatial cut. Every
replacement site costs a slot. Fewer blockers than launches leave
a strict surplus of accelerated outside guards on one date. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

theorem prelaunch (first : ∀ x ∈ X, FirstDue A x d) (le : i ≤ d) :
    pulse A U X C i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  obtain ⟨x,m,p⟩ := pulse_from h
  cases i with
  | zero => exact notMem_empty _ p
  | succ i =>
    obtain ⟨w,k,_⟩ := mem_biUnion.mp p
    exact (first x m).2 i (by omega) (past k)

theorem no_early_cost (first : ∀ x ∈ X, FirstDue A x d)
    (safe : Disjoint C (ball A d)) : Before A U X C d := by
  refine ⟨fun x m => (first x m).1,safe,?_,?_⟩
  · intro j le
    simp [gain,prelaunch first le]
  intro j le
  simp [prelaunch first le]

theorem blocked (best : Cheapest A K) (env : Envelope A U)
    (sub : X ⊆ inside A U) (first : ∀ x ∈ X, FirstDue A x d)
    (safe : Disjoint C (ball A d ∪ X)) (small : C.card < X.card) :
    ∃ j, d < j ∧ j+X.card+1 ≤ K+C.card ∧ X.card+1 ≤ C.card+(gain A U X C j).card := by
  obtain ⟨old,group⟩ := disjoint_union_right.mp safe
  exact stress best ⟨env,sub,group.symm⟩ (no_early_cost first old) small

/-- Opening any selection of rim sites without fresh exits
gives an admissible envelope, even for adjacent selections. -/
theorem enclose (A U : Finset V) (h : ∀ x ∈ U, nbrs x ⊆ A ∪ rim A) :
    Envelope A (A ∪ U) := by
  refine ⟨subset_union_left,?_⟩
  intro y m
  obtain ⟨off,x,e,a⟩ := mem_rim.mp m
  have old : y ∉ A := fun k => off (mem_union_left _ k)
  rcases mem_union.mp e with i|i
  · exact mem_rim.mpr ⟨old,x,i,a⟩
  exact (mem_union.mp (h x i a)).resolve_left old

theorem buried (best : Cheapest A K) (env : Envelope A U)
    (sub : x ∈ inside A U) (first : FirstDue A x d) :
    d + 3 ≤ K := by
  have one := fresh_active sub first
  have := (clock best env (singleton_subset_iff.mpr one) (singleton_nonempty _)).1
  rw [card_singleton] at this
  omega

theorem zero_exit (best : Cheapest A K) (first : FirstDue A x d)
    (h : nbrs x ⊆ A ∪ rim A) : d + 3 ≤ K := by
  have env := enclose A {x} (fun y m => by rw [mem_singleton.mp m];exact h)
  apply buried best env _ first
  have a := first.1
  refine mem_inter.mpr ⟨?_,mem_union_right _ (mem_singleton_self _)⟩
  cases d with
  | zero => exact (notMem_empty _ a).elim
  | succ d =>
    obtain ⟨v,n,e⟩ := mem_biUnion.mp (mem_sdiff.mp a).1
    exact mem_rim.mpr ⟨outside a,v,inner best.valid.1 _ n,e⟩

theorem surrounded (best : Cheapest A K) (env : Envelope A U)
    (sub : x ∈ inside A U) (first : FirstDue A x d) (h : nbrs x ⊆ U) :
    d + 4 ≤ K := by
  let p (v : V) : ℕ := if v = x then 2 else if v ∈ U then 1 else 0
  have speed : Speed U p := by
    intro v _ z e
    by_cases eq : v = x
    · subst v
      have k := h e
      unfold p
      split_ifs <;> omega
    unfold p
    split_ifs <;> omega
  have border (v : V) (m : v ∈ rim U) (_ : v ≠ x) : p v = 0 := by
    have no := (mem_rim.mp m).1
    have ne : v ≠ x := fun z => no (z ▸ (mem_inter.mp sub).2)
    simp [p,no,ne]
  have bound := depth_limit best env sub first p speed x border
  have eq : p x = 2 := by simp [p]
  rw [eq] at bound
  omega

#print axioms blocked
#print axioms zero_exit
#print axioms surrounded

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

## Temporal97.lean

```lean
import Cut97

/-! Entry points for the common-date test and a matching to genuinely
accelerated outer guards. The existing budget and deadline notions
are those from Deadlines and Deadlines.Barrier. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
open Finset
variable {A U X C : Finset V} {i j t d K : ℕ} {x y : V}

theorem distinct_targets (best : Cheapest A K) (env : Envelope A U) (t : ℕ) (avoid : V) :
    ∃ f : ↥(active A U t) → V, Function.Injective f ∧
      ∀ x, f x ≠ avoid ∧ f x ∈ rim U ∧ f x ∉ due A (t+1) ∧
        ∃ j, t < j ∧ j+2 ≤ K ∧ f x ∈ due U j \ due A j ∧
          ∀ d, FirstDue A x.val d → ∀ p, Speed U p → d + p x.val ≤ j + p (f x) := by
  obtain ⟨f,inj,valid⟩ := resilient best env t avoid
  refine ⟨f,inj,fun x => ?_⟩
  obtain ⟨ne,m,off,j,l,r,g⟩ := valid x
  have sub := (active_mem x.property).1
  exact ⟨ne,m,off,j,l,r,strict_speedup env (singleton_subset_iff.mpr sub) g,
    fun _ h => travel sub h g⟩

theorem obstruction (best : Cheapest A K) (env : Envelope A U) (t : ℕ)
    (ne : (active A U t).Nonempty) :
    ∃ j, t < j ∧ j + (active A U t).card + 1 ≤ K ∧
      j + (active A U t).card + 1 ≤ (due A j).card + (due U j \ due A j).card ∧
      (active A U t).card < (due U j \ due A j).card :=
  calendar best env Subset.rfl ne

theorem late_exits (best : Cheapest A K) (env : Envelope A U)
    (sub : x ∈ inside A U) (first : FirstDue A x d) :
    ∃ j, d < j ∧ j+2 ≤ K ∧ 2 ≤ (due U j \ due A j).card := by
  have early := fresh_active sub first
  obtain ⟨j,lt,limit,_,count⟩ := calendar best env
    (singleton_subset_iff.mpr early) (singleton_nonempty _)
  rw [card_singleton] at limit count
  exact ⟨j,lt,by omega,count⟩

#print axioms distinct_targets
#print axioms obstruction
#print axioms late_exits
#print axioms blocked
#print axioms depth_limit

end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Wave97
```

</details>
