# A lower bound of 2,454 guards and 533,344 sites burned by turn 2,453

Partial progress by jamesl34j using Codex, GPT-6, on [one firefighter per turn on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). **The unrestricted question remains open.** We prove the following necessary conditions.

* Any winning play must have at least **2,454 distinct exterior neighbours** at containment, hence at least 2,454 guards and turns (`guards2454`, `date2454`).
* Every legal schedule in the brick-wall formulation of [#35](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/35) grows strictly on each step $j<2453$. At date 2,453 at least **533,344 sites** are infected (`schedule2454`).
* After the standard normalization, the first step with fewer than three advancing directions has exactly two. During their current uninterrupted run, those two directions must already have advanced together with one particular third direction, and no others, on at least **53 steps** (`firstPair160S`). These steps need not be consecutive.
* For a proposed integer budget $K\ge2454$, it is equivalent to ask if some play has at most $K$ exterior neighbours on the single date
$$ h(K)=\min(3K-2465,\lfloor(8K-1518)/3\rfloor). $$
This is `search2454`. No search to that horizon was performed. See also `minimum2454` for every play winning at the least feasible budget.

We build on the numerical estimates in [24079](https://github.com/jamesl34j/left-to-solve-biology/blob/109da7e03da90dd5e2d20399a7683d38c5432646/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-33.md) and the structure of the first split in [24089](https://github.com/jamesl34j/left-to-solve-biology/blob/fcebffaac7aa2a4d1df906c6bb91d527ea78f91e/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-34.md). The prerequisite sources remain unchanged, including the reductions of retiredrats [#1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), thatoneguy006 and PythonProgrammer77. The normalization and transfer back to arbitrary strategies are essential to the numerical argument.

## Earlier obstructions

Use the six adjusted heights $H_i$ of the preceding notes. Write $H$ for their sum, $W_i=H_i+H_{\bar i}$ for a width and $q(j)=H(j)-3j$ for the surplus. An advance on step $j$ is a height increase from $j$ to $j+1$. We use $y$ for the first triple and $t$ for the first split, a triple that includes two opposite directions.

### Why the shortest pause interval is impossible

Keep the earlier gate notation with cyclic directions $A,B,G,D,E,C$ and dates $k<v<w<y$. On step $k$ only $A,E$ are quiet. After orientation $D$ pauses at $v$ and $C$ pauses at $w$. With the parity correction $\tau_j=(j+\beta_A)\bmod 2$, the previous estimates gave $w-v-\tau_v-\tau_w\ge4$. **`gap131` raises this to six.**

Equality at four would give $H_C(k)=1-\beta_C$, $H_A(k)=k-1$ and $H_E(k)\le 2+\beta_C$. Take a new vertex advancing $C$. Its parent $p$ lies on the line of height $1-\beta_C$ and would have to be newly burning at $k$. Near the origin such a parent is burning by step two or blocked. Further along the line let $j$ be its nonnegative $A$ height. The parity rule implies $A$ ran at full speed through date $k-1$, so there is an $A$ peak of height $j$ already at $j$. The bound on $C$ and the speed limit on $\bar E$ identify this peak uniquely as $p$ (`pin131`). Either way $p$ was already burning by $k-1$, a contradiction.

### At least 20 units of surplus at the first triple

`next133` is a separate opening result. Suppose $q(y)\le19$. The interval estimate above and the account at $k$ force $k=5$, $H(5)=21$ and $\beta_C=1$. In the order $A,E,C,D,B,G$, `shape132` leaves just two height vectors.

* $(3,2,1,5,5,5)$. The first line argument forces $H_C(3)=1$. The three full-speed directions and the total height bound $H(3)\le13$ keep both neighbouring heights at most two. A point at $C$ height one in this strip is a neighbour of the origin. It must then have been burning already at date one, giving six advances there and contradicting $H(1)\le5$.
* $(5,2,3,3,5,3)$. At least one of $G,E$ already has height three at date three. To see this, after the initial guard choose two distinct points at distance two reachable via the two other neighbours. Each has two outward successors reaching height three on one of these axes, with at least three successors in the union. Blocking both points costs too much by turn two. If one is blocked, stopping both successors of the other costs too much by turn three, as does stopping all the successors if both points burn. `Arms132` contains nine explicit certificates and `Fan132` checks the guard counts. Now $E\le2$ forces $G=3$. The remaining heights force $E=1$ at date three and $C,D\le2$. To reach $E=2$ by date five would require a parent already next to the origin, contradicting $E=1$ at date three (`Slow133`).

### Surplus at the split

Let $z$ be the step on which one of the margins $2q-W_i$ first goes from one to zero. The previous note charged the cost of maintaining two uninterrupted endpoints of the first triple on the way to $z$. `phase126O` sharpens this charge. Measure the interval by its length minus the increase in $q$. Each triple contributes one, four movers contribute zero, and five or six movers subtract one or two respectively. Keep the actual mass increases of the two complementary directions. `Ledger126O` accounts for the parity corrections when the middle direction first stops. Summation now bounds the payments by $q(z)-q(y)$ in place of twice that difference.

### A joint reserve of 28 and 26

Let $t$ be the first date with fewer than four movers, $z$ the first threshold and $n$ the last restart of the opposite wing in the first split. Then $t\le z<n$. Here $Q=q$, $S_j=H(j)-4j$ and $R_j=2j+\beta_C-H_A(j)-H_G(j)-H_E(j)$. The threshold is the step immediately before the first zero margin at a positive date. The reserve on axis $x$ is $Q_j+\operatorname{span}_x(j)-j$ at date $j$. Both $Q$ and each reserve are nondecreasing between $t$ and $n$.

The delay estimate **gap131** and parity of the opening central span improve the two endpoint prices to at least nine in **shield135O**. Therefore **valve135O** forces $Q_z-Q_t\ge8$ when $Q_t\le21$. The first endpoint miss now costs at least four before the miss itself. The same case split as in **bonus130O** raises each reserve by five, up to a cap at $Q_t+7$. The initial reserve is already at least 21 by **width96**, except at $Q_t=20$ where **widthBack139O** supplies the extra unit. The crucial opening inequality is $H_D(k)+H_B(k)-H_G(k)+\beta_C\ge5$. Indeed $S_k\ge1$, $R_k\ge0$, and the central axis already lags by at least four. Parity and the two adjacent height inequalities then dispose of the small calendars. Smaller surpluses are excluded by **next133**.

For $22\le Q_t\le23$, the middle and single directions still run at $t$. Under a hypothetical surplus gain below six, **toll134O** forces $R_k=1$ and $R_t=2$. The threshold axis has lag at least four. Three intervals in **phase126O** now cost at least six. Whether the endpoints persist or one misses, each reserve reaches at least $Q_t+4$ by **plus136O**. For $24\le Q_t\le25$, **valve131O** and **plus132O** give the respective gains four and two.

For $26\le Q_t\le27$ only two more surplus units are needed. A failure of this estimate forces $R_k\ge1$. If the surviving wing stops by $t$, the clock and deposit inequalities in **late138O** leave just $k=6$, $v=7$, $w=13$, with first stop $23\le m\le24$. At $k=5$ the required configuration contradicts the initial guard count in **early137O**. At $m$ the pair deposit requires at least twelve fresh sites on a single face. Its width permits at most eleven by **no138O**. Thus the transfer is aligned and one interval suffices in **valve138O**.

Larger surpluses already meet both bounds. This proves **reserve139O**. Applying **balance122** gives $28+26+1=55$ at the first split.

## The transition to two movers

Return to $t$ for the split date. In this section $Q$ stands for the surplus $q$, and $E$ denotes the excess above two advances per turn.

### From the first split to the first adjacent pair

For a normalized strategy let n be the first date with fewer than three moving directions. Write Q(j)=high(j)−3j, E(j)=j+Q(j), and W_X for the sum of opposite heights on axis X. By the adjacent-pair lemma exactly two directions move at n. Let u≤r be the starts of their current runs, older first. The pair charge gives E(n)≥2Q(n)+u+r+1. The result in package138Q is

* E(n)≥546, and
* E(n)≥584, or Q(n)≥141, or W_X(n)+lastIdle(n,X)≥n+108 for both moving X.

Let t be the first split. In a tie for older mover choose either order. Use the axis through the older mover’s neighbour other than the younger mover. Let v≥t be its **last** crossing before n, with high(v)−W_A(v)=2v. This quantity minus twice the date is negative from v+1 through n. We have v<r. Orient the six directions cyclically A,B,G,D,E,C at the crossing, with A,B,D moving. Set V=v+Q(v) and l=lastIdle(v,B). The crossing gives v≥l+2Q(v). Q is nondecreasing through n.

**First-split estimates.** At the first triple the total height is at least four times the date plus three by thick120. Each axis has already missed at least two advances by parity. Use the two wing pauses at the gate and the later central pause, all at least two steps before the triple. Thus high−2·date−width≥5 on every axis and this persists until the first split by other_axes. Extra132Q supplies this bound at the isolated direction's restart. Lines138Q and Costs138Q combine it with reserve139O in the three cases of middle122. These are linear inequalities checked in Lean.

In particular 3Q(t)+t≥275. Whenever B runs uninterrupted from t to v and moves at t, the estimates and repeat50 give V≥206. Put F=Q(v)+W_B(v)−v and P=D_v+B_v−G_v, where letters with subscripts denote heights. Then F≥53, P≥87 and P+F≥145. The debt of X is V plus its height minus its two neighboring heights minus three. Window138Q gives at least 84 on B and at least 146 on A and D.

**The older run already reaches t.** Here the pair is B,G. At the first A,B,G triple after v, the trace argument gives Q(n)−Q(v)≥P−1 and n≥r+P+F+Q(n)−Q(v). Additionally r−v≥23 or V≥229. Indeed, if a B,G,D triple occurs from r before that A,B,G triple, charge G and bound the B,D fronts. The strict crossing deficit and the absence of an earlier A,B,G triple give debt(B)+debt(D)≤V+1. Otherwise every step from r up to that triple advances A, C or E. The deficit limits combined C,E growth to r−v−1, while A misses at least 45 steps. This proves the delay, including the immediate case when the triple precedes r. Consequently Q(n)≥141 and E(n)≥229+145+2·86=546. See Meet128Q, Window138Q and Core138Q.

**The older run starts after t but reaches v.** Again the pair is B,G, with t≤l≤u. Put p=3Q(v)+W_B(l). The delay and pair charges give E(n)≥2p−2. If p<293, B is on the narrower axis of the first split and Q+W_B has gained at least l−t by l. Core138Q proves this by considering the first triple missing that axis. The corresponding first-split inequality and the trace give p+Q(n)+Q(v)+l≥584. The pair charge gives E(n)≥2(Q(n)+Q(v)+l)+2. Thus E(n)≥584 in either case. See Core138Q.

**Both runs start after v.** Each axis of the final pair already has width at least 2Q(v)−2≥108 at v, giving the stated lastIdle inequalities. If l≥t, the age and pair bounds give E(n)≥2(3Q(t)+t)+3. Otherwise apply the debts above. Window138Q gives r−v+Q(n)−Q(v)≥84. At the first triple z from u onward the dense intervening steps give Q(z)−Q(v)≥z−u. Window138Q gives either z−v≥49 or 2V+max(z−v,Q(z)−Q(v))≥461. In particular, when B,D both run through z, charging the third direction and using that G was idle at v gives V≥debt(B)+debt(D)+1≥231. When A,B run through z, projection onto the C axis uses the inactivity of both C and G at v. As V≥206, either alternative gives E(n)≥461+84+1=546.

### Triple orientations after a split

Use the earlier directional tension $T_d=E+H_d-H_{\rm left}-H_{\rm right}$, where $E=H_{\rm total}-2n$. At the second of the three run starts in the alternating-triple argument, the two-direction payment directly gives $T_d\le1-\operatorname{bonus}(d)$ for the earliest mover $d$. It is therefore enough to maintain all six tensions at two or more. This avoids any assumption that off-axis excesses remain positive after a split.

Every tension is at least three at the first triple. On dates with at least three movers the existing estimate of Pressure40 allows a decrease only to $q-1$ or above. On a two-mover date the existing prefix argument of Hold40 makes the movers adjacent while surplus has stayed at least three from the second date. Only the two outward neighbors can lose tension. The strict projected width bound of First60 and the strip estimate give tension at least $q$ at those two neighbors before the step, so it remains at least $q-1$ afterwards. As a result alternating triples are impossible through the first drop of surplus below three, even across earlier splits and pairs.

### A count of at least 53 triples

Write $T_i=H_{\rm total}-2n+H_i-H_{\rm left}-H_{\rm right}$ for the existing directional tension and $\beta_i$ for bonus. In a normalized strategy at the first split $t$, every direction satisfies $T_i(t)+\beta_i\ge54$.

To see how this bound arises, write the split as $a,b,\bar a$, with $c$ the other neighbor of $a$. Put $r=\operatorname{lastIdle}(\bar a)$, $u=\operatorname{lastIdle}(a)$, $X=u-r$, $Y=t-u$ and $D=\Delta_{r,t}(H_c+H_{\bar b})$. The overlap charge is exactly
$$
Y\ge T_b(r)-\operatorname{offset}(t,a)+D .
$$
The runs of $b,\bar a$ give $T_b(t)=T_b(r)+X+Y+D$. The first line of Lines138Q gives $2T_b(t)\ge87+H_b(t)+H_{\bar a}(t)-H_{\bar c}(t)\ge86+X+Y$. In fact `single155S` gives the stronger $3T_b(t)\ge 2\cdot87+2$, so $T_b(t)\ge59$.

The quiet side obeys $T_c(t)=T_c(r)+\Delta H_{\bar c}+2\Delta H_c$. Overlap gives $\Delta H_{\bar c}\ge T_b(r)+X-\operatorname{offset}(t,a)$. Insert $X\ge1+\operatorname{extra}_c(r)$ and apply both angular bounds to get $T_c(t)+\beta_c\ge2q(r)\ge56$. Basis154S and Scale155S check the other four directions, using the reserve at $r$, both split projections and the first triple in the middle interval if one exists.

Now consider **any** adjacent pair $b,\bar c$ at date $n$, with $b$ the older mover. Restart notation locally with $r$ the beginning of their common uninterrupted run. Stop at their first pair date in that run. Until then each date has at least three movers. Charge70O forces $H_a$ to gain at least $T_b(r)-\beta_a$ more than the surplus gains. Each unit requires an exact triple $\{a,b,\bar c\}$.

By `late156S`, $r$ follows the first split. If 53 earlier adjacent pairs occurred before $r$, the count already holds. Otherwise `price157S` keeps surplus at least three through $r$. On this interval any tension loss leaves at least $q-1$ and only adjacent pairs can spend surplus. Thus exact triples of this shape in the common run plus earlier adjacent pairs strictly before it number at least 53 (`any157S`). For the first pair **all 53 must be such triples** (`firstPair160S`). The estimate in terms of tension at $r$ itself (`every149S`) remains valid even after sole-mover dates.

## From the first pair to containment

### The first sole mover

Write $Q=H-3n$ and $E=H-2n$ as in the pair calculation. Use $W$ for a common lower bound on $W_i(n)+\mathrm{lastIdle}(n,i)-n$ for the moving axes. The two inequalities that `Fund139` supplies to `Switch139` with $T=2451$ are
$$
T\le4E(n)+2Q(n)+W+54,\qquad
2T\le8E(n)+4Q(n)+3W-10.
$$

When $Q(n)\ge141$, take $W=0$. Otherwise both moving directions restarted after the first split by `ancient138Q`. The width at the split supplies $W=56$ (`Common139` and `Width127`). This suffices if $E(n)\ge584$. In the remaining case use $W=108$ from the pair calculation. With $E(n)\ge546$ and $Q(n)\ge55$, the lower bounds in this branch give $8\cdot546+4\cdot55+3\cdot108-10=4902=2T$.

Follow the final run of the sole mover back to the intervening pair. The restart argument (`Price139`) forces its companion to have been active since the first pair. Its directional tension persists along this run. Depending on the earlier switch, use one of the two displayed inequalities. At the first sole-mover date $m$ we obtain $H(m)-m\ge2452$ (`soleDelay139`). As in the earlier budget proofs, the width comparison transfers to every strategy at date 2,453. The final perimeter is at least 2,454. This counts exterior neighbours even when they lie in holes.

### Recovering the cost of a delayed split

The charge `price139V` also yields $E(n)\ge t+350$ at the first pair, where $t$ is the first split. Put $B=546$. `rates139` uses one integer delay $0\le d\le37$ for two bounds. Early in the play the lower bound for $E(j)$ is
$$\min(2j+350+36-B,\ j+55,\ B)-d.$$
On later dates $j\ge B+19$ with $j+B+37\le T+1$ it is $B+d$. Thus the delay cancels on summation.

`Volume2454` starts at date 152 with 7,225 units of net growth and uses the steady estimate up to 178. On the odd dates between 178 and 528 the three early pieces have 18, 138 and 19 terms respectively. The steady estimate bridges 528 to 564. From 564 to 914 the 175 later terms replace the 175 earlier deductions. At date 914 the net lower bound is 186,460. The next 496 pairs take us to date 1,906, followed by 273 pairs through date 2,452. Including the last single step gives
$$186460+496\cdot548+273(2454-1906-273)+1=533344.$$
`Result2454` and `Budget2454` conclude the proof and apply the earlier finite-horizon reduction.

## Checking the proof

Save the Python block below as `collect35.py` next to `jamesl34j-35.md`. The first command extracts 1008 modules, including 98 new ones, from this note and 24 pinned source notes. It verifies their combined source checksum. The second command also compiles them in order with Lean 4.33.1. Put the matching Mathlib and its dependencies on `LEAN_PATH`. Use fresh output directories.

    python3 -I collect35.py jamesl34j-35.md extracted
    python3 -I collect35.py jamesl34j-35.md checked --build all

The build targets are `Budget2454`, `Twenty133`, `Last147S`, `Count160S`. To build just one target, replace `all` with its name. The new modules in dependency order are `Meet128Q`, `Window138Q`, `Width125O`, `Twice125O`, `Returned125O`, `Ledger126O`, `Series126O`, `Phase126O`, `Heavy127O`, `Delay127O`, `Safe127O`, `Minimum128O`, `Valve128O`, `Lag129O`, `Floor129O`, `Local129O`, `Valve129O`, `Arc130O`, `Drop130O`, `Lift130O`, `Recover130O`, `Bonus130O`, `Split130O`, `Extra132Q`, `Lines138Q`, `Costs138Q`, `Core138Q`, `Rim130`, `Rare130`, `Line131`, `Initial131`, `Block131`, `Calendar132`, `Shape132`, `Arms132`, `Fan132`, `Start132`, `Third132`, `Short133`, `Slow133`, `Twenty133`, `Late131O`, `Line131O`, `No131O`, `Align131O`, `Valve131O`, `Rise132O`, `Full132O`, `Plus132O`, `Narrow133O`, `Width133O`, `Bonus133O`, `Split133O`, `Local134O`, `Toll134O`, `Lag134O`, `Valve134O`, `Shield135O`, `Valve135O`, `Lift135O`, `Recover135O`, `Bonus135O`, `Split135O`, `Rise136O`, `Full136O`, `Plus136O`, `Early137O`, `Late138O`, `No138O`, `Valve138O`, `Focus139O`, `Hold139O`, `Back139O`, `Split139O`, `Held139`, `Rates139`, `Pair138Q`, `Charge139`, `Width127`, `Common139`, `Fund139`, `Price139`, `Switch139`, `Scale2454`, `Volume2454`, `Result2454`, `Budget2454`, `Debt141S`, `NoTurn142S`, `Paid146S`, `Last147S`, `Basis154S`, `Scale155S`, `Quota145S`, `Run149S`, `Hold156S`, `Count157S`, `Count160S`.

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
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/2ef4ab5841e9cdde06040afe44566e0aa84bc23c/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-29.md Joint92 Exact92
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/cc5135aeffcea6c9b830d8608338b95e1d37882f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-30.md Cross93 Alternate93 First93 Arc93 Sharp93 Clock93 Imbalance93 Fork94 Carrier94 Prism94 Drop94 Flank94 Spine94 Lone94 Wins93O Gap93O Rear94O Delay94 Gate94 Keep95 Last95 Wing95 Axis94O Cross94O Back94O Lateral94O Corner95O Reach95O Short94 Solo95O Fund96O Child96O Birth96O Growth96O Pair96O Series96O Solo96O Price95 Account97O Shadow97O Growth97O Series97O Datum97O Restart97O Burden96 Width96 Skew96 Pin97 Reach97 Quiet95 Outside95 Accrue96 Corner96S Guard96S Turn96S Hold96S Trim96S Return96S Circuit97 Charge98 Cross98 Renew97S Rejoin97S Rush97S Swarm97S Rebound97S Lead98
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/4243a1c2bb3acc3979b0fa893ae7d309b4da2060/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-31.md Last93 Miss93 Trace93 Stay93 Axes100 Warm100 Return101 TwoDates101 Pair101 Resources101 Price101 Absent101 - - - - Edges96 Corners96 Tree96 Connected96 Euler96 Turns96 Price96 Pair96 Angles96 Sources96 Thin96 TrimPath96 Fill96 Overlap96 Weight96 Restore96 Seams96 Area96 Cut96 Window96 Saving96 Horizon96 -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/75ceb18133e591015de9fc09c59a097f003794f5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-32.md Succession98S Later98S Switch98S Case98S Transfer98S Fixed99S Private99S Cargo99S Duration99S Lag99S Mark100S Rim100S Height101S Barrier102S Overlap103S Tilt104S Peak106 Carry102S Flip102S Tile102S Alternate103S Freeze103S Threshold106 Reserve107 Short107 Charge107 Debit108Q Corner108Q Tariff108Q Run108Q Barrier108Q Hold110 End111S Keep112S Tail108 Row98O Shadow98O Growth98O Series98O Datum98O Base98O Birth98O Cap98O Initial99O Clip99O Escrow99O Core100O Trigger100O Early100O Path100O Climb100O Grants100O Cascade100O Covered100O Growth100O Series100O Universal100O Path104O Climb104O Grants104O Cascade104O Covered104O Growth104O Series104O Datum104O Reserve101O Datum101O Sharp101O Restricted105O Pair105O Pressure105O Bracket105O Age105O Lag105O State105O Split105O Quiet105O Threshold105O Ceiling105O Price105O Seed105O Cost108 Rim108 Bracket108 Covered107O Strip106O Tall107O Loss107O Bonus107O Growth110O Series110O Radius110O Fresh110O Initial110O Growth107O Series107O Birth107O Anchor106O Datum107O Guard110O Relax111O RelaxAge111O RelaxRig111O Guard111O Relaxed111O Full111Q Rim111Q Stretch110 Price110 Select110 Single112 Apart112 Price112 - Switch113Q Oriented113Q - Unload114Q - - - Middle112S - Center112O Brace112O Finish112O Rebound112O Either113O Both113O Debit114O Limit116O Cost114O Tariff115O Cost116O Pick116O Miss116O Turn116O
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/109da7e03da90dd5e2d20399a7683d38c5432646/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-33.md - - - - - - - - Force106S Fund107S - - - - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/fcebffaac7aa2a4d1df906c6bb91d527ea78f91e/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-34.md Triple116S Double116S Centre115S One117S Return117S Full118S Shield118S Release119S End117O Wide117O Rent117O Pool117O Fee117O Charge118O Prices118O Right118O Budget118O Reserve118O Deposit115Q Pair115Q Alive115Q Guard115Q Range115Q Both116Q Relay116Q Long116Q Start117Q Compression118Q Wing120 Fork120 Price121 Surplus121 Late119Q After119Q Timing119Q Weight119Q Minimum119Q Floor119Q Price123 Spread122 Middle122 Balance122 Thick119Q Surplus119Q Clock118Q Early118Q First118Q Split123 Narrow124 Clock125 Window125 End126 Window119O Rent119O Visit119O Mark119O Price119O Slot119O Series119O Repeat119O Middle120O Gap120O Bill120O Bank121O Minus122O Toll122O Cover122O Support122O Bid123O Both123O Series123O Wings123O Phase123O High124O Safe124O Valve126 Split126 Last120S Pair120S Lock121S Angle126S After127S Alt128S End128S Terminal129S AltBill130S Barrier134S Mix134S Consecutive135S Hold136S Fixed137S Row138S - - -
local Meet128Q Window138Q Width125O Twice125O Returned125O Ledger126O Series126O Phase126O Heavy127O Delay127O Safe127O Minimum128O Valve128O Lag129O Floor129O Local129O Valve129O Arc130O Drop130O Lift130O Recover130O Bonus130O Split130O Extra132Q Lines138Q Costs138Q Core138Q Rim130 Rare130 Line131 Initial131 Block131 Calendar132 Shape132 Arms132 Fan132 Start132 Third132 Short133 Slow133 Twenty133 Late131O Line131O No131O Align131O Valve131O Rise132O Full132O Plus132O Narrow133O Width133O Bonus133O Split133O Local134O Toll134O Lag134O Valve134O Shield135O Valve135O Lift135O Recover135O Bonus135O Split135O Rise136O Full136O Plus136O Early137O Late138O No138O Valve138O Focus139O Hold139O Back139O Split139O Held139 Rates139 Pair138Q Charge139 Width127 Common139 Fund139 Price139 Switch139 Scale2454 Volume2454 Result2454 Budget2454 Debt141S NoTurn142S Paid146S Last147S Basis154S Scale155S Quota145S Run149S Hold156S Count157S Count160S"""
roots = "Budget2454 Twenty133 Last147S Count160S".split()
expected = "94d01293f763dc10240781a2fdf8bfa6ba85ad3b612f65b451a88e970d2eed02"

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

## Meet128Q.lean

```lean
import Return101
import Miss93
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

open Align
variable {i j x y : D} {z u : ℕ}

theorem charge128Q (ix : x ≠ i) (iy : y ≠ i)
    (tri : ∀ d, active s z d → d=i ∨ d=x ∨ d=y)
    :
    surplusH s z + lastIdle s z i + 1 ≤ 2*((front s z {x}).card:ℤ) + 2*((front s z {y}).card:ℤ) := by
  obtain ⟨a,o,r⟩ : ∃ a : D, a ≠ i ∧ opp a ≠ i := by fin_cases i <;> decide
  have k := paid_need (c:=a) s z {i} {x,y} (by simp [o]) (by simp [r])
    (by simp [ix,iy]) (fun d h => by rcases tri d h with e|e|e <;> simp [e])
  rw [sum_singleton,mass,sum_singleton] at k
  have p := need_pair s z ix
  have f := bonus_upper s z x
  have bill := lower_bill s z i
  have base := idle_run s z i
  have g := pairFront72O s z x y
  unfold surplusH
  omega

/-- For an active triple B,G,D, subtract G's run and pay for the two
remaining fronts. -/
theorem meet128Q (side : sides a b c) (ab : active s k b) (ad : active s k (opp a))
    (tri : ∀ i, active s k i → i=opp c ∨ i=b ∨ i=opp a) :
    2*H s k b + 2*H s k (opp a) + H s k c + lastIdle s k (opp c) ≤
      3*(k:ℤ) + H s k (opp c) + 9 := by
  have ne : b ≠ opp c ∧ opp a ≠ opp c := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have sb : sides b a (opp c) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have sd : sides (opp a) (opp b) (opp c) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have bill := charge128Q ne.1 ne.2 tri
  have ca := contact101 ab le_rfl (idle_bounds s k b).1
  have cd := contact101 ad le_rfl (idle_bounds s k (opp a)).1
  have sa := adjSum71O s k sb
  have se := adjSum71O s k sd
  have sum := side_high s k side
  unfold debt85O at ca cd
  unfold surplusH at ca cd bill
  omega

/- Once G has restarted, a B,G,D triple before the first A,B,G triple
requires a large sum of date and surplus at the crossing. -/
set_option maxHeartbeats 1800000 in
theorem prior128Q (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (short : high s k - span s k a < 2*(k:ℤ)) (vr : v < r) (rk : r ≤ k)
    (many : ∀ j < k, 3 ≤ (moves s j).card)
    (rb : ∀ j, v ≤ j → j < k → active s j b)
    (run : ∀ j, r ≤ j → j < k → active s j (opp c))
    (kick : ∃ m, r=m+1 ∧ ¬active s m (opp c))
    (prior : ∀ j, v ≤ j → j < k → active s j a → active s j (opp c) →
       ¬∀ i, active s j i → i=a ∨ i=b ∨ i=opp c)
    (ab : active s k b) (ad : active s k (opp a))
    (tri : ∀ i, active s k i → i=opp c ∨ i=b ∨ i=opp a) :
    debt85O s v b + debt85O s v (opp a) ≤ (v:ℤ) + surplusH s v + 1 := by
  have sb : sides b a (opp c) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have sd : sides (opp a) (opp b) (opp c) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have meet := meet128Q p.1 ab ad tri
  have w := wait82O p.1 (vr.le.trans rk) many rb prior
  have hb := height_run (vr.le.trans rk) rb
  have hg := height_run rk run
  have mg := height_mono s (opp c) vr.le
  have mc := height_mono s c (vr.le.trans rk)
  have sa := adjSum71O s v sb
  have se := adjSum71O s v sd
  have sv := side_high s v p.1
  have sk := side_high s k p.1
  have idle := idleTrack71O kick rk
  unfold debt85O
  unfold span at eq short
  unfold surplusH at w ⊢
  omega

#print axioms prior128Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Window138Q.lean

```lean
import Meet128Q
import Charge85O
import TwoDates101

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v r k z t : ℕ} {a b c d i j : D}


set_option maxHeartbeats 2700000 in
theorem shift138Q (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (rest : ∀ k, v < k → k ≤ z → high s k - span s k a < 2*(k:ℤ))
    (vr : v < r) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < z, 3 ≤ (moves s k).card)
    (rb : ∀ k, v ≤ k → k < z → active s k b)
    (rg : ∀ k, r ≤ k → k < z → active s k (opp c))
    (prior : ∀ j, v ≤ j → j < z → active s j a → active s j (opp c) →
       ¬∀ i, active s j i → i=a ∨ i=b ∨ i=opp c)
    (vz : v < z)
    (miss : 45 ≤ (z:ℤ)-v-(H s z a-H s v a)) :
    debt85O s v b + debt85O s v (opp a) ≤ (v:ℤ) + surplusH s v + 1 ∨
    23 ≤ (r:ℤ)-v := by
  by_cases big : debt85O s v b + debt85O s v (opp a) ≤ (v:ℤ) + surplusH s v + 1
  · exact .inl big
  right
  have mono := height_mono s a vz.le
  rcases le_or_gt z r with small|rz
  · omega
  have step (k : ℕ) (rk : r ≤ k) (kz : k < z) :
      active s k a ∨ active s k c ∨ active s k (opp b) := by
    by_contra! bad
    have cover (i : D) (on : active s k i) : i=opp c ∨ i=b ∨ i=opp a := by
      have all : i=a ∨ i=opp a ∨ i=b ∨ i=opp b ∨ i=c ∨ i=opp c := by
        rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
      rcases all with h|h|h|h|h|h <;> subst i <;> tauto
    have ad : active s k (opp a) := by
      by_contra off
      have sub : moves s k ⊆ {opp c,b} := by
        intro i h
        have act := (mem_filter.mp h).2
        rcases cover i act with e|e|e
        · simp [e]
        · simp [e]
        exact (off (e ▸ act)).elim
      have sm := card_le_card sub
      have lim : ({opp c,b} : Finset D).card ≤ 2 := by
        by_cases g : opp c=b <;> simp [g]
      have := many k kz
      omega
    exact big (prior128Q p eq (rest _ (by omega) kz.le) vr rk
      (fun j h => many _ (h.trans kz)) (fun j l h => rb _ l (h.trans kz))
      (fun j l h => rg _ l (h.trans kz)) kick (fun j l h => prior _ l (h.trans kz))
      (rb _ (by omega) kz) ad cover)
  have sum (k : ℕ) (rk : r ≤ k) (kz : k ≤ z) :
      (k:ℤ)-r ≤ H s k a-H s v a + (H s k c-H s v c) + (H s k (opp b)-H s v (opp b)) := by
    induction k,rk using Nat.le_induction with
    | base =>
      have a0 := height_mono s a vr.le
      have c0 := height_mono s c vr.le
      have e0 := height_mono s (opp b) vr.le
      omega
    | succ k rk ih =>
      have prev := ih (by omega)
      have on := step k rk (by omega)
      have ma := height_mono s a (show k ≤ k+1 by omega)
      have mc := height_mono s c (show k ≤ k+1 by omega)
      have me := height_mono s (opp b) (show k ≤ k+1 by omega)
      unfold active at on
      omega
  have total := sum _ rz.le le_rfl
  have short := rest _ vz le_rfl
  have hb := height_run vz.le rb
  have hg := height_run rz.le rg
  have mg := height_mono s (opp c) vr.le
  have sv := side_high s v p.1
  have sz := side_high s z p.1
  unfold span at eq short
  omega

/- The younger direction of an adjacent pair was idle at the split.
The first matching triple exists and the older neighbour has already
missed at least the fee there. -/
set_option maxHeartbeats 2800000 in
theorem trace138Q (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (rest : ∀ k, v < k → k ≤ n → high s k - span s k a < 2*(k:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c))
    (fee : 45 ≤ fee93 s v b) :
    ∃ z, v < z ∧ z < n ∧ active s z a ∧ active s z (opp c) ∧
      (∀ i, active s z i → i=a ∨ i=b ∨ i=opp c) ∧
      v < lastIdle s z a ∧
      fee93 s v b ≤ (z:ℤ) - v - (H s z a - H s v a) ∧
      gap93 s v a b c - bonus a ≤ surplusH s z - surplusH s v ∧
      r + gap93 s v a b c + fee93 s v b + (surplusH s n - surplusH s v) ≤ (n:ℤ) ∧
      (debt85O s v b + debt85O s v (opp a) ≤ (v:ℤ) + surplusH s v + 1 ∨ 23 ≤ (r:ℤ)-v) := by
  classical
  have sv := side_high s v p.1
  have cap := earlyCap71O s v p.1
  have due := catch70O p eq vr rn (by obtain ⟨k,h,e⟩ := kick; exact ⟨k,h.symm,e⟩)
    ab ag two rb rg
  have vn := vr.trans_le rn
  let ok := fun z => v ≤ z ∧ z < n ∧ active s z a ∧ active s z (opp c) ∧
    ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c
  have ex : ∃ z, ok z := by
    by_contra bad
    have w := wait82O p.1 vn.le many rb (fun k l h aa gg tri => bad ⟨k,l,h,aa,gg,tri⟩)
    have g := height_run rn rg
    have mg := height_mono s (opp c) vr.le
    unfold span at eq
    unfold fee93 surplusH at fee
    unfold surplusH at w due
    omega
  let z := Nat.find ex
  obtain ⟨vz,zn,aa,gg,tri⟩ := (show ok z from Nat.find_spec ex)
  have lt : v < z := vz.lt_of_ne (by
    intro e
    exact (pat_quiet p).2.1 (e.symm ▸ gg))
  have short := rest z lt zn.le
  obtain ⟨rear,bill,charge⟩ := misses93 p eq lt short
    (fun k h => many _ (h.trans zn)) (fun k l h => rb _ l (h.trans zn))
    (fun k l h u w e => Nat.find_min ex h ⟨l,h.trans zn,u,w,e⟩)
    aa (rb _ vz zn) gg tri
  have hold : v < lastIdle s z (opp c) := by
    by_contra! bad
    exact (pat_quiet p).2.1 ((idle_bounds s z (opp c)).2.2 _ bad lt)
  have he := height_mono s (opp b) vz
  have hg := height_mono s (opp c) hold.le
  have cost := charge (by omega)
  have a := rate_from s a zn.le
  unfold deficit93 baseH at bill
  unfold baseH at cost
  refine ⟨z,lt,zn,aa,gg,tri,cost.1,by omega,by omega,?_,?_⟩
  · unfold gap93; omega
  exact shift138Q p eq (fun k l h => rest _ l (h.trans zn.le)) vr kick
    (fun k h => many _ (h.trans zn)) (fun k l h => rb _ l (h.trans zn))
    (fun k l h => rg _ l (h.trans zn))
    (fun k l h u w e => Nat.find_min ex h ⟨l,h.trans zn,u,w,e⟩) lt (by omega)

#print axioms trace138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v z : ℕ} {a b c d i x y : D}

theorem raw138Q (ix : x ≠ i) (iy : y ≠ i)
    (tri : ∀ d, active s z d → d=i ∨ d=x ∨ d=y)
    :
    surplusH s z + lastIdle s z i + 1 ≤ 2*((front s z {x,y}).card:ℤ) := by
  obtain ⟨a,o,r⟩ : ∃ a : D, a ≠ i ∧ opp a ≠ i := by fin_cases i <;> decide
  have k := paid_need (c:=a) s z {i} {x,y} (by simp [o]) (by simp [r])
    (by simp [ix,iy]) (fun d h => by rcases tri d h with e|e|e <;> simp [e])
  rw [sum_singleton,mass,sum_singleton] at k
  have p := need_pair s z ix
  have f := bonus_upper s z x
  have bill := lower_bill s z i
  have base := idle_run s z i
  unfold surplusH
  omega

theorem budget138Q (h : sides a b c) (on : active s z a) :
    2*((front s z {a}).card:ℤ) + H s z a ≤ H s (z+1) b + H s (z+1) c + 3 := by
  have f := fresh_capacity on
  have l : 2*M s (z+1) b - bonus b ≤ H s (z+1) b := short_step _ _ _
  have r : 2*M s (z+1) c - bonus c ≤ H s (z+1) c := short_step _ _ _
  have e := bonus_upper s z a
  have z0 : 0 ≤ bonus a := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,_⟩ := sign_pattern h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

set_option maxHeartbeats 1800000 in
theorem nonadj138Q (p : pattern s v a b c) (vz : v < z)
    (bx : active s z b) (dx : active s z (opp a))
    (hb : lastIdle s z b ≤ v) (hd : lastIdle s z (opp a) ≤ v)
    (bi : b ≠ i) (di : opp a ≠ i)
    (tri : ∀ d, active s z d → d=i ∨ d=b ∨ d=opp a)
    (vi : v < lastIdle s z i) :
    debt85O s v b + debt85O s v (opp a) + 1 ≤ v + surplusH s v := by
  have h := p.1
  have sb : sides b a (opp c) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have sd : sides (opp a) (opp b) (opp c) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have bill := charge128Q bi di tri
  have x := budget138Q sb bx
  have y := budget138Q sd dx
  have sun : (¬active s z a ∧ ¬active s z (opp b)) ∨ ¬active s z (opp c) := by
    by_cases on : active s z (opp c)
    · left
      have gg := tri _ on
      constructor <;> intro hit <;> have hv := tri _ hit <;>
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;>
          revert gg hv <;> decide
    exact .inr on
  have ra := height_change s z a
  have re := height_change s z (opp b)
  have g0 := height_change s z (opp c)
  have off := (pat_quiet p).2.1
  unfold active at off
  have rg := rate_from s (opp c) (show v+1 ≤ z by omega)
  have mc := height_mono s c vz.le
  have sv := side_high s v h
  have sz := side_high s z h
  have sa := adjSum71O s v sb
  have se := adjSum71O s v sd
  have rb := uninterrupted hb vz.le
  have rd := uninterrupted hd vz.le
  unfold active at sun
  unfold debt85O
  unfold surplusH at bill ⊢
  omega

theorem adj138Q (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (vz : v < z) (ai : a ≠ i) (bi : b ≠ i)
    (tri : ∀ d, active s z d → d=i ∨ d=a ∨ d=b)
    (grow : surplusH s v + z ≤ surplusH s z + lastIdle s z i)
    (fee : 53 ≤ surplusH s v + H s v (opp b) - ((v:ℤ) - H s v b)) :
    (v:ℤ) + 49 ≤ z := by
  have h := p.1
  have u := (pat_quiet p).1
  have w := (pat_quiet p).2.1
  unfold active at u w
  have bill := raw138Q ai bi tri
  have proj := proj_card s z h
  have lc : 2*M s (z+1) c - bonus c ≤ H s (z+1) c := short_step _ _ _
  have lg : 2*M s (z+1) (opp c) - bonus (opp c) ≤ H s (z+1) (opp c) := short_step _ _ _
  have rc := rate_from s c (show v+1 ≤ z+1 by omega)
  have rg := rate_from s (opp c) (show v+1 ≤ z+1 by omega)
  have sv := side_high s v h
  obtain ⟨_,bc,_,_,bg,_⟩ := sign_pattern h
  unfold span at eq
  unfold surplusH at fee bill grow
  omega

#print axioms nonadj138Q
#print axioms adj138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 2700000 in
theorem cut138Q (pat : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (big : 55 ≤ surplusH s v)
    (width : 108 ≤ 2*surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (back : 146 ≤ 2*surplusH s v + v - H s v a + H s v c - ((v:ℤ)-H s v b) - 3)
    (bill : 84 ≤ surplusH s v + H s v (opp b) + H s v c + v - H s v a -
        2*((v:ℤ)-H s v b) - 3) (x : D) :
    (active s v x → 84 ≤ debt85O s v x) ∧
    (x=a ∨ x=opp a → 146 ≤ debt85O s v x) := by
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

#print axioms cut138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 3000000 in
theorem wait138Q (ax : a=d ∨ a=opp d) (side : sides i j d) (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 0 ≤ surplusH s v)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 415 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (cut : ∀ x, (active s v x → 84 ≤ debt85O s v x) ∧
      (x=a ∨ x=opp a → 146 ≤ debt85O s v x)) :
    84 ≤ (lastIdle s n j:ℤ) - v + surplusH s n - surplusH s v := by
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

#print axioms wait138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {x y j : D} {z : ℕ}
open Align
set_option maxHeartbeats 2200000 in
theorem alone138Q (p : pattern s v a b c) (qv : 55 ≤ surplusH s v) (vz : v < z)
    (f : ¬(i=a ∨ i=opp a))
    (vi : v < lastIdle s z i) (zi : active s z i)
    (zx : active s z x) (zy : active s z y)
    (xi : x ≠ i) (yi : y ≠ i) (xy : x ≠ y)
    (tri : ∀ d, active s z d → d=i ∨ d=x ∨ d=y)
    (grow : surplusH s v + z ≤ surplusH s z + lastIdle s z i)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 415 ≤ 2*(v:ℤ) + 2*surplusH s v + 3)
    (width : 53 ≤ surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (cut : ∀ d, (active s v d → 84 ≤ debt85O s v d) ∧
      (d=a ∨ d=opp a → 146 ≤ debt85O s v d)) :
    461 ≤ (v:ℤ) + surplusH s v + max ((z:ℤ) + surplusH s v) ((v:ℤ) + surplusH s z) ∨ 49 ≤ (z:ℤ)-v := by
  have old (d) (l : lastIdle s z d ≤ v) := (idle_bounds s z d).2.2 v l vz
  have test (d e : D) (di : d ≠ i) (ei : e ≠ i) (ed : e ≠ d)
      (ze : active s z e) (hit : lastIdle s z e ≤ v ∨ e=a ∨ e=opp a) (young : v < lastIdle s z d)
      (all : ∀ k, active s z k → k=d ∨ k=i ∨ k=e) : 49 ≤ (z:ℤ)-v := by
    have h := charge85O di ed ei ze all grow
    have f := height_mono s e vz.le
    have l := rate_from s (left e) vz.le
    have r := rate_from s (right e) vz.le
    rcases hit with kept|axis
    · have lower := (cut e).1 (old _ kept)
      have inc := uninterrupted kept vz.le
      omega
    have lower := (cut e).2 axis
    omega
  have p1 (vy : v < lastIdle s z y) (hit : lastIdle s z x ≤ v ∨ x=a ∨ x=opp a) : 49 ≤ (z:ℤ)-v :=
    test _ _ yi xi xy zx hit vy (fun k a => by rcases tri k a with h|h|h <;> simp [h])
  have p2 (vx : v < lastIdle s z x) (hit : lastIdle s z y ≤ v ∨ y=a ∨ y=opp a) : 49 ≤ (z:ℤ)-v :=
    test _ _ xi yi xy.symm zy hit vx (fun k a => by rcases tri k a with h|h|h <;> simp [h])
  rcases le_or_gt (lastIdle s z x) v with hx|hx
  · rcases le_or_gt (lastIdle s z y) v with hy|hy
    · have hitX := p.2.2.2.2 x (old x hx)
      have hitY := p.2.2.2.2 y (old y hy)
      have lo := contactPair101 xi yi tri le_rfl grow
      have cl := contact101 zx vz.le hx
      have cr := contact101 zy vz.le hy
      have hd := (cut (opp a)).2 (Or.inr rfl)
      have ha := (cut a).2 (Or.inl rfl)
      have hb := (cut b).1 p.2.2.1
      have rev : ∀ d, active s z d → d=i ∨ d=y ∨ d=x := by
        intro d on
        rcases tri d on with h|h|h <;> simp [h]
      rcases hitX with h|h|h <;> rcases hitY with g|g|g <;> subst x <;> subst y
      · contradiction
      · exact .inr (by have := adj138Q p eq vz xi yi tri grow width;omega)
      · omega
      · exact .inr (by have := adj138Q p eq vz yi xi rev grow width;omega)
      · contradiction
      · have := nonadj138Q p vz zx zy hx hy xi yi tri vi
        omega
      · omega
      · have := nonadj138Q p vz zy zx hy hx yi xi rev vi
        omega
      contradiction
    exact Or.inr (p1 hy (.inl hx))
  right
  rcases le_or_gt (lastIdle s z y) v with hy|hy
  · exact p2 hx (.inl hy)
  by_cases h : x=a ∨ x=opp a
  · exact p1 hy (.inr h)
  by_cases g : y=a ∨ y=opp a
  · exact p2 hx (.inr g)
  have off (d) (hit : d=a ∨ d=opp a) : d ∉ ({i,x,y} : Finset D) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl) <;> contradiction
  have all := allThree85O xi.symm yi xy.symm tri
    (off a (.inl rfl)) (off _ (.inr rfl))
  have u := (idle_bounds s z i).1
  unfold surplusH at *
  omega

set_option maxHeartbeats 2200000 in
theorem twoDates138Q (p : pattern s v a b c) (ax : a=d ∨ a=opp d) (side : sides i j d)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 55 ≤ surplusH s v)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 415 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (width : 53 ≤ surplusH s v + H s v (opp b) - ((v:ℤ)-H s v b))
    (cut : ∀ x, (active s v x → 84 ≤ debt85O s v x) ∧
      (x=a ∨ x=opp a → 146 ≤ debt85O s v x)) : 546 ≤ excess39 s n := by
  classical
  have delay := wait138Q ax side ne ai aj two old late many (by omega) eq total cut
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
  have outside : ¬(i=a ∨ i=opp a) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ax with h|h <;>
      rw [h] <;> fin_cases i <;> decide
  have bill := alone138Q p q (late.trans_le uz) outside (late.trans_le vi) zi zx zy xi yi xy tri
    (by omega) eq total width cut
  unfold surplusH at *
  unfold excess39
  unfold u at grow uz
  omega

#print axioms twoDates138Q


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Width125O.lean

```lean
import Safe124O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem width125O (tr : Transfer98S s k v r w t d a e a e) :
    2*(k:ℤ) + 1 + 2*bonus d - H s k a - 2*H s k (opp d) + H s k (opp e) +
      tick94 v a + tick94 w a ≤ (w:ℤ)-v := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have wt := tr.before
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have old := g.old
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have fee := (pressure105O old big kv tr.old.held miss
    (tr.three _ kv.le vw).2.1 (tr.three _ kv.le vw).2.2).2
  have cost := finish116Q s d vw.le (fun j l u => (tr.three _ (kv.le.trans l) u).1)
    (oriented113Q tr).1
  have slack := slackPos105O old big
  have spare := sparePos94 s w
  have paid0 : 0 ≤ paid s k (opp d) := nonneg _ _ _
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern old.shape
  unfold tick94 at fee ⊢
  rw [ba] at fee ⊢
  rcases alt with b|b <;> rw [b] at fee cost ⊢ <;> omega

theorem parity125O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    H s k (opp e) + min (H s k d) (H s k (opp a)) +
      ((w:ℤ)-v) + 2*((v:ℤ)-k) + 6 + 2*bonus d - tick94 v a - tick94 w a ≤
      2*(M s (w+1) (opp e) + pair122O s t d a) := by
  have h := f.hint
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have on := (oriented113Q tr).2.1
  have run := height_run (s:=s) (d:=opp e) (kv.trans vw).le
    (fun j l r => (tr.three _ l r).2.2)
  have cap := bonus_upper s (w+1) (opp e)
  have x := bonus_upper s (lastIdle s t a) d
  have y := bonus_upper s (lastIdle s t (opp d)) (opp a)
  have q := support122O p tr f
  obtain ⟨ba,_,_,bd,bb,_⟩ := sign_pattern h
  have old := tr.old.gate.old
  have x0 := move_parity old.middle
  have y0 := move_parity old.outerL
  have z0 := move_parity on
  unfold active at on
  unfold tick94
  rw [ba]
  unfold pair122O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Twice125O.lean

```lean
import Width125O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem twice125O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    2*((v:ℤ)-k) + 2*(high s k-4*(k:ℤ)) + 4*score94 s k d a e +
      2*(credit s t univ-3) + 2*bonus d + 12 ≤
      2*(M s (w+1) (opp e) + pair122O s t d a) := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vr := tr.old.gap
  have rw := tr.order
  have wt := tr.before
  have cost := spanAdvance105O g kv (by omega) tr.old.held
    (tr.old.quiet _ le_rfl (by omega)) (tr.three _ kv.le (by omega)).2.1
  have rim := (rim118O tr).1
  have dcap := height_rate s k d
  have dalt := height_rate s k (opp a)
  have single := height_rate s k (opp d)
  have width := width125O tr
  have par := parity125O p tr f
  unfold span at cost
  unfold score94
  rw [side_high s k f.hint]
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Returned125O.lean

```lean
import Twice125O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

theorem returned125O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e)
    (miss : gap118O s k y (opp e) ≠ 0) :
    bid123O s k v t z d a e ≤ (wings122O s Y d a - wings122O s y d a) := by
  have base := score124O f.hint f.start
  have cap := cover122O p f u
  have pay := twice125O p tr f
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have wt := tr.before
  have ty := u.ty
  have late : w+1 ≤ lastIdle s y (opp e) := by
    by_contra! early
    have first := height_run (s:=s) (d:=opp e) (kv.trans vw).le
      (fun j l r => (tr.three _ l r).2.2)
    have last := uninterrupted (show lastIdle s y (opp e) ≤ w by omega)
      (show w ≤ y by omega)
    unfold gap118O at miss
    omega
  have value : M s (w+1) (opp e) ≤ M s (lastIdle s y (opp e)) (opp e) := peak_mono _ _ late
  rw [(idle_bounds s y (opp e)).2.1] at value
  unfold bid123O
  unfold used118O
  omega



theorem ongoing125O (p : Threshold106 s z i) (_tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e)
    (gap : gap118O s k y (opp e) = 0) :
    ((v:ℤ)-k+7 ≤ mark119O s k t d a e →
      bid123O s k v t z d a e ≤ 2*(M s Y d - M s y d)) ∧
    ((v:ℤ)-k+7 ≤ mark119O s k t (opp a) (opp d) e →
      bid123O s k v t z d a e ≤ 2*(M s Y (opp a) - M s y (opp a))) := by
  have x := charge122O p f u k
  have ybill := charge122O p (shift118O f) (shiftVisit119O f u) k
  have swap : used118O s k t (opp a) (opp d) e = used118O s k t d a e := by
    unfold used118O score94
    rw [(opp_facts a).2,(sign_pattern f.hint).2.2.2.1]
    omega
  have q : toll110 s z (opp a) (opp d) = toll110 s z d a := by
    obtain ⟨ba,_,bg,_,_,_⟩ := sign_pattern f.hint
    unfold toll110
    rw [(opp_facts d).2,ba,bg]
    omega
  rw [swap,q] at ybill
  unfold mark119O bid123O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Ledger126O.lean

```lean
import Returned125O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

def early126O (s : Strategy) (k v t Y : ℕ) (d a e : D) (x : ℤ) : Prop :=
  ((v:ℤ)-k+7 ≤ mark119O s k t d a e → x ≤ 2*(M s Y d-M s t d)) ∧
  ((v:ℤ)-k+7 ≤ mark119O s k t (opp a) (opp d) e → x ≤ 2*(M s Y (opp a)-M s t (opp a)))

def all126O (s : Strategy) (t Y : ℕ) (d a : D) (x : ℤ) : Prop :=
  2*x ≤ 2*(surplusH s Y-surplusH s t) +
    2*wings122O s Y d a - H s Y d - H s Y (opp a) + 3 - 2*bonus d

theorem early126O_all (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (lo : t ≤ Y) (hi : Y ≤ z)
    (q : early126O s k v t Y d a e x) : all126O s t Y d a x := by
  have live := fork119O p tr f
  have bank := bank93 s t
  have u := pay119O f le_rfl lo hi
  have v := pay119O (shift118O f) le_rfl lo hi
  have la := bonus_upper s t d
  have lb := bonus_upper s t (opp a)
  have ma := bonus_upper s Y d
  have mb := bonus_upper s Y (opp a)
  have ua : 2*M s Y d - bonus d ≤ H s Y d := short_step s Y d
  have ub : 2*M s Y (opp a) - bonus (opp a) ≤ H s Y (opp a) := short_step s Y (opp a)
  have pair := (sign_pattern f.hint).2.2.2.1
  unfold early126O at q
  unfold all126O wings122O
  omega

theorem carry126O (f : Hold110 s t z d a e) (ty : t ≤ y) (lo : y ≤ Y) (hi : Y ≤ z)
    (old : all126O s t y d a x) {u : ℤ} (move : u ≤ wings122O s Y d a - wings122O s y d a) :
    all126O s t Y d a (x+u) := by
  have dr := pay119O f ty lo hi
  have ar := pay119O (shift118O f) ty lo hi
  unfold all126O at old ⊢
  omega

theorem step126O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e)
    (old : all126O s t y d a x ∧
      (gap118O s k y (opp e) = 0 → early126O s k v t y d a e x)) :
    all126O s t Y d a (x + bid123O s k v t z d a e) ∧
    (gap118O s k Y (opp e) = 0 → early126O s k v t Y d a e (x + bid123O s k v t z d a e)) := by
  by_cases gap : gap118O s k y (opp e) = 0
  · have cost := ongoing125O p tr f u gap
    have prior := old.2 gap
    have nextCharge : early126O s k v t Y d a e (x + bid123O s k v t z d a e) := by
      unfold early126O at prior ⊢
      omega
    exact ⟨early126O_all p tr f (u.ty.trans u.lo) u.hi nextCharge,fun _ => nextCharge⟩
  refine ⟨carry126O f u.ty u.lo u.hi old.1 (returned125O p tr f u gap),?_⟩
  intro eq
  have kt := tr.old.gate.gap
  have r1 := rate_from s (opp e) (show k ≤ y by have := u.ty; omega)
  have r2 := rate_from s (opp e) u.lo
  unfold gap118O at gap eq
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series126O.lean

```lean
import Ledger126O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y m : ℕ} {i : D}

theorem series126O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e)
    (lo : t ≤ Y) (hi : Y ≤ z) (last : (moves s Y).card = 3)
    (gap : (m:ℤ) * pitch119O s t d a e = idle119O s t Y) :
    all126O s t Y d a ((m:ℤ) * bid123O s k v t z d a e) ∧
      (gap118O s k Y (opp e) = 0 → early126O s k v t Y d a e ((m:ℤ) * bid123O s k v t z d a e)) := by
  induction m generalizing Y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    have base : early126O s k v t Y d a e 0 := by
      have m1 : M s t d ≤ M s Y d := peak_mono _ _ lo
      have m2 : M s t (opp a) ≤ M s Y (opp a) := peak_mono _ _ lo
      unfold early126O
      omega
    exact ⟨early126O_all p tr f lo hi base,fun _ => base⟩
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at gap ⊢
    have pos := pitchPos119O p f
    have nonneg : 0 ≤ (m:ℤ) * pitch119O s t d a e :=
      mul_nonneg (by omega) (by omega)
    obtain ⟨j,tj,jy,first,eq⟩ := slot119O f lo hi last nonneg (by omega)
    have old := ih tj (jy.trans hi) first eq.symm
    exact step126O p tr f (y:=j) (Y:=Y) ⟨tj,jy,hi,first,last,by
      unfold idle119O at eq gap ⊢
      omega⟩ old

theorem sum126O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e)
    (gap : (m:ℤ) * pitch119O s t d a e ≤ idle119O s t z) :
    all126O s t z d a ((m:ℤ) * bid123O s k v t z d a e) := by
  have pos := pitchPos119O p f
  have h := mul_nonneg (show 0 ≤ (m:ℤ) by omega) (show 0 ≤ pitch119O s t d a e by omega)
  obtain ⟨y,ty,yz,last,eq⟩ := slot119O f f.order le_rfl p.triple h gap
  have prior := series126O p tr f ty yz last eq.symm
  have mono := wingsMono123O s d a yz
  have endBill := carry126O f ty yz le_rfl prior.1 (u:=0) (by omega)
  rwa [add_zero] at endBill


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Phase126O.lean

```lean
import Series126O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {i : D}

theorem clean126O (h : sides d a e) (bill : all126O s t z d a x) :
    x ≤ surplusH s z - surplusH s t + toll110 s z d a := by
  obtain ⟨ba,_,_,bd,_,alt⟩ := sign_pattern h
  unfold all126O wings122O at bill
  unfold toll110 edgeTax93 arcLimit93
  rw [ba,bd]
  rcases alt with b|b <;> rw [b] at bill ⊢ <;> omega

/-- The stronger middle payment removes the factor two. -/
theorem phase126O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (pos : 1 ≤ m)
    (slots : (m:ℤ) * (score94 s t d a e + 1 - 2*(credit s t univ-3)) ≤
      lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1) :
    (m:ℤ)*((v:ℤ)-k + 2*used118O s k t d a e + (H s z e-H s t e) +
      2*(credit s t univ-3) + (high s k-4*(k:ℤ))) + toll110 s z d a ≤
        surplusH s z - surplusH s t := by
  have time := clock107 p f.order
  have bill := sum126O p tr f (m:=m) (by unfold pitch119O idle119O; omega)
  have cost := clean126O f.hint bill
  have tax := toll122O s z d a
  have bound := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (m:ℤ) by omega)
    (show 0 ≤ 2*toll110 s z d a by omega)
  rw [one_mul] at bound
  have eq : bid123O s k v t z d a e = unit123O s k v t z d a e + 2*toll110 s z d a := by
    unfold bid123O unit123O
    omega
  rw [eq,mul_add] at cost
  unfold unit123O at cost
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Heavy127O.lean

```lean
import Phase126O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem heavy127O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k) :
    2*score94 s k d a e ≤ lag107 s k d := by
  have cost := forkHeight94 h
  have cap := faceWidth94 s k h.shape
  have x := h.leftOff
  have y := h.rightOff
  have m := move_parity h.middle
  have n := move_parity h.single
  have bank := bank93 s k
  have spare := sparePos94 s k
  have lt := tax93 s k a
  have rt := tax93 s k e
  unfold active at x y
  unfold net94 score94 at cost
  unfold score94 lag107 span
  rcases (sign_pattern h.shape).2.2.2.2.2 with b|b <;>
    rw [b] at cost cap ⊢ <;> omega

theorem prior127O (g : Gate94 s k t d a e) (kw : k < w) (wt : w < t) :
    score94 s w d a e ≤ score94 s k d a e + 1 := by
  have kw' : k+1 ≤ w := kw
  clear kw
  induction w,kw' using Nat.le_induction with
  | base =>
    have live := g.old.single
    have ma := height_mono s a (show k ≤ k+1 by omega)
    have me := height_mono s e (show k ≤ k+1 by omega)
    unfold active at live
    unfold score94
    omega
  | succ j kj ih =>
    have low := ih (by omega)
    exact (g.slope j kj wt).trans low

theorem high127O (tr : Transfer98S s k v r w t d a e a e) :
    (v:ℤ)-k + (high s k - 4*(k:ℤ)) + 1 + 2*(credit s t univ-3) ≤ high s t - 4*(t:ℤ) := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have wt := tr.before
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have load := loadD101S g.old kv vw tr.old.held tr.three
    (tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)) big g.atK tr.onWing (oriented113Q tr).1
  have time := prior127O g (kv.trans vw) wt
  have x := height_run (s:=s) (d:=opp a) kv.le
    (fun j l r => (tr.old.held _ l r).2.2.1)
  have dr := height_run (s:=s) (d:=d) (kv.trans vw).le
    (fun j l r => (tr.three _ l r).1)
  have br := height_run (s:=s) (d:=opp e) (kv.trans vw).le
    (fun j l r => (tr.three _ l r).2.2)
  have h := over_span (s:=s) wt.le 4 (fun j _ u => g.prior j u)
  have loss := positiveLoss96 s k w
  unfold tick94 at load
  unfold score94 at time
  rw [side_high s w g.old.shape] at h
  rw [side_high s k g.old.shape]
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Delay127O.lean

```lean
import Heavy127O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem pair127O (tr : Transfer98S s k v r w t d a e a e) :
    lag107 s k d + 2 ≤ lag107 s t d := by
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have off := (oriented113Q tr).1
  have gap := (transferClock99S tr off).2
  have bank := bank93 s t
  unfold tick94 at gap
  have run := height_run (s:=s) (d:=d) (kv.trans vw).le
    (fun j l u => (tr.three _ l u).1)
  have pos := move_parity tr.old.gate.old.middle
  have cap := height_change s (w+1) d
  have same : H s w d ≤ H s (w+1) d := height_mono s _ (Nat.le_succ _)
  have late : ¬active s (w+1) d := by
    intro on
    have parity := move_parity on
    unfold active at off
    omega
  have left := rate_from s d (show w+1+1 ≤ t by omega)
  have right := rate_from s (opp d) (show k ≤ t by omega)
  unfold active at off late
  unfold lag107 span
  omega

theorem across127O (tr : Transfer98S s k v r w t d a e a e) :
    (v:ℤ)-k + (high s k-4*(k:ℤ)) + 2*score94 s k d a e + 3 ≤
    min (extra s t a) (extra s t (opp d)) := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have wt := tr.before
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have fee := high127O tr
  have bank := bank93 s t
  have prior := heavy127O g.old big
  have pair := pair127O tr
  have right : (v:ℤ)-k + (high s k-4*(k:ℤ)) + 2*score94 s k d a e + 3 ≤
      extra s t (opp d) := by
    unfold extra
    rw [(opp_facts d).2]
    unfold lag107 span at prior pair
    omega
  apply le_min _ right
  have dr := height_run (s:=s) (d:=d) (kv.trans vw).le
    (fun j l r => (tr.three _ l r).1)
  have gr := height_run (s:=s) (d:=opp d) (kv.trans vw).le
    (fun j l r => (tr.three _ l r).2.1)
  have br := height_run (s:=s) (d:=opp e) (kv.trans vw).le
    (fun j l r => (tr.three _ l r).2.2)
  have er := height_mono s e (kv.trans vw).le
  have h := over_span (s:=s) wt.le 4 (fun j _ u => g.prior j u)
  have a1 := rate_from s a wt.le
  have a2 := rate_from s (opp a) wt.le
  have width := (compression118Q tr).1
  have rim := (rim118O tr).1
  unfold span tick94 at width
  unfold extra score94
  rw [side_high s k g.old.shape]
  rw [side_high s w g.old.shape] at h
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Safe127O.lean

```lean
import Delay127O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

/-- Uniform cost for an aligned first triple. Neither endpoint nor the
middle direction is assumed to stay active beyond that triple. -/
theorem safe127O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (tz : t ≤ z) (start : moves s t = {a,opp e,opp d}) :
    (v:ℤ)-k + 2*used118O s k t d a e +
      2*(credit s t univ-3) + (high s k-4*(k:ℤ)) ≤
        surplusH s z - surplusH s t := by
  have g := tr.old.gate
  have h := g.old.shape
  have kt := g.gap
  have side : sides (opp e) a (opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  by_cases budget : surplusH s z - surplusH s t + 1 <
      min (extra s t a) (extra s t (opp d)) + 2*(rearTotal94O s t:ℤ)
  · have keep := shield118S side start g.prior (by omega) p.clean p.triple budget
    have hold : Hold110 s t z d a e := ⟨g.prior,tz,h,start,keep,p.clean⟩
    have sm : (moves s t).card = 3 := by
      rw [start]
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
    have big := firstThree101S g.prior (by omega)
    have lag := scoreLag115O s t h i
    have bank := bank93 s t
    have tax := toll122O s z d a
    have charge := phase126O p tr hold (m:=1) le_rfl
      (by rw [Nat.cast_one,one_mul]; omega)
    rw [Nat.cast_one,one_mul] at charge
    have mono := height_mono s e tz
    omega
  have cost := score124O h start
  have pay := across127O tr
  have bank := bank93 s t
  have prior := fourHigh93 (s:=s) (n:=k) (fun j u => g.prior _ (by omega)) g.pos
  unfold used118O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Minimum128O.lean

```lean
import Pool117O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

/-- Some later triple has positive endpoint toll. Its score cannot
exceed the opening score, and credit is monotone. -/
theorem minimum128O (p : Threshold106 s z i) (f : Hold110 s t z d a e) :
    2 + 2*(credit s t univ-3) ≤ score94 s t d a e := by
  obtain ⟨y,ty,yz,eq,fee⟩ := tariff115O p f
  have cap := massEnd100S f.hint (stable110 f ty.le yz eq)
  have x := height_run (s:=s) (d:=a) ty.le
    (fun j l r => (f.pair j l (r.le.trans yz)).1)
  have h := height_run (s:=s) (d:=opp d) ty.le
    (fun j l r => (f.pair j l (r.le.trans yz)).2)
  have top := bonus_upper s y e
  have be := (sign_pattern f.hint).2.1
  have spare := sparePos94 s y
  have rise := height_mono s e ty.le
  have more : credit s t univ ≤ credit s y univ := credit_mono s _ ty.le
  unfold score94
  unfold toll110 at fee
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Valve128O.lean

```lean
import End126
import Minimum128O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem count128O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) (low : surplusH s t ≤ 21) :
    False := by
  have g := tr.old.gate
  have kt := g.gap
  have kv := tr.old.start
  have side := g.old.shape
  have old := (thin125 p tr early f low).2.1
  have before : priorFour93 s k := fun n l => g.prior n (by omega)
  have big := fourHigh93 before g.pos
  have price := rim111Q g.old before
  have mass : 2*M s k e - bonus e ≤ H s k e := short_step _ _ _
  have be := (sign_pattern side).2.1
  have cap := score117O g f.start
  have score : score94 s t d a e ≤ 1 := by
    unfold lag107 span at old
    unfold score94 at cap ⊢
    omega
  have min := minimum128O p f
  have bank := bank93 s t
  omega

theorem valve128O (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (low : surplusH s t ≤ 21) :
    surplusH s t + 7 ≤ surplusH s z := by
  by_contra! cost
  obtain ⟨rfl,rfl,small⟩ := local124 tr (by omega)
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have start : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have side : sides (opp c) b (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have two := shield126 tr
  have qty := (floor119Q tr).2.2
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  exact (count128O p tr small ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩ low)




end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lag129O.lean

```lean
import Safe127O
import Valve128O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i : D}

theorem lags129O (tr : Transfer98S s k v r w t d a e b c) (i : D) :
    score94 s k d a e + 2 ≤ lag107 s t i ∧
    score94 s k d a e + 1 ≤ lag107 s k b := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap;have := tr.order;omega
  have wt := tr.before
  have prior : priorFour93 s k := fun j h => g.prior j (by omega)
  have h := (relabel115Q tr).1
  have left := rim111Q h prior
  have right := rim111Q (flipFork96 h) prior
  have ea : 2*M s k b - bonus b ≤ H s k b := short_step s k b
  have eb : 2*M s k c - bonus c ≤ H s k c := short_step s k c
  obtain ⟨ba,be,_,_,_,_⟩ := sign_pattern h.shape
  have same : score94 s k d a e = score94 s k d b c := by
    rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold score94 <;> omega
  have x := rate_from s b (show k+1 ≤ t by omega)
  have y := rate_from s c (show k+1 ≤ t by omega)
  have u := rate_from s (opp b) (show k ≤ t by omega)
  have v := rate_from s (opp c) (show k ≤ t by omega)
  have pa := h.leftOff
  have pe := h.rightOff
  have axis := (gap120 tr).2.1
  have older := lagMono107 s d (show k ≤ t by omega)
  have choose := widthChoice119Q h.shape s t i
  unfold active at pa pe
  rw [same]
  unfold score94
  unfold lag107 span at older axis ⊢
  unfold span at choose
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Floor129O.lean

```lean
import Lag129O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i : D}

theorem score129O (g : Gate94 s k t d a e) :
    score94 s t d a e ≤ score94 s k d a e + 1 := by
  rcases g.final with end1|end2
  · exact score117O g end1
  have gap := g.gap
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have side : sides a d (opp e) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have alt : moves s (n+1) = {a,d,opp (opp e)} := by rwa [(opp_facts e).2]
  obtain ⟨x,y⟩ := bothEnds102S side alt (fun j h sp => by
    have c := g.prior j h
    have l := sp.1
    omega)
  rw [(opp_facts e).2] at y
  have rest := height_mono s (opp d) (show n ≤ n+1 by omega)
  have prev := prior127O g (show k < n by omega) (by omega)
  unfold active at x y
  change score94 s (n+1) d a e ≤ _
  unfold score94 at prev ⊢
  omega

theorem floor129O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) :
    1 + 2*(credit s t univ-3) ≤ score94 s k d a e := by
  have g := tr.old.gate
  have kt := g.gap
  have base := g.atK
  have bank := bank93 s t
  have thick := thick120 tr
  have kv := tr.old.start
  unfold tick94 at thick
  have cap := score129O g
  have limits (x : D) : 5 ≤ extra s t x := by
    have h := (lags129O tr x).1
    unfold extra
    unfold lag107 span at h
    omega
  rcases g.final with early|center
  · have side : sides (opp e) a (opp d) := by
      rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have x := limits a
    have y := limits (opp d)
    have run := shield118S side early g.prior (by omega) p.clean p.triple (by omega)
    have hold : Hold110 s t z d a e := ⟨g.prior,tz,g.old.shape,early,run,p.clean⟩
    have score := minimum128O p hold
    omega
  have x := limits a
  have y := limits e
  have run := shield118S g.old.shape center g.prior (by omega) p.clean p.triple (by omega)
  have side : sides (opp e) a (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have hold : Hold110 s t z (opp e) a (opp d) :=
    ⟨g.prior,tz,side,by rwa [(opp_facts d).2,(opp_facts e).2],by rwa [(opp_facts e).2],p.clean⟩
  have score := minimum128O p hold
  unfold score94 at cap score ⊢
  rw [(opp_facts e).2,(sign_pattern g.old.shape).2.2.2.2.1] at score
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Local129O.lean

```lean
import Floor129O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i j : D}

theorem local129O (p : Threshold106 s z b) (tr : Transfer98S s k v r w t d a e i j)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) (small : surplusH s t ≤ 23) :
    i=a ∧ j=e ∧ t ≤ w+v+2 := by
  have floor := floor129O p tr tz low
  have lag := (lags129O tr b).2
  have bank := bank93 s t
  have width := (compression118Q tr).1
  unfold lag107 at lag
  have g := tr.old.gate
  have kv := tr.old.start
  have cmp := clock124 tr
  have fee := thick120 tr
  have kk := (gap120 tr).2.2
  have wt := tr.before
  have early : t ≤ w+v+2 := by
    unfold tick94 at *
    unfold surplusH at small
    rcases cmp with m|m|m <;> omega
  have both := range115Q tr (show k ≤ t by have := g.gap;omega) early
  have ori := tr.old.orient
  have eq : moves s t = {a,opp e,opp d} := by
    apply g.final.resolve_right
    intro other
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [other] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  rcases ori with u|⟨rfl,rfl⟩
  · exact ⟨u.1,u.2,early⟩
  exfalso
  have hit : opp j ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.1⟩
  rw [eq] at hit
  rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide




end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Valve129O.lean

```lean
import Local129O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i j : D}

theorem valve129O (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (tiny : surplusH s t ≤ 23) :
    surplusH s t + 4 ≤ surplusH s z := by
  by_contra! cost
  have low : surplusH s z - surplusH s t ≤ 3 := by omega
  obtain ⟨rfl,rfl,small⟩ := local129O p tr tz low tiny
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have start : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have side : sides (opp c) b (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have two := shield126 tr
  have qty := (floor119Q tr).2.2
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  have f : Hold110 s t z d b c := ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩
  have before := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have kv := tr.old.start
  have kk := (gap120 tr).2.2
  have used := usedPos118O tr f
  have bank := bank93 s t
  have tax := toll122O s z d b
  have rise := height_mono s c tz
  have slot : (2:ℤ) * (score94 s t d b c + 1 - 2*(credit s t univ-3)) ≤
      lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1 := by
    have q := score117O g f.start
    have ⟨old,axis⟩ := lags129O tr i
    have thick := thick120 tr
    have width := (compression118Q tr).1
    have turn := turnCost120 p tr f (fun j h q => (range115Q tr h (by omega)).2)
    unfold lag107 at axis turn
    unfold tick94 at width thick turn
    unfold surplusH at tiny
    omega
  have pay := phase126O p tr f (m:=2) (by decide) (by simpa using slot)
  norm_num at pay
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Arc130O.lean

```lean
import Valve129O
import Balance122
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem arc130O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tu : t ≤ u) (uz : u ≤ z)
    (run : ∀ j, t ≤ j → j < u → active s j a ∧ active s j (opp c)) :
    bonus_width s t b + (surplusH s u - surplusH s t) ≤ bonus_width s u b ∨
    surplusH s t + t - 2*(2*(t:ℤ)+bonus c-H s t a-H s t (opp c)-H s t (opp b)) - 1 ≤
      bonus_width s u b := by
  by_cases full : ∀ j, t ≤ j → j < u → active s j b
  · left
    have advance := height_run (s:=s) (d:=b) tu full
    have stay := height_mono s (opp b) tu
    unfold bonus_width surplusH span
    omega
  push Not at full
  obtain ⟨m,tm,mu,miss⟩ := full
  right
  have pressure := middle112S h eq tm (fun j l r => run j l (r.trans_lt mu)) miss
  have save := reserve_span s b mu.le (fun j l => p.clean j (by omega))
  have old := height_mono s (opp b) tm
  have earlier := height_mono s b tm
  have cost := positiveLoss96 s t m
  have bc := (sign_pattern h).2.1
  unfold bonus_width surplusH
  unfold span at save ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Drop130O.lean

```lean
import Arc130O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem drop130O (p : Threshold106 s z i) (uz : u ≤ z)
    (miss : ¬active s u a) (big : 4 ≤ (moves s u).card)
    (x : D) (small : span s t x ≠ span s t a) :
    bonus_width s u x + 1 ≤ bonus_width s z x := by
  have lt : u < z := by
    rcases uz.eq_or_lt with eq|lt
    · subst u; have := p.triple; omega
    exact lt
  have m : active s u x ∨ active s u (opp x) := by
    by_contra! off
    have ne : a ≠ x ∧ a ≠ opp x := by
      constructor
      · intro eq; rw [eq] at small; contradiction
      intro eq
      unfold span at small
      rw [eq,(opp_facts x).2,add_comm] at small
      contradiction
    have bad : moves s u ⊆ (univ \ {a,x,opp x}) := by
      intro d hit
      have act := (mem_filter.mp hit).2
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rw [mem_insert,mem_insert,mem_singleton]
      rintro (eq|eq|eq) <;> subst d
      · exact miss act
      · exact off.1 act
      exact off.2 act
    have tiny : (univ \ {a,x,opp x}).card = 3 := by
      fin_cases x <;> fin_cases a <;> revert ne <;> decide
    have rate := card_le_card bad
    omega
  have old := high_step s u
  have x1 := height_mono s x (show u ≤ u+1 by omega)
  have x2 := height_mono s (opp x) (show u ≤ u+1 by omega)
  have keep := reserve_span s x (show u+1 ≤ z by omega) (fun j l => p.clean j l.le)
  unfold active at m
  unfold bonus_width
  unfold span at keep ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lift130O.lean

```lean
import Drop130O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D} {P : ℤ}

theorem lift130O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tu : t < u) (uz : u ≤ z)
    (prior : priorFour93 s t) (pos : 1 ≤ t)
    (run : ∀ j, t ≤ j → j < u → active s j a ∧ active s j (opp c))
    (miss : ¬active s u a) (price : 8 ≤ extra s t a)
    (guard : P ≤ 2*surplusH s t - 5)
    (arc : P ≤ surplusH s t + t - 2*(2*(t:ℤ)+bonus c-H s t a-H s t (opp c)-H s t (opp b)) - 1)
    (x : D) (low : P ≤ bonus_width s t x + 4) : P ≤ bonus_width s z x := by
  have wide : bonus_width s t x + (surplusH s u - surplusH s t) ≤ bonus_width s u x ∨
      P ≤ bonus_width s u x := by
    have allX : x=a ∨ x=opp a ∨ x=b ∨ x=opp b ∨ x=c ∨ x=opp c := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases x <;> decide
    have left := height_run (s:=s) (d:=a) tu.le (fun j l r => (run _ l r).1)
    have right := height_run (s:=s) (d:=opp c) tu.le (fun j l r => (run _ l r).2)
    have mx := height_mono s (opp a) tu.le
    have my := height_mono s c tu.le
    have middle := arc130O p h eq tu.le uz run
    unfold bonus_width surplusH span at middle ⊢
    rcases allX with l|l|l|l|l|l <;> rw [l] <;>
      (try simp only [(opp_facts a).2,(opp_facts b).2,(opp_facts c).2]) <;>
      (unfold surplusH at arc; omega)
  have rate := reserve_span s x uz (fun j l => p.clean j l.le)
  have mono : bonus_width s u x ≤ bonus_width s z x := by unfold bonus_width; omega
  rcases wide with wide|done
  · obtain ⟨j,tj,ju,_,_,_,fee⟩ := endPrice111S h eq prior tu
      (fun i l => p.clean i (l.le.trans uz)) run miss
    have loss := positiveLoss96 s j u
    have gain : surplusH s t ≤ surplusH s j := by
      have span := over_span (s:=s) tj 3
        (fun j _ r => before_split s j (fun i l => p.clean i (by omega)))
      unfold surplusH
      omega
    by_contra! bad
    have diff : span s t x ≠ span s t a := by
      intro same
      unfold extra at price fee
      unfold surplusH at guard fee wide gain
      unfold bonus_width at low wide mono bad
      rw [same] at low wide
      unfold span at low wide mono bad
      omega
    have size := before_split s u (fun i l => p.clean i (l.le.trans uz))
    rcases size.eq_or_lt with small|big
    · have side : sides b a (opp c) := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
      have fee := endpoint118S side eq prior tu pos run miss le_rfl
        (fun j l => p.clean j (l.trans uz)) small.symm
      omega
    have inc := drop130O p uz miss big x diff
    omega
  exact done.trans mono


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Recover130O.lean

```lean
import Lift130O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D} {P : ℤ}

theorem recover130O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (tz : t ≤ z) (early : t ≤ w+v+2) (eq : moves s t = {a,opp e,opp d})
    (low : surplusH s t ≤ 21) (x : D) (goal : P ≤ surplusH s t + 6)
    (start : P ≤ bonus_width s t x + 4) : P ≤ bonus_width s z x := by
  classical
  have g := tr.old.gate
  have kt := g.gap
  have h := g.old.shape
  have no : ¬ Hold110 s t z d a e := fun f => count128O p tr early f low
  have ex : ∃ j, t ≤ j ∧ j ≤ z ∧ ¬ (active s j a ∧ active s j (opp d)) := by
    by_contra! all
    exact no ⟨g.prior,tz,h,eq,all,p.clean⟩
  let u := Nat.find ex
  obtain ⟨tu,uz,miss⟩ : t ≤ u ∧ u ≤ z ∧ ¬ (active s u a ∧ active s u (opp d)) := Nat.find_spec ex
  have run (j : ℕ) (tj : t ≤ j) (ju : j < u) : active s j a ∧ active s j (opp d) := by
    by_contra bad
    exact Nat.find_min ex ju ⟨tj,ju.le.trans uz,bad⟩
  have late : t < u := by
    rcases tu.eq_or_lt with h|h
    · have left : a ∈ moves s t := by rw [eq]; simp
      have right : opp d ∈ moves s t := by rw [eq]; simp
      exact (miss (h ▸ And.intro (mem_filter.mp left).2 (mem_filter.mp right).2)).elim
    exact h
  have budget : 2*score94 s t d a e + 7 ≤ (t:ℤ) := by
    have rise := score117O g eq
    have axis := (lags129O tr i).2
    have prior := width96 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) a
    have width := (compression118Q tr).1
    have stop := (transferClock99S tr (oriented113Q tr).1).2
    have bank := bank93 s t
    have kv := tr.old.start
    unfold lag107 at axis
    unfold tick94 at width stop
    omega
  have guard : P ≤ 2*surplusH s t - 5 := by have := (floor119Q tr).2.2; omega
  have shield := shield126 tr
  by_cases off : ¬active s u a
  · have side : sides a (opp e) d := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    exact lift130O p side eq late uz g.prior (by omega) run off (by omega)
      guard (by rw [(opp_facts e).2]; unfold score94 at budget; omega) x start
  have bad : ¬active s u (opp d) := fun on => miss ⟨of_not_not off,on⟩
  have side : sides (opp d) (opp e) (opp a) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have alt : moves s t = {opp d,opp e,opp (opp a)} := by
    rw [eq,(opp_facts a).2]; ext; simp; tauto
  refine lift130O p side alt late uz g.prior (by omega) ?_ bad (by omega) guard ?_ x start
  · rw [(opp_facts a).2]
    exact fun j tj ju => (run j tj ju).symm
  rw [(opp_facts e).2,(opp_facts a).2,(sign_pattern h).2.2.2.1]
  unfold score94 at budget
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bonus130O.lean

```lean
import Recover130O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem bonus130O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s t ≤ 21) (x : D) :
    22 ≤ bonus_width s z x ∧ (surplusH s t ≤ 18 → 24 ≤ bonus_width s z x) := by
  obtain ⟨rfl,rfl,small⟩ := local124 tr low
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have eq : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have width := width96 g.prior x
  have floor := (floor119Q tr).2.2
  have old := surplus119Q tr x
  constructor
  · exact recover130O p tr tz small eq low x (by omega) (by
      unfold bonus_width
      unfold surplusH at floor
      omega)
  intro tiny
  exact recover130O p tr tz small eq low x (by omega) (by omega)


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split130O.lean

```lean
import Bonus130O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem reserve130O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    let n := lastIdle s t (opp a)
    (24 ≤ surplusH s n ∧ ∀ d, 24 ≤ bonus_width s n d) ∨
    (26 ≤ surplusH s n ∧ ∀ d, 22 ≤ bonus_width s n d) := by
  classical
  let n := lastIdle s t (opp a)
  obtain ⟨z,i,zn,cross⟩ := before121 p pre
  have nt : n < t := (run_order p pre).2.trans_le (idle_bounds s t a).1
  have ex : ∃ j, (moves s j).card < 4 := ⟨z,by have := cross.triple; omega⟩
  let y := Nat.find ex
  have prior : priorFour93 s y := fun j h => le_of_not_gt (Nat.find_min ex h)
  have yz : y ≤ z := Nat.find_min' ex (by have := cross.triple; omega)
  have cn : ∀ j < n, ¬splitAt s j := fun j h => pre j (h.trans nt)
  have qz := surplus121 cross
  have lift := surplus_before cn zn.le
  unfold n at lift
  obtain ⟨k,u,f,g,gate⟩ := gate94 prior (Nat.find_spec ex)
  obtain ⟨v,r,x,l,bill⟩ := rebound97S gate
  obtain ⟨w,tr⟩ := transfer98S bill
  have base (d : D) : surplusH s y ≤ bonus_width s n d := by
    have h := reserve_span s d (yz.trans zn.le) cn
    have z1 := width96 prior d
    unfold bonus_width surplusH n
    omega
  have yq := surplus_before cn (yz.trans zn.le)
  have floor := (floor119Q tr).2.2
  by_cases big : 24 ≤ surplusH s y
  · exact .inl ⟨big.trans yq,fun d => big.trans (base d)⟩
  have four := valve129O cross tr yz (by omega)
  by_cases mid : 22 ≤ surplusH s y
  · exact .inr ⟨by omega,fun d => mid.trans (base d)⟩
  have seven := valve128O cross tr yz (by omega)
  have late (d : D) : bonus_width s z d ≤ bonus_width s n d := by
    have h := reserve_span s d zn.le cn
    unfold bonus_width n
    omega
  by_cases tiny : surplusH s y ≤ 18
  · exact .inl ⟨by omega,fun d => ((bonus130O cross tr yz (by omega) d).2 tiny).trans (late d)⟩
  exact .inr ⟨by omega,fun d => (bonus130O cross tr yz (by omega) d).1.trans (late d)⟩

theorem restart130O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    24 ≤ surplusH s (lastIdle s t (opp a)) := by
  rcases reserve130O p pre with z|z <;> have := z.1 <;> omega

theorem pattern130O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    49 ≤ surplusH s t := by
  rcases reserve130O p pre with ⟨h,all⟩|⟨h,all⟩
  · have := balance122 p pre 24 (by decide) (all a) (all b)
    omega
  have := balance122 p pre 22 (by decide) (all a) (all b)
  omega

theorem split130O (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 49 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  exact pattern130O p prior

#print axioms split130O


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Extra132Q.lean

```lean
import Split130O
import Rotation40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d e : D}

/-- At the first triple every axis has lost at least two possible
advances. On the two wings use the gate's quiet turn, and on the
central axis use its later pause. Both lie at least two turns back. -/
theorem extra132Q (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h)
    (x : D) : 5 ≤ extra s (lastIdle s t (opp a)) x := by
  let n := lastIdle s t (opp a)
  obtain ⟨y,prior,three,_,before⟩ := firstFall98 p pre
  obtain ⟨k,d,u,e,g⟩ := gate94 prior (show (moves s y).card < 4 by omega)
  obtain ⟨v,r,i,j,reb⟩ := rebound97S g
  obtain ⟨w,tr⟩ := transfer98S reb
  have thick := thick120 tr
  have high : 4*(y:ℤ)+3 ≤ high s y := by
    have := tr.old.start
    unfold tick94 at thick
    omega
  have pause := (oriented113Q tr).1
  have short (z : D) (off : ¬active s k z) : H s y z + 2 ≤ y := by
    by_contra! bad
    exact off (speed40 g.gap bad)
  have center : H s y d + 2 ≤ y := by
    by_contra! bad
    have := after119Q tr
    exact pause (speed40 (by omega) bad)
  have left := short _ g.old.leftOff
  have right := short _ g.old.rightOff
  have lag : H s y x + H s y (opp x) + 2 ≤ 2*(y:ℤ) := by
    have all : x=d ∨ x=opp d ∨ x=u ∨ x=opp u ∨ x=e ∨ x=opp e := by
      rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases x <;> decide
    have a0 := height_rate s y (opp d)
    have a1 := height_rate s y (opp u)
    have a2 := height_rate s y (opp e)
    rcases all with h|h|h|h|h|h <;> rw [h] <;> first | omega | (rw [(opp_facts _).2]; omega)
  have yn : y ≤ n := by
    have := bank93 s t
    have := sparePos94 s t
    unfold n
    omega
  have nt := (idle_bounds s t (opp a)).1
  have charge := other_axes s x yn (fun j l => pre j (l.trans_le nt))
  unfold extra
  unfold n at charge
  omega

#print axioms extra132Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lines138Q.lean

```lean
import Lag81O
import Extra132Q
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Lines138Q (s : Strategy) (t : ℕ) (x y w : D) : Prop :=
  let S := surplusH s t
  let K := flank71O s t x y w
  let f := (t:ℤ) - H s t y
  84 ≤ S + K - 2*f - 3 ∧
  146 ≤ 2*S + (t:ℤ) - H s t x + H s t w - f - 3 ∧
  206 ≤ 3*S + K - 2*f - 1 ∧
  142 ≤ 2*S + K - 2*f - 3 + span s t y - t

set_option maxHeartbeats 220000000 in
theorem prices138Q (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (reserve : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d) :
    275 ≤ 3*surplusH s t + t ∧
    53 ≤ surplusH s t + span s t a - t ∧
    53 ≤ surplusH s t + span s t b - t ∧
    Lines138Q s t a b c ∧
    Lines138Q s t b a (opp c) ∧
    Lines138Q s t (opp b) (opp a) c ∧
    Lines138Q s t c a (opp b) ∧
    Lines138Q s t (opp c) b (opp a) ∧
    Lines138Q s t (opp c) (opp a) b := by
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
  have fn := reserve.2
  have fnA := fn a
  have fnB := fn b
  have tr := middle122 p prior (by omega) (by have := restart130O p prior;omega)
  have cap := last60 p prior
  have rt := spread122 26 p prior (by omega) (by decide) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have qn := reserve.1
  have weighted (i : D) : 54 ≤ surplusH s (lastIdle s t (opp a)) +
      bonus_width s (lastIdle s t (opp a)) i := by
    have := fn i
    omega
  have mixA := weighted a
  have mixB := weighted b
  have earlier : high s n + 1 ≤ 4*(n:ℤ) := by
    have := earlier98 p prior rfl
    have := bank93 s t
    have := sparePos94 s t
    unfold n
    omega
  have restart : 2*surplusH s u + H s n (opp a) + 1 ≤ t := by
    have low := (limits_at_restart p prior rfl).1
    have corner := through_b p prior
    have upper := height_rate s (lastIdle s t a) (opp c)
    unfold baseH at low corner
    unfold n u
    linarith only [low,corner,upper,bb,off]

  have excA := extra132Q p prior a
  have excC := extra132Q p prior c
  unfold extra at excA excC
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
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at mixA mixB earlier restart sb sc ya yb yc nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨?_,?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp only [flank71O, surplusH, span]
  all_goals first | rw [(opp_facts a).2] | skip
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,ec,cap,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,ud,td,tb,ta,ug,tg,te,ue,ma,mb,md,pd,me,mg',fA,fAB,off,one,qn,mixB,strict,sa,aux,row,h,excA]
      · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,tc,ma,mb,md,pa,pd,me,mc,mg',pb,fA,fD,fAB,angleG,off,qn,strict,sa,aux,row,sharp,h]
      · linarith only [nSum,tSum,ud,td,tb,ta,tc,md,pa,pd,me,mc,mg,pb,fD,f0,off,pos,qn,strict,sa,aux,sharp,plus,h]
    · linarith only [nSum,tSum,ud,td,ta,na,ea,ma,pa,pd,me,mc,mg,pb,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,ec,qn,sa,aux,excC]
    · linarith only [tSum,td,tb,ug,tg,ma,pa,me,mc,fb,angleG,off,ry,qn,row]
    · linarith only [nSum,uSum,ud,ub,tb,ta,ug,te,tc,na,ma,pa,pd,me,mc,fb,off,one,zeroD,qn,strict,sa,aux,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [uSum,tSum,ud,td,ub,ta,te,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,zeroE,ec,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,ud,tb,ta,te,ue,pd,one,mixB,strict,sa,aux,h,excA]
      · linarith only [nSum,tSum,ud,td,ta,ug,tg,tc,md,pa,pd,mc,pb,fD,off,qn,strict,sa,aux,sharp,h]
      · linarith only [tb,te,ue,fnB,plus]
    · linarith only [nSum,ud,tb,ta,te,ue,na,pd,one,fnB,qn,strict,sa,aux,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,pos,ec,fnB,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,tSum,ud,tb,ta,ug,tg,te,ue,ea,ma,mb,pd,me,fA,one,qn,mixB,strict,sa,aux,h,excA]
      · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,tc,uc,ue,ma,mb,md,pa,pd,me,mc,pb,fA,fD,angleG,off,pos,qn,strict,sa,aux,sharp,h]
      · linarith only [tSum,ud,td,ta,ug,tg,tc,ea,qt,md,pa,pd,me,mc,mg,pb,fD,f0,off,pos,qn,aux,sharp,h,excA]
    · linarith only [tSum,ud,ta,ug,tg,na,ea,qt,pa,pd,me,mc,mg,pb,f0,pos,qn,mixB,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,pos,ec,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,tSum,ud,tb,ta,ug,tg,ea,ma,mb,pd,me,fA,one,qn,strict,sa,aux,h,excA]
      · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,tg,tc,uc,ue,ma,mb,md,pa,pd,me,mc,pb,fA,fD,angleG,off,pos,qn,strict,sa,aux,sharp,h]
      · linarith only [nSum,tSum,ud,td,ta,tc,ea,qt,md,pa,pd,me,mc,mg,pb,fD,f0,off,pos,qn,strict,aux,sharp,h,excA]
    · linarith only [nSum,tSum,ud,ta,tc,uc,na,ea,qt,pa,pd,me,mc,mg,pb,f0,qn,strict,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,pos,zeroE,ec,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,tSum,ud,tb,ta,ug,tg,te,ue,ea,ma,mb,pd,me,fA,one,qn,mixB,strict,sa,aux,h,excA]
      · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,tc,uc,ue,ma,mb,md,pa,pd,me,mc,pb,fA,fD,angleG,off,pos,qn,strict,sa,aux,sharp,h]
      · linarith only [tSum,ud,td,ta,ug,tg,tc,ea,qt,md,pa,pd,me,mc,mg,pb,fD,f0,off,pos,qn,aux,sharp,plus,h,excA]
    · linarith only [nSum,tSum,ud,ta,ug,tg,na,ea,qt,pa,pd,me,mc,mg,pb,f0,one,fnB,qn,strict,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,pos,zeroE,ec,fnB,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,ud,td,tb,te,tc,uc,ue,ea,qt,ma,mb,pd,me,fA,one,fnB,qn,strict,row,h,excA]
      · linarith only [nSum,uSum,ud,td,ub,tb,ta,ug,te,tc,ea,ma,mb,md,pa,pd,me,mc,pb,fD,f0,fAB,angleG,off,pos,qn,strict,sa,aux,sharp,h]
      · linarith only [tSum,ud,td,tb,ta,ug,tg,te,ue,ea,qt,md,pa,pd,me,mc,mg,pb,fD,f0,angleA,mm,off,pos,fnB,qn,row,plus,h,excA]
    · linarith only [nSum,tSum,ud,tb,ta,te,tc,uc,ue,na,ea,pa,pd,me,mc,mg,pb,f0,qn,mixB,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,ud,td,na,ng,ea,qt,ma,md,pa,pd,me,mc,pb,f0,fBD,angleA,mm,off,one,ry,qn,strict,row]
    · linarith only [nSum,tSum,td,tb,ta,na,qt,ma,pa,pd,me,mc,fb,angleG,off,one,zeroD,qn,strict,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,ud,td,na,ng,ea,qt,ma,mb,md,pa,pd,me,mc,mg',pb,fA,fD,f0,fBD,angleA,mm,off,one,ry,qn,strict,row]
    · linarith only [nSum,tSum,ud,td,tb,ta,na,ea,qt,ma,pa,pd,me,mc,fb,angleG,off,one,qn,strict,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,ud,td,na,ng,ea,qt,ma,md,pa,pd,me,mc,pb,f0,fBD,angleA,mm,off,one,ry,qn,strict,row]
    · linarith only [nSum,tSum,td,tb,ta,na,qt,ma,pa,pd,me,mc,fb,angleG,off,one,zeroD,qn,strict,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ug',ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,ta,tc,na,ng,ea,ma,md,pa,pd,me,mc,pb,fD,fb,angleG,off,one,ry,qn,strict,sa,row,sharp]
    · linarith only [nSum,tSum,td,tb,ta,ug,tg,na,qt,ma,pa,pd,me,mc,fb,angleG,off,one,zeroD,qn,strict,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,tc,na,ng,ea,ma,pa,pd,me,mc,mg,pb,f0,fb,off,pos,qn,strict,sa,row,sharp]
    · linarith only [nSum,uSum,ud,ub,tb,ta,ug,te,tc,uc,na,ma,mb,pa,pd,me,mc,fA,fb,angleG,off,zeroD,qn,strict,sa,aux,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,tc,na,ng,ea,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,pos,ry,qn,strict,sa,row,sharp]
    · linarith only [nSum,uSum,tSum,ud,ub,tb,ta,ug,te,tc,uc,na,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,zeroD,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,tc,na,ng,ea,ma,pa,pd,me,mc,mg,pb,f0,fb,off,pos,ry,qn,strict,sa,row,sharp]
    · linarith only [nSum,uSum,tSum,ud,ub,tb,ta,ug,te,tc,uc,na,ma,pa,pd,me,mc,mg,pb,f0,fb,off,zeroD,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,tc,ue,ua,na,qt,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ug',qn,aux,excC]
    · linarith only [nSum,tSum,ud,td,tb,ta,na,ng,ma,pa,pd,me,mg,pb,f0,fb,angleG,angleA,mm,off,pos,ry,qn,strict,sa,aux,row]
    · linarith only [nSum,uSum,tSum,ud,ub,tb,ta,ug,te,tc,uc,na,qt,ma,pa,pd,me,mc,mg,pb,f0,fb,off,zeroD,zeroN,qn,strict,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,ug,tg,te,ue,na,ng,ma,md,pa,pd,me,mc,pb,fD,fb,angleG,off,one,ry,qn,mixB,strict,row]
    · linarith only [nSum,tSum,ud,td,tb,ug,tg,te,ue,na,ma,pa,pd,me,mc,fb,angleG,off,one,qn,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,one,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,td,ta,te,ue,na,ng,md,pa,pd,mc,pb,fD,off,one,ry,qn,mixB,strict,row]
    · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,te,ue,na,ma,md,pa,pd,me,mc,pb,f0,fb,fBD,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,ug,tg,te,ue,na,ng,ma,md,pa,pd,me,mc,pb,fD,fb,angleG,off,one,ry,qn,mixB,strict,row]
    · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,te,ue,na,ma,pa,pd,me,mc,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,tc,ue,ua,na,qt,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ug',cap,qn,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,tg,te,ue,na,ma,md,pa,pd,me,mc,pb,fD,fb,angleG,off,one,ug',fnB,ry,qn,strict,row]
    · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,te,ue,na,ma,pa,pd,me,mc,fb,angleG,off,one,zeroD,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,pos,ec,qn,sa,aux,excC]
    · linarith only [tSum,td,tb,te,ue,na,gc,ea,pa,pd,me,mc,mg,pb,f0,pos,ry,mixB,sa,row]
    · linarith only [nSum,tSum,ud,tb,ta,ug,tg,te,ue,na,pa,pd,me,mc,mg,pb,f0,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,qn,sa,aux,excC]
    · linarith only [tSum,td,na,gc,ea,pa,pd,me,mc,mg,pb,f0,pos,ry,qn,sa,row]
    · linarith only [nSum,tSum,ud,ta,ug,tg,na,pa,pd,me,mc,mg,pb,f0,zeroD,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,pos,ec,qn,sa,aux,excC]
    · linarith only [tSum,td,tb,te,ue,na,gc,ea,pa,pd,me,mc,mg,pb,f0,pos,ry,mixB,sa,row]
    · linarith only [nSum,tSum,ud,tb,ta,ug,tg,te,ue,na,pa,pd,me,mc,mg,pb,f0,one,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,tg,te,ue,na,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,pos,zeroE,ug',ec,qn,sa,aux,excC]
    · linarith only [uSum,ud,ub,tb,te,tc,ue,na,pa,pd,me,mc,mg,pb,f0,pos,ug',fnB,ry,aux]
    · linarith only [nSum,tSum,ud,tb,ta,ug,tg,te,ue,na,pa,pd,me,mc,mg,pb,f0,one,fnB,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,ta,na,gc,ea,pa,pd,me,mc,mg,pb,f0,angleG,pos,ry,qn,strict,sa,row]
    · linarith only [nSum,uSum,ud,ub,tb,ta,ug,te,tc,na,ma,pa,pd,me,mc,mg,pb,f0,fb,off,pos,zeroD,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,qn,sa,aux,excC]
    · linarith only [tSum,td,na,gc,ea,pa,pd,me,mc,mg,pb,f0,pos,ry,qn,sa,row]
    · linarith only [nSum,uSum,ud,ub,ta,ug,te,tc,na,pa,pd,me,mc,mg,pb,f0,zeroD,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,ta,na,gc,ea,pa,pd,me,mc,mg,pb,f0,angleG,pos,ry,qn,strict,sa,row]
    · linarith only [nSum,uSum,ud,ub,tb,ta,ug,te,tc,na,ma,pa,pd,me,mc,mg,pb,f0,fb,off,one,zeroD,qn,strict,sa,aux,iso1,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ug',ec,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,ta,tg,na,pa,pd,me,mc,mg,pb,f0,angleG,pos,ug',ry,qn,strict,row]
    · linarith only [nSum,tSum,ud,tb,ta,ug,tg,na,ma,pa,pd,me,mc,mg,pb,f0,fb,off,zeroD,qn,strict,sa,aux,iso1,excC]

#print axioms prices138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Costs138Q.lean

```lean
import Lines138Q
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

noncomputable def pay138Q (s : Strategy) (t : ℕ) (x y w : D) : ℤ :=
  6*surplusH s t + span s t y + flank71O s t x y w + (t:ℤ) - 2*((t:ℤ)-H s t y) - 1

def Costs138Q (s : Strategy) (t : ℕ) (a b c : D) : Prop :=
  let q := surplusH s t
  let B := 3*q + span s t b
  293 ≤ 3*q + span s t a ∧
  293 ≤ 3*q + span s t c ∧
  266 ≤ B ∧
  879 ≤ 3*B + 2*span s t a - 2*t + 1 ∧
  879 ≤ 3*B + t + q + H s t a - H s t b - H s t c - 2 ∧
  879 ≤ 3*B + t + q + H s t (opp a) - H s t (opp b) - H s t (opp c) - 2 ∧
  584 ≤ pay138Q s t a b c ∧
  584 ≤ pay138Q s t (opp c) b (opp a) ∧
  584 ≤ pay138Q s t (opp a) (opp b) (opp c) ∧
  584 ≤ pay138Q s t c (opp b) a

set_option maxHeartbeats 110000000 in
theorem costs138Q (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (reserve : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d) : Costs138Q s t a b c := by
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
  have fn := reserve.2
  have fnA := fn a
  have fnB := fn b
  have tr := middle122 p prior (by omega) (by have := restart130O p prior;omega)
  have cap := last60 p prior
  have rt := spread122 26 p prior (by omega) (by decide) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have qn := reserve.1
  have weighted (i : D) : 54 ≤ surplusH s (lastIdle s t (opp a)) +
      bonus_width s (lastIdle s t (opp a)) i := by
    have := fn i
    omega
  have mixA := weighted a
  have mixB := weighted b
  have earlier : high s n + 1 ≤ 4*(n:ℤ) := by
    have := earlier98 p prior rfl
    have := bank93 s t
    have := sparePos94 s t
    unfold n
    omega
  have restart : 2*surplusH s u + H s n (opp a) + 1 ≤ t := by
    have low := (limits_at_restart p prior rfl).1
    have corner := through_b p prior
    have upper := height_rate s (lastIdle s t a) (opp c)
    unfold baseH at low corner
    unfold n u
    linarith only [low,corner,upper,bb,off]

  have excA := extra132Q p prior a
  have excC := extra132Q p prior c
  unfold extra at excA excC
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
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at mixA mixB earlier restart sb sc ya yb yc nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa lag strict
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [pay138Q, flank71O, surplusH, span]
  all_goals first | rw [(opp_facts b).2] | skip
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,te,tc,na,ng,ma,mb,md,pa,pd,me,mc,mg,pb,fA,fD,f0,off,ug',ry,qn,strict,sa,aux,row,sharp]
    · linarith only [nSum,tSum,ud,td,ta,na,ma,pa,pd,me,mc,mg,pb,f0,fb,angleG,off,one,zeroD,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,ec,cap,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,ma,mb,md,pd,me,mg',fA,fAB,off,one,qn,strict,sa,aux,row,h,excA]
      · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,tc,ma,mb,md,pa,pd,me,mc,mg',pb,fA,fD,fAB,angleG,off,qn,strict,sa,aux,row,sharp,h]
      · linarith only [nSum,tSum,ud,td,ta,tc,ea,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,off,pos,qn,strict,sa,aux,sharp,h,excA]
    · linarith only [nSum,tSum,ud,td,tb,ta,tc,uc,na,ea,ma,pa,pd,me,mc,mg,pb,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,ug',ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,tg,te,uc,ue,na,ng,qt,ma,mb,md,pa,pd,me,mc,mg,pb,fA,fD,f0,off,fnB,ry,qn,strict,row]
    · linarith only [nSum,tSum,ud,td,ta,te,ue,na,ea,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,ug',ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,te,ue,na,ng,ea,qt,ma,mb,md,pa,pd,me,mc,mg,pb,fA,fD,f0,off,ry,qn,mixB,strict,row]
    · linarith only [nSum,tSum,ud,td,tb,ta,te,ue,na,ea,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,one,ug',ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,ud,td,ta,ug,tg,te,ue,na,ng,ea,qt,ma,mb,md,pa,pd,me,mc,mg,pb,fA,fD,f0,off,one,ry,qn,mixB,strict,row]
    · linarith only [nSum,tSum,ud,td,tb,ta,te,ue,na,ea,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,ue,na,gc,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ug',ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,ud,td,ta,ug,tg,te,ue,na,ng,ea,qt,ma,mb,md,pa,pd,me,mc,mg,pb,fD,f0,fAB,off,pos,ry,qn,mixB,strict,row]
    · linarith only [nSum,tSum,ud,td,ta,te,ue,na,ea,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,pos,ec,cap,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,tg,te,uc,ue,ea,qt,ma,mb,md,pd,me,mg',fA,fAB,off,one,qn,mixB,strict,row,h,excA]
      · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,tc,ma,mb,md,pa,pd,me,mc,mg',pb,fA,fD,fAB,angleG,off,pos,qn,strict,sa,aux,row,sharp,h]
      · linarith only [nSum,uSum,tSum,ud,td,ub,ta,tg,uc,ue,qt,md,pa,pd,me,mc,mg,pb,fD,f0,angleA,mm,off,pos,qn,strict,aux,row,plus,h,excA]
    · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,te,ue,na,ea,md,pa,pd,me,mc,mg,pb,fD,f0,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,angleG,off,pos,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,te,ue,na,ng,gc,ea,ma,mb,md,pa,pd,me,mc,mg,pb,fA,fD,f0,off,pos,fnB,ry,qn,strict,sa,row]
    · linarith only [nSum,tSum,ud,td,ta,te,ue,na,ea,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,zeroH,ec,cap,qn,sa,aux,excC]
    · have plus := rt row sharp
      rcases lag with h|h|h
      · linarith only [nSum,uSum,ud,td,ub,tb,ta,tg,te,uc,ue,ea,qt,ma,mb,md,pd,me,mg',fA,fAB,off,one,qn,mixB,strict,row,h,excA]
      · linarith only [nSum,tSum,ud,td,tb,ta,ug,tg,tc,ma,mb,md,pa,pd,me,mc,mg',pb,fA,fD,fAB,angleG,off,one,qn,strict,sa,aux,row,sharp,h]
      · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,tg,uc,ue,qt,md,pa,pd,me,mc,mg,pb,fD,f0,angleA,mm,off,pos,qn,strict,aux,row,plus,h,excA]
    · linarith only [nSum,tSum,ud,td,ta,te,ue,na,ea,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]
  · rcases tr with aux|⟨aux,row,sharp,_⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    · linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,ue,na,ng,ma,mb,pa,pd,me,mc,mg,pb,fA,f0,fb,off,one,ec,cap,qn,sa,aux,excC]
    · linarith only [nSum,tSum,td,tb,ta,te,ue,na,ng,gc,ea,ma,mb,md,pa,pd,me,mc,mg,pb,fA,fD,f0,off,one,fnB,ry,qn,strict,sa,row]
    · linarith only [nSum,tSum,ud,td,tb,ta,te,ue,na,ma,md,pa,pd,me,mc,mg,pb,fD,f0,fb,angleG,off,one,qn,strict,sa,aux,iso1,iso3,excC]

#print axioms costs138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Core138Q.lean

```lean
import Window138Q
import Lines138Q
import Costs138Q
import Charge85O
import Lines83O
import Stay93

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem terms138Q (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (bound : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d) (g : sides x y w) (hit : active s t y) :
    Lines138Q s t x y w := by
  obtain ⟨_,_,_,h1,h2,h3,h4,h5,h6⟩ := prices138Q initial p prior ry bound
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩|⟨ex,ey,ew⟩ <;> subst x y w
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem reserve138Q (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (bound : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d) (hit : active s t y) :
    53 ≤ surplusH s t + H s t (opp y) - ((t:ℤ)-H s t y) := by
  obtain ⟨_,aa,bb,_⟩ := prices138Q initial p prior ry bound
  unfold span at aa bb
  rcases p.2.2.2.2 _ hit with rfl|rfl|rfl <;> first | omega | (rw [(opp_facts _).2];omega)

#print axioms terms138Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
variable {z : ℕ} {x y w : D}

/- When the b axis first vanishes from a triple, one of two charges applies.
If the doubled axis is a, its width forces an old run on the c axis.
If it is c, both members of that axis restarted and the a face pays. -/
set_option maxHeartbeats 2900000 in
theorem dry138Q (p : pattern s t a b c) (cost : Costs138Q s t a b c)
    (tz : t ≤ z) (q : surplusH s t ≤ surplusH s z)
    (three : (moves s z).card = 3) (off : ¬active s z b) (other : ¬active s z (opp b)) :
    293 ≤ 3*surplusH s t + span s t b + ((z:ℤ) - t) := by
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

/-- Until the strengthened bound holds, every turn increments the width
on the b axis, pays a surplus unit, or both. -/
theorem climb138Q (p : pattern s t a b c) (cost : Costs138Q s t a b c)
    (tu : t ≤ u) (many : ∀ k < u, 3 ≤ (moves s k).card) :
    293 ≤ 3*surplusH s u + span s u b ∨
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
        293 ≤ 3*surplusH s t + span s t b + ((n:ℤ)-t) := by
      by_cases l : 4 ≤ (moves s n).card
      · exact .inl l
      right
      by_cases on : active s n b
      · exact .inl on
      right
      by_cases go : active s n (opp b)
      · exact .inl go
      exact .inr (dry138Q p cost (by omega) (by unfold surplusH;omega) (by omega) on go)
    unfold active at pay
    unfold surplusH span at old pay ⊢
    omega

/-- If an axis is still inexpensive after the split then it has to be
the B axis. Its width and surplus keep pace with time. -/
theorem narrow138Q (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (bound : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d)
    (tu : t ≤ u) (many : ∀ k < u, 3 ≤ (moves s k).card)
    (h : sides x y w) (narrow : 3*surplusH s u + span s u y < 293) :
    584 ≤ pay138Q s t x y w ∧
    (u:ℤ)-t + surplusH s t + span s t y ≤ surplusH s u + span s u y ∧
    266 ≤ 3*surplusH s t + span s t y ∧
    37 ≤ surplusH s t + span s t y - t := by
  have cost := costs138Q init p pre ry bound
  have climb := climb138Q p cost tu many
  obtain ⟨ha,hc,hb,_,_,_,w1,w2,w3,w4⟩ := cost
  have mono := span_mono s y tu
  have q : surplusH s t ≤ surplusH s u := by
    have := high_three_window s t u tu (fun k _ h => many k h)
    unfold surplusH
    omega
  have fee := reserve83O init p pre p.2.2.1
  have e : y=a ∨ y=opp a ∨ y=b ∨ y=opp b ∨ y=c ∨ y=opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases y <;> decide
  have axis : y=b ∨ y=opp b := by
    unfold span at ha hc mono narrow
    rcases e with e|e|e|e|e|e
    · rw [e] at mono narrow; omega
    · rw [e,(opp_facts _).2] at mono narrow; omega
    · exact .inl e
    · exact .inr e
    · rw [e] at mono narrow; omega
    rw [e,(opp_facts _).2] at mono narrow; omega
  constructor
  · have shape : (x=a ∧ y=b ∧ w=c) ∨ (x=opp c ∧ y=b ∧ w=opp a) ∨
        (x=opp a ∧ y=opp b ∧ w=opp c) ∨ (x=c ∧ y=opp b ∧ w=a) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        fin_cases a <;> fin_cases x <;> revert axis <;> decide
    rcases shape with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption
  unfold span at climb hb narrow ⊢
  rcases axis with h|h
  · rw [h] at narrow ⊢; omega
  rw [h,(opp_facts _).2] at narrow ⊢
  omega

#print axioms narrow138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v r k z t : ℕ} {a b c d i j : D}

variable {x y w : D}

set_option maxHeartbeats 2800000 in
theorem ancient138Q (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (bound : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d)
    (stay : lastIdle s n i ≤ t) :
    546 ≤ excess39 s n ∧ 141 ≤ surplusH s n := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  have shortn := short60 ai aj pair le_rfl
    (fun k l h => False.elim (by omega)) (fun k l h => False.elim (by omega)) side
  obtain ⟨v,x,y,w,tv,vn,ax,pat,eq,rest⟩ := lastCross93 (tr.le.trans rn) pre many shortn
  have vr : v < r := by
    by_contra! bad
    have alt := short60 ai aj pair vn.le
      (fun k l h => ri _ (bad.trans l) h) (fun k l h => rj _ (bad.trans l) h) side
    unfold span at eq alt
    rcases ax with u|u
    · rw [u] at eq
      omega
    rw [u,(opp_facts d).2] at eq
    omega
  have act : ∀ k, t ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (stay.trans l) h
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (act v tv vn)
  subst i j d
  have hit := act t le_rfl (tv.trans_lt vn)
  have yv := height_run tv (fun k l h => act k l (h.trans vn))
  have high := ry
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have sum := side_high s v pat.1
  have size := reserve138Q initial p pre ry bound hit
  obtain ⟨terms,back,level,combined⟩ := terms138Q initial p pre ry bound pat.1 hit
  have ma := rate_from s x tv
  have me := height_mono s (opp y) tv
  have mc := height_mono s w tv
  have fee : 53 ≤ fee93 s v y := by unfold fee93; omega
  have gap : 87 ≤ gap93 s v x y w := by
    unfold flank71O at terms
    unfold span at eq
    unfold gap93
    unfold surplusH at terms q1
    omega
  have sumFee : 145 ≤ gap93 s v x y w + fee93 s v y := by
    unfold flank71O span at combined
    unfold span at eq
    unfold gap93 fee93
    unfold surplusH at combined q1 ⊢
    omega
  have kick := last_idle_step39 s n (opp w) (show 0 < r by omega)
  obtain ⟨z,vz,zn,aa,gg,tri,miss,bill,pay,bound,extra⟩ := trace138Q pat eq rest vr rn kick many
    ai aj pair (fun k l h => act _ (tv.trans l) h) rj (by omega)
  have q2 : surplusH s z ≤ surplusH s n := by
    have := high_three_window s z n zn.le (fun k _ h => many k h)
    unfold surplusH; omega
  have one : bonus x ≤ 1 := by unfold bonus; split <;> decide
  have young : lastIdle s v y ≤ t := by
    by_contra! bad
    obtain ⟨k,e,h⟩ := last_idle_step39 s v y (by omega)
    have l := (idle_bounds s v y).1
    exact h (act k (by omega) (by omega))
  have hitr : active s r (opp w) := by
    rcases rn.eq_or_lt with e|e
    · rwa [e]
    exact rj _ le_rfl e
  have highr := repeat60 pat tv eq young vr hitr
  have low := repeat50 pat tv eq young
  unfold flank71O at terms
  have cut := cut138Q pat eq (high.trans q1) (by omega) (by omega) (by omega)
  have d1 := (cut y).1 pat.2.2.1
  have d2 := (cut (opp x)).2 (.inr rfl)
  unfold flank71O at level
  unfold gap93 at pay bound gap sumFee
  unfold span at eq
  unfold excess39
  unfold surplusH at high extra q1 q2 pay highr low bound terms level ⊢
  omega

#print axioms ancient138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
variable {x y w j : D}

set_option maxHeartbeats 3800000 in
theorem between138Q (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (bound : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ai : active s n i) (aj : active s n j) (ne : i ≠ j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d)
    (pat : pattern s v x y w) (eq : high s v - span s v x = 2*(v:ℤ))
    (tv : t ≤ v) (vr : v < lastIdle s n j) (ax : x=d ∨ x=opp d)
    (rest : ∀ k, v < k → k ≤ n → high s k - span s k x < 2*(k:ℤ))
    (stay : lastIdle s n i ≤ v) :
    546 ≤ excess39 s n ∧ (584 ≤ excess39 s n ∨ 141 ≤ surplusH s n) := by
  by_cases prev : lastIdle s n i ≤ t
  · have bill := ancient138Q init p pre ry bound many ai aj pair old side prev
    exact ⟨bill.1,.inr bill.2⟩
  suffices 584 ≤ excess39 s n from ⟨by omega,.inl this⟩
  by_contra! low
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
  have mono := span_mono s y early
  have growth := idle_run s v y
  have back := height_mono s (opp y) (idle_bounds s v y).1
  have rev := idle_run s n y
  have tail := height_run vn.le act
  have base := height_mono s y (show t ≤ lastIdle s n y by omega)
  have q := high_three_window s t v tv (fun k _ h => many k (h.trans vn))
  have small : 2*surplusH s v + span s (lastIdle s v y) y -
      (lastIdle s v y:ℤ) ≤ surplusH s n + 2 := by
    unfold baseH at growth
    unfold span
    omega
  have due : 6*surplusH s v + 2*span s (lastIdle s v y) y - 2 ≤ excess39 s n := by
    unfold excess39
    unfold surplusH at small age ⊢
    omega
  have qt : surplusH s t ≤ surplusH s v := by unfold surplusH;omega
  have uv := (idle_bounds s v y).1
  have before : ∀ k < lastIdle s v y, 3 ≤ (moves s k).card :=
    fun k h => many _ (by omega)
  have qu : surplusH s (lastIdle s v y) ≤ surplusH s v := by
    have := high_three_window s _ _ uv (fun k _ h => many _ (by omega))
    unfold surplusH
    omega
  obtain ⟨load,climb,warm,short⟩ := narrow138Q init p pre ry bound early before pat.1 (by omega)
  have fee : 2 ≤ fee93 s v y := by
    unfold fee93
    unfold span at short climb
    unfold baseH at growth
    omega
  obtain ⟨z,_,zn,_,_,_,_,_,charge,_⟩ :=
    trace93 pat eq rest vr rn kick many ai aj pair act run fee
  have p2 : surplusH s z ≤ surplusH s n := by
    have := high_three_window s z n zn.le (fun k _ h => many _ h)
    unfold surplusH
    omega
  have one : bonus x ≤ 1 := by unfold bonus;split <;> decide
  have wc := height_mono s w tv
  have yc := height_mono s y early
  have ax := rate_from s x tv
  have e := height_mono s (opp y) tv
  have sum := side_high s v pat.1
  have gm : 584 ≤ 3*surplusH s v + span s (lastIdle s v y) y +
      (surplusH s n + surplusH s v + lastIdle s v y) := by
    unfold pay138Q flank71O at load
    unfold gap93 at charge
    unfold span at eq climb load ⊢
    unfold baseH at growth
    unfold surplusH at qu qt climb load charge p2 ⊢
    omega
  unfold excess39 at low
  unfold surplusH at age gm due
  unfold excess39 at due
  omega

#print axioms between138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem pair138Q (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (bound : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    546 ≤ excess39 s n ∧ (584 ≤ excess39 s n ∨ 141 ≤ surplusH s n ∨
      (546 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+108 ≤ span s n x + lastIdle s n x)) := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  have shortn := short60 ai aj pair le_rfl
    (fun k l h => False.elim (by omega)) (fun k l h => False.elim (by omega)) side
  obtain ⟨v,x,y,w,tv,vn,ax,pat,eq,rest⟩ := lastCross93 (tr.le.trans rn) pre many shortn
  have vr : v < r := by
    by_contra! bad
    have alt := short60 ai aj pair vn.le
      (fun k l h => ri _ (bad.trans l) h) (fun k l h => rj _ (bad.trans l) h) side
    unfold span at eq alt
    rcases ax with u|u
    · rw [u] at eq
      omega
    rw [u,(opp_facts d).2] at eq
    omega
  have q := ry
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  have paid := both_runs39 rn le_rfl kick rj ne pair

  by_cases late : v < lastIdle s n i
  · have finish (bound : 546 ≤ excess39 s n) : 546 ≤ excess39 s n ∧
        (584 ≤ excess39 s n ∨ 141 ≤ surplusH s n ∨
          (546 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+108 ≤ span s n x + lastIdle s n x)) := by
      obtain ⟨bi,bj⟩ := crossingWidth100 pat eq side ax
      have each (z : D) (age : v < lastIdle s n z) (width : 2*surplusH s v - 2 ≤ span s v z) :
          (n:ℤ)+108 ≤ span s n z + lastIdle s n z := by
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
      have first := (prices138Q initial p pre ry bound).1
      unfold excess39
      unfold surplusH at q q1 q2 age first
      omega
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    have terms := terms138Q initial p pre ry bound pat.1 hit
    have width := reserve138Q initial p pre ry bound hit
    have hb := uninterrupted ancient.le tv
    have he := height_mono s (opp y) tv
    have hc := height_mono s w tv
    have ha := rate_from s x tv
    have low := repeat50 pat tv eq ancient.le
    dsimp only [Lines138Q,flank71O] at terms
    have level : 415 ≤ 2*(v:ℤ)+2*surplusH s v+3 := by omega
    have cut := cut138Q pat eq (q.trans q1) (by omega) (by omega) (by omega)
    have out := twoDates138Q pat ax side ne ai aj pair old late many (q.trans q1) eq level (by omega) cut
    omega
  have mid := (between138Q initial p pre ry bound many ai aj ne pair old side pat eq tv vr ax rest (le_of_not_gt late))

  exact ⟨by have := mid.1;omega,mid.2.imp_right Or.inl⟩

theorem haul138Q (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (ry : 55 ≤ surplusH s t)
    (bound : 28 ≤ surplusH s (lastIdle s t (opp a)) ∧
      ∀ d, 26 ≤ bonus_width s (lastIdle s t (opp a)) d)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    546 ≤ excess39 s n ∧ (584 ≤ excess39 s n ∨ 141 ≤ surplusH s n ∨
      (546 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+108 ≤ span s n x + lastIdle s n x)) := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair138Q (d:=right i) init p pre ry bound many ne ai aj pair e (.inl ⟨rfl,rfl⟩))
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair138Q init p pre ry bound many ne.symm aj ai (fun x h => (pair x h).symm) e side)

#print axioms pair138Q
#print axioms haul138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rim130.lean

```lean
import Split126

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

/- Points in the central part of a stopped initial axis are already
next to an unblocked neighbour of the origin. -/
set_option maxHeartbeats 1400000 in
theorem central130 (p : V) (pos : bonus d = 1) (eq : height d p = 0)
    (l : height (left d) p ≤ 3) (r : height (right d) p ≤ 3) :
    ∃ q ∈ nbrs origin, height d q = -1 ∧ p ∈ nbrs q := by
  rcases p with ⟨x,y,b⟩
  fin_cases d <;> try contradiction
  all_goals
    fin_cases b
    all_goals
      simp [height,sgn,value,left,right,X,Y,Z,bit,origin,nbrs] at eq l r ⊢
      omega

theorem start130 (pos : bonus d = 1) :
    ∃ q ∈ nbrs origin, height d q = 1 := by
  fin_cases d <;> first | contradiction | decide

/-- Restarting from the original line requires reaching at least
four units along one of the two neighbouring axes. -/
theorem open130 (pos : bonus d = 1) (on : active s k d)
    (old : H s k d = 0) (late : 3 ≤ k) :
    4 ≤ H s k (left d) ∨ 4 ≤ H s k (right d) := by
  by_contra! bad
  obtain ⟨y,hy,ey⟩ := peak_witness (height d) s (k+1)
  change height d y = H s (k+1) d at ey
  unfold active at on
  have no : y ∉ burn s k := by
    intro h
    have l : height d y ≤ H s k d := peak_lb _ h
    omega
  have hy' := hy
  rw [burn_step] at hy'
  obtain ⟨p,hp,link⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp hy').resolve_left no)).1
  have l : height d p ≤ H s k d := peak_lb _ hp
  have L : height (left d) p ≤ H s k (left d) := peak_lb _ hp
  have R : height (right d) p ≤ H s k (right d) := peak_lb _ hp
  have inc := (local_step d link).1
  obtain ⟨q,hq,eq,adj⟩ := central130 p pos (by omega) (by omega) (by omega)
  obtain ⟨x,hx,ex⟩ := start130 pos
  have blocked : x ∈ walls s 1 := by
    apply (spread (origin_burn s 0) hx).resolve_left
    intro h
    have l' : height d x ≤ H s k d := peak_lb _ (burn_mono s (show 1 ≤ k by omega) h)
    omega
  have first : q ∈ burn s 1 := by
    apply (spread (origin_burn s 0) hq).resolve_right
    intro w
    have same := card_le_one.mp (walls_card s 1) _ blocked _ w
    rw [same] at ex
    omega
  have second : p ∈ burn s 2 := (spread first adj).resolve_right fun w =>
    disjoint_left.mp (burn_free s k) hp (walls_mono s (by omega) w)
  have third : y ∈ burn s 3 := (spread second link).resolve_right fun w =>
    disjoint_left.mp (burn_free s (k+1)) hy (walls_mono s (by omega) w)
  exact no (burn_mono s late third)

#print axioms central130
#print axioms open130


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rare130.lean

```lean
import Rim130

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem exclude130 (tr : Transfer98S s k v r w t d a e i b) :
    19 ≤ surplusH s t := by
  by_contra! bad
  have low : surplusH s t ≤ 18 := by omega
  obtain ⟨_,k4,_,_,bd,_⟩ := rare119Q tr low
  have gap := (narrow119Q tr low).1
  obtain ⟨_,_,fd,fa⟩ := balance119Q tr gap
  have h := (relabel115Q tr).1
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have bound := rim111Q h prior
  have price := weight119Q tr
  have m := bonus_upper s k i
  have m' := bonus_upper s k b
  have ba := (sign_pattern h.shape).1
  have bb := (sign_pattern h.shape).2.1
  have lo := lower119Q h g.pos
  have heightC : H s k d = 0 := by omega
  have endb : H s k b ≤ 3 := by omega
  have walk := open130 bd h.middle heightC (by omega)
  rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

#print axioms exclude130


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Line131.lean

```lean
import Rare130

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

set_option maxHeartbeats 3200000 in
theorem pin131 {p q : V} (h : sides d a e)
    (ep : height d p = 1-bonus d) (eq : height d q ≤ 1-bonus d)
    (same : height a p = height a q) (other : height (opp e) q ≤ height a p) : p = q := by
  rcases p with ⟨x,y,b⟩
  rcases q with ⟨z,w,c⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d
  all_goals
    norm_num [opp,bonus,height,sgn,value,left,right,X,Y,Z,bit] at ep eq same other ⊢
    omega

theorem centre131 {p : V} (neg : bonus d = 0) (ed : height d p = 1)
    (l : height (left d) p ≤ 2) (r : height (right d) p ≤ 2) :
    p ∈ nbrs origin := by
  rcases p with ⟨x,y,b⟩
  fin_cases d <;> try contradiction
  all_goals
    fin_cases b
    all_goals
      simp [height,sgn,value,left,right,X,Y,Z,bit,origin,nbrs] at ed l r ⊢
      omega

#print axioms pin131
#print axioms centre131


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Initial131.lean

```lean
import Line131

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem near131 {p : V} (late : 3 ≤ k) (old : H s k d = 1-bonus d)
    (hp : p ∈ burn s k) (ep : height d p = 1-bonus d)
    (l : height (left d) p ≤ 2+bonus d) (r : height (right d) p ≤ 2+bonus d) :
    p ∈ burn s 2 := by
  rcases (show bonus d=0 ∨ bonus d=1 by unfold bonus;split <;> decide) with neg|pos
  · have link := centre131 neg (p:=p) (by omega) (by omega) (by omega)
    have first : p ∈ burn s 1 := (spread (origin_burn s 0) link).resolve_right fun w =>
      disjoint_left.mp (burn_free s k) hp (walls_mono s (by omega) w)
    exact burn_mono s (by decide : 1≤2) first
  obtain ⟨q,hq,eq,adj⟩ := central130 p pos (by omega) (by omega) (by omega)
  obtain ⟨x,hx,ex⟩ := start130 pos
  have blocked : x ∈ walls s 1 := by
    apply (spread (origin_burn s 0) hx).resolve_left
    intro h
    have l' : height d x ≤ H s k d := peak_lb _ (burn_mono s (show 1 ≤ k by omega) h)
    omega
  have first : q ∈ burn s 1 := by
    apply (spread (origin_burn s 0) hq).resolve_right
    intro w
    have same := card_le_one.mp (walls_card s 1) _ blocked _ w
    rw [same] at ex
    omega
  have second : p ∈ burn s 2 := (spread first adj).resolve_right fun w =>
    disjoint_left.mp (burn_free s k) hp (walls_mono s (by omega) w)
  exact second

theorem early131 {p : V} (h : sides d a e) (late : 3 ≤ k)
    (old : H s k d = 1-bonus d) (fast : H s k a = (k:ℤ)-1)
    (small : H s k e ≤ 2+bonus d)
    (hp : p ∈ burn s k) (ep : height d p = 1-bonus d) :
    p ∈ burn s (k-1) := by
  have cap : height a p ≤ H s k a := peak_lb _ hp
  have edge : height e p ≤ H s k e := peak_lb _ hp
  by_cases neg : height a p < 0
  · refine burn_mono s (show 2 ≤ k-1 by omega) (near131 late old hp ep ?_ ?_)
    all_goals
      have b0 : 0 ≤ bonus d := by unfold bonus;split <;> decide
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have prev : H s (k-1) a = (k:ℤ)-1 := by
    have back : k-1+1 = k := by omega
    have grow := height_change s (k-1) a
    rw [back] at grow
    have step := height_rate s (k-1) a
    by_contra bad
    have act : active s (k-1) a := by unfold active;rw [back];omega
    have ph := move_parity act
    omega
  let j := (height a p).toNat
  have start : (j:ℤ) = height a p := by unfold j;omega
  have jk : j ≤ k-1 := by omega
  have lower := rate_from s a jk
  have upper := height_rate s j a
  obtain ⟨q,hq,eq⟩ := peak_witness (height a) s j
  change height a q = H s j a at eq
  have first := burn_mono s (show j≤k by omega) hq
  have bound : height d q ≤ H s k d := peak_lb _ first
  have other : height (opp e) q ≤ H s j (opp e) := peak_lb _ hq
  have other' := height_rate s j (opp e)
  have same := pin131 (q:=q) h ep (by omega) (by omega) (by omega)
  rw [same]
  exact burn_mono s jk hq

#print axioms early131


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Block131.lean

```lean
import Initial131

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem block131 (h : sides d a e) (late : 3 ≤ k)
    (old : H s k d = 1-bonus d) (fast : H s k a = (k:ℤ)-1)
    (small : H s k e ≤ 2+bonus d) : ¬ active s k d := by
  intro on
  obtain ⟨y,hy,ey⟩ := peak_witness (height d) s (k+1)
  change height d y = H s (k+1) d at ey
  unfold active at on
  have no : y ∉ burn s k := by
    intro h
    have l : height d y ≤ H s k d := peak_lb _ h
    omega
  have hy' := hy
  rw [burn_step] at hy'
  obtain ⟨p,hp,link⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp hy').resolve_left no)).1
  have l : height d p ≤ H s k d := peak_lb _ hp
  have inc := (local_step d link).1
  have before := early131 h late old fast small hp (by omega)
  apply no
  have step := spread before link
  rw [show k-1+1=k by omega] at step
  exact step.resolve_right fun w =>
    disjoint_left.mp (burn_free s (k+1)) hy (walls_mono s (by omega) w)

theorem gap131 (tr : Transfer98S s k v r w t d a e i b) :
    6 ≤ (w:ℤ)-v-tick94 v i-tick94 w i := by
  have big := (wide119Q tr).2.2
  have comp := compression118Q tr
  have tw : 0 ≤ tick94 w i := by unfold tick94;omega
  have par : ((w:ℤ)-v-tick94 v i-tick94 w i)%2 = 0 := by unfold tick94;omega
  by_contra! small
  have h := (relabel115Q tr).1
  have g := tr.old.gate
  have x := height_rate s k (opp b)
  have y := height_rate s k (opp d)
  have pos := slackPos105O h (fourHigh93 (fun n l => g.prior n (by have := g.gap;omega)) g.pos)
  have gap : (w:ℤ)-v-tick94 v i-tick94 w i = 4 := by omega
  obtain ⟨_,_,fd,fa⟩ := balance119Q tr gap
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have bound := rim111Q h prior
  have price := weight119Q tr
  have m := bonus_upper s k i
  have m' := bonus_upper s k b
  have ba := (sign_pattern h.shape).1
  have bb := (sign_pattern h.shape).2.1
  have lo := lower119Q h g.pos
  have heightC : H s k d = 1-bonus d := by omega
  have endb : H s k b ≤ 2+bonus d := by omega
  exact block131 h.shape (by omega) heightC fa endb h.middle

#print axioms gap131


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Calendar132.lean

```lean
import Block131

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem calendar132 (tr : Transfer98S s k v r w t d a e a e)
    (low : surplusH s t ≤ 19) :
    (w:ℤ)-v-tick94 v a-tick94 w a = 6 ∧
    (k = 5 ∧ bonus d = 1 ∧ high s k = 21) := by
  have low2 := gap131 tr
  have kv := tr.old.start
  have kk := (gap120 tr).2.2
  have late := after119Q tr
  have c := clock124 tr
  have g := tr.old.gate
  have highK := fourHigh93 (s:=s) (n:=k) (fun n l => g.prior n (by have := g.gap;omega)) g.pos
  have charge := transfer123 tr
  have ba := (sign_pattern g.old.shape).1
  have alt := (sign_pattern g.old.shape).2.2.2.2.2
  unfold tick94 surplusH at *
  omega

#print axioms calendar132


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Shape132.lean

```lean
import Calendar132

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

set_option maxHeartbeats 1400000 in
theorem shape132 (tr : Transfer98S s k v r w t d a e a e) (low : surplusH s t ≤ 19) :
    k=5 ∧ bonus d=1 ∧ high s k = 21 ∧ ((H s k a=3 ∧ H s k e=2 ∧ H s k d=1 ∧
    H s k (opp a)=5 ∧ H s k (opp e)=5 ∧ H s k (opp d)=5) ∨
    (H s k a=5 ∧ H s k e=2 ∧ H s k d=3 ∧ H s k (opp a)=3 ∧ H s k (opp e)=5 ∧ H s k (opp d)=3)) := by
  obtain ⟨gap,k5,bd,total⟩ := calendar132 tr low
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have h := g.old
  have p := move_parity h.middle
  have q := move_parity h.outerL
  have j := move_parity h.outerR
  have m := move_parity h.single
  have x := height_rate s k (opp e)
  have y := height_rate s k (opp d)
  have z := height_rate s k (opp a)
  have a₀ := height_rate s k a
  have b₀ := height_rate s k e
  have lo := lower119Q h g.pos
  have wide := wide119Q tr
  have wid := width96 prior d
  have comp := compression118Q tr
  have score := (relabel115Q tr).2.2
  have bank := bank93 s t
  have one := rim111Q h prior
  have two := rim111Q (flipFork96 h) prior
  have ma : 2*M s k a - bonus a ≤ H s k a := short_step _ _ _
  have me : 2*M s k e - bonus e ≤ H s k e := short_step _ _ _
  have ma' := bonus_upper s k a
  have me' := bonus_upper s k e
  have price := weight119Q tr
  have ⟨aa,bb,_,_,_,alt⟩ := sign_pattern h.shape
  have sum := side_high s k h.shape
  unfold score94 at score
  unfold span at wide wid comp
  have witness : H s k d = 1 ∨ H s k d = 3 := by omega
  rcases witness with v1|v1 <;> omega

#print axioms shape132


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Arms132.lean

```lean
import Block131

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

def Outside132 (d a : D) (p : V) : Prop := 3 ≤ height d p ∨ 3 ≤ height a p

instance (d a : D) (p : V) : Decidable (Outside132 d a p) := by unfold Outside132;infer_instance

def Arms132 (d a : D) (x u v p q i j m l : V) : Prop :=
  u ∈ nbrs origin ∧ v ∈ nbrs origin ∧ x ≠ u ∧ x ≠ v ∧
  p ∈ nbrs u ∧ q ∈ nbrs v ∧ i ∈ nbrs p ∧ j ∈ nbrs p ∧ m ∈ nbrs q ∧ l ∈ nbrs q ∧
  Outside132 d a i ∧ Outside132 d a j ∧ Outside132 d a m ∧ Outside132 d a l ∧
  3 ≤ (#{x,p,q} : ℕ) ∧ 4 ≤ (#{x,p,m,l} : ℕ) ∧ 4 ≤ (#{x,q,i,j} : ℕ) ∧ 4 ≤ (#{x,i,j,m} : ℕ)

set_option maxHeartbeats 3000000 in
theorem arms132 {x : V} (pair : (d=3 ∧ a=4) ∨ (d=3 ∧ a=5) ∨ (d=4 ∧ a=5))
    (old : x ∈ nbrs origin) :
    ∃ u v p q i j m l, Arms132 d a x u v p q i j m l := by
  simp [origin,nbrs] at old
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases old with rfl|rfl|rfl
  · exact ⟨(-1,0,1),(0,-1,1),(-1,1,0),(1,-1,0),(-2,1,1),(-1,1,1),(1,-2,1),(1,-1,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(0,0,1),(0,-1,1),(1,0,0),(1,-1,0),(1,0,1),(1,-1,1),(1,-2,1),(1,-1,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(0,0,1),(-1,0,1),(1,0,0),(-1,1,0),(1,-1,1),(1,0,1),(-2,1,1),(-1,1,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(-1,0,1),(0,-1,1),(-1,0,0),(0,-1,0),(-2,0,1),(-1,-1,1),(0,-2,1),(-1,-1,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(0,0,1),(0,-1,1),(1,0,0),(0,-1,0),(1,-1,1),(1,0,1),(0,-2,1),(-1,-1,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(0,0,1),(-1,0,1),(1,0,0),(-1,0,0),(1,-1,1),(1,0,1),(-1,-1,1),(-2,0,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(-1,0,1),(0,-1,1),(-1,0,0),(0,-1,0),(-2,0,1),(-1,-1,1),(0,-2,1),(-1,-1,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(0,0,1),(0,-1,1),(0,1,0),(0,-1,0),(-1,1,1),(0,1,1),(0,-2,1),(-1,-1,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩
  · exact ⟨(0,0,1),(-1,0,1),(0,1,0),(-1,0,0),(-1,1,1),(0,1,1),(-1,-1,1),(-2,0,1),by unfold Arms132;repeat' first | apply And.intro | decide⟩

#print axioms arms132


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fan132.lean

```lean
import Arms132

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem fan132 {x : V} (pair : (d=3 ∧ a=4) ∨ (d=3 ∧ a=5) ∨ (d=4 ∧ a=5))
    (old : x ∈ nbrs origin) (wall : x ∈ walls s 1) :
    3 ≤ H s 3 d ∨ 3 ≤ H s 3 a := by
  by_contra! short
  obtain ⟨u,v,p,q,i,j,m,l,ou,ov,xu,xv,up,vq,pi,pj,qm,ql,oi,oj,om,ol,first,f,g,h⟩ :=
    arms132 pair old
  have step (z : V) (o : z ∈ nbrs origin) (ne : x ≠ z) : z ∈ burn s 1 :=
    (spread (origin_burn s 0) o).resolve_right fun w =>
      ne (card_le_one.mp (walls_card s 1) _ wall _ w)
  have stop {y z : V} (fire : y ∈ burn s 2) (next : z ∈ nbrs y) (bad : Outside132 d a z) :
      z ∈ walls s 3 := by
    apply (spread fire next).resolve_left
    intro on
    have m1 : height d z ≤ H s 3 d := peak_lb _ on
    have m2 : height a z ≤ H s 3 a := peak_lb _ on
    unfold Outside132 at bad
    omega
  have w2 := walls_mono s (show 1≤2 by decide) wall
  have w3 := walls_mono s (show 1≤3 by decide) wall
  have deny {y z w : V} (hy : y ∈ walls s 3) (hz : z ∈ walls s 3) (hw : w ∈ walls s 3)
      (count : 4 ≤ (#{x,y,z,w} : ℕ)) : False := by
    have sub : ({x,y,z,w} : Finset V) ⊆ walls s 3 := by
      intro k h'
      simp only [mem_insert,mem_singleton] at h'
      rcases h' with rfl|rfl|rfl|rfl <;> assumption
    exact (by decide : ¬4≤3) (count.trans ((card_le_card sub).trans (walls_card s 3)))
  rcases spread (step u ou xu) up with bp|wp <;> rcases spread (step v ov xv) vq with bq|wq
  · exact deny (stop bp pi oi) (stop bp pj oj) (stop bq qm om) h
  · exact deny (walls_mono s (by decide) wq) (stop bp pi oi) (stop bp pj oj) g
  · exact deny (walls_mono s (by decide) wp) (stop bq qm om) (stop bq ql ol) f
  have sub : ({x,p,q} : Finset V) ⊆ walls s 2 := by
    intro k h'
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl|rfl <;> assumption
  exact (by decide : ¬3≤2) (first.trans ((card_le_card sub).trans (walls_card s 2)))

#print axioms fan132


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Start132.lean

```lean
import Block131

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem centre132 {p : V} (neg : bonus d = 1) (ed : height d p = 1)
    (l : height (left d) p ≤ 2) (r : height (right d) p ≤ 2) :
    p ∈ nbrs origin := by
  rcases p with ⟨x,y,b⟩
  fin_cases d <;> try contradiction
  all_goals
    fin_cases b
    all_goals
      simp [height,sgn,value,left,right,X,Y,Z,bit,origin,nbrs] at ed l r ⊢
      omega

theorem short132 (h : sides d a e) (pos : bonus d = 1)
    (dd : H s 5 d = 1) (aa : H s 5 a ≤ 3) (ee : H s 5 e ≤ 3) :
    H s 3 d = 1 := by
  have last := height_mono s d (show 3 ≤ 5 by decide)
  have at4 := height_mono s d (show 4 ≤ 5 by decide)
  have low := h_lo s 3 d
  have low' := height_mono s d (show 3 ≤ 4 by decide)
  by_contra bad
  have zero : H s 3 d=0 := by omega
  have zero' : H s 4 d=0 := by
    by_contra wrong
    have step : active s 3 d := by change H s 3 d < H s 4 d;omega
    have p := move_parity step
    omega
  have step : active s 4 d := by change H s 4 d < H s 5 d;omega
  have axis := open130 pos step zero' (by decide)
  have am := height_mono s a (show 4 ≤ 5 by decide)
  have em := height_mono s e (show 4 ≤ 5 by decide)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

#print axioms short132


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Third132.lean

```lean
import Fan132
import Start132

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem trident132 (h : sides d a e) (pos : bonus d=1)
    (total : high s 1 ≤ 5) :
    3 ≤ H s 3 (opp d) ∨ 3 ≤ H s 3 e := by
  have begin (i : D) (l : bonus i=0) : 1 ≤ H s 1 i :=
    minus_one s i (by fin_cases i <;> first | contradiction | decide)
  have x := begin a (by have := (sign_pattern h).1;omega)
  have y := begin e (by have := (sign_pattern h).2.1;omega)
  have z := begin (opp d) (by have := (sign_pattern h).2.2.1;omega)
  have wall : ∃ v ∈ nbrs origin, v ∈ walls s 1 := by
    by_contra! bad
    have move (i : D) (l : bonus i=1) : 1 ≤ H s 1 i := by
      obtain ⟨v,hv,h1⟩ := start130 l
      have b : v ∈ burn s 1 := (spread (origin_burn s 0) hv).resolve_right (bad _ hv)
      rw [←h1]; exact peak_lb _ b
    have l := move d pos
    have r := move (opp a) (by have := (sign_pattern h).2.2.2.1;omega)
    have m := move (opp e) (by have := (sign_pattern h).2.2.2.2.1;omega)
    rw [side_high s 1 h] at total
    omega
  obtain ⟨v,first,loss⟩ := wall
  have pair : ((opp d=3 ∧ e=4) ∨ (opp d=3 ∧ e=5) ∨ (opp d=4 ∧ e=5)) ∨
      ((e=3 ∧ opp d=4) ∨ (e=3 ∧ opp d=5) ∨ (e=4 ∧ opp d=5)) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> first | contradiction | decide
  rcases pair with l|r
  · exact fan132 l first loss
  exact (fan132 r first loss).symm

theorem line132 {p : V} (neg : bonus b=0) (ep : height b p=2) :
    2 ≤ height (left b) p ∨ 2 ≤ height (right b) p := by
  rcases p with ⟨x,y,j⟩
  fin_cases b <;> try contradiction
  all_goals
    fin_cases j
    all_goals
      simp [height,sgn,value,left,right,X,Y,Z,bit] at ep ⊢
      omega

#print axioms trident132
#print axioms line132


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Short133.lean

```lean
import Third132

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem shrink133 (h : sides d a e) (pos : bonus d=1)
    (total : high s 3 ≤ 13)
    (aa : H s 5 a = 5) (ee : H s 5 e=2) (dd : H s 5 d=3)
    (ao : H s 5 (opp a)=3) (eo : H s 5 (opp e)=5)
    (fast : 3 ≤ H s 3 (opp d)) :
    H s 3 e = 1 ∧ H s 3 d ≤ 2 ∧ H s 3 (opp a) ≤ 2 := by
  have ae := rate_from s a (show 3 ≤ 5 by decide)
  have be := rate_from s (opp e) (show 3 ≤ 5 by decide)
  have de := rate_from s d (show 3 ≤ 5 by decide)
  have re := rate_from s (opp a) (show 3 ≤ 5 by decide)
  have side : sides e (opp a) d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have sign : bonus e=0 := by have := (sign_pattern h).2.1;omega
  have em := height_mono s e (show 3 ≤ 5 by decide)
  have em' := height_mono s e (show 1 ≤ 3 by decide)
  have neg := minus_one s e (by fin_cases e <;> first | contradiction | decide)
  rw [side_high s 3 h] at total
  by_cases two : H s 3 e = 2
  · obtain ⟨p,hp,ep⟩ := peak_witness (height e) s 3
    change height e p = H s 3 e at ep
    have x : height d p ≤ H s 3 d := peak_lb _ hp
    have y : height (opp a) p ≤ H s 3 (opp a) := peak_lb _ hp
    have up : 2 ≤ height (opp a) p ∨ 2 ≤ height d p := by
      have run := line132 (p:=p) sign (by omega)
      rcases side with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> omega
    omega
  omega

#print axioms shrink133


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Slow133.lean

```lean
import Short133

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem slow133 (h : sides d a e) (pos : bonus d=1)
    (ee : H s 5 e=2) (one : H s 3 e=1)
    (leftLow : H s 3 d ≤ 2) (rightLow : H s 3 (opp a) ≤ 2) : False := by
  have side : sides e (opp a) d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have sign : bonus e=0 := by have := (sign_pattern h).2.1;omega
  have four : H s 4 e = 2 := by
    have after := height_mono s e (show 4≤5 by decide)
    have before := height_mono s e (show 3≤4 by decide)
    by_contra bad
    have step : active s 4 e := by change H s 4 e < H s 5 e;omega
    have := move_parity step
    omega
  obtain ⟨y,hy,ey⟩ := peak_witness (height e) s 4
  change height e y = H s 4 e at ey
  have no : y ∉ burn s 3 := by
    intro y3
    have cap : height e y ≤ H s 3 e := peak_lb _ y3
    omega
  have hy' := hy
  rw [show burn s 4 = _ from burn_step s 3] at hy'
  obtain ⟨p,hp,link⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp hy').resolve_left no)).1
  have l : height e p ≤ H s 3 e := peak_lb _ hp
  have x : height d p ≤ H s 3 d := peak_lb _ hp
  have z : height (opp a) p ≤ H s 3 (opp a) := peak_lb _ hp
  have inc := (local_step e link).1
  have adj : p ∈ nbrs origin := by
    apply centre131 sign (by omega)
    all_goals rcases side with ⟨l1,r1⟩|⟨l1,r1⟩ <;> simp only [←l1,←r1] <;> omega
  have first : p ∈ burn s 1 := (spread (origin_burn s 0) adj).resolve_right fun w =>
    disjoint_left.mp (burn_free s 3) hp (walls_mono s (by decide) w)
  have second : y ∈ burn s 2 := (spread first link).resolve_right fun w =>
    disjoint_left.mp (burn_free s 4) hy (walls_mono s (by decide) w)
  exact no (burn_mono s (by decide) second)

#print axioms slow133


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Twenty133.lean

```lean
import Shape132
import Slow133

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem next133 (tr : Transfer98S s k v r w t d a e i b) :
    20 ≤ surplusH s t := by
  by_contra! bad
  obtain ⟨leftEq,rightEq,_⟩ := local124 tr (by omega)
  subst i b
  obtain ⟨rfl,pos,amount,alt⟩ := shape132 tr (by omega)
  have g := tr.old.gate
  have h := g.old.shape
  have prior : priorFour93 s 5 := fun n l => g.prior n (by have := g.gap;omega)
  have sum3 : high s 3 ≤ 13 := by
    have x := over_span (s:=s) (show 3≤5 by decide) 4 (fun j _ e => prior j e)
    omega
  have sum1 : high s 1 ≤ 5 := by
    have x := over_span (s:=s) (show 1≤5 by decide) 4 (fun j _ e => prior j e)
    omega
  rcases alt with ⟨aa,ee,dd,ao,eo,f⟩|⟨aa,ee,dd,ao,eo,_⟩
  · have early := short132 h pos dd (by omega) (by omega)
    have x := rate_from s (opp a) (show 3 ≤ 5 by decide)
    have y := rate_from s (opp e) (show 3 ≤ 5 by decide)
    have z := rate_from s (opp d) (show 3 ≤ 5 by decide)
    have minus (b : D) (bb : bonus b=0) : 1 ≤ H s 1 b :=
      minus_one s b (by fin_cases b <;> first | contradiction | decide)
    have startA := minus a (by have := (sign_pattern h).1;omega)
    have startE := minus e (by have := (sign_pattern h).2.1;omega)
    have am := height_mono s a (show 1≤3 by decide)
    have em := height_mono s e (show 1≤3 by decide)
    rw [side_high s 3 h] at sum3
    obtain ⟨p,hp,ep⟩ := peak_witness (height d) s 3
    change height d p = H s 3 d at ep
    have a3 : height a p ≤ H s 3 a := peak_lb _ hp
    have e3 : height e p ≤ H s 3 e := peak_lb _ hp
    have adj : p ∈ nbrs origin := by
      apply centre132 pos (by omega)
      all_goals rcases h with ⟨l,r⟩|⟨l,r⟩ <;> simp only [←l,←r] <;> omega
    have first : p ∈ burn s 1 := (spread (origin_burn s 0) adj).resolve_right fun w =>
      disjoint_left.mp (burn_free s 3) hp (walls_mono s (by decide) w)
    have d1 : height d p ≤ H s 1 d := peak_lb _ first
    have x' := rate_from s (opp a) (show 1≤5 by decide)
    have y' := rate_from s (opp e) (show 1≤5 by decide)
    have z' := rate_from s (opp d) (show 1≤5 by decide)
    rw [side_high s 1 h] at sum1
    omega
  have fast := trident132 h pos sum1
  have small := height_mono s e (show 3≤5 by decide)
  obtain ⟨one,l,r1⟩ := shrink133 h pos sum3 aa ee dd ao eo (by omega)
  exact slow133 h pos ee one l r1

#print axioms next133


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late131O.lean

```lean
import Split130O
import Rare130
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {b c i j : D}

theorem late131O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) (small : surplusH s t ≤ 25)
    (mt : m ≤ t) (wm : w ≤ m) (run : ∀ n, w ≤ n → n < m → active s n (opp c))
    (off : ¬active s m (opp c)) :
    k=5 ∧ v=6 ∧ w=12 ∧ m=22 ∧ t=22 ∧ bonus d=1 ∧
      H s k (opp d)=5 ∧ H s k d=1 ∧ H s k (opp b)=5 ∧ H s k (opp c)=5 ∧
      score94 s k d b c = 1 := by
  have g := tr.old.gate
  have kv := tr.old.start
  have h := (relabel115Q tr).1
  have big := fourHigh93 (s:=s) (n:=k) (fun j u => g.prior j (by have := g.gap;omega)) g.pos
  have bill := wingDate115Q tr wm run off
  have slack := slackPos105O h big
  have fast := height_rate s k (opp d)
  have dp := height_rate s k (opp b)
  have bp := height_rate s k (opp c)
  have signs := (sign_pattern h.shape).2.2.2.2.2
  have spare := sparePos94 s m
  have paidpos : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have cmp := clock124 tr
  have fee := thick120 tr
  have ⟨_,gap,kk⟩ := gap120 tr
  have floor := floor129O p tr tz low
  have lag := (lags129O tr i).2
  have bank := bank93 s t
  have width := (compression118Q tr).1
  have parity := move_parity h.single
  have same : score94 s k d a e = score94 s k d b c := by
    rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold score94 <;> omega
  have sg : 1 ≤ score94 s k d b c := by omega
  unfold lag107 span at gap lag
  unfold span at width
  unfold surplusH at small
  unfold tick94 at cmp bill fee width
  have narrow : m ≤ v+w+4 := by rcases cmp with q|q|q <;> omega
  have full : H s k (opp d) = k := by omega
  rw [side_high s k h.shape] at big
  unfold score94 at sg same ⊢
  have atLeast : 5 ≤ k := by omega
  rcases cmp with q|q|q <;> omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Line131O.lean

```lean
import Late131O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {b c i j : D}

theorem line131O (tr : Transfer98S s k v r w t d a e b c)
    (off : ¬active s t (opp c)) :
    M s k b + M s k c + M s v (opp b) + M s w d +
      M s t (opp c) + M s t (opp d) + 2 ≤
    (t:ℤ) + (front s t {opp d}).card := by
  have h := (relabel115Q tr).1.shape
  have bill := deposited115Q tr tr.before.le
  have eq : front s t {opp d} = front s t {opp c,opp d} := by
    apply restricted (by simp)
    intro j w q
    rw [mem_insert,mem_singleton] at w
    exact mem_singleton.mpr (w.resolve_left (fun e => off (e ▸ q)))
  have ne : opp c ≠ opp d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sum : mass s t {opp c,opp d} = M s t (opp c) + M s t (opp d) := by simp [mass,ne]
  have rear : rearTotal94O s k ≤ rearTotal94O s t :=
    sum_le_sum_of_subset (range_mono (by have := tr.old.gate.gap; omega : k ≤ t))
  have bank := bank93 s k
  have seen := seen_le s t
  unfold credit at bank bill
  rw [←eq,sum] at bill
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## No131O.lean

```lean
import Line131O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {b c i j : D}

set_option maxHeartbeats 1500000 in
theorem no131O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) (small : surplusH s t ≤ 25) :
    active s t (opp c) := by
  classical
  by_contra off
  have ex : ∃ m, w ≤ m ∧ ¬active s m (opp c) := ⟨t,tr.before.le,off⟩
  let m := Nat.find ex
  have mt : m ≤ t := Nat.find_min' ex ⟨tr.before.le,off⟩
  obtain ⟨wm,stop⟩ := (show w ≤ m ∧ ¬active s m (opp c) from Nat.find_spec ex)
  have run (n : ℕ) (l : w ≤ n) (r : n < m) : active s n (opp c) := by
    by_contra bad
    exact Nat.find_min ex r ⟨l,bad⟩
  obtain ⟨k5,v6,w12,m22,t22,bd,g5,d1,i5,c5,score⟩ := late131O p tr tz low small mt wm run stop
  have h := (relabel115Q tr).1.shape
  have line := line131O tr off
  have bg := height_run (s:=s) (d:=opp c) (show k ≤ t by omega) (by
    intro j l u
    rcases lt_or_ge j w with r|r
    · exact (tr.three _ l r).2.2
    exact run _ r (by omega))
  have gg := height_run (s:=s) (d:=opp d) (show k ≤ 21 by omega)
    (fun j l u => (range115Q tr l (by omega)).2)
  have gl := height_mono s (opp d) (show 21 ≤ t by omega)
  have db := height_run (s:=s) (d:=opp b) (show k ≤ v by omega)
    (fun j l u => ((relabel115Q tr).2.1 _ l u).2.2.1)
  have dd := height_run (s:=s) (d:=d) (show k ≤ w by omega)
    (fun j l u => (tr.three _ l u).1)
  have change := height_mono s d tr.before.le
  have x := bonus_upper s k b
  have y := bonus_upper s k c
  have a1 := bonus_upper s v (opp b)
  have a2 := bonus_upper s w d
  have b1 := bonus_upper s t (opp c)
  have b2 := bonus_upper s t (opp d)
  obtain ⟨bb,bc,bo,bi,bj,_⟩ := sign_pattern h
  have same (n : ℕ) : score94 s n d a e = score94 s n d b c := by
    rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold score94 <;> omega
  have high := score129O tr.old.gate
  rw [same,same] at high
  have pay : H s t (opp b) ≤ 18 := by
    unfold surplusH at small
    rw [side_high s t h] at small
    unfold score94 at high score
    omega
  have flank : sides (opp d) (opp b) (opp c) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s t flank
  have lim := height_change s t (opp b)
  unfold active at off
  rw [bo,bd] at cap
  unfold score94 at score
  have live : active s t (opp d) := by
    by_contra bad
    rw [oneQuiet96 s t _ bad,card_empty] at line
    omega
  have par := move_parity live
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Align131O.lean

```lean
import No131O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i : D}

theorem align131O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) (small : surplusH s t ≤ 25) :
    b=a ∧ c=e ∧ moves s t = {b,opp c,opp d} := by
  have live := no131O p tr tz low small
  have hit : opp c ∈ moves s t := mem_filter.mpr ⟨mem_univ _,live⟩
  have g := tr.old.gate
  have h := g.old.shape
  rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g.final with eq|eq
  · exact ⟨rfl,rfl,eq⟩
  all_goals
    exfalso
    rw [eq] at hit
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Valve131O.lean

```lean
import Align131O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i j : D}

theorem valve131O (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (tiny : surplusH s t ≤ 25) :
    surplusH s t + 4 ≤ surplusH s z := by
  by_contra! cost
  have low : surplusH s z - surplusH s t ≤ 3 := by omega
  obtain ⟨rfl,rfl,start⟩ := align131O p tr tz low tiny
  have g := tr.old.gate
  have kt := g.gap
  have side : sides (opp c) b (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have two := shield126 tr
  have qty := (floor119Q tr).2.2
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  have f : Hold110 s t z d b c := ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩
  have before := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have kv := tr.old.start
  have kk := (gap120 tr).2.2
  have used := usedPos118O tr f
  have bank := bank93 s t
  have tax := toll122O s z d b
  have rise := height_mono s c tz
  have slot : (2:ℤ) * (score94 s t d b c + 1 - 2*(credit s t univ-3)) ≤
      lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1 := by
    have q := score117O g f.start
    have ⟨old,axis⟩ := lags129O tr i
    have thick := thick120 tr
    have width := (compression118Q tr).1
    unfold lag107 at axis
    unfold tick94 at width thick
    unfold surplusH at tiny
    by_cases small : t ≤ w+v+2
    · have turn := turnCost120 p tr f (fun j h q => (range115Q tr h (by omega)).2)
      unfold lag107 tick94 at turn
      omega
    have age := rescue123O tr
    omega
  have pay := phase126O p tr f (m:=2) (by decide) (by simpa using slot)
  norm_num at pay
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rise132O.lean

```lean
import Valve131O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D} {P : ℤ}

theorem rise132O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tu : t ≤ u) (uz : u ≤ z)
    (run : ∀ j, t ≤ j → j < u → active s j a ∧ active s j (opp c))
    (price : 2 ≤ surplusH s u - surplusH s t)
    (arc : P ≤ surplusH s t + t - 2*(2*(t:ℤ)+bonus c-H s t a-H s t (opp c)-H s t (opp b)) - 1)
    (x : D) (low : P ≤ bonus_width s t x + 2) : P ≤ bonus_width s z x := by
  have wide : bonus_width s t x + (surplusH s u - surplusH s t) ≤ bonus_width s u x ∨
      P ≤ bonus_width s u x := by
    have allX : x=a ∨ x=opp a ∨ x=b ∨ x=opp b ∨ x=c ∨ x=opp c := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases x <;> decide
    have left := height_run (s:=s) (d:=a) tu (fun j l r => (run _ l r).1)
    have right := height_run (s:=s) (d:=opp c) tu (fun j l r => (run _ l r).2)
    have mx := height_mono s (opp a) tu
    have my := height_mono s c tu
    have middle := arc130O p h eq tu uz run
    unfold bonus_width surplusH span at middle ⊢
    rcases allX with l|l|l|l|l|l <;> rw [l] <;>
      (try simp only [(opp_facts a).2,(opp_facts b).2,(opp_facts c).2]) <;>
      (unfold surplusH at arc; omega)
  have rate := reserve_span s x uz (fun j l => p.clean j l.le)
  unfold bonus_width at low wide ⊢
  omega

theorem miss132O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tu : t < u) (uz : u ≤ z)
    (prior : priorFour93 s t)
    (run : ∀ j, t ≤ j → j < u → active s j a ∧ active s j (opp c))
    (miss : ¬active s u a) (cost : 5 ≤ extra s t a) :
    2 ≤ surplusH s u - surplusH s t := by
  obtain ⟨j,tj,ju,_,_,_,fee⟩ := endPrice111S h eq prior tu
    (fun k l => p.clean k (l.le.trans uz)) run miss
  have loss := positiveLoss96 s j u
  have gain : surplusH s t ≤ surplusH s j := by
    have span := over_span (s:=s) tj 3
      (fun j _ r => before_split s j (fun k l => p.clean k (by omega)))
    unfold surplusH
    omega
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Full132O.lean

```lean
import Rise132O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem full132O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tz : t ≤ z) (prior : priorFour93 s t)
    (fee : ∀ j, 5 ≤ extra s t j)
    (after : 2 ≤ surplusH s z-surplusH s t)
    (budget : 2*(2*(t:ℤ)+bonus c-H s t a-H s t (opp c)-H s t (opp b)) + 3 ≤ t)
    (x : D) :
    surplusH s t + 2 ≤ bonus_width s z x := by
  classical
  have price : surplusH s t + 2 ≤ bonus_width s t x + 2 := by
    have lower := width96 prior x
    unfold bonus_width surplusH
    omega
  by_cases on : ∀ j, t ≤ j → j ≤ z → active s j a ∧ active s j (opp c)
  · exact rise132O p h eq tz le_rfl (fun j l r => on j l r.le) after (by omega) x price
  have ex : ∃ j, t ≤ j ∧ j ≤ z ∧ ¬(active s j a ∧ active s j (opp c)) := by
    by_contra! all
    exact on all
  let u := Nat.find ex
  obtain ⟨tu,uz,miss⟩ : t ≤ u ∧ u ≤ z ∧ ¬ (active s u a ∧ active s u (opp c)) := Nat.find_spec ex
  have run (j : ℕ) (tj : t ≤ j) (ju : j < u) : active s j a ∧ active s j (opp c) := by
    by_contra bad
    exact Nat.find_min ex ju ⟨tj,ju.le.trans uz,bad⟩
  have late : t < u := by
    rcases tu.eq_or_lt with h|h
    · have left : a ∈ moves s t := by rw [eq]; simp
      have right : opp c ∈ moves s t := by rw [eq]; simp
      exact (miss (h ▸ And.intro (mem_filter.mp left).2 (mem_filter.mp right).2)).elim
    exact h
  refine rise132O p h eq tu uz run ?_ (by omega) x price
  by_cases left : active s u a
  · have side : sides (opp c) b (opp a) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
    have nextEq : moves s t = {opp c,b,opp (opp a)} := by
      rw [eq,(opp_facts a).2]; ext; simp; tauto
    refine miss132O p side nextEq late uz prior ?_ (fun hit => miss ⟨left,hit⟩) (fee _)
    rw [(opp_facts a).2]
    exact fun j l r => (run j l r).symm
  exact miss132O p h eq late uz prior run left (fee _)


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Plus132O.lean

```lean
import Full132O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem plus132O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s t ≤ 25) (x : D) :
    surplusH s t + 2 ≤ bonus_width s z x := by
  have g := tr.old.gate
  have kt := g.gap
  have after : 2 ≤ surplusH s z - surplusH s t := by have := valve131O p tr tz low; omega
  have fee (j : D) : 5 ≤ extra s t j := by
    have q := (lags129O tr j).1
    have live := thick120 tr
    have kv := tr.old.start
    have h := g.atK
    have bank := bank93 s t
    unfold tick94 at live
    unfold extra
    unfold lag107 span at q
    omega
  have budget : 2*score94 s t d a e + 3 ≤ (t:ℤ) := by
    have rise := score129O g
    have axis := (lags129O tr i).2
    have prior := width96 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) b
    have width := (compression118Q tr).1
    have kv := tr.old.start
    have wt := tr.before
    unfold lag107 at axis
    unfold tick94 at width
    omega
  unfold score94 at budget
  rcases g.final with left|mid
  · have side : sides a (opp e) d := by
      rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    exact full132O p side left tz g.prior fee after (by rw [(opp_facts e).2]; omega) x
  have side : sides a d (opp e) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  exact full132O p side (by rwa [(opp_facts e).2]) tz g.prior fee after
    (by rw [(opp_facts e).2,(sign_pattern g.old.shape).2.2.2.2.1]; omega) x


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Narrow133O.lean

```lean
import Plus132O
import Block131
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z : ℕ} {b c i : D}

theorem narrow133O (tr : Transfer98S s k v r w t d a e a e) (low : surplusH s t ≤ 19) :
    k=5 ∧ v=6 ∧ w=12 ∧ t=16 ∧ bonus d=1 ∧ surplusH s t=19 := by
  have kv := tr.old.start
  have kk := (gap120 tr).2.2
  have jump := gap131 tr
  have phases := clock124 tr
  have thick := thick120 tr
  have time := (transferClock99S tr (oriented113Q tr).1).2
  have bank := bank93 s t
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern tr.old.gate.old.shape
  unfold tick94 at jump phases thick time
  unfold surplusH at low ⊢
  rcases phases with h|h|h <;> omega

set_option maxHeartbeats 1200000 in
theorem profile133O (tr : Transfer98S s k v r w t d a e a e) (low : surplusH s t ≤ 19) :
    H s k (opp d)=5 ∧ H s k (opp e)=5 ∧ H s k (opp a)=5 ∧ 2 ≤ H s k e := by
  obtain ⟨k5,v6,w12,t16,bd,_⟩ := narrow133O tr low
  have g := tr.old.gate
  have prior : priorFour93 s k := fun j l => g.prior j (by omega)
  have h := g.old
  have pa := move_parity h.middle
  have pb := move_parity h.outerL
  have pc := move_parity h.outerR
  have pg := move_parity h.single
  have big := fourHigh93 prior g.pos
  have top := high127O tr
  have bank := bank93 s t
  have a1 := height_rate s k (opp a)
  have a2 := height_rate s k (opp e)
  have a3 := height_rate s k (opp d)
  have a4 := h_lo s k d
  have rise := width125O tr
  have wide := wide119Q tr
  have edge := (compression118Q tr).2
  have r1 := tight119Q h prior
  have r2 := tight119Q (flipFork96 h) prior
  have score := g.atK
  have a0 := width96 prior d
  unfold score94 at score
  unfold tick94 at rise edge
  unfold span at wide a0
  unfold surplusH at low
  rw [side_high s k h.shape] at big top
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Width133O.lean

```lean
import Narrow133O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z : ℕ} {b c i : D}

theorem width133O (tr : Transfer98S s k v r w t d a e a e)
    (low : surplusH s t ≤ 19) (x : D) :
    21 ≤ bonus_width s t x := by
  obtain ⟨k5,v6,w12,t16,bd,eq⟩ := narrow133O tr low
  obtain ⟨g5,b5,d5,e2⟩ := profile133O tr low
  have h := tr.old.gate.old
  have mark := mark125 tr
  have a1 := height_mono s a (show w+1 ≤ t by omega)
  have e1 := height_mono s e (show k ≤ t by omega)
  have d1 := height_mono s d tr.before.le
  have age := height_run (s:=s) (d:=opp a) tr.old.start.le
    (fun j l r => (tr.old.held _ l r).2.2.1)
  have step := height_run (s:=s) (d:=d) (show k ≤ w by omega)
    (fun j l r => (tr.three _ l r).1)
  have live := height_run (s:=s) (d:=opp e) (show k ≤ t by omega)
    (fun j l r => (range115Q tr l (by omega)).1)
  have single := height_run (s:=s) (d:=opp d) (show k ≤ t by omega)
    (fun j l r => (range115Q tr l (by omega)).2)
  have old := h_lo s k d
  have jump := tr.onWing
  have later := height_mono s (opp a) (show w+1 ≤ t by omega)
  have load := loadD101S h tr.old.start (by omega) tr.old.held tr.three
    (tr.old.quiet _ le_rfl (by have := tr.old.gap; omega))
    (fourHigh93 (s:=s) (n:=k) (fun j u => tr.old.gate.prior _ (by omega)) tr.old.gate.pos)
    tr.old.gate.atK tr.onWing (oriented113Q tr).1
  have bank := bank93 s t
  have loss := positiveLoss96 s k w
  have choose := widthChoice119Q h.shape s t x
  unfold active at jump
  unfold tick94 at load mark
  unfold bonus_width
  unfold surplusH at eq
  unfold span at choose ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bonus133O.lean

```lean
import Width133O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem bonus133O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s t ≤ 21) (x : D) :
    24 ≤ bonus_width s z x := by
  obtain ⟨rfl,rfl,small⟩ := local124 tr low
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have eq : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have width := width96 g.prior x
  have floor := (floor119Q tr).2.2
  refine recover130O p tr tz small eq low x (by omega) ?_
  by_cases tiny : surplusH s t ≤ 19
  · have := width133O tr tiny x
    omega
  unfold bonus_width
  unfold surplusH at tiny
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split133O.lean

```lean
import Bonus133O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem reserve133O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    let n := lastIdle s t (opp a)
    26 ≤ surplusH s n ∧ ∀ d, 24 ≤ bonus_width s n d := by
  classical
  let n := lastIdle s t (opp a)
  obtain ⟨z,i,zn,cross⟩ := before121 p pre
  have nt : n < t := (run_order p pre).2.trans_le (idle_bounds s t a).1
  have ex : ∃ j, (moves s j).card < 4 := ⟨z,by have := cross.triple; omega⟩
  let y := Nat.find ex
  have prior : priorFour93 s y := fun j h => le_of_not_gt (Nat.find_min ex h)
  have yz : y ≤ z := Nat.find_min' ex (by have := cross.triple; omega)
  have cn : ∀ j < n, ¬splitAt s j := fun j h => pre j (h.trans nt)
  have qz := surplus121 cross
  have lift := surplus_before cn zn.le
  unfold n at lift
  obtain ⟨k,u,f,g,gate⟩ := gate94 prior (Nat.find_spec ex)
  obtain ⟨v,r,x,l,bill⟩ := rebound97S gate
  obtain ⟨w,tr⟩ := transfer98S bill
  have base (d : D) : surplusH s y ≤ bonus_width s n d := by
    have h := reserve_span s d (yz.trans zn.le) cn
    have z1 := width96 prior d
    unfold bonus_width surplusH n
    omega
  have yq := surplus_before cn (yz.trans zn.le)
  have floor := (floor119Q tr).2.2
  by_cases big : 26 ≤ surplusH s y
  · exact ⟨big.trans yq,fun d => le_trans (show 24 ≤ surplusH s y by omega) (base d)⟩
  have four := valve131O cross tr yz (by omega)
  have late (d : D) : bonus_width s z d ≤ bonus_width s n d := by
    have h := reserve_span s d zn.le cn
    unfold bonus_width n
    omega
  by_cases mid : 22 ≤ surplusH s y
  · refine ⟨by omega,fun d => le_trans ?_ (late d)⟩
    have charge := plus132O cross tr yz (by omega) d
    omega
  have seven := valve128O cross tr yz (by omega)
  have initial := exclude130 tr
  exact ⟨by omega,fun d => (bonus133O cross tr yz (by omega) d).trans (late d)⟩

theorem restart133O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    26 ≤ surplusH s (lastIdle s t (opp a)) :=
  (reserve133O p pre).1

theorem pattern133O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    51 ≤ surplusH s t := by
  obtain ⟨h,all⟩ := reserve133O p pre
  have := balance122 p pre 24 (by decide) (all a) (all b)
  omega

theorem split133O (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 51 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  exact pattern133O p prior

#print axioms split133O


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Local134O.lean

```lean
import Split133O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i j : D}

theorem local134O (tr : Transfer98S s k v r w t d a e i j)
    (small : surplusH s t ≤ 23) :
    i=a ∧ j=e ∧ t ≤ w+v+2 := by
  have jump := gap131 tr
  have g := tr.old.gate
  have kv := tr.old.start
  have cmp := clock124 tr
  have fee := thick120 tr
  have kk := (gap120 tr).2.2
  have wt := tr.before
  have early : t ≤ w+v+2 := by
    unfold tick94 at *
    unfold surplusH at small
    rcases cmp with m|m|m <;> omega
  have both := range115Q tr (show k ≤ t by have := g.gap;omega) early
  have ori := tr.old.orient
  have eq : moves s t = {a,opp e,opp d} := by
    apply g.final.resolve_right
    intro other
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [other] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  rcases ori with u|⟨rfl,rfl⟩
  · exact ⟨u.1,u.2,early⟩
  exfalso
  have hit : opp j ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.1⟩
  rw [eq] at hit
  rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide




end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Toll134O.lean

```lean
import Local134O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z : ℕ} {b c i : D}

theorem toll134O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) (low : surplusH s t ≤ 23) :
    score94 s k d a e = 1 ∧ score94 s t d a e = 2 := by
  have g := tr.old.gate
  have kt := g.gap
  have kv := tr.old.start
  have min := minimum128O p f
  have old := score117O g f.start
  have bank := bank93 s t
  have lag := (lags129O tr i).2
  have width := width96 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) d
  have gap := (gap120 tr).2.1
  have jump := gap131 tr
  have thick := thick120 tr
  have turn := turnCost120 p tr f (fun j h q => (range115Q tr h (by omega)).2)
  have x := move_parity g.old.middle
  have y := move_parity g.old.single
  unfold lag107 span at lag gap turn
  unfold span at width
  unfold tick94 at turn jump thick
  unfold surplusH at low
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lag134O.lean

```lean
import Toll134O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z : ℕ} {b c i : D}

theorem lag134O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) (low : surplusH s t ≤ 23) :
    4 ≤ lag107 s t i := by
  obtain ⟨old,cap⟩ := toll134O p tr early f low
  have g := tr.old.gate
  have kt := g.gap
  have wt := tr.before
  have full := height_run (s:=s) (d:=opp d) (show k ≤ t by omega)
    (fun j l r => (range115Q tr l (by omega)).2)
  have grow := tr.grew
  have right := height_mono s a (show w+1 ≤ t by omega)
  have back := rate_from s (opp e) (show k ≤ t by omega)
  have one := (lags129O tr i).2
  have price := lagWing120 tr
  have later := lagMono107 s a wt.le
  have other := pair127O tr
  have that := (gap120 tr).2.1
  have left := tight119Q (flipFork96 g.old) (fun j h => g.prior j (by omega))
  have options := widthChoice119Q g.old.shape s t i
  unfold lag107 at one price later other that ⊢
  unfold score94 at one old cap
  unfold span at one price later other that options ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Valve134O.lean

```lean
import Lag134O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i j : D}

theorem valve134O (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (tiny : surplusH s t ≤ 23) :
    surplusH s t + 6 ≤ surplusH s z := by
  by_contra! cost
  obtain ⟨rfl,rfl,small⟩ := local134O tr tiny
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have start : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have side : sides (opp c) b (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have two := shield126 tr
  have qty := (floor119Q tr).2.2
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  have f : Hold110 s t z d b c := ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩
  have before := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have kv := tr.old.start
  have kk := (gap120 tr).2.2
  have used := usedPos118O tr f
  have bank := bank93 s t
  have tax := toll122O s z d b
  have rise := height_mono s c tz
  have mark := lag134O p tr small f tiny
  have toll := (toll134O p tr small f tiny).2
  have thick := thick120 tr
  unfold tick94 at thick
  have slots : (3:ℤ) * (score94 s t d b c + 1 - 2*(credit s t univ-3)) ≤
      lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1 := by omega
  have pay := phase126O p tr f (m:=3) (by decide) (by simpa using slots)
  norm_num at pay
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Shield135O.lean

```lean
import Valve134O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

/-- The pause at w costs two missed steps by parity. On the other
axis charge the wing's total growth to the rate-four excess. -/
theorem shield135O (tr : Transfer98S s k v r w t d a e a e) :
    9 ≤ min (extra s t a) (extra s t (opp d)) := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap;have := tr.order;omega
  have wt := after119Q tr
  have kw := kv.trans vw
  have off := (oriented113Q tr).1
  have off2 : ¬active s (w+1) d := by
    intro yes
    have side := height_run kw.le (fun j l h => (tr.three j l h).1)
    have p := move_parity g.old.middle
    have q := move_parity yes
    have lo := height_mono s d (show w ≤ w+1 by omega)
    unfold active at off
    omega
  have late : (k:ℤ)+7 ≤ w := by
    have := gap131 tr
    unfold tick94 at *
    omega
  have thick : 3 ≤ high s t - 4*(t:ℤ) := by
    have := thick120 tr
    unfold tick94 at *
    omega
  have ht := over_span (s:=s) (show w ≤ t by omega) 4 (fun j _ l => g.prior j l)
  have rise := tr.cost
  have ⟨one,rel,_⟩ := gap120 tr
  have quiet := g.old.leftOff
  have moveA := rate_from s a (show k+1 ≤ w by omega)
  have next := lagMono107 s a tr.before.le
  have hold := lagMono107 s d kw.le
  have br := rate_from s d (show w+1+1 ≤ t by omega)
  have bl := rate_from s (opp d) tr.before.le
  have p := move_parity g.old.middle
  have q := move_parity g.old.single
  unfold active at off off2 quiet
  unfold lag107 span at *
  unfold extra
  rw [(opp_facts d).2]
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Valve135O.lean

```lean
import Shield135O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem valve135O (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (low : surplusH s t ≤ 21) :
    surplusH s t + 8 ≤ surplusH s z := by
  by_contra! cost
  obtain ⟨rfl,rfl,small⟩ := local124 tr (by omega)
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have start : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have side : sides (opp c) b (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have two := shield135O tr
  have qty := (floor119Q tr).2.2
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  exact (count128O p tr small ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩ low)




end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lift135O.lean

```lean
import Valve135O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D} {P : ℤ}

theorem lift135O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tu : t < u) (uz : u ≤ z)
    (prior : priorFour93 s t) (pos : 1 ≤ t)
    (run : ∀ j, t ≤ j → j < u → active s j a ∧ active s j (opp c))
    (miss : ¬active s u a) (price : 9 ≤ extra s t a)
    (guard : P ≤ 2*surplusH s t - 7)
    (arc : P ≤ surplusH s t + t - 2*(2*(t:ℤ)+bonus c-H s t a-H s t (opp c)-H s t (opp b)) - 1)
    (x : D) (low : P ≤ bonus_width s t x + 5) : P ≤ bonus_width s z x := by
  have wide : bonus_width s t x + (surplusH s u - surplusH s t) ≤ bonus_width s u x ∨
      P ≤ bonus_width s u x := by
    have allX : x=a ∨ x=opp a ∨ x=b ∨ x=opp b ∨ x=c ∨ x=opp c := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases x <;> decide
    have left := height_run (s:=s) (d:=a) tu.le (fun j l r => (run _ l r).1)
    have right := height_run (s:=s) (d:=opp c) tu.le (fun j l r => (run _ l r).2)
    have mx := height_mono s (opp a) tu.le
    have my := height_mono s c tu.le
    have middle := arc130O p h eq tu.le uz run
    unfold bonus_width surplusH span at middle ⊢
    rcases allX with l|l|l|l|l|l <;> rw [l] <;>
      (try simp only [(opp_facts a).2,(opp_facts b).2,(opp_facts c).2]) <;>
      (unfold surplusH at arc; omega)
  have rate := reserve_span s x uz (fun j l => p.clean j l.le)
  have mono : bonus_width s u x ≤ bonus_width s z x := by unfold bonus_width; omega
  rcases wide with wide|done
  · obtain ⟨j,tj,ju,_,_,_,fee⟩ := endPrice111S h eq prior tu
      (fun i l => p.clean i (l.le.trans uz)) run miss
    have loss := positiveLoss96 s j u
    have gain : surplusH s t ≤ surplusH s j := by
      have span := over_span (s:=s) tj 3
        (fun j _ r => before_split s j (fun i l => p.clean i (by omega)))
      unfold surplusH
      omega
    by_contra! bad
    have diff : span s t x ≠ span s t a := by
      intro same
      unfold extra at price fee
      unfold surplusH at guard fee wide gain
      unfold bonus_width at low wide mono bad
      rw [same] at low wide
      unfold span at low wide mono bad
      omega
    have size := before_split s u (fun i l => p.clean i (l.le.trans uz))
    rcases size.eq_or_lt with small|big
    · have side : sides b a (opp c) := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
      have fee := endpoint118S side eq prior tu pos run miss le_rfl
        (fun j l => p.clean j (l.trans uz)) small.symm
      omega
    have inc := drop130O p uz miss big x diff
    omega
  exact done.trans mono


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Recover135O.lean

```lean
import Lift135O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D} {P : ℤ}

theorem recover135O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (tz : t ≤ z) (early : t ≤ w+v+2) (eq : moves s t = {a,opp e,opp d})
    (low : surplusH s t ≤ 21) (x : D) (goal : P ≤ surplusH s t + 7)
    (start : P ≤ bonus_width s t x + 5) : P ≤ bonus_width s z x := by
  classical
  have g := tr.old.gate
  have kt := g.gap
  have h := g.old.shape
  have no : ¬ Hold110 s t z d a e := fun f => count128O p tr early f low
  have ex : ∃ j, t ≤ j ∧ j ≤ z ∧ ¬ (active s j a ∧ active s j (opp d)) := by
    by_contra! all
    exact no ⟨g.prior,tz,h,eq,all,p.clean⟩
  let u := Nat.find ex
  obtain ⟨tu,uz,miss⟩ : t ≤ u ∧ u ≤ z ∧ ¬ (active s u a ∧ active s u (opp d)) := Nat.find_spec ex
  have run (j : ℕ) (tj : t ≤ j) (ju : j < u) : active s j a ∧ active s j (opp d) := by
    by_contra bad
    exact Nat.find_min ex ju ⟨tj,ju.le.trans uz,bad⟩
  have late : t < u := by
    rcases tu.eq_or_lt with h|h
    · have left : a ∈ moves s t := by rw [eq]; simp
      have right : opp d ∈ moves s t := by rw [eq]; simp
      exact (miss (h ▸ And.intro (mem_filter.mp left).2 (mem_filter.mp right).2)).elim
    exact h
  have budget : 2*score94 s t d a e + 8 ≤ (t:ℤ) := by
    have rise := score117O g eq
    have axis := (lags129O tr i).2
    have prior := width96 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) a
    have width := (compression118Q tr).1
    have stop := (transferClock99S tr (oriented113Q tr).1).2
    have bank := bank93 s t
    have kv := tr.old.start
    unfold lag107 at axis
    unfold tick94 at width stop
    omega
  have guard : P ≤ 2*surplusH s t - 7 := by have := (floor119Q tr).2.2; omega
  have shield := shield135O tr
  by_cases off : ¬active s u a
  · have side : sides a (opp e) d := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    exact lift135O p side eq late uz g.prior (by omega) run off (by omega)
      guard (by rw [(opp_facts e).2]; unfold score94 at budget; omega) x start
  have bad : ¬active s u (opp d) := fun on => miss ⟨of_not_not off,on⟩
  have side : sides (opp d) (opp e) (opp a) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have alt : moves s t = {opp d,opp e,opp (opp a)} := by
    rw [eq,(opp_facts a).2]; ext; simp; tauto
  refine lift135O p side alt late uz g.prior (by omega) ?_ bad (by omega) guard ?_ x start
  · rw [(opp_facts a).2]
    exact fun j tj ju => (run j tj ju).symm
  rw [(opp_facts e).2,(opp_facts a).2,(sign_pattern h).2.2.2.1]
  unfold score94 at budget
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bonus135O.lean

```lean
import Recover135O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem bonus135O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s t ≤ 19) (x : D) :
    26 ≤ bonus_width s z x := by
  obtain ⟨rfl,rfl,small⟩ := local124 tr (by omega)
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have eq : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have floor := exclude130 tr
  have width := width133O tr low x
  exact recover135O p tr tz small eq (by omega) x (by omega) (by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split135O.lean

```lean
import Bonus135O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem reserve135O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    let n := lastIdle s t (opp a)
    (28 ≤ surplusH s n ∧ ∀ d, 24 ≤ bonus_width s n d) ∨
    (26 ≤ surplusH s n ∧ ∀ d, 26 ≤ bonus_width s n d) := by
  classical
  let n := lastIdle s t (opp a)
  obtain ⟨z,i,zn,cross⟩ := before121 p pre
  have nt : n < t := (run_order p pre).2.trans_le (idle_bounds s t a).1
  have ex : ∃ j, (moves s j).card < 4 := ⟨z,by have := cross.triple; omega⟩
  let y := Nat.find ex
  have prior : priorFour93 s y := fun j h => le_of_not_gt (Nat.find_min ex h)
  have yz : y ≤ z := Nat.find_min' ex (by have := cross.triple; omega)
  have cn : ∀ j < n, ¬splitAt s j := fun j h => pre j (h.trans nt)
  have qz := surplus121 cross
  have lift := surplus_before cn zn.le
  unfold n at lift
  obtain ⟨k,u,f,g,gate⟩ := gate94 prior (Nat.find_spec ex)
  obtain ⟨v,r,x,l,bill⟩ := rebound97S gate
  obtain ⟨w,tr⟩ := transfer98S bill
  have base (d : D) : surplusH s y ≤ bonus_width s n d := by
    have h := reserve_span s d (yz.trans zn.le) cn
    have z1 := width96 prior d
    unfold bonus_width surplusH n
    omega
  have yq := surplus_before cn (yz.trans zn.le)
  have floor := (floor119Q tr).2.2
  by_cases big : 26 ≤ surplusH s y
  · exact .inr ⟨big.trans yq, fun d => big.trans (base d)⟩
  have four := valve131O cross tr yz (by omega)
  have late (d : D) : bonus_width s z d ≤ bonus_width s n d := by
    have h := reserve_span s d zn.le cn
    unfold bonus_width n
    omega
  by_cases mid : 22 ≤ surplusH s y
  · have pay (d : D) : 24 ≤ bonus_width s n d := by
      have charge := plus132O cross tr yz (by omega) d
      exact le_trans (by omega) (late d)
    by_cases more : 24 ≤ surplusH s y
    · exact .inl ⟨by omega,pay⟩
    have six := valve134O cross tr yz (by omega)
    exact .inl ⟨by omega,pay⟩
  have eight := valve135O cross tr yz (by omega)
  have initial := exclude130 tr
  by_cases last : 20 ≤ surplusH s y
  · exact .inl ⟨by omega,fun d => (bonus133O cross tr yz (by omega) d).trans (late d)⟩
  exact .inr ⟨by omega,fun d => (bonus135O cross tr yz (by omega) d).trans (late d)⟩

theorem restart135O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    26 ≤ surplusH s (lastIdle s t (opp a)) := by
  rcases reserve135O p pre with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem pattern135O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    53 ≤ surplusH s t := by
  rcases reserve135O p pre with ⟨h,all⟩|⟨h,all⟩
  · have := balance122 p pre 24 (by decide) (all a) (all b)
    omega
  have := balance122 p pre 26 (by decide) (all a) (all b)
  omega

theorem split135O (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 53 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  exact pattern135O p prior

#print axioms split135O


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rise136O.lean

```lean
import Split135O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D} {P : ℤ}

theorem rise136O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tu : t ≤ u) (uz : u ≤ z)
    (run : ∀ j, t ≤ j → j < u → active s j a ∧ active s j (opp c))
    (price : 4 ≤ surplusH s u - surplusH s t)
    (arc : P ≤ surplusH s t + t - 2*(2*(t:ℤ)+bonus c-H s t a-H s t (opp c)-H s t (opp b)) - 1)
    (x : D) (low : P ≤ bonus_width s t x + 4) : P ≤ bonus_width s z x := by
  have wide : bonus_width s t x + (surplusH s u - surplusH s t) ≤ bonus_width s u x ∨
      P ≤ bonus_width s u x := by
    have allX : x=a ∨ x=opp a ∨ x=b ∨ x=opp b ∨ x=c ∨ x=opp c := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases x <;> decide
    have left := height_run (s:=s) (d:=a) tu (fun j l r => (run _ l r).1)
    have right := height_run (s:=s) (d:=opp c) tu (fun j l r => (run _ l r).2)
    have mx := height_mono s (opp a) tu
    have my := height_mono s c tu
    have middle := arc130O p h eq tu uz run
    unfold bonus_width surplusH span at middle ⊢
    rcases allX with l|l|l|l|l|l <;> rw [l] <;>
      (try simp only [(opp_facts a).2,(opp_facts b).2,(opp_facts c).2]) <;>
      (unfold surplusH at arc; omega)
  have rate := reserve_span s x uz (fun j l => p.clean j l.le)
  unfold bonus_width at low wide ⊢
  omega

theorem miss136O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tu : t < u) (uz : u ≤ z)
    (prior : priorFour93 s t)
    (run : ∀ j, t ≤ j → j < u → active s j a ∧ active s j (opp c))
    (miss : ¬active s u a) (cost : 9 ≤ extra s t a) :
    4 ≤ surplusH s u - surplusH s t := by
  obtain ⟨j,tj,ju,_,_,_,fee⟩ := endPrice111S h eq prior tu
    (fun k l => p.clean k (l.le.trans uz)) run miss
  have loss := positiveLoss96 s j u
  have gain : surplusH s t ≤ surplusH s j := by
    have span := over_span (s:=s) tj 3
      (fun j _ r => before_split s j (fun k l => p.clean k (by omega)))
    unfold surplusH
    omega
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Full136O.lean

```lean
import Rise136O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem full136O (p : Threshold106 s z i) (h : sides a b c)
    (eq : moves s t = {a,b,opp c}) (tz : t ≤ z) (prior : priorFour93 s t)
    (fee : 9 ≤ extra s t a ∧ 9 ≤ extra s t (opp c))
    (after : 4 ≤ surplusH s z-surplusH s t)
    (budget : 2*(2*(t:ℤ)+bonus c-H s t a-H s t (opp c)-H s t (opp b)) + 5 ≤ t)
    (x : D) :
    surplusH s t + 4 ≤ bonus_width s z x := by
  classical
  have price : surplusH s t + 4 ≤ bonus_width s t x + 4 := by
    have lower := width96 prior x
    unfold bonus_width surplusH
    omega
  by_cases on : ∀ j, t ≤ j → j ≤ z → active s j a ∧ active s j (opp c)
  · exact rise136O p h eq tz le_rfl (fun j l r => on j l r.le) after (by omega) x price
  have ex : ∃ j, t ≤ j ∧ j ≤ z ∧ ¬(active s j a ∧ active s j (opp c)) := by
    by_contra! all
    exact on all
  let u := Nat.find ex
  obtain ⟨tu,uz,miss⟩ : t ≤ u ∧ u ≤ z ∧ ¬ (active s u a ∧ active s u (opp c)) := Nat.find_spec ex
  have run (j : ℕ) (tj : t ≤ j) (ju : j < u) : active s j a ∧ active s j (opp c) := by
    by_contra bad
    exact Nat.find_min ex ju ⟨tj,ju.le.trans uz,bad⟩
  have late : t < u := by
    rcases tu.eq_or_lt with h|h
    · have left : a ∈ moves s t := by rw [eq]; simp
      have right : opp c ∈ moves s t := by rw [eq]; simp
      exact (miss (h ▸ And.intro (mem_filter.mp left).2 (mem_filter.mp right).2)).elim
    exact h
  refine rise136O p h eq tu uz run ?_ (by omega) x price
  by_cases left : active s u a
  · have side : sides (opp c) b (opp a) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
    have nextEq : moves s t = {opp c,b,opp (opp a)} := by
      rw [eq,(opp_facts a).2]; ext; simp; tauto
    refine miss136O p side nextEq late uz prior ?_ (fun hit => miss ⟨left,hit⟩) fee.2
    rw [(opp_facts a).2]
    exact fun j l r => (run j l r).symm
  exact miss136O p h eq late uz prior run left fee.1


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Plus136O.lean

```lean
import Full136O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

theorem plus136O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s t ≤ 23) (x : D) :
    surplusH s t + 4 ≤ bonus_width s z x := by
  obtain ⟨rfl,rfl,small⟩ := local134O tr low
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have eq : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have budget : 2*score94 s t d b c + 8 ≤ (t:ℤ) := by
    have rise := score117O g eq
    have axis := (lags129O tr i).2
    have prior := width96 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) b
    have width := (compression118Q tr).1
    have stop := (transferClock99S tr (oriented113Q tr).1).2
    have bank := bank93 s t
    have kv := tr.old.start
    unfold lag107 at axis
    unfold tick94 at width stop
    omega
  have side : sides b (opp c) d := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have endCost := shield135O tr
  have after := valve134O p tr tz low
  exact full136O p side eq tz g.prior (by omega) (by omega)
    (by rw [(opp_facts c).2]; unfold score94 at budget; omega) x

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Early137O.lean

```lean
import Twenty133
import Plus136O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {b c i : D}
theorem early137O (h : sides d a e) (prior : priorFour93 s 5)
    (pos : bonus d = 1) (amount : high s 5 = 21)
    (aa : H s 5 a = 3) (ee : H s 5 e = 2) (dd : H s 5 d = 1)
    (ao : H s 5 (opp a) = 5) (eo : H s 5 (opp e) = 5)
    (f : H s 5 (opp d) = 5) : False := by
  have sum3 : high s 3 ≤ 13 := by
    have x := over_span (s:=s) (show 3≤5 by decide) 4 (fun j _ e => prior j e)
    omega
  have sum1 : high s 1 ≤ 5 := by
    have x := over_span (s:=s) (show 1≤5 by decide) 4 (fun j _ e => prior j e)
    omega
  have early := short132 h pos dd (by omega) (by omega)
  have x := rate_from s (opp a) (show 3 ≤ 5 by decide)
  have y := rate_from s (opp e) (show 3 ≤ 5 by decide)
  have z := rate_from s (opp d) (show 3 ≤ 5 by decide)
  have minus (b : D) (bb : bonus b=0) : 1 ≤ H s 1 b :=
    minus_one s b (by fin_cases b <;> first | contradiction | decide)
  have startA := minus a (by have := (sign_pattern h).1;omega)
  have startE := minus e (by have := (sign_pattern h).2.1;omega)
  have am := height_mono s a (show 1≤3 by decide)
  have em := height_mono s e (show 1≤3 by decide)
  rw [side_high s 3 h] at sum3
  obtain ⟨p,hp,ep⟩ := peak_witness (height d) s 3
  change height d p = H s 3 d at ep
  have a3 : height a p ≤ H s 3 a := peak_lb _ hp
  have e3 : height e p ≤ H s 3 e := peak_lb _ hp
  have adj : p ∈ nbrs origin := by
    apply centre132 pos (by omega)
    all_goals rcases h with ⟨l,r⟩|⟨l,r⟩ <;> simp only [←l,←r] <;> omega
  have first : p ∈ burn s 1 := (spread (origin_burn s 0) adj).resolve_right fun w =>
    disjoint_left.mp (burn_free s 3) hp (walls_mono s (by decide) w)
  have d1 : height d p ≤ H s 1 d := peak_lb _ first
  have x' := rate_from s (opp a) (show 1≤5 by decide)
  have y' := rate_from s (opp e) (show 1≤5 by decide)
  have z' := rate_from s (opp d) (show 1≤5 by decide)
  rw [side_high s 1 h] at sum1
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late138O.lean

```lean
import Early137O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {b c i j : D}

theorem width136O (tr : Transfer98S s k v r w t d b c a e) :
    2*(k:ℤ) + 1 + 2*bonus d - H s k a - 2*H s k (opp d) + H s k (opp e) +
      tick94 v a + tick94 w a ≤ (w:ℤ)-v := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have wt := tr.before
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have old := (relabel115Q tr).1
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have fee := (pressure105O old big kv (relabel115Q tr).2.1 miss
    (tr.three _ kv.le vw).2.1 (tr.three _ kv.le vw).2.2).2
  have cost := finish116Q s d vw.le (fun j l u => (tr.three _ (kv.le.trans l) u).1)
    (oriented113Q tr).1
  have slack := slackPos105O old big
  have spare := sparePos94 s w
  have paid0 : 0 ≤ paid s k (opp d) := nonneg _ _ _
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern old.shape
  unfold tick94 at fee ⊢
  rw [ba] at fee ⊢
  rcases alt with b|b <;> rw [b] at fee cost ⊢ <;> omega

set_option maxHeartbeats 900000 in
theorem late138O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) (small : surplusH s t ≤ 27)
    (mt : m ≤ t) (wm : w ≤ m) (run : ∀ n, w ≤ n → n < m → active s n (opp c))
    (off : ¬active s m (opp c)) :
    k=6 ∧ bonus d=0 ∧ v=7 ∧ w=13 ∧ 23≤m ∧ t≤24 ∧ H s k (opp d)=k ∧ H s k (opp c)=k := by
  have g := tr.old.gate
  have kv := tr.old.start
  have h := (relabel115Q tr).1
  have big := fourHigh93 (s:=s) (n:=k) (fun j u => g.prior j (by have := g.gap;omega)) g.pos
  have bill := wingDate115Q tr wm run off
  have slack := slackPos105O h big
  have fast := height_rate s k (opp d)
  have dp := height_rate s k (opp b)
  have bp := height_rate s k (opp c)
  have signs := (sign_pattern h.shape).2.2.2.2.2
  have spare := sparePos94 s m
  have paidpos : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have cmp := clock124 tr
  have fee := thick120 tr
  have ⟨_,gap,kk⟩ := gap120 tr
  have floor := floor129O p tr tz low
  have lag := (lags129O tr i).2
  have bank := bank93 s t
  have width := (compression118Q tr).1
  have parity := move_parity h.single
  have same : score94 s k d a e = score94 s k d b c := by
    rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold score94 <;> omega
  have sg : 1 ≤ score94 s k d b c := by omega
  unfold lag107 span at gap lag
  unfold span at width
  unfold surplusH at small
  unfold tick94 at cmp bill fee width
  have jump := gap131 tr
  unfold tick94 at jump
  have parity' := move_parity h.outerL
  have parity'' := move_parity h.outerR
  have pr : priorFour93 s k := fun n u => g.prior n (by have := g.gap; omega)
  have smallK := width96 pr d
  have r1 := tight119Q h pr
  have r2 := tight119Q (flipFork96 h) pr
  have top := height_rate s k b
  have top' := height_rate s k c
  have side := (compression118Q tr).2
  unfold span at smallK
  unfold tick94 at side
  have parity0 := move_parity h.middle
  have early : 5 ≤ k := by
    rw [side_high s k h.shape] at big
    unfold score94 at sg
    omega
  have turn := (sign_pattern h.shape).1
  have bad := width136O tr
  unfold tick94 at bad
  have cum : (v:ℤ)+w+3+(k-H s k (opp d))+bonus d+tick94 v b+tick94 w b ≤ m := by
    unfold tick94
    omega
  clear bill paidpos spare slack cmp same floor lag bank
  have lapse : (k:ℤ)+ (k-H s k (opp d)) + 2*(v-k:ℤ) + (v-k:ℤ) + k +
      bonus d + 3*(tick94 v b + tick94 w b) ≤ 16 := by
    unfold tick94 at cum ⊢
    omega
  have part : k=5 ∨ k=6 := by unfold tick94 at lapse; omega
  have total := side_high s k h.shape
  have highs := big
  rw [total] at big
  unfold score94 at sg
  rcases part with k5|k6
  · have branch : bonus d=1 ∧ H s k (opp d)=5 := by
      have hh : 6 ≤ v := by omega
      unfold tick94 at lapse cum
      omega
    have profile : high s k = 21 ∧ H s k b = 3 ∧ H s k c = 2 ∧ H s k d = 1 ∧
        H s k (opp b) = 5 ∧ H s k (opp c) = 5 := by omega
    subst k
    exact (early137O h.shape pr branch.1 profile.1 profile.2.1 profile.2.2.1
      profile.2.2.2.1 profile.2.2.2.2.1 profile.2.2.2.2.2 branch.2).elim
  have date : bonus d=0 ∧ v=7 ∧ w=13 ∧ H s k (opp d)=k := by
    unfold tick94 at lapse cum
    omega
  unfold tick94 at cum
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## No138O.lean

```lean
import Late138O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {b c i j : D}

set_option maxHeartbeats 1500000 in
theorem no138O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) (small : surplusH s t ≤ 27) :
    active s t (opp c) := by
  classical
  by_contra off
  have ex : ∃ m, w ≤ m ∧ ¬active s m (opp c) := ⟨t,tr.before.le,off⟩
  let m := Nat.find ex
  have mt : m ≤ t := Nat.find_min' ex ⟨tr.before.le,off⟩
  obtain ⟨wm,stop⟩ := (show w ≤ m ∧ ¬active s m (opp c) from Nat.find_spec ex)
  have run (n : ℕ) (l : w ≤ n) (r : n < m) : active s n (opp c) := by
    by_contra bad
    exact Nat.find_min ex r ⟨l,bad⟩
  obtain ⟨k6,bd,v7,w13,m23,t24,g6,c6⟩ := late138O p tr tz low small mt wm run stop
  have h := (relabel115Q tr).1
  have g := tr.old.gate
  have pre : priorFour93 s k := fun j l => g.prior j (by omega)
  have big := fourHigh93 pre g.pos
  have slack := slackPos105O h big
  have both (j : ℕ) (l : w ≤ j) (r : j < m) : active s j (opp c) ∧ active s j (opp d) := by
    refine ⟨run j l r,?_⟩
    by_cases early : j ≤ w+v+2
    · exact (range115Q tr (by omega) early).2
    by_contra bad
    have start := singleDate115Q tr l (fun i a q => range115Q tr (by omega) (by omega)) bad
    have loss := positiveLoss96 s k j
    have width := width96 pre c
    have pay := (relabel115Q tr).2.2
    have bank := bank93 s t
    have rate := rate_from s b (show k ≤ j+1 by omega)
    have quiet := h.leftOff
    have edge := rate_from s b (show k+1 ≤ j+1 by omega)
    unfold active at quiet
    unfold tick94 at start
    omega
  have co := pair115Q tr wm both
  have eq : front s m {opp d} = front s m {opp c,opp d} := by
    apply restricted (by simp)
    intro j w q
    rw [mem_insert,mem_singleton] at w
    exact mem_singleton.mpr (w.resolve_left (fun e => stop (e ▸ q)))
  rw [← eq] at co
  have loss := positiveLoss96 s k m
  have full := height_run (s:=s) (d:=opp d) (show k ≤ m by omega) (by
    intro j l u
    rcases lt_or_ge j w with r|r
    · exact (tr.three _ l r).2.1
    exact (both _ r u).2)
  have flank : sides (opp d) (opp b) (opp c) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s m flank
  have bound := height_rate s m (opp c)
  have ceil1 := height_rate s v (opp b)
  have idle1 := tr.old.quiet v le_rfl (by have := tr.old.gap;omega)
  have idle2 := tr.old.quiet (v+1) (by omega) tr.old.gap
  have height := rate_from s (opp b) (show v+1+1 ≤ m+1 by omega)
  unfold active at stop idle1 idle2
  rw [(sign_pattern h.shape).2.2.1,bd] at cap
  unfold tick94 at co
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Valve138O.lean

```lean
import No138O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i : D}

theorem align138O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s z - surplusH s t ≤ 3) (small : surplusH s t ≤ 27) :
    b=a ∧ c=e ∧ moves s t = {b,opp c,opp d} := by
  have live := no138O p tr tz low small
  have hit : opp c ∈ moves s t := mem_filter.mpr ⟨mem_univ _,live⟩
  have g := tr.old.gate
  have h := g.old.shape
  rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g.final with eq|eq
  · exact ⟨rfl,rfl,eq⟩
  all_goals
    exfalso
    rw [eq] at hit
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide


theorem valve138O (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (tiny : surplusH s t ≤ 27) :
    surplusH s t + 2 ≤ surplusH s z := by
  by_contra! cost
  have low : surplusH s z - surplusH s t ≤ 1 := by omega
  obtain ⟨rfl,rfl,start⟩ := align138O p tr tz (by omega) tiny
  have g := tr.old.gate
  have kt := g.gap
  have side : sides (opp c) b (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have two := shield126 tr
  have qty := (floor119Q tr).2.2
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  have f : Hold110 s t z d b c := ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩
  have before := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have kv := tr.old.start
  have kk := (gap120 tr).2.2
  have used := usedPos118O tr f
  have bank := bank93 s t
  have tax := toll122O s z d b
  have rise := height_mono s c tz
  have slot : (1:ℤ) * (score94 s t d b c + 1 - 2*(credit s t univ-3)) ≤
      lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1 := by
    have q := score117O g f.start
    have ⟨old,axis⟩ := lags129O tr i
    have thick := thick120 tr
    unfold tick94 at thick
    omega
  have pay := phase126O p tr f (m:=1) (by decide) (by simpa using slot)
  norm_num at pay
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Focus139O.lean

```lean
import Valve138O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z y u : ℕ} {b c i j : D}

def Focus139O (s : Strategy) : Prop :=
  ∀ {k v r w t : ℕ} {d a e : D}, Transfer98S s k v r w t d a e a e →
    surplusH s t = 20 → ∀ x, 21 ≤ bonus_width s t x

theorem focusBonus139O (extra : Focus139O s) (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e b c)
    (tz : t ≤ z) (low : surplusH s t ≤ 21) (x : D) :
    26 ≤ bonus_width s z x := by
  obtain ⟨rfl,rfl,small⟩ := local124 tr (by omega)
  have g := tr.old.gate
  have kt := g.gap
  have both := range115Q tr (show k ≤ t by omega) small
  have eq : moves s t = {b,opp c,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,both.2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have floor := next133 tr
  have width : 21 ≤ bonus_width s t x := by
    by_cases tiny : surplusH s t = 20
    · exact extra tr tiny x
    have val := width96 g.prior x
    unfold bonus_width
    unfold surplusH at floor tiny
    omega
  exact recover135O p tr tz small eq low x (by omega) (by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Hold139O.lean

```lean
import Focus139O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem focusReserve139O (extra : Focus139O s) (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    let n := lastIdle s t (opp a)
    28 ≤ surplusH s n ∧ ∀ d, 26 ≤ bonus_width s n d := by
  classical
  let n := lastIdle s t (opp a)
  obtain ⟨z,i,zn,cross⟩ := before121 p pre
  have nt : n < t := (run_order p pre).2.trans_le (idle_bounds s t a).1
  have ex : ∃ j, (moves s j).card < 4 := ⟨z,by have := cross.triple; omega⟩
  let y := Nat.find ex
  have prior : priorFour93 s y := fun j h => le_of_not_gt (Nat.find_min ex h)
  have yz : y ≤ z := Nat.find_min' ex (by have := cross.triple; omega)
  have cn : ∀ j < n, ¬splitAt s j := fun j h => pre j (h.trans nt)
  have qz := surplus121 cross
  have lift := surplus_before cn zn.le
  unfold n at lift
  obtain ⟨k,u,f,g,gate⟩ := gate94 prior (Nat.find_spec ex)
  obtain ⟨v,r,x,l,bill⟩ := rebound97S gate
  obtain ⟨w,tr⟩ := transfer98S bill
  have base (d : D) : surplusH s y ≤ bonus_width s n d := by
    have h := reserve_span s d (yz.trans zn.le) cn
    have z1 := width96 prior d
    unfold bonus_width surplusH n
    omega
  have yq := surplus_before cn (yz.trans zn.le)
  by_cases big : 28 ≤ surplusH s y
  · exact ⟨big.trans yq, fun d => le_trans (by omega) (base d)⟩
  have two := valve138O cross tr yz (by omega)
  have late (d : D) : bonus_width s z d ≤ bonus_width s n d := by
    have h := reserve_span s d zn.le cn
    unfold bonus_width n
    omega
  by_cases high : 26 ≤ surplusH s y
  · exact ⟨by omega,fun d => high.trans (base d)⟩
  have four := valve131O cross tr yz (by omega)
  by_cases mid : 24 ≤ surplusH s y
  · refine ⟨by omega,fun d => le_trans ?_ (late d)⟩
    have charge := plus132O cross tr yz (by omega) d
    omega
  have six := valve134O cross tr yz (by omega)
  by_cases last : 22 ≤ surplusH s y
  · refine ⟨by omega,fun d => le_trans ?_ (late d)⟩
    have charge := plus136O cross tr yz (by omega) d
    omega
  have eight := valve135O cross tr yz (by omega)
  have initial := next133 tr
  exact ⟨by omega,fun d => (focusBonus139O extra cross tr yz (by omega) d).trans (late d)⟩


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Back139O.lean

```lean
import Plus132O
import Block131
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open Align
variable {k v w z : ℕ} {b c i : D}

theorem earlyBack139O (tr : Transfer98S s k v r w t d a e a e) (risk : surplusH s t = 20) :
    4 ≤ k ∧ k ≤ 6 ∧ k+1 ≤ v ∧ v ≤ k+2 ∧ v+6 ≤ w ∧ w ≤ 13 ∧ w+4 ≤ t ∧ t ≤ 17 ∧ (w:ℤ)-v-tick94 v a-tick94 w a ≤ 8 := by
  have kv := tr.old.start
  have kk := (gap120 tr).2.2
  have jump := gap131 tr
  have phases := clock124 tr
  have thick := thick120 tr
  have time := (transferClock99S tr (oriented113Q tr).1).2
  have bank := bank93 s t
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern tr.old.gate.old.shape
  unfold tick94 at jump phases thick time ⊢
  unfold surplusH at risk
  rcases phases with h|h|h <;> omega

set_option maxHeartbeats 500000 in
theorem profileBack139O (tr : Transfer98S s k v r w t d a e a e) (risk : surplusH s t = 20) :
    (k:ℤ)+1 ≤ H s k (opp e) + H s k e ∧
    1 ≤ H s k (opp a) + H s k (opp e) - H s k (opp d) + 2*bonus d + (2*(v:ℤ)-k+4-t+2*tick94 v a+2*tick94 w a) := by
  obtain ⟨k4,k6,k5,v6,w12,w13,t16,t17,gd⟩ := earlyBack139O tr risk
  have g := tr.old.gate
  have prior : priorFour93 s k := fun j l => g.prior j (by omega)
  have h := g.old
  have pa := move_parity h.middle
  have pb := move_parity h.outerL
  have pc := move_parity h.outerR
  have pg := move_parity h.single
  have big := fourHigh93 prior g.pos
  have top := high127O tr
  have bank := bank93 s t
  have r1 := tight119Q h prior
  have score := g.atK
  have gap := gap120 tr
  have hi : 5 ≤ H s k (opp a) + H s k (opp e) - H s k (opp d) + bonus d := by
    unfold score94 at score
    rw [side_high s k h.shape] at big
    unfold lag107 span at gap
    omega
  have ba := (sign_pattern h.shape).1
  have signs := (sign_pattern h.shape).2.2.2.2.2
  have thick := thick120 tr
  have jump := gap131 tr
  have phases := clock124 tr
  unfold tick94 at thick jump phases ⊢
  unfold surplusH at risk
  have parity1 := move_parity h.outerL
  have parity2 := move_parity h.outerR
  have ge : k=4 → bonus d=1 := by
    intro four
    have r2 := tight119Q (flipFork96 h) prior
    rw [side_high s k h.shape] at big top
    unfold score94 at score
    unfold lag107 span at gap
    by_contra bad
    omega
  by_cases six : k=6
  · have bd : bonus d = 0 := by omega
    omega
  rcases phases with q|q|q <;> omega

theorem widthBack139O (tr : Transfer98S s k v r w t d a e a e)
    (risk : surplusH s t = 20) (x : D) :
    21 ≤ bonus_width s t x := by
  obtain ⟨k4,k6,k5,v6,w12,w13,t16,t17,gd⟩ := earlyBack139O tr risk
  obtain ⟨g5,b5⟩ := profileBack139O tr risk
  have h := tr.old.gate.old
  have mark := mark125 tr
  have a1 := height_mono s a (show w+1 ≤ t by omega)
  have e1 := height_mono s e (show k ≤ t by omega)
  have d1 := height_mono s d tr.before.le
  have age := height_run (s:=s) (d:=opp a) tr.old.start.le
    (fun j l r => (tr.old.held _ l r).2.2.1)
  have step := height_run (s:=s) (d:=d) (show k ≤ w by omega)
    (fun j l r => (tr.three _ l r).1)
  have live := height_run (s:=s) (d:=opp e) (show k ≤ t by omega)
    (fun j l r => (range115Q tr l (by omega)).1)
  have single := height_run (s:=s) (d:=opp d) (show k ≤ t by omega)
    (fun j l r => (range115Q tr l (by omega)).2)
  have old := h_lo s k d
  have jump := tr.onWing
  have later := height_mono s (opp a) (show w+1 ≤ t by omega)
  have load := loadD101S h tr.old.start (by omega) tr.old.held tr.three
    (tr.old.quiet _ le_rfl (by have := tr.old.gap; omega))
    (fourHigh93 (s:=s) (n:=k) (fun j u => tr.old.gate.prior _ (by omega)) tr.old.gate.pos)
    tr.old.gate.atK tr.onWing (oriented113Q tr).1
  have bank := bank93 s t
  have loss := positiveLoss96 s k w
  have choose := widthChoice119Q h.shape s t x
  unfold active at jump
  unfold tick94 at load mark gd b5
  have dm := h_lo s k (opp d)
  unfold bonus_width
  unfold surplusH at risk
  unfold span at choose ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split139O.lean

```lean
import Hold139O
import Back139O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem reserve139O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    let n := lastIdle s t (opp a)
    28 ≤ surplusH s n ∧ ∀ d, 26 ≤ bonus_width s n d := by
  exact focusReserve139O (fun {_ _ _ _ _} {_ _ _} tr h x => widthBack139O tr h x) p pre

theorem restart139O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    28 ≤ surplusH s (lastIdle s t (opp a)) :=
  (reserve139O p pre).1

theorem pattern139O (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    55 ≤ surplusH s t := by
  obtain ⟨h,all⟩ := reserve139O p pre
  have := balance122 p pre 26 (by decide) (all a) (all b)
  omega

theorem split139O (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 55 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  exact pattern139O p prior

#print axioms split139O


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Held139.lean

```lean
import Trace93
import Core138Q
import Split139O
import Package87O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v r k z t : ℕ} {a b c d i j : D}

variable {x y w : D}

set_option maxHeartbeats 2800000 in
theorem stayed139 (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d)
    (stay : lastIdle s n i ≤ t) :
    141 ≤ surplusH s n ∧ (t:ℤ)+350 ≤ excess39 s n := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  have shortn := short60 ai aj pair le_rfl
    (fun k l h => False.elim (by omega)) (fun k l h => False.elim (by omega)) side
  obtain ⟨v,x,y,w,tv,vn,ax,pat,eq,rest⟩ := lastCross93 (tr.le.trans rn) pre many shortn
  have vr : v < r := by
    by_contra! bad
    have alt := short60 ai aj pair vn.le
      (fun k l h => ri _ (bad.trans l) h) (fun k l h => rj _ (bad.trans l) h) side
    unfold span at eq alt
    rcases ax with u|u
    · rw [u] at eq
      omega
    rw [u,(opp_facts d).2] at eq
    omega
  have act : ∀ k, t ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (stay.trans l) h
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (act v tv vn)
  subst i j d
  have hit := act t le_rfl (tv.trans_lt vn)
  have yv := height_run tv (fun k l h => act k l (h.trans vn))
  have high := pattern139O p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have sum := side_high s v pat.1
  have size := reserve83O initial p pre hit
  have terms := (terms138Q initial p pre (pattern139O p pre) (reserve139O p pre) pat.1 hit).1
  have ma := rate_from s x tv
  have me := height_mono s (opp y) tv
  have mc := height_mono s w tv
  have fee : 37 ≤ fee93 s v y := by unfold fee93; omega
  have gap : 87 ≤ gap93 s v x y w := by
    unfold flank71O at terms
    unfold span at eq
    unfold gap93
    unfold surplusH at terms q1
    omega
  have kick := last_idle_step39 s n (opp w) (show 0 < r by omega)
  obtain ⟨z,vz,zn,aa,gg,tri,miss,bill,pay,bound⟩ := trace93 pat eq rest vr rn kick many
    ai aj pair (fun k l h => act _ (tv.trans l) h) rj (by omega)
  have q2 : surplusH s z ≤ surplusH s n := by
    have := high_three_window s z n zn.le (fun k _ h => many k h)
    unfold surplusH; omega
  have one : bonus x ≤ 1 := by unfold bonus; split <;> decide
  have cost : 350 ≤ (n:ℤ) + surplusH s n - t := by
    unfold r at vr bound
    omega
  have earn : excess39 s n = surplusH s n + n := by unfold excess39 surplusH;omega
  omega

#print axioms stayed139
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rates139.lean

```lean
import Flex86
import Split139O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {j B T d C : ℕ}

/-- A single unknown d works simultaneously for an early ramp and a late
plateau. Clipping the delay at 37 costs nothing on these windows. -/
theorem rates139 (price : Price86V s C) (init : Reached s 0) (bill : Rates80 s B T) :
    ∃ d : ℕ, d ≤ 37 ∧
      (∀ j : ℕ, 17 ≤ j → j+B ≤ T+1 →
        min (min (2*(j:ℤ)+C+36-B) ((j:ℤ)+55)) (B:ℤ) - d ≤ excess39 s j) ∧
      (∀ j : ℕ, B+19 ≤ j → j+B+37 ≤ T+1 → (B:ℤ)+d ≤ excess39 s j) := by
  classical
  have lo := bill.lo
  by_cases ex : ∃ t, t+C ≤ B+37 ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨early,sp⟩ : t+C ≤ B+37 ∧ splitAt s t := Nat.find_spec ex
    have prior : ∀ k < t, ¬splitAt s k := fun k h e => Nat.find_min ex h ⟨by omega,e⟩
    let d := t+C-B
    have dist : d ≤ 37 := by unfold d; omega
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
        have q := split139O prior sp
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
  refine ⟨37,le_rfl,?_,?_⟩
  · intro j l h
    by_cases small : j ≤ 99
    · have := (bridge91 (verified39 init)).2.2 j small (by omega)
      unfold excess39
      omega
    have := bill.steady (n:=j) (by omega) h
    omega
  intro j l h
  exact reclaim86 price init bill (fun i hi sp => ex ⟨i,by omega,sp⟩) (by omega) h

#print axioms rates139
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair138Q.lean

```lean
import Core138Q
import Split139O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy}

theorem package138Q (init : Reached s 0) (n : ℕ)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (few : (moves s n).card < 3) :
    546 ≤ excess39 s n ∧ (584 ≤ excess39 s n ∨ 141 ≤ surplusH s n ∨
      (546 ≤ excess39 s n ∧ ∀ x, active s n x → (n:ℤ)+108 ≤ span s n x + lastIdle s n x)) := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  exact haul138Q init p clean (pattern139O p clean) (reserve139O p clean) many few

#print axioms package138Q
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Charge139.lean

```lean
import Held139
import Rates139
import Pair138Q
import Package86O
import Wait87O
import Cut87O
import Terms87O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem pay139V (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    (t:ℤ)+350 ≤ excess39 s n := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := pattern139O p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  have paid := both_runs39 rn le_rfl kick rj ne pair
  have base := (pair138Q initial p pre (pattern139O p pre) (reserve139O p pre) many ne ai aj pair old side).1
  by_cases late : v < lastIdle s n i
  · rcases le_or_gt t (lastIdle s v y) with young|ancient
    · have age := age50 pat eq
      unfold excess39 at base ⊢
      unfold surplusH at q q1 q2 age
      unfold r at vr
      omega
    have hit : active s t y := by
      rcases tv.eq_or_lt with h|h
      · rw [h]; exact pat.2.2.1
      exact (idle_bounds s v y).2.2 _ ancient.le h
    have prev := lateSelected81O initial p pre pat.1 hit
    have terms := terms138Q initial p pre (pattern139O p pre) (reserve139O p pre) pat.1 hit
    have initialCharge := prev.1
    unfold flank71O at initialCharge
    have width := (tilt82O initial p pre pat.1 hit).1
    have hb := uninterrupted ancient.le tv
    have he := height_mono s (opp y) tv
    have hc := height_mono s w tv
    have ha := rate_from s x tv
    have low := repeat50 pat tv eq ancient.le
    have width2 := reserve138Q initial p pre (pattern139O p pre) (reserve139O p pre) hit
    dsimp only [Lines138Q,flank71O] at terms
    have level : 415 ≤ 2*(v:ℤ)+2*surplusH s v+3 := by omega
    have cut := cut138Q pat eq (q.trans q1) (by omega) (by omega) (by omega)
    have cost := wait138Q ax side ne ai aj pair old late many (by omega) eq level cut
    unfold surplusH at q q1 q2 cost level
    unfold excess39 at base ⊢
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
  have past : lastIdle s n y ≤ t := by
    by_contra! bad
    obtain ⟨k,e,h⟩ := last_idle_step39 s n y (by omega)
    exact h ((idle_bounds s v y).2.2 k (by omega) (by omega))
  have := (stayed139 initial p pre many ai aj pair old side past).2
  omega

theorem charge139V (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    (t:ℤ)+350 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pay139V (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩))
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pay139V init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side)


theorem price139V (s : Strategy) (init : Reached s 0) : Price86V s 350 := by
  intro t n _ pre sp many few
  obtain ⟨a,b,c,p⟩ := orient sp
  exact charge139V init p pre many few

#print axioms price139V
#print axioms pay139V
#print axioms charge139V
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Width127.lean

```lean
import Split126
import Span52
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t : ℕ} {a b c : D}

set_option maxHeartbeats 12000000 in
theorem axis127 (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    56 ≤ span s t b := by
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
  have tr := middle50 p prior (by omega)
  have cap := last50 p prior
  have z0 := restart126 p prior
  have z1 := pattern126 p prior
  have z2 (x : D) : 44 ≤ surplusH s n + bonus_width s n x := by
    unfold n
    rcases reserve126 p prior with ⟨u0,v0⟩|⟨u0,v0⟩|⟨u0,v0⟩ <;> have := v0 x <;> omega
  have z3 := z2 a
  have z4 := z2 b
  have z5 := z2 c
  have z6 := cross98 p prior
  have z7 := bank93 s t
  have z8 := sparePos94 s t
  have z9 := (mid_growth p prior).1
  have z10 := tilt104S p prior (r:=n) rfl (n:=u) rfl
  simp only [surplusH,bonus_width,span,extra,n,u] at z0 z1 z3 z4 z5 z9 z10

  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap
  unfold span

  all_goals
    rcases tr with aux|aux|⟨aux,iso,slow⟩
    all_goals first
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          z0,z1,z3,z4,z5,z6,z7,z8,z9,z10,lossD,ug',nb,eu,ec,fnA,fnB,step,aux,iso,slow]
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          z0,z1,z3,z4,z5,z6,z7,z8,z9,z10,lossD,ug',nb,eu,ec,fnA,fnB,step,aux,cap]

#print axioms axis127
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Front
variable {s : Strategy} {t : ℕ}

theorem width127 (initial : Reached s 0) (early : ∀ i < t, ¬splitAt s i)
    (sp : splitAt s t) (j : D) : 56 ≤ span s t j := by
  obtain ⟨a,b,c,p⟩ := orient sp
  obtain ⟨wa,_,wc⟩ := span_axes52 initial p early
  have wb := axis127 initial p early
  have axes : j=a ∨ j=opp a ∨ j=b ∨ j=opp b ∨ j=c ∨ j=opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases j <;> decide
  unfold span at *
  rcases axes with h|h|h|h|h|h <;> rw [h] <;> try rw [(opp_facts _).2]
  all_goals omega


#print axioms width127
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Common139.lean

```lean
import Width127
import Pair138Q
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
theorem common139 (init : Reached s 0)
    (many : ∀ r < n, 3 ≤ (moves s r).card) (few : (moves s n).card < 3)
    (cheap : surplusH s n < 141) (act : active s n i) :
    56 ≤ lastIdle s n i ∧ (n:ℤ)+56 ≤ span s n i + lastIdle s n i := by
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
      exact not_le_of_gt cheap (ancient138Q init p clean (pattern139O p clean) (reserve139O p clean) many aj act
        (fun r a => (pair r a).symm) e rel (e.trans old)).2
    exact not_le_of_gt cheap (ancient138Q init p clean (pattern139O p clean) (reserve139O p clean) many act aj pair e side old).2
  have age : 55 ≤ t := by
    have := split139O clean sp
    have := beforeFour93 sp clean
    unfold surplusH at *
    omega
  have q : surplusH s t ≤ surplusH s n := by
    have := high_three_window s t n tn.le (fun k _ e => many k e)
    unfold surplusH
    omega
  have w := width127 init clean sp i
  have y := span_mono s i later.le
  have m := height_mono s (opp i) (idle_bounds s n i).1
  have run := idle_run s n i
  unfold baseH at run
  unfold span at *
  omega

theorem atPair139 (many : ∀ r < n, 3 ≤ (moves s r).card)
    (few : (moves s n).card < 3) : 55 ≤ surplusH s n := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have cap : 55 ≤ surplusH s t := split139O (fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩) sp
  have := high_three_window s t n tn.le (fun k _ e => many k e)
  unfold surplusH at cap ⊢
  omega

#print axioms common139
#print axioms atPair139
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fund139.lean

```lean
import Pair138Q
import Common139
import Fund107S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

open Align
theorem fund139 (init : Reached s 0) (many : ∀ r < n, 3 ≤ (moves s r).card)
    (few : (moves s n).card < 3) :
    ∃ W : ℤ, 0 ≤ W ∧ 2451 ≤ 4*excess39 s n + 2*surplusH s n + W + 54 ∧
      2*2451 ≤ 8*excess39 s n + 4*surplusH s n + 3*W - 10 ∧
      ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i := by
  obtain ⟨b,alt⟩ := package138Q init n many few
  have p := atPair139 many few
  by_cases small : surplusH s n < 141
  · rcases alt with plenty|late|⟨big,room⟩
    · exact ⟨56,by decide,by omega,by omega,fun _ act => (common139 init many few small act).2⟩
    · exact ⟨56,by decide,by omega,by omega,fun _ act => (common139 init many few small act).2⟩
    exact ⟨108,by decide,by omega,by omega,room⟩
  refine ⟨0,by decide,by omega,by omega,?_⟩
  intro i _
  have z := idle_run s n i
  have low := h_lo s (lastIdle s n i) i
  have back := h_lo s n (opp i)
  unfold span
  unfold baseH at z
  omega

#print axioms fund139
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price139.lean

```lean
import Fund139
/- Adapted from jamesl34j's Price101, using both active directions
to double the contribution of the first-pair surplus. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {W : ℤ} {s : Strategy} {n v : ℕ} {j : D}

set_option maxHeartbeats 1400000 in
theorem price139 {T X : ℕ} (lim : T ≤ 2451) (nw : 0 ≤ W) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i)
    (bank : 546 ≤ excess39 s n) (_price : FirstBill60 s n X) (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 54)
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
  have ageMin : 56 ≤ lastIdle s n i ∨ 141 ≤ surplusH s n :=
    or_iff_not_imp_right.mpr (fun h => (common139 init early first (by omega) main).1)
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

#print axioms price139
end Bio.hexagonal_grid_firefighter_one_per_turn.Front


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {W : ℤ} {s : Strategy} {n v y p u m T : ℕ} {i j d : D}

theorem no_restart139 {X : ℕ} (lim : T ≤ 2451) (nw : 0 ≤ W) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 54)
    (floorN : 99 ≤ n) (_nu : n ≤ u)
    (first : (moves s n).card < 3) (uv : u ≤ v) (early0 : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+546 ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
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
  have z := price139 (T:=T) lim nw init modest (by unfold excess39;omega) price upper early0 first (fun k a b => two k a (b.trans yv)) small jy still
  unfold excess39 at z
  change (p:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u at bound
  have head : (n:ℤ)+1 ≤ (p:ℤ) := by omega
  have late : 267 ≤ n := by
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

theorem support139 {T : ℕ} {X : ℕ} (lim : T ≤ 2451) (nw : 0 ≤ W) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 54)
    (first : (moves s n).card < 3) (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+546 ≤ high s n)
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
  have bound := no_restart139 (u:=u) lim nw init modest price upper kn nu first uv early bank many (by omega) aj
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

#print axioms no_restart139
#print axioms support139
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch139.lean

```lean
import Price139
/- Carry the doubled surplus through jamesl34j's Switch101.
The two alternatives in switching101 require different charges.
In the second one retain the first pair's tension to the later pair. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

set_option maxHeartbeats 3000000 in
theorem switch139 (init : Reached s 0) (one : sole s m d)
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
    (2451:ℤ) ≤ 2*(high s v - 2*(v:ℤ)) + u := by
  by_contra! budget
  obtain ⟨_,pressure,price⟩ := package87O init n early two
  have bank := (package138Q init n early two).1
  obtain ⟨W,nonnegW,fund,deep,modest⟩ := fund139 init early two
  unfold excess39 surplusH at fund deep
  have und := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  unfold excess39 at bank
  have budgetDue := price.1
  let T := 2451
  have t : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 54 := by
    unfold T
    omega
  have low : (v:ℤ) < 2*(high s n - 2*(n:ℤ)) + 2*(high s n - 3*(n:ℤ)) + W + 54 := by omega
  have boundT : T ≤ 2451 := le_rfl
  have fix : (T:ℤ)=2451 := by decide
  obtain ⟨⟨c,side⟩,pn⟩ := support139 (T:=T) boundT nonnegW init modest price t two one uv vm kick run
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


theorem soleDelay139 (init : Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) :
    (2452:ℤ) ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ :=
    extract39 (verified39 init) late many one
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 (opening170 init) one uv vm kick run ne aj pair dense prior
  have lower := switch139 init one uv vm kick run ne aj ad pair dense prior kn nu early two
  have tail := over_span (s:=s) vm 2 (fun k l h => many k (by omega) h)
  have stop := run_end39 (uv.trans vm) kick run one
  omega

#print axioms switch139
#print axioms soleDelay139
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Scale2454.lean

```lean
import Switch139
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {T m n j : ℕ}

theorem terminal2451 (init : Reached s 0) : Terminal89 s 2451 := by
  intro m d h many one
  exact soleDelay139 init h many one

theorem persistent2454 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+546 ≤ T+1) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((546:ℤ) ≤ excess39 s n ∧
      ((T:ℤ)+1 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 (Align.opening170 init))
  | succ j h ih =>
    have step := high_step s j
    have paid : (546:ℤ) ≤ excess39 s j ∧
        ((T:ℤ)+1 ≤ high s j - (j:ℤ) ∨ ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card) ∨
        (∀ r < j+1, 3 ≤ (moves s r).card) := by
      rcases ih (by omega) with prev|prev
      · by_cases dense : 3 ≤ (moves s j).card
        · refine Or.inr ?_
          intro r hr
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with l|l
          · exact prev r l
          exact l.symm ▸ dense
        exact Or.inl ⟨(package138Q init _ prev (lt_of_not_ge dense)).1,Or.inr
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

theorem steady2454 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+546 ≤ T+1) : min (n+18:ℤ) 546 ≤ excess39 s n := by
  rcases persistent2454 init cost late early with dense|price
  · have h := (bridge91 (Align.verified39 init)).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1


theorem ratesFrom2454 (init : Reached s 0) (cost : Terminal89 s T) : Rates80 s 546 T := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n dense two
    have u := (start1270 s init).inputs n dense two
    exact ⟨(package138Q init _ dense two).1,u.2.1⟩
  · exact fun late early => persistent2454 init cost late early
  exact fun late early => steady2454 init cost late early

#print axioms terminal2451
#print axioms ratesFrom2454
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Volume2454.lean

```lean
import Charge139
import Scale2454
import Gain86
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {B T a n N : ℕ}


/- A single unknown delay is charged on the first 175 pairs
and recovered on the last 175 pairs. -/
set_option maxHeartbeats 3000000 in
theorem gain2454 (init : Reached z 0) (price : Price86V z 350) (bill : Rates80 z 546 T)
    (top : 1497 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ) (far : 914 ≤ N) :
    186460 ≤ net50 s 914 := by
  have b := curve50 (verified39 init) (opening170 init) (k:=67)
    (fun i l => cmp i (by omega)) (by decide)
  change (7225:ℤ) ≤ net50 s 152 at b
  obtain ⟨d,_,early,late⟩ := rates139 price init bill
  have g0 := sumRate80 (a:=152) (k:=13) cmp (by omega) ((171:ℤ)) 1 (by
    intro i hi
    have w := bill.steady (n:=152+2*i+1) (by omega) (by omega)
    omega)
  have g1 := sumRate80 (a:=178) (k:=18) cmp (by omega) ((198:ℤ)-d) 2 (by
    intro i hi
    have w := early (178+2*i+1) (by omega) (by omega)
    omega)
  have g2 := sumRate80 (a:=214) (k:=138) cmp (by omega) ((270:ℤ)-d) 1 (by
    intro i hi
    have w := early (214+2*i+1) (by omega) (by omega)
    omega)
  have g3 := sumRate80 (a:=490) (k:=19) cmp (by omega) ((546:ℤ)-d) 0 (by
    intro i hi
    have w := early (490+2*i+1) (by omega) (by omega)
    omega)
  have g4 := sumRate80 (a:=528) (k:=18) cmp (by omega) ((546:ℤ)) 0 (by
    intro i hi
    have w := bill.steady (n:=528+2*i+1) (by omega) (by omega)
    omega)
  have g5 := sumRate80 (a:=564) (k:=175) cmp (by omega) ((546:ℤ)+d) 0 (by
    intro i hi
    have w := late (564+2*i+1) (by omega) (by omega)
    omega)
  norm_num at g0 g1 g2 g3 g4 g5
  omega

theorem middle2454 (init : Reached z 0) (price : Price86V z 350) (bill : Rates80 z 546 T)
    (top : 1497 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ)
    (k : ℕ) (kn : n = 914+2*k) (end' : n+546 ≤ T+2) (room : n ≤ N) :
    186460 + (k:ℤ)*548 ≤ net50 s n := by
  have x := gain2454 init price bill top cmp (by omega)
  have z' := sumRate80 (a:=914) (k:=k) cmp (by omega) 546 0 (by
    intro i hi
    have w := bill.steady (n:=914+2*i+1) (by omega) (by omega)
    omega)
  rw [← kn,zero_mul, add_zero] at z'
  omega

theorem volume2454 (op : ∀ z, Reached z 0 → Rates80 z 546 T)
    (price : ∀ z, Reached z 0 → Price86V z 350)
    (top : 1497 ≤ T) (k j : ℕ) (kn : n = 914+2*k)
    (end' : n+546 ≤ T+2) (lo : T+1 ≤ n+546) (target : N = n+2*j) (hi : N ≤ T+3)
    (s : Strategy) : 186460 + (k:ℤ)*548 + (j:ℤ)*(T+3-(n:ℤ)-j) ≤ net50 s N := by
  obtain ⟨z,init,w⟩ := transfer50 s N (by omega)
  have cmp (i : ℕ) (l : i ≤ N) := (w i l).1
  have p := middle2454 init (price z init) (op z init) top cmp k kn end' (by omega)
  have q := tail86 (op z init) cmp (by omega) lo j (by omega) (by omega)
  rw [← target] at q
  omega

#print axioms gain2454
#print axioms volume2454
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Result2454.lean

```lean
import Volume2454
import Extend89

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset Front Align Deadlines Load Geom

namespace Align

theorem rates2454 (s : Strategy) (init : Reached s 0) : Rates80 s 546 2451 :=
  ratesFrom2454 init (terminal2451 init)

theorem sites533344 (s : Strategy) : 533344 + freed s 2453 ≤ (burn s 2453).card := by
  have h := volume2454 (n:=1906) (N:=2452) rates2454 price139V (by decide) 496 273
    rfl (by decide) (by decide) rfl (by decide) s
  change (533343:ℤ) ≤ net50 s 2452 at h
  obtain ⟨z,init,cmp⟩ := transfer50 s 2453 (by decide)
  have up := linear86 (rates2454 z init) (by decide) 2452 (by decide) (by decide)
  have cap := total_bound z 2452
  have earn := earn50 (cmp 2452 (by decide)).1
  rw [show (2452:ℕ)+1=2453 by decide] at earn
  unfold need at earn
  unfold net50 at h earn
  omega

#print axioms rates2454
#print axioms sites533344
end Align

namespace Geom
variable {s : Strategy} {m K : ℕ}

theorem wide2454 (s : Strategy) : 2454 ≤ widths (burn s 2453) := by
  refine extent80 (b:=1906) (c:=2452) s (by decide) (by decide) ?_
  intro z init
  have h := (rates2454 z init).steady (n:=1906) (by decide) (by decide)
  unfold excess39 at h
  omega

theorem guards2454 (stop : Contained (play s m)) :
    2454 ≤ (rim (burn s m)).card :=
  (extent_final80 (c:=2452) stop (wide2454 s)).trans (perimeter _)

theorem date2454 (stop : Contained (play s m)) : 2454 ≤ m :=
  (guards2454 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

theorem lastRise2454 (s : Strategy) : 533344 + freed s 2453 ≤ (burn s 2453).card := by
  have l : ¬Contained (play s 2453) := fun h => absurd (date2454 h) (by decide)
  have h := slopes l (by decide : 2453 ≤ 2453)
  have w := sites533344 s
  omega

theorem horizon2464 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K) :
    burn s (3*K-2465) = burn s m ∧ Contained (play s (3*K-2464)) := by
  have g := (guards2454 stop).trans budget
  have h := past84 (c:=2452) (t:=3*K-2465) stop budget (by decide) (wide2454 s) (by omega)
  rw [show 3*K-2464 = 3*K-2465+1 by omega]
  exact h

theorem prefix2454 (A : Finset V) (budget : (rim A).card ≤ K) (enough : 2454 ≤ K) :
    check A = true ↔ ∃ p : Strategy, burn p (3*K-2465) = A :=
  finite84 (c:=2452) A budget (by decide) enough wide2454

theorem checker2454 (A : Finset V) : region84 2454 533344 A = true ↔ check A = true := by
  refine region_exact84 (fun p n stop => ⟨extent_final80 (c:=2452) stop (wide2454 p),?_⟩) A
  have h := lastRise2454 p
  have u := card_le_card (Deadlines.upper stop 2453)
  omega

#print axioms wide2454
#print axioms guards2454
#print axioms date2454
#print axioms lastRise2454
#print axioms horizon2464
#print axioms prefix2454
#print axioms checker2454
end Geom

namespace Screening
variable {s : Strategy} {m : ℕ}
theorem screen2454 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ 2454) : ByDate 3420 := by
  have count := lastRise2454 s
  have mono := card_le_card (burn_mono s (by decide : 2453 ≤ 2454))
  refine short80 (r:=966) stop budget (by decide) ?_
  norm_num
  omega
#print axioms screen2454
end Screening

namespace Bridge
theorem schedule2454 (p : ℕ → Point) (legal : Legal p) :
    (∀ t : ℕ, t < 2453 → ∃ v, v ∈ infected p (t+1) ∧ v ∉ infected p t) ∧
    (∃ S : Finset Point, 533344 ≤ S.card ∧ ∀ x, x ∈ S ↔ x ∈ infected p 2453) := by
  constructor
  · intro t early
    exact change82 (k:=2454) (fun _ _ stop => date2454 stop) legal (by omega)
  have u := lastRise2454 (readPlan p)
  exact sites82 legal (by omega)
#print axioms schedule2454
end Bridge
end Bio.hexagonal_grid_firefighter_one_per_turn
```

## Budget2454.lean

```lean
import Result2454
import Horizon96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Euler96 Align
variable {s : Strategy} {m K J : ℕ}

theorem price2454 : Inputs 2454 533344 1518 := by
  refine ⟨by decide,wide2454,?_,by decide,by decide⟩
  intro p
  have := sites533344 p
  change 533344 ≤ (burn p 2453).card
  omega

def limit2454 (K : ℕ) := min (3*K-2465) ((8*K-1518)/3)

theorem search2454 (K : ℕ) :
    Barrier.Wins K ↔ 2454 ≤ K ∧ ∃ p : Strategy,
      (rim (burn p (limit2454 K))).card ≤ K :=
  search96 price2454 K

theorem full2454 (K : ℕ) :
    Barrier.Wins K ↔ ∃ p : Strategy, Contained (play p (limit2454 K)) ∧
      (rim (burn p (limit2454 K))).card ≤ K :=
  full96 price2454 K

theorem uniform2454 (stop : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (no : ¬Barrier.Wins (J-1)) :
    let t := min (3*K-2465) ((9*K-(J+1518))/3)
    burn s t = burn s m ∧ Contained (play s (t+1)) :=
  by_date96 price2454 stop cap no le_rfl

theorem minimum2454 (stop : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (no : ¬Barrier.Wins (K-1)) :
    burn s (limit2454 K) = burn s m ∧ Contained (play s (limit2454 K+1)) :=
  minimum96 price2454 stop cap no

#print axioms price2454
#print axioms search2454
#print axioms full2454
#print axioms uniform2454
#print axioms minimum2454
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Debt141S.lean

```lean
import First60
import Fixed137S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem face141S (s : Strategy) (n : ℕ) (h : sides d a e) :
    tension39 s n d = high s n - 2*(n:ℤ) + H s n d - H s n a - H s n e := by
  unfold tension39
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- At the first triple, each balance is at least half the surplus
minus the parity allowance. -/
theorem start141S (f : priorFour93 s t) (sm : (moves s t).card = 3) (d : D) :
    surplusH s t - 2 ≤ 2*tension39 s t d ∧ 3 ≤ tension39 s t d := by
  let a := left d
  let e := right d
  have h : sides d a e := .inl ⟨rfl,rfl⟩
  have l : sides a d (opp e) := by
    unfold a e
    fin_cases d <;> unfold sides <;> decide
  have r : sides e d (opp a) := by
    unfold a e
    fin_cases d <;> unfold sides <;> decide
  have x := angular103S s t l
  have y := angular103S s t r
  have w := width96 f d
  have total := side_high s t h
  have early := firstThree101S f (by omega)
  have sx := height_rate s t a
  have sy := height_rate s t e
  have dn := h_lo s t d
  have be : bonus (opp e) ≤ 1 := by unfold e;fin_cases d <;> decide
  have ba : bonus (opp a) ≤ 1 := by unfold a;fin_cases d <;> decide
  rw [face141S s t h]
  unfold span at w
  unfold surplusH
  omega

/-- The only face whose balance can fall at a split is between b
and the isolated direction. At that instant the two projections
already give a stronger lower bound on its balance. -/
theorem split141S (p : pattern s t a b c) :
    4*surplusH s t + baseH s t a + baseH s t (opp a) - 3 ≤
      3*tension39 s t (opp c) := by
  have h : sides (opp c) b (opp a) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have x := (joint_heights39 p).1
  have y := (height_bills p).2
  have off := offset_cap a t
  have sign : bonus a ≤ 1 := by fin_cases a <;> decide
  rw [face141S s t h]
  unfold surplusH
  rw [side_high s t p.1]
  omega

#print axioms start141S
#print axioms split141S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## NoTurn142S.lean

```lean
import Debt141S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

/-- The middle of the three last-run dates would be strictly later
than the first triple. The balance bound at this date excludes the alternating triple. -/
theorem middle142S (f : priorFour93 s t) (three : (moves s t).card = 3) (tn : t ≤ n)
    (clean : ¬splitAt s n) (guard : ∀ j, t ≤ j → j ≤ n → ∀ x, 2 ≤ tension39 s j x)
    (h : sides (opp d) a e) (eq : moves s n = {a,d,e})
    (l : lastIdle s n d ≤ lastIdle s n a)
    (r : lastIdle s n d ≤ lastIdle s n e) : False := by
  have lateA : t < lastIdle s n a := by
    by_contra! bad
    have side : sides (opp e) a d := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s n = {a,e,d} := eq.trans (reorder128S _ _ _).2.1
    exact break134S tn f three side rot bad (l.trans bad)
  have lateE : t < lastIdle s n e := by
    by_contra! bad
    have side : sides (opp a) e d := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s n = {e,a,d} := by
      rw [eq]
      exact ((reorder128S a d e).1).trans (reorder128S _ _ _).1
    exact break134S tn f three side rot bad (r.trans bad)
  let y := min (lastIdle s n a) (lastIdle s n e)
  have ty : t ≤ y := le_min lateA.le lateE.le
  have yn : y ≤ n := (min_le_left _ _).trans (idle_bounds s n a).1
  have shape : sides d (opp a) (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have ne : a ≠ e ∧ d ≠ a ∧ d ≠ e ∧ opp d ≠ a ∧ opp d ≠ e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have same : bonus a = bonus d ∧ bonus e = bonus d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have low := altDebt130S (y:=y) shape eq ne same clean
    (le_min l r) (min_le_left _ _) (min_le_right _ _)
  have high := guard y ty yn d
  have total := side_high s y h
  rw [(opp_facts _).2] at total
  rw [face141S _ _ shape] at high
  have sg : 0 ≤ bonus d := by fin_cases d <;> decide
  omega

theorem noAlt142S (f : priorFour93 s t) (three : (moves s t).card = 3) (tn : t ≤ n)
    (clean : ¬splitAt s n) (guard : ∀ j, t ≤ j → j ≤ n → ∀ x, 2 ≤ tension39 s j x)
    (h : sides d a e) (eq : moves s n = {a,e,opp d}) : False := by
  by_cases low : lastIdle s n (opp d) ≤ lastIdle s n a ∧
      lastIdle s n (opp d) ≤ lastIdle s n e
  · have side : sides (opp (opp d)) a e := by rw [(opp_facts _).2];exact h
    have rot : moves s n = {a,opp d,e} := eq.trans (reorder128S _ _ _).2.1
    exact middle142S f three tn clean guard side rot low.1 low.2
  rcases le_total (lastIdle s n a) (lastIdle s n e) with l|r
  · have side : sides (opp a) (opp d) e := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s n = {opp d,a,e} :=
      eq.trans (((reorder128S _ _ _).1).trans (reorder128S _ _ _).1)
    exact middle142S f three tn clean guard side rot (by omega) l
  have side : sides (opp e) a (opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  exact middle142S f three tn clean guard side eq r (by omega)

#print axioms noAlt142S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Paid146S.lean

```lean
import NoTurn142S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- The strict width estimate of First60 improves the parity loss
in the old pair step by one. -/
theorem paid146S (eq : moves s n = {a,left a}) (i : D) :
    min (tension39 s n i) (surplusH s n - 1) ≤ tension39 s (n+1) i := by
  have on (x : D) : active s n x ↔ x = a ∨ x = left a := by
    have m : active s n x ↔ x ∈ moves s n := by simp [moves]
    rw [m,eq,mem_insert,mem_singleton]
  have size : (moves s n).card = 2 := by rw [eq];exact card_pair (different a).1.symm
  have width := short60 ((on a).mpr (.inl rfl)) ((on (left a)).mpr (.inr rfl))
    (fun x h => (on x).mp h) (le_refl n)
    (fun _ l h => (not_lt_of_ge l h).elim) (fun _ l h => (not_lt_of_ge l h).elim)
    (show sides a (left a) (right a) from .inl ⟨rfl,rfl⟩)
  have step := high_step s n
  have up := height_change s n (left i)
  have down := height_change s n (right i)
  have live := height_mono s i (show n ≤ n+1 by omega)
  have impossible : ¬active s n (left i) ∨ ¬active s n (right i) := by
    rw [on,on]
    fin_cases i <;> fin_cases a <;> decide
  have fee : tension39 s n i - 1 ≤ tension39 s (n+1) i := by
    unfold active at impossible
    unfold tension39
    omega
  by_cases fixed : tension39 s n i ≤ tension39 s (n+1) i
  · omega
  have place : ¬active s n i ∧ (active s n (left i) ∨ active s n (right i)) := by
    unfold active at impossible ⊢
    unfold tension39 at fixed
    omega
  have axis : span s n i = span s n (right a) := by
    have here : i = right a ∨ i = opp (right a) := by
      rw [on,on,on] at place
      revert place
      fin_cases i <;> fin_cases a <;> decide
    rcases here with rfl|rfl
    · rfl
    unfold span
    rw [(opp_facts _).2,add_comm]
  have cap := strip_fund39 s n i
  unfold surplusH
  omega

#print axioms paid146S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Last147S.lean

```lean
import Paid146S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- Keep the tension at least two throughout any interval starting
at the first triple and ending before the surplus drops below three. -/
theorem raised147S (f : priorFour93 s t) (sm : (moves s t).card = 3)
    (tn : t ≤ n) (floor : ∀ j, 2 ≤ j → j < n → 3 ≤ surplusH s j) :
    ∀ j, t ≤ j → j ≤ n → ∀ x, 2 ≤ tension39 s j x := by
  have pos : 2 ≤ t := by
    obtain ⟨k,d,a,e,g⟩ := gate94 f (by omega)
    have gap := g.gap
    omega
  induction n,tn using Nat.le_induction with
  | base =>
    intro j l r x
    rw [le_antisymm r l]
    exact le_trans (by decide : (2:ℤ) ≤ 3) (start141S f sm x).2
  | succ n tn ih =>
    have prevFloor (j : ℕ) (l : 2 ≤ j) (r : j < n) := floor j l (by omega)
    have old := ih prevFloor
    intro j l r x
    by_cases early : j ≤ n
    · exact old j l early x
    rw [show j = n+1 by omega]
    have q := floor n (by omega) (by omega)
    have prev := old n tn le_rfl x
    by_cases many : 3 ≤ (moves s n).card
    · exact (le_min prev (by omega)).trans (tense_step39 s n x many (by omega))
    have low : 3*(n:ℤ) ≤ high s n := by unfold surplusH at q;omega
    obtain ⟨a,pair⟩ := healthy_pair39 s n low (maintained39 s n prevFloor).1 (lt_of_not_ge many)
    exact (le_min prev (by omega)).trans (paid146S pair x)

/-- No alternating triple is possible while the running surplus
remains at least three from the second date onward, even if the
history contains earlier two-mover dates. -/
theorem last147S (floor : ∀ j, 2 ≤ j → j < n → 3 ≤ surplusH s j)
    (small : (moves s n).card = 3) (clear : ¬splitAt s n) :
    ∃ d a e, sides d a e ∧ moves s n = {a,d,e} := by
  classical
  have ex : ∃ t, (moves s t).card < 4 := ⟨n,by omega⟩
  let t := Nat.find ex
  have tn : t ≤ n := Nat.find_min' ex (by omega)
  have few : (moves s t).card < 4 := Nat.find_spec ex
  have f : priorFour93 s t := fun j b => le_of_not_gt (Nat.find_min ex b)
  have three : (moves s t).card = 3 := by
    have cnt := before_split s t (fun j b hit => by have := f j b;have := hit.1;omega)
    omega
  obtain ⟨d,a,e,h,eq⟩ := classify129S small clear
  exact ⟨d,a,e,h,eq.resolve_right (noAlt142S f three tn clear (raised147S f three tn floor) h)⟩

#print axioms last147S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Basis154S.lean

```lean
import Debt141S
import Row138S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

/-- The reserve on the two perpendicular directions, at the start
of the isolated mover's final run at the first split. -/
theorem reserve154S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rr : r = lastIdle s t (opp a)) (width : 22 ≤ bonus_width s r b) :
    3 ≤ extra s r a ∧ 3 ≤ extra s r c ∧
    10 ≤ tension39 s r b := by
  have rt : r ≤ t := rr ▸ (idle_bounds s t (opp a)).1
  obtain ⟨y,_,three,_,bound⟩ := firstFall98 p prior
  have bank := bank93 s t
  have spare := sparePos94 s t
  have yr : y ≤ r := by omega
  have paid (d : D) := (postTriple102S s d yr
    (fun j h => prior j (h.trans_le rt)) (by omega)).1
  refine ⟨paid a,paid c,?_⟩
  have w := strip_fund39 s r b
  unfold bonus_width at width
  omega

/-- The adjacent mover and the missing direction in the opposite gap
each have tension comparable to the whole surplus at every split. -/
theorem inner154S (p : pattern s t a b c) :
    surplusH s t - 1 ≤ tension39 s t a ∧
    4*surplusH s t - 3 ≤ 3*tension39 s t (opp c) := by
  have h : sides c a (opp b) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have cap := angular103S s t h
  have hit := (height_bills p).2
  have off := offset_cap a t
  have pay := split141S p
  have z := h_lo s (lastIdle s t a) a
  have y := h_lo s (lastIdle s t (opp a)) (opp a)
  have one : bonus a ≤ 1 ∧ bonus (opp b) ≤ 1 := by
    constructor
    · fin_cases a <;> decide
    fin_cases b <;> decide
  unfold baseH at hit pay
  rw [face141S _ _ p.1]
  unfold surplusH at pay ⊢
  omega

/-- At a first split the quiet side c and the isolated direction
have already accumulated twice the restart surplus, up to one. -/
theorem flanks154S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rr : r = lastIdle s t (opp a)) (uu : u = lastIdle s t a) (width : 22 ≤ bonus_width s r b) :
    2*surplusH s r ≤ tension39 s t c + bonus c ∧
    2*surplusH s r + 7 ≤ tension39 s t (opp a) := by
  have h : sides c a (opp b) ∧ sides (opp c) b (opp a) ∧
      sides (opp a) (opp b) (opp c) ∧ sides b a (opp c) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  obtain ⟨_,_,low⟩ := reserve154S p prior rr width
  have order := run_order p prior
  have ut := (idle_bounds s t a).1
  have rt : r ≤ t := by omega
  have du := (mid_growth p prior).1
  rw [←rr,←uu] at du
  have aa := angular103S s r p.1
  have gg := angular103S s r h.2.1
  obtain ⟨_,bc,bd,_,_,bs⟩ := sign_pattern p.1
  have off := offset_cap a t
  have cr := height_mono s c rt
  have er := height_mono s (opp b) rt
  have ar := height_mono s a (show r ≤ u by omega)
  have ta := idle_run s t a
  unfold baseH at ta
  rw [←uu] at ta
  have tb := height_run (s:=s) (d:=b) rt
    (fun j l f => (idle_bounds s t b).2.2 j (by omega) f)
  have td := height_run (s:=s) (d:=opp a) rt
    (fun j l f => (idle_bounds s t (opp a)).2.2 j (by omega) f)
  obtain ⟨gap,_,grow⟩ := finalOverlap103S p prior rr uu
  have start := side_high s r p.1
  have final := side_high s t p.1
  rw [face141S _ _ h.2.2.2] at low
  rw [face141S _ _ h.1,face141S _ _ h.2.2.1]
  unfold extra at du gap grow
  unfold surplusH
  constructor
  · omega
  omega

#print axioms inner154S
#print axioms flanks154S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Scale155S.lean

```lean
import Basis154S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem fourth155S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rr : r = lastIdle s t (opp a)) (uu : u = lastIdle s t a)
    (ft : 22 ≤ bonus_width s r b) :
    2*bonus_width s r b + 4 ≤ tension39 s t (opp b) := by
  have h : sides (opp b) (opp a) c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  obtain ⟨ea,ec,_⟩ := reserve154S p prior rr ft
  have order := run_order p prior
  have ut : u ≤ t := uu ▸ (idle_bounds s t a).1
  have ru : r ≤ u := by omega
  have mid := (mid_growth p prior).1
  rw [←rr,←uu] at mid
  have rise : surplusH s r + 2 ≤ surplusH s u := by
    rcases row138S p prior rr uu with dense|⟨_,_,_,_,_,_,_,pay⟩
    · have hi := over_span (s:=s) ru 4 dense
      unfold surplusH
      omega
    omega
  have bill := cross98 p prior
  have stay := final_run_bound p prior
  rw [←uu,←rr] at bill
  rw [←uu] at stay
  have bank := bank93 s t
  have spare := sparePos94 s t
  have lag : surplusH s u + 1 ≤ (r:ℤ) := by unfold surplusH;omega
  have er := height_mono s (opp b) ru
  have eu := height_mono s (opp b) ut
  have ar := idle_run s t a
  unfold baseH at ar
  rw [←uu] at ar
  have tb := height_run (s:=s) (d:=b) ut
    (fun j l f => (idle_bounds s t b).2.2 j (by omega) f)
  have td := height_run (s:=s) (d:=opp a) (ru.trans ut)
    (fun j l f => (idle_bounds s t (opp a)).2.2 j (by omega) f)
  have ud := height_run (s:=s) (d:=opp a) ru
    (fun j l f => (idle_bounds s t (opp a)).2.2 j (by omega) (f.trans_le ut))
  have gap := (finalOverlap103S p prior rr uu).2.1
  have off := offset_cap a t
  have one : bonus a ≤ 1 := by fin_cases a <;> decide
  have start := side_high s r p.1
  have middle := side_high s u p.1
  have final := side_high s t p.1
  rw [face141S _ _ h]
  unfold extra at gap
  unfold bonus_width span at ft ⊢
  unfold surplusH at rise lag
  omega

noncomputable def line155S (s : Strategy) (t : ℕ) (a b c : D) :=
  surplusH s t + H s t (opp b) + H s t c + (t:ℤ) - H s t a - 2*((t:ℤ)-H s t b)

theorem single155S (p : pattern s t a b c)
    (prior : ∀ j < t, ¬splitAt s j)
    (rr : r = lastIdle s t (opp a)) (uu : u = lastIdle s t a)
    (ft : 22 ≤ bonus_width s r b) :
    2*line155S s t a b c + 2 ≤ 3*tension39 s t b := by
  have h : sides (opp c) b (opp a) ∧ sides b a (opp c) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  obtain ⟨_,ec,_⟩ := reserve154S p prior rr ft
  have order := run_order p prior
  have rt : r ≤ t := rr ▸ (idle_bounds s t (opp a)).1
  have mid := (mid_growth p prior).1
  rw [←rr,←uu] at mid
  have tb := height_run (s:=s) (d:=b) rt
    (fun j l f => (idle_bounds s t b).2.2 j (by omega) f)
  have td := height_run (s:=s) (d:=opp a) rt
    (fun j l f => (idle_bounds s t (opp a)).2.2 j (by omega) f)
  have gg := angular103S s r h.1
  have tg := rate_from s (opp c) rt
  have gap := (finalOverlap103S p prior rr uu).1
  have off := offset_cap a t
  obtain ⟨_,_,ba,_,_,sg⟩ := sign_pattern p.1
  have start := side_high s r p.1
  have final := side_high s t p.1
  rw [face141S _ _ h.2]
  unfold extra at gap mid ec
  unfold line155S surplusH
  omega

/-- Inputs to the counting theorem, given numerically by any
compatible first-split package. -/
def Scale155S (s : Strategy) (J : ℤ) : Prop :=
  ∀ t a b c, pattern s t a b c → (∀ j < t, ¬splitAt s j) →
    let r := lastIdle s t (opp a)
    J+1 ≤ surplusH s t ∧ J ≤ 2*surplusH s r ∧
    22 ≤ bonus_width s r b ∧ J ≤ 2*bonus_width s r b + 4 ∧
    3*J ≤ 2*line155S s t a b c + 4

/-- The six simultaneous tension bounds, with parity correction. -/
theorem all155S {J : ℤ} (scale : Scale155S s J) (pos : 0 ≤ J) (p : pattern s t a b c)
    (prior : ∀ j < t, ¬splitAt s j) (x : D) :
    J ≤ tension39 s t x + bonus x := by
  have zero : 0 ≤ bonus x := by fin_cases x <;> decide
  obtain ⟨qa,qr,width,weak,line⟩ := scale t a b c p prior
  obtain ⟨ha,hg⟩ := inner154S p
  obtain ⟨hc,hd⟩ := flanks154S p prior rfl rfl width
  have he := fourth155S p prior rfl rfl width
  have hb := single155S p prior rfl rfl width
  have choose : x=a ∨ x=b ∨ x=c ∨ x=opp a ∨ x=opp b ∨ x=opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases x <;> decide
  rcases choose with h|h|h|h|h|h <;> rw [h] at zero ⊢ <;> omega

#print axioms all155S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Quota145S.lean

```lean
import Debt141S
import Charge70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


noncomputable def aligned145S (s : Strategy) (r n : ℕ) (a b c : D) :=
  ((range n).filter fun k => r ≤ k ∧ moves s k = {a,b,opp c}).card

/-- The height gain beyond the surplus counts only exact triples
of the indicated shape. -/
theorem count145S (h : sides a b c) (rn : r ≤ n)
    (many : ∀ j < n, 3 ≤ (moves s j).card)
    (run : ∀ j, r ≤ j → j < n → active s j b ∧ active s j (opp c)) :
    H s n a - H s r a ≤ surplusH s n - surplusH s r + aligned145S s r n a b c := by
  classical
  induction n,rn using Nat.le_induction with
  | base => omega
  | succ n rn ih =>
    have prev := ih (fun j l => many j (by omega))
      (fun j l t => run j l (by omega))
    have step := high_step s n
    have cap := height_change s n a
    have live := run n rn (by omega)
    have num := many n (by omega)
    unfold surplusH aligned145S at prev ⊢
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
      omega
    rename_i absent
    by_cases on : active s n a
    · have four : 4 ≤ (moves s n).card := by
        by_contra! bad
        have three : (moves s n).card = 3 := by omega
        have eq := precise102S three on live.1 live.2 (by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide)
        exact absent ⟨rn,eq⟩
      omega
    unfold active at on
    omega

/-- In the run preceding the first adjacent pair b and opposite c,
the balance on the older member b must be paid by exact triples
with the continuing third mover a. -/
theorem quota145S (h : sides a b c) (many : ∀ j < n, 3 ≤ (moves s j).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (old : lastIdle s n b ≤ lastIdle s n (opp c))
    (rr : r = lastIdle s n (opp c)) :
    tension39 s r b ≤ aligned145S s r n a b c + bonus a := by
  have rn := (idle_bounds s n (opp c)).1
  by_cases pos : 1 ≤ r
  swap
  · have h0 : ∀ d, H s 0 d = 0 := by
      intro d
      have x := h_lo s 0 d
      have w := height_rate s 0 d
      omega
    have sg : 0 ≤ bonus a := by fin_cases a <;> decide
    rw [show r = 0 by omega]
    simp [tension39,high,h0]
    omega
  obtain ⟨k,_,start,off⟩ := prev_idle (s:=s) (t:=n) (a:=opp c) (k:=0) (by omega)
  have charge := twoCharge70O h (show r ≤ n by omega) ⟨k,start.trans rr.symm,off⟩ ab ag two
  have run (j : ℕ) (l : r ≤ j) (t : j < n) : active s j b ∧ active s j (opp c) :=
    ⟨(idle_bounds s n b).2.2 j (by omega) t,(idle_bounds s n (opp c)).2.2 j (by omega) t⟩
  have line₁ := height_run (s:=s) (d:=b) (show r ≤ n by omega) (fun j l t => (run j l t).1)
  have line₂ := height_run (s:=s) (d:=opp c) (show r ≤ n by omega) (fun j l t => (run j l t).2)
  have count := count145S h (show r ≤ n by omega) many run
  have side : sides b a (opp c) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  rw [face141S _ _ side]
  unfold surplusH at count
  omega

#print axioms quota145S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Run149S.lean

```lean
import Quota145S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- The height gain beyond the surplus counts only exact triples
of the indicated shape. -/
theorem count149S (h : sides a b c) (rn : r ≤ n)
    (many : ∀ j, r ≤ j → j < n → 3 ≤ (moves s j).card)
    (run : ∀ j, r ≤ j → j < n → active s j b ∧ active s j (opp c)) :
    H s n a - H s r a ≤ surplusH s n - surplusH s r + aligned145S s r n a b c := by
  classical
  induction n,rn using Nat.le_induction with
  | base => omega
  | succ n rn ih =>
    have prev := ih (fun j l t => many j l (by omega))
      (fun j l t => run j l (by omega))
    have step := high_step s n
    have cap := height_change s n a
    have live := run n rn (by omega)
    have num := many n rn (by omega)
    unfold surplusH aligned145S at prev ⊢
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
      omega
    rename_i absent
    by_cases on : active s n a
    · have four : 4 ≤ (moves s n).card := by
        by_contra! bad
        have three : (moves s n).card = 3 := by omega
        have eq := precise102S three on live.1 live.2 (by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide)
        exact absent ⟨rn,eq⟩
      omega
    unfold active at on
    omega


/-- The first pair in a fixed common run pays the same bill,
even if other pairs or sole-mover dates occurred earlier. -/
theorem local149S (h : sides a b c) (rn : r ≤ n)
    (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (run : ∀ j, r ≤ j → j ≤ n → active s j b ∧ active s j (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c) :
    tension39 s r b ≤ aligned145S s r n a b c + bonus a := by
  classical
  have ex : ∃ w, r ≤ w ∧ w ≤ n ∧ ∀ i, active s w i → i=b ∨ i=opp c := ⟨n,rn,le_rfl,two⟩
  let w := Nat.find ex
  obtain ⟨rw,wn,pair⟩ : r ≤ w ∧ w ≤ n ∧ ∀ i, active s w i → i=b ∨ i=opp c := Nat.find_spec ex
  have dense (j : ℕ) (l : r ≤ j) (t : j < w) : 3 ≤ (moves s j).card := by
    by_contra! few
    apply Nat.find_min ex t
    refine ⟨l,by omega,?_⟩
    intro i ai
    by_contra! ne
    obtain ⟨ab,ag⟩ := run j l (by omega)
    have distinct : b ≠ opp c := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
    have ss : ({i,b,opp c} : Finset D) ⊆ moves s j := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases hx with rfl|rfl|rfl <;> assumption
    have cnt := card_le_card ss
    simp [ne.1,ne.2,distinct] at cnt
    omega
  obtain ⟨ab,ag⟩ := run w rw wn
  have charge := twoCharge70O h rw kick ab ag pair
  have keep (j : ℕ) (l : r ≤ j) (t : j < w) := run j l (t.le.trans wn)
  have line₁ := height_run (s:=s) (d:=b) rw (fun j l t => (keep j l t).1)
  have line₂ := height_run (s:=s) (d:=opp c) rw (fun j l t => (keep j l t).2)
  have count := count149S h rw dense keep
  have side : sides b a (opp c) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have extend : aligned145S s r w a b c ≤ aligned145S s r n a b c := by
    apply card_le_card
    exact filter_subset_filter _ (range_mono wn)
  rw [face141S _ _ side]
  unfold surplusH at count
  omega

/-- Every adjacent pair requires consecutive triples with the older
direction at the centre during the current uninterrupted common run.
The bound uses the older direction's tension at its start. -/
theorem every149S (h : sides a b c)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (old : lastIdle s n b ≤ lastIdle s n (opp c))
    (rr : r = lastIdle s n (opp c)) :
    tension39 s r b ≤ aligned145S s r n a b c + bonus a := by
  have rn := (idle_bounds s n (opp c)).1
  by_cases pos : 1 ≤ r
  swap
  · have h0 : ∀ d, H s 0 d = 0 := by
      intro d
      have x := h_lo s 0 d
      have w := height_rate s 0 d
      omega
    have sg : 0 ≤ bonus a := by fin_cases a <;> decide
    rw [show r = 0 by omega]
    simp [tension39,high,h0]
    omega
  obtain ⟨k,_,start,off⟩ := prev_idle (s:=s) (t:=n) (a:=opp c) (k:=0) (by omega)
  apply local149S h (by omega) ⟨k,start.trans rr.symm,off⟩ _ two
  intro j l t
  rcases t.eq_or_lt with e|e
  · subst j;exact ⟨ab,ag⟩
  exact ⟨(idle_bounds s n b).2.2 j (by omega) e,(idle_bounds s n (opp c)).2.2 j (by omega) e⟩

#print axioms every149S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Hold156S.lean

```lean
import Scale155S
import Run149S
import Paid146S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {x y w : D} {L J : ℤ}

/-- At any adjacent pair, the newer direction's run started
strictly after the first split. No assumption about earlier pairs. -/
theorem late156S (pre : ∀ j < t, ¬splitAt s j)
    (h : sides a b c) (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (old : lastIdle s n b ≤ lastIdle s n (opp c)) :
    t < lastIdle s n (opp c) := by
  have side : sides b (opp c) a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have short := short60 ab ag two (idle_bounds s n (opp c)).1
    (fun j l z => (idle_bounds s n b).2.2 _ (old.trans l) z)
    (idle_bounds s n (opp c)).2.2 side
  by_contra! bad
  have wide := (four_before s a (t:=lastIdle s n (opp c))
    (fun j l => pre _ (l.trans_le bad))).1
  unfold span at short
  omega

theorem opening156S (pre : ∀ j < t, ¬splitAt s j)
    (early : 2 ≤ n) (nt : n ≤ t) : 3 ≤ surplusH s n := by
  have two := second_moves s
  have high := first_high s
  have rise := high_step s 1
  have span := over_span (s:=s) early 3 (fun j _ e =>
    before_split s j (fun k l => pre k (by omega)))
  unfold surplusH
  norm_num at rise
  omega

theorem hold156S (scale : Scale155S s J) (p : pattern s t x y w)
    (pre : ∀ j < t, ¬splitAt s j) (tr : t ≤ r)
    (lo : 2 ≤ L) (hi : L ≤ J)
    (floor : ∀ j, t ≤ j → j < r → L+1 ≤ surplusH s j) (d : D) :
    L ≤ tension39 s r d + bonus d := by
  induction r,tr using Nat.le_induction with
  | base => exact hi.trans (all155S scale (by omega) p pre d)
  | succ r tr ih =>
    have prev := ih (fun j l h => floor j l (by omega))
    have q := floor r tr (by omega)
    have z : 0 ≤ bonus d := by fin_cases d <;> decide
    by_cases many : 3 ≤ (moves s r).card
    · have step := tense_step39 s r d many (by omega)
      omega
    have old (j : ℕ) (early : 2 ≤ j) (jr : j < r) : 3 ≤ surplusH s j := by
      rcases le_total t j with e|e
      · exact le_trans (by omega) (floor j e (by omega))
      exact opening156S pre early e
    have low : 3*(r:ℤ) ≤ high s r := by unfold surplusH at q;omega
    obtain ⟨a,pair⟩ := healthy_pair39 s r low (maintained39 s r old).1 (lt_of_not_ge many)
    have step := paid146S pair d
    omega

/-- Up to the start of a pair's current common run, the lowest
surplus since the first split provides a uniform quota. The pair
itself may fall much later, after further pairs and a surplus loss. -/
theorem quota156S (scale : Scale155S s J) (p : pattern s t x y w)
    (pre : ∀ j < t, ¬splitAt s j)
    (h : sides a b c) (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (old : lastIdle s n b ≤ lastIdle s n (opp c))
    (lo : 2 ≤ L) (hi : L ≤ J)
    (floor : ∀ j, t ≤ j → j < lastIdle s n (opp c) → L+1 ≤ surplusH s j) :
    L-1 ≤ (aligned145S s (lastIdle s n (opp c)) n a b c : ℤ) := by
  have tr := late156S pre h ab ag two old
  have tgt := hold156S scale p pre tr.le lo hi floor b
  have press := every149S h ab ag two old rfl
  have sign := (sign_pattern h).1
  omega

#print axioms hold156S
#print axioms quota156S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Count157S.lean

```lean
import Hold156S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {x y w : D} {J : ℤ}

noncomputable def earlier157S (s : Strategy) (r : ℕ) :=
  ((range r).filter fun j => ∃ i, moves s j = {i,left i}).card

theorem earlierMono157S (s : Strategy) (le : n ≤ r) : earlier157S s n ≤ earlier157S s r := by
  apply card_le_card
  exact filter_subset_filter _ (range_mono le)

/-- The first J−2 losses of surplus after a split can only be pairs
of adjacent movers, each spending one unit. -/
theorem price157S (scale : Scale155S s J) (p : pattern s t x y w) (pre : ∀ j < t, ¬splitAt s j)
    (tr : t ≤ r) (few : (earlier157S s r : ℤ) + 2 ≤ J) :
    ∀ j, t ≤ j → j ≤ r → J+1 ≤ surplusH s j + earlier157S s j := by
  induction r,tr using Nat.le_induction with
  | base =>
    intro j l h
    rw [le_antisymm h l]
    have base := (scale t x y w p pre).1
    omega
  | succ r tr ih =>
    have le := earlierMono157S s (show r ≤ r+1 by omega)
    have old := ih (by omega)
    intro j l h
    by_cases done : j ≤ r
    · exact old j l done
    rw [show j = r+1 by omega]
    have prev := old r tr le_rfl
    have step := high_step s r
    by_cases many : 3 ≤ (moves s r).card
    · unfold surplusH at prev ⊢
      omega
    have paid (k : ℕ) (early : 2 ≤ k) (kr : k < r) : 3 ≤ surplusH s k := by
      rcases le_total t k with tk|kt
      · have hi := old k tk kr.le
        have m := earlierMono157S s kr.le
        omega
      exact opening156S pre early kt
    have low : 3*(r:ℤ) ≤ high s r := by unfold surplusH at prev;omega
    have pair := healthy_pair39 s r low (maintained39 s r paid).1 (lt_of_not_ge many)
    have two : (moves s r).card = 2 := by
      obtain ⟨i,eq⟩ := pair
      rw [eq]
      exact card_pair (different i).1.symm
    have add : earlier157S s (r+1) = earlier157S s r + 1 := by
      unfold earlier157S
      rw [range_add_one,filter_insert,if_pos pair,card_insert_of_notMem (by simp)]
    unfold surplusH at prev ⊢
    omega

/-- For any adjacent pair, the consecutive triples with older
direction at the centre in its current common run and the adjacent
pairs strictly before this run together number at least J−1. -/
theorem any157S (scale : Scale155S s J) (h : sides a b c)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (old : lastIdle s n b ≤ lastIdle s n (opp c)) :
    J-1 ≤ (earlier157S s (lastIdle s n (opp c)) : ℤ) +
      aligned145S s (lastIdle s n (opp c)) n a b c := by
  classical
  let r := lastIdle s n (opp c)
  have ex : ∃ t, splitAt s t := by
    by_contra! no
    exact lt_irrefl r (late156S (fun j (_ : j < r) => no j) h ab ag two old)
  let t := Nat.find ex
  have pre : ∀ j < t, ¬splitAt s j := fun j l => Nat.find_min ex l
  obtain ⟨x,y,w,p⟩ := orient (show splitAt s t from Nat.find_spec ex)
  have tr : t < r := late156S pre h ab ag two old
  by_cases enough : J-1 ≤ (earlier157S s r : ℤ)
  · unfold r at enough;omega
  have prev := price157S scale p pre tr.le (by omega)
  have floor (j : ℕ) (l : t ≤ j) (u : j < r) :
      J - (earlier157S s r : ℤ) + 1 ≤ surplusH s j := by
    have lo := prev j l u.le
    have le := earlierMono157S s u.le
    omega
  have due := quota156S scale p pre h ab ag two old
    (L:=J - (earlier157S s r : ℤ)) (by omega) (by omega) floor
  unfold r at due
  omega

theorem first157S (scale : Scale155S s J) (h : sides a b c)
    (many : ∀ j < n, 3 ≤ (moves s j).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (old : lastIdle s n b ≤ lastIdle s n (opp c)) :
    J-1 ≤ (aligned145S s (lastIdle s n (opp c)) n a b c : ℤ) := by
  have paid := any157S scale h ab ag two old
  have none : earlier157S s (lastIdle s n (opp c)) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hit
    obtain ⟨lo,i,eq⟩ := mem_filter.mp hit
    have high := many j ((mem_range.mp lo).trans_le (idle_bounds s n (opp c)).1)
    rw [eq,card_pair (different i).1.symm] at high
    omega
  omega

#print axioms any157S
#print axioms first157S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Count160S.lean

```lean
import Count157S
import Split139O
import Lines138Q
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem scale160S (init : Align.Reached s 0) : Scale155S s 54 := by
  intro t a b c p pre
  have q := pattern139O p pre
  have f := reserve139O p pre
  obtain ⟨_,_,_,line,_⟩ := prices138Q init p pre q f
  dsimp only [Lines138Q,flank71O] at line
  have bill := line.1
  dsimp only [line155S]
  have := f.2 b
  have r := f.1
  omega

/-- At the first date with fewer than three movers, choose the older
member of the adjacent pair as the centre. There have already
been at least 53 triples of this exact orientation during their
current joint run. -/
theorem firstPair160S (init : Align.Reached s 0)
    (many : ∀ j < n, 3 ≤ (moves s j).card) (few : (moves s n).card < 3) :
    ∃ a b c, sides a b c ∧ moves s n = {b,opp c} ∧
      lastIdle s n b ≤ lastIdle s n (opp c) ∧
      53 ≤ aligned145S s (lastIdle s n (opp c)) n a b c := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many few
  have pick : ∃ a b c, sides a b c ∧ moves s n = {b,opp c} ∧
      lastIdle s n b ≤ lastIdle s n (opp c) := by
    rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with old|old
    · refine ⟨right i,i,opp (left i),?_,?_,?_⟩
      · fin_cases i <;> unfold sides <;> decide
      · rw [(opp_facts _).2,eq]
      rwa [(opp_facts _).2]
    refine ⟨opp (right i),left i,opp i,?_,?_,?_⟩
    · fin_cases i <;> unfold sides <;> decide
    · rw [(opp_facts _).2,eq,pair_comm]
    rwa [(opp_facts _).2]
  obtain ⟨a,b,c,h,steps,old⟩ := pick
  have on (x : D) : active s n x ↔ x=b ∨ x=opp c := by
    have m : active s n x ↔ x ∈ moves s n := by simp [moves]
    rw [m,steps,mem_insert,mem_singleton]
  have quota := first157S (scale160S init) h many ((on b).mpr (.inl rfl))
    ((on _).mpr (.inr rfl)) (fun x => (on x).mp) old
  exact ⟨a,b,c,h,steps,old,by omega⟩

#print axioms scale160S
#print axioms firstPair160S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

</details>
