# At least 1,433 guards on the honeycomb, and an exact finite test at each budget

A partial result for [one firefighter on the hexagonal grid](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) by jamesl34j using Codex, GPT-6. **The unrestricted problem remains open.** In the model of [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) with one initial fire, we prove the following.

* Every winning region has at least **1,433 distinct exterior neighbours**. Any win needs at least that many turns. For the brick-wall schedules of [#35](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/35) we prove strict growth at every step from $t$ to $t+1$ for $t<1432$ and **at least 187,975 infected sites at date 1432**.
* For each fixed budget $K$ of boundary guards, it suffices to look for a play whose boundary fits the budget at the single date $h(K)$ below. The new geometric estimate improves the leading coefficient of the search horizon from $3$ to $8/3$. This statement quantifies over all budgets. No exhaustive search up to that date has been made.

The earlier [23957](https://github.com/jamesl34j/left-to-solve-biology/blob/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md) and [23966](https://github.com/jamesl34j/left-to-solve-biology/blob/c9785ce8e4555f058455a608793bb24e6c8f71da/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-28.md) contain the prerequisite modules, including the normal forms and deadline checks by [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), the contributions of thatoneguy006 and PythonProgrammer77 and the previous switching and screening estimates. The earlier sources remain unchanged. This argument can be checked independently of our recent note on the first three movers (23991).

## The two restart dates

Use the six adjusted heights $H_i$, each the maximum of twice a signed coordinate minus its sign times the parity bit. Each advances by zero or one on each turn. Write $H$ for their sum, $W_i=H_i+H_{\bar i}$ for the width in direction $i$, $q(s)=H(s)-3s$, and $Q(s)=H(s)-2s$. At date $s$ a mover is a direction about to advance. Its run starts at the first turn following the last miss, or at zero if there is none.

Work in a normalized play as in the earlier notes. Let $n$ be the first date with fewer than three movers. The two remaining movers $i,j$ are adjacent. Write $u\le r$ for the starts of their final runs up to $n$. A split is a triple containing an opposite pair. Let $t$ be the first split. As in `Package87O` there is a critical split $v$ with $t\le v<r$ at which the width of the third axis equals $Q(v)$. Put $p=q(v)\ge38$.

**Step 1.** If $u\le v$, then $Q(n)\ge338$. If $u\le t$, use the last crossing of the third-axis threshold before $n$. On this interval the old mover persists, and the other mover must restart after the crossing. Tracking the first intervening triple with both neighbours of the old mover gives an increase of at least 56 in the three-mover surplus and $Q(n)\ge340$ (`Last93` through `Stay93`). If $t<u\le v$, use `delay82O` at the critical split and preserve the width from $t$ when estimating the old mover. Together with the two run charges this gives
$$
 Q(n)\ge 6p+2W_i(t)-2\ge338
$$
by `allSpan71O`. See `stayed100`. For $u>v$ the width on either moving axis at $v$ is at least $2p-2$. For the axis of the third mover of the split this uses the run length. For the other one combine `joint_heights39` at $v$ with the corner inequality. Thus $Q(n)<338$ forces $W_d(n)+\mathrm{lastIdle}_d(n)\ge n+74$ for both movers $d$ (`apart100`).

**Step 2.** We can raise the earlier $Q(n)\ge320$ to $Q(n)\ge330$. Suppose $v<u$. When the remaining mover of the critical split, outside its opposite pair, began its run at or after $t$, use `age50` and `youngPrices71O`. Otherwise $v+p\ge132$. By `cut87O`, at date $v$ the quantity
$$
 D_x=v+p+H_x(v)-H_{\mathrm{left}(x)}(v)-H_{\mathrm{right}(x)}(v)-3
$$
is at least 54 for every mover and at least 92 for both members of the opposite pair.

Use the first date $z\ge u$ with fewer than four movers. Then $q(z)\ge p+z-u$. The two run charges force $z<n$, so this is a triple $i,x,y$. If $x,y$ have been moving since $v$, each of their front sizes $F_d$ satisfies $2F_d(z)+D_d\le p+z+2$. But the pair must cover $2F_x(z)+2F_y(z)\ge p+z+1$ by charging the run of $i$. Hence $p+z\ge143$. If one of $x,y$ restarted, use `charge85O` to charge two new run starts against a third direction that was moving at $v$. If no member of the triple moved at $v$, all three can be charged at once since the doubled axis is absent. These cases give $z-v\ge18$. This is `alone101`.

The earlier `wait87O` implies $r-v+q(n)-p\ge54$. Also $u+r+2q(n)+1\le Q(n)$. Adding the bounds now gives
$$
 Q(n)\ge(v+p)+(z+p)+55\ge132+143+55=330.
$$
This is `twoDates101`, applied in `Pair101`.

**Step 3.** Write $R=Q(n)$ and $q=q(n)$. We can retain the same number $W$ on both axes, in the sense that $W_d(n)+\mathrm{lastIdle}_d(n)\ge n+W$ for each remaining mover. Use 74 if $R<338$. Otherwise take 48 if $q<94$, by the first-split width estimate and `stayed93`. In the remaining case take zero. In all three cases
$$
 4R+q+W-2\ge1430.
$$
This is `resources101`. Carry $W$ through the corner and switching estimates of 23966. The key change is that the charge for a mover $i$ at $n$ is now $2\,\mathrm{tension}_i+\mathrm{lastIdle}_i\ge q+W-2$, including the older mover. When a previously absent neighbour enters a pair while the other member runs continuously, retain the same $W$ in the bound for the date of entry (`switching101`). At the first sole mover $m$, this gives $H(m)-m\ge1431$ (`soleDelay101`).

The rate transfer and perimeter argument now work with $B=330,T=1430$. The volume calculation starts with 2,638 at date 86. The first 113 pairs and a later 113 pairs cancel the same unknown delay from `rates86`. At date 558 we obtain 70,281. The final estimate is
$$
 70281+272\cdot332+165(1433-1102-165)=187975.
$$
For the precise bridge to the scheduled version see `Bridge.schedule1433`. For a boundary of at most 1,433, `Screening.screen1433` also implies some win by date 1,984. That last implication allows a different region and budget.

## A shorter search horizon

For a finite winning region $A$, let $R$ be the set of exterior neighbors, including guards in holes, and assume $|R|\le K$. Let $T$ be **any** first infection time in $A$. Suppose every win needs at least $J$ guards. Then

$$3T+J+925\le9K.$$

In particular, every winner with the smallest achievable budget satisfies $3T+925\le8K$. Define

$$h(K)=\min\{3K-1444,\lfloor(8K-925)/3\rfloor\}$$

with natural subtraction. A win within budget $K$ exists if and only if $K\ge1433$ and some play at date $h(K)$ has an infected set with at most $K$ exterior neighbors. The second term gives a strictly earlier date for $K\ge3408$. The actual test inspects the whole finite prefix through its endpoint. A strategy in this test need not yet protect the entire boundary. Its guard placements can be reordered to give full containment at the same date. For a least-budget winner the original play has its final infected set by $h(K)$ and its full boundary protected by $h(K)+1$.

## A dual graph bound

Represent the honeycomb sites by elementary triangles of the triangular tiling. An occupied set $E$ of sites gives a complex formed by their triangles. Write $e$ for its edge perimeter, and $v$ for the number of distinct triangle corners, counting shared corners once. If $E$ is connected and nonempty, then

$$2v\le|E|+e+2.$$

Here is a direct proof allowing holes and shared corners. Orient the honeycomb as in the brick-wall coordinates $(i,j,\epsilon)$. In a dual lattice basis, each coordinate pair $(i,j)$ labels the two unit triangles in one lattice parallelogram. Their common edge is the diagonal. For parity zero remove that diagonal. For parity one remove the side shared with parity zero at $(i+1,j)$. These choices point to higher rank $2i+\epsilon$, so the removed edges are distinct.

The remaining graph on the $v$ corners stays connected. Otherwise color a component differently from its complement. A removed edge changing color forces another color change on one of the other two sides of its triangle. That edge must have been removed by a triangle of lower rank. This contradicts minimal rank among removed edges changing color. Therefore every triangle is monochromatic, and adjacent occupied triangles agree. The total edge count before removal was $(3|E|+e)/2$, and at least $v-1$ edges remain. This proves the bound.

Consider the hexagonal faces meeting $E$. There are $v$ of them. Count positions on those faces where a site and both of its neighbors along the face are outside $E$. Of $6v$ positions, remove the $3|E|$ occupied ones, then the two oriented sets of exterior positions immediately following or preceding a crossing, each of size $e$. The overlap of the last two sets has size $q=\sum_g\binom{u_g}{2}$, where $g$ runs over exterior neighbors of $E$ and $u_g$ counts its neighbors in $E$. Thus the remaining count is at most $e+q+6$.

## Charging late contacts

First assume there are no single-site holes, so $u_g$ is 1 or 2 on the rim of $E$. Let $L$ be a late set disjoint from $E$ and without edges to $E$. Select any guard set $G$. Put $z_g=|N(g)\cap L|$ for a selected rim site and zero otherwise. For every ordered choice of one early and one late neighbor at a selected guard, follow the two edges through that guard. This selects a unique hexagonal face and charges the corner at the late neighbor on that face. That position and both neighbors are outside $E$. Charges from the same orientation are distinct.

Let $c$ count positions charged from both orientations. Then

$$\sum_g u_g z_g \le e+q+6+c.$$

Write $D=G\cap\operatorname{rim} E$, $d=|D|$, $Z_D=\sum z_g$ and $u=\sum_{g\in D} u_g$. Checking $u_g\in\{1,2\}$ and $0\le z_g\le3-u_g$ gives two useful estimates

$$2Z_D\le3|\operatorname{rim} E|+c+6,\qquad
 Z_D+4d\le3|\operatorname{rim} E|+2u+c+6.$$

For example, in the second estimate use $z_g+4+u_g+\binom{u_g}{2}\le3+2u_g+u_gz_g$ at selected sites. At the others use $u_g+\binom{u_g}{2}\le3$. The first estimate uses $2z_g+u_g+\binom{u_g}{2}\le3+u_gz_g$ throughout.

For an arbitrary connected early set, first fill all exterior sites with three early neighbors. The remaining rim and its early contact counts are unchanged, apart from deleting the filled sites. Filling preserves connectedness and creates no edges to $L$. Undoing this change preserves the inequalities. A restored site has zero late contacts and three early contacts.

## A moving cut in a winning region

Let $C_i$ be the radius-$i$ ball in $A$ about the origin and $\Delta_i=|C_{i+1}\setminus C_i|$. Fix $t+5<J$. Take $E=C_t$, $L=A\setminus C_{t+1}$ and $G=R$. A doubly charged corner in $L$ must have both of its neighbors on the face in $R$. Its base has exactly one neighbor in $A$, and this last edge determines the corner uniquely. Hence $c\le\ell$, where $\ell$ is the number of degree-one sites of $A$ in $L$.

Write $Z$ for all edges from $R$ into $L$. Each guard outside $D$ has at most three late neighbors. The two estimates become

$$2Z+6d\le6K+3|\operatorname{rim} E|+\ell+6,$$
$$Z+7d\le3K+3|\operatorname{rim} E|+2u+\ell+6.$$

Also $t+3\le|\operatorname{rim} E|\le d+\Delta_t$. The upper bound lists guards and new infections. For the lower bound, a rim of size at most $t+2$ would yield an escape at cost at most $t+5$ by the earlier prefix lemma.

Let $W$ count occupied zigzag lines in the three directions, $M$ count maximal occupied segments on these lines, and $P$ count guards in $R$ with at least two neighbors in $A$. Existing estimates give

$$Z+u\le M\le3K-W-6,\qquad M+W\le2K+P,\qquad 6(|A|+P)\le W^2.$$

The first inequality uses that $M$ counts the edges crossing out of $A$. For a long shortest path to the target, the earlier segment argument gives $M\ge T+5$. In particular $T+W+11\le3K$.

For $T\ge t+4$ we claim

$$T\le t+1+Z-\ell+\Delta_{t+1}.$$

Retain only the sites of $L$ with at least two neighbors in $L$. Every vertex from date $t+3$ to $T-1$ on a shortest path to the target is retained. Count three segment labels at the first such vertex and a new label per step, just as in the straight-line shortcut argument. This requires at least $T-(t+1)$ retained segments. Count their boundary edges. Edges to $R$ cost at most $Z-2\ell$, since each deleted degree-one site had at least two exterior neighbors. Edges to those deleted sites cost at most $\ell$. The others charge distinct sites in $C_{t+2}\setminus C_{t+1}$. An edge into $C_{t+1}$ charges its retained endpoint, which has at most one earlier neighbor. An edge into a discarded late site of degree at least two in $A$ charges that discarded endpoint, which lies in this layer and has at most one late neighbor.

Substitution gives

$$2T+t+1\le6K+6\Delta_t+2\Delta_{t+1},$$
$$3T+t+2W+15\le9K+7\Delta_t+3\Delta_{t+1}.$$

In the second estimate substitute $u\le3K-W-6-Z$ first. Small $T$ follows directly from $t+5<K$ and $W\le K$.

## Summing and keeping both ends

More generally assume that on day $B-1$ every strategy has width at least $B\ge16$ and at least $S$ infected sites. For any natural $b$ satisfying

$$b+9\le2B,\qquad 10b^2+37943+80B<1290b+40S,$$

we prove $3T+J+b\le9K$. The present instance is $(B,S,b)=(1433,187975,925)$.

Assume the opposite. Then $J\le T$, $J\ge3W+34-b$, $P\ge3W+28-b$, and $T-J\ge5W+57-2b$. Choose $r=2W-b-9$ and $n=J-5-r\ge W+38$. Sum the second cut estimate for $n\le t<n+r$. The layer sizes telescope. At both final cuts there must still be at least $T-J$ sites to come. The area bound now gives

$$3r(6T+2n+r+4W+29)+60(|C_n|+P+T-J)\le54rK+10W^2.$$

Every step from $B-1$ through $n$ adds at least two sites, since a smaller next layer would contradict the lower rim bound and the wall budget. Thus $|C_n|\ge S+2n-2(B-1)$ and $|C_n|+P+T-J\ge S+163+10W-2B-3b$. The contrary assumption also yields $6T+2n+r+4W+29\ge18K+4W+21-2b-r$.

After substituting, the left side exceeds the right by at least

$$\frac{(2W+363-6b)^2+3(1290b+40S-10b^2-37943-80B)}{2}>0.$$

This contradiction proves the time bound. At a least achievable budget take $J=K$. For any larger budget use a least-budget winning strategy and monotonicity of the horizon. Conversely, at a horizon at least as large as $K$, an infected set with rim at most $K$ admits the existing deadline rescheduling argument. This proves the finite test.

## Lean review map

All names below are relative to `Bio.hexagonal_grid_firefighter_one_per_turn.Geom`. The main modules are `Horizon96` and `Budget1433`.

* `Euler96.euler` proves the connected dual graph bound. `Euler96.space` counts available angles.
* `Euler96.angles` and `Euler96.weighted` give the two charges. `Euler96.at_most_one` bounds collisions. `Euler96.ledger` restores the holes.
* `Shift96.trim_upper` charges a shortest path inside the trimmed tail. `Euler96.cuts` combines the local estimates. `Euler96.window` performs the telescoping sum.
* `Euler96.Inputs` packages the width and area assumptions, with the updated numerical instance `price1433`. `Euler96.saving` and `Euler96.best_time` are the time estimates.
* `by_date96` gives the same-play result for any known lower bound $J$. `minimum96` and `minimum_region96` concern least budgets. `full96` and `search96` are budget equivalences using the generalized horizon $\min\{3K-B-11,\lfloor(8K-b)/3\rfloor\}$. `search1433` and `full1433` give the updated numerical tests.

The proofs reuse the existing contact, path-label, width, area, escape, deadline and rescheduling results in the modules through `Result1319`, `Contacts45` and `Gate39`.

## Checking the proof

Save the Python block below as `collect31.py` next to `jamesl34j-31.md`. The first command extracts 621 modules, including 39 new ones, from this note and 18 pinned source notes. It verifies their combined source checksum. The second command also compiles them in order with Lean 4.33.1. Put the matching Mathlib and its dependencies on `LEAN_PATH`. Use fresh output directories.

    python3 -I collect31.py jamesl34j-31.md extracted
    python3 -I collect31.py jamesl34j-31.md checked --build all

The build targets are `Budget1433`. To build just one target, replace `all` with its name. The new modules in dependency order are `Last93`, `Miss93`, `Trace93`, `Stay93`, `Axes100`, `Warm100`, `Return101`, `TwoDates101`, `Pair101`, `Resources101`, `Price101`, `Absent101`, `Switch101`, `Scale101`, `Volume101`, `Result1433`, `Edges96`, `Corners96`, `Tree96`, `Connected96`, `Euler96`, `Turns96`, `Price96`, `Pair96`, `Angles96`, `Sources96`, `Thin96`, `TrimPath96`, `Fill96`, `Overlap96`, `Weight96`, `Restore96`, `Seams96`, `Area96`, `Cut96`, `Window96`, `Saving96`, `Horizon96`, `Budget1433`.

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
local Last93 Miss93 Trace93 Stay93 Axes100 Warm100 Return101 TwoDates101 Pair101 Resources101 Price101 Absent101 Switch101 Scale101 Volume101 Result1433 Edges96 Corners96 Tree96 Connected96 Euler96 Turns96 Price96 Pair96 Angles96 Sources96 Thin96 TrimPath96 Fill96 Overlap96 Weight96 Restore96 Seams96 Area96 Cut96 Window96 Saving96 Horizon96 Budget1433"""
roots = "Budget1433".split()
expected = "db49eadadc094239371587b875b5399519aa6bfb5895d22e511b6b6c3c74bdb0"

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

## Last93.lean

```lean
import Delay82O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v r k z t : ℕ} {a b c d i j : D}


/-- A last nonnegative date before the specified negative one. -/
private theorem lastNat93 (P : ℕ → Prop) (tn : t ≤ n) (pt : P t) (pn : ¬ P n) :
    ∃ v, t ≤ v ∧ v < n ∧ P v ∧ ∀ k, v < k → k ≤ n → ¬ P k := by
  classical
  induction n with
  | zero => exact False.elim (pn ((show t = 0 by omega) ▸ pt))
  | succ n ih =>
    have le : t ≤ n := by
      by_contra! e
      exact pn ((show t = n+1 by omega) ▸ pt)
    by_cases p : P n
    · refine ⟨n,le,Nat.lt_succ_self _,p,?_⟩
      intro k l f
      rwa [show k = n+1 by omega]
    obtain ⟨v,vt,vn,q,rest⟩ := ih le p
    refine ⟨v,vt,by omega,q,?_⟩
    intro k g h
    rcases h.eq_or_lt with rfl|h
    · exact pn
    exact rest _ g (by omega)

/-- Locate the last downward crossing. After it the deficit of this
axis remains strictly positive up to and including the target date. -/
theorem lastCross93 (tn : t ≤ n) (pre : ∀ k < t, ¬splitAt s k)
    (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (short : high s n - span s n d < 2*(n:ℤ)) :
    ∃ v a b c, t ≤ v ∧ v < n ∧ (a=d ∨ a=opp d) ∧
      pattern s v a b c ∧ high s v - span s v a = 2*(v:ℤ) ∧
      ∀ k, v < k → k ≤ n → high s k - span s k a < 2*(k:ℤ) := by
  have launch : 2*(t:ℤ) ≤ high s t - span s t d := by
    have := (four_before s d pre).1
    unfold span
    omega
  obtain ⟨v,tv,vn,g,rest⟩ := lastNat93
    (fun k => 2*(k:ℤ) ≤ high s k - span s k d) tn launch (not_le.mpr short)
  have q := rest (v+1) (by omega) vn
  rw [high_step] at q
  have three := dense v vn
  have x := height_change s v d
  have y := height_change s v (opp d)
  unfold span at g q
  obtain ⟨a,b,c,ax,p⟩ := orient50 (s:=s) (t:=v) (i:=d) (by omega)
    (by unfold active;omega) (by unfold active;omega)
  have e (k : ℕ) : span s k a = span s k d := by
    unfold span
    rcases ax with rfl|rfl
    · rfl
    rw [(opp_facts d).2,add_comm]
  refine ⟨v,a,b,c,tv,vn,ax,p,?_,?_⟩
  · rw [e]
    unfold span
    omega
  intro k h l
  rw [e]
  exact lt_of_not_ge (rest _ h l)

#print axioms lastCross93
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Miss93.lean

```lean
import Last93
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v r k z t : ℕ} {a b c d i j : D}


/-- The deficit accumulated before a first consecutive triple measures
the growth of the three rear directions in excess of one per date. -/
noncomputable def rear93 (s : Strategy) (v z : ℕ) (a b c : D) : ℤ :=
  H s z (opp a) - H s v (opp a) + (H s z (opp b) - H s v (opp b)) +
  (H s z c - H s v c) - ((z:ℤ) - v)

noncomputable def fee93 (s : Strategy) (v : ℕ) (b : D) : ℤ :=
  surplusH s v + H s v (opp b) - ((v:ℤ) - H s v b)

noncomputable def gap93 (s : Strategy) (v : ℕ) (a b c : D) : ℤ :=
  H s v (opp a) + H s v b - H s v (opp c)

noncomputable def deficit93 (s : Strategy) (z : ℕ) (a : D) : ℤ :=
  2*(z:ℤ) - high s z + span s z a

set_option maxHeartbeats 2500000 in
/-- A run in b passes a split and reaches the first consecutive triple
a,b,−c. Assuming the transverse deficit is still positive there, a has
missed at least the fee, plus extra rear growth and advances of −b. -/
theorem misses93 (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (vz : v < z) (short : high s z - span s z a < 2*(z:ℤ))
    (many : ∀ k < z, 3 ≤ (moves s k).card)
    (rb : ∀ k, v ≤ k → k < z → active s k b)
    (prior : ∀ k, v ≤ k → k < z → active s k a → active s k (opp c) →
      ¬∀ i, active s k i → i=a ∨ i=b ∨ i=opp c)
    (aa : active s z a) (ab : active s z b) (ag : active s z (opp c))
    (tri : ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c) :
    0 ≤ rear93 s v z a b c ∧
    fee93 s v b + rear93 s v z a b c + (deficit93 s z a - 1) +
      (H s z (opp b) - H s v (opp b)) + (baseH s z (opp c) - H s v (opp c)) ≤
        (z:ℤ) - v - (H s z a - H s v a) ∧
    (0 < fee93 s v b →
      v < lastIdle s z a ∧
      gap93 s v a b c + 2*rear93 s v z a b c +
        (baseH s z (opp c) - H s v (opp c)) - bonus a ≤ surplusH s z - surplusH s v) := by
  have sv := side_high s v p.1
  have sz := side_high s z p.1
  have hb := height_run vz.le rb
  have wait := wait82O p.1 vz.le many rb prior
  let r := lastIdle s z (opp c)
  have vr : v < r := by
    by_contra! bad
    exact (pat_quiet p).2.1 ((idle_bounds s z (opp c)).2.2 _ bad vz)
  have rz : r ≤ z := (idle_bounds s z (opp c)).1
  obtain ⟨k,h,off⟩ := last_idle_step39 s z (opp c) (show 0 < r by omega)
  have kick : ∃ k, k+1=r ∧ ¬active s k (opp c) := ⟨k,h.symm,off⟩
  have charge := threeCharge70O p.1 rz kick aa ab tri
  have mono := height_mono s (opp c) vr.le
  have me := height_mono s (opp b) vz.le
  have bound : 0 ≤ rear93 s v z a b c := by
    unfold rear93
    unfold surplusH at wait
    omega
  have price : fee93 s v b + rear93 s v z a b c + (deficit93 s z a - 1) +
      (H s z (opp b) - H s v (opp b)) + (baseH s z (opp c) - H s v (opp c)) ≤
        (z:ℤ) - v - (H s z a - H s v a) := by
    unfold fee93 rear93 deficit93 baseH surplusH span
    unfold span at eq
    unfold r at charge
    omega
  refine ⟨bound,price,?_⟩
  intro pos
  have miss : v < lastIdle s z a := by
    by_contra! bad
    have run := uninterrupted bad vz.le
    unfold deficit93 baseH at price
    unfold r at mono
    omega
  have extra := double71O p.1 rz kick aa ab ag tri
  have on := p.2.1
  have ma := height_mono s a (show v+1 ≤ lastIdle s z a by omega)
  unfold gap93 rear93 baseH surplusH
  unfold span at eq
  unfold active at on
  unfold r at extra
  unfold baseH at extra
  omega

#print axioms misses93
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Trace93.lean

```lean
import Miss93
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v r k z t : ℕ} {a b c d i j : D}


/- The younger direction of an adjacent pair was idle at the split.
The first matching triple exists and the older neighbour has already
missed at least the fee there. -/
set_option maxHeartbeats 2800000 in
theorem trace93 (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (rest : ∀ k, v < k → k ≤ n → high s k - span s k a < 2*(k:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c))
    (fee : 2 ≤ fee93 s v b) :
    ∃ z, v < z ∧ z < n ∧ active s z a ∧ active s z (opp c) ∧
      (∀ i, active s z i → i=a ∨ i=b ∨ i=opp c) ∧
      v < lastIdle s z a ∧
      fee93 s v b ≤ (z:ℤ) - v - (H s z a - H s v a) ∧
      gap93 s v a b c - bonus a ≤ surplusH s z - surplusH s v ∧
      r + gap93 s v a b c + fee93 s v b + (surplusH s n - surplusH s v) ≤ (n:ℤ) := by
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
  refine ⟨z,lt,zn,aa,gg,tri,cost.1,by omega,by omega,?_⟩
  unfold gap93
  omega

#print axioms trace93
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Stay93.lean

```lean
import Trace93
import Package87O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v r k z t : ℕ} {a b c d i j : D}

variable {x y w : D}

set_option maxHeartbeats 2800000 in
theorem stayed93 (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d)
    (stay : lastIdle s n i ≤ t) :
    94 ≤ surplusH s n ∧ lastIdle s n j + 150 ≤ n ∧ 340 ≤ excess39 s n ∧
    ∃ v z c, t ≤ v ∧ v < z ∧ z < n ∧ j = opp c ∧ pattern s v d i c ∧
      high s v - span s v d = 2*(v:ℤ) ∧
      (∀ k, v < k → k ≤ n → high s k - span s k d < 2*(k:ℤ)) ∧
      active s z d ∧ active s z j ∧
      (∀ x, active s z x → x=d ∨ x=i ∨ x=j) ∧
      v < lastIdle s z d ∧
      37 ≤ (z:ℤ) - v - (H s z d - H s v d) ∧
      56 ≤ surplusH s z - surplusH s v := by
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
  have high := patternSurplus72O initial p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have sum := side_high s v pat.1
  have size := reserve83O initial p pre hit
  have curve := swing86O initial p pre pat.1 hit
  have terms := (terms87O initial p pre pat.1 hit).1
  have ma := rate_from s x tv
  have me := height_mono s (opp y) tv
  have mc := height_mono s w tv
  have fee : 37 ≤ fee93 s v y := by unfold fee93; omega
  have gap : 57 ≤ gap93 s v x y w := by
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
  refine ⟨by omega,?_,?_,v,z,w,tv,vz,zn,rfl,pat,eq,rest,aa,gg,tri,miss,by omega,by omega⟩
  · change r + 150 ≤ n
    omega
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
  dsimp only [Swing86O,flank71O] at curve
  unfold gap93 at pay bound
  unfold fee93 at bill bound
  unfold span at eq
  unfold excess39
  unfold surplusH at q1 q2 pay highr low bound curve
  omega

#print axioms stayed93
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Axes100.lean

```lean
import Stay93
import Scale91

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

open Align
variable {i j x y w : D}

/-- When an axis first loses its off-axis surplus, both other widths
are at least twice the three-mover surplus, up to two parity units. -/
theorem crossingWidth100 (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ))
    (side : sides i j d) (ax : x=d ∨ x=opp d) :
    2*surplusH s v - 2 ≤ span s v i ∧ 2*surplusH s v - 2 ≤ span s v j := by
  have large := (ageFloor70O pat eq).1
  have zero := h_lo s v (opp y)
  have cap := earlyCap71O s v pat.1
  have g := (joint_heights39 pat).1
  have one : bonus x ≤ 1 := by unfold bonus;split <;> decide
  have bound : 2*surplusH s v - 2 ≤ span s v w := by
    unfold span at eq ⊢
    unfold surplusH
    omega
  have pick : ∀ z, z=i ∨ z=j → z=y ∨ z=opp y ∨ z=w ∨ z=opp w := by
    suffices h : ∀ i j d x y w : D, sides x y w → sides i j d → x=d ∨ x=opp d →
        ∀ z, z=i ∨ z=j → z=y ∨ z=opp y ∨ z=w ∨ z=opp w from h _ _ _ _ _ _ pat.1 side ax
    intro i j d x y w h g z
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases z with rfl|rfl <;> fin_cases i <;> decide
  have each (z) (h : z=i ∨ z=j) : 2*surplusH s v - 2 ≤ span s v z := by
    unfold span at bound ⊢
    rcases pick z h with rfl|rfl|rfl|rfl <;> first | omega | rw [(opp_facts _).2]; omega
  exact ⟨each i (Or.inl rfl),each j (Or.inr rfl)⟩

theorem stayed100 (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ai : active s n i) (aj : active s n j) (ne : i ≠ j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d)
    (pat : pattern s v x y w) (eq : high s v - span s v x = 2*(v:ℤ))
    (tv : t ≤ v) (vr : v < lastIdle s n j) (ax : x=d ∨ x=opp d)
    (stay : lastIdle s n i ≤ v) : 338 ≤ excess39 s n := by
  by_cases prev : lastIdle s n i ≤ t
  · exact le_trans (by decide) (stayed93 init p pre many ai aj pair old side prev).2.2.1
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
  have warm := allSpan71O init p pre y
  have mono := span_mono s y early
  have growth := idle_run s v y
  have back := height_mono s (opp y) (idle_bounds s v y).1
  have rev := idle_run s n y
  have tail := height_run vn.le act
  have base := height_mono s y (show t ≤ lastIdle s n y by omega)
  have q := high_three_window s t v tv (fun k _ h => many k (h.trans vn))
  unfold baseH at growth rev
  unfold span at warm mono
  unfold excess39
  unfold surplusH at toll age warm
  linarith only [q,warm,mono,growth,back,toll,paid,ages,age,vr]

#print axioms crossingWidth100
#print axioms stayed100


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Warm100.lean

```lean
import Axes100
import Scale91

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

open Align
variable {i j : D}

theorem apart100 (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ai : active s n i) (aj : active s n j) (ne : i ≠ j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d)
    (cheap : excess39 s n < 338) :
    (n:ℤ)+74 ≤ span s n i + lastIdle s n i ∧
    (n:ℤ)+74 ≤ span s n j + lastIdle s n j := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have late : v < lastIdle s n i := by
    by_contra! bad
    exact not_le_of_gt cheap (stayed100 init p pre many ai aj ne pair old side pat eq tv vr ax bad)
  have q := patternSurplus72O init p pre
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  obtain ⟨bi,bj⟩ := crossingWidth100 pat eq side ax
  have each (z : D) (age : v < lastIdle s n z) (width : 2*surplusH s v - 2 ≤ span s v z) :
      (n:ℤ)+74 ≤ span s n z + lastIdle s n z := by
    have m := span_mono s z age.le
    have u := height_mono s (opp z) (idle_bounds s n z).1
    have run := idle_run s n z
    unfold baseH at run
    unfold span at *
    omega
  exact ⟨each _ late bi,each _ vr bj⟩

/-- A cheap first pair must restart both members after the critical split. -/
theorem warm100 (init : Reached s 0)
    (many : ∀ r < n, 3 ≤ (moves s r).card) (few : (moves s n).card < 3)
    (cheap : excess39 s n < 338) (act : active s n i) :
    (n:ℤ)+74 ≤ span s n i + lastIdle s n i := by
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
  obtain ⟨j,d,ne,aj,pair,side⟩ := other
  rcases le_total (lastIdle s n j) (lastIdle s n i) with e|e
  · have flip : sides j i (opp d) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
    exact (apart100 init p clean many aj act ne (fun x h => (pair x h).symm) e flip cheap).2
  exact (apart100 init p clean many act aj ne.symm pair e side cheap).1

#print axioms apart100
#print axioms warm100
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Return101.lean

```lean
import Axes100

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

open Align
variable {i j x y : D} {z u : ℕ}

theorem contact101 (zi : active s z i) (vz : v ≤ z)
    (held : lastIdle s z i ≤ v) :
    2*((front s z {i}).card:ℤ) + debt85O s v i ≤ surplusH s v + z + 2 := by
  have h := fresh_capacity zi
  have run := uninterrupted held vz
  have ul : 2*M s (z+1) (left i) - bonus (left i) ≤ H s (z+1) (left i) := short_step _ _ _
  have ur : 2*M s (z+1) (right i) - bonus (right i) ≤ H s (z+1) (right i) := short_step _ _ _
  have l := rate_from s (left i) (show v ≤ z+1 by omega)
  have r := rate_from s (right i) (show v ≤ z+1 by omega)
  have e := bonus_upper s z i
  have sg : bonus (left i)+bonus (right i)+2*bonus i=2 ∧ 0 ≤ bonus i := by
    fin_cases i <;> decide
  unfold debt85O
  omega

theorem contactPair101 (ix : x ≠ i) (iy : y ≠ i)
    (tri : ∀ d, active s z d → d=i ∨ d=x ∨ d=y)
    (early : u ≤ lastIdle s z i) (grow : surplusH s v + z ≤ surplusH s z + u) :
    surplusH s v + z + 1 ≤ 2*((front s z {x}).card:ℤ) + 2*((front s z {y}).card:ℤ) := by
  obtain ⟨a,o,r⟩ : ∃ a : D, a ≠ i ∧ opp a ≠ i := by fin_cases i <;> decide
  have k := paid_need (c:=a) s z {i} {x,y} (by simp [o]) (by simp [r])
    (by simp [ix,iy]) (fun d h => by rcases tri d h with e|e|e <;> simp [e])
  rw [sum_singleton,mass,sum_singleton] at k
  have p := need_pair s z ix
  have f := bonus_upper s z x
  have bill := lower_bill s z i
  have base := idle_run s z i
  have g := pairFront72O s z x y
  unfold surplusH at grow ⊢
  omega

set_option maxHeartbeats 2200000 in
theorem alone101 (p : pattern s v a b c) (qv : 38 ≤ surplusH s v) (vz : v < z)
    (vi : v < lastIdle s z i) (zi : active s z i)
    (zx : active s z x) (zy : active s z y)
    (xi : x ≠ i) (yi : y ≠ i) (xy : x ≠ y)
    (tri : ∀ d, active s z d → d=i ∨ d=x ∨ d=y)
    (grow : surplusH s v + z ≤ surplusH s z + lastIdle s z i)
    (cut : ∀ d, (active s v d → 54 ≤ debt85O s v d) ∧
      (d=a ∨ d=opp a → 92 ≤ debt85O s v d)) :
    143 ≤ surplusH s v + z ∨ 18 ≤ (z:ℤ)-v := by
  have old (d) (l : lastIdle s z d ≤ v) := (idle_bounds s z d).2.2 v l vz
  have test (d e : D) (di : d ≠ i) (ei : e ≠ i) (ed : e ≠ d)
      (ze : active s z e) (hit : active s v e) (young : v < lastIdle s z d)
      (all : ∀ k, active s z k → k=d ∨ k=i ∨ k=e) : 18 ≤ (z:ℤ)-v := by
    have h := charge85O di ed ei ze all grow
    have lower := (cut e).1 hit
    have f := height_mono s e vz.le
    have l := rate_from s (left e) vz.le
    have r := rate_from s (right e) vz.le
    omega
  have p1 (vy : v < lastIdle s z y) (hit : active s v x) : 18 ≤ (z:ℤ)-v :=
    test _ _ yi xi xy zx hit vy (fun k a => by rcases tri k a with h|h|h <;> simp [h])
  have p2 (vx : v < lastIdle s z x) (hit : active s v y) : 18 ≤ (z:ℤ)-v :=
    test _ _ xi yi xy.symm zy hit vx (fun k a => by rcases tri k a with h|h|h <;> simp [h])
  rcases le_or_gt (lastIdle s z x) v with hx|hx
  · rcases le_or_gt (lastIdle s z y) v with hy|hy
    · have hx' := old x hx
      have hy' := old y hy
      have l := contact101 zx vz.le hx
      have r := contact101 zy vz.le hy
      have lo := contactPair101 xi yi tri le_rfl grow
      have high (d) (hit : active s v d) (nb : d ≠ b) : 92 ≤ debt85O s v d :=
        (cut d).2 (by have h := p.2.2.2.2 d hit;tauto)
      have a1 := (cut x).1 hx'
      have a2 := (cut y).1 hy'
      left
      by_cases h : x=b
      · have := high y hy' (by exact fun e => xy (h.trans e.symm))
        omega
      have := high x hx' h
      omega
    exact Or.inr (p1 hy (old x hx))
  right
  rcases le_or_gt (lastIdle s z y) v with hy|hy
  · exact p2 hx (old y hy)
  by_cases h : active s v x
  · exact p1 hy h
  by_cases g : active s v y
  · exact p2 hx g
  by_cases f : active s v i
  · have lo := (cut i).1 f
    have up := charge85O xy xi.symm yi.symm zi
      (fun k a => by rcases tri k a with e|e|e <;> simp [e]) grow
    have l := rate_from s (left i) vz.le
    have r := rate_from s (right i) vz.le
    have c := height_mono s i vz.le
    have u := (idle_bounds s z i).1
    omega
  have off (d) (hit : active s v d) : d ∉ ({i,x,y} : Finset D) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl) <;> contradiction
  have all := allThree85O xi.symm yi xy.symm tri (off a p.2.1) (off _ p.2.2.2.1)
  have u := (idle_bounds s z i).1
  unfold surplusH at *
  omega

#print axioms contact101
#print axioms contactPair101
#print axioms alone101


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## TwoDates101.lean

```lean
import Return101

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

open Align
variable {i j : D} {z : ℕ}

theorem pickTriple101 (zi : active s z i) (size : (moves s z).card = 3) :
    ∃ x y, active s z x ∧ active s z y ∧ x ≠ i ∧ y ≠ i ∧ x ≠ y ∧
      ∀ d, active s z d → d=i ∨ d=x ∨ d=y := by
  have hit : i ∈ moves s z := by simp [moves,zi]
  have two : ((moves s z).erase i).card = 2 := by rw [card_erase_of_mem hit,size]
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp two
  have f (d) : d ≠ i ∧ active s z d ↔ d=x ∨ d=y := by
    have h : d ∈ (moves s z).erase i ↔ d=x ∨ d=y := by rw [e];simp
    simpa [moves] using h
  obtain ⟨hx,ax⟩ := (f x).mpr (Or.inl rfl)
  obtain ⟨hy,ay⟩ := (f y).mpr (Or.inr rfl)
  exact ⟨x,y,ax,ay,hx,hy,ne,fun d h => or_iff_not_imp_left.mpr fun m => (f d).mp ⟨m,h⟩⟩

set_option maxHeartbeats 2200000 in
theorem twoDates101 (p : pattern s v a b c) (ax : a=d ∨ a=opp d) (side : sides i j d)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (two : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j)
    (late : v < lastIdle s n i)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 38 ≤ surplusH s v)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (total : 267 ≤ 2*(v:ℤ)+2*surplusH s v+3)
    (cut : ∀ x, (active s v x → 54 ≤ debt85O s v x) ∧
      (x=a ∨ x=opp a → 92 ≤ debt85O s v x)) : 330 ≤ excess39 s n := by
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
  have bill := alone101 p q (late.trans_le uz) (late.trans_le vi) zi zx zy xi yi xy tri
    (by omega) cut
  unfold surplusH at *
  unfold excess39
  unfold u at grow
  omega

#print axioms twoDates101


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair101.lean

```lean
import TwoDates101
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 1800000 in
theorem pair101 (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    330 ≤ excess39 s n := by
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
    exact twoDates101 pat ax side ne ai aj pair old late many (q.trans q1) eq level cut
  exact le_trans (by decide : (330:ℤ) ≤ 338)
    (stayed100 initial p pre many ai aj ne pair old side pat eq tv vr ax (le_of_not_gt late))

theorem haul101 (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    330 ≤ excess39 s n := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair101 (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩))
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair101 init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side)

theorem package101 (init : Reached s 0) (n : ℕ)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (few : (moves s n).card < 3) :
    330 ≤ excess39 s n := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  exact haul101 init p clean many few

#print axioms pair101
#print axioms haul101
#print axioms package101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Resources101.lean

```lean
import Warm100
import Pair101

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

open Align
variable {i j : D}

/-- If the first pair has small three-direction surplus, neither side may have held
continuously from the first split. This saves the old width on
both axes, including the older of the two sides. -/
theorem common101 (init : Reached s 0)
    (many : ∀ r < n, 3 ≤ (moves s r).card) (few : (moves s n).card < 3)
    (cheap : surplusH s n < 94) (act : active s n i) :
    (n:ℤ)+48 ≤ span s n i + lastIdle s n i := by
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
  obtain ⟨j,d,ne,aj,pair,side⟩ := other
  rcases le_total (lastIdle s n j) (lastIdle s n i) with e|e
  · have y := (firstPair54 init many few).2 _ _ ne aj act (fun r h => (pair r h).symm) e
    omega
  have later : t < lastIdle s n i := by
    by_contra! old
    exact not_le_of_gt cheap (stayed93 init p clean many act aj pair e side old).1
  have w := span_floor52 init clean sp i
  have y := span_mono s i later.le
  have m := height_mono s (opp i) (idle_bounds s n i).1
  have run := idle_run s n i
  unfold baseH at run
  unfold span at *
  omega


theorem resources101 (init : Reached s 0) (many : ∀ r < n, 3 ≤ (moves s r).card)
    (few : (moves s n).card < 3) :
    ∃ W : ℤ, 0 ≤ W ∧ 1430 ≤ 4*excess39 s n + surplusH s n + W - 2 ∧
      ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i := by
  have b := package101 init n many few
  have p : 38 ≤ surplusH s n := by
    have e := (package87O init n many few).2.1
    unfold surplusH; omega
  by_cases cheap : excess39 s n < 338
  · exact ⟨74,by decide,by omega,fun _ act => warm100 init many few cheap act⟩
  by_cases lean : surplusH s n < 94
  · exact ⟨48,by decide,by omega,fun _ act => common101 init many few lean act⟩
  refine ⟨0,by decide,by omega,?_⟩
  intro i _
  have z := idle_run s n i
  have low := h_lo s (lastIdle s n i) i
  have back := h_lo s n (opp i)
  unfold span
  unfold baseH at z
  omega

#print axioms resources101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price101.lean

```lean
import Resources101

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {W : ℤ} {s : Strategy} {n T : ℕ} {i : D}

/-- The width retained from the split raises the bound for either member
of the first pair. -/
theorem tariff101 (warm : (n:ℤ)+W ≤ span s n i + lastIdle s n i) (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) + W - 2) (_bank : 330 ≤ excess39 s n)
    (_slope : 3*(n:ℤ)+36 ≤ high s n) :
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
  unfold span at warm
  unfold tension39
  unfold excess39
  omega

#print axioms tariff101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {W : ℤ} {s : Strategy} {n v : ℕ} {j : D}

set_option maxHeartbeats 1400000 in
theorem price101 {T X : ℕ} (lim : T ≤ 1430) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i)
    (bank : 330 ≤ excess39 s n) (price : FirstBill60 s n X) (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) + W - 2)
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
  have old := tariff101 (i:=i) (modest i main) upper bank price.1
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

#print axioms price101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {W : ℤ} {s : Strategy} {n v y p u m T : ℕ} {i j d : D}

theorem no_restart101 {X : ℕ} (lim : T ≤ 1430) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) + W - 2)
    (floorN : 99 ≤ n) (_nu : n ≤ u)
    (first : (moves s n).card < 3) (uv : u ≤ v) (early0 : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+330 ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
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
  have z := price101 (T:=T) lim init modest (by unfold excess39;omega) price upper early0 first (fun k a b => two k a (b.trans yv)) small jy still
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

theorem support101 {T : ℕ} {X : ℕ} (lim : T ≤ 1430) (init : Align.Reached s 0) (modest : ∀ i, active s n i → (n:ℤ)+W ≤ span s n i + lastIdle s n i) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) + W - 2)
    (first : (moves s n).card < 3) (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+330 ≤ high s n)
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
  have bound := no_restart101 (u:=u) lim init modest price upper kn nu first uv early bank many (by omega) aj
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

#print axioms no_restart101
#print axioms support101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Absent101.lean

```lean
import Price101
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {W : ℤ} {s : Strategy} {n u v : ℕ} {j c : D}

theorem switching101 (warm : (n:ℤ)+W ≤ span s n j + lastIdle s n j) (nu : n ≤ u) (uv : u ≤ v)
    (many : ∀ r, n ≤ r → r < v → 2 ≤ (moves s r).card)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (run : ∀ r, n ≤ r → r < v → active s r j)
    (miss : ¬active s n c) :
    H s v c - H s n c ≤ excess39 s v - excess39 s n ∨
    H s v c - H s n c ≤ excess39 s v - 2*excess39 s n +
      u - ((n:ℤ) - H s n j) - W - 1 + H s n (opp j) := by
  classical
  by_cases ex : ∃ y, n ≤ y ∧ y < v ∧ (moves s y).card < 3 ∧ active s y c
  · right
    let y := Nat.find ex
    obtain ⟨ny,yv,few,cy⟩ : n ≤ y ∧ y < v ∧ (moves s y).card < 3 ∧ active s y c :=
      Nat.find_spec ex
    have yu : y < u := lt_of_not_ge (fun a => (not_le_of_gt few) (dense y a yv))
    have nlt : n < y := lt_of_le_of_ne ny (fun e => miss (e.symm ▸ cy))
    have ne : j ≠ c := fun e => miss (e ▸ run n le_rfl (ny.trans_lt yv))
    have jy := run y ny yv
    have pair : ∀ x, active s y x → x=j ∨ x=c := by
      have inc : ({j,c} : Finset D) ⊆ moves s y := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        exact mem_filter.mpr ⟨mem_univ _,hx.elim (fun e => e.symm ▸ jy) (fun e => e.symm ▸ cy)⟩
      have eq := eq_of_subset_of_card_le inc (by rw [card_pair ne];omega)
      intro x act
      have hx : x ∈ moves s y := mem_filter.mpr ⟨mem_univ _,act⟩
      simpa [←eq] using hx
    let p := lastIdle s y c
    have np : n < p := lt_of_not_ge (fun h => miss ((idle_bounds s y c).2.2 n h nlt))
    have py : p ≤ y := (idle_bounds s y c).1
    have three : ∀ k, p ≤ k → k < y → 3 ≤ (moves s k).card := by
      intro k l h
      exact le_of_not_gt (fun a => Nat.find_min ex h
        ⟨by omega,by omega,a,(idle_bounds s y c).2.2 k l h⟩)
    have old := age61 py (last_idle_step39 s y c (show 0 < p by omega))
      (idle_bounds s y c).2.2 ne pair
    have gain := absent89 (s:=s) (c:=c) ny (fun t l h => many t l (h.trans yv))
      (fun t l h g a => Nat.find_min ex h ⟨l,h.trans yv,g,a⟩)
    have later := rate_from s c yv.le
    have grow := height_run ny (fun t l h => run t l (h.trans yv))
    have keep := idle_run s y j
    have base := h_lo s (lastIdle s y j) j
    unfold baseH at keep
    have a := over_span (s:=s) np.le 2 (fun k l h => many k l (by omega))
    have b := high_three_window s p y py three
    have d := over_span (s:=s) yu.le 2 (fun k l h => many k (by omega) (by omega))
    have e := high_three_window s u v uv dense
    have ages : lastIdle s n j ≤ lastIdle s y j := by
      by_contra! bad
      obtain ⟨k,eqk,off⟩ := last_idle_step39 s n j (by omega)
      have t := (idle_bounds s n j).1
      exact off ((idle_bounds s y j).2.2 k (by omega) (by omega))
    unfold span at warm
    have date : excess39 s n + ((n:ℤ)-H s n j) + W + 1 - H s n (opp j) ≤ y := by
      unfold excess39
      omega
    unfold excess39 at date gain ⊢
    omega
  left
  exact absent89 (nu.trans uv) many (fun t l h g a => ex ⟨t,l,h,g,a⟩)

#print axioms absent89
#print axioms switching101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch101.lean

```lean
import Absent101

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

set_option maxHeartbeats 3000000 in
theorem switch101 (init : Reached s 0) (one : sole s m d)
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
    (1430:ℤ) ≤ 2*(high s v - 2*(v:ℤ)) + u := by
  by_contra! budget
  obtain ⟨_,pressure,price⟩ := package87O init n early two
  have bank := package101 init n early two
  obtain ⟨W,nonnegW,fund,modest⟩ := resources101 init early two
  unfold excess39 surplusH at fund
  have und := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  unfold excess39 at bank
  have budgetDue := price.1
  let T := 1430
  have t : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) + W - 2 := by
    unfold T
    omega
  have low : (v:ℤ) < 2*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) + W - 2 := by omega
  have boundT : T ≤ 1430 := le_rfl
  have fix : (T:ℤ)=1430 := by decide
  obtain ⟨⟨c,side⟩,pn⟩ := support101 (T:=T) boundT init modest price t two one uv vm kick run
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
    rcases miss with h|h <;>
      linarith only [h,budget,width,edge,angC,sign_j,a2,a3,eq,highL,grow,old,oldd,runD,oldD,sums,qj,lo,
        (firstPair54 init early two).1,pressure,bank,uv,fund,nonnegW]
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
  linarith only [budget,h,a2,eq,highL,grow,oldd,runD,oldD,old,tight,sums,angD,pressure,lo,bank,fund,nonnegW]


theorem soleDelay101 (init : Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) :
    (1431:ℤ) ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ :=
    extract39 (verified39 init) late many one
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 (opening170 init) one uv vm kick run ne aj pair dense prior
  have lower := switch101 init one uv vm kick run ne aj ad pair dense prior kn nu early two
  have tail := over_span (s:=s) vm 2 (fun k l h => many k (by omega) h)
  have stop := run_end39 (uv.trans vm) kick run one
  omega

#print axioms switch101
#print axioms soleDelay101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Scale101.lean

```lean
import Switch101
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {T m n j : ℕ}

theorem terminal1430 (init : Reached s 0) : Terminal89 s 1430 := by
  intro m d h many one
  exact soleDelay101 init h many one

theorem persistent101 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+330 ≤ T+1) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((330:ℤ) ≤ excess39 s n ∧
      ((T:ℤ)+1 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 (Align.opening170 init))
  | succ j h ih =>
    have step := high_step s j
    have paid : (330:ℤ) ≤ excess39 s j ∧
        ((T:ℤ)+1 ≤ high s j - (j:ℤ) ∨ ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card) ∨
        (∀ r < j+1, 3 ≤ (moves s r).card) := by
      rcases ih (by omega) with prev|prev
      · by_cases dense : 3 ≤ (moves s j).card
        · refine Or.inr ?_
          intro r hr
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with l|l
          · exact prev r l
          exact l.symm ▸ dense
        exact Or.inl ⟨package101 init _ prev (lt_of_not_ge dense),Or.inr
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

theorem steady101 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+330 ≤ T+1) : min (n+18:ℤ) 330 ≤ excess39 s n := by
  rcases persistent101 init cost late early with dense|price
  · have h := (bridge91 (Align.verified39 init)).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1


theorem ratesFrom101 (init : Reached s 0) (cost : Terminal89 s T) : Rates80 s 330 T := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n dense two
    have u := (start1270 s init).inputs n dense two
    exact ⟨package101 init _ dense two,u.2.1⟩
  · exact fun late early => persistent101 init cost late early
  exact fun late early => steady101 init cost late early

#print axioms terminal1430
#print axioms ratesFrom101
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Volume101.lean

```lean
import Scale101
import Gain86
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {B T a n N : ℕ}

/- Sum at odd dates. A single delay d is charged on 113 pairs and
    earned back on the final 113 pairs, independently of the split date. -/
set_option maxHeartbeats 1800000 in
theorem gain101 (init : Reached z 0) (price : Price86V z 226) (bill : Rates80 z 330 T)
    (top : 1200 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ) (far : 558 ≤ N) :
    70281 ≤ net50 s 558 := by
  have b := curve50 (verified39 init) (opening170 init) (k:=34)
    (fun i l => cmp i (by omega)) (by decide)
  change (2638:ℤ) ≤ net50 s 86 at b
  obtain ⟨d,_,early,late⟩ := rates86 price init bill
  have g0 := sumRate80 (a:=86) (k:=10) cmp (by omega) ((106:ℤ)-d) 2 (by
    intro i hi
    have w := early (86+2*i+1) (by omega) (by omega)
    omega)
  have g1 := sumRate80 (a:=106) (k:=93) cmp (by omega) ((145:ℤ)-d) 1 (by
    intro i hi
    have w := early (106+2*i+1) (by omega) (by omega)
    omega)
  have g2 := sumRate80 (a:=292) (k:=10) cmp (by omega) ((330:ℤ)-d) 0 (by
    intro i hi
    have w := early (292+2*i+1) (by omega) (by omega)
    omega)
  have g3 := sumRate80 (a:=312) (k:=10) cmp (by omega) ((330:ℤ)) 0 (by
    intro i hi
    have w := bill.steady (n:=312+2*i+1) (by omega) (by omega)
    omega)
  have g4 := sumRate80 (a:=332) (k:=113) cmp (by omega) ((330:ℤ)+d) 0 (by
    intro i hi
    have w := late (332+2*i+1) (by omega) (by omega)
    omega)
  norm_num at g0 g1 g2 g3 g4
  omega

theorem middle101 (init : Reached z 0) (price : Price86V z 226) (bill : Rates80 z 330 T)
    (top : 1200 ≤ T) (cmp : ∀ j ≤ N, mass z j univ ≤ mass s j univ)
    (k : ℕ) (kn : n = 558+2*k) (end' : n+330 ≤ T+2) (room : n ≤ N) :
    70281 + (k:ℤ)*332 ≤ net50 s n := by
  have x := gain101 init price bill top cmp (by omega)
  have z' := sumRate80 (a:=558) (k:=k) cmp (by omega) 330 0 (by
    intro i hi
    have w := bill.steady (n:=558+2*i+1) (by omega) (by omega)
    omega)
  rw [← kn,zero_mul, add_zero] at z'
  omega

theorem volume101 (op : ∀ z, Reached z 0 → Rates80 z 330 T)
    (price : ∀ z, Reached z 0 → Price86V z 226)
    (top : 1200 ≤ T) (k j : ℕ) (kn : n = 558+2*k)
    (end' : n+330 ≤ T+2) (lo : T+1 ≤ n+330) (target : N = n+2*j) (hi : N ≤ T+3)
    (s : Strategy) : 70281 + (k:ℤ)*332 + (j:ℤ)*(T+3-(n:ℤ)-j) ≤ net50 s N := by
  obtain ⟨z,init,w⟩ := transfer50 s N (by omega)
  have cmp (i : ℕ) (l : i ≤ N) := (w i l).1
  have p := middle101 init (price z init) (op z init) top cmp k kn end' (by omega)
  have q := tail86 (op z init) cmp (by omega) lo j (by omega) (by omega)
  rw [← target] at q
  omega

#print axioms gain101
#print axioms volume101
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Result1433.lean

```lean
import Volume101
import Extend89

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset Front Align Deadlines Load Geom

namespace Align

theorem rates1433 (s : Strategy) (init : Reached s 0) : Rates80 s 330 1430 :=
  ratesFrom101 init (terminal1430 init)

theorem sites187975 (s : Strategy) : 187975 + freed s 1432 ≤ (burn s 1432).card := by
  have h := volume101 (n:=1102) (N:=1432) rates1433 price1270 (by decide) 272 165
    rfl (by decide) (by decide) rfl (by decide) s
  change (187975:ℤ) ≤ net50 s 1432 at h
  unfold net50 at h
  omega

#print axioms rates1433
#print axioms sites187975
end Align

namespace Geom
variable {s : Strategy} {m K : ℕ}

theorem wide1433 (s : Strategy) : 1433 ≤ widths (burn s 1432) := by
  refine extent80 (b:=1101) (c:=1431) s (by decide) (by decide) ?_
  intro z init
  have h := (rates1433 z init).steady (n:=1101) (by decide) (by decide)
  unfold excess39 at h
  omega

theorem guards1433 (stop : Contained (play s m)) :
    1433 ≤ (rim (burn s m)).card :=
  (extent_final80 (c:=1431) stop (wide1433 s)).trans (perimeter _)

theorem date1433 (stop : Contained (play s m)) : 1433 ≤ m :=
  (guards1433 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

theorem lastRise1433 (s : Strategy) : 187975 + freed s 1432 ≤ (burn s 1432).card := by
  have l : ¬Contained (play s 1432) := fun h => absurd (date1433 h) (by decide)
  have h := slopes l (by decide : 1432 ≤ 1432)
  have w := sites187975 s
  omega

theorem horizon1443 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K) :
    burn s (3*K-1444) = burn s m ∧ Contained (play s (3*K-1443)) := by
  have g := (guards1433 stop).trans budget
  have h := past84 (c:=1431) (t:=3*K-1444) stop budget (by decide) (wide1433 s) (by omega)
  rw [show 3*K-1443 = 3*K-1444+1 by omega]
  exact h

theorem prefix1433 (A : Finset V) (budget : (rim A).card ≤ K) (enough : 1433 ≤ K) :
    check A = true ↔ ∃ p : Strategy, burn p (3*K-1444) = A :=
  finite84 (c:=1431) A budget (by decide) enough wide1433

theorem checker1433 (A : Finset V) : region84 1433 187975 A = true ↔ check A = true := by
  refine region_exact84 (fun p n stop => ⟨extent_final80 (c:=1431) stop (wide1433 p),?_⟩) A
  have h := lastRise1433 p
  have u := card_le_card (Deadlines.upper stop 1432)
  omega

#print axioms wide1433
#print axioms guards1433
#print axioms date1433
#print axioms lastRise1433
#print axioms horizon1443
#print axioms prefix1433
#print axioms checker1433
end Geom

namespace Screening
variable {s : Strategy} {m : ℕ}
theorem screen1433 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ 1433) : ByDate 1984 := by
  have count := lastRise1433 s
  have mono := card_le_card (burn_mono s (by decide : 1432 ≤ 1433))
  refine short80 (r:=551) stop budget (by decide) ?_
  norm_num
  omega
#print axioms screen1433
end Screening

namespace Bridge
theorem schedule1433 (p : ℕ → Point) (legal : Legal p) :
    (∀ t : ℕ, t < 1432 → ∃ v, v ∈ infected p (t+1) ∧ v ∉ infected p t) ∧
    (∃ S : Finset Point, 187975 ≤ S.card ∧ ∀ x, x ∈ S ↔ x ∈ infected p 1432) := by
  constructor
  · intro t early
    exact change82 (k:=1433) (fun _ _ stop => date1433 stop) legal (by omega)
  have u := lastRise1433 (readPlan p)
  exact sites82 legal (by omega)
#print axioms schedule1433
end Bridge
end Bio.hexagonal_grid_firefighter_one_per_turn
```

## Edges96.lean

```lean
import Contacts45
import Mathlib.Data.Fin.VecNotation

/-! Directed edges are identified by an initial cell and one axis.
The operation around moves to the next cell on the face opposite
the marked edge, marking that cell's outward edge. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Late96
open Finset Deadlines

abbrev Arm := V × Axis

def step (x : V) (d : Axis) : V :=
  if x.2.2 = 0 then
    (x.1 - (if d=0 then 1 else 0),x.2.1 - (if d=1 then 1 else 0),1)
  else
    (x.1 + (if d=0 then 1 else 0),x.2.1 + (if d=1 then 1 else 0),0)

def right (d : Axis) : Axis := ![1,2,0] d
def left (d : Axis) : Axis := ![2,0,1] d

def tip (p : Arm) := step p.1 p.2
def pivot (p : Arm) : Arm := (p.1,right p.2)
def around (p : Arm) : Arm := (tip (pivot p),left p.2)
def prior (p : Arm) : Arm := (step p.1 (left p.2),right p.2)

theorem reflect (x : V) (d : Axis) : step (step x d) d = x := by
  rcases x with ⟨i,j,e⟩
  fin_cases e <;> simp [step]

theorem listed (x : V) : nbrs x = univ.image (step x) := by
  ext y
  rw [mem_image]
  simp only [mem_univ,true_and]
  rw [Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_one]
  rcases x with ⟨i,j,e⟩
  fin_cases e <;> simp [nbrs,step] <;> grind

theorem stepped (x : V) (i : Axis) : step x i ∈ nbrs x := by
  rw [listed]
  exact mem_image_of_mem _ (mem_univ _)

theorem distinct_steps (x : V) : Function.Injective (step x) := by
  intro d i
  rcases x with ⟨a,b,e⟩
  fin_cases e <;> fin_cases d <;> fin_cases i <;> simp [step] <;> omega

theorem tip_edge (p : Arm) : tip p ∈ nbrs p.1 := stepped _ _

theorem orbit_edge (p : Arm) : (around p).1 ∈ nbrs p.1 := stepped _ _

theorem clockwise (p : Arm) :
    prior (around p) = p ∧ around (prior p) = p ∧
      (prior (pivot p)).1 = tip p := by
  rcases p with ⟨x,d⟩
  fin_cases d <;> simp [prior,around,pivot,tip,left,right,reflect]

theorem around_inj : Function.Injective around :=
  Function.LeftInverse.injective fun p => (clockwise p).1

theorem pivot_inj : Function.Injective pivot := by
  rintro ⟨x,d⟩ ⟨y,i⟩ eq
  have e := congrArg Prod.fst eq
  change x = y at e
  subst y
  fin_cases d <;> fin_cases i <;> simp [pivot,right] at eq ⊢

theorem local_choices (p : Arm) (x : V) (e : x ∈ nbrs p.1) :
    x = tip p ∨ x = (around p).1 ∨ x = (prior p).1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ((listed p.1) ▸ e : x ∈ univ.image (step p.1))
  rcases p with ⟨u,d⟩
  fin_cases d <;> fin_cases i <;> simp [around,prior,pivot,tip,right,left]

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Late96
```

## Corners96.lean

```lean
import Edges96

/-! Dual corners are lattice points. A directed edge joins two of the
three corners at its base and swapping its ends reverses the dual edge. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

abbrev Node := ℤ × ℤ

def node (p : Late96.Arm) : Node :=
  let i := p.1.1
  let j := p.1.2.1
  let z := p.1.2.2
  if z=0 then (i+(if p.2=0 then 1 else 0),j+(if p.2=1 then 1 else 0))
  else (i+(if p.2=0 then 0 else 1),j+(if p.2=1 then 0 else 1))

def mirror (p : Late96.Arm) : Late96.Arm := (tip p,p.2)

def toward (p : Late96.Arm) := node (pivot p)
def away (p : Late96.Arm) := node (p.1,Late96.left p.2)

def rank (x : V) : ℤ := 2*x.1 + if x.2.2=0 then 0 else 1
def chosen (x : V) : Late96.Arm := (x,if x.2.2=0 then 2 else 0)

theorem rotates (p : Late96.Arm) : node (around p) = node p := by
  rcases p with ⟨⟨i,j,e⟩,d⟩
  fin_cases d <;> fin_cases e <;> simp [around,node,pivot,tip,Late96.step,Late96.left,right]

theorem rotates_back (p : Late96.Arm) : node (prior p) = node p := by
  have h := rotates (prior p)
  rwa [(clockwise p).2.1,eq_comm] at h

theorem mirror_twice (p : Late96.Arm) : mirror (mirror p) = p := by
  simp [mirror,tip,reflect]

theorem mirror_inj : Function.Injective mirror :=
  Function.LeftInverse.injective mirror_twice

theorem endpoints (p : Late96.Arm) :
    toward (mirror p) = away p ∧ away (mirror p) = toward p := by
  rcases p with ⟨⟨i,j,e⟩,d⟩
  fin_cases d <;> fin_cases e <;> simp [toward,away,mirror,node,pivot,tip,Late96.step,Late96.left,right]

theorem rank_lt (x : V) : rank x < rank (tip (chosen x)) := by
  rcases x with ⟨i,j,e⟩
  fin_cases e <;> simp [rank,tip,chosen,Late96.step]
  omega

theorem corners_distinct (p q : Late96.Arm) (same : node p = node q)
    (axis : p.2 = q.2) (tone : p.1.2.2 = q.1.2.2) : p = q := by
  rcases p with ⟨⟨i,j,e⟩,d⟩
  rcases q with ⟨⟨k,l,f⟩,a⟩
  change d=a at axis
  change e=f at tone
  subst d f
  fin_cases e <;> simp [node] at same ⊢ <;> exact same

def half (A : Finset V) := A ×ˢ (univ : Finset Axis)
def edgeOut (A : Finset V) := (half A).filter fun p => tip p ∉ A
def both (A : Finset V) := half A ∪ (edgeOut A).image mirror
def removed (A : Finset V) := A.image chosen ∪ (A.image chosen).image mirror
def kept (A : Finset V) := both A \ removed A
def nodes (A : Finset V) := (half A).image node

theorem half_mem : p ∈ half A ↔ p.1 ∈ A := by simp [half]

theorem half_count (A : Finset V) : (half A).card = 3*A.card := by
  rw [half,card_product,card_univ,Fintype.card_fin,mul_comm]

theorem both_mem : p ∈ both A ↔ p.1 ∈ A ∨ tip p ∈ A := by
  have eq : p ∈ (edgeOut A).image mirror ↔ mirror p ∈ edgeOut A :=
    ⟨fun h => by obtain ⟨q,m,rfl⟩ := mem_image.mp h; rwa [mirror_twice],
     fun h => mem_image.mpr ⟨_,h,mirror_twice p⟩⟩
  rw [both,mem_union,eq,edgeOut,mem_filter,half_mem,half_mem]
  change p.1 ∈ A ∨ tip p ∈ A ∧ (mirror (mirror p)).1 ∉ A ↔ _
  rw [mirror_twice]
  tauto

theorem removed_flip (p : Late96.Arm) : mirror p ∈ removed A ↔ p ∈ removed A := by
  have f (q : Late96.Arm) (h : q ∈ removed A) : mirror q ∈ removed A := by
    rcases mem_union.mp h with h|h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    rw [mirror_twice]
    exact mem_union_left _ m
  exact ⟨fun h => mirror_twice p ▸ f _ h,f p⟩

theorem kept_flip (h : p ∈ kept A) : mirror p ∈ kept A := by
  obtain ⟨hit,off⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨both_mem.mpr ?_,mt (removed_flip p).mp off⟩
  change tip p ∈ A ∨ (mirror (mirror p)).1 ∈ A
  rw [mirror_twice]
  exact Or.symm (both_mem.mp hit)

theorem edge_count (A : Finset V) : (kept A).card = A.card + (edgeOut A).card := by
  have b : Disjoint (half A) ((edgeOut A).image mirror) := by
    apply disjoint_left.mpr
    intro p i h
    obtain ⟨q,k,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp k).2 (half_mem.mp i)
  have d : Disjoint (A.image chosen) ((A.image chosen).image mirror) := by
    apply disjoint_left.mpr
    intro p i h
    obtain ⟨x,k,rfl⟩ := mem_image.mp i
    obtain ⟨q,m,eq⟩ := mem_image.mp h
    obtain ⟨y,l,rfl⟩ := mem_image.mp m
    have a := rank_lt x
    have c := rank_lt y
    change rank (chosen x).1 < rank (tip (chosen x)) at a
    rw [←eq] at a
    change rank (tip (chosen y)) < rank (mirror (mirror (chosen y))).1 at a
    rw [mirror_twice] at a
    exact lt_asymm c a
  have sub : removed A ⊆ both A := by
    intro p h
    apply both_mem.mpr
    rcases mem_union.mp h with i|i
    · obtain ⟨x,k,rfl⟩ := mem_image.mp i
      exact Or.inl k
    obtain ⟨q,m,rfl⟩ := mem_image.mp i
    obtain ⟨x,k,rfl⟩ := mem_image.mp m
    right
    change (mirror (mirror (chosen x))).1 ∈ A
    rw [mirror_twice]
    exact k
  have ct := card_sdiff_add_card_eq_card sub
  have ch : Function.Injective chosen := fun _ _ eq => congrArg Prod.fst eq
  change (kept A).card + (removed A).card = (both A).card at ct
  rw [removed,both,card_union_of_disjoint d,card_union_of_disjoint b,
    card_image_of_injective _ mirror_inj,card_image_of_injective _ ch,
    card_image_of_injective _ mirror_inj,half_count] at ct
  omega

#print axioms edge_count
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Tree96.lean

```lean
import Corners96

/-! Grow a connected set of dual vertices from one vertex. Each addition
supplies the two orientations of a distinct retained dual edge. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

def joins (P : Finset Late96.Arm) (T : Finset Node) :=
  P.filter fun p => toward p ∈ T ∧ away p ∈ T

def Connects (P : Finset Late96.Arm) (S : Finset Node) : Prop :=
  ∀ T ⊆ S, T.Nonempty → T ≠ S →
    ∃ p ∈ P, toward p ∈ T ∧ away p ∈ S \ T

theorem spanning {S : Finset Node} (ne : S.Nonempty)
    (conn : Connects (kept A) S) (k : ℕ) (le : k+1 ≤ S.card) :
    ∃ T ⊆ S, T.card = k+1 ∧ 2*k ≤ (joins (kept A) T).card := by
  induction k with
  | zero =>
    obtain ⟨x,m⟩ := ne
    exact ⟨{x},singleton_subset_iff.mpr m,card_singleton _,by omega⟩
  | succ k ih =>
    obtain ⟨T,sub,size,low⟩ := ih (by omega)
    have nonempty := card_pos.mp (show 0 < T.card by omega)
    have diff : T ≠ S := fun eq => by rw [eq] at size;omega
    obtain ⟨p,edge,old,new⟩ := conn T sub nonempty diff
    obtain ⟨inside,off⟩ := mem_sdiff.mp new
    let U := insert (away p) T
    refine ⟨U,insert_subset inside sub,?_,?_⟩
    · rw [show U = insert (away p) T from rfl,card_insert_of_notMem off,size]
    let B := joins (kept A) T
    have a : p ∉ B := fun h => off (mem_filter.mp h).2.2
    have b : mirror p ∉ B := by
      intro h
      have e := (mem_filter.mp h).2.1
      rw [(endpoints p).1] at e
      exact off e
    have pair : p ≠ mirror p := by
      intro eq
      exact off ((eq ▸ old : toward (mirror p) ∈ T) |> fun v => (endpoints p).1 ▸ v)
    have ends : toward p ∈ U ∧ away p ∈ U := ⟨mem_insert_of_mem old,mem_insert_self _ _⟩
    have inc : insert p (insert (mirror p) B) ⊆ joins (kept A) U := by
      apply insert_subset (mem_filter.mpr ⟨edge,ends⟩)
      apply insert_subset (mem_filter.mpr ⟨kept_flip edge,by rw [(endpoints p).1,(endpoints p).2];exact ends.symm⟩)
      intro q m
      obtain ⟨e,l,r⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨e,mem_insert_of_mem l,mem_insert_of_mem r⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem (show p ∉ insert (mirror p) B by simp [pair,a]),
      card_insert_of_notMem b] at bound
    change 2*k ≤ B.card at low
    omega

theorem sparsity {S : Finset Node} (ne : S.Nonempty)
    (conn : Connects (kept A) S) : 2*S.card ≤ A.card + (edgeOut A).card + 2 := by
  have pos := card_pos.mpr ne
  obtain ⟨T,_,_,bound⟩ := spanning ne conn (S.card-1) (by omega)
  have hi : (joins (kept A) T).card ≤ (kept A).card := card_le_card (filter_subset _ _)
  rw [edge_count] at hi
  omega

#print axioms sparsity
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Connected96.lean

```lean
import Tree96

/-! Delete one dual edge per triangle. If the remaining edges fail to
join the two sides of some partition, a deleted edge that crosses
it would force another deleted crossing at strictly smaller rank. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

def Region (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ B ⊆ A, B.Nonempty →
    (∀ x ∈ B, ∀ y ∈ A, y ∈ nbrs x → y ∈ B) → A ⊆ B

def agrees (T : Finset Node) (p : Late96.Arm) : Prop := toward p ∈ T ↔ away p ∈ T

def along (p : Late96.Arm) : Late96.Arm := (p.1,Late96.left p.2)

theorem triangle {T : Finset Node} (a : agrees T (pivot p)) (b : agrees T (along p)) :
    agrees T p := by
  rcases p with ⟨x,d⟩
  fin_cases d <;> simp only [agrees,toward,away,pivot,along,right,Late96.left] at * <;> tauto

theorem color_all {T : Finset Node} (h : ∀ p ∈ kept A, agrees T p) :
    ∀ p ∈ half A, agrees T p := by
  classical
  let bad := A.filter fun x => ¬agrees T (chosen x)
  have reduce (q : Late96.Arm) (e : q.1 ∈ A) (diff : q ≠ chosen q.1) (cross : ¬agrees T q) :
      ∃ y ∈ bad, rank y < rank q.1 := by
    have drop : q ∈ removed A := by
      by_contra no
      exact cross (h q (mem_sdiff.mpr ⟨both_mem.mpr (Or.inl e),no⟩))
    rcases mem_union.mp drop with m|m
    · obtain ⟨x,_,rfl⟩ := mem_image.mp m
      exact (diff rfl).elim
    obtain ⟨p,a,rfl⟩ := mem_image.mp m
    obtain ⟨x,b,rfl⟩ := mem_image.mp a
    refine ⟨x,mem_filter.mpr ⟨b,?_⟩,rank_lt x⟩
    intro good
    apply cross
    unfold agrees
    rw [(endpoints _).1,(endpoints _).2]
    exact good.symm
  have calm (x : V) (m : x ∈ A) : agrees T (chosen x) := by
    by_contra badx
    obtain ⟨y,e,least⟩ := exists_min_image bad rank ⟨x,mem_filter.mpr ⟨m,badx⟩⟩
    obtain ⟨q,notset⟩ := mem_filter.mp e
    apply notset
    apply triangle
    · by_contra cross
      have diff : pivot (chosen y) ≠ chosen y :=
        fun eq => (show ∀ i : Axis, right i ≠ i by decide) _ (congrArg Prod.snd eq)
      obtain ⟨z,k,l⟩ := reduce _ q diff cross
      exact (least z k).not_gt l
    by_contra cross
    have diff : along (chosen y) ≠ chosen y :=
      fun eq => (show ∀ i : Axis, Late96.left i ≠ i by decide) _ (congrArg Prod.snd eq)
    obtain ⟨z,k,l⟩ := reduce _ q diff cross
    exact (least z k).not_gt l
  intro p e
  have m := half_mem.mp e
  by_cases eq : p = chosen p.1
  · rw [eq]
    exact calm _ m
  by_contra cross
  obtain ⟨y,k,_⟩ := reduce _ m eq cross
  exact (mem_filter.mp k).2 (calm _ (mem_filter.mp k).1)

theorem color_triangle {T : Finset Node} (h : ∀ p ∈ half A, agrees T p)
    (m : x ∈ A) (i j : Axis) : node (x,i) ∈ T ↔ node (x,j) ∈ T := by
  have a := h (x,0) (half_mem.mpr m)
  have b := h (x,1) (half_mem.mpr m)
  fin_cases i <;> fin_cases j <;>
    simp only [agrees,toward,away,pivot,right,Late96.left] at a b ⊢ <;> tauto

theorem same_color {T : Finset Node} (reg : Region A)
    (h : ∀ p ∈ half A, agrees T p) (sub : T ⊆ nodes A) (ne : T.Nonempty) :
    T = nodes A := by
  let B := A.filter fun x => node (x,0) ∈ T
  have some : B.Nonempty := by
    obtain ⟨x,m⟩ := ne
    obtain ⟨⟨v,i⟩,e,rfl⟩ := mem_image.mp (sub m)
    have z := half_mem.mp e
    exact ⟨v,mem_filter.mpr ⟨z,(color_triangle h z i 0).mp m⟩⟩
  have closed (x : V) (e : x ∈ B) (y : V) (m : y ∈ A) (a : y ∈ nbrs x) : y ∈ B := by
    obtain ⟨u,z⟩ := mem_filter.mp e
    rw [listed] at a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    let p : Late96.Arm := (x,i)
    have k : toward p ∈ T := (color_triangle h u 0 (right i)).mp z
    rw [←(endpoints p).2] at k
    exact mem_filter.mpr ⟨m,(color_triangle h m (Late96.left i) 0).mp k⟩
  have all := reg.2 B (filter_subset _ _) some closed
  apply Subset.antisymm sub
  intro x e
  obtain ⟨⟨v,i⟩,m,rfl⟩ := mem_image.mp e
  have z : v ∈ A := half_mem.mp m
  exact (color_triangle h z 0 i).mp (mem_filter.mp (all z)).2

#print axioms same_color
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Euler96.lean

```lean
import Connected96

/-! For a finite connected region, the number of dual vertices is
at most half the sum of area and edge perimeter, plus one. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

theorem present (m : p ∈ kept A) : toward p ∈ nodes A ∧ away p ∈ nodes A := by
  have direct (q : Late96.Arm) (h : q.1 ∈ A) : toward q ∈ nodes A ∧ away q ∈ nodes A :=
    ⟨mem_image.mpr ⟨pivot q,half_mem.mpr h,rfl⟩,mem_image.mpr ⟨along q,half_mem.mpr h,rfl⟩⟩
  rcases both_mem.mp (mem_sdiff.mp m).1 with e|e
  · exact direct p e
  have eq := direct (mirror p) e
  rw [(endpoints p).1,(endpoints p).2] at eq
  exact eq.symm

theorem joins_nodes (reg : Region A) : Connects (kept A) (nodes A) := by
  intro T sub ne no
  by_contra missing
  have walk (p : Late96.Arm) (m : p ∈ kept A) (a : toward p ∈ T) : away p ∈ T := by
    by_contra off
    exact missing ⟨p,m,a,mem_sdiff.mpr ⟨(present m).2,off⟩⟩
  apply no
  refine same_color reg (color_all ?_) sub ne
  intro p m
  refine ⟨walk p m,?_⟩
  have b := walk (mirror p) (kept_flip m)
  rwa [(endpoints p).1,(endpoints p).2] at b

theorem euler (reg : Region A) :
    2*(nodes A).card ≤ A.card + (edgeOut A).card + 2 := by
  obtain ⟨x,h⟩ := reg.1
  have ne : (half A).Nonempty := ⟨(x,0),half_mem.mpr h⟩
  exact sparsity (ne.image _) (joins_nodes reg)

def key (p : Late96.Arm) := (node p,p.2,p.1.2.2)

theorem key_inj : Function.Injective key := by
  intro p q h
  simp only [key,Prod.mk.injEq] at h
  exact corners_distinct p q h.1 h.2.1 h.2.2

theorem available (reg : Region A) (inc : ∀ p ∈ X, node p ∈ nodes A) :
    X.card ≤ 3*A.card + 3*(edgeOut A).card + 6 := by
  have sub : X.image key ⊆ nodes A ×ˢ ((univ : Finset Axis) ×ˢ (univ : Finset (Fin 2))) := by
    intro z e
    obtain ⟨p,m,rfl⟩ := mem_image.mp e
    exact mem_product.mpr ⟨inc p m,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ key_inj,card_product,card_product,
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at bound
  have e := euler reg
  omega

#print axioms euler
#print axioms available
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Turns96.lean

```lean
import Euler96

/-! Classify the corners on the opposite side of a cut. Each cut edge
gives one outside corner of each orientation. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

def east (A : Finset V) := (half (rim A)).filter fun p => (around p).1 ∈ A
def west (A : Finset V) := (half (rim A)).filter fun p => (prior p).1 ∈ A

def dart (p : Late96.Arm) : Late96.Arm := along (mirror p)
def dart' (p : Late96.Arm) : Late96.Arm := pivot (mirror p)

theorem right_back (p : Late96.Arm) : pivot (along p) = p ∧ along (pivot p) = p := by
  rcases p with ⟨x,i⟩
  fin_cases i <;> simp [pivot,along,right,Late96.left]

theorem east_mem : p ∈ east A ↔ p.1 ∉ A ∧ (around p).1 ∈ A := by
  rw [east,mem_filter,half_mem]
  exact ⟨fun h => ⟨(mem_rim.mp h.1).1,h.2⟩,fun h =>
    ⟨mem_rim.mpr ⟨h.1,_,h.2,reverse_nbr (orbit_edge p)⟩,h.2⟩⟩

theorem west_mem : p ∈ west A ↔ p.1 ∉ A ∧ (prior p).1 ∈ A := by
  rw [west,mem_filter,half_mem]
  exact ⟨fun h => ⟨(mem_rim.mp h.1).1,h.2⟩,fun h =>
    ⟨mem_rim.mpr ⟨h.1,_,h.2,reverse_nbr (stepped _ _)⟩,h.2⟩⟩

theorem east_count (A : Finset V) : (east A).card = (edgeOut A).card := by
  have eq : (edgeOut A).image dart = east A := by
    ext p
    constructor
    · intro h
      obtain ⟨q,m,rfl⟩ := mem_image.mp h
      refine east_mem.mpr ⟨(mem_filter.mp m).2,?_⟩
      change (mirror (pivot (along (mirror q)))).1 ∈ A
      rw [(right_back _).1,mirror_twice]
      exact half_mem.mp (mem_filter.mp m).1
    intro h
    obtain ⟨outside,hit⟩ := east_mem.mp h
    refine mem_image.mpr ⟨mirror (pivot p),mem_filter.mpr ⟨half_mem.mpr hit,?_⟩,?_⟩
    · change (mirror (mirror (pivot p))).1 ∉ A
      rw [mirror_twice]
      exact outside
    unfold dart
    rw [mirror_twice,(right_back _).2]
  have inj : Function.Injective dart := by
    intro p q h
    have a := congrArg pivot h
    unfold dart at a
    rw [(right_back _).1,(right_back _).1] at a
    exact mirror_inj a
  rw [←eq,card_image_of_injective _ inj]

theorem west_count (A : Finset V) : (west A).card = (edgeOut A).card := by
  have eq : (edgeOut A).image dart' = west A := by
    ext p
    constructor
    · intro h
      obtain ⟨q,m,rfl⟩ := mem_image.mp h
      refine west_mem.mpr ⟨(mem_filter.mp m).2,?_⟩
      change (mirror (along (pivot (mirror q)))).1 ∈ A
      rw [(right_back _).2,mirror_twice]
      exact half_mem.mp (mem_filter.mp m).1
    intro h
    obtain ⟨outside,hit⟩ := west_mem.mp h
    refine mem_image.mpr ⟨mirror (along p),mem_filter.mpr ⟨half_mem.mpr hit,?_⟩,?_⟩
    · change (mirror (mirror (along p))).1 ∉ A
      rw [mirror_twice]
      exact outside
    unfold dart'
    rw [mirror_twice,(right_back _).1]
  have inj : Function.Injective dart' := pivot_inj.comp mirror_inj
  rw [←eq,card_image_of_injective _ inj]

def through (A : Finset V) := east A ∩ west A

/-- Count distinct angles based outside, with both neighboring
positions outside, on faces meeting the region. -/
theorem space (reg : Region A) (showing : ∀ p ∈ X, node p ∈ nodes A)
    (open_ends : ∀ p ∈ X, p.1 ∉ A ∧ (around p).1 ∉ A ∧ (prior p).1 ∉ A) :
    X.card ≤ (east A).card + (through A).card + 6 := by
  have hue : Disjoint (half A) (east A ∪ west A) := by
    apply disjoint_left.mpr
    intro p e m
    rcases mem_union.mp m with h|h
    · exact (east_mem.mp h).1 (half_mem.mp e)
    exact (west_mem.mp h).1 (half_mem.mp e)
  have dis : Disjoint X (half A ∪ (east A ∪ west A)) := by
    apply disjoint_left.mpr
    intro p e m
    obtain ⟨x,r,l⟩ := open_ends p e
    rcases mem_union.mp m with h|h
    · exact x (half_mem.mp h)
    rcases mem_union.mp h with m|m
    · exact r (east_mem.mp m).2
    exact l (west_mem.mp m).2
  have bound := available (X:=X ∪ (half A ∪ (east A ∪ west A))) reg (by
    intro p m
    rcases mem_union.mp m with h|h
    · exact showing p h
    rcases mem_union.mp h with m|m
    · exact mem_image_of_mem _ m
    rcases mem_union.mp m with h|h
    · exact mem_image.mpr ⟨_,half_mem.mpr (east_mem.mp h).2,rotates p⟩
    exact mem_image.mpr ⟨_,half_mem.mpr (west_mem.mp h).2,rotates_back p⟩)
  rw [card_union_of_disjoint dis,card_union_of_disjoint hue,half_count] at bound
  have eq := card_union_add_card_inter (east A) (west A)
  have a := east_count A
  have b := west_count A
  unfold through
  omega

#print axioms space
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Price96.lean

```lean
import Turns96

/-! At a rim vertex, occupied and late directions are disjoint. A
proper nonempty occupied set has either one or two directions. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

def sweep (I J : Finset Axis) :=
  univ.filter fun i => right i ∈ I ∧ Late96.left i ∈ J

def hit (I : Finset Axis) := univ.filter fun i => right i ∈ I

theorem price :
    ∀ I J : Finset Axis, Disjoint I J → I.Nonempty → I ≠ univ →
      2*J.card + (hit I).card + (sweep I I).card ≤
        3 + (sweep I J).card + (sweep J I).card := by decide

def rays (x : V) (A : Finset V) := univ.filter fun i => Late96.step x i ∈ A

theorem ray_count (x : V) (A : Finset V) :
    (rays x A).card = (nbrs x ∩ A).card := by
  have eq : (rays x A).image (Late96.step x) = nbrs x ∩ A := by
    ext y
    rw [listed]
    simp only [rays,mem_image,mem_inter,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,rfl⟩,h⟩
    rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,h,rfl⟩
  rw [←eq,card_image_of_injective _ (distinct_steps x)]

def bill (A B C : Finset V) := (half (rim A)).filter fun p =>
  (around p).1 ∈ B ∧ (prior p).1 ∈ C

theorem bill_count (A B C : Finset V) :
    (bill A B C).card = ∑ x ∈ rim A, (sweep (rays x B) (rays x C)).card := by
  rw [bill,card_eq_sum_ones,sum_filter,half,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sweep,card_eq_sum_ones,sum_filter]
  simp only [mem_filter,mem_univ,true_and,rays,around,pivot,prior,tip]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [*]

theorem east_at (A : Finset V) :
    (east A).card = ∑ x ∈ rim A, (hit (rays x A)).card := by
  rw [east,card_eq_sum_ones,sum_filter,half,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [hit,card_eq_sum_ones,sum_filter]
  simp only [mem_filter,mem_univ,true_and,rays,around,pivot,tip]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [*]

theorem through_eq (A : Finset V) : through A = bill A A A := by
  ext p
  simp only [through,bill,east,west,mem_inter,mem_filter]
  tauto

#print axioms price
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Pair96.lean

```lean
import Price96

/-! Sum local prices over the rim, charging late neighbors only at
the selected subset of guards. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

variable {G : Finset V}

def focus (G : Finset V) (X : Finset Late96.Arm) := X.filter fun p => p.1 ∈ G

def hollowFree (U : Finset V) := ∀ x ∈ rim U, ¬ nbrs x ⊆ U

theorem focused_count (A B C G : Finset V) :
    (focus G (bill A B C)).card = ∑ x ∈ rim A,
      if x ∈ G then (sweep (rays x B) (rays x C)).card else 0 := by
  rw [focus,bill,filter_filter,card_eq_sum_ones,sum_filter,half,sum_product]
  refine sum_congr rfl fun x _ => ?_
  split
  next h =>
    rw [sweep,card_eq_sum_ones,sum_filter]
    simp only [h,and_true,rays,mem_filter,mem_univ,true_and,around,pivot,prior,tip]
  next h => simp [h]

theorem at_rim (tight : hollowFree U) (apart : Disjoint U B) (m : x ∈ rim U) :
    2*(rays x B).card + (hit (rays x U)).card + (sweep (rays x U) (rays x U)).card ≤
      3 + (sweep (rays x U) (rays x B)).card + (sweep (rays x B) (rays x U)).card := by
  apply price
  · exact disjoint_left.mpr fun _ a b => disjoint_left.mp apart (mem_filter.mp a).2 (mem_filter.mp b).2
  · obtain ⟨_,v,e,adj⟩ := mem_rim.mp m
    have old := reverse_nbr adj
    rw [listed] at old
    obtain ⟨d,_,rfl⟩ := mem_image.mp old
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  intro eq
  apply tight x m
  rw [listed]
  intro y h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp (eq.symm.subset (mem_univ i))).2

theorem piece (tight : hollowFree U) (apart : Disjoint U B) (G : Finset V) (x : V) (m : x ∈ rim U) :
    2*(if x ∈ G then (nbrs x ∩ B).card else 0) +
      (hit (rays x U)).card + (sweep (rays x U) (rays x U)).card ≤
    3 + (if x ∈ G then (sweep (rays x U) (rays x B)).card else 0) +
      (if x ∈ G then (sweep (rays x B) (rays x U)).card else 0) := by
  by_cases active : x ∈ G
  · simp only [if_pos active,←ray_count]
    exact at_rim tight apart m
  have quiet := at_rim tight (disjoint_empty_right U) m
  simp [rays,sweep] at quiet
  simpa [active,rays,sweep] using quiet

theorem pairs (tight : hollowFree U) (apart : Disjoint U B) (G : Finset V) :
    2*crossCount (rim U ∩ G) B + (east U).card + (through U).card ≤
      3*(rim U).card + (focus G (bill U U B)).card + (focus G (bill U B U)).card := by
  have total := sum_le_sum (s:=rim U) (piece tight apart G)
  have eq : (rim U).filter (fun x => x ∈ G) = rim U ∩ G := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,eq,←east_at,
    ←bill_count,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    mul_comm (rim U).card,←focused_count,←focused_count] at total
  rw [through_eq]
  exact total

#print axioms pairs
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Angles96.lean

```lean
import Pair96

/-! Across a guard, charge a corner at the late neighbor for each
ordered choice of an early and a late neighbor. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

def westward (U B G : Finset V) := (focus G (bill U U B)).image prior
def eastward (U B G : Finset V) := (focus G (bill U B U)).image around
def twins (U B G : Finset V) := westward U B G ∩ eastward U B G

def Far (U B : Finset V) := Disjoint U B ∧ ∀ v ∈ B, ∀ w ∈ nbrs v, w ∉ U

variable {G : Finset V}

theorem previous_inj : Function.Injective prior :=
  Function.LeftInverse.injective fun p => (clockwise p).2.1

theorem westward_mem (e : p ∈ westward U B G) :
    p.1 ∈ B ∧ (around p).1 ∈ G ∧ node p ∈ nodes U := by
  obtain ⟨q,m,rfl⟩ := mem_image.mp e
  obtain ⟨a,g⟩ := mem_filter.mp m
  obtain ⟨_,x,y⟩ := mem_filter.mp a
  rw [(clockwise q).2.1,rotates_back]
  exact ⟨y,g,mem_image.mpr ⟨_,half_mem.mpr x,rotates q⟩⟩

theorem eastward_mem (e : p ∈ eastward U B G) :
    p.1 ∈ B ∧ (prior p).1 ∈ G ∧ node p ∈ nodes U := by
  obtain ⟨q,m,rfl⟩ := mem_image.mp e
  obtain ⟨a,g⟩ := mem_filter.mp m
  obtain ⟨_,x,y⟩ := mem_filter.mp a
  rw [(clockwise q).1,rotates]
  exact ⟨x,g,mem_image.mpr ⟨_,half_mem.mpr y,rotates_back q⟩⟩

theorem together (e : p ∈ westward U B G ∪ eastward U B G) :
    p.1 ∈ B ∧ node p ∈ nodes U := by
  rcases mem_union.mp e with w|w
  · exact ⟨(westward_mem w).1,(westward_mem w).2.2⟩
  exact ⟨(eastward_mem w).1,(eastward_mem w).2.2⟩

theorem angles (reg : Region U) (tight : hollowFree U) (far : Far U B) (G : Finset V) :
    2*crossCount (rim U ∩ G) B ≤ 3*(rim U).card + (twins U B G).card + 6 := by
  have h := space (X:=westward U B G ∪ eastward U B G) reg
    (fun _ m => (together m).2) (by
      intro p a
      have b := (together a).1
      exact ⟨fun e => disjoint_left.mp far.1 e b,far.2 _ b _ (orbit_edge p),
        far.2 _ b _ (stepped _ _)⟩)
  have ct := card_union_add_card_inter (westward U B G) (eastward U B G)
  have bound := pairs tight far.1 G
  change 2*crossCount (rim U ∩ G) B ≤
    3*(rim U).card + (westward U B G ∩ eastward U B G).card + 6
  unfold westward eastward at *
  rw [card_image_of_injective _ previous_inj,card_image_of_injective _ around_inj] at ct
  omega

#print axioms angles
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Sources96.lean

```lean
import Edges96
import Result1319

/-! Connectivity, cut layers, terminal leaves and paths. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Late96
open Finset Deadlines
variable {A : Finset V} {t : ℕ} {y : V}

theorem one_component (s : Strategy) (m : ℕ) (B : Finset V) (ne : B.Nonempty)
    (sub : B ⊆ burn s m) (closed : ∀ x ∈ B, ∀ y ∈ burn s m, y ∈ nbrs x → y ∈ B) :
    burn s m ⊆ B := by
  have same (t : ℕ) (le : t ≤ m) (x : V) (h : x ∈ burn s t) : x ∈ B ↔ origin ∈ B := by
    induction t generalizing x with
    | zero => rw [show x = origin from mem_singleton.mp h]
    | succ t ih =>
      have prev := (Nat.le_succ t).trans le
      have now := burn_mono s le h
      rw [burn_step] at h
      rcases mem_union.mp h with old|fresh
      · exact ih prev x old
      obtain ⟨y,k,a⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
      exact Iff.trans ⟨fun q => closed x q y (burn_mono s prev k) (reverse_nbr a),
        fun q => closed y q x now a⟩ (ih prev y k)
  obtain ⟨x,e⟩ := ne
  exact fun y a => (same m le_rfl y a).mpr ((same m le_rfl x (sub e)).mp e)

def tail (A : Finset V) (t : ℕ) := A \ ball A t
def body (A : Finset V) (t : ℕ) :=
  (tail A t).filter fun x => 2 ≤ (nbrs x ∩ A).card
def tips (A : Finset V) (t : ℕ) := tail A t \ body A t
def layer (A : Finset V) (t : ℕ) := ball A (t+1) \ ball A t

theorem body_tail (A : Finset V) (t : ℕ) : body A t ⊆ tail A t := filter_subset _ _

theorem tip_degree {v : V} (h : v ∈ tips A t) :
    (nbrs v ∩ A).card ≤ 1 ∧ 2 ≤ (nbrs v ∩ rim A).card := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  have small : (nbrs v ∩ A).card ≤ 1 := by
    by_contra! bad
    exact b (mem_filter.mpr ⟨a,bad⟩)
  have sub : nbrs v \ A ⊆ nbrs v ∩ rim A := by
    intro z m
    obtain ⟨edge,out⟩ := mem_sdiff.mp m
    exact mem_inter.mpr ⟨edge,mem_rim.mpr ⟨out,v,(mem_sdiff.mp a).1,edge⟩⟩
  have cost := card_sdiff_add_card_inter (nbrs v) A
  rw [three] at cost
  exact ⟨small,(show 2 ≤ (nbrs v \ A).card by omega).trans (card_le_card sub)⟩

theorem edge_mono {B C : Finset V} (sub : B ⊆ C) (A : Finset V) :
    crossCount A B ≤ crossCount A C := by
  rw [cross_swap,cross_swap A C]
  exact cross_mono sub _

theorem edge_union (A B C : Finset V) :
    crossCount (B ∪ C) A ≤ crossCount B A + crossCount C A := by
  unfold crossCount
  rw [←sum_union_inter]
  exact Nat.le_add_right _ _

theorem tip_edges (A : Finset V) (t : ℕ) :
    crossCount (tips A t) (body A t) ≤ (tips A t).card := by
  apply le_trans (edge_mono ((body_tail A t).trans (show tail A t ⊆ A from sdiff_subset)) _)
  simpa [crossCount] using
    sum_le_sum (s:=tips A t) (fun x e => (tip_degree (v:=x) e).1)

def Arrival (A : Finset V) (t : ℕ) (x : V) :=
  x ∈ ball A t ∧ ∀ j < t, x ∉ ball A j

theorem previous (h : Arrival A (t+1) y) :
    ∃ x, Arrival A t x ∧ y ∈ nbrs x := by
  have a := h.1
  rw [ball] at a
  obtain ⟨m,v⟩ := mem_inter.mp ((mem_union.mp a).resolve_left (h.2 t (by omega)))
  obtain ⟨x,j,k⟩ := mem_biUnion.mp m
  exact ⟨x,⟨j,fun i lt g => h.2 (i+1) (by omega) (reach_next g k v)⟩,k⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Late96
```

## Thin96.lean

```lean
import Sources96

/-! Count only late cells having two late neighbors. A site first
reached on the next turn now contributes at most one cut edge. If
retained it has at most one earlier neighbor. If discarded it has
at most one retained neighbor. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Shift96
open Finset Deadlines Late96
variable {A : Finset V} {t n : ℕ} {u x y z b : V} {d : Axis}

def trim (A : Finset V) (n : ℕ) :=
  (tail A n).filter fun x => 2 ≤ (nbrs x ∩ tail A n).card

theorem trim_tail (A : Finset V) (n : ℕ) : trim A n ⊆ tail A n := filter_subset _ _

theorem trim_body (A : Finset V) (n : ℕ) : trim A n ⊆ body A n := by
  intro v m
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,b.trans (card_le_card (inter_subset_inter Subset.rfl sdiff_subset))⟩

theorem next_layer (a : x ∈ tail A n) (e : y ∈ nbrs x) (m : y ∈ ball A n) :
    x ∈ layer A n := by
  obtain ⟨inside,late⟩ := mem_sdiff.mp a
  exact mem_sdiff.mpr ⟨reach_next m (reverse_nbr e) inside,late⟩

theorem only_one (m : x ∈ layer A n \ trim A n) : (nbrs x ∩ trim A n).card ≤ 1 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have old := mem_sdiff.mp a
  have inside : x ∈ A := by
    have v := old.1
    rw [ball] at v
    exact (mem_inter.mp ((mem_union.mp v).resolve_left old.2)).2
  by_contra! many
  exact b (mem_filter.mpr ⟨mem_sdiff.mpr ⟨inside,old.2⟩,
    many.trans_le (card_le_card (inter_subset_inter Subset.rfl (trim_tail _ _)))⟩)

theorem early_at_most (m : x ∈ trim A n) : (nbrs x ∩ ball A n).card ≤ 1 := by
  have many := (mem_filter.mp m).2
  have sub : nbrs x ∩ ball A n ⊆ nbrs x \ (nbrs x ∩ tail A n) := by
    intro v e
    obtain ⟨a,b⟩ := mem_inter.mp e
    exact mem_sdiff.mpr ⟨a,fun q => (mem_sdiff.mp (mem_inter.mp q).2).2 b⟩
  have ct := card_sdiff_add_card_eq_card (show nbrs x ∩ tail A n ⊆ nbrs x from inter_subset_left)
  rw [three] at ct
  exact (card_le_card sub).trans (by omega)

theorem retained_cut (A : Finset V) (n : ℕ) :
    crossCount (ball A n) (trim A n) ≤ (layer A n ∩ trim A n).card := by
  have each (x : V) (m : x ∈ trim A n) :
      (nbrs x ∩ ball A n).card ≤ if x ∈ layer A n then 1 else 0 := by
    split
    · exact early_at_most m
    next off =>
      by_contra! pos
      obtain ⟨y,e⟩ := card_pos.mp pos
      obtain ⟨a,b⟩ := mem_inter.mp e
      exact off (next_layer (trim_tail A n m) a b)
  have sum := sum_le_sum each
  rw [←sum_filter] at sum
  have eq : (trim A n).filter (fun x => x ∈ layer A n) = layer A n ∩ trim A n := by
    ext x
    simp [and_comm]
  rw [cross_swap]
  simpa [eq,crossCount] using sum

theorem layer_cut (A : Finset V) (n : ℕ) :
    crossCount (layer A n \ trim A n) (trim A n) + crossCount (ball A n) (trim A n) ≤
      (layer A n).card := by
  have e : crossCount (layer A n \ trim A n) (trim A n) ≤ (layer A n \ trim A n).card := by
    simpa [crossCount] using sum_le_sum (s:=layer A n \ trim A n)
      (fun x m => only_one (x:=x) m)
  have r := retained_cut A n
  have c := card_sdiff_add_card_inter (layer A n) (trim A n)
  omega

theorem discarded (m : x ∈ tail A n) (bad : x ∉ trim A n) :
    x ∈ tips A n ∨ x ∈ layer A n \ trim A n := by
  by_cases w : x ∈ body A n
  · right
    apply mem_sdiff.mpr
    refine ⟨?_,bad⟩
    by_contra miss
    have same : nbrs x ∩ A ⊆ nbrs x ∩ tail A n := by
      intro v e
      obtain ⟨p,q⟩ := mem_inter.mp e
      exact mem_inter.mpr ⟨p,mem_sdiff.mpr ⟨q,fun r => miss (next_layer m p r)⟩⟩
    exact bad (mem_filter.mpr ⟨m,(mem_filter.mp w).2.trans (card_le_card same)⟩)
  exact .inl (mem_sdiff.mpr ⟨m,w⟩)

theorem counts (A : Finset V) (n : ℕ) :
    (labels (trim A n)).card ≤
      crossCount (rim A) (body A n) + (tips A n).card + (layer A n).card := by
  have sub : rim (trim A n) ⊆ (rim A ∪ tips A n) ∪
      ((layer A n \ trim A n) ∪ ball A n) := by
    intro v h
    obtain ⟨off,x,m,e⟩ := mem_rim.mp h
    by_cases past : v ∈ ball A n
    · exact mem_union_right _ (mem_union_right _ past)
    by_cases inA : v ∈ A
    · rcases discarded (mem_sdiff.mpr ⟨inA,past⟩ : v ∈ tail A n) off with a|a
      · exact mem_union_left _ (mem_union_right _ a)
      exact mem_union_right _ (mem_union_left _ a)
    have now := (mem_sdiff.mp (trim_tail A n m)).1
    exact mem_union_left _ (mem_union_left _ (mem_rim.mpr ⟨inA,_,now,e⟩))
  rw [label_edges]
  apply le_trans ((cross_mono sub _).trans (edge_union _ _ _))
  refine Nat.add_le_add ?_ ((edge_union _ _ _).trans (layer_cut A n))
  apply le_trans (edge_mono (trim_body A n) _)
  exact (edge_union _ _ _).trans (Nat.add_le_add_left (tip_edges _ _) _)

#print axioms counts
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Shift96
```

## TrimPath96.lean

```lean
import Thin96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Shift96
open Finset Deadlines Late96
variable {A : Finset V} {t n : ℕ} {x y z b : V} {d : Axis}

theorem route_in_trim (o : origin ∈ A) (h : Arrival A (t+1) y) (e : z ∈ nbrs y)
    (m : z ∈ A) (last : z ∉ ball A (t+1)) (later : n < t) : y ∈ trim A n := by
  obtain ⟨x,hx,a⟩ := previous h
  have ne : x ≠ z := fun eq => last (eq ▸ balls A (Nat.le_succ _) hx.1)
  have lateX : x ∈ tail A n := mem_sdiff.mpr ⟨inner o _ hx.1,hx.2 _ later⟩
  have lateZ : z ∈ tail A n := mem_sdiff.mpr ⟨m,fun q => last (balls A (by omega : n ≤ t+1) q)⟩
  have sub : ({x,z} : Finset V) ⊆ nbrs y ∩ tail A n :=
    insert_subset (mem_inter.mpr ⟨reverse_nbr a,lateX⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨e,lateZ⟩))
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨inner o _ h.1,h.2 _ (by omega)⟩,
    (card_pair ne).symm.le.trans (card_le_card sub)⟩

def Used96 (A : Finset V) (n t : ℕ) (v : V) (e : Axis × V) : Prop :=
  ∃ u j, u ∈ ball A j ∧ Foot (trim A n) e.1 e.2 u ∧ (j:ℤ)+gap e.1 u v ≤ t

theorem foot_trim (p : Foot (trim A n) d b x) : Foot A d b x :=
  ⟨p.1,p.2.1,fun z u v w => (mem_sdiff.mp (trim_tail A n (p.2.2 z u v w))).1⟩

/-- Three initial labels at n+2, then one per step up to the
penultimate vertex of a shortest path. -/
theorem route_labels (o : origin ∈ A) (late : n+2 ≤ t) (h : Arrival A t y)
    (e : z ∈ nbrs y) (m : z ∈ A) (last : z ∉ ball A t) :
    ∃ U ⊆ labels (trim A n), t+1 ≤ n + U.card ∧ ∀ k ∈ U, Used96 A n t y k := by
  induction t generalizing y z with
  | zero => omega
  | succ t ih =>
    have core := route_in_trim (n:=n) o h e m last (by omega)
    by_cases start : t+1 = n+2
    · choose f mem foot using foot_exists core
      let g : Axis → Axis × V := fun d => (d, f d)
      have inj : Function.Injective g := fun _ _ eq => congrArg Prod.fst eq
      refine ⟨univ.image g,?_,?_,?_⟩
      · intro a m
        obtain ⟨d,_,rfl⟩ := mem_image.mp m
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem d⟩,entered (foot d)⟩
      · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
        omega
      intro k m
      obtain ⟨d,_,rfl⟩ := mem_image.mp m
      exact ⟨y,t+1,h.1,foot d,by simp [gap]⟩
    obtain ⟨x,hx,a⟩ := previous h
    have fresh := h.2 t (by omega)
    obtain ⟨U,sub,size,ready⟩ := ih (by omega) hx a (inner o _ h.1) fresh
    obtain ⟨d,flat'⟩ := flat a
    obtain ⟨b,hb,fy⟩ := foot_exists core d
    have off : (d,b) ∉ U := by
      intro j
      obtain ⟨u,i,r,p,w⟩ := ready _ j
      change (i:ℤ)+gap d u x ≤ t at w
      unfold gap at w
      have len : gap d u y ≤ ((t-i:ℕ):ℤ) := by unfold gap;omega
      have hit := walk_line (foot_trim p) (foot_trim fy) r len
      rw [Nat.add_sub_of_le (by omega : i ≤ t)] at hit
      exact fresh hit
    have mark : (d,b) ∈ labels (trim A n) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hb⟩,entered fy⟩
    refine ⟨_,insert_subset mark sub,?_,?_⟩
    · rw [card_insert_of_notMem off]
      omega
    intro k hk
    rcases mem_insert.mp hk with rfl|old
    · exact ⟨y,t+1,h.1,fy,by simp [gap]⟩
    obtain ⟨u,i,r,p,w⟩ := ready _ old
    refine ⟨u,i,r,p,?_⟩
    have := slope a k.1
    unfold gap at w ⊢
    omega

theorem trim_upper (o : origin ∈ A) (late : n+3 ≤ t) (h : Arrival A t y) :
    t ≤ n + crossCount (rim A) (body A n) + (tips A n).card + (layer A n).card := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨x,hx,e⟩ := previous h
    obtain ⟨U,u,a,_⟩ := route_labels o (by omega : n+2 ≤ t) hx e (inner o _ h.1) (h.2 t (by omega))
    have := (card_le_card u).trans (counts A n)
    omega

#print axioms trim_upper
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Shift96
```

## Fill96.lean

```lean
import Angles96
import TrimPath96

/-! Fill every vacant vertex surrounded by the early region. None of
them has an outside neighbor, so the remaining rim stays fixed. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

def pocket (E : Finset V) := (rim E).filter fun x => nbrs x ⊆ E
def fill (E : Finset V) := E ∪ pocket E

theorem rim_exact (E : Finset V) : rim (fill E) = rim E \ pocket E := by
  ext x
  constructor
  · intro h
    obtain ⟨out,y,m,a⟩ := mem_rim.mp h
    have r : x ∉ E := fun q => out (mem_union_left _ q)
    have old : y ∈ E := (mem_union.mp m).resolve_right (fun z => r ((mem_filter.mp z).2 a))
    exact mem_sdiff.mpr ⟨mem_rim.mpr ⟨r,y,old,a⟩,fun k => out (mem_union_right _ k)⟩
  intro h
  obtain ⟨z,off⟩ := mem_sdiff.mp h
  obtain ⟨out,y,m,a⟩ := mem_rim.mp z
  exact mem_rim.mpr ⟨fun k => (mem_union.mp k).elim out off,y,mem_union_left _ m,a⟩

theorem no_pockets (E : Finset V) : hollowFree (fill E) := by
  intro x e all
  rw [rim_exact] at e
  obtain ⟨a,b⟩ := mem_sdiff.mp e
  apply b
  refine mem_filter.mpr ⟨a,?_⟩
  intro y u
  exact (mem_union.mp (all u)).resolve_right (fun k =>
    (mem_rim.mp a).1 ((mem_filter.mp k).2 (reverse_nbr u)))

theorem filled_region (reg : Region E) : Region (fill E) := by
  refine ⟨reg.1.mono subset_union_left,?_⟩
  intro B sub ne closed
  have touch (x : V) (m : x ∈ pocket E) : ∃ y ∈ E, y ∈ nbrs x := by
    obtain ⟨_,y,n,h⟩ := mem_rim.mp (mem_filter.mp m).1
    exact ⟨y,n,reverse_nbr h⟩
  have both : (B ∩ E).Nonempty := by
    obtain ⟨x,m⟩ := ne
    rcases mem_union.mp (sub m) with p|p
    · exact ⟨x,mem_inter.mpr ⟨m,p⟩⟩
    obtain ⟨y,n,h⟩ := touch _ p
    exact ⟨y,mem_inter.mpr ⟨closed _ m _ (mem_union_left _ n) h,n⟩⟩
  have core : E ⊆ B ∩ E := reg.2 _ inter_subset_right both
    (fun _ m _ n a => mem_inter.mpr ⟨closed _ (mem_inter.mp m).1 _ (mem_union_left _ n) a,n⟩)
  intro x e
  rcases mem_union.mp e with p|p
  · exact (mem_inter.mp (core p)).1
  obtain ⟨y,n,h⟩ := touch x p
  exact closed y (mem_inter.mp (core n)).1 _ e (reverse_nbr h)

theorem game_region (s : Strategy) (t : ℕ) : Region (burn s t) := by
  refine ⟨⟨_,origin_burn s t⟩,?_⟩
  intro B sub ne closed
  exact one_component s t B ne sub closed

theorem tail_far (A : Finset V) (t : ℕ) :
    Far (fill (ball A t)) (tail A (t+1)) := by
  have old (x : V) (h : x ∈ tail A (t+1)) : x ∉ ball A t :=
    fun u => (mem_sdiff.mp h).2 (balls _ (Nat.le_succ _) u)
  have none (x : V) (h : x ∈ tail A (t+1)) (y : V) (m : y ∈ ball A t) (a : x ∈ nbrs y) :
      False := (mem_sdiff.mp h).2 (reach_next m a (mem_sdiff.mp h).1)
  constructor
  · apply disjoint_left.mpr
    intro x e h
    rcases mem_union.mp e with u|u
    · exact old x h u
    obtain ⟨_,y,m,a⟩ := mem_rim.mp (mem_filter.mp u).1
    exact none x h y m a
  intro x h y a m
  rcases mem_union.mp m with u|u
  · exact none x h y u (reverse_nbr a)
  exact old x h ((mem_filter.mp u).2 (reverse_nbr a))

#print axioms filled_region
#print axioms tail_far
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Overlap96.lean

```lean
import Fill96

/-! A corner can be charged twice only at a late tip. The remaining
edge of the tip identifies the corner uniquely. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

def overlaps (U A : Finset V) (t : ℕ) := twins U (tail A t) (rim A)

theorem sole (m : p ∈ overlaps U A t) :
    p.1 ∈ tips A t ∧ nbrs p.1 ∩ A ⊆ {tip p} := by
  obtain ⟨w,e⟩ := mem_inter.mp m
  obtain ⟨late,r,_⟩ := westward_mem w
  obtain ⟨_,l,_⟩ := eastward_mem e
  have sub : nbrs p.1 ∩ A ⊆ {tip p} := by
    intro y k
    obtain ⟨a,b⟩ := mem_inter.mp k
    rcases local_choices p y a with eq|eq|eq
    · exact mem_singleton.mpr eq
    · exact ((mem_rim.mp r).1 (eq ▸ b)).elim
    exact ((mem_rim.mp l).1 (eq ▸ b)).elim
  refine ⟨mem_sdiff.mpr ⟨late,?_⟩,sub⟩
  intro core
  have many := (mem_filter.mp core).2
  have few := card_le_card sub
  rw [card_singleton] at few
  omega

theorem incident (s : Strategy) (m : ℕ) (a : x ∈ burn s m) (ne : origin ≠ x) :
    (nbrs x ∩ burn s m).Nonempty := by
  by_contra none
  have only := one_component s m {x} (singleton_nonempty _) (singleton_subset_iff.mpr a)
    (fun _ h _ e u => (none ⟨_,mem_inter.mpr ⟨mem_singleton.mp h ▸ u,e⟩⟩).elim)
  exact ne (mem_singleton.mp (only (origin_burn s m)))

theorem at_most_one (s : Strategy) (m t : ℕ) (U : Finset V) :
    (overlaps U (burn s m) t).card ≤ (tips (burn s m) t).card := by
  let X := overlaps U (burn s m) t
  have inc : X.image Prod.fst ⊆ tips (burn s m) t := image_subset_iff.mpr fun _ h => (sole h).1
  have inj : Set.InjOn (@Prod.fst V Axis) ↑X := by
    rintro ⟨x,d⟩ a ⟨y,i⟩ b eq
    change x = y at eq
    subst y
    have late : x ∈ tail (burn s m) t := (mem_sdiff.mp (sole a).1).1
    have ne : origin ≠ x := fun eq => (mem_sdiff.mp late).2
      (eq ▸ balls (burn s m) (Nat.zero_le t) (mem_singleton_self _))
    obtain ⟨z,h⟩ := incident s m (mem_sdiff.mp late).1 ne
    have same : Late96.step x d = Late96.step x i :=
      (mem_singleton.mp ((sole a).2 h)).symm.trans (mem_singleton.mp ((sole b).2 h))
    rw [distinct_steps x same]
  have n := card_le_card inc
  rwa [card_image_of_injOn inj] at n

theorem visible (s : Strategy) (m t : ℕ) (reg : Region (ball (burn s m) t)) :
    let A := burn s m
    2*crossCount (rim (fill (ball A t)) ∩ rim A) (tail A (t+1)) ≤
      3*(rim (ball A t)).card + (tips A (t+1)).card + 6 := by
  let A := burn s m
  have h := angles (filled_region reg) (no_pockets _) (tail_far A t) (rim A)
  have k := at_most_one s m (t+1) (fill (ball A t))
  unfold overlaps at k
  have sub : rim (fill (ball A t)) ⊆ rim (ball A t) := by rw [rim_exact]; exact sdiff_subset
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 3 (card_le_card sub)) k) _)

#print axioms visible
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Weight96.lean

```lean
import Overlap96

/-! A second weighting charges one unit per late neighbor and credits
two units per early contact. This permits a row-width saving. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

theorem weight :
    ∀ I J : Finset Axis, Disjoint I J → I.Nonempty → I ≠ univ →
      J.card + 4 + (hit I).card + (sweep I I).card ≤
        3 + 2*I.card + (sweep I J).card + (sweep J I).card := by decide

theorem loaded (tight : hollowFree U) (apart : Disjoint U B) (m : x ∈ rim U) :
    (rays x B).card + 4 + (hit (rays x U)).card + (sweep (rays x U) (rays x U)).card ≤
      3 + 2*(rays x U).card + (sweep (rays x U) (rays x B)).card + (sweep (rays x B) (rays x U)).card := by
  apply weight
  · exact disjoint_left.mpr fun _ a b => disjoint_left.mp apart (mem_filter.mp a).2 (mem_filter.mp b).2
  · obtain ⟨_,v,e,adj⟩ := mem_rim.mp m
    have old := reverse_nbr adj
    rw [listed] at old
    obtain ⟨d,_,rfl⟩ := mem_image.mp old
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  intro eq
  apply tight x m
  rw [listed]
  intro y h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp (eq.symm.subset (mem_univ i))).2

theorem unit (tight : hollowFree U) (apart : Disjoint U B) (G : Finset V) (x : V) (m : x ∈ rim U) :
    (if x ∈ G then (nbrs x ∩ B).card else 0) + (if x ∈ G then 4 else 0) +
      (hit (rays x U)).card + (sweep (rays x U) (rays x U)).card ≤
    3 + 2*(if x ∈ G then (nbrs x ∩ U).card else 0) +
      (if x ∈ G then (sweep (rays x U) (rays x B)).card else 0) +
      (if x ∈ G then (sweep (rays x B) (rays x U)).card else 0) := by
  by_cases active : x ∈ G
  · simp only [if_pos active,←ray_count]
    exact loaded tight apart m
  have quiet := at_rim tight (disjoint_empty_right U) m
  simp [rays,sweep] at quiet
  simpa [active,rays,sweep] using quiet

theorem load (tight : hollowFree U) (apart : Disjoint U B) (G : Finset V) :
    crossCount (rim U ∩ G) B + 4*(rim U ∩ G).card + (east U).card + (through U).card ≤
      3*(rim U).card + 2*crossCount (rim U ∩ G) U +
         (focus G (bill U U B)).card + (focus G (bill U B U)).card := by
  have total := sum_le_sum (s:=rim U) (unit tight apart G)
  have eq : (rim U).filter (fun x => x ∈ G) = rim U ∩ G := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,eq,←east_at,
    ←bill_count,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,eq,
    sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm (rim U ∩ G).card,sum_const,nsmul_eq_mul,Nat.cast_id,
    mul_comm (rim U).card,←focused_count,←focused_count] at total
  rw [through_eq]
  exact total

theorem weighted (reg : Region U) (tight : hollowFree U) (far : Far U B) (G : Finset V) :
    crossCount (rim U ∩ G) B + 4*(rim U ∩ G).card ≤ 3*(rim U).card + 2*crossCount (rim U ∩ G) U + (twins U B G).card + 6 := by
  have h := space (X:=westward U B G ∪ eastward U B G) reg
    (fun _ m => (together m).2) (by
      intro p a
      have b := (together a).1
      exact ⟨fun e => disjoint_left.mp far.1 e b,far.2 _ b _ (orbit_edge p),
        far.2 _ b _ (stepped _ _)⟩)
  have ct := card_union_add_card_inter (westward U B G) (eastward U B G)
  have bound := load tight far.1 G
  change crossCount (rim U ∩ G) B + 4*(rim U ∩ G).card ≤
    3*(rim U).card + 2*crossCount (rim U ∩ G) U + (westward U B G ∩ eastward U B G).card + 6
  unfold westward eastward at *
  rw [card_image_of_injective _ previous_inj,card_image_of_injective _ around_inj] at ct
  omega

#print axioms weighted
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Restore96.lean

```lean
import Weight96

/-! Restore the holes after the angle count. A filled hole has three
early neighbors and cannot have a late contact. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

variable {G : Finset V}

theorem unchanged (m : x ∈ rim (fill E)) : nbrs x ∩ fill E = nbrs x ∩ E := by
  rw [rim_exact] at m
  have out := (mem_rim.mp (mem_sdiff.mp m).1).1
  apply Subset.antisymm _ (inter_subset_inter Subset.rfl subset_union_left)
  intro y e
  obtain ⟨a,b⟩ := mem_inter.mp e
  exact mem_inter.mpr ⟨a,(mem_union.mp b).resolve_right
    (fun h => out ((mem_filter.mp h).2 (reverse_nbr a)))⟩

theorem fill_sub (E G : Finset V) : rim (fill E) ∩ G ⊆ rim E ∩ G := by
  rw [rim_exact]
  exact inter_subset_inter sdiff_subset Subset.rfl

theorem omitted (m : x ∈ (rim E ∩ G) \ (rim (fill E) ∩ G)) : nbrs x ⊆ E := by
  obtain ⟨yes,no⟩ := mem_sdiff.mp m
  rw [rim_exact] at no
  exact (mem_filter.mp (of_not_not (fun h => no
    (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp yes).1,h⟩,(mem_inter.mp yes).2⟩)) :
    x ∈ pocket E)).2

theorem restoring (E G : Finset V) :
    2*(rim E ∩ G).card + crossCount (rim (fill E) ∩ G) (fill E) ≤
      2*(rim (fill E) ∩ G).card + crossCount G E := by
  let D := rim E ∩ G
  let X := rim (fill E) ∩ G
  have inc : X ⊆ D := fill_sub _ _
  have h : crossCount X (fill E) = crossCount X E := by
    exact sum_congr rfl fun _ m => congrArg card (unchanged (mem_inter.mp m).1)
  have size : crossCount (D \ X) E = (D \ X).card*3 := by
    apply sum_const_nat
    intro x m
    rw [inter_eq_left.mpr (omitted m),three]
  have comp : crossCount X E + crossCount (D \ X) E = crossCount D E := by
    rw [←cross_union (disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)),union_sdiff_of_subset inc]
  have le := cross_mono (show D ⊆ G from inter_subset_right) E
  have ct := card_sdiff_add_card_eq_card inc
  change 2*D.card + crossCount X (fill E) ≤ 2*X.card + crossCount G E
  omega

theorem tail_price (apart : Disjoint E B) (G : Finset V) :
    crossCount G B + 3*(rim E ∩ G).card ≤
      3*G.card + crossCount (rim (fill E) ∩ G) B := by
  let D := rim E ∩ G
  let X := rim (fill E) ∩ G
  have inc : X ⊆ D := fill_sub _ _
  have j : D ⊆ G := inter_subset_right
  have zero : crossCount (D \ X) B = 0 := by
    apply sum_eq_zero
    intro x m
    have h : Disjoint (nbrs x) B := Disjoint.mono_left (omitted m) apart
    rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
  have comp : crossCount X B + crossCount (D \ X) B = crossCount D B := by
    rw [←cross_union (disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)),union_sdiff_of_subset inc]
  have all : crossCount D B + crossCount (G \ D) B = crossCount G B := by
    rw [←cross_union (disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)),union_sdiff_of_subset j]
  have upper := cross_bound (G \ D) B
  have ct := card_sdiff_add_card_eq_card j
  change crossCount G B + 3*D.card ≤ 3*G.card + crossCount X B
  omega

#print axioms restoring
#print axioms tail_price
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Seams96.lean

```lean
import Restore96

/-! At a cut let d be the number of guards already reached from the
early side. Count late contacts against d, with both weightings. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

theorem ledger (reg : Region (ball (burn s m) t)) :
    let A := burn s m
    let E := ball A t
    let L := tail A (t+1)
    let G := rim A
    2*crossCount G L + 6*(rim E ∩ G).card ≤
      6*G.card + 3*(rim E).card + (tips A (t+1)).card + 6 ∧
    crossCount G L + 7*(rim E ∩ G).card ≤
      3*G.card + 3*(rim E).card + 2*crossCount G E + (tips A (t+1)).card + 6 := by
  let A := burn s m
  let E := ball A t
  let L := tail A (t+1)
  let G := rim A
  have a := visible s m t reg
  dsimp only at a
  have b := weighted (filled_region reg) (no_pockets E) (tail_far A t) G
  have c := at_most_one s m (t+1) (fill E)
  unfold overlaps at c
  have d := restoring E G
  have e : Disjoint E L := Disjoint.mono_left subset_union_left (tail_far A t).1
  have f := tail_price e G
  have g : (rim (fill E)).card ≤ (rim E).card := by
    rw [rim_exact]
    exact card_le_card sdiff_subset
  unfold G L E A at *
  dsimp only
  omega

theorem early_bill (o : origin ∈ A) (t : ℕ) :
    (rim (ball A t)).card ≤ (rim (ball A t) ∩ rim A).card + (layer A t).card := by
  have inc : rim (ball A t) ⊆ (rim (ball A t) ∩ rim A) ∪ layer A t := by
    intro x m
    obtain ⟨outside,y,h,a⟩ := mem_rim.mp m
    by_cases inside : x ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨reach_next h a inside,outside⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨m,mem_rim.mpr ⟨inside,_,inner o _ h,a⟩⟩)
  exact (card_le_card inc).trans (card_union_le _ _)

theorem late_bill (A : Finset V) (n : ℕ) :
    crossCount (rim A) (body A n) + 2*(tips A n).card ≤ crossCount (rim A) (tail A n) := by
  have lo := sum_le_sum (s:=tips A n) (fun x e => (tip_degree (v:=x) e).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at lo
  change 2*(tips A n).card ≤ crossCount (tips A n) (rim A) at lo
  rw [cross_swap _ (tail A n),←union_sdiff_of_subset (body_tail A n),cross_union
    (disjoint_left.mpr (fun _ h b => (mem_sdiff.mp b).2 h)),cross_swap (body A n)]
  exact Nat.add_le_add_left lo _

theorem no_overlap (o : origin ∈ A) (t : ℕ) :
    crossCount (rim A) (tail A (t+1)) + crossCount (rim A) (ball A t) ≤ (labels A).card := by
  have dis : Disjoint (tail A (t+1)) (ball A t) :=
    disjoint_left.mpr (fun _ e m => (mem_sdiff.mp e).2 (balls _ (Nat.le_succ _) m))
  have sub : tail A (t+1) ∪ ball A t ⊆ A := union_subset sdiff_subset (inner o _)
  rw [label_edges,cross_swap _ (tail A (t+1)),cross_swap _ (ball A t),
    ←cross_union dis,cross_swap (rim A)]
  exact cross_mono sub _

#print axioms ledger
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Area96.lean

```lean
import TrimPath96
import Gate39
import Result1319

/-! Both ends of the window carry area. Before the first cut, no
win is possible near that date, hence two new cells per turn. After
the last cut, the remaining distance to a fresh target costs at
least one new cell per turn. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Shift96
open Finset Deadlines Late96 Align
variable {s : Strategy} {m K J T i : ℕ} {A : Finset V} {x : V}

theorem growth_two (s : Strategy) (no : ¬Barrier.Wins (i+5)) :
    (burn s i).card + 2 ≤ (burn s (i+1)).card := by
  have lower := Barrier.toll no s
  have upper := (Barrier.outer_zone s i).1.2 _ (show Barrier.Allowed
    (burn s i) (Barrier.exposed s i) (burn s i) from ⟨Subset.rfl,Barrier.known s i⟩)
  have bound : i+3 ≤ (rim (burn s i)).card := lower.trans upper
  have inc : rim (burn s i) ⊆ (burn s (i+1) \ burn s i) ∪ walls s (i+1) := by
    intro v e
    obtain ⟨off,y,h,a⟩ := mem_rim.mp e
    rcases spread h a with fresh|wall
    · exact mem_union_left _ (mem_sdiff.mpr ⟨fresh,off⟩)
    exact mem_union_right _ wall
  have total := (card_le_card inc).trans (card_union_le _ _)
  have w := walls_card s (i+1)
  have c := card_sdiff_add_card_eq_card (burn_mono s (show i ≤ i+1 by omega))
  omega

theorem first_area {d S : ℕ} (s : Strategy) (count : S ≤ (burn s d).card) (no : ¬Barrier.Wins (J-1)) (n : ℕ)
    (low : d ≤ n) (high : n ≤ J-5) :
    S + 2*n ≤ (burn s n).card + 2*d := by
  induction n,low using Nat.le_induction with
  | base =>
    omega
  | succ k hk ih =>
    have prev := ih (by omega)
    have none : ¬Barrier.Wins (k+5) := fun z => no (Barrier.wins_mono z (by omega))
    have := growth_two s none
    omega

theorem remaining (first : Arrival A T x) (le : i ≤ T) :
    (ball A i).card + T ≤ (ball A T).card + i := by
  induction T generalizing x with
  | zero => rw [Nat.eq_zero_of_le_zero le]
  | succ j ih =>
    rcases le.eq_or_lt with eq|lt
    · rw [eq]
    obtain ⟨y,p,_⟩ := previous first
    have was := ih p (by omega)
    have inc : (ball A j).card < (ball A (j+1)).card := by
      apply card_lt_card
      exact ⟨balls A (Nat.le_succ _),fun h => first.2 j (by omega) (h first.1)⟩
    omega

theorem width_cmp (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K)
    (first : Arrival (burn s m) T x) : T + widths (burn s m) + 11 ≤ 3*K := by
  have big := (guards1319 stop).trans cap
  have width : widths (burn s m) ≤ K := (perimeter (burn s m)).trans cap
  by_cases early : T ≤ K
  · omega
  have le : T ≤ m := by
    by_contra! gt
    exact first.2 m gt ((inside_game s (le_refl m)).symm.subset (inner (origin_burn s m) _ first.1))
  have entry : Extra80.Fresh s T x := by
    refine ⟨(inside_game s le).subset first.1,?_⟩
    intro i hi q
    exact first.2 i hi ((inside_game s (hi.le.trans le)).symm.subset q)
  have f := Extra80.spend (Extra80.path82 (by omega) le entry)
  have b := cost80 (burn s m)
  have c := extent_final80 (c:=1317) stop (wide1319 s)
  have d := six80 s m (by omega)
  omega

#print axioms first_area
#print axioms width_cmp
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Shift96
```

## Cut96.lean

```lean
import Seams96
import Area96

/-! The moving cut gives two complementary inequalities. The first is
most effective for narrow winning regions, the second retains width. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

open Align Shift96
variable {K T : ℕ}

theorem cuts (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K)
    (no : ¬Barrier.Wins (t+5)) (first : Arrival (burn s m) T x) :
    let A := burn s m
    2*T + t + 1 ≤ 6*K + 6*(layer A t).card + 2*(layer A (t+1)).card ∧
    3*T + t + 2*widths A + 15 ≤ 9*K + 7*(layer A t).card + 3*(layer A (t+1)).card := by
  dsimp only
  have gt : t+5 < K := lt_of_not_ge (fun le => no ⟨s,m,stop,cap.trans le⟩)
  have k := (guards1319 stop).trans cap
  have w : widths (burn s m) ≤ K := (perimeter _).trans cap
  by_cases before : T ≤ t+3
  · omega
  have tm : t ≤ m := by
    by_contra! lt
    have le := (card_le_card (rim_walls stop)).trans (walls_card s m)
    exact no ⟨s,m,stop,le.trans (by omega)⟩
  have low := Barrier.toll no s
  have upper := (Barrier.outer_zone s t).1.2 _ (show Barrier.Allowed
    (burn s t) (Barrier.exposed s t) (burn s t) from ⟨Subset.rfl,Barrier.known s t⟩)
  have q : t+3 ≤ (rim (ball (burn s m) t)).card := by
    rw [inside_game s tm]
    exact low.trans upper
  have reg : Region (ball (burn s m) t) := by rw [inside_game s tm];exact game_region s t
  have o := origin_burn s m
  have a := ledger reg
  dsimp only at a
  have b := early_bill o t
  have c := late_bill (burn s m) (t+1)
  have d := no_overlap o t
  have e := cost80 (burn s m)
  have f := extent_final80 (c:=1317) stop (wide1319 s)
  have g := six80 s m (by omega)
  have h := trim_upper o (by omega : t+1+3 ≤ T) first
  omega

#print axioms cuts
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Window96.lean

```lean
import Cut96

/-! Sum over the window ending five days before the guard lower bound. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {A B E U : Finset V} {x y z : V} {X : Finset Late96.Arm} {p q : Late96.Arm} {s : Strategy} {m t : ℕ}

open Align Shift96
variable {K J T : ℕ}

theorem total_width (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K)
    (no : ¬Barrier.Wins (J-1)) (first : Arrival (burn s m) T x)
    (n r : ℕ) (limit : n+r ≤ J-5) :
    let A := burn s m
    r*(6*T+2*n+r+4*widths A+29) + 14*(ball A n).card + 6*(ball A (n+1)).card ≤
      18*r*K + 14*(ball A (n+r)).card + 6*(ball A (n+r+1)).card := by
  dsimp only
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega)
    have miss : ¬Barrier.Wins (n+r+5) := fun w => no (Barrier.wins_mono w (by omega))
    have one := (cuts stop cap miss first).2
    have a := card_sdiff_add_card_eq_card (balls (burn s m) (Nat.le_succ (n+r)))
    have b := card_sdiff_add_card_eq_card (balls (burn s m) (Nat.le_succ (n+r+1)))
    unfold layer at one
    rw [show n+r.succ = n+r+1 by omega]
    nlinarith only [prev,one,a,b]

theorem window (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K)
    (no : ¬Barrier.Wins (J-1)) (first : Arrival (burn s m) T x)
    (n r : ℕ) (eq : n+r+5 = J) (late : J ≤ T) :
    let A := burn s m
    3*r*(6*T+2*n+r+4*widths A+29) +
      60*((ball A n).card + (paidInside A).card + (T-J)) ≤
      54*r*K + 10*(widths A)^2 := by
  dsimp only
  have avg := total_width stop cap no first n r (by omega)
  dsimp only at avg
  have area := filled_area s m
  have a := remaining first (by omega : n+r ≤ T)
  have b := remaining first (by omega : n+r+1 ≤ T)
  have c := card_le_card (balls (burn s m) (Nat.le_add_right n 1))
  have u := card_le_card (inner (origin_burn s m) T)
  have diff : T - J + J = T := Nat.sub_add_cancel late
  nlinarith only [avg,area,a,b,c,u,diff,eq]

#print axioms window
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Saving96.lean

```lean
import Window96

/-! Use a window of length 2W−b−9. Its two end costs produce a strictly
positive completed square under the contrary inequality. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
open Finset Deadlines Late96
variable {s : Strategy} {m t : ℕ}

open Align Shift96
variable {B S b K J T : ℕ} {x : V}

/-- Width and area inputs at the reference day B-1. These can be
upgraded without changing the geometric argument. -/
structure Inputs (B S b : ℕ) : Prop where
  large : 16 ≤ B
  width : ∀ p, B ≤ widths (burn p (B-1))
  sites : ∀ p, S ≤ (burn p (B-1)).card
  fit : b+9 ≤ 2*B
  value : 10*b^2 + 37943 + 80*B < 1290*b + 40*S

theorem current : Inputs 1319 165626 872 := by
  refine ⟨by decide,wide1319,?_,by decide,by decide⟩
  intro p
  have := sites165626 p
  change 165626 ≤ (burn p 1318).card
  omega

theorem extent (inputs : Inputs B S b) (stop : Contained (play s m)) :
    B ≤ widths (burn s m) := by
  have a (d : Axis) : width (burn s (B-1)) d ≤ width (burn s m) d :=
    card_le_card (image_mono (coord d) (Deadlines.upper stop _))
  exact (inputs.width s).trans (Nat.add_le_add (Nat.add_le_add (a 0) (a 1)) (a 2))

theorem penalty {W r : ℕ} (inputs : Inputs B S b) (eq : r+b+9 = 2*W) :
    10*W^2 + 3*r*(2*b+r) + 60*(2*B+3*b) <
      3*r*(4*W+21) + 60*(S+163+10*W) := by
  have value := inputs.value
  zify at eq value ⊢
  rw [show (r : ℤ) = 2*W - b - 9 by omega]
  nlinarith only [value,sq_nonneg ((2:ℤ)*W+363-6*b)]

theorem arithmetic {W n r N P : ℕ}
    (inputs : Inputs B S b) (eq : r+b+9 = 2*W) (sum : n+r+5 = J)
    (excess : 9*K < 3*T + J + b)
    (enough : S + 163 + 10*W ≤ N + P + (T-J) + (2*B+3*b))
    (avg : 3*r*(6*T+2*n+r+4*W+29) + 60*(N+P+(T-J)) ≤ 54*r*K + 10*W^2) :
    False := by
  have pen := penalty inputs eq
  have slope : 18*K+4*W+21 ≤ 6*T+2*n+r+4*W+29+(2*b+r) := by omega
  have scaled := Nat.mul_le_mul_left (3*r) slope
  nlinarith only [pen,scaled,enough,avg]

theorem saving (inputs : Inputs B S b) (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K)
    (no : ¬Barrier.Wins (J-1)) (first : Arrival (burn s m) T x) :
    3*T + J + b ≤ 9*K := by
  by_contra! high
  let W := widths (burn s m)
  have w : B ≤ W := extent inputs stop
  have ok := inputs.fit
  have enough := inputs.large
  have small : W ≤ K := (perimeter _).trans cap
  have big := (guards1319 stop).trans cap
  have time := (card_le_card (rim_walls stop)).trans (walls_card s m)
  have bound : J ≤ K := by
    by_contra! low
    exact no ⟨s,m,stop,cap.trans (by omega)⟩
  have affordable : J ≤ m := by
    by_contra! low
    exact no ⟨s,m,stop,time.trans (by omega)⟩
  have late : J ≤ T := by omega
  have wide : T + W + 11 ≤ 3*K := width_cmp stop cap first
  have useful : T+5+W ≤ 2*K+(paidInside (burn s m)).card := by
    have le : T ≤ m := by
      by_contra! gt
      exact first.2 m gt ((inside_game s (le_refl m)).symm.subset
        (inner (origin_burn s m) _ first.1))
    have entry : Extra80.Fresh s T x := by
      refine ⟨(inside_game s le).subset first.1,?_⟩
      intro i hi q
      exact first.2 i hi ((inside_game s (hi.le.trans le)).symm.subset q)
    have f := Extra80.spend (Extra80.path82 (by omega) le entry)
    have b := insideCost80 (burn s m)
    unfold W
    omega
  let r := 2*W-(b+9)
  let n := J-5-r
  have eq : r+b+9 = 2*W := by unfold r;omega
  have sum : n+r+5 = J := by unfold n;omega
  have early : B-1 ≤ n := by omega
  have a := first_area s (inputs.sites s) no n early (by omega)
  rw [←inside_game s (by omega : n ≤ m)] at a
  exact arithmetic inputs eq sum high (by omega) (window stop cap no first n r sum late)

theorem best_time (inputs : Inputs B S b) (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K)
    (no : ¬Barrier.Wins (K-1)) (first : Arrival (burn s m) T x) :
    3*T + b ≤ 8*K := by
  have := saving inputs stop cap no first
  omega

#print axioms penalty
#print axioms saving
#print axioms best_time
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom.Euler96
```

## Horizon96.lean

```lean
import Saving96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Euler96 Late96 Align
variable {s : Strategy} {m B S b K J t : ℕ}

/-- A same-budget search horizon, using the smallest achievable
budget for the improved branch. -/
def horizon96 (B b K : ℕ) := min (3*K-(B+11)) ((8*K-b)/3)

theorem enough96 (inputs : Inputs B S b) (lower : B ≤ K) : K ≤ horizon96 B b K := by
  have := inputs.large
  have := inputs.fit
  unfold horizon96
  omega

theorem guards96 (inputs : Inputs B S b) (stop : Contained (play s m)) :
    B ≤ (rim (burn s m)).card := (Euler96.extent inputs stop).trans (perimeter _)

/-- Any established lower budget J works. This bound concerns the
same winning strategy, even when its budget K is not minimal. -/
theorem by_date96 (inputs : Inputs B S b) (stop : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (no : ¬Barrier.Wins (J-1))
    (date : min (3*K-(B+11)) ((9*K-(J+b))/3) ≤ t) :
    burn s t = burn s m ∧ Contained (play s (t+1)) := by
  classical
  have filled : burn s m ⊆ burn s t := by
    intro x mem
    have ex : ∃ i, x ∈ ball (burn s m) i := ⟨m,(inside_game s (le_refl m)).symm.subset mem⟩
    have first : Arrival (burn s m) (Nat.find ex) x :=
      ⟨Nat.find_spec ex,fun _ lt => Nat.find_min ex lt⟩
    have new := Euler96.saving inputs stop cap no first
    have old := Shift96.width_cmp stop cap first
    have wide := Euler96.extent inputs stop
    have bound : Nat.find ex ≤ t := by omega
    have le := Nat.find_min' ex (show x ∈ ball (burn s m) m from
      (inside_game s (le_refl m)).symm.subset mem)
    generalize Nat.find ex = i at first bound le
    have entry : x ∈ burn s i := (inside_game s le).subset first.1
    exact burn_mono s bound entry
  have done := Subset.antisymm (Deadlines.upper stop _) filled
  have steady : burn s t = burn s (t+1) :=
    Subset.antisymm (burn_mono _ (Nat.le_succ _)) ((Deadlines.upper stop _).trans filled)
  exact ⟨done,Bridge.equality steady⟩

theorem minimum96 (inputs : Inputs B S b) (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K)
    (no : ¬Barrier.Wins (K-1)) :
    burn s (horizon96 B b K) = burn s m ∧ Contained (play s (horizon96 B b K+1)) :=
  by_date96 inputs stop cap no (by unfold horizon96;omega)

theorem minimum_region96 (inputs : Inputs B S b) (A : Finset V) (cap : (rim A).card ≤ K)
    (enough : B ≤ K) (no : ¬Barrier.Wins (K-1)) :
    check A = true ↔ ∃ p : Strategy, burn p (horizon96 B b K) = A := by
  rw [exact_set]
  constructor
  · rintro ⟨p,m,stop,rfl⟩
    exact ⟨p,(minimum96 inputs stop cap no).1⟩
  rintro ⟨p,rfl⟩
  have upper : K ≤ horizon96 B b K := enough96 inputs enough
  obtain ⟨q,same,done⟩ := Screening.finish80 (cap.trans upper)
  exact ⟨q,_,done,same⟩

/-- For any budget which admits a win, some play at the smallest
budget reaches its final region by the indicated date. -/
theorem early96 (inputs : Inputs B S b) (win : Barrier.Wins K) :
    ∃ p : Strategy, ∃ n, Contained (play p n) ∧
      (rim (burn p n)).card ≤ K ∧ burn p (horizon96 B b K) = burn p n := by
  classical
  have ex : ∃ j, Barrier.Wins j := ⟨K,win⟩
  obtain ⟨p,n,stop,size⟩ := Nat.find_spec ex
  have lower := (guards96 inputs stop).trans size
  have := inputs.large
  have no : ¬Barrier.Wins (Nat.find ex - 1) := Nat.find_min ex (by omega)
  have eq := (minimum96 inputs stop size no).1
  have le : Nat.find ex ≤ K := Nat.find_min' ex win
  have lt : horizon96 B b (Nat.find ex) ≤ horizon96 B b K := by unfold horizon96;omega
  exact ⟨p,n,stop,size.trans le,Subset.antisymm (Deadlines.upper stop _)
    (eq.symm.subset.trans (burn_mono p lt))⟩

/-- Reordering the guard placements can achieve a full boundary at
the same date, keeping both the representative region and its cost. -/
theorem full96 (inputs : Inputs B S b) (K : ℕ) :
    Barrier.Wins K ↔ ∃ p : Strategy, Contained (play p (horizon96 B b K)) ∧
      (rim (burn p (horizon96 B b K))).card ≤ K := by
  constructor
  · intro win
    obtain ⟨p,n,stop,size,eq⟩ := early96 inputs win
    have lower := (guards96 inputs stop).trans size
    have enough : K ≤ horizon96 B b K := enough96 inputs lower
    have bill : (rim (burn p (horizon96 B b K))).card ≤ K := by rwa [eq]
    obtain ⟨q,keep,done⟩ := Screening.finish80 (bill.trans enough)
    exact ⟨q,done,by rwa [keep]⟩
  rintro ⟨p,stop,size⟩
  exact ⟨p,_,stop,size⟩

/-- Inspect the rim alone after the finite prefix. Unlike the region
test, the right side need not specify which winning region is reached. -/
theorem search96 (inputs : Inputs B S b) (K : ℕ) :
    Barrier.Wins K ↔ B ≤ K ∧
      ∃ p : Strategy, (rim (burn p (horizon96 B b K))).card ≤ K := by
  rw [full96 inputs]
  constructor
  · rintro ⟨p,stop,size⟩
    exact ⟨(guards96 inputs stop).trans size,p,size⟩
  rintro ⟨lower,p,bill⟩
  have enough : K ≤ horizon96 B b K := enough96 inputs lower
  obtain ⟨q,keep,done⟩ := Screening.finish80 (bill.trans enough)
  exact ⟨q,done,by rw [keep]; exact bill⟩

theorem search1319e (K : ℕ) :
    Barrier.Wins K ↔ 1319 ≤ K ∧ ∃ p : Strategy,
      (rim (burn p (min (3*K-1330) ((8*K-872)/3)))).card ≤ K :=
  search96 Euler96.current K

#print axioms by_date96
#print axioms minimum96
#print axioms minimum_region96
#print axioms early96
#print axioms full96
#print axioms search96
#print axioms search1319e
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Budget1433.lean

```lean
import Result1433
import Horizon96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Euler96 Align
variable {s : Strategy} {m K J : ℕ}

theorem price1433 : Inputs 1433 187975 925 := by
  refine ⟨by decide,wide1433,?_,by decide,by decide⟩
  intro p
  have := sites187975 p
  change 187975 ≤ (burn p 1432).card
  omega

def limit1433 (K : ℕ) := min (3*K-1444) ((8*K-925)/3)

theorem search1433 (K : ℕ) :
    Barrier.Wins K ↔ 1433 ≤ K ∧ ∃ p : Strategy,
      (rim (burn p (limit1433 K))).card ≤ K :=
  search96 price1433 K

theorem full1433 (K : ℕ) :
    Barrier.Wins K ↔ ∃ p : Strategy, Contained (play p (limit1433 K)) ∧
      (rim (burn p (limit1433 K))).card ≤ K :=
  full96 price1433 K

theorem uniform1433 (stop : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (no : ¬Barrier.Wins (J-1)) :
    let t := min (3*K-1444) ((9*K-(J+925))/3)
    burn s t = burn s m ∧ Contained (play s (t+1)) :=
  by_date96 price1433 stop cap no le_rfl

theorem minimum1433 (stop : Contained (play s m))
    (cap : (rim (burn s m)).card ≤ K) (no : ¬Barrier.Wins (K-1)) :
    burn s (limit1433 K) = burn s m ∧ Contained (play s (limit1433 K+1)) :=
  minimum96 price1433 stop cap no

#print axioms price1433
#print axioms search1433
#print axioms full1433
#print axioms uniform1433
#print axioms minimum1433
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

</details>
