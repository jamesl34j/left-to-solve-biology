# A forced change of direction before the first width threshold

A partial result by jamesl34j using Codex, GPT-6, on [one firefighter on the hexagonal grid](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). **The general containment question is open.** We prove a new necessary condition for a finite win. There is a time at which an axis width first reaches twice the surplus above three advances per turn. On the way there the strategy must interrupt one of two specified directions. The interruption is compulsory even if the fire can make four, five or six advances on intervening turns.

The earlier [23957](https://github.com/jamesl34j/left-to-solve-biology/blob/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md) and [23966](https://github.com/jamesl34j/left-to-solve-biology/blob/c9785ce8e4555f058455a608793bb24e6c8f71da/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-28.md) contain the prerequisite modules, including the normal forms and deadline checks by [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), the contributions of thatoneguy006 and PythonProgrammer77 and the previous switching and screening estimates. The earlier sources remain unchanged. We also use the [first slowdown argument, 23991](https://github.com/jamesl34j/left-to-solve-biology/blob/cc5135aeffcea6c9b830d8608338b95e1d37882f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-30.md).

## Statements and proof map

Write $H_i(n)$ for the height in direction $i$, $H$ for their sum, $W_i=H_i+H_{\bar i}$, $q(n)=H(n)-3n$ and $S(n)=H(n)-4n$. A move at $n$ is a height increase from date $n$ to $n+1$. A triple has three movers. A split is a triple including opposite directions. We number steps from zero.

1. `threshold106` shows that every contained play has a step $z$ with no split up to and including $z$, and an axis $i$ for which $2q-W_i$ drops from one to zero. Every margin was positive on dates 1 through $z$. The step $z$ is a triple.
2. Take the first triple $t\le z$. The prior fork construction gives a date $k<t$ with cyclic directions $A,B,G,D,E,C$ at which only $A,E$ are quiet. Here $d=C,a=A,e=E$ in `Gate94`. The first triple is $ABG$ or $ACE$. We have $S(t)\ge3$ and $z-t\ge 2t-W_i(t)+5+q(z)-q(t)$. In the original orientation **either $A$ or $G$ must miss a step in $(k,z]$** (`release113`).
3. Reorient $A,E$ if needed so the first wing to stop is $D=\bar A$ at $v$. In this orientation `turn116O` forces an $A$ or $G$ miss strictly after $v$ and by $z$. If $ABG$ occurs at $t$ and the two endpoints run from $t$ through $z$, there were at least two missed endpoint advances between $v+1$ and $t-1$ in total (`miss116O`).
4. When $E$ stays fixed through the first triple, the endpoint loss must come strictly after $t$. We locate a dense interval before the first such loss and a further drop of at least three in $S$ after it (`break113S`). Eliminating plays that pay for these interruptions remains a problem.

### Why a width threshold exists

Let $T$ be the first split. Relabel its movers as $A,B,D$ with $D=\bar A$, independently of the fork notation. Write $r,u$ for the starts of the final runs of $D,A$ respectively. We have $r<u$. Put $g=q(u)-q(r)$ and let $L$ include both the full credit above three and the unused guard allowance at $T$. The split accounts, with the height of $G$ retained, give
$$S(r)+2(B_r+D_r-G_r)+g+2L\le1,\qquad S(r)+g+1+2L\le0.$$
Now examine the first triple between $r$ and $u-1$, allowing also for no triple (`middle50`). Combining its projection estimate with the two bounds yields $2q(r)+2L\le W_A(r)$ or $2q(r)+2L+1\le W_C(r)$ (`peak106`). Before a split, each margin is nondecreasing on steps with at least four moves. At a triple exactly one member of each axis advances, so every margin drops by one. This gives the threshold and, by retaining the surplus growth on the intervening steps, the clock inequality in `clock107`.

## Before the first triple

### What happens when the wing returns

Let $r$ be the first return after the pause at $v$. The pause lasts an even number of turns by the parity rule for heights. The cost of the four original directions can now be computed without counting any points on the returning wing alone. Remove that wing at $v$, when its front is empty. Its ordinary mass still has the same value at $r$. Projecting the remaining faces shows that both $d$ and $\bar d$ still advance at $r$. If the other wing drops out, both $a$ and $e$ move. The return therefore has at least five movers (Rebound97S).

For clarity, name the wing which paused first $G=\bar a$ and the other wing $J=\bar e$, interchanging $a,e$ for this argument if necessary. Write $R(n)$ for total height minus $4n$. Consider the first subsequent date $w$ on which any of $d,\bar d,J$ pauses. A second projection shows that this happens strictly before $t$. Keep charging the earlier mass of $G$ at $v$ even if $G$ has stopped and returned repeatedly. The score bound implies that all advances of $G$ from $k$ to $w$ contribute to $R(w)$. This compensates for the missing mass in the two-face estimate. Thus $\bar d$ must continue and $G$ must be active. Exactly one of $d,J$ pauses. If $d$ pauses, $G$ has already advanced since $v$ by at least the earlier excess height. If $J$ pauses, both originally quiet directions have advanced (Transfer98S).

Charging the lost endpoint widths and using parity strengthens the first case to at least two advances after $v$. In the second case the price of the endpoint delays gives a lower bound growing with $w-k$. In particular, every first triple satisfies $R(t)\ge 3$ (Height101S).

### A direction that stays fixed

Return to the original orientation. If $e$ stays fixed through $t$, the two terminal endpoints $a,\bar d$ run continuously from $k+1$ onward. The first paused wing is necessarily $\bar a$ and $d$ pauses at $w$. In the adjacent pair $\bar e,\bar d$ exclude points also on $\bar a$. This improves the projection by one lattice position. The returned wing at $w$ has at least two front points plus the excess credit through $t$, and also pays for the earlier unused guard allowance and parity. A single-face credit argument requires time to stop both the isolated direction and the returned wing. In particular $w-v$ and $t-w$ are each at least four turns (Duration99S).

The fixed-side estimate for a restarted direction now has only two possibilities. Either the wing missed strictly more than $t-w$ steps before $w$, or the inequalities force exact equality on the earlier corner at $k$, zero spare allowance at $t$, and no excess credit before the wing's last restart (Lag99S and Rim100S).

The newer `oriented113Q` rules out the alternative in which the other wing stops at $w$. In either orientation it is the isolated direction $d$ that pauses. Indeed the competing case would force the sum in `deflate113Q` to be nonpositive despite $v-k>0$ and the lower bound on the score. The following strict inequality also excludes the saturated corner in the fixed-side argument.

## A strict corner bound at every earlier fork

Assume at least four movers on each turn before a fork at $k$. Use cyclic labels $A,B,G,D,E,C$ with $C=d$, $A=a$, $E=e$. A letter denotes its height. Then $D+2\le G+2M_E$ (`rim111Q`), and by symmetry $B+2\le G+2M_A$.

Indeed, otherwise parity forces $D=G+2M_E$. The $D$ front is a single point already on $G$. Put $\Delta=2k-A-D$, $S=\sum_i H_i-4k$, $L=\Delta+S-1$. First assume $\Delta>0$. We claim that $C$ moved for at least $L$ preceding steps, strictly more if $A\equiv k\bmod2$. Also $B,G$ moved for at least $L+2,L+1$ preceding steps respectively.

For each direction $X$, let $j$ follow its last pause before $k$, or use zero. Its mass gain $u_X=M_X(k)-M_X(j)$ satisfies $2u_X\le k-j+1-((k+\beta_X)\bmod2)$. Write $N=\sum_i M_i-k+2$. Deleting a paused direction at its pause preserves the front and adds its mass to credit. Apply credit monotonicity after deleting $C$, deleting $B$ from the set already missing $G$, or deleting $G$. Each starting set has initial credit at least three. Thus
$$N\le |F_B\cup F_G|+u_C,\qquad N\le |F_C|+1+M_G+u_B,\qquad N\le |F_C|+|F_B|+1+u_G.$$
The run bounds follow by the face estimates for $C,B$ and projection $2|F_B\cup F_G|\le A+D+3$, with $+2$ when $A\equiv k\bmod2$. Only the $B,G$ bounds require $\Delta>0$.

Set $m=k-L\ge2$. At positive dates $i\le k$, $L_i=B_i+C_i+G_i+E_i-2i-1\ge0$. From $m$ through $k-1$ it rises by one plus any growth on $E$. Thus $L_m=0$, $A_m=D_m=m$, $E$ stays fixed and $L_i=i-m$. At $m-1$ both $B,G$ moved, so $C$ paused. The saturated corner propagates backwards along the run of $G$ by the height rate on $D$ and monotonicity of $M_E$, giving a run of $D$ too. If $A$ first pauses at $i$ in this interval, the same fork has $A_i=i$. The strict $C$ bound requires more than $L_i=i-m$ preceding moves, contradicting that pause at $m-1$. Hence $A_k=D_k=k$, a contradiction.

For $\Delta=0$, $A=D=k$. On the new layer the $A$ height is at most $k-1$ by parity. This saves one in each of the doubled face bounds for $B,C$. Substituting these estimates above gives at least $L+1$ preceding steps for each of $B,C,G$ (`Full111Q`). The same growth of $L_i$ forces this suffix to start at zero since $L_i\ge0$ for positive $i$. Thus $B=C=G=k$ and $E=0$. The improved bound on $C$ allows no new site there, a contradiction.

By `exactRim100S` the small returning front requires both a saturated corner and positive lag. This gives `cargo108Q`. The modules are `Debit108Q`, `Corner108Q`, `Tariff108Q`, `Run108Q`, `Barrier108Q`, `Full111Q` and `Rim111Q`.

## The two time bounds

Here $F_d$ denotes the size of the new front in direction $d$, $M_d$ the corresponding mass, and in the local estimates $C(n)$ denotes full credit. The time alternative `Short97O` says there is insufficient time for a particular advancing path from the previous run to reach the neighbouring support. It is used separately on the isolated direction and on the returned wing.

### Why a moving wing can be charged

Write $C$ for full credit. For either ordering of the neighbours $a,e$ of $d$, `universal100O` proves $F_d(v)\le M_e(t)+C(t)$ or `Short97O` whenever $v\le t$. The argument allows all six directions to stop and resume.

Let $r$ start the current run and $R=M_d(r+1)$. Reserve the positive part of the number of predicted children minus $F_d$ and the branching allowance. Write $P$ for that cumulative charge. Every assignment retaining $d$ pays this amount separately from its unassigned sites (`coreStep100O`).

The new ingredient is a cutoff $Z\ge R$ on the integer $d$ coordinate. Delete $e$ from the assignment, then add back all sites exclusive to $e$ on rows at most $Z$. Each such site has a distinct forward child on the same row, outside the remaining assignments (`stay99O`). Subtract $P$ and the number of distinct higher rows carrying unassigned sites since $r$. The resulting account is nondecreasing (`bankMono100O`).

Count the distinct rows in $(R,Z]$ with a two-step advance as in `Edge94O`. Until the $e$ front passes $Z$ or reaches it off the $d$ front, the account grows at least as fast as $M_e$ (`noContact100O`). Thus the raw row count suffices if the mass already covers $Z$.

Otherwise use the first such contact at $u$ and recursively pay the prefix through $W=\max(R,M_e(u))<Z$. Each remaining row either carries an unassigned guard or contributes a terminal site exclusive to $e$. To see why time suffices, trace a burning path to the contact. It crossed every intervening row. From each crossing one can climb the row toward $e$ at unit speed. If the original endpoint is higher, start there instead (`bridge100O`). Above $W$ the wing $\bar a$ cannot pay, by its height. Increasing the cutoff from $W$ to $Z$ releases exactly these charges (`cascade100O`, `prefix100O`).

Finally apply the prefix bound through $\max(R,M_e(t))$. Beyond that cutoff the original deadline walk pays each additional advancing row directly. The two-step count and restart estimate finish the proof.

### Paying only the change of the neighbouring support

The prefix argument also works with cutoff $W=R+M_e(u)-M_e(r)$ at a contact date $u$. Choose a site maximizing $e$ at time $r$. The current $\bar a$ front is strictly beyond that site in direction $\bar a$. Comparing their coordinates using $h_e-h_{\bar a}=2\,\mathrm{value}_d$ bounds every $\bar a$ front label through step $u$ by $W$ (`offWing104O`). This substitution preserves the initial reserve $M_e(r)$ all the way through the induction. Thus `datum104O` gives
$$
F_d(v)\le F_d(r)+\mathrm{firstGain}(r,d)+C(t)-C(r)+M_e(t)-M_e(r)
$$
or the time alternative. No upper bound on the motion of the wings is required.

### A pause on the opposite end

Use $d$ for the isolated direction at the gate $k$, with neighbours $a,e$. Let $u=\mathrm{lastIdle}(k,d)$ and suppose the run persists through the first pause $v$ of $\bar a$. At each step $n$ in the run mark the $d$ front if it contains a site whose $a$ height reaches $H_a(u)+n+1-u$. Such a site would have advanced every time in the $a$ direction. There can be no mark at $v$ since $a$ missed at $k$.

When a mark disappears, a predicted child at the $a$ end is missing. The two-step argument for $e$ sometimes charges a missing child as well. If both charges occur at one step, they must refer to distinct children. Otherwise that child would dominate every surviving child in both coordinates. Its $d$ height is the same as theirs, so the coordinate identity forces equality, contradicting its absence. Thus the marker can be subtracted throughout the front estimate (`quiet107O` and `series110O`).

At a restart an uncharged corner birth on the $a$ side carries the mark. The corner bounds for the full assignment and the assignment omitting $e$ give
$$
F_d(u)+\mathrm{firstGain}(u,d)+2
\le C(u)+\mathrm{mark}(u)+\min(1,M_e(u)).
$$
Combining with the advancing-row estimate gives either the time alternative `Short97O` or
$$
 F_d(v)+1+\max(1,M_e(u))\le M_e(y)+C(y)
$$
for every horizon $y\ge v$ (`leader110O`).

### Why the time alternative is forced

Assume the transfer and the price inequality in `Relax111O`. No later motion of $e$ is restricted. If the time alternative fails, comparing the new upper bound with the two retained assignments and the wing loss gives `relaxedBracket111O`. The resulting age and height inequalities force $\beta_d=0$, $H_{\bar d}(k)=k-2$ and $H_{\bar a}(k)=k$. The last run of $\bar e$ must already have begun by $u$. Using width at $u$ then forces $H_e(u)=2$ and $M_e(u)=1$.

There is one last unit to recover. If $e$ moved at $u$, the even height and the sign of $d$ make the first branching allowance zero. If $e$ did not move, its corner contributes no birth. Either way the restart bound improves by one. This contradicts the wing loss with the forced heights, proving `relaxed111O`.

### From the two bounds to an interruption

In `wingShort112` we use the strict corner on the returning wing and a bound on its front at $w$ valid for any later horizon. Together the two time bounds restrict how long we may wait to reach the first thin margin. The proof of `limit112` treats the three possible axes of that margin separately.

Suppose $A,G$ both run on $(k,z]$. Then `noRun114Q` excludes the reversed transfer. The first triple must be $ABG$. As long as these endpoints keep moving, the only alternative triple before a split would be the alternating one. `turn110` bounds the angular slack plus the original excess in terms of the missed advances of these two endpoints. Since there are none, `stable110` keeps every triple in this interval identical from $t$ onwards.

A parity issue prevents using the same charge at every triple. `select110` chooses the last triple $y$ with sufficient charge. Subsequent triples with unfavourable parity require the opposite side $E$ to have moved just before them, up to the one-step boundary correction. Writing $P$ for the fork score and $\delta_j=H_E(j)-H_E(k)$, this gives
$$z-y+\delta_{y+1}\le q(z)-q(t)+P+3.$$
The two time bounds give
$$2S(t)+1+P+q(z)-q(t)-(z-y)\le\delta_{y+1}+\delta_w.$$
These are incompatible with `payE113` and $S(t)\ge3$. This proves `release113`. The following refinement starts the accounting at the first wing pause itself.

### Measuring the bill at the wing pause

Let $v$ be the first wing pause of $\bar a$, and let $w$ be the subsequent transfer. The first transfer test uses just
$$
H_a(v+1)+H_{\bar d}(v+1)+2M_e(y)+2(C(y)-3)\le 2v+1.
$$
It allows either orientation of the gate. Replace $H_a(k)$ in the centre estimates by $H_a(v+1)+k-v$. The two wing heights and the height of $\bar d$ at the gate all have the parity of $k$, so the two relevant inequalities round up. At the start $u$ of the current $d$ run, the last run of $\bar e$ must already have begun. Otherwise the mass paid for $\bar e$ covers its value at $u$, and the width at $u$ makes the retained-pair lower bound exceed the retained-singleton upper bound. This leaves the same rigid heights as in the marker argument. The parity contradiction forces the centre deadline. The returning wing's deadline follows from the same bill by the strict rim bound. This proves `both113O`.

### A later turn is necessary

Suppose that the first triple at $t$ has endpoints $a$ and $\bar d$ which continue through the threshold $z$. Assume for a contradiction that together they missed at most one advance from step $v+1$ up to $t-1$. Even if its tax is zero, there must be a later triple with positive tax. Otherwise the stretch estimate contradicts the threshold clock because the remaining advance of $e$ is bounded by the score at $t$ plus one, and that score exceeds any axis lag by at most one (`tariff115O`).

Choose the last such triple. Both deadlines apply. Retaining the exact lost height of $a$ at $v$ in the clock estimates cancels the same quantity in the terminal bill. In the $e$-axis case it suffices to pay for the movement of $e$ between $v$ and $w$. Over this interval $d,\bar d,\bar e$ run, $a$ misses at most twice counting step $v$, and $\bar a$ advances at least once. Consequently the advance of $e$ from $v$ to $w$ is at most the excess at $t$. The clock includes at least four steps from $w$ to $t$. Combining the resulting inequalities contradicts the lower bound of three on the excess at $t$. Thus the endpoints must miss at least two advances before $t$ (`miss116O`). Without fixing the endpoint pair in advance, at least one of $a,\bar d$ must pause in the interval from $v+1$ through $z$ (`turn116O`).

### The cost of leaving a pair of endpoints

Write the initial triple as $A,B,G$ with $B$ in the middle and $D,E,C$ opposite $A,B,G$, respectively. Use $X_A(t)=H(t)-W_A(t)-2t$ for the off-axis excess. At a date $y$ of this triple, all three directions $D,E,C$ are quiet. Carry the credit of the remaining three forward to a date $u>y$ at which $A$ misses, using `bankMiss102S`. All surviving front points then project onto the $A$ axis via `proj_card` for $B,G$. In height units, this gives
$$
 H_D(y)+H_E(y)+H_C(y)+2L(y,u)
 \le H_D(u+1)+2u-H_B(u)-H_G(u)+1.
$$
Here $L$ denotes `loss94`. If $G$ ran continuously, the growth of $D$ and missed advances of $B$ have to pay for $X_A(y)+2L(y,u)-1$. Both quantities are bounded by $u-y$, and $B$ advanced at $y$.

Take $u$ to be the first loss of an endpoint after the first triple at $t$, and $y$ the last earlier triple. By `stable110` this is the same triple. Also $X_A(y)\ge X_A(t)$, and from $y+1$ to $u-1$ there were at least four movers at each step. Thus
$$
 X_A(t)+2L(y,u)\le 2(u-y)\le 2(q(u)-q(y)+1).
$$
This holds for either lost endpoint (`End111S`). In particular, any smaller increase of surplus preserves both endpoints (`Keep112S`).

For the stationary side case `escape112` gives such a loss before or at the threshold date $z$. Using `select110` up to $y$ and applying `limit112` there gives $z-y\ge q(z)-q(y)+2(H(t)-4t)-2$. Subtracting the dense interval leaves
$$
 z-u \ge q(z)-q(u)+2(H(t)-4t)-3.
$$
Thus the play must still lose at least three units of rate-four excess **after** the first loss of an endpoint (`Break113S`).

## Checking the proof

Save the Python block below as `collect32.py` next to `jamesl34j-32.md`. The first command extracts 234 modules, including 137 new ones, from this note and 8 pinned source notes. It verifies their combined source checksum. The second command also compiles them in order with Lean 4.33.1. Put the matching Mathlib and its dependencies on `LEAN_PATH`. Use fresh output directories.

    python3 -I collect32.py jamesl34j-32.md extracted
    python3 -I collect32.py jamesl34j-32.md checked --build all

The build targets are `Break113S`, `Middle112S`, `Arc102`, `Turn116O`. To build just one target, replace `all` with its name. The new modules in dependency order are `Succession98S`, `Later98S`, `Switch98S`, `Case98S`, `Transfer98S`, `Fixed99S`, `Private99S`, `Cargo99S`, `Duration99S`, `Lag99S`, `Mark100S`, `Rim100S`, `Height101S`, `Barrier102S`, `Overlap103S`, `Tilt104S`, `Peak106`, `Carry102S`, `Flip102S`, `Tile102S`, `Alternate103S`, `Freeze103S`, `Threshold106`, `Reserve107`, `Short107`, `Charge107`, `Debit108Q`, `Corner108Q`, `Tariff108Q`, `Run108Q`, `Barrier108Q`, `Hold110`, `End111S`, `Keep112S`, `Tail108`, `Row98O`, `Shadow98O`, `Growth98O`, `Series98O`, `Datum98O`, `Base98O`, `Birth98O`, `Cap98O`, `Initial99O`, `Clip99O`, `Escrow99O`, `Core100O`, `Trigger100O`, `Early100O`, `Path100O`, `Climb100O`, `Grants100O`, `Cascade100O`, `Covered100O`, `Growth100O`, `Series100O`, `Universal100O`, `Path104O`, `Climb104O`, `Grants104O`, `Cascade104O`, `Covered104O`, `Growth104O`, `Series104O`, `Datum104O`, `Reserve101O`, `Datum101O`, `Sharp101O`, `Restricted105O`, `Pair105O`, `Pressure105O`, `Bracket105O`, `Age105O`, `Lag105O`, `State105O`, `Split105O`, `Quiet105O`, `Threshold105O`, `Ceiling105O`, `Price105O`, `Seed105O`, `Cost108`, `Rim108`, `Bracket108`, `Covered107O`, `Strip106O`, `Tall107O`, `Loss107O`, `Bonus107O`, `Growth110O`, `Series110O`, `Radius110O`, `Fresh110O`, `Initial110O`, `Growth107O`, `Series107O`, `Birth107O`, `Anchor106O`, `Datum107O`, `Guard110O`, `Relax111O`, `RelaxAge111O`, `RelaxRig111O`, `Guard111O`, `Relaxed111O`, `Full111Q`, `Rim111Q`, `Stretch110`, `Price110`, `Select110`, `Single112`, `Apart112`, `Price112`, `Limit112`, `Switch113Q`, `Oriented113Q`, `Base113`, `Unload114Q`, `NoSwap114Q`, `Escape112`, `Break113S`, `Middle112S`, `Arc102`, `Center112O`, `Brace112O`, `Finish112O`, `Rebound112O`, `Either113O`, `Both113O`, `Debit114O`, `Limit116O`, `Cost114O`, `Tariff115O`, `Cost116O`, `Pick116O`, `Miss116O`, `Turn116O`.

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
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/6ab1bf4344a6ed02cea091737e3f75afeb2db6e5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-6.md Delay - - - - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/4faa77a15227f71b03d5ee05c51f067a25124b19/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-8.md Joint39 Middle39 Rotation40 - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md Station50 - - - - - - - - - - - - - - - - - - - - - - -
https://raw.githubusercontent.com/retiredrats/left-to-solve-biology/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md - - Alternatives Area - - - Brick - - - Calendar Certificate - - - Deadlines - - - - Equivalence ExactSchedule - - - - Feasible - - - - - Horizon - - - Ledger Legalize - - - - - - Ordering - - - - - - Pressure - Queue - - - Schedules - - - - - Spacing Surplus Transfer TwoSides - - Window - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/2ef4ab5841e9cdde06040afe44566e0aa84bc23c/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-29.md Joint92 Exact92
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/cc5135aeffcea6c9b830d8608338b95e1d37882f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-30.md Cross93 Alternate93 First93 Arc93 Sharp93 Clock93 Imbalance93 Fork94 Carrier94 Prism94 Drop94 Flank94 Spine94 Lone94 Wins93O Gap93O Rear94O Delay94 Gate94 Keep95 Last95 Wing95 Axis94O Cross94O Back94O Lateral94O Corner95O Reach95O Short94 Solo95O Fund96O Child96O Birth96O Growth96O Pair96O Series96O Solo96O Price95 Account97O Shadow97O Growth97O Series97O Datum97O Restart97O Burden96 Width96 Skew96 Pin97 Reach97 Quiet95 Outside95 Accrue96 Corner96S Guard96S Turn96S Hold96S Trim96S Return96S Circuit97 Charge98 Cross98 Renew97S Rejoin97S Rush97S Swarm97S Rebound97S Lead98
local Succession98S Later98S Switch98S Case98S Transfer98S Fixed99S Private99S Cargo99S Duration99S Lag99S Mark100S Rim100S Height101S Barrier102S Overlap103S Tilt104S Peak106 Carry102S Flip102S Tile102S Alternate103S Freeze103S Threshold106 Reserve107 Short107 Charge107 Debit108Q Corner108Q Tariff108Q Run108Q Barrier108Q Hold110 End111S Keep112S Tail108 Row98O Shadow98O Growth98O Series98O Datum98O Base98O Birth98O Cap98O Initial99O Clip99O Escrow99O Core100O Trigger100O Early100O Path100O Climb100O Grants100O Cascade100O Covered100O Growth100O Series100O Universal100O Path104O Climb104O Grants104O Cascade104O Covered104O Growth104O Series104O Datum104O Reserve101O Datum101O Sharp101O Restricted105O Pair105O Pressure105O Bracket105O Age105O Lag105O State105O Split105O Quiet105O Threshold105O Ceiling105O Price105O Seed105O Cost108 Rim108 Bracket108 Covered107O Strip106O Tall107O Loss107O Bonus107O Growth110O Series110O Radius110O Fresh110O Initial110O Growth107O Series107O Birth107O Anchor106O Datum107O Guard110O Relax111O RelaxAge111O RelaxRig111O Guard111O Relaxed111O Full111Q Rim111Q Stretch110 Price110 Select110 Single112 Apart112 Price112 Limit112 Switch113Q Oriented113Q Base113 Unload114Q NoSwap114Q Escape112 Break113S Middle112S Arc102 Center112O Brace112O Finish112O Rebound112O Either113O Both113O Debit114O Limit116O Cost114O Tariff115O Cost116O Pick116O Miss116O Turn116O"""
roots = "Break113S Middle112S Arc102 Turn116O".split()
expected = "00c49e223522cdcb0fb62f385cfa56c865a6f37d6da3fde933789249ea82405e"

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

## Succession98S.lean

```lean
import Rebound97S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

/-- Remove a wing after one quiet step, keeping all its earlier mass. -/
theorem eraseBill98S (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (off : ¬active s v (opp a)) :
    M s w d + M s w (opp d) + M s v (opp a) + M s w (opp e) +
      M s u a + M s u e + 2 + loss94 s u w ≤
    (w:ℤ) + (front s w ((carrier94 a e).erase (opp a))).card := by
  have mem : opp a ∈ carrier94 a e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have cut : front s v ((carrier94 a e).erase (opp a)) = front s v (carrier94 a e) := by
    apply restricted (erase_subset _ _)
    intro i mi q
    exact mem_erase.mpr ⟨fun eq => off (eq ▸ q),mi⟩
  have carry := rearMono94O s ((carrier94 a e).erase (opp a)) vw.le
  change credit s v ((carrier94 a e).erase (opp a)) - (rearTotal94O s v:ℤ) ≤
    credit s w ((carrier94 a e).erase (opp a)) - (rearTotal94O s w:ℤ) at carry
  have rm (i : ℕ) : mass s i ((carrier94 a e).erase (opp a)) =
      mass s i (carrier94 a e) - M s i (opp a) := sum_erase_eq_sub mem
  have bill := carrierBill96 h uv
  unfold credit at carry
  rw [cut,rm,rm,massCarrier94 s v h.shape,massCarrier94 s w h.shape] at carry
  unfold loss94 spare94 at bill ⊢
  omega

theorem liftBill98S (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (off : ¬active s v (opp a)) :
    M s w d + M s w (opp d) + M s v (opp a) + M s w (opp e) +
      M s u a + M s u e + 2 + loss94 s u w ≤
    (w:ℤ) + (front s w {d}).card + (front s w {opp e,opp d}).card := by
  have bill := eraseBill98S h uv vw off
  have pos : ∀ i ∈ (carrier94 a e).erase (opp a), i=d ∨ i ∈ ({opp e,opp d} : Finset D) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sub : front s w ((carrier94 a e).erase (opp a)) ⊆
      front s w {d} ∪ front s w {opp e,opp d} := by
    intro p hp
    obtain ⟨m,i,y,z⟩ := mem_filter.mp hp
    rcases pos i y with rfl|q
    · exact mem_union_left _ (mem_filter.mpr ⟨m,_,mem_singleton_self _,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,i,q,z⟩)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  omega

set_option maxHeartbeats 2200000 in
theorem firstCost98S (h : Fork94 s u d a e) (uv : u < v) (vw : v < w)
    (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (off : ¬active s v (opp a)) :
    H s w d + H s w (opp d) + H s v (opp a) + H s w (opp e) +
      H s u a + H s u e + 2 + tick94 w a + tick94 v a + 2*loss94 s u w ≤
    2*(w:ℤ) + 2*((front s w {d}).card:ℤ) + 2*((front s w {opp e,opp d}).card:ℤ) := by
  have bill := liftBill98S h uv.le vw off
  have way := uv.le.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have p := move_parity h.middle
  have q := move_parity h.single
  have r := move_parity h.outerR
  have d₀ := massParity96 s w d (by omega)
  have c₀ := massParity96 s w (opp d) (by omega)
  have j₀ := massParity96 s w (opp e) (by omega)
  have vg := height_run (s:=s) (d:=opp a) uv.le (fun k l q => (run k l q).2.2.1)
  have p₁ := move_parity h.outerL
  have g₀ := massParity96 s v (opp a) (by omega)
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  unfold tick94
  obtain ⟨ba,be,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at a₀ ⊢
  rw [be] at e₀
  rw [bc] at c₀
  rw [bg] at g₀
  rw [bj] at j₀
  rcases alt with z₁|z₁ <;> rw [z₁] at a₀ e₀ d₀ c₀ j₀ g₀ ⊢ <;> omega

/-- Even after repeated pauses, each step taken by the first wing
remains reflected in the global excess. -/
theorem wingExcess98S (h : Fork94 s u d a e) (uw : u < w)
    (big : 4*(u:ℤ)+1 ≤ high s u) (three : threeHeld96 s u w d e)
    (slope : score94 s w d a e ≤ score94 s u d a e + 1) :
    H s w (opp a) - H s u (opp a) ≤ high s w - 4*(w:ℤ) := by
  have x := height_run (s:=s) (d:=d) uw.le (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp e) uw.le (fun k l q => (three k l q).2.2)
  rw [side_high s u h.shape] at big
  rw [side_high s w h.shape]
  unfold score94 at slope
  omega

#print axioms firstCost98S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Later98S.lean

```lean
import Succession98S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

set_option maxHeartbeats 2200000 in
theorem lone98S (h : Fork94 s u d a e) (uv : u < v) (vw : v < w)
    (run : held94 s u v d a e)
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (sane : 1 ≤ score94 s w d a e) (off : ¬active s w (opp d)) :
    active s w (opp e) := by
  by_contra quiet
  have bill := firstCost98S h uv vw run three miss
  have pay := positiveLoss96 s u w
  have cut : front s w {opp e,opp d} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨i,mi,q⟩ := nonzero p hp
    simp only [mem_insert,mem_singleton] at mi
    rcases mi with rfl|rfl
    · exact quiet q
    exact off q
  rw [cut,card_empty] at bill
  have cap := faceWidth94 s w h.shape
  have way := uv.le.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have x₁ := height_mono s (opp e) way
  have y₁ := height_mono s (opp a) uv.le
  have la := height_change s w a
  have le := height_change s w e
  have a₀ := h_lo s u d
  have e₀ := h_lo s u (opp d)
  rw [side_high s u h.shape] at big
  unfold score94 at sane
  unfold tick94 at bill
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern h.shape
  rw [ba] at bill
  rcases alt with z|z <;> rw [z] at bill cap sane <;> omega

set_option maxHeartbeats 2500000 in
/-- The isolated mover's opposite cannot be the first survivor to pause,
even after any number of stops and returns of the first wing. -/
theorem persist98S (h : Fork94 s u d a e) (uv : u < v) (vw : v < w)
    (run : held94 s u v d a e)
    (miss : ¬active s v (opp a))
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (three : threeHeld96 s u w d e)
    (low : 1 ≤ score94 s w d a e)
    (slope : score94 s w d a e ≤ score94 s u d a e + 1) : active s w (opp d) := by
  by_contra off
  have onJ := lone98S h uv vw run big three miss low off
  have bill := firstCost98S h uv vw run three miss
  have pay := positiveLoss96 s u w
  have highCost := wingExcess98S h (uv.trans vw) big three slope
  have cut : front s w {opp e} = front s w {opp e,opp d} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_self _ _))
    intro i m q
    simp only [mem_insert,mem_singleton] at m ⊢
    exact m.resolve_right (fun z => off (z ▸ q))
  rw [←cut] at bill
  have side : sides (opp e) a (opp d) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have y := height_run (s:=s) (d:=opp d) (uv.le.trans vw.le)
    (fun k l q => (three k l q).2.1)
  have p := move_parity h.single
  have cap := faceWidth94 s w h.shape
  have edge := (edgeWidth94 side onJ).2 off (by omega)
  have old := firstCorner96 h
  have late := height_run (s:=s) (d:=opp a) uv.le (fun k l q => (run k l q).2.2.1)
  have early := h.leftOff
  have ra := rate_from s a (show u+1 ≤ w+1 by omega)
  have la := height_change s w a
  have le := height_change s w e
  unfold active at off early
  unfold score94 at low
  rw [side_high s w h.shape] at highCost
  unfold tick94 at bill
  obtain ⟨ba,_,_,_,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at bill
  rw [bj] at edge
  rcases alt with z|z <;> rw [z] at bill cap edge low old <;> omega


#print axioms persist98S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch98S.lean

```lean
import Later98S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

/- The first wing cannot exchange places with the isolated direction
before it has recovered the missing width and paid for the earlier
height excess. -/
set_option maxHeartbeats 2000000 in
theorem switchD98S (h : Fork94 s u d a e)
    (uv : u < v) (vw : v < w) (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (off : ¬active s w d) :
    2*(u:ℤ) - span s u a + (high s u - 4*(u:ℤ)) + tick94 v a + tick94 w a +
      2*loss94 s u w + (H s u a + (w:ℤ)-u - H s (w+1) a) ≤
    H s w (opp a) - H s v (opp a) + 1 := by
  have bill := firstCost98S h uv vw run three miss
  rw [oneQuiet96 s w d off,card_empty] at bill
  have way := uv.le.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := straightPair97S s w side
  have rise := height_change s w (opp a)
  rw [side_high s u h.shape]
  unfold span
  omega

theorem switchJ98S (h : Fork94 s u d a e)
    (uv : u < v) (vw : v < w) (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (pair : active s w (opp d)) (quiet : ¬active s w (opp e)) :
    2*(span s u d - (u:ℤ)) + tick94 v a + tick94 w a + 2*loss94 s u w +
      (H s u a + (w:ℤ)-u - H s (w+1) a) + (H s u e + (w:ℤ)-u - H s (w+1) e) ≤
    H s w (opp a) - H s v (opp a) := by
  have bill := firstCost98S h uv vw run three miss
  have cut : front s w {opp d} = front s w {opp e,opp d} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
    intro i m q
    exact (mem_insert.mp m).resolve_left (fun z => quiet (z ▸ q))
  rw [←cut] at bill
  have side : sides (opp d) (opp a) (opp e) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have way := uv.le.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have p := move_parity h.outerR
  have cap := faceWidth94 s w h.shape
  have edge := (edgeWidth94 side pair).2 quiet (by omega)
  have rise := height_change s w (opp a)
  unfold active at quiet
  unfold span
  obtain ⟨_,_,bc,_,_,alt⟩ := sign_pattern h.shape
  rw [bc] at edge
  rcases alt with z₀|z₀ <;> rw [z₀] at cap edge <;> omega

theorem necessaryD98S (h : Fork94 s u d a e)
    (uv : u < v) (vw : v < w) (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (big : 4*(u:ℤ)+1 ≤ high s u) (off : ¬active s w d) :
    H s u a < H s (w+1) a ∧
    high s u - 4*(u:ℤ) + 2*loss94 s u w ≤ H s w (opp a) - H s v (opp a) := by
  have cost := switchD98S h uv vw run three miss off
  have pay := positiveLoss96 s u w
  have x := height_rate s u a
  have y := height_rate s u (opp a)
  have z := rate_from s (opp a) vw.le
  have late := leaveLag97S h (uv.trans vw)
  unfold span tick94 at cost
  omega

theorem necessaryJ98S (h : Fork94 s u d a e)
    (uv : u < v) (vw : v < w) (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (wide : (u:ℤ) ≤ span s u d)
    (pair : active s w (opp d)) (off : ¬active s w (opp e)) :
    H s u a < H s (w+1) a ∧ H s u e < H s (w+1) e := by
  have cost := switchJ98S h uv vw run three miss pair off
  have pay := positiveLoss96 s u w
  have z := rate_from s (opp a) vw.le
  have x := rate_from s a (show u+1 ≤ w+1 by omega)
  have y := rate_from s e (show u+1 ≤ w+1 by omega)
  have p := h.leftOff
  have q := h.rightOff
  unfold active at p q
  unfold tick94 at cost
  omega

#print axioms necessaryD98S
#print axioms necessaryJ98S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Case98S.lean

```lean
import Switch98S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

/-- A collapse to at most one surviving member of the three is
incompatible with their earlier width. -/
theorem oneLeft98S (h : Fork94 s u d a e)
    (uv : u < v) (vw : v < w) (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (wide : (u:ℤ) ≤ span s u d) (big : 4*(u:ℤ)+1 ≤ high s u)
    (off : ¬active s w d) : active s w (opp e) := by
  by_contra quiet
  have bill := firstCost98S h uv vw run three miss
  have cut : front s w {opp d} = front s w {opp e,opp d} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
    intro i m q
    exact (mem_insert.mp m).resolve_left (fun z => quiet (z ▸ q))
  rw [oneQuiet96 s w d off,card_empty,←cut] at bill
  have side : sides (opp d) (opp a) (opp e) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s w side
  have way := uv.le.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have rise := rate_from s (opp a) (show v ≤ w+1 by omega)
  have tax := positiveLoss96 s u w
  have d₁ := height_rate s u d
  have g₁ := height_rate s u (opp a)
  have j₁ := height_rate s u (opp e)
  rw [side_high s u h.shape] at big
  unfold span at wide
  unfold active at quiet
  unfold tick94 at bill
  obtain ⟨ba,_,bc,_,_,alt⟩ := sign_pattern h.shape
  rw [bc] at cap
  rw [ba] at bill
  rcases alt with z|z <;> rw [z] at cap bill <;> omega

theorem endThree98S (g : Gate94 s u t d a e)
    (uv : u < v) (vt : v < t) (run : held94 s u v d a e)
    (orient : (i=a ∧ j=e) ∨ (i=e ∧ j=a)) (miss : ¬active s v (opp i)) :
    ¬threeHeld96 s u t d j := by
  intro three
  have high : priorFour93 s u := fun k l => g.prior k (by omega)
  have big := fourHigh93 high g.pos
  have wide := width96 high d
  have h := g.old.shape
  rcases g.final with eq|eq
  · have no : ¬active s t d ∧ ¬active s t (opp a) := by
      have pos : d ∉ ({a,opp e,opp d} : Finset D) ∧ opp a ∉ ({a,opp e,opp d} : Finset D) := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
      rw [←eq] at pos
      simpa [moves] using pos
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no.1 (guardD96 g.old big (by omega) three no.2)
    exact no.2 (oneLeft98S (flipFork96 g.old) uv vt (flipRun96 run)
      three miss wide big no.1)
  exact centralEnd96 g eq (fun k l r => (three k l r).2.1)

theorem gateSlope98S (g : Gate94 s u t d a e) (uw : u < w) (wt : w < t) :
    score94 s w d a e ≤ score94 s u d a e + 1 := by
  have lo : u+1 ≤ w := uw
  clear uw
  induction w,lo using Nat.le_induction with
  | base => exact (pulseStep96 g.old).le
  | succ k l ih => exact (g.slope _ l wt).trans (ih (by omega))

#print axioms endThree98S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Transfer98S.lean

```lean
import Case98S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

/-- The first pause w among the three survivors of the pause at v.
Even after repeated changes of the returning wing, the opposite of d
must continue, and the returning wing is moving at w. -/
structure Transfer98S (s : Strategy) (u v r w t : ℕ) (d a e i j : D) : Prop where
  old : Rebound97S s u v r t d a e i j
  order : r ≤ w
  before : w < t
  three : threeHeld96 s u w d j
  onWing : active s w (opp i)
  onSingle : active s w (opp d)
  grew : H s u i < H s (w+1) i
  cost : H s w (opp i) - H s u (opp i) ≤ high s w - 4*(w:ℤ)
  cases : (¬active s w d ∧ active s w (opp j) ∧ r < w ∧
      high s u - 4*(u:ℤ) + 2*loss94 s u w ≤ H s w (opp i) - H s v (opp i)) ∨
    (¬active s w (opp j) ∧ active s w d ∧ H s u j < H s (w+1) j)

theorem transferAt98S (b : Rebound97S s u v r t d a e i j)
    (rw : r ≤ w) (wt : w < t) (three : threeHeld96 s u w d j)
    (stop : ¬(active s w d ∧ active s w (opp d) ∧ active s w (opp j))) :
    Transfer98S s u v r w t d a e i j := by
  have g := b.gate
  have uv := b.start
  have gap := b.gap
  have vw : v < w := by omega
  have uw := uv.trans vw
  have early : priorFour93 s u := fun k l => g.prior k (by omega)
  have wide := width96 early d
  have big := fourHigh93 early g.pos
  have fork : Fork94 s u d i j := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.old
    exact flipFork96 g.old
  have run : held94 s u v d i j := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact b.held
    exact flipRun96 b.held
  have same (k : ℕ) : score94 s k d i j = score94 s k d a e := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact flipScore96 _ _ _ _ _
  have low : 1 ≤ score94 s w d i j := by
    rw [same]
    have money := bank93 s t
    have cost := g.within _ uw wt
    omega
  have drop : score94 s w d i j ≤ score94 s u d i j + 1 := by
    rw [same,same]
    exact gateSlope98S g uw wt
  have miss := b.quiet v le_rfl (by omega)
  have cost := wingExcess98S fork uw big three drop
  have one := persist98S fork uv vw run miss big three low drop
  have back : active s w (opp i) := by
    by_contra bad
    exact stop ⟨guardD96 fork big uw.le three bad,one,guardJ96 fork wide uw.le three bad one⟩
  by_cases x : active s w d
  · have y : ¬active s w (opp j) := fun z => stop ⟨x,one,z⟩
    obtain ⟨left,right⟩ := necessaryJ98S fork uv vw run three miss wide one y
    exact ⟨b,rw,wt,three,back,one,left,cost,.inr ⟨y,x,right⟩⟩
  have onJ := oneLeft98S fork uv vw run three miss wide big x
  have lt : r < w := lt_of_le_of_ne rw (fun z => x (z ▸ b.middle))
  obtain ⟨left,pay⟩ := necessaryD98S fork uv vw run three miss big x
  exact ⟨b,rw,wt,three,back,one,left,cost,.inl ⟨x,onJ,lt,pay⟩⟩

theorem transfer98S (b : Rebound97S s u v r t d a e i j) :
    ∃ w, Transfer98S s u v r w t d a e i j := by
  by_contra bad
  apply endThree98S b.gate b.start (by have := b.gap; have := b.endLt; omega)
    b.held b.orient (b.quiet _ le_rfl (by have := b.gap; omega))
  have extend (j' : ℕ) (lo : r ≤ j') (hi : j' ≤ t) : threeHeld96 s u j' d j := by
    induction j',lo using Nat.le_induction with
    | base => exact b.others
    | succ k l ih =>
      have prev := ih (by omega)
      intro n x y
      by_cases early : n < k
      · exact prev n x early
      rw [show n=k by omega]
      by_contra stop
      exact bad ⟨k,transferAt98S b l hi prev stop⟩
  exact extend _ b.endLt.le le_rfl

theorem mustTransfer98S (s : Strategy) (m : ℕ) (win : Contained (play s m)) :
    ∃ u v r w t d a e i j, t < m ∧ Transfer98S s u v r w t d a e i j := by
  obtain ⟨u,v,r,t,d,a,e,i,j,lt,b⟩ := mustRebound97S s m win
  obtain ⟨w,f⟩ := transfer98S b
  exact ⟨u,v,r,w,t,d,a,e,i,j,lt,f⟩

#print axioms mustTransfer98S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fixed99S.lean

```lean
import Transfer98S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

theorem flatOff99S (s : Strategy) (e : D) (uk : u ≤ k) (kt : k ≤ t)
    (flat : H s (t+1) e = H s u e) : ¬active s k e := by
  have x := height_mono s e uk
  have y := height_mono s e (show k+1 ≤ t+1 by omega)
  unfold active
  omega

theorem fixedPair99S (g : Gate94 s u t d a e) (flat : H s (t+1) e = H s u e) :
    moves s t = {a,opp e,opp d} ∧
    ∀ k, u < k → k ≤ t → active s k a ∧ active s k (opp d) := by
  have gap := g.gap
  have eq := g.final.resolve_right (by
    intro eq
    have m : e ∈ moves s t := by rw [eq]; simp
    exact flatOff99S s e (by omega) le_rfl flat (mem_filter.mp m).2)
  have endPair : active s t a ∧ active s t (opp d) := by
    have all (i : D) : active s t i ↔ i ∈ moves s t := by simp [moves]
    rw [all,all,eq]
    simp
  refine ⟨eq,?_⟩
  have both (k : ℕ) (uk : u < k) (kt : k+1 < t) : active s k a ∧ active s k (opp d) := by
    have slope := g.slope k uk kt
    have x := height_change s k a
    have y := height_change s k (opp d)
    have z := flatOff99S s e uk.le (by omega : k ≤ t) flat
    unfold active at z ⊢
    unfold score94 at slope
    omega
  intro k uk kt
  rcases kt.eq_or_lt with z|z
  · exact z.symm ▸ endPair
  by_cases last : k+1=t
  · subst t
    have on (i : D) (act : active s (k+1) i)
        (old : ∀ j, u < j → j < k → active s j i) : active s k i := by
      have early : u+1 < k := by
        obtain ⟨v,r,i,j,b⟩ := rebound97S g
        have x := b.start
        have y := b.gap
        have z := b.endLt
        omega
      obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      subst k
      have b := old p (by omega) (by omega)
      have x := move_parity b
      have z := move_parity act
      have fall := height_change s p i
      have inc := height_mono s i (show p+1 ≤ p+1+1 by omega)
      change active s (p+1) i
      change ((p+1+1:ℕ):ℤ)%2 = H s (p+1+1) i % 2 at z
      unfold active at b ⊢
      omega
    exact ⟨on _ endPair.1 (fun i l r => (both i l (by omega)).1),
      on _ endPair.2 (fun i l r => (both i l (by omega)).2)⟩
  exact both _ uk (by omega)

theorem fixedTurn99S (tr : Transfer98S s u v r w t d a e i j)
    (flat : H s (t+1) e = H s u e) :
    i = a ∧ j = e ∧ ¬active s w d ∧ active s w (opp e) ∧ r < w ∧
    moves s w = {a,opp a,opp d,opp e} := by
  have g := tr.old.gate
  have wt := tr.before
  have uw : u < w := by have := tr.old.start; have := tr.old.gap; have := tr.order; omega
  have f : H s (w+1) e ≤ H s u e := by
    rw [←flat]
    exact height_mono _ _ (by omega)
  have orient : i=a ∧ j=e := tr.old.orient.resolve_right (by
    rintro ⟨z,_⟩
    have x := tr.grew
    rw [z] at x
    omega)
  obtain ⟨rfl,rfl⟩ := orient
  obtain ⟨off,live,lt,_⟩ := tr.cases.resolve_right (fun z => (not_le_of_gt z.2.2) f)
  have a₀ := ((fixedPair99S g flat).2 w uw wt.le).1
  refine ⟨rfl,rfl,off,live,lt,?_⟩
  have stop := flatOff99S s _ uw.le wt.le flat
  have pos : ∀ x : D, x=d ∨ x=j ∨ x ∈ ({i,opp i,opp d,opp j} : Finset D) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  ext x
  have m : x ∈ moves s w ↔ active s w x := by simp [moves]
  rw [m]
  constructor
  · intro hit
    rcases pos x with rfl|rfl|z
    · exact False.elim (off hit)
    · exact False.elim (stop hit)
    exact z
  intro mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact a₀
  · exact tr.onWing
  · exact tr.onSingle
  exact live

#print axioms fixedTurn99S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Private99S.lean

```lean
import Fixed99S
import Pin97
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

/-- Do not count the point shared with the returning wing twice. -/
theorem privatePair99S (h : sides a b c) (live : active s w (opp c)) :
    2*(((front s w {a,b} \ front s w {opp c}).card):ℤ) ≤
      H s (w+1) c + H s w (opp c) + 1 := by
  have card : (front s w {a,b} \ front s w {opp c}).card ≤
      (Icc (-arcLimit93 s w (opp c)) (adjusted94 s w c)).card := by
    refine card_le_card_of_injOn (value c) ?_
      (fun _ x _ y eq => proj_unique h (mem_sdiff.mp x).1 (mem_sdiff.mp y).1 eq)
    intro p mp
    obtain ⟨f,n⟩ := mem_sdiff.mp mp
    obtain ⟨m,i,_,pastp⟩ := mem_filter.mp f
    have hi : height (opp c) p ≤ H s w (opp c) := by
      by_contra! bad
      apply n
      refine mem_filter.mpr ⟨m,_,mem_singleton_self _,?_⟩
      intro q mq
      exact lt_of_le_of_lt (peak_lb _ mq) bad
    have fr := fresh_bit m (fun r => (lt_irrefl _) (pastp p r))
    have sg : sgn (opp c) = 2*bonus (opp c) - 1 := by fin_cases c <;> decide
    have y : value (opp c) p ≤ arcLimit93 s w (opp c) := by
      unfold height at hi
      rw [sg,fr] at hi
      unfold arcLimit93
      omega
    rw [flip] at y
    exact mem_Icc.mpr ⟨by omega,cover94 c _ f⟩
  rw [Int.card_Icc] at card
  have l := h_lo s (w+1) c
  have r := h_lo s w (opp c)
  have par := move_parity live
  unfold arcLimit93 adjusted94 at card
  obtain ⟨_,bc,_,_,bo,alt⟩ := sign_pattern h
  rw [bc,bo] at card
  rcases alt with z|z <;> rw [z] at card <;> omega

theorem privateCarrier99S (h : sides d a e) (off : ¬active s w d)
    (live : active s w (opp a)) :
    2*((front s w (carrier94 a e)).card:ℤ) ≤
      H s (w+1) a + H s w (opp a) + 1 + 2*((front s w {opp a}).card:ℤ) := by
  have side : sides (opp e) (opp d) a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := privatePair99S side live
  have pos : ∀ i ∈ carrier94 a e, i=d ∨ i=opp a ∨ i ∈ ({opp e,opp d} : Finset D) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sub : front s w (carrier94 a e) ⊆
      (front s w {opp e,opp d} \ front s w {opp a}) ∪ front s w {opp a} := by
    intro p hp
    by_cases hit : p ∈ front s w {opp a}
    · exact mem_union_right _ hit
    refine mem_union_left _ (mem_sdiff.mpr ⟨?_,hit⟩)
    obtain ⟨m,i,mi,z⟩ := mem_filter.mp hp
    rcases pos i mi with rfl|rfl|q
    · exact False.elim (off (active_iff.mpr ⟨p,m,z⟩))
    · exact False.elim (hit (mem_filter.mpr ⟨m,_,mem_singleton_self _,z⟩))
    exact mem_filter.mpr ⟨m,i,q,z⟩
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  omega

#print axioms privateCarrier99S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cargo99S.lean

```lean
import Private99S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

theorem oppositeLag99S (h : Fork94 s u d a e) (uw : u < w)
    (paid : 2*(credit s t univ-3) ≤ score94 s u d a e) :
    2*(credit s t univ-3) + 1 ≤
      2*(u:ℤ) - span s u a + H s u a + w - u - H s (w+1) a := by
  have bound := widthPin97 h
  have old := h.leftOff
  have par := move_parity h.outerL
  have lag := rate_from s a (show u+1 ≤ w by omega)
  have rise := height_change s w a
  unfold span at bound ⊢
  unfold active at old
  by_cases x : active s w a
  · have p := move_parity x
    omega
  unfold active at x
  omega

theorem forkOver99S (h : Fork94 s u d a e) (big : 4*(u:ℤ)+1 ≤ high s u) :
    4*(u:ℤ) + 2 ≤ 2*M s u a + 2*M s u e + 2*bonus d +
      H s u d + H s u (opp d) + H s u (opp a) + H s u (opp e) := by
  have l := bonus_upper s u a
  have r := bonus_upper s u e
  obtain ⟨ba,be,_⟩ := sign_pattern h.shape
  rw [ba] at l
  rw [be] at r
  rw [side_high s u h.shape] at big
  have p := move_parity h.middle
  have q := move_parity h.single
  have x := move_parity h.outerL
  have y := move_parity h.outerR
  omega

/-- If d is the first survivor to stop then the returning wing now
carries a load comparable to the earlier isolated face. The lower
bound includes all credit through the eventual triple. -/
theorem wingCargo99S (h : Fork94 s u d a e) (uw : u < w)
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (paid : 2*(credit s t univ-3) ≤ score94 s u d a e)
    (three : threeHeld96 s u w d e) (off : ¬active s w d)
    (back : active s w (opp a)) :
    2 + (credit s t univ-3) + loss94 s u w + tick94 w a ≤
      ((front s w {opp a}).card:ℤ) := by
  have cap := privateCarrier99S h.shape off back
  have bill := carrierBill96 h uw.le
  have cost := oppositeLag99S h uw paid
  have huge := forkOver99S h big
  have x := height_run (s:=s) (d:=d) uw.le (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) uw.le (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) uw.le (fun k l q => (three k l q).2.2)
  have p := move_parity h.middle
  have q := move_parity h.single
  have r := move_parity h.outerR
  have d₀ := massParity96 s w d (by omega)
  have c₀ := massParity96 s w (opp d) (by omega)
  have j₀ := massParity96 s w (opp e) (by omega)
  have g₀ := active_mass back
  unfold span at cost
  unfold tick94
  obtain ⟨ba,_,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba]
  rw [bc] at c₀
  rw [bg] at g₀
  rw [bj] at j₀
  rcases alt with z₁|z₁ <;> rw [z₁] at huge d₀ c₀ j₀ g₀ ⊢ <;> omega

#print axioms wingCargo99S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Duration99S.lean

```lean
import Cargo99S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

theorem carriedDelay99S (h : sides d a e)
    (uw : u < w) (run : ∀ k, u ≤ k → k < w → active s k d)
    (off : ¬active s w d) :
    2*((front s u {d}).card:ℤ) - 2*spare94 s u - tick94 u a +
      tick94 w a + 2*spare94 s w ≤ (w:ℤ)-u := by
  have bill := credit_mono s {d} uw.le
  change credit s u {d} ≤ credit s w {d} at bill
  have m (k : ℕ) : mass s k {d} = M s k d := by simp [mass]
  unfold credit at bill
  rw [m,m,oneQuiet96 s w d off,card_empty] at bill
  have start := run _ le_rfl uw
  have p := move_parity start
  have y := height_run uw.le run
  have x := active_mass start
  have z := massParity96 s w d (by omega)
  unfold spare94 tick94
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern h
  rw [ba]
  rcases alt with z₀|z₀ <;> rw [z₀] at x z ⊢ <;> omega

theorem nextDelay99S (h : sides d a e)
    (uw : u < w) (act : active s u d) (off : ¬active s w d) :
    2*((front s u {d}).card:ℤ) - 2*spare94 s u - tick94 u a +
      tick94 w a ≤ (w:ℤ)-u := by
  classical
  have ex : ∃ k, u ≤ k ∧ k ≤ w ∧ ¬active s k d := ⟨w,uw.le,le_rfl,off⟩
  let z := Nat.find ex
  obtain ⟨lo,hi,bad⟩ := Nat.find_spec ex
  change u ≤ z at lo
  change z ≤ w at hi
  change ¬active s z d at bad
  have lt := lt_of_le_of_ne lo (fun e => bad (e ▸ act))
  have run (k : ℕ) (l : u ≤ k) (r : k < z) : active s k d := by
    by_contra x
    exact Nat.find_min ex r ⟨l,by omega,x⟩
  have cost := carriedDelay99S h lt run bad
  have extra := sparePos94 s z
  unfold tick94 at cost ⊢
  omega

theorem transferClock99S (tr : Transfer98S s u v r w t d a e a e)
    (off : ¬active s w d) :
    4 + 2*(credit s t univ - 3) + 2*(credit s u univ - 3) +
      tick94 v a + tick94 w a + 2*spare94 s w ≤ (w:ℤ) - v ∧
    4 + 2*(credit s t univ - 3) + 2*(rearTotal94O s w:ℤ) +
      tick94 w a + tick94 t a ≤ (t:ℤ) - w := by
  have b := tr.old
  have g := b.gate
  have wt := tr.before
  have h := g.old.shape
  have uv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have uw := uv.trans vw
  have big := fourHigh93 (s:=s) (n:=u) (fun k l => g.prior k (by omega)) g.pos
  have miss := b.quiet v le_rfl (by have := b.gap; omega)
  have x := loaded97 g uv b.held (.inl miss)
  have y := wingCargo99S g.old uw big g.atK tr.three off tr.onWing
  have q := carriedDelay99S h vw (fun k l r => (tr.three _ (by omega) r).1) off
  have side : sides (opp a) (opp d) e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have quiet : ¬active s t (opp a) := by
    intro hit
    have m : opp a ∈ moves s t := mem_filter.mpr ⟨mem_univ _,hit⟩
    rcases g.final with eq|eq <;> rw [eq] at m <;>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert m <;> decide
  have z := nextDelay99S side tr.before tr.onWing quiet
  have extra := lossFloor94 s u w
  obtain ⟨ba,_,bc,_⟩ := sign_pattern h
  unfold tick94 at x y q z ⊢
  omega

#print axioms transferClock99S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lag99S.lean

```lean
import Duration99S
import Restart97O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

theorem widthCargo99S (h : Fork94 s u d a e) (uw : u < w)
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (three : threeHeld96 s u w d e) (off : ¬active s w d)
    (back : active s w (opp a)) :
    2*(u:ℤ) - span s u a + 3 + (H s u a + (w:ℤ) - u - H s (w+1) a) +
      2*(loss94 s u w + tick94 w a) ≤ 2*((front s w {opp a}).card:ℤ) := by
  have cap := privateCarrier99S h.shape off back
  have bill := carrierBill96 h uw.le
  have huge := forkOver99S h big
  have x := height_run (s:=s) (d:=d) uw.le (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) uw.le (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) uw.le (fun k l q => (three k l q).2.2)
  have p := move_parity h.middle
  have q := move_parity h.single
  have r := move_parity h.outerR
  have d₀ := massParity96 s w d (by omega)
  have c₀ := massParity96 s w (opp d) (by omega)
  have j₀ := massParity96 s w (opp e) (by omega)
  have g₀ := active_mass back
  unfold span
  unfold tick94
  obtain ⟨ba,_,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba]
  rw [bc] at c₀
  rw [bg] at g₀
  rw [bj] at j₀
  rcases alt with z₁|z₁ <;> rw [z₁] at huge d₀ c₀ j₀ g₀ ⊢ <;> omega


theorem shortLag99S (tr : Transfer98S s u v r w t d a e a e)
    (off : ¬active s w d) (flat : H s (t+1) e = H s u e)
    (short : Short97O s w t (opp a) (opp d) e) :
    (t:ℤ) - w + score94 s u d a e + 1 + 2*loss94 s u w + tick94 w a ≤
    (w:ℤ) - u + H s u (opp a) - H s w (opp a) := by
  have g := tr.old.gate
  have early := tr.old.start
  have late := tr.before
  have uw : u < w := by have := tr.old.gap; have := tr.order; omega
  have big := fourHigh93 (s:=s) (n:=u) (fun k l => g.prior k (by omega)) g.pos
  have cargo := widthCargo99S g.old uw big tr.three off tr.onWing
  have lag := rate_from s a (show u+1 ≤ w+1 by omega)
  have cap := rate_from s (opp d) (show u ≤ w+1 by omega)
  have a₀ := g.old.leftOff
  have gg := tr.onWing
  have sg : sgn (opp a) = 2*bonus (opp a) - 1 := by fin_cases a <;> decide
  obtain ⟨ba,_,_,bg,_,alt⟩ := sign_pattern g.old.shape
  unfold active at a₀ gg
  unfold Short97O at short
  rw [sg,bg] at short
  unfold tick94 span at cargo
  unfold score94 tick94
  rw [ba] at cargo ⊢
  rcases alt with z|z <;> rw [z] at cargo short ⊢ <;> omega

theorem fixedLag99S (tr : Transfer98S s u v r w t d a e a e)
    (off : ¬active s w d) (flat : H s (t+1) e = H s u e) :
    ((t:ℤ) - w + score94 s u d a e + 1 + 2*loss94 s u w + tick94 w a ≤
      (w:ℤ) - u + H s u (opp a) - H s w (opp a)) ∨
    (loss94 s u w = 0 ∧ tick94 w a = 0 ∧
      ((front s w {opp a}).card:ℤ) = 2 + (credit s t univ-3) ∧
      ∃ n, v ≤ n ∧ n < w ∧ ¬active s n (opp a) ∧ credit s n univ = 3 ∧
        firstGain95O (n+1) (opp a) = 1 ∧
        ∀ k, n < k → k ≤ w → active s k (opp a)) := by
  classical
  have b := tr.old
  have g := b.gate
  have wt := tr.before
  have uv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have uw := uv.trans vw
  have big := fourHigh93 (s:=s) (n:=u) (fun k l => g.prior k (by omega)) g.pos
  have miss := b.quiet v le_rfl (by have := b.gap; omega)
  let P := (range w).filter (fun k => ¬active s k (opp a))
  have mv : v ∈ P := mem_filter.mpr ⟨mem_range.mpr vw,miss⟩
  let n := P.max' ⟨v,mv⟩
  have vn : v ≤ n := le_max' _ v mv
  obtain ⟨small,quiet⟩ := mem_filter.mp (show n ∈ P from max'_mem _ _)
  have nw := mem_range.mp small
  have run (k : ℕ) (l : n < k) (r : k ≤ w) : active s k (opp a) := by
    rcases r.eq_or_lt with z|z
    · exact z.symm ▸ tr.onWing
    by_contra no
    have hit : k ∈ P := mem_filter.mpr ⟨mem_range.mpr z,no⟩
    exact (not_le_of_gt l) (le_max' _ k hit)
  have fixed := flatOff99S s e (show u ≤ n by omega) (show n ≤ t by omega) flat
  have still : H s (t+1) e = H s (n+1) e := by
    have x := height_mono s e (show u ≤ n+1 by omega)
    have y := height_mono s e (show n+1 ≤ t+1 by omega)
    omega
  have side : sides (opp a) (opp d) e := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  rcases fixed97O side nw wt.le quiet fixed still run with small|short
  · right
    have upper := wingCargo99S g.old uw big g.atK tr.three off tr.onWing
    have charge := positiveLoss96 s u w
    have old := bank93 s n
    have gain : firstGain95O (n+1) (opp a) ≤ 1 := by unfold firstGain95O; split <;> omega
    have tick : 0 ≤ tick94 w a := by unfold tick94; omega
    refine ⟨by omega,by omega,by omega,n,vn,nw,quiet,by omega,by omega,run⟩
  exact .inl (shortLag99S tr off flat short)

#print axioms fixedLag99S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Mark100S.lean

```lean
import Lag99S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem massEnd100S (h : sides d a e) (eq : moves s n = {a,opp e,opp d}) :
    H s n a + H s n (opp d) + 2*M s n e +
      2*(edgeTax93 s n (opp a) + edgeTax93 s n d + (((n:ℤ)+1-bonus a)%2)) +
      2*(credit s n univ - 3) + 2*spare94 s n ≤ 2*(n:ℤ) := by
  have side : sides a (opp e) d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have triple (i : D) : active s n i ↔ i = a ∨ i = opp e ∨ i = opp d := by
    have em : active s n i ↔ i ∈ moves s n := by simp [moves]
    rw [em,eq,mem_insert,mem_insert,mem_singleton]
  have A := (triple a).mpr (.inl rfl)
  have B := (triple (opp e)).mpr (.inr (.inl rfl))
  have G := (triple (opp d)).mpr (.inr (.inr rfl))
  have miss : ¬ (opp a = a ∨ opp a = opp e ∨ opp a = opp d) ∧
      ¬ (d = a ∨ d = opp e ∨ d = opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have live : (front s n {a,opp e,opp d}).Nonempty := by
    obtain ⟨v,m,x⟩ := active_iff.mp A
    exact ⟨v,mem_filter.mpr ⟨m,a,mem_insert_self _ _,x⟩⟩
  have est := arc93 side live (capPoint93 (mt (triple _).mp miss.1))
    (capPoint93 (mt (triple _).mp miss.2))
  have full : front s n {a,opp e,opp d} = front s n univ :=
    restricted (subset_univ _) (fun i _ ai => by simpa using (triple i).mp ai)
  rw [full] at est
  obtain ⟨_,_,_,_,f,g⟩ := sign_pattern side
  have ha := active_mass A
  have hg := active_mass G
  rw [f] at hg
  have turn := turn92 side B
  unfold credit edgeTax93 spare94
  rw [side_mass s n h]
  rcases g with x|x <;> rw [x] at ha hg turn est ⊢ <;> omega

theorem lastTax100S (h : sides d a e) (four : 4 ≤ (moves s n).card)
    (off : ¬active s n e) :
    1 ≤ edgeTax93 s (n+1) (opp a) + edgeTax93 s (n+1) d +
      (((n:ℤ)+1+1-bonus a)%2) := by
  have either : active s n (opp a) ∨ active s n d := by
    by_contra! both
    have pos : ∀ i : D, i = opp a ∨ i=d ∨ i=e ∨ i ∈ ({a,opp e,opp d} : Finset D) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
    have sub : moves s n ⊆ {a,opp e,opp d} := by
      intro i hi
      have m := (mem_filter.mp hi).2
      rcases pos i with rfl|rfl|rfl|z
      · exact False.elim (both.1 m)
      · exact False.elim (both.2 m)
      · exact False.elim (off m)
      exact z
    have cnt := card_le_card sub
    have cap : ({a,opp e,opp d} : Finset D).card ≤ 3 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
    omega
  obtain ⟨ba,_,_,bg,_⟩ := sign_pattern h
  have x := tax93 s (n+1) (opp a)
  have y := tax93 s (n+1) d
  rcases either with z|z <;> have := taxActive93 z <;> omega

theorem mark100S (g : Gate94 s u t d a e) (flat : H s (t+1) e = H s u e) :
    H s u a + H s u (opp d) + 2*M s u e +
      2*(credit s t univ - 3 + spare94 s t) + 1 ≤ 2*(u:ℤ) := by
  have gap := g.gap
  obtain ⟨eq,both⟩ := fixedPair99S g flat
  have tax : 1 ≤ edgeTax93 s t (opp a) + edgeTax93 s t d +
      (((t:ℤ)+1-bonus a)%2) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have x := flatOff99S s e (show u ≤ n by omega) (Nat.le_succ _) flat
    simpa using lastTax100S g.old.shape (g.prior n (by omega)) x
  have bound := massEnd100S g.old.shape eq
  have x := height_run (s:=s) (d:=a) (show u+1 ≤ t by omega)
    (fun k l r => (both k l r.le).1)
  have y := height_run (s:=s) (d:=opp d) (show u+1 ≤ t by omega)
    (fun k l r => (both k l r.le).2)
  have left := height_mono s a (show u ≤ u+1 by omega)
  have one := g.old.single
  have z : M s u e ≤ M s t e := peak_mono _ _ (by omega)
  unfold active at one
  omega

#print axioms mark100S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rim100S.lean

```lean
import Mark100S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {p : V}

theorem rim100S (s : Strategy) (u : ℕ) (h : sides d a e) :
    H s u (opp a) ≤ H s u (opp d) + 2*M s u e := by
  have side : sides (opp a) (opp d) e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨p,m,q⟩ := peak_witness (height (opp a)) s u
  change height (opp a) p = H s u (opp a) at q
  have z := adj95O side p
  have x : height (opp d) p ≤ H s u (opp d) := peak_lb _ m
  have y : value e p ≤ M s u e := peak_lb _ m
  omega

theorem exactRim100S (tr : Transfer98S s u v r w t d a e a e)
    (off : ¬active s w d) (flat : H s (t+1) e = H s u e)
    (small : ((front s w {opp a}).card:ℤ) ≤ 2 + (credit s t univ-3)) :
    H s u (opp a) = H s u (opp d) + 2*M s u e ∧
    span s u a + 2*(credit s t univ-3) + 1 = 2*(u:ℤ) ∧ spare94 s t = 0 := by
  have g := tr.old.gate
  have wt := tr.before
  have uw : u < w := by have := tr.old.start; have := tr.old.gap; have := tr.order; omega
  have big := fourHigh93 (s:=s) (n:=u) (fun k l => g.prior k (by omega)) g.pos
  have cargo := widthCargo99S g.old uw big tr.three off tr.onWing
  have x := g.old.leftOff
  have y := rate_from s a (show u+1 ≤ w+1 by omega)
  have bound := mark100S g flat
  have cost := positiveLoss96 s u w
  have q := sparePos94 s t
  have rim := rim100S s u g.old.shape
  unfold active at x
  unfold span tick94 at cargo
  unfold span
  omega

theorem cornerTouch100S (h : Fork94 s u d a e)
    (eq : H s u (opp a) = H s u (opp d) + 2*M s u e)
    (m : p ∈ front s u {opp a}) :
    p ∈ front s u {opp d} ∧ value e p = M s u e := by
  have side : sides (opp a) (opp d) e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨mb,mp⟩ := past_active p m
  have lg := (top95O m).1
  have gg := h.outerL
  have gc := height_change s u (opp d)
  have he : M s (u+1) e = M s u e := stationary h.rightOff
  have x : height (opp d) p ≤ H s (u+1) (opp d) := peak_lb _ mb
  have y : value e p ≤ M s (u+1) e := peak_lb _ mb
  have z := adj95O side p
  unfold active at gg
  refine ⟨mem_filter.mpr ⟨mb,_,mem_singleton_self _,?_⟩,by omega⟩
  intro q mq
  have qh : height (opp d) q ≤ H s u (opp d) := peak_lb _ mq
  omega

theorem backwardRim100S (s : Strategy) (h : sides d a e) (ku : k ≤ u)
    (eq : H s u (opp a) = H s u (opp d) + 2*M s u e)
    (run : ∀ n, k ≤ n → n < u → active s n (opp d)) :
    H s k (opp a) = H s k (opp d) + 2*M s k e ∧ M s k e = M s u e ∧
    H s k (opp a) + u = H s u (opp a) + k := by
  have x := height_run ku run
  have y := rate_from s (opp a) ku
  have z := rim100S s k h
  have q : M s k e ≤ M s u e := peak_mono _ _ ku
  omega

#print axioms exactRim100S
#print axioms cornerTouch100S
#print axioms backwardRim100S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Height101S.lean

```lean
import Rim100S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

theorem changeParity101S (h : Fork94 s u d a e) (uv : u ≤ v)
    (run : held94 s u v d a e) (back : active s w (opp a)) :
    (H s w (opp a) - H s v (opp a) - tick94 v a - tick94 w a)%2 = 0 := by
  have y := height_run (s:=s) (d:=opp a) uv (fun k l q => (run k l q).2.2.1)
  have q := move_parity h.outerL
  have r := move_parity back
  unfold tick94
  omega

theorem loadD101S (h : Fork94 s u d a e)
    (uv : u < v) (vw : v < w) (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (paid : 2*(credit s t univ-3) ≤ score94 s u d a e)
    (back : active s w (opp a)) (off : ¬active s w d) :
    2 + 2*(credit s t univ-3) + tick94 v a + tick94 w a + 2*loss94 s u w ≤
      H s w (opp a) - H s v (opp a) := by
  have cost := switchD98S h uv vw run three miss off
  have lag := oppositeLag99S h (uv.trans vw) paid
  have par := changeParity101S h uv.le run back
  omega

theorem loadJ101S (h : Fork94 s u d a e)
    (uv : u < v) (vw : v < w) (run : held94 s u v d a e)
    (three : threeHeld96 s u w d e) (miss : ¬active s v (opp a))
    (back : active s w (opp a)) (pair : active s w (opp d))
    (onD : active s w d) (off : ¬active s w (opp e)) :
    (high s u - 4*(u:ℤ)) + ((v:ℤ) - u) + ((w:ℤ) - u) - 1 +
      2*(span s u d - (u:ℤ)) + tick94 v a + tick94 w a + 2*loss94 s u w ≤
    high s (w+1) - 4*((w+1:ℕ):ℤ) := by
  have cost := switchJ98S h uv vw run three miss pair off
  have way := uv.le.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have jump := height_run (s:=s) (d:=opp a) uv.le (fun k l q => (run k l q).2.2.1)
  have cont := height_mono s (opp e) (show w ≤ w+1 by omega)
  rw [side_high s u h.shape,side_high s (w+1) h.shape]
  unfold active at back pair onD
  omega

theorem transferExcess101S (tr : Transfer98S s u v r w t d a e i j) :
    (v:ℤ)-u + tick94 v i + tick94 w i + 2*loss94 s u w +
      min (2 + 2*(credit s t univ-3)) ((w:ℤ)-u+2*(span s u d-u)) ≤
    high s t - 4*(t:ℤ) := by
  have b := tr.old
  have g := b.gate
  have uv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have wt := tr.before
  have big := fourHigh93 (s:=s) (n:=u) (fun k l => g.prior k (by omega)) g.pos
  have miss := b.quiet _ le_rfl (show v < r by have := b.gap; omega)
  have fork : Fork94 s u d i j := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.old
    exact flipFork96 g.old
  have run : held94 s u v d i j := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact b.held
    exact flipRun96 b.held
  have paid : 2*(credit s t univ-3) ≤ score94 s u d i j := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.atK
    rw [flipScore96]
    exact g.atK
  rcases tr.cases with ⟨off,_,_,_⟩|⟨off,onD,_⟩
  · have load := loadD101S fork uv vw run tr.three miss big paid tr.onWing off
    have jump := height_run (s:=s) (d:=opp i) uv.le (fun k l q => (run k l q).2.2.1)
    have cost := tr.cost
    have later := over_span (s:=s) wt.le 4 (fun k _ l => g.prior k l)
    omega
  have load := loadJ101S fork uv vw run tr.three miss tr.onWing tr.onSingle onD off
  have later := over_span (s:=s) (show w+1 ≤ t by omega) 4 (fun k _ l => g.prior k l)
  omega

theorem firstThree101S (f : priorFour93 s t) (small : (moves s t).card < 4) :
    4*(t:ℤ)+3 ≤ high s t := by
  obtain ⟨u,d,a,e,g⟩ := gate94 f small
  obtain ⟨v,r,i,j,b⟩ := rebound97S g
  obtain ⟨w,tr⟩ := transfer98S b
  have price := transferExcess101S tr
  have prior : priorFour93 s u := fun k l => f k (by have := g.gap; omega)
  have width := width96 prior d
  have charge := positiveLoss96 s u w
  have bank := bank93 s t
  have pace := b.start
  have gap := b.gap
  have order := tr.order
  unfold tick94 at price
  omega

#print axioms firstThree101S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Barrier102S.lean

```lean
import Height101S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- Another quantity nondecreasing before the first split. At a
three-mover step each axis contributes one, and with four or more
movers the total height already pays the full increment. -/
theorem innerMono102S (s : Strategy) (i : D) (ut : u ≤ t)
    (prior : ∀ k < t, ¬splitAt s k) :
    high s u + span s u i - 4*(u:ℤ) ≤ high s t + span s t i - 4*(t:ℤ) := by
  induction t,ut using Nat.le_induction with
  | base => exact le_rfl
  | succ k uk ih =>
    have early : ∀ j < k, ¬splitAt s j := fun j l => prior j (by omega)
    have old := ih early
    have h := high_step s k
    have cnt := before_split s k early
    have x := height_mono s i (show k ≤ k+1 by omega)
    have y := height_mono s (opp i) (show k ≤ k+1 by omega)
    unfold span at old ⊢
    rcases cnt.eq_or_lt with eq|big
    · have present := axis_present eq.symm (prior k (by omega)) i
      unfold active at present
      omega
    omega

theorem postTriple102S (s : Strategy) (i : D) (ut : u ≤ t)
    (prior : ∀ k < t, ¬splitAt s k) (small : (moves s u).card < 4) :
    3 ≤ extra s t i ∧ 4*(t:ℤ)+3 ≤ high s t + span s t i := by
  classical
  have ex : ∃ k, (moves s k).card < 4 := ⟨u,small⟩
  let k := Nat.find ex
  have kt : k ≤ t := le_trans (Nat.find_min' ex small) ut
  have many : priorFour93 s k := fun j l => le_of_not_gt (Nat.find_min ex l)
  have start := firstThree101S many (Nat.find_spec ex)
  have r₁ := other_axes s i kt prior
  have r₂ := innerMono102S s i kt prior
  have x := height_rate s k i
  have y := height_rate s k (opp i)
  have z := h_lo s k i
  have w := h_lo s k (opp i)
  unfold extra span at *
  omega

/-- Any end of any consecutive triple was already moving on
the preceding step. -/
theorem oldEnd102S (h : sides a b c) (eq : moves s (n+1) = {a,b,opp c})
    (prior : ∀ k < n+1, ¬splitAt s k) : active s n a := by
  by_contra off
  have cost := delay94 h (show n < n+1 by omega) off eq
  have pay := positiveLoss96 s n (n+1)
  have count := before_split s n (fun k l => prior k (by omega))
  have rise := high_step s n
  by_cases old : ∃ u ≤ n, (moves s u).card < 4
  · obtain ⟨u,un,small⟩ := old
    have x := (postTriple102S s a un (fun k l => prior k (by omega)) small).1
    unfold extra at x
    unfold span at cost
    omega
  have f : priorFour93 s (n+1) := fun j l => le_of_not_gt (fun p => old ⟨j,by omega,p⟩)
  have small : (moves s (n+1)).card < 4 := by
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have y := firstThree101S f small
  have x₁ := height_rate s n a
  have x₂ := height_rate s n (opp a)
  unfold span at cost
  omega

theorem bothEnds102S (h : sides a b c) (eq : moves s (n+1) = {a,b,opp c})
    (prior : ∀ k < n+1, ¬splitAt s k) :
    active s n a ∧ active s n (opp c) := by
  have side : sides (opp c) b (opp a) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have flip : moves s (n+1) = {opp c,b,opp (opp a)} := by
    rw [eq,(opp_facts a).2]
    ext; simp; tauto
  exact ⟨oldEnd102S h eq prior,oldEnd102S side flip prior⟩

#print axioms bothEnds102S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Overlap103S.lean

```lean
import Barrier102S
import Lead98
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- After the isolated direction's last pause, every step which
does not grow the fourth direction (opp c) subtracts from the
remaining time in which the final split can be reached. -/
theorem finalOverlap103S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) (an : n = lastIdle s t a) :
    (extra s r c + H s r b + H s r c - H s r a - offsetH t a) +
      (H s t c - H s r c) + (H s t (opp b) - H s r (opp b)) ≤ (t:ℤ)-n ∧
    (extra s r c + H s r b + H s r c - H s r a - offsetH t a) +
      (H s n c - H s r c) + (H s n (opp b) - H s r (opp b)) ≤
      H s t (opp c) - H s n (opp c) ∧
    (extra s r c + H s r b + H s r c - H s r a - offsetH t a) +
      ((n:ℤ)-r) ≤ H s t (opp c) - H s r (opp c) := by
  obtain ⟨br,ra⟩ := run_order p prior
  have rt : r ≤ t := rn ▸ (idle_bounds s t (opp a)).1
  have nt : n ≤ t := an ▸ (idle_bounds s t a).1
  have bill := (height_bills p).2
  have brt := uninterrupted (br.le.trans rn.ge) rt
  have bnt := uninterrupted ((br.trans ra).le.trans an.ge) nt
  have ant := idle_run s t a
  have z : baseH s t (opp a) = H s r (opp a) := by rw [rn]
  have l := side_track p.1 rt prior
  have u := side_track p.1 nt prior
  unfold extra
  rw [side_high s r p.1]
  omega

theorem angular103S (s : Strategy) (r : ℕ) (h : sides a b c) :
    H s r a ≤ H s r b + H s r c + bonus c := by
  have side : sides (opp b) (opp a) c := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have q := corner s r side
  rw [(opp_facts a).2,(opp_facts b).2] at q
  exact q

theorem finalAdvance103S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) (an : n = lastIdle s t a) :
    2 + (H s n c - H s r c) + (H s n (opp b) - H s r (opp b)) ≤
      H s t (opp c) - H s n (opp c) ∧
    6 ≤ H s t (opp c) - H s r (opp c) ∧
    n + 2 ≤ t := by
  have bank := bank93 s t
  have charge := sparePos94 s t
  obtain ⟨u,_,three,_,bound⟩ := firstFall98 p prior
  have rt : r ≤ t := rn ▸ (idle_bounds s t (opp a)).1
  have nt : n ≤ t := an ▸ (idle_bounds s t a).1
  have rln := (run_order p prior).2
  have rnle : r ≤ n := by omega
  have start := (postTriple102S s c (show u ≤ r by omega)
    (fun j l => prior j (by omega)) (by omega)).1
  have gap := (mid_growth p prior).1
  rw [←rn,←an] at gap
  have a₀ := angular103S s r p.1
  have cr := height_mono s c rnle
  have er := height_mono s (opp b) rnle
  have v := rate_from s (opp c) nt
  obtain ⟨_,x,y⟩ := finalOverlap103S p prior rn an
  obtain ⟨_,bc,_,_,_,sign⟩ := sign_pattern p.1
  unfold offsetH at x y
  rcases sign with z|z <;> rw [z] at x y <;> omega

#print axioms finalAdvance103S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tilt104S.lean

```lean
import Overlap103S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- The excess at the start of the isolated run also pays for twice
the width of the fourth direction at that date, for misses by that
direction, and for all growth outside the four continuing axes. -/
theorem tilt104S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) (an : n = lastIdle s t a) :
    high s r - 4*(r:ℤ) + 2*(H s r b + H s r (opp a) - H s r (opp c)) +
      (H s n a - H s r a) + (H s t c - H s r c) + (H s t (opp b) - H s r (opp b)) +
      ((t:ℤ) - r + H s r (opp c) - H s t (opp c)) +
      2*(credit s t univ - 3 + spare94 s t) ≤ 1 := by
  have low := splitCharge98 p
  have av := active_mass p.2.1
  have bv := active_mass p.2.2.1
  have dv := active_mass p.2.2.2.1
  have up := (height_bills p).2
  have rt : r ≤ t := rn ▸ (idle_bounds s t (opp a)).1
  have br := (run_order p prior).1
  have hb := uninterrupted (br.le.trans rn.ge) rt
  have ha := idle_run s t a
  have hd := idle_run s t (opp a)
  have e := tax93 s t (opp b)
  have x := tax93 s t c
  have g := tax93 s t (opp c)
  have trim : edgeTax93 s t (opp c) =
      M s t (opp c) - (H s t (opp c) + (2*bonus (opp c)-1)*(((t:ℤ)+1)%2))/2 := rfl
  rw [side_high s r p.1]
  rw [←rn] at hd
  unfold baseH at up ha hd
  rw [←rn,←an] at up
  rw [←rn] at hd
  rw [←an] at ha
  unfold offsetH at up
  obtain ⟨bb,_,bd,_,bg,sg⟩ := sign_pattern p.1
  rw [bb] at bv
  rw [bd] at low dv
  rw [bg] at trim
  rcases sg with j|j <;> rw [j] at low av bv dv up trim <;> omega

#print axioms tilt104S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Peak106.lean

```lean
import Tilt104S
import Station50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- The first split already forces a width as large as twice the
three-mover surplus at the beginning of the isolated run. -/
theorem peak106 (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (rn : r = lastIdle s t (opp a)) :
    let L := credit s t univ - 3 + spare94 s t
    2*surplusH s r + 2*L ≤ span s r a ∨
      2*surplusH s r + 2*L + 1 ≤ span s r c := by
  intro L
  let u := lastIdle s t a
  have lt : u < t := by have h := (finalAdvance103S p prior rn rfl).2.2; unfold u;omega
  obtain ⟨b₀,a₀⟩ := run_order p prior
  have ru : r ≤ u := by unfold u;omega
  have br := height_run (s:=s) (d:=b) ru
    (fun k l h => (idle_bounds s t b).2.2 k (by omega) (h.trans lt))
  have dr := height_run (s:=s) (d:=opp a) ru
    (fun k l h => (idle_bounds s t (opp a)).2.2 k (by omega) (h.trans lt))
  have sum := side_high s r p.1
  have su := side_high s u p.1
  have g := rate_from s (opp c) ru
  have c1 := height_mono s c lt.le
  have e1 := height_mono s (opp b) lt.le
  have g1 := rate_from s (opp c) lt.le
  have raw := tilt104S p prior rn rfl
  have slope : high s r - 4*(r:ℤ) +
      2*(H s r b + H s r (opp a) - H s r (opp c)) +
      (surplusH s u - surplusH s r) + 2*L ≤ 1 := by
    unfold L surplusH
    unfold u at *
    omega
  have cross := cross98 p prior
  have finish := final_run_bound p prior
  have pay : high s r - 4*(r:ℤ) + (surplusH s u - surplusH s r) + 1 + 2*L ≤ 0 := by
    unfold L surplusH u
    omega
  have ca := (mid_growth p prior).1
  have mid := middle50 p prior lt
  rw [←rn] at mid ca
  have nonneg := h_lo s r (opp a)
  unfold extra at ca
  unfold u at *
  dsimp only at mid
  unfold span
  unfold surplusH at *
  rcases mid with m|m|⟨m,_⟩
  · right;omega
  · left;unfold span at m;omega
  · right;linarith only [slope,pay,m,nonneg]

#print axioms peak106


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Carry102S.lean

```lean
import Barrier102S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem bankMiss102S {S : Finset D} (un : u ≤ n)
    (off : ∀ i ∈ S, ¬active s u i) :
    mass s n univ - mass s n S + mass s u S + 2 + loss94 s u n ≤
      (n:ℤ) + (front s n (univ \ S)).card := by
  have trim : front s u (univ \ S) = front s u univ := by
    apply restricted (subset_univ _)
    intro i m q
    exact mem_sdiff.mpr ⟨m,fun h => off i h q⟩
  have carry := rearMono94O s (univ \ S) un
  change credit s u (univ \ S) - (rearTotal94O s u:ℤ) ≤
    credit s n (univ \ S) - (rearTotal94O s n:ℤ) at carry
  have add (k : ℕ) : mass s k (univ \ S) + mass s k S = mass s k univ :=
    sum_sdiff (subset_univ _)
  unfold loss94 spare94 credit
  unfold credit at carry
  rw [trim] at carry
  have x := add u
  have y := add n
  omega

theorem surviving102S (s : Strategy) (n : ℕ) (i : D)
    (alone : ∀ j, active s n j → active s (n+1) j → j=i) :
    mass s (n+1) univ + 2 ≤ (n+1:ℕ) + ((front s (n+1) {i}).card:ℤ) := by
  let S := univ \ moves s n
  have off (j : D) (jS : j ∈ S) : ¬active s n j := by
    intro q
    exact (mem_sdiff.mp jS).2 (mem_filter.mpr ⟨mem_univ _,q⟩)
  have equal : mass s (n+1) S = mass s n S :=
    sum_congr rfl (fun j jS => stationary (off j jS))
  have bill := bankMiss102S (show n ≤ n+1 by omega) off
  have sub : front s (n+1) (univ \ S) ⊆ front s (n+1) {i} := by
    intro p hp
    obtain ⟨m,j,z,q⟩ := mem_filter.mp hp
    have before : active s n j := by
      by_contra bad
      exact (mem_sdiff.mp z).2 (mem_sdiff.mpr ⟨mem_univ _,fun x => bad (mem_filter.mp x).2⟩)
    exact mem_filter.mpr ⟨m,j,mem_singleton.mpr (alone j before (active_iff.mpr ⟨p,m,q⟩)),q⟩
  have cnt := card_le_card sub
  have pay := positiveLoss96 s n (n+1)
  omega

/-- There must be some direction in common with the previous step. -/
theorem shared102S (s : Strategy) (n : ℕ)
    (prior : ∀ k < n+1, ¬splitAt s k) (three : (moves s n).card = 3) :
    ∃ i, active s n i ∧ active s (n+1) i := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (moves s n).card by omega)
  have x := (mem_filter.mp hi).2
  by_contra bad
  have old := surviving102S s n i (fun j a b => False.elim (bad ⟨j,a,b⟩))
  rw [oneQuiet96 s (n+1) i (fun y => bad ⟨i,x,y⟩),card_empty] at old
  have hi := highMass93 s (n+1)
  have all := over_span (s:=s) (Nat.zero_le (n+1)) 3 (fun j _ h =>
    before_split s j (fun k l => prior k (by omega)))
  have pos : 0 ≤ high s 0 := sum_nonneg (fun i _ => h_lo _ _ _)
  omega

/-- If an adjacent triple moves, one of its end directions also
moves at the next step. The sole remaining middle face is too narrow
to pay for all the previous directions. -/
theorem keepEnd102S (h : sides a b c) (eq : moves s n = {a,b,opp c})
    (prior : ∀ k < n+1, ¬splitAt s k) :
    active s (n+1) a ∨ active s (n+1) (opp c) := by
  by_contra! off
  have small : (moves s n).card < 4 := by
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have price := (postTriple102S s b (show n ≤ n+1 by omega) prior small).2
  have bill := surviving102S s n b (by
    intro i old now
    have m : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,old⟩
    rw [eq,mem_insert,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact False.elim (off.1 now)
    · rfl
    exact False.elim (off.2 now))
  have side : sides b a (opp c) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have cap := faceWidth94 s (n+1) side
  have x := fromTriple93 h eq
  have y := tax93 s n (opp a)
  have z := tax93 s n c
  have p := bank93 s n
  have m := highMass93 s (n+1)
  have a₀ := height_change s n a
  have c₀ := height_change s n (opp c)
  have b₀ : ¬active s n (opp b) := by
    intro g
    have q : opp b ∈ moves s n := mem_filter.mpr ⟨mem_univ _,g⟩
    rw [eq] at q
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> revert q <;> decide
  unfold active at off b₀
  unfold span at price
  unfold band93 at x
  obtain ⟨bb,_,_,_,_,alt⟩ := sign_pattern h
  rw [bb] at cap
  rcases alt with q|q <;> rw [q] at cap x <;> omega

#print axioms keepEnd102S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Flip102S.lean

```lean
import Carry102S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem oppositeBill102S (eq : moves s n = {a,e,opp d})
    (kn : k ≤ n) (off : ¬active s k (opp d)) :
    mass s n univ - M s n (opp d) + M s k (opp d) + 2 + loss94 s k n ≤
    (n:ℤ) + (front s n {a}).card + (front s n {e}).card := by
  have bill := bankMiss102S kn (S:={opp d}) (fun i m => (mem_singleton.mp m).symm ▸ off)
  have sm (k : ℕ) : mass s k {opp d} = M s k (opp d) := by simp [mass]
  rw [sm,sm] at bill
  have sub : front s n (univ \ {opp d}) ⊆ front s n {a} ∪ front s n {e} := by
    intro p m
    obtain ⟨b,i,hi,f⟩ := mem_filter.mp m
    have q : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,active_iff.mpr ⟨p,b,f⟩⟩
    rw [eq,mem_insert,mem_insert,mem_singleton] at q
    rcases q with rfl|rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨b,_,mem_singleton_self _,f⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨b,_,mem_singleton_self _,f⟩)
    exact False.elim ((mem_sdiff.mp hi).2 (mem_singleton_self _))
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem alternating102S (h : sides d a e) (eq : moves s n = {a,e,opp d})
    (kn : k ≤ n) (off : ¬active s k (opp d)) :
    2*H s n a + 2*H s n e + H s k (opp d) - H s n d + 2*bonus a +
      2*loss94 s k n ≤ 2*(n:ℤ) + 1 := by
  have bill := oppositeBill102S eq kn off
  have tri (i : D) : active s n i ↔ i = a ∨ i=e ∨ i=opp d := by
    have p : active s n i ↔ i ∈ moves s n := by simp [moves]
    rw [p,eq,mem_insert,mem_insert,mem_singleton]
  have quiet : ¬active s n d ∧ ¬active s n (opp a) ∧ ¬active s n (opp e) := by
    rw [tri,tri,tri]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have left : sides a d (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have right : sides e d (opp a) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s n left
  have width := faceWidth94 s n right
  have x := active_mass ((tri a).mpr (.inl rfl))
  have y := active_mass ((tri e).mpr (.inr (.inl rfl)))
  have z := bonus_upper s k (opp d)
  have l := bonus_upper s n d
  have r := bonus_upper s n (opp a)
  have u := bonus_upper s n (opp e)
  obtain ⟨ba,be,bc,bl,br,alt⟩ := sign_pattern h
  rw [side_mass s n h] at bill
  unfold active at quiet
  rw [ba] at x cap ⊢
  rw [be] at y width
  rw [bc] at z
  rw [bl] at r
  rw [br] at u
  rcases alt with p|p <;> rw [p] at x y z l r u cap width ⊢ <;> omega

/-- Two continuously active ends, followed by an alternating date
and a change of ends, impose an upper bound back at the last pause
of the new endpoint. -/
theorem turnBound102S {x y : D} (h : sides d a e) (eq : moves s n = {a,e,opp d})
    (kn : k ≤ n) (off : ¬active s k (opp d))
    (run : ∀ j, k ≤ j → j < n → active s j a ∧ active s j e)
    (wait : H s n d ≤ H s k d + 1) (step : high s k + 3*((n+1:ℕ):ℤ) ≤
      high s (n+1) + 3*(k:ℤ)) (next : sides (opp d) x y)
    (target : moves s (n+1) = {opp d,x,opp y}) :
    high s k - 4*(k:ℤ) + 2*(H s k a + H s k e - H s k d + bonus a) ≤ 3 := by
  have pay := alternating102S h eq kn off
  have bound := delay94 next (show k < n+1 by omega) off target
  have a₀ := height_run (s:=s) (d:=a) kn (fun i l r => (run _ l r).1)
  have e₀ := height_run (s:=s) (d:=e) kn (fun i l r => (run _ l r).2)
  have z := positiveLoss96 s k n
  have w := positiveLoss96 s k (n+1)
  unfold span at bound
  rw [(opp_facts d).2] at bound
  omega

#print axioms turnBound102S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tile102S.lean

```lean
import Flip102S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem precise102S (three : (moves s n).card = 3)
    (x : active s n a) (y : active s n b) (z : active s n c)
    (size : ({a,b,c} : Finset D).card = 3) : moves s n = {a,b,c} := by
  symm
  apply eq_of_subset_of_card_le _ (three.le.trans size.ge)
  intro i m
  rw [mem_insert,mem_insert,mem_singleton] at m
  exact mem_filter.mpr ⟨mem_univ _,by rcases m with rfl|rfl|rfl <;> assumption⟩

theorem centre102S (h : sides d a e) (act : active s n a) (other : active s n e)
    (three : (moves s n).card = 3) (free : ¬splitAt s n) :
    moves s n = {a,d,e} ∨ moves s n = {a,e,opp d} := by
  rcases axis_present three free d with z|z
  · left
    apply precise102S three act z other
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  right
  apply precise102S three act other z
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide

set_option maxHeartbeats 2600000 in
theorem turnCase102S (h : sides d a e)
    (old : moves s n = {a,d,e} ∨ moves s n = {a,e,opp d})
    (prior : ∀ k < n+1, ¬splitAt s k)
    (three : (moves s (n+1)).card = 3) (free : ¬splitAt s (n+1))
    (lost : ¬active s (n+1) a) :
    moves s n = {a,e,opp d} ∧ moves s (n+1) = {opp d,opp a,e} := by
  have absent : ¬active s n (opp a) := by
    intro x
    have m : opp a ∈ moves s n := mem_filter.mpr ⟨mem_univ _,x⟩
    rcases old with eq|eq <;> rw [eq] at m <;>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert m <;> decide
  have oa := (axis_present three free a).resolve_left lost
  have ev : active s (n+1) e := by
    by_contra bad
    have alt : moves s n = {a,e,opp d} := by
      rcases old with eq|eq
      · have side : sides a d (opp e) := by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
        have step := keepEnd102S side (s:=s) (n:=n) (by rw [(opp_facts e).2,eq]) prior
        rw [(opp_facts e).2] at step
        exact False.elim (bad (step.resolve_left lost))
      exact eq
    have priorThree : (moves s n).card = 3 := by
      rw [alt]
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
    obtain ⟨i,x,y⟩ := shared102S s n prior priorThree
    have m : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,x⟩
    rw [alt,mem_insert,mem_insert,mem_singleton] at m
    have on : active s (n+1) (opp d) := by
      rcases m with rfl|rfl|rfl
      · exact False.elim (lost y)
      · exact False.elim (bad y)
      exact y
    have oe := (axis_present three free e).resolve_left bad
    have side : sides (opp a) (opp d) e := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have now := precise102S three oa on oe (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
    exact absent (oldEnd102S side now prior)
  have on : active s (n+1) (opp d) := by
    rcases axis_present three free d with z|z
    · have side : sides (opp a) e (opp d) := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
      have now := precise102S three oa ev z (by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
      exact False.elim (absent (oldEnd102S side (by rw [(opp_facts d).2,now]) prior))
    exact z
  have now := precise102S three on oa ev (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
  have side : sides (opp d) (opp a) (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have prev := oldEnd102S side (by rw [(opp_facts e).2,now]) prior
  have ex : opp d ∈ moves s n := mem_filter.mpr ⟨mem_univ _,prev⟩
  refine ⟨old.resolve_left ?_,now⟩
  intro impossible
  rw [impossible] at ex
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert ex <;> decide

#print axioms turnCase102S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Alternate103S.lean

```lean
import Tile102S
import Overlap103S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem silentAlt103S (h : sides d a e) (eq : moves s n = {a,e,opp d}) :
    H s n d + H s n (opp a) + H s n (opp e) + 4 ≤ 2*(n:ℤ) + 3*bonus a := by
  have shape : d ≠ opp a ∧ d ≠ opp e ∧ opp a ≠ opp e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have off : ∀ i ∈ ({d,opp a,opp e} : Finset D), ¬active s n i := by
    intro i mi live
    have m : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,live⟩
    rw [eq] at m
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert mi m <;> fin_cases i <;> decide
  have price := silentMass93 _ (s:=s) (n:=n) (by
    intro v m
    simp [origin,nbrs] at m
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> rcases m with rfl|rfl|rfl <;> decide) off
  obtain ⟨x,y,z⟩ := shape
  simp [mass,x,y,z] at price
  obtain ⟨b,_,_,u,w,_⟩ := sign_pattern h
  have l := bonus_upper s n (opp a)
  have r := bonus_upper s n (opp e)
  have q := bonus_upper s n d
  omega

/-- A changing middle direction from a consecutive triple to the
alternating triple requires negative total excess even after adding
the angular slack of the middle face. -/
theorem oneWay103S (h : sides d a e) (off : ¬active s n (opp d))
    (eq : moves s (n+1) = {a,e,opp d}) :
    high s (n+1) - 4*((n+1:ℕ):ℤ) +
      (H s (n+1) a + H s (n+1) e - H s (n+1) d) + 3 ≤ bonus a := by
  have quiet := silentAlt103S h eq
  have price := alternating102S h eq (show n ≤ n+1 by omega) off
  have loss := positiveLoss96 s n (n+1)
  unfold active at off
  rw [side_high s (n+1) h]
  omega

theorem fixedNext103S (h : sides d a e) (eq : moves s n = {a,d,e})
    (prior : ∀ k < n+1, ¬splitAt s k)
    (three : (moves s (n+1)).card = 3) (free : ¬splitAt s (n+1))
    (width : 0 ≤ high s n - 4*(n:ℤ) + (H s n a + H s n e - H s n d)) :
    moves s (n+1) = {a,d,e} := by
  have old : moves s n = {a,d,e} ∨ moves s n = {a,e,opp d} := Or.inl eq
  have act : active s (n+1) a := by
    by_contra lost
    have bad := (turnCase102S h old prior three free lost).1
    rw [eq] at bad
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert bad <;> decide
  have side : sides d e a :=
    h.elim (fun z => Or.inr ⟨z.2,z.1⟩) (fun z => Or.inl ⟨z.2,z.1⟩)
  have flip : moves s n = {e,d,a} := by rw [eq]; ext; simp; tauto
  have other : active s (n+1) e := by
    by_contra lost
    have bad := (turnCase102S side (Or.inl flip) prior three free lost).1
    rw [flip] at bad
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert bad <;> decide
  refine (centre102S h act other three free).resolve_right ?_
  intro alt
  have off : ¬active s n (opp d) := by
    intro x
    have m : opp d ∈ moves s n := mem_filter.mpr ⟨mem_univ _,x⟩
    rw [eq] at m
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert m <;> decide
  have price := oneWay103S h off alt
  have count := before_split s n (fun j l => prior j (by omega))
  have rise := high_step s n
  have da := height_change s n d
  have x : a ∈ moves s n ∧ e ∈ moves s n := by rw [eq]; simp
  have y := (mem_filter.mp x.1).2
  have z := (mem_filter.mp x.2).2
  obtain ⟨ba,_,_,_,_,sg⟩ := sign_pattern h
  unfold active at y z
  omega

#print axioms fixedNext103S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Freeze103S.lean

```lean
import Alternate103S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


noncomputable def angle103S (s : Strategy) (n : ℕ) (d a e : D) : ℤ :=
  high s n - 4*(n:ℤ) + (H s n a + H s n e - H s n d)

theorem angleNext103S (eq : moves s n = {a,d,e})
    (three : (moves s n).card = 3) :
    angle103S s n d a e ≤ angle103S s (n+1) d a e := by
  have x : a ∈ moves s n ∧ e ∈ moves s n := by rw [eq]; simp
  have y := (mem_filter.mp x.1).2
  have z := (mem_filter.mp x.2).2
  have q := height_change s n d
  have rise := high_step s n
  unfold active at y z
  unfold angle103S
  omega

/-- Nonnegative angular excess is enough to keep the entire triple
unchanged as long as there is no split and no fourth mover. -/
theorem freeze103S (h : sides d a e) (eq : moves s u = {a,d,e}) (un : u ≤ n)
    (start : 0 ≤ angle103S s u d a e)
    (prior : ∀ k ≤ n, ¬splitAt s k)
    (three : ∀ j, u ≤ j → j ≤ n → (moves s j).card=3) :
    moves s n = {a,d,e} ∧ angle103S s u d a e ≤ angle103S s n d a e := by
  induction n,un using Nat.le_induction with
  | base => exact ⟨eq,le_rfl⟩
  | succ n un ih =>
    obtain ⟨old,w⟩ := ih (fun j l => prior j (by omega)) (fun j l r => three j l (by omega))
    exact ⟨fixedNext103S h old (fun j p => prior j p.le)
      (three _ (by omega) le_rfl) (prior n.succ le_rfl) (start.trans w),
      w.trans (angleNext103S old (three n un (by omega)))⟩

/-- The first three-mover block has constant directions, regardless
of the length of the block or the subsequent play. -/
theorem firstFreeze103S (h : sides d a e) (eq : moves s u = {a,d,e}) (un : u ≤ n)
    (f : priorFour93 s u)
    (prior : ∀ k ≤ n, ¬splitAt s k)
    (three : ∀ j, u ≤ j → j ≤ n → (moves s j).card=3) :
    moves s n = {a,d,e} ∧ 2 ≤ angle103S s n d a e := by
  have start := firstThree101S f (show (moves s u).card < 4 by
    have := three u le_rfl un; omega)
  have width := angular103S s u h
  obtain ⟨_,be,_,_,_,sign⟩ := sign_pattern h
  have lo : 2 ≤ angle103S s u d a e := by unfold angle103S; omega
  obtain ⟨x,y⟩ := freeze103S h eq un (by omega) prior three
  exact ⟨x,lo.trans y⟩

#print axioms firstFreeze103S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Threshold106.lean

```lean
import Peak106
import Freeze103S

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- The reserve beyond the width of the chosen axis. -/
noncomputable def margin106 (s : Strategy) (n : ℕ) (d : D) : ℤ :=
  2*surplusH s n - span s n d

theorem marginStep106 (s : Strategy) (n : ℕ) (d : D)
    (prior : ∀ k ≤ n, ¬splitAt s k) :
    (4 ≤ (moves s n).card ∧ margin106 s n d ≤ margin106 s (n+1) d) ∨
    ((moves s n).card = 3 ∧ margin106 s n d = margin106 s (n+1) d + 1) := by
  have count := before_split s n (fun i e => prior i e.le)
  have step := high_step s n
  have x := height_change s n d
  have y := height_change s n (opp d)
  unfold margin106 surplusH span
  rcases count.eq_or_lt with three|big
  · right
    have present := axis_present three.symm (prior n le_rfl) d
    have clean : ¬(active s n d ∧ active s n (opp d)) := fun h =>
      prior n le_rfl ⟨three.symm,d,h⟩
    have a := height_mono s d (Nat.le_succ n)
    have b := height_mono s (opp d) (Nat.le_succ n)
    change H s n d ≤ H s (n+1) d at a
    change H s n (opp d) ≤ H s (n+1) (opp d) at b
    unfold active at present clean
    omega
  left
  omega

theorem positive106 (p : priorFour93 s n) (pos : 1 ≤ n) (d : D) :
    2 ≤ margin106 s n d := by
  have q := fourHigh93 p pos
  have h := height_rate s n d
  have k := height_rate s n (opp d)
  unfold margin106 surplusH span
  omega

structure Threshold106 (s : Strategy) (n : ℕ) (d : D) : Prop where
  pos : 1 ≤ n
  clean : ∀ k ≤ n, ¬splitAt s k
  triple : (moves s n).card = 3
  positive : ∀ j, 1 ≤ j → j ≤ n → ∀ i, 1 ≤ margin106 s j i
  thin : margin106 s n d = 1
  cross : margin106 s (n+1) d = 0

theorem threshold106 (m : ℕ) (win : Contained (play s m)) :
    ∃ n d, n < m ∧ Threshold106 s n d := by
  classical
  obtain ⟨x,xm,sp⟩ := split_necessary win
  have ex : ∃ t, splitAt s t := ⟨x,sp⟩
  let t := Nat.find ex
  have tm : t < m := (Nat.find_min' ex sp).trans_lt xm
  have pre : ∀ j < t, ¬splitAt s j := fun _ h => Nat.find_min ex h
  obtain ⟨a,b,c,p⟩ := orient (show splitAt s t from Nat.find_spec ex)
  let r := lastIdle s t (opp a)
  have pos : 1 ≤ r := middle_positive p
  have rt : r < t := (run_order p pre).2.trans_le (idle_bounds s t a).1
  have cap := peak106 p pre (show r = lastIdle s t (opp a) from rfl)
  have charge := bank93 s t
  have spare := sparePos94 s t
  have able : ∃ j, 1 ≤ j ∧ ∃ d, margin106 s j d ≤ 0 := by
    refine ⟨r,pos,?_⟩
    dsimp only at cap
    unfold margin106
    rcases cap with h|h
    · exact ⟨a,by omega⟩
    exact ⟨c,by omega⟩
  have small : Nat.find able ≤ r := by
    apply Nat.find_min' able
    refine ⟨pos,?_⟩
    dsimp only at cap
    unfold margin106
    rcases cap with h|h
    · exact ⟨a,by omega⟩
    exact ⟨c,by omega⟩
  obtain ⟨jpos,d,now⟩ := Nat.find_spec able
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find able ≠ 0 by omega)
  rw [hn] at now
  change margin106 s (n+1) d ≤ 0 at now
  have clear : ∀ k ≤ n, ¬splitAt s k := fun k l => pre k (by omega)
  have prior (j : ℕ) (l : 1 ≤ j) (h : j ≤ n) (i : D) : 1 ≤ margin106 s j i :=
    lt_of_not_ge (fun b => Nat.find_min able (show j < Nat.find able by omega) ⟨l,i,b⟩)
  have pn : 1 ≤ n := by
    by_contra! bad
    have f : priorFour93 s (n+1) := by
      intro i hi
      have h : i=0 := by omega
      rw [h]
      exact le_trans (by decide) (initial s)
    have := positive106 f (by omega) d
    omega
  have prev := prior n pn le_rfl d
  have g := marginStep106 s n d clear
  exact ⟨n,d,by omega,pn,clear,by omega,prior,by omega,by omega⟩

#print axioms marginStep106
#print axioms threshold106


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Reserve107.lean

```lean
import Threshold106

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {i : D} {z w : ℕ}

noncomputable def lag107 (s : Strategy) (t : ℕ) (i : D) : ℤ :=
  2*(t:ℤ) - span s t i

theorem lagMono107 (s : Strategy) (i : D) (tz : t ≤ z) :
    lag107 s t i ≤ lag107 s z i := by
  have x := rate_from s i tz
  have y := rate_from s (opp i) tz
  unfold lag107 span
  omega

theorem reserve107 (s : Strategy) (i : D) (tz : t ≤ z)
    (clear : ∀ k < z, ¬splitAt s k) :
    margin106 s t i + (surplusH s z - surplusH s t) ≤
      margin106 s z i + ((z:ℤ) - t) := by
  induction z,tz using Nat.le_induction with
  | base => omega
  | succ k h ih =>
    have prev := ih (fun j l => clear j (by omega))
    have ep := marginStep106 s k i (fun j l => clear j (by omega))
    have x := height_change s k i
    have y := height_change s k (opp i)
    have step := high_step s k
    change _ + (surplusH s (k+1) - _) ≤ margin106 s (k+1) i + (((k+1:ℕ):ℤ)-t)
    unfold margin106 surplusH span at ep prev ⊢
    omega

theorem clock107 (p : Threshold106 s z i) (tz : t ≤ z) :
    lag107 s t i + 2*(high s t - 4*(t:ℤ)) - 1 +
      (surplusH s z - surplusH s t) ≤ (z:ℤ) - t := by
  have h := reserve107 s i tz (fun k l => p.clean k l.le)
  rw [p.thin] at h
  unfold lag107
  unfold margin106 surplusH at h
  unfold surplusH
  omega

theorem firstClock107 (p : Threshold106 s z i) (tz : t ≤ z)
    (prior : priorFour93 s t) (small : (moves s t).card < 4) :
    lag107 s t i + 5 + (surplusH s z - surplusH s t) ≤ (z:ℤ) - t ∧
    surplusH s t ≤ surplusH s z ∧ t+5 ≤ z := by
  have x := firstThree101S prior small
  have y := clock107 p tz
  have q := over_span (s:=s) tz 3
    (fun k _ l => before_split s k (fun j b => p.clean j (by omega)))
  have u := height_rate s t i
  have v := height_rate s t (opp i)
  unfold lag107 span surplusH at *
  omega

theorem getGate107 (p : Threshold106 s z i) :
    ∃ k t d a e, t+5 ≤ z ∧ Gate94 s k t d a e := by
  classical
  have ex : ∃ j, (moves s j).card < 4 := ⟨z,by rw [p.triple]; decide⟩
  let t := Nat.find ex
  have tz : t ≤ z := Nat.find_min' ex (by rw [p.triple]; decide)
  have sm : (moves s t).card < 4 := Nat.find_spec ex
  have prior : priorFour93 s t := fun j l => le_of_not_gt (Nat.find_min ex l)
  obtain ⟨k,d,a,e,g⟩ := gate94 prior sm
  exact ⟨k,t,d,a,e,(firstClock107 p tz prior sm).2.2,g⟩

#print axioms getGate107



end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Short107.lean

```lean
import Reserve107

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {i : D} {z w : ℕ}

/-- A short lateral reach on d limits the time left, up to growth of e. -/
theorem shortC107 (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (now : active s v d)
    (short : Short97O s v z d a e) :
    (z:ℤ) - v + score94 s k d a e + 1 + lag107 s k a +
      2*(credit s k univ - 3 + spare94 s v) ≤
      lag107 s k d + (H s (z+1) e - H s k e) := by
  have bill := wingLoad96 h big kv run miss
  have f := height_run (s:=s) (d:=d) kv.le (fun j l r => (run j l r).1)
  have x := h.leftOff
  have y := rate_from s a (show k+1 ≤ v+1 by omega)
  have sg : sgn d = 2*bonus d - 1 := by fin_cases d <;> decide
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern h.shape
  unfold active at now x
  unfold Short97O at short
  unfold tick94 span at bill
  rw [sg] at short
  rw [ba] at bill
  unfold score94 lag107 span
  rcases alt with l|l <;> rw [l] at bill short ⊢ <;> omega

theorem shortD107 (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kw : k < w) (three : threeHeld96 s k w d e) (off : ¬active s w d)
    (back : active s w (opp a)) (short : Short97O s w z (opp a) (opp d) e) :
    (z:ℤ) - w + score94 s k d a e + 1 + 2*loss94 s k w + tick94 w a ≤
    (w:ℤ) - k + H s k (opp a) - H s w (opp a) + (H s (z+1) e - H s k e) := by
  have cargo := widthCargo99S h kw big three off back
  have lag := rate_from s a (show k+1 ≤ w+1 by omega)
  have cap := rate_from s (opp d) (show k ≤ w+1 by omega)
  have x := h.leftOff
  have sg : sgn (opp a) = 2*bonus (opp a) - 1 := by fin_cases a <;> decide
  obtain ⟨ba,_,_,bg,_,alt⟩ := sign_pattern h.shape
  unfold active at x back
  unfold Short97O at short
  rw [sg,bg] at short
  unfold tick94 span at cargo
  unfold score94 tick94
  rw [ba] at cargo ⊢
  rcases alt with l|l <;> rw [l] at cargo short ⊢ <;> omega

#print axioms shortC107
#print axioms shortD107


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Charge107.lean

```lean
import Short107

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {i : D} {z w : ℕ}

theorem minimal107 (p : Threshold106 s z i) (j : D) :
    span s z j ≤ span s z i := by
  have x := p.positive z p.pos le_rfl j
  have y := p.thin
  unfold margin106 at x y
  omega

theorem earlyClock107 (p : Threshold106 s z i) (g : Gate94 s k t d a e) (tz : t ≤ z) :
    lag107 s t i + 5 + (surplusH s z - surplusH s t) ≤ (z:ℤ) - t := by
  have sm : (moves s t).card < 4 := by
    have bound (x y z : D) : ({x,y,z} : Finset D).card < 4 := by
      have u := card_insert_le x ({y,z} : Finset D)
      have v := card_insert_le y ({z} : Finset D)
      simp only [card_singleton] at v
      omega
    rcases g.final with h|h <;> rw [h] <;> exact bound _ _ _
  exact (firstClock107 p tz g.prior sm).1

theorem charge107 {y : ℕ} (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (tz : t ≤ z) (off : ¬active s w d)
    (shortC : Short97O s v y d a e) (shortD : Short97O s w y (opp a) (opp d) e) :
    7 + 2*(credit s t univ - 3) + (surplusH s z - surplusH s t) - ((z:ℤ)-y) ≤
      (H s (y+1) e - H s k e) + (H s t e - H s k e) := by
  have b := tr.old
  have g := b.gate
  have kv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have wt := tr.before
  have kt := kv.trans (vw.trans wt)
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have miss := b.quiet _ le_rfl (by have := b.gap; omega)
  have now := (tr.three v kv.le vw).1
  have c := shortC107 g.old big kv b.held miss now shortC
  have l := shortD107 g.old big (kv.trans vw) tr.three off tr.onWing shortD
  have cost := g.atK
  have spare := sparePos94 s v
  have bank := bank93 s k
  have loss := positiveLoss96 s k w
  have tick : 0 ≤ tick94 w a := by unfold tick94; omega
  have clk := earlyClock107 p g tz
  have mono := height_mono s e kt.le
  have way : lag107 s t i = lag107 s t d ∨ lag107 s t i = lag107 s t a ∨
      lag107 s t i = lag107 s t e := by
    have side := g.old.shape
    have eq : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
    unfold lag107 span
    rcases eq with h|h|h|h|h|h <;> rw [h] <;>
      simp only [(opp_facts d).2,(opp_facts a).2,(opp_facts e).2,add_comm,or_true,true_or]
  rcases way with cc|aa|ee
  · have w₁ := lagMono107 s d kt.le
    have x := height_rate s k a
    have y := height_rate s k (opp a)
    unfold lag107 span at c
    unfold lag107 span at w₁ cc clk
    omega
  · have x := height_rate s t a
    have y := height_rate s k (opp a)
    have rr := rate_from s (opp a) wt.le
    unfold lag107 span at aa clk
    omega
  have x := height_rate s k e
  have y := height_rate s t (opp e)
  have rr := height_mono s (opp a) (kv.trans vw).le
  unfold lag107 span at ee clk
  omega

#print axioms charge107


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Debit108Q.lean

```lean
import Rim100S

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

/-- A last pause (or the initial date) allows us to reserve
the corresponding support's mass in any later front bound. -/
theorem debit108Q {T : Finset D} (jk : j ≤ k)
    (off : j=0 ∨ ¬active s (j-1) i) (mem : i ∈ T)
    (small : (univ \ T.erase i).card ≤ 2) :
    3 + M s j i ≤ credit s k (T.erase i) := by
  rcases off with rfl|off
  · rw [show M s 0 i = 0 from (peak_zero _ s).trans (origin_val i).1,add_zero]
    exact (initial_credit s small).trans (credit_mono s _ jk)
  by_cases zero : j=0
  · subst j
    rw [show M s 0 i = 0 from (peak_zero _ s).trans (origin_val i).1,add_zero]
    exact (initial_credit s small).trans (credit_mono s _ jk)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
  change ¬active s u i at off
  have sub : univ \ T ⊆ univ \ T.erase i :=
    sdiff_subset_sdiff (Subset.refl _) (erase_subset _ _)
  have old : 3 ≤ credit s u T :=
    (initial_credit s ((card_le_card sub).trans small)).trans (credit_mono s _ (Nat.zero_le _))
  have eq : front s u (T.erase i) = front s u T := by
    apply restricted (erase_subset _ _)
    intro x hx a
    exact mem_erase.mpr ⟨fun t => off (t ▸ a),hx⟩
  have ms : mass s u (T.erase i) = mass s u T - M s u i := sum_erase_eq_sub mem
  apply le_trans _ (credit_mono s (T.erase i) (show u ≤ k by omega))
  change _ ≤ credit s u (T.erase i)
  unfold credit at old ⊢
  rw [eq,ms,stationary off]
  omega

theorem debitOne108Q (jk : j ≤ k) (off : j=0 ∨ ¬active s (j-1) i) :
    mass s k univ - (k:ℤ) + 2 ≤
      ((front s k (univ.erase i)).card:ℤ) + (M s k i - M s j i) := by
  have z := debit108Q jk off (mem_univ i) (by fin_cases i <;> decide)
  have ms : mass s k (univ.erase i) = mass s k univ - M s k i :=
    sum_erase_eq_sub (mem_univ i)
  have c := seen_le s k
  unfold credit at z
  omega

theorem debitTwo108Q (h : sides d a e) (jk : j ≤ k)
    (off : j=0 ∨ ¬active s (j-1) (opp e)) :
    mass s k univ - (k:ℤ) + 2 ≤
      ((front s k ((univ.erase (opp d)).erase (opp e))).card:ℤ) +
      M s k (opp d) + (M s k (opp e) - M s j (opp e)) := by
  have mem : opp e ∈ univ.erase (opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have z := debit108Q jk off mem (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
  have l : mass s k (univ.erase (opp d)) = mass s k univ - M s k (opp d) :=
    sum_erase_eq_sub (mem_univ (opp d))
  have r : mass s k ((univ.erase (opp d)).erase (opp e)) =
      mass s k (univ.erase (opp d)) - M s k (opp e) := sum_erase_eq_sub mem
  have c := seen_le s k
  unfold credit at z
  omega

/-- Front gains pay at most every other turn. -/
theorem gain108Q (jk : j ≤ k) (onI : active s k i) :
    2*(M s k i - M s j i) ≤ (k:ℤ) - j + 1 - tick94 k i := by
  have r := rate_from s i jk
  have b := bonus_upper s j i
  have x := active_mass onI
  unfold tick94
  rcases (show bonus i = 0 ∨ bonus i = 1 by fin_cases i <;> decide) with l|l <;>
    rw [l] at x b ⊢ <;> omega

#print axioms debitTwo108Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Corner108Q.lean

```lean
import Rim100S

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

theorem cornerOne108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e) :
    (front s k {opp a}).card ≤ 1 := by
  have side : sides (opp a) (opp d) e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have old : H s k (opp d) < H s (k+1) (opp d) := h.single
  refine card_le_one.mpr fun p m q n => meet96O side m n ?_ ?_
  · have := (top95O (cornerTouch100S h eq m).1).1
    omega
  · have := (top95O (cornerTouch100S h eq n).1).1
    omega

theorem forkDirections108Q (h : Fork94 s k d a e) (i : D)
    (onI : active s k i) :
    i=d ∨ i=opp d ∨ i=opp a ∨ i=opp e := by
  have old : i≠a ∧ i≠e := ⟨fun p => h.leftOff (p ▸ onI),fun p => h.rightOff (p ▸ onI)⟩
  revert old
  rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide

/-- At a saturated D corner, removing C leaves only the two
adjacent faces G and B. Count by the coordinate on axis A. -/
theorem cutC108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e) :
    2*((front s k (univ.erase d)).card:ℤ) ≤ span s k a + 3 := by
  have sub : front s k (univ.erase d) ⊆ front s k {opp d,opp e} := by
    intro p m
    obtain ⟨mb,i,mi,pi⟩ := mem_filter.mp m
    rcases forkDirections108Q h i (active_iff.mpr ⟨p,mb,pi⟩) with z|z|z|z
    · exact False.elim ((mem_erase.mp mi).1 z)
    · exact mem_filter.mpr ⟨mb,i,by simp [z],pi⟩
    · subst i
      have q := (cornerTouch100S h eq (mem_filter.mpr ⟨mb,_,mem_singleton_self _,pi⟩)).1
      exact mem_filter.mpr ⟨mb,_,mem_insert_self _ _,(past_active _ q).2⟩
    exact mem_filter.mpr ⟨mb,i,by simp [z],pi⟩
  have side : sides (opp d) (opp e) (opp a) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have n := card_le_card sub
  have x := height_change s k (opp a)
  have flip : opp (opp a) = a := (opp_facts _).2
  unfold span
  by_cases p : H s k a % 2 = (k:ℤ)%2
  · have l := trimPair95 (s:=s) (v:=k) side (by rw [flip]; exact h.leftOff)
      (by rw [flip]; exact p)
    rw [flip] at l
    omega
  have l := proj_card s k side
  rw [flip,stationary h.leftOff] at l
  have lo : 2*M s k a - bonus a ≤ H s k a := short_step _ _ _
  have up : 2*M s (k+1) (opp a) - bonus (opp a) ≤ H s (k+1) (opp a) := short_step _ _ _
  have b : bonus a + bonus (opp a) = 1 := by fin_cases a <;> decide
  have par := move_parity h.outerL
  omega

theorem cutG108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e) :
    ((front s k (univ.erase (opp d))).card:ℤ) ≤
      (front s k {d}).card + (front s k {opp e}).card + (1:ℤ) := by
  have sub : front s k (univ.erase (opp d)) ⊆
      front s k {d} ∪ front s k {opp e} ∪ front s k {opp a} := by
    intro p m
    obtain ⟨mb,i,mi,pi⟩ := mem_filter.mp m
    rcases forkDirections108Q h i (active_iff.mpr ⟨p,mb,pi⟩) with z|z|z|z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mb,i,mem_singleton.mpr z,pi⟩))
    · exact False.elim ((mem_erase.mp mi).1 z)
    · exact mem_union_right _ (mem_filter.mpr ⟨mb,i,mem_singleton.mpr z,pi⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mb,i,mem_singleton.mpr z,pi⟩))
  have l := (card_le_card sub).trans (card_union_le _ _)
  have w := card_union_le (front s k {d}) (front s k {opp e})
  have x := cornerOne108Q h eq
  omega

theorem cutBG108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e) :
    ((front s k ((univ.erase (opp d)).erase (opp e))).card:ℤ) ≤
      ((front s k {d}).card:ℤ) + 1 := by
  have sub : front s k ((univ.erase (opp d)).erase (opp e)) ⊆
      front s k {d} ∪ front s k {opp a} := by
    intro p m
    obtain ⟨mb,i,mi,pi⟩ := mem_filter.mp m
    rcases forkDirections108Q h i (active_iff.mpr ⟨p,mb,pi⟩) with z|z|z|z
    · exact mem_union_left _ (mem_filter.mpr ⟨mb,i,mem_singleton.mpr z,pi⟩)
    · exact False.elim ((mem_erase.mp (mem_erase.mp mi).2).1 z)
    · exact mem_union_right _ (mem_filter.mpr ⟨mb,i,mem_singleton.mpr z,pi⟩)
    exact False.elim ((mem_erase.mp mi).1 z)
  have l := (card_le_card sub).trans (card_union_le _ _)
  have x := cornerOne108Q h eq
  omega

#print axioms cutC108Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tariff108Q.lean

```lean
import Debit108Q
import Corner108Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

/-- This length is the loss on axis A plus the accumulated
excess over four movers, leaving one for the opening. -/
noncomputable def window108Q (s : Strategy) (k : ℕ) (a : D) : ℤ :=
  2*(k:ℤ) - span s k a + (high s k - 4*(k:ℤ)) - 1

/-- There is one more step in the bound at the first A pause. -/
theorem tariffC108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e)
    (jk : j ≤ k) (off : j=0 ∨ ¬active s (j-1) d) :
    window108Q s k a ≤ (k:ℤ)-j ∧
    (H s k a % 2 = (k:ℤ)%2 → window108Q s k a < (k:ℤ)-j) := by
  have bill := debitOne108Q jk off
  have gain := gain108Q jk h.middle
  have cap := cutC108Q h eq
  have x := active_mass h.middle
  have y := active_mass h.single
  have z := active_mass h.outerL
  have w := active_mass h.outerR
  have ax := bonus_upper s k a
  have ex := bonus_upper s k e
  rw [side_mass s k h.shape] at bill
  unfold window108Q
  rw [side_high s k h.shape]
  obtain ⟨ba,be,bg,bd,bb,alt⟩ := sign_pattern h.shape
  rw [ba] at ax
  rw [be] at ex
  rw [bg] at y
  rw [bd] at z
  rw [bb] at w
  unfold tick94 at gain
  rcases alt with p|p <;> rw [p] at x y z w ax ex gain <;> omega

/-- A B pause is charged on the four directions other than B and G.
The saturated D corner costs only a singleton. -/
theorem tariffB108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e)
    (big : 4*(k:ℤ)+1 ≤ high s k)
    (lag : span s k a < 2*(k:ℤ))
    (jk : j ≤ k) (off : j=0 ∨ ¬active s (j-1) (opp e)) :
    window108Q s k a + 2 ≤ (k:ℤ)-j := by
  have bill := debitTwo108Q h.shape jk off
  have gain := gain108Q jk h.outerR
  have cap := cutBG108Q h eq
  have mass₀ := forkKick94 h big
  have g := active_mass h.single
  have c := faceWidth94 s k h.shape
  have old := h.leftOff
  have still := h.rightOff
  have up := bonus_upper s k e
  have b := height_rate s k (opp e)
  have ad := height_rate s k (opp a)
  have aa := height_rate s k a
  unfold window108Q
  unfold span at lag ⊢
  rw [side_high s k h.shape]
  unfold active at old still
  unfold tick94 at mass₀ gain
  obtain ⟨ba,be,bg,_,bb,alt⟩ := sign_pattern h.shape
  rw [be] at up
  rw [bg] at g
  rw [ba] at mass₀
  rw [bb] at gain
  rcases alt with p|p <;> rw [p] at up g c gain mass₀ <;> omega

/-- On deleting G, only C, B and one point on D remain. -/
theorem tariffG108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e)
    (big : 4*(k:ℤ)+1 ≤ high s k)
    (lag : span s k a < 2*(k:ℤ))
    (jk : j ≤ k) (off : j=0 ∨ ¬active s (j-1) (opp d)) :
    window108Q s k a < (k:ℤ)-j := by
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have bill := debitOne108Q jk off
  have gain := gain108Q jk h.single
  have cap := cutG108Q h eq
  have mass₀ := forkKick94 h big
  have c := faceWidth94 s k h.shape
  have b := faceWidth94 s k side
  have g := height_change s k (opp d)
  have old := h.leftOff
  have still := h.rightOff
  have up := bonus_upper s k e
  unfold window108Q
  unfold span at lag ⊢
  rw [side_high s k h.shape]
  unfold active at old still
  unfold tick94 at mass₀ gain
  obtain ⟨ba,be,bg,_,bb,alt⟩ := sign_pattern h.shape
  rw [be] at up
  rw [bg] at gain
  rw [ba] at mass₀
  rw [bb] at b
  rcases alt with p|p <;> rw [p] at up c b gain mass₀ <;> omega

#print axioms tariffC108Q
#print axioms tariffB108Q
#print axioms tariffG108Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Run108Q.lean

```lean
import Tariff108Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

theorem windowMin108Q (s : Strategy) (k : ℕ) (a : D)
    (big : 4*(k:ℤ)+1 ≤ high s k) :
    0 ≤ window108Q s k a ∧
    (window108Q s k a = 0 → H s k a = (k:ℤ) ∧ H s k (opp a) = (k:ℤ)) := by
  have l := height_rate s k a
  have r := height_rate s k (opp a)
  unfold window108Q span
  omega

/-- Advancing B, C, G increases the window by at least one per step.
Any growth of E counts a second time. -/
theorem windowRate108Q (h : sides d a e) (jk : j ≤ k)
    (run : ∀ i, j ≤ i → i < k →
      active s i d ∧ active s i (opp d) ∧ active s i (opp e)) :
    window108Q s k a = window108Q s j a + (k:ℤ) - j + (H s k e - H s j e) := by
  have x := height_run (s:=s) (d:=d) jk (fun i l r => (run i l r).1)
  have y := height_run (s:=s) (d:=opp d) jk (fun i l r => (run i l r).2.1)
  have z := height_run (s:=s) (d:=opp e) jk (fun i l r => (run i l r).2.2)
  unfold window108Q span
  rw [side_high s k h,side_high s j h]
  omega

/-- The exact suffix starts strictly after the first turn. B and G
were already active on the immediately preceding turn. -/
theorem suffix108Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e)
    (big : 4*(k:ℤ)+1 ≤ high s k) (lag : span s k a < 2*(k:ℤ)) :
    ∃ m, 2 ≤ m ∧ m ≤ k ∧ window108Q s k a = (k:ℤ) - m ∧
      active s (m-1) (opp d) ∧ active s (m-1) (opp e) ∧
      ∀ i, m ≤ i → i < k → active s i d ∧ active s i (opp d) ∧ active s i (opp e) := by
  have x := tariffB108Q h eq big lag (Nat.zero_le k) (.inl rfl)
  have y := (windowMin108Q s k a big).1
  let m := ((k:ℤ) - window108Q s k a).toNat
  have bound : 2 ≤ m ∧ m ≤ k ∧ window108Q s k a = (k:ℤ) - m := by
    unfold m
    omega
  have g (i : ℕ) (l : m ≤ i+1) (r : i < k) : active s i (opp d) := by
    by_contra bad
    have := tariffG108Q h eq big lag (j:=i+1) r (.inr bad)
    omega
  have b (i : ℕ) (l : m ≤ i+1) (r : i < k) : active s i (opp e) := by
    by_contra bad
    have := tariffB108Q h eq big lag (j:=i+1) r (.inr bad)
    omega
  refine ⟨m,bound.1,bound.2.1,bound.2.2,g _ (by omega) (by omega),b _ (by omega) (by omega),?_⟩
  intro i l r
  refine ⟨?_,g i (by omega) r,b i (by omega) r⟩
  by_contra bad
  have := (tariffC108Q h eq (j:=i+1) r (.inr bad)).1
  omega

theorem windowStart108Q (h : sides d a e) (prior : priorFour93 s k)
    (m0 : 2 ≤ m) (mk : m ≤ k) (cost : window108Q s k a = (k:ℤ) - m)
    (g : active s (m-1) (opp d)) (b : active s (m-1) (opp e))
    (run : ∀ i, m ≤ i → i < k → active s i d ∧ active s i (opp d) ∧ active s i (opp e)) :
    H s m a = (m:ℤ) ∧ H s m (opp a) = (m:ℤ) ∧ H s k e = H s m e ∧
    ¬ active s (m-1) d := by
  have big (j : ℕ) (a : 1 ≤ j) (b : j ≤ k) : 4*(j:ℤ)+1 ≤ high s j :=
    fourHigh93 (s:=s) (n:=j) (fun i l => prior i (by omega)) a
  have z := windowRate108Q h mk run
  have r := height_mono s e mk
  obtain ⟨pos,x⟩ := windowMin108Q s m a (big m (by omega) mk)
  obtain ⟨u,v⟩ := x (by omega)
  refine ⟨u,v,by omega,?_⟩
  intro c
  have earlier := (windowMin108Q s (m-1) a (big _ (by omega) (by omega))).1
  have rate := windowRate108Q (s:=s) h (show m-1 ≤ m by omega)
    (by
      intro i l h
      rw [show i=m-1 by omega]
      exact ⟨c,g,b⟩)
  have price := height_mono s e (show m-1 ≤ m by omega)
  omega

#print axioms suffix108Q
#print axioms windowStart108Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Barrier108Q.lean

```lean
import Run108Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

/-- Any lag on axis A forces at least two units of
clearance from the rim at the opposite wing. -/
theorem strictRim108Q (h : Fork94 s k d a e)
    (prior : priorFour93 s k) (lag : span s k a < 2*(k:ℤ)) :
    H s k (opp a) + 2 ≤ H s k (opp d) + 2*M s k e := by
  by_contra bad
  have eq : H s k (opp a) = H s k (opp d) + 2*M s k e := by
    have r := rim100S s k h.shape
    have p := move_parity h.outerL
    have q := move_parity h.single
    omega
  have pos : 0 < k := by
    have l := h_lo s k a
    have r := h_lo s k (opp a)
    unfold span at lag
    omega
  have big := fourHigh93 prior pos
  obtain ⟨m,two,mk,cost,g,b,run⟩ := suffix108Q h eq big lag
  obtain ⟨x,y,flat,off⟩ := windowStart108Q h.shape prior two mk cost g b run
  have back (j : ℕ) (mj : m ≤ j) (jk : j ≤ k) :=
    backwardRim100S s h.shape jk eq (fun i l r => (run i (by omega) r).2.1)
  have both (j : ℕ) (mj : m ≤ j) (jk : j ≤ k) : H s j (opp a) = (j:ℤ) := by
    have u := (back m le_rfl mk).2.2
    have v := (back j mj jk).2.2
    omega
  have keep (j : ℕ) (mj : m ≤ j) (jk : j ≤ k) : H s j a = (j:ℤ) := by
    induction j,mj using Nat.le_induction with
    | base => exact x
    | succ i mi ih =>
      have old := ih (by omega)
      have ik : i < k := jk
      have step := height_change s i a
      by_cases act : active s i a
      · unfold active at act
        omega
      have e0 : ¬active s i e := by
        have prev := height_mono s e mi
        have next := height_mono s e jk
        unfold active
        omega
      have f : Fork94 s i d a e :=
        ⟨h.shape,(run i mi ik).2.1,(run i mi ik).1,
          by unfold active; rw [both i mi ik.le,both (i+1) (by omega) jk]; omega,
          (run i mi ik).2.2,act,e0⟩
      have strict := (tariffC108Q f (back i mi ik.le).1 mi (.inr off)).2 (by rw [old])
      have rate := windowRate108Q (s:=s) h.shape ik.le
        (fun u l r => run u (by omega) r)
      have row := height_mono s e mi
      omega
  have l := keep k mk le_rfl
  have r := both k mk le_rfl
  unfold span at lag
  omega

theorem activeRim108Q (h : Fork94 s k d a e)
    (prior : priorFour93 s k) (onA : active s (k+1) a) :
    H s k (opp a) + 2 ≤ H s k (opp d) + 2*M s k e := by
  apply strictRim108Q h prior
  have l := height_rate s k a
  have r := height_rate s k (opp a)
  have o := h.leftOff
  have rate := height_mono s a (show k ≤ k+1 by omega)
  have par := move_parity onA
  unfold active at o
  unfold span
  omega

/-- The small non-short alternative of the fixed-wing transfer
cannot occur, independently of the final credit. -/
theorem cargo108Q {u v r w t : ℕ}
    (tr : Transfer98S s u v r w t d a e a e)
    (off : ¬active s w d) (flat : H s (t+1) e = H s u e) :
    3 + (credit s t univ-3) ≤ ((front s w {opp a}).card:ℤ) := by
  by_contra! small
  have g := tr.old.gate
  obtain ⟨eq,width,_⟩ := exactRim100S tr off flat (by omega)
  have early : priorFour93 s u := fun j l => g.prior j (by have := g.gap; omega)
  have bank := bank93 s t
  have := strictRim108Q g.old early (by omega)
  omega

#print axioms strictRim108Q
#print axioms cargo108Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Hold110.lean

```lean
import Charge107
import Barrier108Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {y z : ℕ}

/-- Switching from a consecutive to an alternating triple has to pay
for lost advances of the two original endpoints, even with other
directions joining and leaving arbitrarily often in the interim. -/
theorem turn110 (h : sides b a c) (s : Strategy) (ty : t ≤ y)
    (off : ¬active s t (opp b)) (alt : moves s y = {a,c,opp b}) :
    angle103S s t b a c + 3 - bonus a ≤
      2*((y:ℤ)-t+H s t a-H s y a) + 2*((y:ℤ)-t+H s t c-H s y c) := by
  have x := alternating102S h alt ty off
  have z := silentAlt103S h alt
  have loss := positiveLoss96 s t y
  have l := height_mono s (opp a) ty
  have r := height_mono s (opp c) ty
  unfold angle103S
  rw [side_high s t h]
  omega

structure Hold110 (s : Strategy) (t z : ℕ) (d a e : D) : Prop where
  early : priorFour93 s t
  order : t ≤ z
  hint : sides d a e
  start : moves s t = {a,opp e,opp d}
  pair : ∀ j, t ≤ j → j ≤ z → active s j a ∧ active s j (opp d)
  clear : ∀ j ≤ z, ¬splitAt s j

theorem stable110 (f : Hold110 s t z d a e) (ty : t ≤ y) (yz : y ≤ z)
    (three : (moves s y).card = 3) :
    moves s y = {a,opp e,opp d} := by
  have h : sides (opp e) a (opp d) := by
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have both := f.pair _ ty yz
  refine (centre102S h both.1 both.2 three (f.clear _ yz)).resolve_right ?_
  intro alt
  have off : ¬active s t (opp (opp e)) := by
    intro bad
    have x : opp (opp e) ∈ moves s t := mem_filter.mpr ⟨mem_univ _,bad⟩
    rw [f.start] at x
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert x <;> decide
  have small : (moves s t).card = 3 := by
    rw [f.start]
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have start := (firstFreeze103S h f.start (le_refl t) f.early
    (fun i l => f.clear i (l.trans f.order))
    (by intro j l r; rw [le_antisymm r l]; exact small)).2
  have x := height_run (s:=s) (d:=a) ty (fun j l r => (f.pair j l (by omega)).1)
  have v := height_run (s:=s) (d:=opp d) ty (fun j l r => (f.pair j l (by omega)).2)
  have p := turn110 h s ty off alt
  have b : bonus a ≤ 1 := by fin_cases a <;> decide
  omega

#print axioms stable110


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## End111S.lean

```lean
import Hold110
import Carry102S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z : ℕ}

/-- A previous step silent on the three opposite directions leaves
a bill at every later miss of an endpoint. -/
theorem oldCap111S (h : sides a b c) (zk : z ≤ k) (miss : ¬active s k a)
    (quiet : ¬active s z (opp a) ∧ ¬active s z (opp b) ∧ ¬active s z c) :
    H s z (opp a) + H s z (opp b) + H s z c + 2*loss94 s z k ≤
      H s (k+1) (opp a) + 2*(k:ℤ) - H s k b - H s k (opp c) + 1 := by
  let S : Finset D := {opp a,opp b,c}
  have ne : opp a ≠ opp b ∧ opp a ≠ c ∧ opp b ≠ c := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have bill := bankMiss102S (s:=s) (S:=S) zk (by
    intro d m
    simp only [S,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact quiet.1
    · exact quiet.2.1
    exact quiet.2.2)
  have align : front s k (univ \ S) ⊆ front s k {b,opp c} := by
    intro p m
    obtain ⟨past,d,md,go⟩ := mem_filter.mp m
    have keep := (mem_sdiff.mp md).2
    have dir : d=a ∨ d=b ∨ d=opp c ∨ d∈S := by
      unfold S
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases d <;> decide
    have on : active s k d := active_iff.mpr ⟨p,past,go⟩
    refine mem_filter.mpr ⟨past,d,?_,go⟩
    rw [mem_insert,mem_singleton]
    exact ((dir.resolve_left (fun g => miss (g ▸ on))).imp_right (fun z => z.resolve_right keep))
  have side : sides b (opp c) a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have num := card_le_card align
  have cap := proj_card s k side
  rw [stationary miss] at cap
  have ma := bonus_upper s z (opp a)
  have mb := bonus_upper s z (opp b)
  have mc := bonus_upper s z c
  have b0 := bonus_upper s k b
  have g0 := bonus_upper s k (opp c)
  have d1 : 2*M s (k+1) (opp a) - bonus (opp a) ≤ H s (k+1) (opp a) := short_step _ _ _
  have sm (n) : mass s n S = M s n (opp a) + (M s n (opp b) + M s n c) := by
    simp [mass,S,ne]
  rw [side_mass s k h,sm,sm] at bill
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern h
  omega

/-- At a miss of one endpoint while the other has held,
the previous consecutive triple charges the newly advancing opposite
and every miss of the old centre. -/
theorem endLoss111S (h : sides a b c) (eq : moves s z = {a,b,opp c})
    (zk : z < k) (endRun : ∀ j, z ≤ j → j < k → active s j (opp c))
    (miss : ¬active s k a) :
    extra s z a + 2*loss94 s z k ≤
      H s (k+1) (opp a) - H s z (opp a) + ((k:ℤ)-z+H s z b-H s k b) + 1 ∧
    extra s z a + 2*loss94 s z k ≤ 2*((k:ℤ)-z) := by
  have on (i : D) : active s z i ↔ i=a ∨ i=b ∨ i=opp c := by
    have m : active s z i ↔ i ∈ moves s z := by simp [moves]
    rw [m,eq,mem_insert,mem_insert,mem_singleton]
  have all : ¬active s z (opp a) ∧ ¬active s z (opp b) ∧ ¬active s z c := by
    rw [on,on,on]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have bill := oldCap111S h zk.le miss all
  have endHeight := height_run zk.le endRun
  have prog := rate_from s (opp a) (show z+1 ≤ k+1 by omega)
  have mid := height_mono s b (show z+1 ≤ k by omega)
  have start := (on b).mpr (Or.inr (Or.inl rfl))
  have sum := side_high s z h
  unfold active at all start
  unfold extra
  omega

/-- The first loss of an endpoint needs a final interval of dense growth,
of length at least half of the original off-axis excess minus one.
This allows arbitrary motion of the centre before the first loss. -/
theorem endPrice111S (h : sides a b c) (eq : moves s t = {a,b,opp c})
    (prior : priorFour93 s t) (tk : t < k) (clear : ∀ j < k, ¬splitAt s j)
    (run : ∀ j, t ≤ j → j < k → active s j a ∧ active s j (opp c))
    (miss : ¬active s k a) :
    ∃ z, t ≤ z ∧ z < k ∧ moves s z = {a,b,opp c} ∧
      (∀ j, z < j → j < k → 4 ≤ (moves s j).card) ∧
      extra s t a + 2*loss94 s z k ≤ 2*((k:ℤ)-z) ∧
      extra s t a + 2*loss94 s z k ≤ 2*(surplusH s k - surplusH s z + 1) := by
  let P := (range k).filter fun j => t ≤ j ∧ (moves s j).card = 3
  have hit : t ∈ P := by
    refine mem_filter.mpr ⟨mem_range.mpr tk, le_rfl, ?_⟩
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  let z := P.max' ⟨t,hit⟩
  obtain ⟨m,tz,three⟩ := mem_filter.mp (show z ∈ P from max'_mem _ _)
  have zk := mem_range.mp m
  have dense (j : ℕ) (l : z < j) (u : j < k) : 4 ≤ (moves s j).card := by
    have n := before_split s j (fun i h => clear i (h.trans u))
    by_contra! bad
    have inside : j ∈ P := mem_filter.mpr ⟨mem_range.mpr u,tz.trans l.le,by omega⟩
    exact not_lt_of_ge (show j ≤ z from le_max' _ _ inside) l
  have rel : sides c a (opp b) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have f : Hold110 s t z c a (opp b) :=
    ⟨prior,tz,rel,by rw [(opp_facts _).2,eq],
      fun j l r => run j l (r.trans_lt zk),fun j r => clear j (r.trans_lt zk)⟩
  have atZ := stable110 f tz le_rfl three
  rw [(opp_facts _).2] at atZ
  have price := (endLoss111S h atZ zk (fun j l r => (run j (tz.trans l) r).2) miss).2
  have before := other_axes s a tz (fun i l => clear i (l.trans zk))
  have after := over_span (s:=s) (show z+1 ≤ k by omega) 4 (fun i l r => dense i l r)
  have next := high_step s z
  refine ⟨z,tz,zk,atZ,dense,?_⟩
  unfold extra at price ⊢
  unfold surplusH
  omega

#print axioms endPrice111S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Keep112S.lean

```lean
import End111S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z i : D}

theorem firstMiss112S (side : sides d a e) (eq : moves s t = {a,d,e})
    (early : priorFour93 s t) (tu : t < u) (clear : ∀ j < u, ¬splitAt s j)
    (pair : ∀ j, t ≤ j → j < u → active s j a ∧ active s j e)
    (miss : ¬active s u a) :
    extra s t a ≤ 2*(surplusH s u - surplusH s t + 1) := by
  have rel : sides a d (opp e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨k,tk,ku,_,_,_,bill⟩ := endPrice111S rel (s:=s) (by rw [(opp_facts e).2,eq]) early tu
    clear (by rw [(opp_facts e).2];exact pair) miss
  have extra := positiveLoss96 s k u
  have gain := over_span (s:=s) tk 3
    (fun j _ h => before_split s j (fun l b => clear l (by omega)))
  unfold surplusH at bill ⊢
  omega

/-- As long as the three-mover surplus has gained fewer than half
the initial extra in either endpoint axis minus one, both endpoints
continue at full speed, even across dense intervals. -/
theorem keep112S (side : sides d a e) (eq : moves s t = {a,d,e})
    (early : priorFour93 s t) (clear : ∀ j < n, ¬splitAt s j)
    (budget : 2*(surplusH s n - surplusH s t + 1) < min (extra s t a) (extra s t e)) :
    ∀ j, t ≤ j → j ≤ n → active s j a ∧ active s j e := by
  classical
  by_contra! bad
  obtain ⟨j,l,r,off⟩ := bad
  have ex : ∃ i, t ≤ i ∧ i ≤ n ∧ ¬(active s i a ∧ active s i e) :=
    ⟨j,l,r,fun h => off h.1 h.2⟩
  let u := Nat.find ex
  obtain ⟨tu,un,loss⟩ : t ≤ u ∧ u ≤ n ∧ ¬(active s u a ∧ active s u e) := Nat.find_spec ex
  have pair (i : ℕ) (l : t ≤ i) (r : i < u) : active s i a ∧ active s i e := by
    by_contra fail
    exact Nat.find_min ex r ⟨l,r.le.trans un,fail⟩
  have start : t < u := by
    rcases tu.eq_or_lt with g|g
    · have m : a ∈ moves s t ∧ e ∈ moves s t := by rw [eq];simp
      exact (loss (g ▸ And.intro (mem_filter.mp m.1).2 (mem_filter.mp m.2).2)).elim
    exact g
  have prior (i : ℕ) (h : i < u) : ¬splitAt s i := clear i (h.trans_le un)
  have low : surplusH s u ≤ surplusH s n := by
    have gain := over_span (s:=s) un 3
      (fun j _ h => before_split s j (fun l b => clear l (b.trans h)))
    unfold surplusH
    omega
  by_cases on : active s u a
  · have rel : sides d e a :=
      side.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)
    have flip : moves s t = {e,d,a} := by rw [eq];ext;simp;tauto
    have price := firstMiss112S rel flip early start prior (fun i l r => (pair i l r).symm)
      (fun w => loss ⟨on,w⟩)
    omega
  have price := firstMiss112S side eq early start prior pair on
  omega

theorem hold112S (g : Gate94 s k t d a e) (eq : moves s t = {a,opp e,opp d})
    (tz : t ≤ n) (clear : ∀ j ≤ n, ¬splitAt s j)
    (budget : 2*(surplusH s n - surplusH s t + 1) < min (extra s t a) (extra s t (opp d))) :
    Hold110 s t n d a e := by
  have side : sides (opp e) a (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  exact ⟨g.prior,tz,g.old.shape,eq,keep112S side eq g.prior
    (fun j h => clear j h.le) budget,clear⟩

#print axioms hold112S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tail108.lean

```lean
import Charge107

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {i : D} {z w y : ℕ}

/-- Price at a later observation. The chosen parity supplies one unit
even if neither quiet wing has just stopped on the preceding step. -/
theorem laterMark108 (h : Fork94 s k d a e) (ky : k < y)
    (eq : moves s y = {a,opp e,opp d}) (par : ((y:ℤ)+1-bonus a)%2 = 1)
    (pair : ∀ j, k < j → j < y → active s j a ∧ active s j (opp d)) :
    H s k a + H s k (opp d) + 2*M s y e +
      2*(credit s y univ - 3 + spare94 s y) + 1 ≤ 2*(k:ℤ) := by
  have limit := massEnd100S h.shape eq
  have x := tax93 s y (opp a)
  have z := tax93 s y d
  have left := height_run (s:=s) (d:=a) (show k+1 ≤ y by omega)
    (fun j l r => (pair j l r).1)
  have right := height_run (s:=s) (d:=opp d) (show k+1 ≤ y by omega)
    (fun j l r => (pair j l r).2)
  have base := height_mono s a (show k ≤ k+1 by omega)
  have first := h.single
  unfold active at first
  omega

structure Aligned108 (s : Strategy) (k v r w t y : ℕ) (d a e : D) : Prop where
  tr : Transfer98S s k v r w t d a e a e
  off : ¬active s w d
  ty : t ≤ y
  flat : H s (y+1) e = H s k e
  price : H s k a + H s k (opp d) + 2*M s y e +
    2*(credit s y univ - 3 + spare94 s y) + 1 ≤ 2*(k:ℤ)

theorem alternative108 (p : Threshold106 s z i) (g : Gate94 s k t d a e)
    (tz : t+5 ≤ z) (flat : H s (t+1) e = H s k e)
    (three : ∀ j, t ≤ j → j ≤ z → (moves s j).card = 3) :
    ∃ v r w y, z ≤ y+1 ∧ y ≤ z ∧ Aligned108 s k v r w t y d a e ∧
      (¬Short97O s v y d a e ∨ ¬Short97O s w y (opp a) (opp d) e) := by
  obtain ⟨v,r,u,j,b⟩ := rebound97S g
  obtain ⟨w,tr⟩ := transfer98S b
  obtain ⟨rfl,rfl,off,_⟩ := fixedTurn99S tr flat
  obtain ⟨start,pair⟩ := fixedPair99S g flat
  have side : sides (opp j) u (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have same (n : ℕ) (tn : t ≤ n) (nz : n ≤ z) : moves s n = {u,opp j,opp d} :=
    (firstFreeze103S side start tn g.prior (fun i l => p.clean i (l.trans nz))
      (fun i l h => three i l (h.trans nz))).1
  have select : ∃ y, z ≤ y+1 ∧ y ≤ z ∧ ((y:ℤ)+1-bonus u)%2 = 1 := by
    by_cases ok : ((z:ℤ)+1-bonus u)%2 = 1
    · exact ⟨z,by omega,le_rfl,ok⟩
    exact ⟨z-1,by omega,by omega,by omega⟩
  obtain ⟨y,zy,yz,par⟩ := select
  have kt := g.gap
  have run (n : ℕ) (kn : k < n) (ny : n < y) : active s n u ∧ active s n (opp d) := by
    rcases le_total n t with nt|tn
    · exact pair n kn nt
    have x : u ∈ moves s n ∧ opp d ∈ moves s n := by rw [same n tn (by omega)]; simp
    exact ⟨(mem_filter.mp x.1).2,(mem_filter.mp x.2).2⟩
  have price := laterMark108 g.old (by omega) (same y (by omega) yz) par run
  have fixed : H s (y+1) j = H s k j := by
    suffices H s (y+1) j ≤ H s (t+1) j from
      by have := height_mono s j (show k ≤ y+1 by omega); omega
    have idle (n : ℕ) (tn : t ≤ n) (ny : n ≤ y) : ¬active s n j := by
      intro hit
      have x : j ∈ moves s n := mem_filter.mpr ⟨mem_univ _,hit⟩
      rw [same n tn (by omega)] at x
      rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert x <;> decide
    have aux (n : ℕ) (tn : t+1 ≤ n) (ny : n ≤ y+1) : H s n j ≤ H s (t+1) j := by
      induction n,tn using Nat.le_induction with
      | base => exact le_rfl
      | succ i h ih => exact le_trans (le_of_not_gt (idle i (by omega) (by omega))) (ih (by omega))
    exact aux _ (by omega) le_rfl
  refine ⟨v,r,w,y,zy,yz,⟨tr,off,by omega,fixed,price⟩,?_⟩
  by_contra! bad
  have cost := charge107 p tr (by omega) off bad.1 bad.2
  have bill := firstClock107 p (show t ≤ z by omega) g.prior (by have := three t le_rfl (by omega);omega)
  have base := bank93 s t
  have hi := height_mono s j (show t ≤ t+1 by omega)
  omega

#print axioms alternative108


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Row98O.lean

```lean
import Restart97O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r j n t T : ℕ} {d a e : D} {p q : V} {x : ℤ}

/-- The d-label of any forward step on the outer wing cannot increase. -/
theorem backStep98O (side : sides d a e) (pq : q ∈ nbrs p)
    (rise : height (opp a) p < height (opp a) q) : value d q ≤ value d p := by
  have x := coord94O side p
  have y := coord94O side q
  have r := (local_step e pq).1
  rw [heightFlip94O,heightFlip94O] at rise
  omega

theorem labelMax98O (m : p ∈ front s n {d}) : value d p = M s (n+1) d := by
  obtain ⟨q,mq,qh⟩ := peak_witness (value d) s (n+1)
  change value d q = M s (n+1) d at qh
  have u : value d p ≤ M s (n+1) d := peak_lb _ (past_active p m).1
  have v : height d q ≤ H s (n+1) d := peak_lb _ mq
  rw [← (top95O m).1] at v
  have b := (side d p).2
  have c := (side d q).2
  unfold height at v
  rcases (side d p).1 with z|z <;> rw [z] at v <;> omega

/-- Only the initial wing position and the positions of restarts
matter for access to a later row. -/
def Row98O (s : Strategy) (n T : ℕ) (d a : D) (x : ℤ) : Prop :=
  ∀ j, n ≤ j → j < T → ∀ p ∈ front s j {opp a}, value d p ≤ x

theorem rowStart98O (side : sides d a e) (start : M s n d ≤ x)
    (births : ∀ j, n ≤ j → j+1 < T → ¬active s j (opp a) →
      ∀ p ∈ front s (j+1) {opp a}, value d p ≤ x) :
    Row98O s n T d a x := by
  intro j nj
  induction j,nj using Nat.le_induction with
  | base =>
    intro _ p mp
    obtain ⟨m,pd⟩ := past_active p mp
    obtain ⟨u,mu,h⟩ := peak_witness (height (opp a)) s n
    change height (opp a) u = H s n (opp a) at h
    obtain ⟨q,mq,pq,_⟩ := parent94O m (show H s n (opp a) < height (opp a) p by
      rw [←h]; exact pd u mu)
    exact (backStep98O side pq (pd q mq)).trans ((peak_lb _ mq).trans start)
  | succ j nj ih =>
    intro jt p mp
    by_cases onJ : active s j (opp a)
    · obtain ⟨q,mq,fq⟩ := mem_biUnion.mp (childSub96O onJ mp)
      exact (backStep98O side (mem_filter.mp fq).1 (mem_filter.mp fq).2).trans
        (ih (by omega) _ mq)
    exact births j nj jt onJ _ mp

theorem rowHeight98O (side : sides d a e) (start : M s n d ≤ x)
    (births : ∀ j, n ≤ j → j+1 < T → ¬active s j (opp a) →
      active s (j+1) (opp a) → H s (j+2) e < H s (j+2) (opp a) + 2*x + 2) :
    Row98O s n T d a x := by
  apply rowStart98O side start
  intro j nj jt off p mp
  obtain ⟨m,pd⟩ := past_active p mp
  have b := births j nj jt off (active_iff.mpr ⟨p,m,pd⟩)
  have eq : height (opp a) p = H s (j+2) (opp a) := (top95O mp).1
  have z := coord94O side p
  have h : height e p ≤ H s (j+2) e := peak_lb _ m
  rw [heightFlip94O] at eq
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Shadow98O.lean

```lean
import Row98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t k j u : ℕ} {d a e : D} {p q : V} {S : Finset D}

/-- A guard in this strip cannot be assigned to any advancing parent
once the two steps have passed. -/
theorem stripBill98O (h : sides d a e) (w : Edge94O s k d a p)
    (kj : k+1 ≤ j) (jt : j < t) (rk : r ≤ k) (es : e ∉ S)
    (room : Row98O s (r+1) t d a (value d p - 1))
    (same : value d q = value d p)
    (more : height e p < height e q)
    (fresh : q ∈ seen s (j+1) \ seen s j) :
    value d p ∈ spent97O s r t S d := by
  apply mem_image.mpr
  refine ⟨q,mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_range.mpr jt,fun h => by have := mem_range.mp h; omega⟩,?_⟩,same⟩
  refine mem_sdiff.mpr ⟨mem_union_right _ fresh,?_⟩
  intro awarded
  obtain ⟨y,my,mq⟩ := mem_biUnion.mp awarded
  obtain ⟨adj,_,i,mi,prev,older⟩ := mem_filter.mp mq
  have yb := (mem_filter.mp my).1
  obtain ⟨x,mx,xp⟩ := peak_witness (height i) s (j+1)
  have above : H s (j+1) i < height i q := by rw [← show height i x = H s (j+1) i from xp]; exact older x mx
  have m : p ∈ burn s (j+1) := burn_mono s (by omega : k+2 ≤ j+1) w.hit
  have all : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl
  · have ub : height i p ≤ H s (j+1) i := peak_lb _ m
    exact (not_lt_of_ge ((sameBand94O w.single same).2.trans ub)) above
  · have high := w.up
    have low := (sameBand94O w.single same).1
    have pos := h_lo s k d
    have z := h_lo s (j+1) (opp d)
    rw [heightFlip94O] at above
    omega
  · have ub : height i p ≤ H s (j+1) i := peak_lb _ m
    have a1 := coord94O h q
    have a2 := coord94O h p
    omega
  · have z := room j (by omega) jt y (mem_filter.mpr ⟨yb,opp a,mem_singleton.mpr rfl,prev⟩)
    have b := backStep98O h adj (older y yb)
    omega
  · exact es mi
  · have ub : height (opp e) p ≤ H s (j+1) (opp e) := peak_lb _ m
    rw [heightFlip94O] at above ub
    omega

/-- A sideways walk with e omitted from the assignment. The neighbouring
side e may move during this interval. -/
theorem strip98O (h : sides d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k) (es : e ∉ S)
    (room : Row98O s (r+1) t d a (value d p - 1))
    (kt : k+2 ≤ t+1) (time : (k:ℤ) + 2 + H s (t+1) e ≤ (t:ℤ) + height e p) :
    value d p ∈ spent97O s r t S d := by
  by_contra debt
  have ub : height e p ≤ H s (t+1) e :=
    peak_lb _ (burn_mono s kt w.hit)
  have along (u : ℕ) (lo : k+2 ≤ u) (hi : u ≤ t+1)
      (enough : height e p + u ≤ H s (t+1) e + 1 + ((k:ℤ)+2)) :
      ∃ q ∈ burn s u, value d q = value d p ∧
        height e q + ((k:ℤ)+2) = height e p + u := by
    induction u,lo using Nat.le_induction with
    | base => exact ⟨p,w.hit,rfl,by omega⟩
    | succ u hu ih =>
      obtain ⟨q,mq,vq,eq⟩ := ih (by omega) (by omega)
      obtain ⟨z,nz,vz,ez⟩ := along94O h q
      have same := vz.trans vq
      have more : height e p < height e z := by omega
      rcases spread mq nz with hit|guard
      · exact ⟨z,hit,same,by omega⟩
      exfalso
      have g : z ∈ seen s u :=
        mem_inter.mpr ⟨mem_biUnion.mpr ⟨q,mq,nz⟩,guard⟩
      obtain ⟨j,kj,ju,fresh⟩ := seenCross94O g (unseen94O h w same more)
      exact debt (stripBill98O h w kj (by omega) rk es room same more fresh)
  let v := (H s (t+1) e + 1 + ((k:ℤ)+2) - height e p).toNat
  have eq : (v:ℤ) = H s (t+1) e + 1 + ((k:ℤ)+2) - height e p := by unfold v; omega
  have vt : v ≤ t+1 := by omega
  obtain ⟨y,my,_,ey⟩ := along v (by omega) vt (by omega)
  have lb : height e y ≤ H s (t+1) e := peak_lb _ (burn_mono s vt my)
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Growth98O.lean

```lean
import Shadow98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t n T : ℕ} {d a e : D} {p q : V} {S : Finset D}

/-- Two steps from one nonbranching front to the next. If the upper
endpoint moves toward e, strip98O charges an additional guard. If it
does not move, quiet97O accounts for the missing predicted child. -/
theorem pairCost98O (side : sides d a e) (on0 : active s n d)
    (on1 : active s (n+1) d) (on2 : active s (n+2) d) (late : n+2 ≤ T)
    (rn : r ≤ n) (ds : d ∈ S) (es : e ∉ S)
    (width : Row98O s (r+1) T d a (M s (r+1) d))
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (nb : ¬ branches p d)
    (time : (n:ℤ)+3+H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s (n+2) {d}).card:ℤ) + net97O s n S + before97O s r T S d (value d q) ≤
      (front s n {d}).card + net97O s (n+2) S + before97O s r T S d (value d p) := by
  have up : height d p = H s (n+1) d + 2 := by
    have h : height d p = H s (n+3) d := (top95O z.1).1
    have a : H s (n+2) d ≤ H s (n+1) d + 1 := height_change s (n+1) d
    have b : H s (n+3) d ≤ H s (n+2) d + 1 := height_change s (n+2) d
    change H s (n+1) d < H s (n+2) d at on1
    change H s (n+2) d < H s (n+3) d at on2
    omega
  have old := (top95O m.1).1
  have v := (older94O (show height d p = height d q + 2 by omega) e).2.1
  have bill := beforeStep97O s r T S d (show value d q < value d p by omega)
  by_cases le : height e p ≤ height e q
  · have small := quiet97O side ds on0 on1 z m.1 le
    omega
  have no : ¬∃ x ∈ burn s (n+1), height d x = H s (n+1) d ∧ height e p ≤ height e x := by
    rintro ⟨x,mx,xh,xe⟩
    refine le (xe.trans (m.2 x (mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,?_⟩)))
    intro y my
    have u : height d y ≤ H s n d := peak_lb _ my
    unfold active at on0
    omega
  have w := fromEdge94O side (past_active p z.1).1 up nb no
  have room : Row98O s (r+1) T d a (value d p - 1) := by
    intro j lo u y my
    have u := width j lo u y my
    have w : M s (r+1) d ≤ M s (n+1) d := peak_mono _ _ (by omega)
    have dmax := labelMax98O m.1
    omega
  have paid := bill.2 (strip98O side w (by omega) es room (by omega) (by omega))
  have raw := two97O ds on0 on1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series98O.lean

```lean
import Growth98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {r t T : ℕ} {d a e : D} {p : V} {S : Finset D}

theorem series98O (side : sides d a e) (kt : r ≤ t) (tt : t ≤ T)
    (ds : d ∈ S) (es : e ∉ S)
    (width : Row98O s (r+1) T d a (M s (r+1) d))
    (run : ∀ j, r ≤ j → j ≤ t → active s j d)
    (m : Apex96O s t d e p)
    (time : (t:ℤ)+1 + H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s t {d}).card:ℤ) + net97O s r S ≤ (front s r {d}).card + firstGain95O r d +
      net97O s t S + before97O s r T S d (value d p) := by
  have pos : 0 ≤ firstGain95O r d := by unfold firstGain95O; split <;> omega
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases init : t = r
    · subst t
      omega
    cases t with
    | zero => omega
    | succ u =>
      have ku : r ≤ u := by omega
      have onU := run _ ku (by omega)
      have onS := run (u+1) kt le_rfl
      have onestep := one97O ds onU
      by_cases twice : u = r
      · subst u
        omega
      obtain ⟨q,mq⟩ := apexExists96O e onU
      obtain ⟨h1,v1⟩ := previous96O onU m mq
      have qt : (u:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e q := by omega
      by_cases br : branches p d
      · have c := firstEq95O m.1
        rw [if_pos br] at c
        have z := gainsPair96O d u
        have b : before97O s r T S d (value d q) ≤ before97O s r T S d (value d p) := by
          rcases v1.eq_or_lt with w|w
          · rw [w]
          exact (beforeStep97O s r T S d w).1
        have prev := ih u (by omega) ku (by omega)
          (fun j l r => run j l (by omega)) mq qt
        omega
      cases u with
      | zero => omega
      | succ n =>
        have kn : r ≤ n := by omega
        have onN := run _ kn (by omega)
        obtain ⟨x,mx⟩ := apexExists96O e onN
        have prev := (previous96O onN mq mx).1
        have xt : (n:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e x := by omega
        have ret := ih n (by omega) kn (by omega)
          (fun j l r => run j l (by omega)) mx xt
        have pay := pairCost98O side onN onU onS tt kn ds es width m mx br (by omega)
        change ((front s (n+2) {d}).card:ℤ) + net97O s r S ≤
          (front s r {d}).card + firstGain95O r d + net97O s (n+2) S +
          before97O s r T S d (value d p)
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Datum98O.lean

```lean
import Series98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k r t T : ℕ} {d a e : D} {p q : V} {S : Finset D}

/-- An arbitrary starting datum from the current run. Only the charged
set S has to exclude the lateral direction e, which may keep moving. -/
theorem datum98O (side : sides d a e) (rt : r ≤ t) (tt : t ≤ T)
    (ds : d ∈ S) (es : e ∉ S)
    (width : Row98O s (r+1) T d a (M s (r+1) d))
    (run : ∀ j, r ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s T S - credit s r S ∨ Short97O s t T d a e := by
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rt le_rfl)
  rcases le_or_gt ((t:ℤ)+1 + H s (T+1) e) ((T:ℤ)+height e p) with time|short
  · have bill := series98O side rt tt ds es width run mp time
    have room := entry97O s rt tt S d (value d p)
    left
    omega
  exact Or.inr (short97O side mp short)

/-- The e-side may advance or resume. Each unit of its mass
increase is charged once in addition to the global change of credit. -/
theorem slice98O (side : sides d a e) (kr : k ≤ r) (rt : r ≤ t) (tt : t ≤ T)
    (me : ¬active s k e)
    (width : Row98O s (r+1) T d a (M s (r+1) d))
    (run : ∀ j, r ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s T univ - credit s k univ + M s T e - M s k e ∨ Short97O s t T d a e := by
  have ds : d ∈ (univ.erase e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have cost := eraseDelta97O kr me T
  exact (datum98O side rt tt ds (notMem_erase _ _) width run).imp_left
    (fun _ => by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Base98O.lean

```lean
import Datum98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

theorem firstErase98O (s : Strategy) (e : D) : 3 ≤ credit s 0 (univ.erase e) := by
  have start : nbrs origin ⊆ front s 0 (univ.erase e) ∪ seen s 0 := by
    intro p h
    rcases spread (origin_burn s 0) h with hit|guard
    · apply mem_union_left
      refine mem_filter.mpr ⟨hit,?_⟩
      have extra : ∃ i : D, i ≠ e ∧ 0 < height i p := by
        simp [origin,nbrs] at h
        rcases h with rfl|rfl|rfl <;> fin_cases e <;> decide
      obtain ⟨i,ne,up⟩ := extra
      refine ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩,?_⟩
      intro z mz
      rw [show z=origin from mem_singleton.mp mz,(origin_val i).2]
      exact up
    · exact mem_union_right _ (mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨origin,origin_burn s 0,h⟩,guard⟩)
  have m : mass s 0 (univ.erase e) = 0 := by
    apply sum_eq_zero
    intro i _
    exact (peak_zero _ s).trans (origin_val i).1
  have cnt := (card_le_card start).trans (card_union_le _ _)
  rw [three] at cnt
  unfold credit
  rw [m]
  omega

theorem firstSide98O (s : Strategy) (d : D) :
    ((front s 0 {d}).card:ℤ) + firstGain95O 0 d ≤ 2 := by
  have sub : front s 0 {d} ⊆ forward origin d := by
    intro p mp
    obtain ⟨m,pd⟩ := past_active p mp
    have up := pd origin (origin_burn s 0)
    refine mem_filter.mpr ⟨?_,up⟩
    rw [burn_step] at m
    rcases mem_union.mp m with old|fresh
    · have u : p = origin := mem_singleton.mp old
      rw [u] at up
      exact (lt_irrefl _ up).elim
    obtain ⟨x,mx,g⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
    rw [show x=origin from mem_singleton.mp mx] at g
    exact g
  have h : ((forward origin d).card:ℤ) + firstGain95O 0 d ≤ 2 := by
    fin_cases d <;> decide
  have z := card_le_card sub
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Birth98O.lean

```lean
import Datum98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {k r t T : ℕ} {d a e : D} {p q : V} {S : Finset D}

/-- At a restart, with e omitted from the assignment, at most two
corners can be uncharged. The second is impossible on a branching date. -/
theorem cornerCase98O (side : sides d a e) (ds : d ∈ S) (es : e ∉ S)
    (md : ¬active s r d) (m : q ∈ front s (r+1) {d})
    (small : height a q ≤ H s (r+1) a)
    (free : q ∉ outside93O s r S) :
    firstGain95O (r+1) d = 0 ∧ H s (r+1) e < height e q := by
  obtain ⟨mb,pd⟩ := past_active q m
  have bad : ¬past (burn s (r+1)) a q := by
    obtain ⟨x,mx,hx⟩ := peak_witness (height a) s (r+1)
    change height a x = H s (r+1) a at hx
    intro g
    have := g x mx
    omega
  have won : q ∈ awarded93O s r S := by
    by_contra no
    exact free (mem_sdiff.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨mb,d,ds,pd⟩),no⟩)
  obtain ⟨y,my,mq⟩ := mem_biUnion.mp won
  obtain ⟨adj,_,i,mi,prev,pi⟩ := mem_filter.mp mq
  have yb := (mem_filter.mp my).1
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (md (active_iff.mpr ⟨y,yb,prev⟩)).elim
  · have u := pi origin (origin_burn s (r+1))
    have v := pd origin (origin_burn s (r+1))
    rw [heightFlip94O,heightFlip94O] at u
    omega
  · exact (bad pi).elim
  · have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    constructor
    · rw [←firstEq95O m]
      split
      · rename_i br
        have z := backStep98O side adj (pi y yb)
        have up := pd y yb
        have c := (Front.side d y).2
        unfold height at up
        unfold branches at br
        rcases (Front.side d q).1 with g|g <;> rw [g] at up br <;> omega
      rfl
    obtain ⟨x,mx,hx⟩ := peak_witness (height e) s (r+1)
    change height e x = H s (r+1) e at hx
    rw [←hx]
    exact sidePast95O side' pd pi x mx
  · exact (es mi).elim
  · exact (bad (sidePast95O side pd pi)).elim

theorem birth98O (side : sides d a e) (ds : d ∈ S) (es : e ∉ S)
    (md : ¬active s r d) :
    ((front s (r+1) {d}).card:ℤ) + firstGain95O (r+1) d + credit s r S ≤
      2 + credit s (r+1) S := by
  let G := (front s (r+1) {d}).filter fun q => H s (r+1) a < height a q
  let L := (front s (r+1) {d}).filter fun q =>
    firstGain95O (r+1) d = 0 ∧ H s (r+1) e < height e q
  have small : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    exact meet96O side m n x z
  have small' : (L.card:ℤ) + firstGain95O (r+1) d ≤ 1 := by
    rcases L.eq_empty_or_nonempty with no|yes
    · rw [no,card_empty]
      unfold firstGain95O
      split <;> omega
    obtain ⟨p,m⟩ := yes
    rw [(mem_filter.mp m).2.1,add_zero]
    norm_cast
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,_,x⟩ := mem_filter.mp mp
    obtain ⟨n,_,z⟩ := mem_filter.mp mq
    have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    exact meet96O side' m n x z
  have sub : front s (r+1) {d} ⊆ G ∪ L ∪ outside93O s r S := by
    intro q g
    by_cases free : q ∈ outside93O s r S
    · exact mem_union_right _ free
    apply mem_union_left
    rcases lt_or_ge (H s (r+1) a) (height a q) with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,cornerCase98O side ds es md g p free⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have pair := card_union_le G L
  have z := extraStep93O s r S
  unfold extra93O at z
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cap98O.lean

```lean
import Base98O
import Birth98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r v t : ℕ} {d a e : D}

theorem setup98O (side : sides d a e) (start : r=0 ∨ ¬active s (r-1) d) :
    ((front s r {d}).card:ℤ) + firstGain95O r d + 1 ≤ credit s r (univ.erase e) := by
  have ds : d ∈ (univ.erase e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have x := firstErase98O s e
  cases r with
  | zero =>
    have y := firstSide98O s d
    omega
  | succ u =>
    have miss : ¬active s u d := start.resolve_left (Nat.succ_ne_zero _)
    have y := birth98O side ds (notMem_erase _ _) miss
    have z : credit s 0 (univ.erase e) ≤ credit s u (univ.erase e) :=
      credit_mono s _ (Nat.zero_le u)
    omega

/-- A run cannot accumulate more than the growth of the side e plus
global credit and two initial units, unless time is short or the outer
wing has returned to a high row. -/
theorem capped98O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (start : r=0 ∨ ¬active s (r-1) d)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d)
    (rows : Row98O s (r+1) t d a (M s (r+1) d)) :
    ((front s v {d}).card:ℤ) ≤ M s t e + credit s t univ - 1 ∨
    Short97O s v t d a e := by
  have ds : d ∈ (univ.erase e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have init := setup98O side start
  have tail := (eraseBound97O s t e).1
  exact (datum98O side rv vt ds (notMem_erase _ _) rows run).imp_left (fun _ => by omega)

/-- A necessary event for failure, localized at a restart of the outer
wing. The witness lies on a strictly higher row than d's initial label. -/
theorem witness98O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (start : r=0 ∨ ¬active s (r-1) d)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d)
    (big : M s t e + credit s t univ - 1 < ((front s v {d}).card:ℤ))
    (long : ¬Short97O s v t d a e) :
    ∃ j, r+1 ≤ j ∧ j+1 < t ∧ ¬active s j (opp a) ∧
      ∃ p ∈ front s (j+1) {opp a}, M s (r+1) d < value d p ∧
        H s (j+2) (opp a) + 2 * M s (r+1) d + 2 ≤ H s (j+2) e := by
  by_contra no
  refine (not_lt_of_ge ((capped98O side rv vt start run ?_).resolve_right long)) big
  apply rowStart98O side le_rfl
  intro j l u off p mp
  by_contra! high
  refine no ⟨j,l,u,off,p,mp,high,?_⟩
  have eq : height (opp a) p = H s (j+2) (opp a) := (top95O mp).1
  have ub : height e p ≤ H s (j+2) e := peak_lb _ (past_active p mp).1
  have z := coord94O side p
  rw [heightFlip94O] at eq
  omega

theorem upper98O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (start : r=0 ∨ ¬active s (r-1) d)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d)
    (births : ∀ j, r+1 ≤ j → j+1 < t → ¬active s j (opp a) →
      active s (j+1) (opp a) → H s (j+2) e < H s (j+2) (opp a) + 2*M s (r+1) d + 2) :
    2*((front s v {d}).card:ℤ) ≤ H s t e + bonus e + 4 + 2*(credit s t univ - 3) ∨
    Short97O s v t d a e := by
  have price := capped98O side rv vt start run (rowHeight98O side le_rfl births)
  have z : 2*M s t e - bonus e ≤ H s t e := short_step s t e
  exact price.imp_left (fun _ => by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Initial99O.lean

```lean
import Cap98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {k r t T : ℕ} {d a e : D} {p q : V} {S : Finset D}

theorem cornerCase99O (side : sides d a e) (ds : d ∈ S)
    (md : ¬active s r d) (m : q ∈ front s (r+1) {d})
    (small : height a q ≤ H s (r+1) a)
    (free : q ∉ outside93O s r S) :
    H s (r+1) e < height e q := by
  obtain ⟨mb,pd⟩ := past_active q m
  have bad : ¬past (burn s (r+1)) a q := by
    obtain ⟨x,mx,hx⟩ := peak_witness (height a) s (r+1)
    change height a x = H s (r+1) a at hx
    intro g
    have := g x mx
    omega
  have won : q ∈ awarded93O s r S := by
    by_contra no
    exact free (mem_sdiff.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨mb,d,ds,pd⟩),no⟩)
  obtain ⟨y,my,mq⟩ := mem_biUnion.mp won
  obtain ⟨adj,_,i,mi,prev,pi⟩ := mem_filter.mp mq
  have yb := (mem_filter.mp my).1
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (md (active_iff.mpr ⟨y,yb,prev⟩)).elim
  · have u := pi origin (origin_burn s (r+1))
    have v := pd origin (origin_burn s (r+1))
    rw [heightFlip94O,heightFlip94O] at u
    omega
  · exact (bad pi).elim
  · have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    obtain ⟨x,mx,hx⟩ := peak_witness (height e) s (r+1)
    change height e x = H s (r+1) e at hx
    rw [←hx]
    exact sidePast95O side' pd pi x mx
  · obtain ⟨x,mx,hx⟩ := peak_witness (height i) s (r+1)
    change height i x = H s (r+1) i at hx
    rw [←hx]
    exact pi x mx
  · exact (bad (sidePast95O side pd pi)).elim

theorem birth99O (side : sides d a e) (ds : d ∈ S)
    (md : ¬active s r d) :
    ((front s (r+1) {d}).card:ℤ) + credit s r S ≤
      2 + credit s (r+1) S := by
  let G := (front s (r+1) {d}).filter fun q => H s (r+1) a < height a q
  let L := (front s (r+1) {d}).filter fun q =>
    H s (r+1) e < height e q
  have small : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    exact meet96O side m n x z
  have small' : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    exact meet96O side' m n x z
  have sub : front s (r+1) {d} ⊆ G ∪ L ∪ outside93O s r S := by
    intro q g
    by_cases free : q ∈ outside93O s r S
    · exact mem_union_right _ free
    apply mem_union_left
    rcases lt_or_ge (H s (r+1) a) (height a q) with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,cornerCase99O side ds md g p free⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have pair := card_union_le G L
  have z := extraStep93O s r S
  unfold extra93O at z
  omega

theorem setup99O (side : sides d a e) (start : r=0 ∨ ¬active s (r-1) d) :
    ((front s r {d}).card:ℤ) + firstGain95O r d ≤ credit s r univ := by
  have init := first_credit s
  cases r with
  | zero =>
    have h := firstSide98O s d
    omega
  | succ u =>
    have miss : ¬active s u d := start.resolve_left (Nat.succ_ne_zero _)
    have x := birth99O side (mem_univ _) miss
    have z : credit s 0 univ ≤ credit s u univ := credit_mono s _ (Nat.zero_le u)
    unfold firstGain95O
    split <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Clip99O.lean

```lean
import Cap98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n : ℕ} {d a e : D} {p q : V} {W : ℤ}

/-- Among the cells omitted by deleting side e, keep those
whose d coordinate does not exceed W. -/
def low99O (s : Strategy) (n : ℕ) (d e : D) (W : ℤ) :=
  ((front s n {e}) \ front s n (univ.erase e)).filter (fun p => value d p ≤ W)

def floor99O (s : Strategy) (n : ℕ) (d e : D) (W : ℤ) :=
  (outside93O s n (univ.erase e)).filter (fun p => value d p ≤ W)

def high99O (s : Strategy) (n : ℕ) (d e : D) (W : ℤ) :=
  (outside93O s n (univ.erase e)).filter (fun p => W < value d p)

theorem inj99O (side : sides d a e) (s : Strategy) (n : ℕ) (W : ℤ) :
    Set.InjOn (value d) ↑(low99O s n d e W) := by
  intro p mp q mq same
  have m := (mem_sdiff.mp (mem_filter.mp mp).1).1
  have w := (mem_sdiff.mp (mem_filter.mp mq).1).1
  obtain ⟨ep,bp⟩ := top95O m
  obtain ⟨eq,bq⟩ := top95O w
  have adj : d = left e ∨ d = right e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  refine by_point e (ep.trans eq.symm) ?_
  rcases adj with rfl|rfl
  · exact same
  have rp := relation e p
  have rq := relation e q
  have eqv := (labelMax98O m).trans (labelMax98O w).symm
  rw [bp] at rp
  rw [bq] at rq
  omega

theorem stay99O (side : sides d a e) (lp : p ∈ low99O s n d e W) :
    value d p ∈ (low99O s (n+1) d e W ∪ floor99O s n d e W).image (value d) := by
  obtain ⟨m,cap⟩ := mem_filter.mp lp
  obtain ⟨fe,excl⟩ := mem_sdiff.mp m
  obtain ⟨mb,pe⟩ := past_active p fe
  obtain ⟨q,adj,same,eq⟩ := along94O side p
  have lo : value d q ≤ W := same.le.trans cap
  have pastQ : past (burn s (n+1)) e q :=
    (past_forward mb pe (mem_filter.mpr ⟨adj,by omega⟩)).1
  have outside : q ∉ awarded93O s n (univ.erase e) := by
    intro bad
    obtain ⟨x,fx,mx⟩ := mem_biUnion.mp bad
    obtain ⟨_,_,i,mi,px,high⟩ := mem_filter.mp mx
    refine excl (mem_filter.mpr ⟨mb,i,mi,?_⟩)
    intro z mz
    have h := px z mz
    have a := high x (mem_filter.mp fx).1
    have b := (local_step i adj).1
    omega
  refine mem_image.mpr ⟨q,?_,same⟩
  rcases spread mb adj with hit|guard
  · by_cases included : q ∈ front s (n+1) (univ.erase e)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_union_left _ included,outside⟩,lo⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hit,e,mem_singleton.mpr rfl,pastQ⟩,included⟩,lo⟩)
  have fresh : q ∈ seen s (n+1) \ seen s n := by
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,mb,adj⟩,guard⟩,?_⟩
    intro old
    obtain ⟨x,mx,xq⟩ := mem_biUnion.mp (mem_inter.mp old).1
    have z := pe x mx
    have w := (local_step e xq).1
    omega
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_union_right _ fresh,outside⟩,lo⟩)

theorem lowStep99O (side : sides d a e) (s : Strategy) (n : ℕ) (W : ℤ) :
    (low99O s n d e W).card + (high99O s n d e W).card ≤
      (low99O s (n+1) d e W).card + (outside93O s n (univ.erase e)).card := by
  have h : (low99O s n d e W).image (value d) ⊆
      (low99O s (n+1) d e W ∪ floor99O s n d e W).image (value d) := by
    intro x hx
    obtain ⟨p,m,rfl⟩ := mem_image.mp hx
    exact stay99O side m
  have y := ((card_le_card h).trans card_image_le).trans (card_union_le _ _)
  rw [card_image_of_injOn (inj99O side s n W)] at y
  have cnt : (floor99O s n d e W).card + (high99O s n d e W).card =
      (outside93O s n (univ.erase e)).card := by
    unfold floor99O high99O
    simp only [←not_le]
    exact card_filter_add_card_filter_not _
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Escrow99O.lean

```lean
import Clip99O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n T : ℕ} {d a e : D} {p q : V} {W Y : ℤ}

def Early99O (s : Strategy) (T : ℕ) (d e : D) (W Y : ℤ) : Prop :=
  ∀ n, n ≤ T → M s n e ≤ Y → ∀ p ∈ front s n {e},
    value d p ≤ W ∧ (M s n e < Y → value d p < W)

noncomputable def escrow99O (s : Strategy) (n : ℕ) (d e : D) (W Y : ℤ) : ℤ :=
  credit s n (univ.erase e) + (low99O s n d e W).card - min (M s n e) Y

theorem residue99O (s : Strategy) (n : ℕ) (e : D) :
    credit s n (univ.erase e) + ((front s n {e} \ front s n (univ.erase e)).card:ℤ) =
      credit s n univ + M s n e := by
  have eq : front s n univ = front s n {e} ∪ front s n (univ.erase e) := by
    ext p
    simp only [front,mem_filter,mem_union,mem_singleton,mem_erase,mem_univ,true_and,and_true]
    constructor
    · rintro ⟨m,i,h⟩
      by_cases x : i=e
      · exact .inl ⟨m,i,x,h⟩
      exact .inr ⟨m,i,x,h⟩
    rintro (⟨m,i,_,h⟩|⟨m,i,_,h⟩) <;> exact ⟨m,i,h⟩
  have m : mass s n (univ.erase e) = mass s n univ - M s n e :=
    sum_erase_eq_sub (mem_univ e)
  have h : front s n {e} ∪ front s n (univ.erase e) =
      (front s n {e} \ front s n (univ.erase e)) ∪ front s n (univ.erase e) := by
    ext p
    simp only [mem_union,mem_sdiff]
    tauto
  unfold credit
  rw [m,eq,h,card_union_of_disjoint sdiff_disjoint]
  omega

theorem escrowLow99O (low : ∀ p ∈ front s n {e}, value d p ≤ W) (Y : ℤ) :
    escrow99O s n d e W Y = credit s n univ + M s n e - min (M s n e) Y := by
  have eq : low99O s n d e W = front s n {e} \ front s n (univ.erase e) :=
    filter_true_of_mem (fun p h => low p (mem_sdiff.mp h).1)
  unfold escrow99O
  rw [eq,residue99O]

theorem escrowCap99O (s : Strategy) (n : ℕ) (d e : D) (W Y : ℤ) :
    escrow99O s n d e W Y ≤ credit s n univ + M s n e - min (M s n e) Y := by
  have z := residue99O s n e
  have p : (low99O s n d e W).card ≤ (front s n {e} \ front s n (univ.erase e)).card :=
    card_le_card (filter_subset _ _)
  unfold escrow99O
  omega

theorem highEarly99O (early : Early99O s T d e W Y) (nt : n < T)
    (low : M s n e < Y) :
    high99O s n d e W ⊆ outside93O s n univ := by
  intro q g
  obtain ⟨out,hi⟩ := mem_filter.mp g
  obtain ⟨inc,free⟩ := mem_sdiff.mp out
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · rcases mem_union.mp inc with p|f
    · obtain ⟨mb,i,_,z⟩ := mem_filter.mp p
      exact mem_union_left _ (mem_filter.mpr ⟨mb,i,mem_univ _,z⟩)
    exact mem_union_right _ f
  intro paid
  obtain ⟨p,m,pm⟩ := mem_biUnion.mp paid
  obtain ⟨adj,least,i,_,old,new⟩ := mem_filter.mp pm
  have mb := (mem_filter.mp m).1
  by_cases x : i=e
  · subst i
    have z := (early n nt.le low.le p (mem_filter.mpr ⟨mb,e,mem_singleton.mpr rfl,old⟩)).2 low
    have y := (local_step d adj).2
    omega
  have mi : i ∈ (univ.erase e) := mem_erase.mpr ⟨x,mem_univ _⟩
  exact free (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mb,i,mi,old⟩,
    mem_filter.mpr ⟨adj,least,i,mi,old,new⟩⟩)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Core100O.lean

```lean
import Initial99O
import Escrow99O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t : ℕ} {d a e : D} {p : V} {S : Finset D}

/-- Reserve only the actual excess growth in the number of predicted
children of d. The reservation applies for any assignment retaining d. -/
noncomputable def due100O (s : Strategy) (n : ℕ) (d : D) : ℤ :=
  max 0 (((children96O s n d).card:ℤ) - (front s n {d}).card - firstGain95O n d)

noncomputable def core100O (s : Strategy) (n : ℕ) (d : D) : ℤ :=
  ∑ j ∈ range n, due100O s j d

theorem coreMono100O (s : Strategy) (d : D) : Monotone fun n => core100O s n d := by
  apply monotone_nat_of_le_succ
  intro n
  change core100O s n d ≤ core100O s (n+1) d
  unfold core100O
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (le_max_left _ _)

theorem coreStep100O (s : Strategy) (n : ℕ) (ds : d ∈ S) :
    core100O s (n+1) d - core100O s n d + (outside93O s n S).card ≤
        credit s (n+1) S - credit s n S := by
  have z : net97O s n S ≤ net97O s (n+1) S := netMono97O s S (Nat.le_succ _)
  unfold core100O
  rw [sum_range_succ]
  by_cases act : active s n d
  · have h := childNet97O act ds
    unfold net97O outCount97O at z h
    rw [sum_range_succ] at z h
    unfold due100O
    omega
  have f : front s n {d} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    exact act (active_iff.mpr ⟨p,past_active p h⟩)
  unfold net97O outCount97O at z
  rw [sum_range_succ] at z
  have pay : due100O s n d = 0 := by
    unfold due100O children96O
    simp only [f,biUnion_empty,card_empty]
    unfold firstGain95O
    split <;> omega
  rw [pay]
  omega

theorem child100O (s : Strategy) (n : ℕ) (d : D) :
    ((children96O s n d).card:ℤ) + core100O s n d ≤
        (front s n {d}).card + core100O s (n+1) d + firstGain95O n d := by
  unfold core100O
  rw [sum_range_succ]
  unfold due100O
  omega

def topRows100O (s : Strategy) (r t : ℕ) (d e : D) (Z : ℤ) :=
  (spent97O s r t (univ.erase e) d).filter (fun z => Z < z)

noncomputable def bank100O (s : Strategy) (r t : ℕ) (d e : D) (Z : ℤ) : ℤ :=
  credit s t (univ.erase e) + (low99O s t d e Z).card -
    core100O s t d - (topRows100O s r t d e Z).card

theorem topRowsStep100O (s : Strategy) (r n : ℕ) (d e : D) (Z : ℤ) :
    (topRows100O s r (n+1) d e Z).card ≤
      (topRows100O s r n d e Z).card + (high99O s n d e Z).card := by
  have sub : topRows100O s r (n+1) d e Z ⊆
      topRows100O s r n d e Z ∪ (high99O s n d e Z).image (value d) := by
    intro x mx
    obtain ⟨m,hx⟩ := mem_filter.mp mx
    obtain ⟨p,mp,rfl⟩ := mem_image.mp m
    obtain ⟨j,mj,out⟩ := mem_biUnion.mp mp
    obtain ⟨u,v⟩ := mem_sdiff.mp mj
    by_cases eq : j=n
    · subst j
      exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨out,hx⟩,rfl⟩)
    have jn := mem_range.mp u
    exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_biUnion.mpr
      ⟨j,mem_sdiff.mpr ⟨mem_range.mpr (by omega),v⟩,out⟩,rfl⟩,hx⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem bankMono100O (side : sides d a e) (s : Strategy) (r : ℕ) (Z : ℤ) :
    Monotone fun n => bank100O s r n d e Z := by
  apply monotone_nat_of_le_succ
  intro n
  change bank100O s r n d e Z ≤ bank100O s r (n+1) d e Z
  have ds : d ∈ univ.erase e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have h := coreStep100O s n ds
  have q := lowStep99O side s n Z
  have p := topRowsStep100O s r n d e Z
  unfold bank100O
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Trigger100O.lean

```lean
import Core100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r : ℕ} {d a e : D} {p q : V} {Z : ℤ}

/-- The first time e reaches a row beyond Z or reaches Z off the
d front. Before this time the clipped account retains all of e. -/
def Trigger100O (s : Strategy) (n : ℕ) (d e : D) (Z : ℤ) : Prop :=
  ∃ p ∈ front s n {e}, Z < value d p ∨ (Z = value d p ∧ p ∉ front s n {d})

def missing100O (s : Strategy) (n : ℕ) (d e : D) (Z : ℤ) :=
  ((front s n {e}) \ front s n (univ.erase e)).filter (fun p => Z < value d p)

theorem split100O (s : Strategy) (n : ℕ) (d e : D) (Z : ℤ) :
    credit s n (univ.erase e) + (low99O s n d e Z).card +
        (missing100O s n d e Z).card = credit s n univ + M s n e := by
  have z := residue99O s n e
  have eq : (low99O s n d e Z).card + (missing100O s n d e Z).card =
      (front s n {e} \ front s n (univ.erase e)).card := by
    unfold low99O missing100O
    simp only [←not_le]
    exact card_filter_add_card_filter_not _
  omega

theorem highAward100O (ds : d ∈ univ.erase e) (off : ¬Trigger100O s n d e Z)
    (hi : Z < value d q) (m : q ∈ awarded93O s n univ) :
    q ∈ awarded93O s n (univ.erase e) := by
  obtain ⟨p,mp,mq⟩ := mem_biUnion.mp m
  obtain ⟨adj,low,i,_,pi,qi⟩ := mem_filter.mp mq
  have mb := (mem_filter.mp mp).1
  by_cases x : i=e
  · subst i
    have ep : p ∈ front s n {e} := mem_filter.mpr ⟨mb,e,mem_singleton.mpr rfl,pi⟩
    have eq : value d p = Z := by
      have z := (local_step d adj).2
      have x : ¬Z < value d p := fun h => off ⟨p,ep,.inl h⟩
      omega
    have dp : p ∈ front s n {d} := by
      by_contra no
      exact off ⟨p,ep,.inr ⟨eq.symm,no⟩⟩
    have up : height d p < height d q := by
      have bp := (side d p).2
      have bq := (side d q).2
      unfold height
      rcases (side d p).1 with z|z <;> rw [z] <;> omega
    have pd := (past_active p dp).2
    have qd := (past_forward mb pd (mem_filter.mpr ⟨adj,up⟩)).1
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mb,d,ds,pd⟩,
      mem_filter.mpr ⟨adj,low,d,ds,pd,qd⟩⟩
  have mi : i ∈ univ.erase e := mem_erase.mpr ⟨x,mem_univ _⟩
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mb,i,mi,pi⟩,mem_filter.mpr ⟨adj,low,i,mi,pi,qi⟩⟩

theorem highBirth100O (ds : d ∈ univ.erase e) (off : ¬Trigger100O s n d e Z) :
    (high99O s n d e Z).card + (missing100O s (n+1) d e Z).card ≤
      (outside93O s n univ).card := by
  have sub : high99O s n d e Z ∪ missing100O s (n+1) d e Z ⊆ outside93O s n univ := by
    intro q m
    rcases mem_union.mp m with h|h
    · obtain ⟨out,hi⟩ := mem_filter.mp h
      obtain ⟨inc,free⟩ := mem_sdiff.mp out
      refine mem_sdiff.mpr ⟨?_,fun g => free (highAward100O ds off hi g)⟩
      rcases mem_union.mp inc with f|fresh
      · obtain ⟨mb,i,_,pi⟩ := mem_filter.mp f
        exact mem_union_left _ (mem_filter.mpr ⟨mb,i,mem_univ _,pi⟩)
      exact mem_union_right _ fresh
    obtain ⟨out,hi⟩ := mem_filter.mp h
    obtain ⟨fe,ex⟩ := mem_sdiff.mp out
    obtain ⟨mb,pe⟩ := past_active q fe
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨mb,e,mem_univ _,pe⟩),?_⟩
    intro paid
    obtain ⟨_,_,mq⟩ := mem_biUnion.mp (highAward100O ds off hi paid)
    obtain ⟨_,_,i,mi,_,pi⟩ := mem_filter.mp mq
    exact ex (mem_filter.mpr ⟨mb,i,mi,pi⟩)
  have dis : Disjoint (high99O s n d e Z) (missing100O s (n+1) d e Z) := by
    refine disjoint_left.mpr fun q mh mx => ?_
    obtain ⟨fe,ex⟩ := mem_sdiff.mp (mem_filter.mp mx).1
    have g := (mem_union.mp (mem_sdiff.mp (mem_filter.mp mh).1).1).resolve_left ex
    have wall := (mem_inter.mp (mem_sdiff.mp g).1).2
    exact disjoint_left.mp (burn_free s (n+2)) (past_active q fe).1 wall
  rw [←card_union_of_disjoint dis]
  exact card_le_card sub

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Early100O.lean

```lean
import Trigger100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r : ℕ} {d a e : D} {p q : V} {Z : ℤ}

theorem firstBank100O (s : Strategy) (r : ℕ) (d e : D) (Z : ℤ)
    (base : M s (r+1) d ≤ Z) :
    bank100O s r r d e Z = credit s r univ + M s r e - core100O s r d := by
  have eq : low99O s r d e Z = front s r {e} \ front s r (univ.erase e) := by
    apply filter_true_of_mem
    intro p m
    exact (peak_lb (value d) (past_active p (mem_sdiff.mp m).1).1).trans base
  unfold bank100O
  rw [eq,residue99O]
  simp [topRows100O,spent97O]

theorem bankEarly100O (ds : d ∈ univ.erase e) (r : ℕ)
    (off : ¬Trigger100O s n d e Z) :
    bank100O s r n d e Z + M s (n+1) e ≤ bank100O s r (n+1) d e Z + M s n e := by
  have missing : missing100O s n d e Z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p m
    obtain ⟨f,h⟩ := mem_filter.mp m
    exact off ⟨p,(mem_sdiff.mp f).1,.inl h⟩
  have a := split100O s n d e Z
  rw [missing,card_empty] at a
  have b := split100O s (n+1) d e Z
  have c := highBirth100O ds off
  have x := coreStep100O s n (mem_univ d)
  have y := topRowsStep100O s r n d e Z
  unfold bank100O
  omega

theorem noContact100O (side : sides d a e) (rt : r ≤ t)
    (base : M s (r+1) d ≤ Z)
    (off : ∀ j, r ≤ j → j < t → ¬Trigger100O s j d e Z) :
    credit s r univ + M s t e - core100O s r d ≤ bank100O s r t d e Z := by
  have ds : d ∈ univ.erase e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  induction t,rt using Nat.le_induction with
  | base => exact (firstBank100O s r d e Z base).symm.le
  | succ t rt ih =>
    have h := ih (fun j lo hi => off j lo (by omega))
    have z := bankEarly100O ds r (off t rt (Nat.lt_succ_self _))
    omega

theorem firstContact100O (rt : r ≤ t)
    (choice : Z ≤ M s t e ∨ Trigger100O s t d e Z) :
    ∃ u, r ≤ u ∧ u ≤ t ∧ (∀ j, r ≤ j → j < u → ¬Trigger100O s j d e Z) ∧
      (Z ≤ M s u e ∨ Trigger100O s u d e Z) := by
  classical
  by_cases some : ∃ j, r ≤ j ∧ j ≤ t ∧ Trigger100O s j d e Z
  · obtain ⟨rj,jt,g⟩ := Nat.find_spec some
    refine ⟨Nat.find some,rj,jt,?_,.inr g⟩
    intro j l h f
    exact Nat.find_min some h ⟨l,by omega,f⟩
  exact ⟨t,rt,le_rfl,fun j l h f => some ⟨j,l,h.le,f⟩,choice⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Path100O.lean

```lean
import Early100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {W Z : ℤ}

/-- Every route to a high-label site has crossed the requested
lower row, with enough time left for the required gain in e. -/
theorem track100O (e : D) (m : q ∈ burn s t) (pos : 0 ≤ W)
    (hi : W ≤ value d q) :
    ∃ u, u ≤ t ∧ ∃ x ∈ burn s u, value d x = W ∧
      height e q + u ≤ height e x + t := by
  induction t generalizing q with
  | zero =>
    have o : q=origin := mem_singleton.mp m
    rw [o,(origin_val d).1] at hi
    exact ⟨0,le_rfl,q,m,by rw [o,(origin_val d).1]; omega,le_rfl⟩
  | succ u ih =>
    rcases hi.eq_or_lt with eq|lt
    · exact ⟨u+1,le_rfl,q,m,eq.symm,le_rfl⟩
    rw [burn_step] at m
    rcases mem_union.mp m with old|fresh
    · obtain ⟨n,nu,x,mx,w,h⟩ := ih old lt.le
      exact ⟨n,by omega,x,mx,w,by omega⟩
    obtain ⟨y,my,yq⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
    have step := (local_step d yq).2
    obtain ⟨n,nu,x,mx,w,h⟩ := ih my (by omega)
    have e1 := (local_step e yq).1
    exact ⟨n,by omega,x,mx,w,by omega⟩

theorem after100O (w : Edge94O s k d a p) (m : q ∈ burn s n)
    (same : value d q = value d p) : k+1 ≤ n := by
  by_contra! bad
  have ub : height d q ≤ H s k d := peak_lb _ (burn_mono s (show n ≤ k by omega) m)
  have x := (sameBand94O w.single same).1
  have y := w.up
  omega

theorem upperHeight100O (high : value d p < value d q) :
    height d p < height d q := by
  have bp := (side d p).2
  have bq := (side d q).2
  unfold height
  rcases (side d p).1 with z|z <;> rw [z] <;> omega

theorem offWing100O (side : sides d a e) (nt : n ≤ t)
    (m : p ∈ front s n {opp a}) : value d p ≤ M s t e := by
  have a0 := (past_active p m).2 origin (origin_burn s n)
  rw [(origin_val (opp a)).2,heightFlip94O] at a0
  have e1 : height e p ≤ H s (t+1) e :=
    peak_lb _ (burn_mono s (Nat.succ_le_succ nt) (past_active p m).1)
  have z := coord94O side p
  have ub := bonus_upper s t e
  have step := height_change s t e
  have b : 0 ≤ bonus e := by fin_cases e <;> decide
  omega

/-- The landing site on a high row belongs only to e. -/
theorem terminal100O (side : sides d a e) (goal : q ∈ front s t {e})
    (high : M s t e < value d q)
    (later : ∃ y ∈ front s t {e}, value d q < value d y ∨
      (value d q = value d y ∧ y ∉ front s t {d})) :
    q ∉ front s t (univ.erase e) := by
  obtain ⟨mq,qe⟩ := past_active q goal
  have miss : ¬past (burn s t) d q := by
    obtain ⟨y,my,h⟩ := later
    intro old
    have z := past_max s t mq old y (past_active y my).1
    rcases h with lt|⟨same,no⟩
    · exact (not_lt_of_ge z) (upperHeight100O lt)
    have c := (top95O my).2.trans (top95O goal).2.symm
    have eq : height d y = height d q := by unfold height; rw [c,same]
    exact no (mem_filter.mpr ⟨(past_active y my).1,d,mem_singleton.mpr rfl,
      fun x mx => by rw [eq]; exact old x mx⟩)
  intro inside
  obtain ⟨_,i,mi,pi⟩ := mem_filter.mp inside
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact miss pi
  · have z := pi origin (origin_burn s t)
    rw [(origin_val (opp d)).2,heightFlip94O] at z
    have b := bitdiff d q
    have u := nonneg s t e
    unfold height at z
    omega
  · have h : sides e d (opp i) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have eq : opp (opp i) = i := by fin_cases i <;> decide
    apply miss
    exact sidePast95O h qe (by rw [eq]; exact pi)
  · exact (not_lt_of_ge (offWing100O side le_rfl (mem_filter.mpr
      ⟨mq,opp a,mem_singleton.mpr rfl,pi⟩))) high
  · exact (mem_erase.mp mi).1 rfl
  have x := pi origin (origin_burn s t)
  have y := qe origin (origin_burn s t)
  rw [heightFlip94O,heightFlip94O] at x
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Climb100O.lean

```lean
import Path100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {Z : ℤ}

/-- Follow the constant-label line until it meets the target e height.
Any guard met strictly above the original endpoint pays the row. -/
theorem climb100O (side : sides d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k) (high : M s t e < value d p)
    (free : value d p ∉ spent97O s r t (univ.erase e) d)
    (m : q ∈ burn s n) (nt : n ≤ t+1) (same : value d q = value d p)
    (ge : height e p ≤ height e q)
    (time : H s (t+1) e + n ≤ height e q + ((t:ℤ)+1)) :
    ∃ x ∈ burn s (t+1), value d x = value d p ∧ height e x = H s (t+1) e := by
  have room : Row98O s (r+1) t d a (value d p-1) := by
    intro j _ jt y my
    have z := offWing100O side jt.le my
    omega
  have along (u : ℕ) (lo : n ≤ u) (hi : u ≤ t+1) :
      ∃ x ∈ burn s u, value d x = value d p ∧
        min (H s (t+1) e + n) (height e q + u) ≤ height e x + n := by
    induction u,lo using Nat.le_induction with
    | base => exact ⟨q,m,same,by omega⟩
    | succ u _ ih =>
      obtain ⟨x,mx,vx,hx⟩ := ih (by omega)
      by_cases top : H s (t+1) e ≤ height e x
      · exact ⟨x,burn_mono s (Nat.le_succ u) mx,vx,by omega⟩
      obtain ⟨y,xy,vy,ey⟩ := along94O side x
      have eq := vy.trans vx
      rcases spread mx xy with hit|guard
      · exact ⟨y,hit,eq,by omega⟩
      exfalso
      have more : height e p < height e y := by omega
      have g : y ∈ seen s u := mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,mx,xy⟩,guard⟩
      obtain ⟨j,kj,ju,fresh⟩ := seenCross94O g (unseen94O side w eq more)
      exact free (stripBill98O side w kj (by omega) rk (notMem_erase _ _) room eq more fresh)
  obtain ⟨x,mx,vx,hx⟩ := along _ nt le_rfl
  have ub : height e x ≤ H s (t+1) e := peak_lb _ mx
  exact ⟨x,mx,vx,by omega⟩

/-- A site reaching e at or beyond the row supplies a suitable point
of departure, even when the original apex lacks sufficient time. -/
theorem bridge100O (side : sides d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k) (high : M s t e < value d p)
    (free : value d p ∉ spent97O s r t (univ.erase e) d)
    (goal : q ∈ front s t {e})
    (later : value d p < value d q ∨
      (value d p = value d q ∧ q ∉ front s t {d})) :
    ∃ x ∈ burn s (t+1), value d x = value d p ∧ height e x = H s (t+1) e := by
  obtain ⟨mq,_⟩ := past_active q goal
  have pos := nonneg s t e
  have le : value d p ≤ value d q := later.elim le_of_lt (fun h => h.1.le)
  obtain ⟨n,nt,x,mx,vx,hx⟩ := track100O e mq (show 0 ≤ value d p by omega) le
  rw [(top95O goal).1] at hx
  have kn := after100O w mx vx
  rcases le_or_gt (height e p) (height e x) with ge|lt
  · exact climb100O side w rk high free mx nt vx ge (by omega)
  have kt : k+2 ≤ t+1 := by
    by_contra! no
    have step := height_change s k d
    have rise := w.up
    have eq : k=t := by omega
    subst k
    rcases later with hi|⟨eq,miss⟩
    · have h := upperHeight100O hi
      have z : height d q ≤ H s (t+1) d := peak_lb _ mq
      omega
    have z := (sameBand94O w.single eq.symm).1
    refine miss (mem_filter.mpr ⟨mq,d,mem_singleton.mpr rfl,?_⟩)
    intro y my
    have ub : height d y ≤ H s t d := peak_lb _ my
    omega
  exact climb100O side w rk high free w.hit kt rfl le_rfl (by omega)

theorem access100O (side : sides d a e) (w : Edge94O s k d a p)
    (high : M s t e < value d p) (start : M s (r+1) d < value d p)
    (bound : value d p ≤ Z) (goal : Trigger100O s t d e Z) :
    value d p ∈ spent97O s r t (univ.erase e) d ∨
    value d p ∈ (low99O s t d e Z).image (value d) := by
  by_cases paid : value d p ∈ spent97O s r t (univ.erase e) d
  · exact .inl paid
  have rk : r ≤ k := by
    by_contra! bad
    have x : value d p ≤ M s (r+1) d := peak_lb _ (burn_mono s (show k+2 ≤ r+1 by omega) w.hit)
    omega
  obtain ⟨q,mq,h⟩ := goal
  have later : value d p < value d q ∨ (value d p = value d q ∧ q ∉ front s t {d}) := by
    rcases h with z|⟨z,miss⟩
    · exact .inl (by omega)
    rcases bound.eq_or_lt with x|x
    · exact .inr ⟨by omega,miss⟩
    exact .inl (by omega)
  obtain ⟨x,mx,vx,hx⟩ := bridge100O side w rk high paid mq later
  have xe : x ∈ front s t {e} := by
    refine mem_filter.mpr ⟨mx,e,mem_singleton.mpr rfl,?_⟩
    intro y my
    rw [hx,←(top95O mq).1]
    exact (past_active q mq).2 y my
  have free := terminal100O side xe (show M s t e < value d x by omega)
    ⟨q,mq,by rw [vx]; exact later⟩
  exact .inr (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨xe,free⟩,by omega⟩,vx⟩)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Grants100O.lean

```lean
import Climb100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {W Z x y : ℤ}

noncomputable def grants100O (s : Strategy) (r : ℕ) (d a : D) (Z : ℤ) : Finset ℤ := by
  classical
  exact (Ioc (M s (r+1) d) Z).filter fun z =>
    ∃ k p, Edge94O s k d a p ∧ value d p = z

theorem grantMem100O :
    x ∈ grants100O s r d a Z ↔ M s (r+1) d < x ∧ x ≤ Z ∧
      ∃ k p, Edge94O s k d a p ∧ value d p = x := by
  simp only [grants100O,mem_filter,mem_Ioc,and_assoc]

theorem grantSize100O (s : Strategy) (r : ℕ) (d a : D) (base : M s (r+1) d ≤ Z) :
    ((grants100O s r d a Z).card:ℤ) ≤ Z - M s (r+1) d := by
  classical
  have z : (grants100O s r d a Z).card ≤ (Ioc (M s (r+1) d) Z).card :=
    card_le_card (filter_subset _ _)
  rw [Int.card_Ioc] at z
  omega

/-- Between two cutoffs every newly counted row uses either an existing
outside site or an additional retained site on the terminal e front. -/
theorem cascade100O (side : sides d a e)
    (wz : W ≤ Z) (early : M s t e ≤ W) (goal : Trigger100O s t d e Z) :
    ((grants100O s r d a Z).card:ℤ) - (grants100O s r d a W).card ≤
      bank100O s r t d e Z - bank100O s r t d e W := by
  have gu : grants100O s r d a W ⊆ grants100O s r d a Z := by
    intro x m
    obtain ⟨a,b,h⟩ := grantMem100O.mp m
    exact grantMem100O.mpr ⟨a,b.trans wz,h⟩
  have u : topRows100O s r t d e Z ⊆ topRows100O s r t d e W := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,wz.trans_lt b⟩
  have l : low99O s t d e W ⊆ low99O s t d e Z := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,b.trans wz⟩
  have sub : grants100O s r d a Z \ grants100O s r d a W ⊆
      (topRows100O s r t d e W \ topRows100O s r t d e Z) ∪
      (low99O s t d e Z \ low99O s t d e W).image (value d) := by
    intro x m
    obtain ⟨m,no⟩ := mem_sdiff.mp m
    obtain ⟨start,bound,k,p,w,rfl⟩ := grantMem100O.mp m
    have hi : W < value d p := by
      by_contra! bad
      exact no (grantMem100O.mpr ⟨start,bad,k,p,w,rfl⟩)
    rcases access100O side w (early.trans_lt hi) start bound goal with g|g
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨g,hi⟩,
        fun z => (not_lt_of_ge bound) (mem_filter.mp z).2⟩)
    obtain ⟨q,mq,eq⟩ := mem_image.mp g
    exact mem_union_right _ (mem_image.mpr ⟨q,mem_sdiff.mpr ⟨mq,fun z => by
      have := (mem_filter.mp z).2; omega⟩,eq⟩)
  have h := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  have x := card_sdiff_add_card_eq_card gu
  have y := card_sdiff_add_card_eq_card u
  have z := card_sdiff_add_card_eq_card l
  unfold bank100O
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cascade100O.lean

```lean
import Grants100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {W Z x y : ℤ}

/-- Any row threshold already reached by e, or covered by e's mass,
funds the entire prefix. Descend on the row number at first contact. -/
theorem prefix100O {t : ℕ} {Z : ℤ} (side : sides d a e) (rt : r ≤ t)
    (base : M s (r+1) d ≤ Z)
    (choice : Z ≤ M s t e ∨ Trigger100O s t d e Z) :
    ((grants100O s r d a Z).card:ℤ) + credit s r univ - core100O s r d ≤
      bank100O s r t d e Z := by
  have size := grantSize100O s r d a base
  obtain ⟨u,ru,ut,off,hit⟩ := firstContact100O rt choice
  have before := noContact100O side ru base off
  have rise : bank100O s r u d e Z ≤ bank100O s r t d e Z := bankMono100O side s r Z ut
  rcases base.eq_or_lt with eq|gt
  · have nz := nonneg s u e
    omega
  rcases le_or_gt Z (M s u e) with l|big
  · have nz := nonneg s (r+1) d
    omega
  have trigger := hit.resolve_left (not_le_of_gt big)
  let W := max (M s (r+1) d) (M s u e)
  have low : M s (r+1) d ≤ W := le_max_left _ _
  have high : M s u e ≤ W := le_max_right _ _
  have small : W < Z := by unfold W; omega
  have previous : Trigger100O s u d e W := by
    obtain ⟨p,m,h⟩ := trigger
    refine ⟨p,m,.inl ?_⟩
    rcases h with hi|⟨eq,_⟩ <;> omega
  have price := prefix100O side ru low (.inr previous)
  have extra := cascade100O (r:=r) side small.le high trigger
  omega
termination_by (Z-M s (r+1) d).toNat
decreasing_by omega

theorem atMass100O (side : sides d a e) (rt : r ≤ t) :
    ((grants100O s r d a (max (M s (r+1) d) (M s t e))).card:ℤ) +
        credit s r univ - core100O s r d ≤
      bank100O s r t d e (max (M s (r+1) d) (M s t e)) := by
  rcases le_total (M s (r+1) d) (M s t e) with le|le
  · rw [max_eq_right le]
    exact prefix100O side rt le (.inl le_rfl)
  rw [max_eq_left le]
  have init := firstBank100O s r d e (M s (r+1) d) le_rfl
  have rise : bank100O s r r d e (M s (r+1) d) ≤ bank100O s r t d e (M s (r+1) d) :=
    bankMono100O side s r _ rt
  have small := grantSize100O s r d a le_rfl
  have nz := nonneg s r e
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Covered100O.lean

```lean
import Cascade100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k T r : ℕ} {d a e : D} {p q : V} {x y : ℤ}

/-- Every row at or below the chosen mass cutoff is funded by the
prefix theorem. Above it, use actual outside guards only. -/
noncomputable def covered100O (s : Strategy) (r T : ℕ) (d a e : D) :=
  let W := max (M s (r+1) d) (M s T e)
  grants100O s r d a W ∪ topRows100O s r T d e W

noncomputable def before100O (s : Strategy) (r T : ℕ) (d a e : D) (x : ℤ) :=
  ((covered100O s r T d a e).filter (fun i => i ≤ x)).card

theorem beforeStep100O (s : Strategy) (r T : ℕ) (d a e : D) (lt : x < y) :
    before100O s r T d a e x ≤ before100O s r T d a e y ∧
    (y ∈ covered100O s r T d a e → before100O s r T d a e x < before100O s r T d a e y) := by
  have sub : (covered100O s r T d a e).filter (fun i => i ≤ x) ⊆
      (covered100O s r T d a e).filter (fun i => i ≤ y) := by
    intro i mi
    obtain ⟨m,v⟩ := mem_filter.mp mi
    exact mem_filter.mpr ⟨m,v.trans lt.le⟩
  refine ⟨card_le_card sub,fun m => card_lt_card ⟨sub,?_⟩⟩
  intro rev
  have z := (mem_filter.mp (rev (mem_filter.mpr ⟨m,le_refl _⟩))).2
  omega

theorem coveredMem100O (side : sides d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k) (base : M s (r+1) d < value d p) (kt : k+2 ≤ T+1)
    (time : (k:ℤ) + 2 + H s (T+1) e ≤ (T:ℤ) + height e p) :
    value d p ∈ covered100O s r T d a e := by
  rcases le_or_gt (value d p) (max (M s (r+1) d) (M s T e)) with low|hi
  · exact mem_union_left _ (grantMem100O.mpr ⟨base,low,k,p,w,rfl⟩)
  have room : Row98O s (r+1) T d a (value d p - 1) := by
    intro j _ jt y my
    have z := offWing100O side jt.le my
    omega
  exact mem_union_right _
    (mem_filter.mpr ⟨strip98O side w rk (notMem_erase _ _) room kt time,hi⟩)

theorem coveredBound100O (side : sides d a e) (rt : r ≤ T) (x : ℤ) :
    (before100O s r T d a e x:ℤ) + credit s r univ - core100O s r d ≤
      credit s T univ + M s T e - core100O s T d := by
  let W := max (M s (r+1) d) (M s T e)
  have h := atMass100O (s:=s) side rt
  have z := split100O s T d e W
  have bound : before100O s r T d a e x ≤
      (grants100O s r d a W).card + (topRows100O s r T d e W).card :=
    (card_le_card (filter_subset _ _)).trans (card_union_le _ _)
  unfold bank100O at h
  unfold W at z bound
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Growth100O.lean

```lean
import Covered100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t n T : ℕ} {d a e : D} {p q : V}

theorem one100O (onD : active s t d) :
    ((front s (t+1) {d}).card:ℤ) + core100O s t d ≤
      (front s t {d}).card + core100O s (t+1) d + firstGain95O t d := by
  have x := card_le_card (childSub96O onD)
  have y := child100O s t d
  omega

theorem two100O (onD : active s t d) (next : active s (t+1) d) :
    ((front s (t+2) {d}).card:ℤ) + core100O s t d ≤
      (front s t {d}).card + core100O s (t+2) d + 1 := by
  have x := one100O onD
  have y : ((front s (t+2) {d}).card:ℤ) + core100O s (t+1) d ≤
      (front s (t+1) {d}).card + core100O s (t+2) d + firstGain95O (t+1) d := one100O next
  have z := gainsPair96O d t
  omega

/-- Unless the highest e-coordinate grows, a predicted child is
absent at one of the two steps. This cancels the uncharged unit. -/
theorem quiet100O (side : sides d a e) (onD : active s t d) (next : active s (t+1) d)
    (z : Apex96O s (t+2) d e p) (m : q ∈ front s t {d}) (win : height e p ≤ height e q) :
    ((front s (t+2) {d}).card:ℤ) + core100O s t d ≤
      (front s t {d}).card + core100O s (t+2) d := by
  have x := child100O s t d
  have y : ((children96O s (t+1) d).card:ℤ) + core100O s (t+1) d ≤
      (front s (t+1) {d}).card + core100O s (t+2) d + firstGain95O (t+1) d := child100O s (t+1) d
  have g := gainsPair96O d t
  have sub := childSub96O onD
  have sub' : front s (t+2) {d} ⊆ children96O s (t+1) d := childSub96O next
  obtain ⟨u,mu,eu⟩ := ray96O side q
  by_cases hit : u ∈ front s (t+1) {d}
  · obtain ⟨v,mv,ev⟩ := ray96O side u
    have small := card_le_card sub
    have strict : front s (t+2) {d} ⊂ children96O s (t+1) d := by
      refine ⟨sub',fun rev => ?_⟩
      have hi := z.2 v (rev (mem_biUnion.mpr ⟨u,hit,mv⟩))
      omega
    have drop := card_lt_card strict
    omega
  · have small := card_le_card sub'
    have strict : front s (t+1) {d} ⊂ children96O s t d :=
      ⟨sub,fun rev => hit (rev (mem_biUnion.mpr ⟨q,m,mu⟩))⟩
    have drop := card_lt_card strict
    omega

/-- Two steps from one nonbranching front to the next. If the upper
endpoint moves toward e, coveredMem100O pays for the new row. If it
does not move, quiet100O accounts for the missing predicted child. -/
theorem pairCost100O (side : sides d a e) (on0 : active s n d)
    (on1 : active s (n+1) d) (on2 : active s (n+2) d) (late : n+2 ≤ T)
    (rn : r ≤ n)
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (nb : ¬ branches p d)
    (time : (n:ℤ)+3+H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s (n+2) {d}).card:ℤ) + core100O s n d + before100O s r T d a e (value d q) ≤
      (front s n {d}).card + core100O s (n+2) d + before100O s r T d a e (value d p) := by
  have up : height d p = H s (n+1) d + 2 := by
    have h : height d p = H s (n+3) d := (top95O z.1).1
    have a : H s (n+2) d ≤ H s (n+1) d + 1 := height_change s (n+1) d
    have b : H s (n+3) d ≤ H s (n+2) d + 1 := height_change s (n+2) d
    change H s (n+1) d < H s (n+2) d at on1
    change H s (n+2) d < H s (n+3) d at on2
    omega
  have old := (top95O m.1).1
  have v := (older94O (show height d p = height d q + 2 by omega) e).2.1
  have bill := beforeStep100O s r T d a e (show value d q < value d p by omega)
  by_cases le : height e p ≤ height e q
  · have small := quiet100O side on0 on1 z m.1 le
    omega
  have no : ¬∃ x ∈ burn s (n+1), height d x = H s (n+1) d ∧ height e p ≤ height e x := by
    rintro ⟨x,mx,xh,xe⟩
    refine le (xe.trans (m.2 x (mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,?_⟩)))
    intro y my
    have u : height d y ≤ H s n d := peak_lb _ my
    unfold active at on0
    omega
  have w := fromEdge94O side (past_active p z.1).1 up nb no
  have base : M s (r+1) d < value d p := by
    have small : M s (r+1) d ≤ M s (n+1) d := peak_mono _ _ (by omega)
    have mx := labelMax98O m.1
    omega
  have paid := bill.2 (coveredMem100O side w (r:=r) (T:=T)
    (by omega) base (by omega) (by omega))
  have raw := two100O on0 on1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series100O.lean

```lean
import Growth100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {r t T : ℕ} {d a e : D} {p : V}

theorem series100O (side : sides d a e) (kt : r ≤ t) (tt : t ≤ T)
    (run : ∀ j, r ≤ j → j ≤ t → active s j d)
    (m : Apex96O s t d e p)
    (time : (t:ℤ)+1 + H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s t {d}).card:ℤ) + core100O s r d ≤ (front s r {d}).card + firstGain95O r d +
      core100O s t d + before100O s r T d a e (value d p) := by
  have pos : 0 ≤ firstGain95O r d := by unfold firstGain95O; split <;> omega
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases init : t = r
    · subst t
      omega
    cases t with
    | zero => omega
    | succ u =>
      have ku : r ≤ u := by omega
      have onU := run _ ku (by omega)
      have onS := run (u+1) kt le_rfl
      have onestep := one100O onU
      by_cases twice : u = r
      · subst u
        omega
      obtain ⟨q,mq⟩ := apexExists96O e onU
      obtain ⟨h1,v1⟩ := previous96O onU m mq
      have qt : (u:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e q := by omega
      by_cases br : branches p d
      · have c := firstEq95O m.1
        rw [if_pos br] at c
        have z := gainsPair96O d u
        have b : before100O s r T d a e (value d q) ≤ before100O s r T d a e (value d p) := by
          rcases v1.eq_or_lt with w|w
          · rw [w]
          exact (beforeStep100O s r T d a e w).1
        have prev := ih u (by omega) ku (by omega)
          (fun j l r => run j l (by omega)) mq qt
        omega
      cases u with
      | zero => omega
      | succ n =>
        have kn : r ≤ n := by omega
        have onN := run _ kn (by omega)
        obtain ⟨x,mx⟩ := apexExists96O e onN
        have prev := (previous96O onN mq mx).1
        have xt : (n:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e x := by omega
        have ret := ih n (by omega) kn (by omega)
          (fun j l r => run j l (by omega)) mx xt
        have pay := pairCost100O side onN onU onS tt kn m mx br (by omega)
        change ((front s (n+2) {d}).card:ℤ) + core100O s r d ≤
          (front s r {d}).card + firstGain95O r d + core100O s (n+2) d +
          before100O s r T d a e (value d p)
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Universal100O.lean

```lean
import Series100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r v t : ℕ} {d a e : D}

/-- Growth from an arbitrary starting datum. Both flanks and the
outer wings may restart freely during the run. -/
theorem datum100O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) ≤ ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s t univ - credit s r univ + M s t e ∨ Short97O s v t d a e := by
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rv le_rfl)
  rcases le_or_gt ((v:ℤ)+1 + H s (t+1) e) ((t:ℤ)+height e p) with time|short
  · have bill := series100O side rv vt run mp time
    have cap := coveredBound100O (s:=s) side (rv.trans vt) (value d p)
    have mono : core100O s v d ≤ core100O s t d := coreMono100O s d vt
    left
    omega
  exact Or.inr (short97O side mp short)

theorem run100O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (start : r=0 ∨ ¬active s (r-1) d)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) ≤ M s t e + credit s t univ ∨ Short97O s v t d a e := by
  have price := datum100O side rv vt run
  have init := setup99O side start
  exact price.imp_left (fun _ => by omega)

theorem start100O (now : active s v d) :
    ∃ r, r ≤ v ∧ (r=0 ∨ ¬active s (r-1) d) ∧ ∀ j, r ≤ j → j ≤ v → active s j d := by
  induction v with
  | zero => exact ⟨0,le_rfl,.inl rfl,fun j _ h => (show j=0 by omega).symm ▸ now⟩
  | succ v ih =>
    by_cases onV : active s v d
    · obtain ⟨r,rv,start,run⟩ := ih onV
      refine ⟨r,by omega,start,?_⟩
      intro j l h
      rcases h.eq_or_lt with eq|lt
      · exact eq.symm ▸ now
      exact run j l (by omega)
    exact ⟨v+1,le_rfl,.inr onV,fun j l h => (show j=v+1 by omega).symm ▸ now⟩

/-- For any dates v ≤ t, the size of the individual d front at v
is bounded by the final mass in the neighbouring direction e plus
global credit, unless the available time is short. -/
theorem universal100O (side : sides d a e) (s : Strategy) (vt : v ≤ t) :
    ((front s v {d}).card:ℤ) ≤ M s t e + credit s t univ ∨ Short97O s v t d a e := by
  by_cases act : active s v d
  · obtain ⟨r,rv,start,run⟩ := start100O act
    exact run100O side rv vt start run
  have f : front s v {d} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    exact act (active_iff.mpr ⟨p,past_active p h⟩)
  have init := first_credit s
  have h : credit s 0 univ ≤ credit s t univ := credit_mono s _ (Nat.zero_le t)
  have pos := nonneg s t e
  rw [f,card_empty]
  exact .inl (by omega)

theorem height100O (side : sides d a e) (s : Strategy) (vt : v ≤ t) :
    2*((front s v {d}).card:ℤ) ≤
      H s t e + bonus e + 6 + 2*(credit s t univ - 3) ∨ Short97O s v t d a e := by
  have h : 2*M s t e - bonus e ≤ H s t e := short_step s t e
  exact (universal100O side s vt).imp_left (fun _ => by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Path104O.lean

```lean
import Universal100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {W Z : ℤ}

theorem offWing104O (side : sides d a e) (rn : r ≤ n) (nt : n ≤ t)
    (m : p ∈ front s n {opp a}) : value d p ≤ M s (r+1) d + (M s t e - M s r e) := by
  obtain ⟨x,mx,xh⟩ := peak_witness (height e) s r
  change height e x = H s r e at xh
  have a0 := (past_active p m).2 x (burn_mono s rn mx)
  rw [heightFlip94O,heightFlip94O] at a0
  have dx : value d x ≤ M s (r+1) d := peak_lb _ (burn_mono s (Nat.le_succ _) mx)
  have rel := coord94O side x
  have start : 2*M s r e - bonus e ≤ H s r e := short_step s r e
  have e1 : height e p ≤ H s (t+1) e :=
    peak_lb _ (burn_mono s (Nat.succ_le_succ nt) (past_active p m).1)
  have z := coord94O side p
  have ub := bonus_upper s t e
  have step := height_change s t e
  omega

/-- The landing site on a high row belongs only to e. -/
theorem terminal104O (side : sides d a e) (rt : r ≤ t) (goal : q ∈ front s t {e})
    (high : M s (r+1) d + (M s t e - M s r e) < value d q)
    (later : ∃ y ∈ front s t {e}, value d q < value d y ∨
      (value d q = value d y ∧ y ∉ front s t {d})) :
    q ∉ front s t (univ.erase e) := by
  obtain ⟨mq,qe⟩ := past_active q goal
  have miss : ¬past (burn s t) d q := by
    obtain ⟨y,my,h⟩ := later
    intro old
    have z := past_max s t mq old y (past_active y my).1
    rcases h with lt|⟨same,no⟩
    · exact (not_lt_of_ge z) (upperHeight100O lt)
    have c := (top95O my).2.trans (top95O goal).2.symm
    have eq : height d y = height d q := by unfold height; rw [c,same]
    exact no (mem_filter.mpr ⟨(past_active y my).1,d,mem_singleton.mpr rfl,
      fun x mx => by rw [eq]; exact old x mx⟩)
  intro inside
  obtain ⟨_,i,mi,pi⟩ := mem_filter.mp inside
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact miss pi
  · have z := pi origin (origin_burn s t)
    rw [(origin_val (opp d)).2,heightFlip94O] at z
    have b := bitdiff d q
    have u := nonneg s (r+1) d
    have h : M s r e ≤ M s t e := peak_mono _ _ rt
    unfold height at z
    omega
  · have h : sides e d (opp i) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have eq : opp (opp i) = i := by fin_cases i <;> decide
    apply miss
    exact sidePast95O h qe (by rw [eq]; exact pi)
  · exact (not_lt_of_ge (offWing104O side rt le_rfl (mem_filter.mpr
      ⟨mq,opp a,mem_singleton.mpr rfl,pi⟩))) high
  · exact (mem_erase.mp mi).1 rfl
  have x := pi origin (origin_burn s t)
  have y := qe origin (origin_burn s t)
  rw [heightFlip94O,heightFlip94O] at x
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Climb104O.lean

```lean
import Path104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {Z : ℤ}

/-- Follow the constant-label line until it meets the target e height.
Any guard met strictly above the original endpoint pays the row. -/
theorem climb104O (side : sides d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k) (high : M s (r+1) d + (M s t e - M s r e) < value d p)
    (free : value d p ∉ spent97O s r t (univ.erase e) d)
    (m : q ∈ burn s n) (nt : n ≤ t+1) (same : value d q = value d p)
    (ge : height e p ≤ height e q)
    (time : H s (t+1) e + n ≤ height e q + ((t:ℤ)+1)) :
    ∃ x ∈ burn s (t+1), value d x = value d p ∧ height e x = H s (t+1) e := by
  have room : Row98O s (r+1) t d a (value d p-1) := by
    intro j _ jt y my
    have z := offWing104O side (by omega : r ≤ j) jt.le my
    omega
  have along (u : ℕ) (lo : n ≤ u) (hi : u ≤ t+1) :
      ∃ x ∈ burn s u, value d x = value d p ∧
        min (H s (t+1) e + n) (height e q + u) ≤ height e x + n := by
    induction u,lo using Nat.le_induction with
    | base => exact ⟨q,m,same,by omega⟩
    | succ u _ ih =>
      obtain ⟨x,mx,vx,hx⟩ := ih (by omega)
      by_cases top : H s (t+1) e ≤ height e x
      · exact ⟨x,burn_mono s (Nat.le_succ u) mx,vx,by omega⟩
      obtain ⟨y,xy,vy,ey⟩ := along94O side x
      have eq := vy.trans vx
      rcases spread mx xy with hit|guard
      · exact ⟨y,hit,eq,by omega⟩
      exfalso
      have more : height e p < height e y := by omega
      have g : y ∈ seen s u := mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,mx,xy⟩,guard⟩
      obtain ⟨j,kj,ju,fresh⟩ := seenCross94O g (unseen94O side w eq more)
      exact free (stripBill98O side w kj (by omega) rk (notMem_erase _ _) room eq more fresh)
  obtain ⟨x,mx,vx,hx⟩ := along _ nt le_rfl
  have ub : height e x ≤ H s (t+1) e := peak_lb _ mx
  exact ⟨x,mx,vx,by omega⟩

/-- A site reaching e at or beyond the row supplies a suitable point
of departure, even when the original apex lacks sufficient time. -/
theorem bridge104O (side : sides d a e) (w : Edge94O s k d a p) (rt : r ≤ t)
    (rk : r ≤ k) (high : M s (r+1) d + (M s t e - M s r e) < value d p)
    (free : value d p ∉ spent97O s r t (univ.erase e) d)
    (goal : q ∈ front s t {e})
    (later : value d p < value d q ∨
      (value d p = value d q ∧ q ∉ front s t {d})) :
    ∃ x ∈ burn s (t+1), value d x = value d p ∧ height e x = H s (t+1) e := by
  obtain ⟨mq,_⟩ := past_active q goal
  have pos := nonneg s (r+1) d
  have mone : M s r e ≤ M s t e := peak_mono _ _ rt
  have le : value d p ≤ value d q := later.elim le_of_lt (fun h => h.1.le)
  obtain ⟨n,nt,x,mx,vx,hx⟩ := track100O e mq (show 0 ≤ value d p by omega) le
  rw [(top95O goal).1] at hx
  have kn := after100O w mx vx
  rcases le_or_gt (height e p) (height e x) with ge|lt
  · exact climb104O side w rk high free mx nt vx ge (by omega)
  have kt : k+2 ≤ t+1 := by
    by_contra! no
    have step := height_change s k d
    have rise := w.up
    have eq : k=t := by omega
    subst k
    rcases later with hi|⟨eq,miss⟩
    · have h := upperHeight100O hi
      have z : height d q ≤ H s (t+1) d := peak_lb _ mq
      omega
    have z := (sameBand94O w.single eq.symm).1
    refine miss (mem_filter.mpr ⟨mq,d,mem_singleton.mpr rfl,?_⟩)
    intro y my
    have ub : height d y ≤ H s t d := peak_lb _ my
    omega
  exact climb104O side w rk high free w.hit kt rfl le_rfl (by omega)

theorem access104O (side : sides d a e) (w : Edge94O s k d a p) (rt : r ≤ t)
    (high : M s (r+1) d + (M s t e - M s r e) < value d p) (start : M s (r+1) d < value d p)
    (bound : value d p ≤ Z) (goal : Trigger100O s t d e Z) :
    value d p ∈ spent97O s r t (univ.erase e) d ∨
    value d p ∈ (low99O s t d e Z).image (value d) := by
  by_cases paid : value d p ∈ spent97O s r t (univ.erase e) d
  · exact .inl paid
  have rk : r ≤ k := by
    by_contra! bad
    have x : value d p ≤ M s (r+1) d := peak_lb _ (burn_mono s (show k+2 ≤ r+1 by omega) w.hit)
    omega
  obtain ⟨q,mq,h⟩ := goal
  have later : value d p < value d q ∨ (value d p = value d q ∧ q ∉ front s t {d}) := by
    rcases h with z|⟨z,miss⟩
    · exact .inl (by omega)
    rcases bound.eq_or_lt with x|x
    · exact .inr ⟨by omega,miss⟩
    exact .inl (by omega)
  obtain ⟨x,mx,vx,hx⟩ := bridge104O side w rt rk high paid mq later
  have xe : x ∈ front s t {e} := by
    refine mem_filter.mpr ⟨mx,e,mem_singleton.mpr rfl,?_⟩
    intro y my
    rw [hx,←(top95O mq).1]
    exact (past_active q mq).2 y my
  have free := terminal104O side rt xe (show M s (r+1) d + (M s t e - M s r e) < value d x by omega)
    ⟨q,mq,by rw [vx]; exact later⟩
  exact .inr (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨xe,free⟩,by omega⟩,vx⟩)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Grants104O.lean

```lean
import Climb104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {W Z x y : ℤ}

/-- Between two cutoffs every newly counted row uses either an existing
outside site or an additional retained site on the terminal e front. -/
theorem cascade104O (side : sides d a e) (rt : r ≤ t)
    (wz : W ≤ Z) (early : M s (r+1) d + (M s t e - M s r e) ≤ W) (goal : Trigger100O s t d e Z) :
    ((grants100O s r d a Z).card:ℤ) - (grants100O s r d a W).card ≤
      bank100O s r t d e Z - bank100O s r t d e W := by
  have gu : grants100O s r d a W ⊆ grants100O s r d a Z := by
    intro x m
    obtain ⟨a,b,h⟩ := grantMem100O.mp m
    exact grantMem100O.mpr ⟨a,b.trans wz,h⟩
  have u : topRows100O s r t d e Z ⊆ topRows100O s r t d e W := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,wz.trans_lt b⟩
  have l : low99O s t d e W ⊆ low99O s t d e Z := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,b.trans wz⟩
  have sub : grants100O s r d a Z \ grants100O s r d a W ⊆
      (topRows100O s r t d e W \ topRows100O s r t d e Z) ∪
      (low99O s t d e Z \ low99O s t d e W).image (value d) := by
    intro x m
    obtain ⟨m,no⟩ := mem_sdiff.mp m
    obtain ⟨start,bound,k,p,w,rfl⟩ := grantMem100O.mp m
    have hi : W < value d p := by
      by_contra! bad
      exact no (grantMem100O.mpr ⟨start,bad,k,p,w,rfl⟩)
    rcases access104O side w rt (early.trans_lt hi) start bound goal with g|g
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨g,hi⟩,
        fun z => (not_lt_of_ge bound) (mem_filter.mp z).2⟩)
    obtain ⟨q,mq,eq⟩ := mem_image.mp g
    exact mem_union_right _ (mem_image.mpr ⟨q,mem_sdiff.mpr ⟨mq,fun z => by
      have := (mem_filter.mp z).2; omega⟩,eq⟩)
  have h := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  have x := card_sdiff_add_card_eq_card gu
  have y := card_sdiff_add_card_eq_card u
  have z := card_sdiff_add_card_eq_card l
  unfold bank100O
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cascade104O.lean

```lean
import Grants104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {W Z x y : ℤ}

/-- Any row threshold already reached by e, or covered by e's mass,
funds the entire prefix. Descend on the row number at first contact. -/
theorem firstContact104O (rt : r ≤ t)
    (choice : Z ≤ M s (r+1) d + (M s t e - M s r e) ∨ Trigger100O s t d e Z) :
    ∃ u, r ≤ u ∧ u ≤ t ∧ (∀ j, r ≤ j → j < u → ¬Trigger100O s j d e Z) ∧
      (Z ≤ M s (r+1) d + (M s u e - M s r e) ∨ Trigger100O s u d e Z) := by
  classical
  by_cases some : ∃ j, r ≤ j ∧ j ≤ t ∧ Trigger100O s j d e Z
  · obtain ⟨rj,jt,g⟩ := Nat.find_spec some
    refine ⟨Nat.find some,rj,jt,?_,.inr g⟩
    intro j l h f
    exact Nat.find_min some h ⟨l,by omega,f⟩
  exact ⟨t,rt,le_rfl,fun j l h f => some ⟨j,l,h.le,f⟩,choice⟩

theorem prefix104O {t : ℕ} {Z : ℤ} (side : sides d a e) (rt : r ≤ t)
    (base : M s (r+1) d ≤ Z)
    (choice : Z ≤ M s (r+1) d + (M s t e - M s r e) ∨ Trigger100O s t d e Z) :
    ((grants100O s r d a Z).card:ℤ) + M s r e + credit s r univ - core100O s r d ≤
      bank100O s r t d e Z := by
  have size := grantSize100O s r d a base
  obtain ⟨u,ru,ut,off,hit⟩ := firstContact104O rt choice
  have before := noContact100O side ru base off
  have rise : bank100O s r u d e Z ≤ bank100O s r t d e Z := bankMono100O side s r Z ut
  rcases base.eq_or_lt with eq|gt
  · have nz : M s r e ≤ M s u e := peak_mono _ _ ru
    omega
  rcases le_or_gt Z (M s (r+1) d + (M s u e - M s r e)) with l|big
  · have nz := nonneg s (r+1) d
    omega
  have trigger := hit.resolve_left (not_le_of_gt big)
  let W := M s (r+1) d + (M s u e - M s r e)
  have mono : M s r e ≤ M s u e := peak_mono _ _ ru
  have low : M s (r+1) d ≤ W := by unfold W; omega

  have small : W < Z := by unfold W; omega
  have previous : Trigger100O s u d e W := by
    obtain ⟨p,m,h⟩ := trigger
    refine ⟨p,m,.inl ?_⟩
    rcases h with hi|⟨eq,_⟩ <;> omega
  have price := prefix104O side ru low (.inr previous)
  have extra := cascade104O side ru small.le le_rfl trigger
  omega
termination_by (Z-M s (r+1) d).toNat
decreasing_by omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Covered104O.lean

```lean
import Cascade104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k T r : ℕ} {d a e : D} {p q : V} {x y : ℤ}

/-- Every row at or below the chosen mass cutoff is funded by the
prefix theorem. Above it, use actual outside guards only. -/
noncomputable def covered104O (s : Strategy) (r T : ℕ) (d a e : D) :=
  let W := M s (r+1) d + (M s T e - M s r e)
  grants100O s r d a W ∪ topRows100O s r T d e W

noncomputable def before104O (s : Strategy) (r T : ℕ) (d a e : D) (x : ℤ) :=
  ((covered104O s r T d a e).filter (fun i => i ≤ x)).card

theorem beforeStep104O (s : Strategy) (r T : ℕ) (d a e : D) (lt : x < y) :
    before104O s r T d a e x ≤ before104O s r T d a e y ∧
    (y ∈ covered104O s r T d a e → before104O s r T d a e x < before104O s r T d a e y) := by
  have sub : (covered104O s r T d a e).filter (fun i => i ≤ x) ⊆
      (covered104O s r T d a e).filter (fun i => i ≤ y) := by
    intro i mi
    obtain ⟨m,v⟩ := mem_filter.mp mi
    exact mem_filter.mpr ⟨m,v.trans lt.le⟩
  refine ⟨card_le_card sub,fun m => card_lt_card ⟨sub,?_⟩⟩
  intro rev
  have z := (mem_filter.mp (rev (mem_filter.mpr ⟨m,le_refl _⟩))).2
  omega

theorem coveredMem104O (side : sides d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k) (base : M s (r+1) d < value d p) (kt : k+2 ≤ T+1)
    (time : (k:ℤ) + 2 + H s (T+1) e ≤ (T:ℤ) + height e p) :
    value d p ∈ covered104O s r T d a e := by
  rcases le_or_gt (value d p) (M s (r+1) d + (M s T e - M s r e)) with low|hi
  · exact mem_union_left _ (grantMem100O.mpr ⟨base,low,k,p,w,rfl⟩)
  have room : Row98O s (r+1) T d a (value d p - 1) := by
    intro j _ jt y my
    have z := offWing104O side (by omega : r ≤ j) jt.le my
    omega
  exact mem_union_right _
    (mem_filter.mpr ⟨strip98O side w rk (notMem_erase _ _) room kt time,hi⟩)

theorem coveredBound104O (side : sides d a e) (rt : r ≤ T) (x : ℤ) :
    (before104O s r T d a e x:ℤ) + M s r e + credit s r univ - core100O s r d ≤
      credit s T univ + M s T e - core100O s T d := by
  let W := M s (r+1) d + (M s T e - M s r e)
  have mono : M s r e ≤ M s T e := peak_mono _ _ rt
  have h := prefix104O (s:=s) side rt (show M s (r+1) d ≤ W by unfold W; omega) (.inl le_rfl)
  have z := split100O s T d e W
  have bound : before104O s r T d a e x ≤
      (grants100O s r d a W).card + (topRows100O s r T d e W).card :=
    (card_le_card (filter_subset _ _)).trans (card_union_le _ _)
  unfold bank100O at h
  unfold W at z bound h
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Growth104O.lean

```lean
import Covered104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t n T : ℕ} {d a e : D} {p q : V}

/-- Two steps from one nonbranching front to the next. If the upper
endpoint moves toward e, coveredMem104O pays for the new row. If it
does not move, quiet100O accounts for the missing predicted child. -/
theorem pairCost104O (side : sides d a e) (on0 : active s n d)
    (on1 : active s (n+1) d) (on2 : active s (n+2) d) (late : n+2 ≤ T)
    (rn : r ≤ n)
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (nb : ¬ branches p d)
    (time : (n:ℤ)+3+H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s (n+2) {d}).card:ℤ) + core100O s n d + before104O s r T d a e (value d q) ≤
      (front s n {d}).card + core100O s (n+2) d + before104O s r T d a e (value d p) := by
  have up : height d p = H s (n+1) d + 2 := by
    have h : height d p = H s (n+3) d := (top95O z.1).1
    have a : H s (n+2) d ≤ H s (n+1) d + 1 := height_change s (n+1) d
    have b : H s (n+3) d ≤ H s (n+2) d + 1 := height_change s (n+2) d
    change H s (n+1) d < H s (n+2) d at on1
    change H s (n+2) d < H s (n+3) d at on2
    omega
  have old := (top95O m.1).1
  have v := (older94O (show height d p = height d q + 2 by omega) e).2.1
  have bill := beforeStep104O s r T d a e (show value d q < value d p by omega)
  by_cases le : height e p ≤ height e q
  · have small := quiet100O side on0 on1 z m.1 le
    omega
  have no : ¬∃ x ∈ burn s (n+1), height d x = H s (n+1) d ∧ height e p ≤ height e x := by
    rintro ⟨x,mx,xh,xe⟩
    refine le (xe.trans (m.2 x (mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,?_⟩)))
    intro y my
    have u : height d y ≤ H s n d := peak_lb _ my
    unfold active at on0
    omega
  have w := fromEdge94O side (past_active p z.1).1 up nb no
  have base : M s (r+1) d < value d p := by
    have small : M s (r+1) d ≤ M s (n+1) d := peak_mono _ _ (by omega)
    have mx := labelMax98O m.1
    omega
  have paid := bill.2 (coveredMem104O side w (r:=r) (T:=T)
    (by omega) base (by omega) (by omega))
  have raw := two100O on0 on1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series104O.lean

```lean
import Growth104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {r t T : ℕ} {d a e : D} {p : V}

theorem series104O (side : sides d a e) (kt : r ≤ t) (tt : t ≤ T)
    (run : ∀ j, r ≤ j → j ≤ t → active s j d)
    (m : Apex96O s t d e p)
    (time : (t:ℤ)+1 + H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s t {d}).card:ℤ) + core100O s r d ≤ (front s r {d}).card + firstGain95O r d +
      core100O s t d + before104O s r T d a e (value d p) := by
  have pos : 0 ≤ firstGain95O r d := by unfold firstGain95O; split <;> omega
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases init : t = r
    · subst t
      omega
    cases t with
    | zero => omega
    | succ u =>
      have ku : r ≤ u := by omega
      have onU := run _ ku (by omega)
      have onS := run (u+1) kt le_rfl
      have onestep := one100O onU
      by_cases twice : u = r
      · subst u
        omega
      obtain ⟨q,mq⟩ := apexExists96O e onU
      obtain ⟨h1,v1⟩ := previous96O onU m mq
      have qt : (u:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e q := by omega
      by_cases br : branches p d
      · have c := firstEq95O m.1
        rw [if_pos br] at c
        have z := gainsPair96O d u
        have b : before104O s r T d a e (value d q) ≤ before104O s r T d a e (value d p) := by
          rcases v1.eq_or_lt with w|w
          · rw [w]
          exact (beforeStep104O s r T d a e w).1
        have prev := ih u (by omega) ku (by omega)
          (fun j l r => run j l (by omega)) mq qt
        omega
      cases u with
      | zero => omega
      | succ n =>
        have kn : r ≤ n := by omega
        have onN := run _ kn (by omega)
        obtain ⟨x,mx⟩ := apexExists96O e onN
        have prev := (previous96O onN mq mx).1
        have xt : (n:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e x := by omega
        have ret := ih n (by omega) kn (by omega)
          (fun j l r => run j l (by omega)) mx xt
        have pay := pairCost104O side onN onU onS tt kn m mx br (by omega)
        change ((front s (n+2) {d}).card:ℤ) + core100O s r d ≤
          (front s r {d}).card + firstGain95O r d + core100O s (n+2) d +
          before104O s r T d a e (value d p)
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Datum104O.lean

```lean
import Series104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r v t : ℕ} {d a e : D}

/-- Growth from an arbitrary starting datum. Both flanks and the
outer wings may restart freely during the run. -/
theorem datum104O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) ≤ ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s t univ - credit s r univ + M s t e - M s r e ∨ Short97O s v t d a e := by
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rv le_rfl)
  rcases le_or_gt ((v:ℤ)+1 + H s (t+1) e) ((t:ℤ)+height e p) with time|short
  · have bill := series104O side rv vt run mp time
    have cap := coveredBound104O (s:=s) side (rv.trans vt) (value d p)
    have mono : core100O s v d ≤ core100O s t d := coreMono100O s d vt
    left
    omega
  exact Or.inr (short97O side mp short)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Reserve101O.lean

```lean
import Universal100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t r : ℕ} {d a e : D} {p q : V} {W Z x y B : ℤ}

/-- Any row threshold already reached by e, or covered by e's mass,
funds the entire prefix. Descend on the row number at first contact. -/
theorem prefix101O {t : ℕ} {Z : ℤ} (side : sides d a e) (rt : r ≤ t)
    (low : B ≤ M s (r+1) d)
    (fund : ∀ j, r ≤ j → j ≤ t → Trigger100O s j d e (M s (r+1) d) → B ≤ M s j e)
    (base : M s (r+1) d ≤ Z)
    (choice : Z ≤ M s t e ∨ Trigger100O s t d e Z) :
    ((grants100O s r d a Z).card:ℤ) + B + credit s r univ - core100O s r d ≤
      bank100O s r t d e Z := by
  have size := grantSize100O s r d a base
  obtain ⟨u,ru,ut,off,hit⟩ := firstContact100O rt choice
  have before := noContact100O side ru base off
  have rise : bank100O s r u d e Z ≤ bank100O s r t d e Z := bankMono100O side s r Z ut
  rcases base.eq_or_lt with eq|gt
  · have h : B ≤ M s u e := by
      rcases hit with le|trigger
      · omega
      rw [←eq] at trigger
      exact fund _ ru ut trigger
    omega
  rcases le_or_gt Z (M s u e) with l|big
  · have nz := nonneg s (r+1) d
    omega
  have trigger := hit.resolve_left (not_le_of_gt big)
  let W := max (M s (r+1) d) (M s u e)
  have leW : M s (r+1) d ≤ W := le_max_left _ _
  have high : M s u e ≤ W := le_max_right _ _
  have small : W < Z := by unfold W; omega
  have previous : Trigger100O s u d e W := by
    obtain ⟨p,m,h⟩ := trigger
    refine ⟨p,m,.inl ?_⟩
    rcases h with hi|⟨eq,_⟩ <;> omega
  have price := prefix101O side ru low (fun j l h => fund j l (h.trans ut)) leW (.inr previous)
  have extra := cascade100O (r:=r) side small.le high trigger
  omega
termination_by (Z-M s (r+1) d).toNat
decreasing_by omega

theorem atMass101O (side : sides d a e) (rt : r ≤ t)
    (low : B ≤ M s (r+1) d) (enough : B ≤ M s t e)
    (fund : ∀ j, r ≤ j → j ≤ t → Trigger100O s j d e (M s (r+1) d) → B ≤ M s j e) :
    ((grants100O s r d a (max (M s (r+1) d) (M s t e))).card:ℤ) +
        B + credit s r univ - core100O s r d ≤
      bank100O s r t d e (max (M s (r+1) d) (M s t e)) := by
  rcases le_total (M s (r+1) d) (M s t e) with le|le
  · rw [max_eq_right le]
    exact prefix101O side rt low fund le (.inl le_rfl)
  rw [max_eq_left le]
  by_cases hit : ∃ j, r ≤ j ∧ j ≤ t ∧ Trigger100O s j d e (M s (r+1) d)
  · obtain ⟨j,rj,jt,tr⟩ := hit
    have paid := prefix101O side rj low (fun i l h => fund i l (h.trans jt)) le_rfl (.inr tr)
    exact paid.trans (bankMono100O side s r _ jt)
  have h := noContact100O side rt (s:=s) le_rfl (fun j l u z => hit ⟨j,l,u.le,z⟩)
  have small := grantSize100O s r d a le_rfl
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Datum101O.lean

```lean
import Reserve101O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r v k t T : ℕ} {d a e : D} {B : ℤ}

theorem coveredBound101O (side : sides d a e) (rt : r ≤ T) (x : ℤ)
    (low : B ≤ M s (r+1) d) (enough : B ≤ M s T e)
    (fund : ∀ j, r ≤ j → j ≤ T → Trigger100O s j d e (M s (r+1) d) → B ≤ M s j e) :
    (before100O s r T d a e x:ℤ) + B + credit s r univ - core100O s r d ≤
      credit s T univ + M s T e - core100O s T d := by
  let W := max (M s (r+1) d) (M s T e)
  have h := atMass101O side rt low enough fund
  have z := split100O s T d e W
  have bound : before100O s r T d a e x ≤
      (grants100O s r d a W).card + (topRows100O s r T d e W).card :=
    (card_le_card (filter_subset _ _)).trans (card_union_le _ _)
  unfold bank100O at h
  unfold W at z bound
  omega

/-- Growth from an arbitrary starting datum. Both flanks and the
outer wings may restart freely during the run. -/
theorem datum101O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (low : B ≤ M s (r+1) d) (enough : B ≤ M s t e)
    (fund : ∀ j, r ≤ j → j ≤ t → Trigger100O s j d e (M s (r+1) d) → B ≤ M s j e)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) + B ≤ ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s t univ - credit s r univ + M s t e ∨ Short97O s v t d a e := by
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rv le_rfl)
  rcases le_or_gt ((v:ℤ)+1 + H s (t+1) e) ((t:ℤ)+height e p) with time|short
  · have bill := series100O side rv vt run mp time
    have cap := coveredBound101O side (rv.trans vt) (value d p) low enough fund
    have mono : core100O s v d ≤ core100O s t d := coreMono100O s d vt
    left
    omega
  exact Or.inr (short97O side mp short)

theorem slice101O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t) (kt : k ≤ t)
    (before : ∀ j, r ≤ j → j < k → ¬Trigger100O s j d e (M s (r+1) d))
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) + min (M s (r+1) d) (M s k e) ≤
      ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s t univ - credit s r univ + M s t e ∨ Short97O s v t d a e := by
  apply datum101O side rv vt (min_le_left _ _) ((min_le_right _ _).trans (peak_mono _ _ kt)) _ run
  intro j l _ hit
  have kj : k ≤ j := le_of_not_gt (fun h => before j l h hit)
  exact (min_le_right _ _).trans (peak_mono _ _ kj)

theorem direct101O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) + min (M s (r+1) d) (M s r e) ≤
      ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s t univ - credit s r univ + M s t e ∨ Short97O s v t d a e :=
  slice101O side rv vt (rv.trans vt) (fun _ l h => (not_lt_of_ge l h).elim) run

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Sharp101O.lean

```lean
import Datum101O
import Cap98O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {r v k t T : ℕ} {d a e : D}

theorem simple101O (side : sides d a e) (start : r=0 ∨ ¬active s (r-1) d) :
    ((front s r {d}).card:ℤ) + 1 ≤ credit s r univ := by
  have init := first_credit s
  cases r with
  | zero =>
    have h := firstSide98O s d
    unfold firstGain95O at h
    split at h <;> omega
  | succ u =>
    have miss : ¬active s u d := start.resolve_left (Nat.succ_ne_zero _)
    have x := birth99O side (mem_univ _) miss
    have z : credit s 0 univ ≤ credit s u univ := credit_mono s _ (Nat.zero_le u)
    omega

theorem seed101O (side : sides d a e) (start : r=0 ∨ ¬active s (r-1) d)
    (act : active s r d) :
    ((front s r {d}).card:ℤ) + firstGain95O r d + 1 ≤
      credit s r univ + min (M s (r+1) d) (M s r e) := by
  have first := setup98O side start
  have full := setup99O side start
  have one := simple101O side start
  have low := (eraseBound97O s r e).1
  rcases lt_or_ge (M s (r+1) d) 1 with zero|pos
  · have nz := nonneg s (r+1) d
    obtain ⟨p,m⟩ := apexExists96O e act
    have label := labelMax98O m.1
    have hi := (past_active p m.1).2 origin (origin_burn s r)
    rw [(origin_val d).2] at hi
    have f := firstEq95O m.1
    have nb : ¬branches p d := by
      unfold height at hi
      unfold branches
      rcases (Front.side d p).1 with x|x <;> rw [x] at hi ⊢ <;> omega
    rw [if_neg nb] at f
    omega
  omega

theorem run101O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (start : r=0 ∨ ¬active s (r-1) d)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) +
        max 1 (min (M s (r+1) d) (M s r e)) ≤ M s t e + credit s t univ ∨
      Short97O s v t d a e := by
  have price := direct101O side rv vt run
  have init := setup99O side start
  have seed := seed101O side start (run _ le_rfl rv)
  exact price.imp_left (fun _ => by omega)

/-- A sharper universal estimate, retaining the unit saved by the
initial growth allowance whenever two corners are unavailable. -/
theorem universal101O (side : sides d a e) (s : Strategy) (vt : v ≤ t) :
    ((front s v {d}).card:ℤ) ≤ M s t e + credit s t univ - 1 ∨
      Short97O s v t d a e := by
  by_cases act : active s v d
  · obtain ⟨r,rv,start,run⟩ := start100O act
    exact (run101O side rv vt start run).imp_left (fun _ => by omega)
  have f : front s v {d} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    exact act (active_iff.mpr ⟨p,past_active p h⟩)
  have init := first_credit s
  have h : credit s 0 univ ≤ credit s t univ := credit_mono s _ (Nat.zero_le t)
  have pos := nonneg s t e
  rw [f,card_empty]
  exact .inl (by omega)

theorem height101O (side : sides d a e) (s : Strategy) (vt : v ≤ t) :
    2*((front s v {d}).card:ℤ) ≤
      H s t e + bonus e + 4 + 2*(credit s t univ - 3) ∨ Short97O s v t d a e := by
  have h : 2*M s t e - bonus e ≤ H s t e := short_step s t e
  exact (universal101O side s vt).imp_left (fun _ => by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Restricted105O.lean

```lean
import Sharp101O
import Pin97
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D} {S T : Finset D}

theorem shrinkOff105O (ds : d ∈ S) (off : ¬active s k d) :
    credit s k (S.erase d) = credit s k S + M s k d := by
  have f : front s k (S.erase d) = front s k S := by
    apply restricted (erase_subset _ _)
    intro i m active
    exact mem_erase.mpr ⟨fun eq => off (eq ▸ active),m⟩
  have m : mass s k (S.erase d) = mass s k S - M s k d :=
    sum_erase_eq_sub ds
  unfold credit
  rw [f,m]
  omega

noncomputable def slack105O (s : Strategy) (k : ℕ) (a : D) :=
  mass s k univ - 2*(k:ℤ) - tick94 k a

theorem slackPos105O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k) :
    0 ≤ slack105O s k a := by
  have := forkKick94 h big
  unfold slack105O
  omega

/-- Remove G, or both G and B, before carrying the fork forward.
The retained sides still include the opposite pair a and its opposite
at the gate. -/
theorem retained105O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k ≤ v) (run : held94 s k v d a e)
    (sub : T ⊆ carrier94 a e) (pa : a ∉ T) (pd : opp a ∉ T) :
    v + 2 + slack105O s k a + tick94 v a + (∑ i ∈ T, paid s k i) + (rearTotal94O s v : ℤ) + spare94 s v ≤
      ((front s v (carrier94 a e \ T)).card:ℤ) + mass s v T := by
  let U := carrier94 a e \ T
  have sets : U = ((univ \ T).erase a).erase e := by
    ext i
    simp only [U,carrier94,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,mem_erase]
    tauto
  have ne : e ≠ a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have ain : a ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _,fun m =>
    (mem_sdiff.mp (sub m)).2 (mem_insert_self _ _)⟩
  have ein : e ∈ (univ \ T).erase a := mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_univ _,fun m =>
    (mem_sdiff.mp (sub m)).2 (mem_insert_of_mem (mem_singleton_self _))⟩⟩
  have init : credit s k U = credit s k (univ \ T) + M s k a + M s k e := by
    rw [sets,shrinkOff105O ein h.rightOff,shrinkOff105O ain h.leftOff]
  have before := history94O (c:=a) (n:=k) s k T (univ \ T)
    (fun i m h => (mem_sdiff.mp h).2 m)
    (mem_sdiff.mpr ⟨mem_univ _,pa⟩) (mem_sdiff.mpr ⟨mem_univ _,pd⟩)
    (by intro i _; have := pause_cases s k i; omega)
  have monotone : credit s k U - (rearTotal94O s k : ℤ) ≤
      credit s v U - (rearTotal94O s v : ℤ) := rearMono94O s U kv
  have mv : mass s v U + mass s v T = mass s v (carrier94 a e) := sum_sdiff sub
  have initMass := forkKick94 h big
  have advancement := massAdvance94 h.shape kv run
  have recost := massCarrier94 s k h.shape
  unfold slack105O
  rw [side_mass s k h.shape] at initMass ⊢
  change _ ≤ ((front s v U).card:ℤ) + mass s v T
  rw [init] at monotone
  unfold credit at before monotone
  unfold spare94
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair105O.lean

```lean
import Restricted105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D} {S T : Finset D}

theorem retainPair105O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k ≤ v) (run : held94 s k v d a e) (miss : ¬active s v (opp a)) :
    v + 2 + slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v : ℤ) + paid s k (opp d) + paid s k (opp e) ≤
      ((front s v {d}).card:ℤ) + M s v (opp d) + M s v (opp e) := by
  let T := ({opp d,opp e} : Finset D)
  have sets : T ⊆ carrier94 a e ∧
      carrier94 a e \ T = {d,opp a} ∧ opp d ≠ opp e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      fin_cases d <;> unfold T carrier94 <;> decide
  have keep : a ∉ T ∧ opp a ∉ T := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold T <;> decide
  have raw := retained105O h big kv run sets.1 keep.1 keep.2
  have f : front s v {d} = front s v {d,opp a} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_self _ _))
    intro i mi onI
    rcases mem_insert.mp mi with rfl|m
    · exact mem_singleton_self _
    exact (miss ((mem_singleton.mp m) ▸ onI)).elim
  have extra : ∑ i ∈ T, paid s k i = paid s k (opp d) + paid s k (opp e) := by
    unfold T
    rw [sum_pair sets.2.2]
  have cost : mass s v T = M s v (opp d) + M s v (opp e) := by
    unfold mass T
    rw [sum_pair sets.2.2]
  rw [sets.2.1,←f,cost] at raw
  omega

theorem retainSingle105O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k ≤ v) (run : held94 s k v d a e) (miss : ¬active s v (opp a)) :
    v + 2 + slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v : ℤ) + paid s k (opp d) ≤
      ((front s v {d}).card:ℤ) + (front s v {opp e}).card + M s v (opp d) := by
  let T := ({opp d} : Finset D)
  have sets : T ⊆ carrier94 a e ∧ carrier94 a e \ T = {d,opp a,opp e} := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      fin_cases d <;> unfold T carrier94 <;> decide
  have keep : a ∉ T ∧ opp a ∉ T := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold T <;> decide
  have raw := retained105O h big kv run sets.1 keep.1 keep.2
  have f : front s v {d,opp a,opp e} ⊆ front s v {d} ∪ front s v {opp e} := by
    intro p m
    obtain ⟨mb,i,mi,pi⟩ := mem_filter.mp m
    rcases mem_insert.mp mi with rfl|m
    · exact mem_union_left _ (mem_filter.mpr ⟨mb,i,mem_singleton_self _,pi⟩)
    rcases mem_insert.mp m with rfl|m'
    · exact (miss (active_iff.mpr ⟨p,mb,pi⟩)).elim
    exact mem_union_right _ (mem_filter.mpr ⟨mb,i,m',pi⟩)
  have extra : ∑ i ∈ T, paid s k i = paid s k (opp d) := by simp [T]
  have cost : mass s v T = M s v (opp d) := by simp [mass,T]
  rw [sets.2,cost] at raw
  have size := (card_le_card f).trans (card_union_le _ _)
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pressure105O.lean

```lean
import Pair105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

theorem pressure105O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (center : active s v (opp d)) (wing : active s v (opp e)) :
    2*(k:ℤ) + 4 + 2*slack105O s k a + 2*tick94 v a + 2*spare94 s v +
        2*((rearTotal94O s v : ℤ)+paid s k (opp d)+paid s k (opp e)) - H s k (opp d) - H s k (opp e) ≤
        2*((front s v {d}).card:ℤ) ∧
    2*(k:ℤ) + 1 + 2*bonus d + 2*slack105O s k a + 2*tick94 v a + 2*spare94 s v +
        2*((rearTotal94O s v : ℤ)+paid s k (opp d)) - H s k a - 2*H s k (opp d) + H s k (opp e) ≤ 2*((front s v {d}).card:ℤ) := by
  have x := retainPair105O h big kv.le run miss
  have y := retainSingle105O h big kv.le run miss
  have g := active_mass center
  have b := active_mass wing
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s v side
  have rg := height_run (s:=s) (d:=opp d) kv.le (fun i l h => (run i l h).2.1)
  have rb := height_run (s:=s) (d:=opp e) kv.le (fun i l h => (run i l h).2.2.2)
  have step := height_change s v (opp d)
  have stop := h.leftOff
  have rate := rate_from s a (show k+1 ≤ v+1 by omega)
  unfold active at stop
  obtain ⟨_,_,ng,_,nb,alt⟩ := sign_pattern h.shape
  rw [ng] at g
  rw [nb] at b cap
  rcases alt with z|z <;> rw [z] at g b cap ⊢ <;> omega

theorem bracket105O (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (run : held94 s k v d a e) (miss : ¬active s v (opp a))
    (center : active s v (opp d)) (wing : active s v (opp e))
    (frozen : H s t e = H s k e)
    (long : ¬Short97O s v t d a e) :
    H s k a - 1 + 2*slack105O s k a + 2*tick94 v a + 2*spare94 s v +
        2*((rearTotal94O s v : ℤ)+paid s k (opp d)+paid s k (opp e)) +
        (score94 s k d a e - 2*(credit s t univ - 3)) ≤ H s k (opp e) ∧
    H s k (opp e) + 2*bonus d - 4 + 2*slack105O s k a + 2*tick94 v a + 2*spare94 s v +
        2*((rearTotal94O s v : ℤ)+paid s k (opp d)) +
        (score94 s k d a e - 2*(credit s t univ - 3)) ≤ H s k (opp d) := by
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have bound := (height101O g.old.shape s vt.le).resolve_right long
  obtain ⟨x,y⟩ := pressure105O g.old big kv run miss center wing
  have be := (sign_pattern g.old.shape).2.1
  unfold score94
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bracket105O.lean

```lean
import Datum104O
import Pressure105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

/-- No assumption on the height or activity of the outer wing. -/
theorem runFifth105O (side : sides d a e) (rv : r ≤ v) (vt : v ≤ t)
    (start : r=0 ∨ ¬active s (r-1) d)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) + max 1 (M s r e) ≤ M s t e + credit s t univ ∨
      Short97O s v t d a e := by
  have price := datum104O side rv vt run
  have init := setup99O side start
  have seed := seed101O side start (run _ le_rfl rv)
  exact price.imp_left (fun _ => by omega)

theorem gate105O (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (run : held94 s k v d a e) (now : active s v d)
    (long : ¬Short97O s v t d a e) :
    ((front s v {d}).card:ℤ) + max 1 (M s (lastIdle s k d) e) ≤
      M s t e + credit s t univ := by
  have born : lastIdle s k d = 0 ∨ ¬active s (lastIdle s k d-1) d := by
    rcases eq_zero_or_pos (lastIdle s k d) with z|z
    · exact .inl z
    right
    classical
    unfold lastIdle at z ⊢
    split
    next h => rw [if_pos h] at z; omega
    next h =>
      push Not at h
      obtain ⟨i,ik,off⟩ := h
      change ¬active s (pause s k d) d
      rcases pause_cases s k d with eq|p
      · have w : i ≤ pause s k d :=
          le_max' _ i (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr ik,off⟩))
        rw [show pause s k d = i by omega]
        exact off
      exact p.2
  have u := idle_bounds s k d
  have act : ∀ j, lastIdle s k d ≤ j → j ≤ v → active s j d := by
    intro j lo hi
    rcases lt_or_ge j k with l|l
    · exact u.2.2 j lo l
    rcases hi.eq_or_lt with eq|lt
    · exact eq.symm ▸ now
    exact (run j l lt).1
  exact (runFifth105O g.old.shape (u.1.trans kv.le) vt.le born act).resolve_right long

noncomputable def correction105O (s : Strategy) (k v t : ℕ) (d a e : D) : ℤ :=
  (score94 s k d a e - 2*(credit s t univ - 3)) +
    2*(slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v : ℤ) + paid s k (opp d) +
      max 1 (M s (lastIdle s k d) e) - 1) + H s k e + bonus e - 2*M s t e

theorem fullBracket105O (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (run : held94 s k v d a e) (miss : ¬active s v (opp a))
    (center : active s v (opp d)) (wing : active s v (opp e)) (now : active s v d)
    (long : ¬Short97O s v t d a e) :
    H s k a - 1 + 2*paid s k (opp e) + correction105O s k v t d a e ≤ H s k (opp e) ∧
    H s k (opp e) + 2*bonus d - 4 + correction105O s k v t d a e ≤ H s k (opp d) := by
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have bound := gate105O g kv vt run now long
  obtain ⟨x,y⟩ := pressure105O g.old big kv run miss center wing
  have be := (sign_pattern g.old.shape).2.1
  unfold correction105O score94
  omega

theorem correctionLow105O (g : Gate94 s k t d a e) (v : ℕ) (fixed : H s t e = H s k e) :
    2*(slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v : ℤ) + paid s k (opp d) +
      max 1 (M s (lastIdle s k d) e) - 1) ≤ correction105O s k v t d a e := by
  have h := g.atK
  have low : 2*M s t e - bonus e ≤ H s t e := short_step s t e
  unfold correction105O
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Age105O.lean

```lean
import Bracket105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

theorem spanAdvance105O (g : Gate94 s k t d a e) (kv : k < v) (vt : v+1 < t)
    (run : held94 s k v d a e) (miss : ¬active s v (opp a)) (center : active s v (opp d)) :
    span s k d + 2 + 2*(credit s t univ-3) ≤ span s k a := by
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have toll := wingToll95 g.old big kv run center miss
  have later := g.within (v+1) (by omega) vt
  have onA := g.old.leftOff
  have rate := rate_from s a (show k+1 ≤ v+1 by omega)
  have bank := bank93 s k
  have spare := sparePos94 s v
  unfold active at onA
  unfold tick94 at toll
  omega

theorem smallAge105O (g : Gate94 s k t d a e) (kv : k < v) (vt : v+1 < t)
    (run : held94 s k v d a e) (miss : ¬active s v (opp a))
    (center : active s v (opp d)) (wing : active s v (opp e)) (now : active s v d)
    (fixed : H s t e = H s k e) (long : ¬Short97O s v t d a e) :
    (lastIdle s k (opp d):ℤ) + 2*(slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v:ℤ)) ≤ 6 ∨
    ((lastIdle s k d:ℤ) + 4*(slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v:ℤ)) +
        2*(credit s t univ-3) + 2*paid s k (opp d) + bonus d ≤ 6 ∧
      lastIdle s k d < lastIdle s k (opp e)) := by
  let r := lastIdle s k d
  have rk : r ≤ k := (idle_bounds s k d).1
  have surp := slackPos105O g.old (fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos)
  have low := correctionLow105O g v fixed
  obtain ⟨x,y⟩ := fullBracket105O g kv (by omega) run miss center wing now long
  have w := width96 (s:=s) (n:=r) (fun j h => g.prior j (by omega)) e
  have ec := bonus_upper s r e
  have gi := idle_bounds s k (opp d)
  have gcap := bonus_upper s (lastIdle s k (opp d)) (opp d)
  rw [gi.2.1] at gcap
  have gage := uninterrupted le_rfl gi.1
  have gp : 0 ≤ paid s k (opp d) := nonneg _ _ _
  obtain ⟨_,be,bg,_,bb,_⟩ := sign_pattern g.old.shape
  unfold span at w
  dsimp only [r] at *
  by_cases old : lastIdle s k (opp e) ≤ lastIdle s k d
  · have b := uninterrupted old rk
    left
    omega
  have bi := idle_bounds s k (opp e)
  have bcap := bonus_upper s (lastIdle s k (opp e)) (opp e)
  rw [bi.2.1] at bcap
  have prior := height_mono s (opp e) (le_of_not_ge old)
  have cost := spanAdvance105O g kv vt run miss center
  have cage := uninterrupted le_rfl (idle_bounds s k d).1
  have bound := height_rate s k (opp a)
  have bank := bank93 s t
  have spare := sparePos94 s v
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  unfold span at cost
  have limit : H s (lastIdle s k d) d + 4*paid s k (opp d) + 2*bonus d +
      4*(slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v:ℤ)) + 2*(credit s t univ-3) ≤ 6 := by
    omega
  rcases le_total (lastIdle s k (opp d)) (lastIdle s k d) with u|u
  · left
    have h := uninterrupted u rk
    have z := width96 (s:=s) (n:=lastIdle s k d) (fun j h => g.prior j (by omega)) d
    unfold span at z
    have b : 0 ≤ bonus d := by fin_cases d <;> decide
    omega
  right
  have h := height_mono s (opp d) u
  have z := width96 (s:=s) (n:=lastIdle s k d) (fun j h => g.prior j (by omega)) d
  unfold span at z
  exact ⟨by omega,by omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lag105O.lean

```lean
import Age105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

theorem pauseLag105O (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (run : held94 s k v d a e) (miss : ¬active s v (opp a)) (now : active s v d)
    (fixed : H s t e = H s k e) (long : ¬Short97O s v t d a e) :
    (k:ℤ) - H s k (opp a) + 2*max 1 (M s (lastIdle s k d) e) +
      2*(tick94 v a + spare94 s v + (credit s k univ-3)) ≤ (k:ℤ) - H s k (opp d) + 4 := by
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have lower := wingLoad96 g.old big kv run miss
  have upper := gate105O g kv vt run now long
  have cap : 2*M s t e - bonus e ≤ H s t e := short_step s t e
  have off := g.old.leftOff
  have rate := rate_from s a (show k+1 ≤ v+1 by omega)
  have paid := g.atK
  have be := (sign_pattern g.old.shape).2.1
  unfold active at off
  unfold score94 at paid
  unfold span at lower
  omega

set_option maxHeartbeats 800000 in
theorem lag105O (g : Gate94 s k t d a e) (kv : k < v) (vt : v+1 < t)
    (run : held94 s k v d a e) (miss : ¬active s v (opp a))
    (center : active s v (opp d)) (wing : active s v (opp e)) (now : active s v d)
    (fixed : H s t e = H s k e) (long : ¬Short97O s v t d a e) :
    (k:ℤ) - H s k (opp a) + 2*max 1 (M s (lastIdle s k d) e) +
      2*(tick94 v a + spare94 s v + (credit s k univ-3)) ≤ 10 := by
  have surp := slackPos105O g.old (fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos)
  have age := smallAge105O g kv vt run miss center wing now fixed long
  have prev := pauseLag105O g kv (by omega) run miss now fixed long
  have spare := sparePos94 s v
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  rcases age with fast|⟨late,_⟩
  · have early := uninterrupted le_rfl (idle_bounds s k (opp d)).1
    have lo := h_lo s (lastIdle s k (opp d)) (opp d)
    omega
  obtain ⟨x,y⟩ := fullBracket105O g kv (by omega) run miss center wing now long
  have cost := spanAdvance105O g kv vt run miss center
  have low := correctionLow105O g v fixed
  have pd : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have paid' : 0 ≤ paid s k (opp e) := nonneg _ _ _
  have b : 0 ≤ bonus d := by fin_cases d <;> decide
  have rise := uninterrupted le_rfl (idle_bounds s k d).1
  have hc := h_lo s (lastIdle s k d) d
  have pos := bank93 s t
  have mono : credit s k univ ≤ credit s t univ := credit_mono s _ (by omega)
  have par := move_parity g.old.outerL
  unfold span at cost
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## State105O.lean

```lean
import Lag105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

/-- The first wing pause, with the e side fixed and enough time
for the d side to reach that support. -/
structure Fixed105O (s : Strategy) (k v t : ℕ) (d a e : D) : Prop where
  gate : Gate94 s k t d a e
  kv : k < v
  vt : v+1 < t
  run : held94 s k v d a e
  miss : ¬active s v (opp a)
  center : active s v (opp d)
  wing : active s v (opp e)
  now : active s v d
  fixed : H s t e = H s k e
  long : ¬Short97O s v t d a e

theorem highSlack105O (h : Fork94 s k d a e) :
    high s k - 4*(k:ℤ) ≤ 2*slack105O s k a + 2 := by
  have x := active_mass h.middle
  have y := active_mass h.single
  have z := active_mass h.outerL
  have w := active_mass h.outerR
  have a0 := bonus_upper s k a
  have e0 := bonus_upper s k e
  unfold slack105O tick94
  rw [side_high s k h.shape,side_mass s k h.shape]
  obtain ⟨ba,be,bg,bd,bb,c⟩ := sign_pattern h.shape
  rw [bg] at y
  rw [bd] at z
  rw [bb] at w
  rw [ba] at a0 ⊢
  rw [be] at e0
  rcases c with m|m <;> rw [m] at x y z w a0 e0 ⊢ <;> omega

theorem limits105O (f : Fixed105O s k v t d a e) :
    high s k - 4*(k:ℤ) ≤ 8 ∧ (k:ℤ) ≤ H s k (opp a) + 8 ∧
    M s (lastIdle s k d) e ≤ 5 ∧ credit s k univ ≤ 7 ∧
    (lastIdle s k (opp d) ≤ 6 ∨ lastIdle s k d ≤ 6) := by
  have age := smallAge105O f.gate f.kv f.vt f.run f.miss f.center f.wing f.now f.fixed f.long
  have lag := lag105O f.gate f.kv f.vt f.run f.miss f.center f.wing f.now f.fixed f.long
  have high := highSlack105O f.gate.old
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => f.gate.prior j (h.trans (f.kv.trans
    (lt_trans (Nat.lt_succ_self v) f.vt)))) f.gate.pos
  have slack := slackPos105O f.gate.old big
  have paid0 : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have c := bank93 s t
  have b := bank93 s k
  have p : 0 ≤ bonus d := by fin_cases d <;> decide
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have spare := sparePos94 s v
  have z := height_rate s k (opp a)
  omega

theorem bill105O (f : Fixed105O s k v t d a e) :
    H s k a - 1 + 2*paid s k (opp e) + 2*paid s k (opp d) +
      2*(max 1 (M s (lastIdle s k d) e) - 1) ≤ H s k (opp e) ∧
    H s k (opp e) + 2*bonus d - 4 + 2*paid s k (opp d) +
      2*(max 1 (M s (lastIdle s k d) e) - 1) ≤ H s k (opp d) := by
  have kv := f.kv
  have vt := f.vt
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => f.gate.prior j (by omega)) f.gate.pos
  have slack := slackPos105O f.gate.old big
  obtain ⟨x,y⟩ := fullBracket105O f.gate kv (by omega) f.run f.miss f.center f.wing f.now f.long
  have low := correctionLow105O f.gate v f.fixed
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have spare := sparePos94 s v
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split105O.lean

```lean
import State105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

theorem drift105O (f : Fixed105O s k v t d a e) :
    span s k d + 2 ≤ span s k a := by
  have b := bank93 s t
  have h := spanAdvance105O f.gate f.kv f.vt f.run f.miss f.center
  omega

theorem earlyG105O (f : Fixed105O s k v t d a e) (small : lastIdle s k (opp d) ≤ 6) :
    (k:ℤ) ≤ H s k (opp d) + 6 ∧ (k:ℤ) ≤ H s k (opp e) + 10 := by
  have kv := f.kv
  have vt := f.vt
  have early := uninterrupted le_rfl (idle_bounds s k (opp d)).1
  have lo := h_lo s (lastIdle s k (opp d)) (opp d)
  have rk := (idle_bounds s k d).1
  have w := width96 (s:=s) (n:=lastIdle s k d) (fun j h => f.gate.prior j (by omega)) e
  have e0 := bonus_upper s (lastIdle s k d) e
  have b : 0 ≤ bonus e := by fin_cases e <;> decide
  have sign := (sign_pattern f.gate.old.shape).2.2.2.2.1
  have se := (sign_pattern f.gate.old.shape).2.1
  have m := (limits105O f).2.2.1
  have parity := move_parity f.gate.old.outerR
  unfold span at w
  constructor
  · omega
  rcases le_total (lastIdle s k (opp e)) (lastIdle s k d) with h|h
  · have rise := uninterrupted h rk
    omega
  have cap := height_mono s (opp e) h
  have top := bonus_upper s (lastIdle s k (opp e)) (opp e)
  rw [(idle_bounds s k (opp e)).2.1] at top
  have pd : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have x := (bill105O f).1
  have z := drift105O f
  unfold span at z
  have run := uninterrupted le_rfl rk
  have dc := h_lo s (lastIdle s k d) d
  have dd := height_rate s k (opp a)
  omega

theorem earlyC105O (f : Fixed105O s k v t d a e) (small : lastIdle s k d ≤ 6) :
    2*paid s k (opp e) + 4*paid s k (opp d) ≤ 8 ∧
    H s k (opp d) ≤ H s k (opp e) + 5 ∧ H s k (opp e) ≤ H s k (opp d) + 4 := by
  obtain ⟨x,y⟩ := bill105O f
  have z := drift105O f
  unfold span at z
  have h := uninterrupted le_rfl (idle_bounds s k d).1
  have d0 := h_lo s (lastIdle s k d) d
  have dd := height_rate s k (opp a)
  have b : 0 ≤ bonus d := by fin_cases d <;> decide
  have pd : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have pe : 0 ≤ paid s k (opp e) := nonneg _ _ _
  omega

theorem split105O (f : Fixed105O s k v t d a e) :
    (lastIdle s k (opp d) ≤ 6 ∧ (k:ℤ) ≤ H s k (opp d) + 6 ∧
       (k:ℤ) ≤ H s k (opp e) + 10) ∨
    (lastIdle s k d ≤ 6 ∧ 2*paid s k (opp e) + 4*paid s k (opp d) ≤ 8 ∧
       H s k (opp d) ≤ H s k (opp e) + 5 ∧ H s k (opp e) ≤ H s k (opp d) + 4) := by
  rcases (limits105O f).2.2.2.2 with g|c
  · exact .inl ⟨g,earlyG105O f g⟩
  exact .inr ⟨c,earlyC105O f c⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Quiet105O.lean

```lean
import Split105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r k v t : ℕ} {d a e : D}

theorem highPre105O (f : Fixed105O s k v t d a e) (nk : n ≤ k) :
    4*(n:ℤ) ≤ high s n := by
  have kv := f.kv
  have vt := f.vt
  have h := over_span (s:=s) (Nat.zero_le n) 4 (fun j _ l => f.gate.prior j (by omega))
  have pos := side_high s 0 f.gate.old.shape
  have a1 := h_lo s 0 a
  have a2 := h_lo s 0 (opp a)
  have e1 := h_lo s 0 e
  have e2 := h_lo s 0 (opp e)
  have d1 := h_lo s 0 d
  have d2 := h_lo s 0 (opp d)
  omega

theorem quietLoad105O (side : sides d a e) (off : ¬active s n e) :
    M s n a + M s n d + M s n (opp a) + M s n e + 2 ≤
      (n:ℤ) + (front s n {d,a}).card + (front s n {opp a}).card := by
  let T := ({opp d,opp e} : Finset D)
  have few : (univ \ (univ \ T)).card ≤ 2 := by
    fin_cases d <;> fin_cases e <;> unfold T <;> decide
  have price : 3 ≤ credit s n (univ \ T) :=
    (initial_credit s few).trans (credit_mono s _ (Nat.zero_le _))
  have sub : front s n (univ \ T) ⊆ front s n {d,a} ∪ front s n {opp a} := by
    intro p m
    obtain ⟨mb,i,mi,pi⟩ := mem_filter.mp m
    have set : i ∈ ({d,a} : Finset D) ∨ i = opp a ∨ i=e := by
      revert mi
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> unfold T <;> decide
    rcases set with good|rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mb,i,good,pi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mb,opp a,mem_singleton_self _,pi⟩)
    exact (off (active_iff.mpr ⟨p,mb,pi⟩)).elim
  have eq : mass s n (univ \ T) + mass s n T = mass s n univ := sum_sdiff (subset_univ _)
  have ne : opp d ≠ opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have massT : mass s n T = M s n (opp d) + M s n (opp e) := by
    unfold mass T
    rw [sum_pair ne]
  have z := (card_le_card sub).trans (card_union_le _ _)
  have slots := seen_le s n
  rw [massT,side_mass s n side] at eq
  unfold credit at price
  omega

set_option maxHeartbeats 500000 in
theorem quiet105O (side : sides d a e) (off : ¬active s n e)
    (big : 4*(n:ℤ) ≤ high s n) :
    H s n (opp a) ≤ 2*H s n (opp d) + 2*H s n (opp e) + 6 := by
  have demand := quietLoad105O side off
  have pair := proj_card s n side
  rw [stationary off] at pair
  have other : sides (opp a) (opp d) e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s n other
  have x := height_change s n (opp d)
  have y := height_change s n (opp e)
  have z : 2*M s (n+1) (opp e) - bonus (opp e) ≤ H s (n+1) (opp e) :=
    short_step s _ _
  have w := height_rate s n e
  have d0 := bonus_upper s n d
  have a0 := bonus_upper s n a
  have g0 := bonus_upper s n (opp a)
  obtain ⟨b1,b2,_,b3,b4,b5⟩ := sign_pattern side
  rw [side_high s n side] at big
  unfold active at off
  rw [b3] at cap
  rcases b5 with b|b <;> rw [b] at cap <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Threshold105O.lean

```lean
import Quiet105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n m r k v t : ℕ} {d a e : D}

theorem rise105O (f : Fixed105O s k v t d a e)
    (rk : r ≤ k) (began : lastIdle s k d ≤ r) :
    H s k e + H s k (opp a) + H s k (opp d) + H s k (opp e) ≤
      H s r e + H s r (opp a) + H s r (opp d) + H s r (opp e) +
        3*((k:ℤ)-r) + 8 := by
  have h := highPre105O f rk
  have hi := (limits105O f).1
  rw [side_high s r f.gate.old.shape] at h
  rw [side_high s k f.gate.old.shape] at hi
  have cont := uninterrupted began rk
  have x := height_mono s a rk
  omega

theorem ceilingG105O (f : Fixed105O s k v t d a e) (small : lastIdle s k (opp d) ≤ 6) :
    H s k e ≤ 35 := by
  have rk := (idle_bounds s k d).1
  have h := rise105O f rk le_rfl
  obtain ⟨u,w⟩ := earlyG105O f small
  have lag := lag105O f.gate f.kv f.vt f.run f.miss f.center f.wing f.now f.fixed f.long
  have a0 := height_rate s (lastIdle s k d) (opp a)
  have g0 := height_rate s (lastIdle s k d) (opp d)
  have b0 := height_rate s (lastIdle s k d) (opp e)
  have e0 := bonus_upper s (lastIdle s k d) e
  have pos : 0 ≤ bonus e := by fin_cases e <;> decide
  have c := bank93 s k
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have spare := sparePos94 s v
  omega

theorem gateDate105O (f : Fixed105O s k v t d a e) (small : lastIdle s k d ≤ 6) :
    ∃ m, m ≤ k ∧ lastIdle s k d ≤ m ∧ lastIdle s k (opp d) ≤ m ∧
      lastIdle s k (opp e) ≤ m ∧ H s m (opp d) + H s m (opp e) ≤ 23 := by
  let m := max (lastIdle s k d) (max (lastIdle s k (opp d)) (lastIdle s k (opp e)))
  have di := idle_bounds s k d
  have gi := idle_bounds s k (opp d)
  have bi := idle_bounds s k (opp e)
  have mk : m ≤ k := by unfold m; omega
  have d0 : lastIdle s k d ≤ m := by unfold m; omega
  have g0 : lastIdle s k (opp d) ≤ m := by unfold m; omega
  have b0 : lastIdle s k (opp e) ≤ m := by unfold m; omega
  refine ⟨m,mk,d0,g0,b0,?_⟩
  have ig := uninterrupted g0 mk
  have ib := uninterrupted b0 mk
  obtain ⟨pd,x,y⟩ := earlyC105O f small
  have pg : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have pb : 0 ≤ paid s k (opp e) := nonneg _ _ _
  have bg : 0 ≤ bonus (opp d) := by fin_cases d <;> decide
  have bb : 0 ≤ bonus (opp e) := by fin_cases e <;> decide
  by_cases gg : lastIdle s k (opp d) = m
  · have cap := bonus_upper s (lastIdle s k (opp d)) (opp d)
    rw [gi.2.1,gg] at cap
    omega
  by_cases bb' : lastIdle s k (opp e) = m
  · have cap := bonus_upper s (lastIdle s k (opp e)) (opp e)
    rw [bi.2.1,bb'] at cap
    omega
  have h : m ≤ 6 := by unfold m at *; omega
  have gl := height_rate s m (opp d)
  have bl := height_rate s m (opp e)
  omega

theorem stop105O (off : ¬active s k e) (mk : m ≤ k) :
    ∃ n, m ≤ n ∧ n ≤ k ∧ ¬active s n e ∧
      H s n e + m = H s m e + n := by
  classical
  have h : ∃ n, m ≤ n ∧ n ≤ k ∧ ¬active s n e := ⟨k,mk,le_rfl,off⟩
  obtain ⟨l,r,x⟩ := Nat.find_spec h
  refine ⟨Nat.find h,l,r,x,height_run l ?_⟩
  intro j lo hi
  by_contra no
  exact Nat.find_min h hi ⟨lo,by omega,no⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Ceiling105O.lean

```lean
import Threshold105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n m r k v t : ℕ} {d a e : D}

theorem ceilingC105O (f : Fixed105O s k v t d a e) (small : lastIdle s k d ≤ 6) :
    H s k e ≤ 140 ∧ k ≤ 270 := by
  obtain ⟨m,mk,dc,dg,db,low⟩ := gateDate105O f small
  obtain ⟨n,mn,nk,off,run⟩ := stop105O f.gate.old.rightOff mk
  have cost := quiet105O f.gate.old.shape off (highPre105O f nk)
  have grow := rise105O f mk dc
  have g := uninterrupted dg mk
  have b := uninterrupted db mk
  have cap := (limits105O f).2.1
  have top := height_rate s m (opp a)
  have de := height_mono s e nk
  have rate := rate_from s (opp a) nk
  have incG := rate_from s (opp d) mn
  have incB := rate_from s (opp e) mn
  have bound : m ≤ 124 := by omega
  have eh := height_rate s m e
  have gh := height_rate s m (opp d)
  have bh := height_rate s m (opp e)
  have ah := height_rate s m a
  have hk := (limits105O f).1
  have hm := highPre105O f mk
  rw [side_high s m f.gate.old.shape] at hm
  rw [side_high s k f.gate.old.shape] at hk
  have c := uninterrupted dc mk
  have adv := uninterrupted le_rfl (idle_bounds s k d).1
  have c0 := h_lo s (lastIdle s k d) d
  have height : H s k d ≤ H s k a + H s k e + 1 := by
    obtain ⟨p,mp,ph⟩ := peak_witness (height d) s k
    change height d p = H s k d at ph
    have h := coord94O f.gate.old.shape p
    have x : height a p ≤ H s k a := peak_lb _ mp
    have y : height e p ≤ H s k e := peak_lb _ mp
    have z := bitdiff d p
    unfold height at ph
    omega
  omega

theorem ceiling105O (f : Fixed105O s k v t d a e) :
    high s k ≤ 4*(k:ℤ)+8 ∧ (k:ℤ) ≤ H s k (opp a) + 8 ∧
      H s t e ≤ 140 ∧
      (270 < k → lastIdle s k (opp d) ≤ 6 ∧
        (k:ℤ) ≤ H s k (opp e) + 10 ∧ H s t e ≤ 35) := by
  obtain ⟨slack,d0,_,_,choice⟩ := limits105O f
  rw [f.fixed]
  refine ⟨by omega,d0,?_⟩
  rcases choice with x|x
  · have bound := ceilingG105O f x
    have b := (earlyG105O f x).2
    exact ⟨by omega,fun _ => ⟨x,b,bound⟩⟩
  have bound := ceilingC105O f x
  exact ⟨bound.1,fun h => (not_lt_of_ge bound.2 h).elim⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price105O.lean

```lean
import Ceiling105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

theorem exclusive105O (h : Fork94 s k d a e) :
    Disjoint (front s k {d}) (front s k (univ.erase d)) := by
  refine disjoint_left.mpr fun p m u => ?_
  obtain ⟨mb,pd⟩ := past_active p m
  obtain ⟨_,i,mi,pi⟩ := mem_filter.mp u
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (mem_erase.mp mi).1 rfl
  · have x := pi origin (origin_burn s k)
    have y := pd origin (origin_burn s k)
    rw [heightFlip94O,heightFlip94O] at x
    omega
  · exact h.leftOff (active_iff.mpr ⟨p,mb,pi⟩)
  · exact h.rightOff (active_iff.mpr ⟨p,mb,sidePast95O (swap96 h).shape pd pi⟩)
  · exact h.rightOff (active_iff.mpr ⟨p,mb,pi⟩)
  · exact h.leftOff (active_iff.mpr ⟨p,mb,sidePast95O h.shape pd pi⟩)

theorem oldCost105O (h : Fork94 s k d a e) :
    M s k (opp a) + M s k (opp e) + paid s k d + (rearTotal94O s k:ℤ) +
      spare94 s k + 1 ≤ (k:ℤ) + bonus d := by
  have eq := residue99O s k d
  rw [sdiff_eq_self_of_disjoint (exclusive105O h)] at eq
  have both : a ∈ univ.erase d ∧ opp a ∈ univ.erase d := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have price := history94O (c:=a) (n:=k) s k {d} (univ.erase d)
    (by intro i mi; rw [mem_singleton.mp mi]; exact notMem_erase _ _)
    both.1 both.2 (by intro i _; have := pause_cases s k i; omega)
  rw [sum_singleton] at price
  have load := forkMass94 h
  have x := tax93 s k a
  have y := tax93 s k e
  omega

theorem price105O (f : Fixed105O s k v t d a e) (early : lastIdle s k (opp d) ≤ 6) :
    paid s k d ≤ 9 ∧ H s (lastIdle s k d) d ≤ 19 ∧ H s (lastIdle s k d) e ≤ 11 := by
  obtain ⟨_,h⟩ := earlyG105O f early
  have x := oldCost105O f.gate.old
  have p := active_mass f.gate.old.outerL
  have q := active_mass f.gate.old.outerR
  have l := limits105O f
  have spare := sparePos94 s k
  have a0 := bonus_upper s (lastIdle s k d) d
  rw [(idle_bounds s k d).2.1] at a0
  have e0 := bonus_upper s (lastIdle s k d) e
  obtain ⟨_,be,_,bd,bb,alt⟩ := sign_pattern f.gate.old.shape
  rw [bd] at p
  rw [bb] at q
  rcases alt with b|b <;> rw [b] at p q x <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Seed105O.lean

```lean
import Price105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r k v t : ℕ} {d a e : D}

theorem restartHeight105O (f : Fixed105O s k v t d a e) :
    H s (lastIdle s k d) d ≤ 11 := by
  rcases (limits105O f).2.2.2.2 with early|small
  case inr =>
    have h := height_rate s (lastIdle s k d) d
    omega
  have g := (earlyG105O f early).1
  have kv := f.kv
  have vt := f.vt
  have rk := (idle_bounds s k d).1
  have w := width96 (s:=s) (n:=lastIdle s k d) (fun j h => f.gate.prior j (by omega)) e
  have e0 := bonus_upper s (lastIdle s k d) e
  obtain ⟨_,be,_,ba,bb,alt⟩ := sign_pattern f.gate.old.shape
  have spare := sparePos94 s k
  unfold span at w
  rcases le_total (lastIdle s k (opp e)) (lastIdle s k d) with h|h
  · have rise := uninterrupted h rk
    have cost := oldCost105O f.gate.old
    have p := active_mass f.gate.old.outerL
    have q := active_mass f.gate.old.outerR
    have lag := lag105O f.gate kv vt f.run f.miss f.center f.wing f.now f.fixed f.long
    have base := bonus_upper s (lastIdle s k d) d
    rw [(idle_bounds s k d).2.1] at base
    have tick : 0 ≤ tick94 v a := by unfold tick94; omega
    have pos := sparePos94 s v
    have bank := bank93 s k
    rw [ba] at p
    rw [bb] at q
    rcases alt with b|b <;> rw [b] at p q cost <;> omega
  have cap := height_mono s (opp e) h
  have top := bonus_upper s (lastIdle s k (opp e)) (opp e)
  rw [(idle_bounds s k (opp e)).2.1] at top
  have pd : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have x := (bill105O f).1
  have z := drift105O f
  unfold span at z
  have run := uninterrupted le_rfl rk
  have db := height_rate s k (opp e)
  have dd := height_rate s k (opp a)
  omega

theorem seed105O (f : Fixed105O s k v t d a e) :
    H s (lastIdle s k d) d ≤ 11 ∧ H s (lastIdle s k d) e ≤ 11 ∧
    (lastIdle s k d:ℤ) ≤ H s (lastIdle s k d) a + 22 := by
  have x := restartHeight105O f
  have m := (limits105O f).2.2.1
  have pos : 0 ≤ bonus e := by fin_cases e <;> decide
  have z := bonus_upper s (lastIdle s k d) e
  have h := highPre105O f (idle_bounds s k d).1
  rw [side_high s _ f.gate.old.shape] at h
  have u := height_rate s (lastIdle s k d) (opp d)
  have v := height_rate s (lastIdle s k d) (opp e)
  have w := height_rate s (lastIdle s k d) (opp a)
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cost108.lean

```lean
import Tail108
import Seed105O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {u y : ℕ}
variable {w : ℕ}

theorem tightCargo108 (h : Fork94 s u d a e) (uw : u < w)
    (three : threeHeld96 s u w d e) (off : ¬active s w d)
    (back : active s w (opp a)) :
    2*(u:ℤ) - span s u a + 3 + (H s u a + (w:ℤ) - u - H s (w+1) a) +
      2*(slack105O s u a + loss94 s u w + tick94 w a) ≤ 2*((front s w {opp a}).card:ℤ) := by
  have cap := privateCarrier99S h.shape off back
  have bill := carrierBill96 h uw.le
  have huge := side_mass s u h.shape
  have g := active_mass h.outerL
  have b := active_mass h.outerR
  have i := active_mass h.single
  have j := active_mass h.middle
  have x := height_run (s:=s) (d:=d) uw.le (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) uw.le (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) uw.le (fun k l q => (three k l q).2.2)
  have p := move_parity h.middle
  have q := move_parity h.single
  have r := move_parity h.outerR
  have d₀ := massParity96 s w d (by omega)
  have c₀ := massParity96 s w (opp d) (by omega)
  have j₀ := massParity96 s w (opp e) (by omega)
  have g₀ := active_mass back
  unfold span
  unfold slack105O tick94
  obtain ⟨ba,_,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba]
  rw [bc] at c₀ i
  rw [bg] at g₀ g
  rw [bj] at j₀ b
  rcases alt with z₁|z₁ <;> rw [z₁] at g b i j d₀ c₀ j₀ g₀ ⊢ <;> omega



theorem longUpper108 (f : Aligned108 s u v r w t y d a e)
    (long : ¬Short97O s w y (opp a) (opp d) e) :
    ((front s w {opp a}).card:ℤ) + (credit s v univ - 3) ≤
        2 + (credit s y univ - 3) := by
  classical
  have tr := f.tr
  have b := tr.old
  have g := b.gate
  have wt := tr.before
  have ty := f.ty
  have uv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have flat := f.flat
  have miss := b.quiet v le_rfl (by have := b.gap; omega)
  let P := (range w).filter (fun k => ¬active s k (opp a))
  have mv : v ∈ P := mem_filter.mpr ⟨mem_range.mpr vw,miss⟩
  let n := P.max' ⟨v,mv⟩
  have vn : v ≤ n := le_max' _ v mv
  obtain ⟨small,quiet⟩ := mem_filter.mp (show n ∈ P from max'_mem _ _)
  have nw := mem_range.mp small
  have run (k : ℕ) (l : n < k) (r : k ≤ w) : active s k (opp a) := by
    rcases r.eq_or_lt with z|z
    · exact z.symm ▸ tr.onWing
    by_contra no
    have hit : k ∈ P := mem_filter.mpr ⟨mem_range.mpr z,no⟩
    exact (not_le_of_gt l) (le_max' _ k hit)
  have fixed := flatOff99S s e (show u ≤ n by omega) (show n ≤ y by omega) flat
  have still : H s (y+1) e = H s (n+1) e := by
    have x := height_mono s e (show u ≤ n+1 by omega)
    have y := height_mono s e (show n+1 ≤ y+1 by omega)
    omega
  have side : sides (opp a) (opp d) e := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have low := (fixed97O side nw (wt.le.trans ty) quiet fixed still run).resolve_right long
  have gain : firstGain95O (n+1) (opp a) ≤ 1 := by unfold firstGain95O; split <;> omega
  have mon : credit s v univ ≤ credit s n univ := credit_mono s univ vn
  omega

#print axioms longUpper108


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rim108.lean

```lean
import Cost108

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {y w : ℕ}

theorem longWing108 (f : Aligned108 s k v r w t y d a e)
    (long : ¬Short97O s w y (opp a) (opp d) e) :
    slack105O s k a = 0 ∧ high s k ≤ 4*(k:ℤ)+2 ∧ credit s v univ = 3 ∧
    H s k (opp a) = H s k (opp d) + 2*M s k e ∧
    lag107 s k a = 2*(credit s y univ - 3) + 1 ∧
    tick94 w a = 0 ∧ spare94 s y = 0 ∧ loss94 s k w = 0 := by
  have tr := f.tr
  have g := tr.old.gate
  have kt := g.gap
  have ty := f.ty
  have kw : k < w := by have := tr.old.gap; have := tr.order; have := tr.old.start; omega
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have slack := slackPos105O g.old big
  have high := highSlack105O g.old
  have base := bank93 s v
  have bill := f.price
  have spare := sparePos94 s y
  have upper := longUpper108 f long
  have lower := tightCargo108 g.old kw tr.three f.off tr.onWing
  have lag := rate_from s a (show k+1 ≤ w+1 by omega)
  have old := g.old.leftOff
  have mono : M s k e ≤ M s y e := peak_mono _ _ (by omega)
  have cap := rim100S s k g.old.shape
  have loss := positiveLoss96 s k w
  unfold lag107 span
  unfold span tick94 at lower
  unfold active at old
  unfold tick94
  omega

#print axioms longWing108


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bracket108.lean

```lean
import Rim108

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {w y : ℕ}

theorem longCenter108 (f : Aligned108 s k v r w t y d a e)
    (long : ¬Short97O s v y d a e) :
    2*((front s v {d}).card:ℤ) + 2*max 1 (M s (lastIdle s k d) e) +
       H s k a + H s k (opp d) + 2*spare94 s y ≤ 2*(k:ℤ) + 5 := by
  have tr := f.tr
  have g := tr.old.gate
  have kv := tr.old.start
  have run := tr.old.held
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have vy := (vw.trans tr.before).le.trans f.ty
  have now := (tr.three v kv.le vw).1
  have born : lastIdle s k d = 0 ∨ ¬active s (lastIdle s k d-1) d := by
    rcases eq_zero_or_pos (lastIdle s k d) with z|z
    · exact .inl z
    right
    classical
    unfold lastIdle at z ⊢
    split
    next h => rw [if_pos h] at z; omega
    next h =>
      push Not at h
      obtain ⟨i,ik,off⟩ := h
      change ¬active s (pause s k d) d
      rcases pause_cases s k d with eq|p
      · have w : i ≤ pause s k d :=
          le_max' _ i (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr ik,off⟩))
        rw [show pause s k d = i by omega]
        exact off
      exact p.2
  have u := idle_bounds s k d
  have act : ∀ j, lastIdle s k d ≤ j → j ≤ v → active s j d := by
    intro j lo hi
    rcases lt_or_ge j k with l|l
    · exact u.2.2 j lo l
    rcases hi.eq_or_lt with eq|lt
    · exact eq.symm ▸ now
    exact (run j l lt).1
  have upper := (runFifth105O g.old.shape (u.1.trans kv.le) vy born act).resolve_right long

  have price := f.price
  omega

noncomputable def toll108 (s : Strategy) (k v y : ℕ) (d a e : D) : ℤ :=
  slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v:ℤ) +
    paid s k (opp d) + (max 1 (M s (lastIdle s k d) e) - 1) + spare94 s y

theorem bracket108 (f : Aligned108 s k v r w t y d a e)
    (long : ¬Short97O s v y d a e) :
    H s k a + 1 + 2*paid s k (opp e) + 2*toll108 s k v y d a e ≤ H s k (opp e) ∧
    H s k (opp e) + 2*bonus d - 2 + 2*toll108 s k v y d a e ≤ H s k (opp d) ∧
    H s k (opp d) + 2*(tick94 v a + (credit s k univ - 3) + spare94 s v +
      (max 1 (M s (lastIdle s k d) e) - 1) + spare94 s y) ≤ H s k (opp a) := by
  have tr := f.tr
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have kt := g.gap
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap; omega)
  obtain ⟨_,cc,bb⟩ := tr.three v kv.le vw
  have upper := longCenter108 f long
  obtain ⟨lo,hi⟩ := pressure105O g.old big kv tr.old.held miss cc bb
  have wing := wingLoad96 g.old big kv tr.old.held miss
  have left := g.old.leftOff
  have lag := rate_from s a (show k+1 ≤ v+1 by omega)
  unfold active at left
  unfold span at wing
  unfold toll108
  omega

#print axioms bracket108


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Covered107O.lean

```lean
import Covered104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k T : ℕ} {x y : ℤ}

structure ClearWing107O (s : Strategy) (r T : ℕ) (d a e : D) : Prop where
  side : sides d a e
  off : ∀ j, r ≤ j → j < T → ¬Trigger100O s j d e (M s (r+1) d)
  room : Row98O s (r+1) T d a (M s (r+1) d)

noncomputable def covered107O (s : Strategy) (r T : ℕ) (d e : D) :=
  topRows100O s r T d e (M s (r+1) d)

noncomputable def before107O (s : Strategy) (r T : ℕ) (d e : D) (x : ℤ) :=
  ((covered107O s r T d e).filter (fun i => i ≤ x)).card

theorem beforeStep107O (s : Strategy) (r T : ℕ) (d e : D) (lt : x < y) :
    before107O s r T d e x ≤ before107O s r T d e y ∧
    (y ∈ covered107O s r T d e → before107O s r T d e x < before107O s r T d e y) := by
  have sub : (covered107O s r T d e).filter (fun i => i ≤ x) ⊆
      (covered107O s r T d e).filter (fun i => i ≤ y) := by
    intro i mi
    obtain ⟨m,v⟩ := mem_filter.mp mi
    exact mem_filter.mpr ⟨m,v.trans lt.le⟩
  refine ⟨card_le_card sub,fun m => card_lt_card ⟨sub,?_⟩⟩
  intro rev
  have z := (mem_filter.mp (rev (mem_filter.mpr ⟨m,le_refl _⟩))).2
  omega

theorem coveredMem107O (h : ClearWing107O s r T d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k) (base : M s (r+1) d < value d p) (kt : k+2 ≤ T+1)
    (time : (k:ℤ) + 2 + H s (T+1) e ≤ (T:ℤ) + height e p) :
    value d p ∈ covered107O s r T d e := by
  have room : Row98O s (r+1) T d a (value d p - 1) := by
    intro j lo hi q m
    have z := h.room j lo hi q m
    omega
  exact mem_filter.mpr ⟨strip98O h.side w rk (notMem_erase _ _) room kt time,base⟩

theorem coveredBound107O (h : ClearWing107O s r T d a e) (rt : r ≤ T) (x : ℤ) :
    (before107O s r T d e x:ℤ) + credit s r univ - core100O s r d ≤
      credit s T univ - core100O s T d := by
  have bill := noContact100O h.side rt le_rfl h.off
  have z := split100O s T d e (M s (r+1) d)
  have bound : before107O s r T d e x ≤ (topRows100O s r T d e (M s (r+1) d)).card :=
    card_le_card (filter_subset _ _)
  unfold bank100O at bill
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Strip106O.lean

```lean
import Path100O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

/-- Height within the column labelled by a. On the positive side it
equals height d, on the negative side height e. -/
def level106O (d e : D) (p : V) : ℤ := max (height d p) (height e p)

structure Pocket106O (s : Strategy) (r : ℕ) (d a e : D) : Prop where
  shape : sides d a e
  ceilingD : H s r d ≤ 11
  ceilingE : H s r e ≤ 11
  left : (r:ℤ) ≤ H s r a + 22
  right : (r:ℤ) ≤ H s r (opp a) + 22

theorem relation106O (h : sides d a e) (p : V) :
    height e p = height d p - 2*value a p := by
  have adj : sides d e a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨rfl,rfl⟩
  exact adj95O adj p

theorem point106O (h : sides d a e) (col : value a p = value a q)
    (he : level106O d e p = level106O d e q) : p = q := by
  have hp := relation106O h p
  have hq := relation106O h q
  unfold level106O at he
  have z : height d p = height d q := by omega
  refine by_point d z ?_
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact col
  have B : bit p = bit q := by
    have bp := (side d p).2
    have bq := (side d q).2
    unfold height at z
    rcases (side d p).1 with c|c <;> rw [c] at z <;> omega
  have R : height (right d) p = height (right d) q := by unfold height; rw [B,col]
  have h1 := (adjacent_rel d p).2
  have h2 := (adjacent_rel d q).2
  omega

theorem local106O (pq : q ∈ nbrs p) (d a e : D) :
    level106O d e p - 1 ≤ level106O d e q ∧ level106O d e q ≤ level106O d e p + 1 ∧
    value a p - 1 ≤ value a q ∧ value a q ≤ value a p + 1 := by
  have x := (local_step d pq).1
  have y := (local_step e pq).1
  have x' := (local_step d (reverse_nbr pq)).1
  have y' := (local_step e (reverse_nbr pq)).1
  have z := (local_step a pq).2
  have z' := (local_step a (reverse_nbr pq)).2
  unfold level106O
  omega

theorem up106O (h : sides d a e) (p : V) :
    ∃ q ∈ nbrs p, value a q = value a p ∧ level106O d e q = level106O d e p + 1 := by
  have adj : sides a (opp e) d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨q,m,x,y⟩ := along94O adj p
  have l := relation106O h p
  have l' := relation106O h q
  exact ⟨q,m,x,by unfold level106O; omega⟩

theorem down106O (h : sides d a e) (p : V) :
    ∃ q ∈ nbrs p, value a q = value a p ∧ level106O d e q = level106O d e p - 1 := by
  have adj : sides a d (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨q,m,x,y⟩ := along94O adj p
  rw [heightFlip94O,heightFlip94O] at y
  have l := relation106O h p
  have l' := relation106O h q
  exact ⟨q,m,x,by unfold level106O; omega⟩

theorem across106O (h : sides d a e) (p : V) :
    ∃ q ∈ nbrs p, ∃ y ∈ nbrs q, value a y = value a p + 1 ∧
      level106O d e y = level106O d e p := by
  have l := relation106O h p
  rcases le_or_gt 0 (value a p) with x|x
  · have adj : sides d e a := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
      exact .inl ⟨rfl,rfl⟩
    obtain ⟨q,m,vq,hq⟩ := along94O adj p
    obtain ⟨y,my,vy,hy⟩ := along94O adj q
    have bit : bit y = bit p := by have := change_color m; have := change_color my; omega
    have yd : height d y = height d p := by unfold height; rw [vy,vq,bit]
    have a1 := coord94O h p
    have a2 := coord94O h y
    have l' := relation106O h y
    exact ⟨q,m,y,my,by omega,by unfold level106O; omega⟩
  have adj : sides e (opp a) d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨q,m,vq,hq⟩ := along94O adj p
  obtain ⟨y,my,vy,hy⟩ := along94O adj q
  have bit : bit y = bit p := by have := change_color m; have := change_color my; omega
  have ye : height e y = height e p := by unfold height; rw [vy,vq,bit]
  have l' := relation106O h y
  exact ⟨q,m,y,my,by omega,by unfold level106O; omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tall107O.lean

```lean
import Covered107O
import Strip106O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {u : V}

def Tall107O (s : Strategy) (r n : ℕ) (d a : D) : Prop :=
  ∃ q ∈ front s n {d}, height a q + r = H s r a + n + 1

theorem tied107O (h : sides d a e) (eq : height d p = height d q)
    (la : height a p ≤ height a q) (le : height e p ≤ height e q) : p=q := by
  have v : value d p = value d q := by
    have bp := (side d p).2
    have bq := (side d q).2
    unfold height at eq
    rcases (side d p).1 with c|c <;> rw [c] at eq <;> omega
  have x := coord94O h p
  have y := coord94O h q
  have a1 := relation106O h p
  have a2 := relation106O h q
  exact point106O h (by omega) (by unfold level106O; omega)

theorem tieHeight107O (m : p ∈ children96O s n d) :
    height d p = H s (n+1) d + 1 := by
  obtain ⟨q,mq,qp⟩ := mem_biUnion.mp m
  obtain ⟨adj,hi⟩ := mem_filter.mp qp
  have step := (local_step d adj).1
  have z := (top95O mq).1
  omega

def gone107O (s : Strategy) (n : ℕ) (d : D) :=
  children96O s n d \ front s (n+1) {d}

theorem lost107O (h : sides d a e) (onD : active s (n+1) d)
    (m : p ∈ gone107O s n d)
    (topA : ∀ q ∈ front s (n+1) {d}, height a q ≤ height a p)
    (topE : ∀ q ∈ front s (n+1) {d}, height e q ≤ height e p) : False := by
  obtain ⟨q,mq⟩ := apexExists96O a onD
  have hq := (top95O mq.1).1
  have hp := tieHeight107O (mem_sdiff.mp m).1
  have rise := height_change s (n+1) d
  unfold active at onD
  have eq := tied107O h (by omega : height d q = height d p) (topA q mq.1) (topE q mq.1)
  exact (mem_sdiff.mp m).2 (eq ▸ mq.1)

theorem leak107O (s : Strategy) (n : ℕ) (d : D) (act : active s n d) :
    ((front s (n+1) {d}).card:ℤ) + (gone107O s n d).card + core100O s n d ≤
      (front s n {d}).card + core100O s (n+1) d + firstGain95O n d := by
  have sum := card_sdiff_add_card_eq_card (childSub96O act)
  have raw := child100O s n d
  unfold gone107O
  omega

theorem heightPast107O (rn : r ≤ n) (m : p ∈ front s n {d}) (a : D) :
    height a p + r ≤ H s r a + n + 1 := by
  have rise := peak_bound (f:=height a) s n (fun _ _ e => (local_step a e).1)
  have x : height a p ≤ H s (n+1) a := peak_lb _ (past_active p m).1
  have lo : H s n a + r ≤ H s r a + n := by
    clear x rise m
    induction n,rn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := height_change s k a
      omega
  change H s (n+1) a ≤ H s n a + 1 at rise
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Loss107O.lean

```lean
import Tall107O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

/-- A missing predicted child which is high enough along i to be
at least as far as every surviving child. -/
def Miss107O (s : Strategy) (n : ℕ) (d i : D) : Prop :=
  ∃ p ∈ gone107O s n d, ∀ q ∈ front s (n+1) {d}, height i q ≤ height i p

theorem cost107O (m : Miss107O s n d a) : 1 ≤ (gone107O s n d).card := by
  obtain ⟨p,mp,_⟩ := m
  exact card_pos.mpr ⟨p,mp⟩

theorem double107O (h : sides d a e) (act : active s (n+1) d)
    (m : Miss107O s n d a) (u : Miss107O s n d e) :
    2 ≤ (gone107O s n d).card := by
  obtain ⟨p,mp,ap⟩ := m
  obtain ⟨q,mq,eq⟩ := u
  refine one_lt_card.mpr ⟨p,mp,q,mq,?_⟩
  rintro rfl
  exact lost107O h act mp ap eq

theorem pairLoss107O (h : sides d a e) (act : active s (n+1) d)
    (next : active s (n+2) d)
    (m : Miss107O s n d a ∨ Miss107O s (n+1) d a)
    (u : Miss107O s n d e ∨ Miss107O s (n+1) d e) :
    2 ≤ (gone107O s n d).card + (gone107O s (n+1) d).card := by
  rcases m with low|high <;> rcases u with one|two
  · have := double107O h act low one; omega
  · have := cost107O low; have := cost107O two; omega
  · have := cost107O high; have := cost107O one; omega
  have := double107O h next high two; omega

theorem stall107O (h : sides d a e) (act : active s n d)
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (quiet : height e p ≤ height e q) :
    Miss107O s n d e ∨ Miss107O s (n+1) d e := by
  obtain ⟨u,mu,eu⟩ := ray96O h q
  by_cases hit : u ∈ front s (n+1) {d}
  · obtain ⟨y,my,ey⟩ := ray96O h u
    right
    refine ⟨y,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hit,my⟩,?_⟩,?_⟩
    · intro ok
      have := z.2 y ok
      omega
    intro w mw
    have := z.2 w mw
    omega
  left
  refine ⟨u,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,m.1,mu⟩,hit⟩,?_⟩
  intro w mw
  obtain ⟨y,my,yw⟩ := mem_biUnion.mp (childSub96O act mw)
  have step := (local_step e (mem_filter.mp yw).1).1
  have top := m.2 y my
  omega

theorem break107O (h : sides d a e) (rn : r ≤ n)
    (atN : Tall107O s r n d a) (off : ¬Tall107O s r (n+1) d a) :
    Miss107O s n d a := by
  have side : sides d e a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨rfl,rfl⟩
  obtain ⟨q,mq,hq⟩ := atN
  obtain ⟨u,mu,au⟩ := ray96O side q
  refine ⟨u,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,mq,mu⟩,fun m => off ⟨u,m,by omega⟩⟩,?_⟩
  intro w mw
  have := heightPast107O (show r ≤ n+1 by omega) mw a
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bonus107O.lean

```lean
import Loss107O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

open scoped Classical

noncomputable def marker107O (s : Strategy) (r n : ℕ) (d a : D) : ℤ :=
  if Tall107O s r n d a then 1 else 0

theorem flag107O (s : Strategy) (r n : ℕ) (d a : D) :
    0 ≤ marker107O s r n d a ∧ marker107O s r n d a ≤ 1 := by
  unfold marker107O
  split <;> omega

theorem debit107O (h : sides d a e) (rn : r ≤ n) :
    marker107O s r n d a ≤ (gone107O s n d).card + marker107O s r (n+1) d a := by
  unfold marker107O
  split
  · rename_i yes
    split
    · omega
    rename_i no
    have := cost107O (break107O h rn yes no)
    omega
  split <;> omega

theorem step107O (h : sides d a e) (rn : r ≤ n) (act : active s n d) :
    ((front s (n+1) {d}).card:ℤ) + core100O s n d + marker107O s r n d a ≤
      (front s n {d}).card + core100O s (n+1) d + firstGain95O n d +
      marker107O s r (n+1) d a := by
  have bill := debit107O (s:=s) h rn
  have raw := leak107O s n d act
  omega

theorem pair107O (h : sides d a e) (rn : r ≤ n)
    (act : active s n d) (next : active s (n+1) d) :
    ((front s (n+2) {d}).card:ℤ) + core100O s n d + marker107O s r n d a ≤
      (front s n {d}).card + core100O s (n+2) d + 1 +
      marker107O s r (n+2) d a := by
  have one := step107O h rn act
  have two := step107O h (show r ≤ n+1 by omega) next
  rw [show n+1+1=n+2 by rfl] at two
  have x := gainsPair96O d n
  omega

theorem quiet107O (h : sides d a e) (rn : r ≤ n)
    (act : active s n d) (next : active s (n+1) d) (last : active s (n+2) d)
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (quiet : height e p ≤ height e q) :
    ((front s (n+2) {d}).card:ℤ) + core100O s n d + marker107O s r n d a ≤
      (front s n {d}).card + core100O s (n+2) d + marker107O s r (n+2) d a := by
  have leak := stall107O h act z m quiet
  have x := gainsPair96O d n
  have one := leak107O s n d act
  have two := leak107O s (n+1) d next
  rw [show n+1+1=n+2 by rfl] at two
  have small : 1 ≤ (gone107O s n d).card + (gone107O s (n+1) d).card := by
    rcases leak with l|r
    · have := cost107O l; omega
    have := cost107O r; omega
  unfold marker107O
  split
  · rename_i yes
    split
    · omega
    rename_i no
    have outer : Miss107O s n d a ∨ Miss107O s (n+1) d a := by
      by_cases mid : Tall107O s r (n+1) d a
      · exact .inr (break107O h (by omega) mid no)
      exact .inl (break107O h rn yes mid)
    have := pairLoss107O h next last outer leak
    omega
  split <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Growth110O.lean

```lean
import Bonus107O
import Covered104O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t n T : ℕ} {d a e : D} {p q : V}

/-- Two steps from one nonbranching front to the next. If the upper
endpoint moves toward e, coveredMem104O pays for the new row. If it
does not move, quiet107O accounts for the missing predicted child. -/
theorem pairCost110O (h : sides d a e) (on0 : active s n d)
    (on1 : active s (n+1) d) (on2 : active s (n+2) d) (late : n+2 ≤ T)
    (rn : r ≤ n)
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (nb : ¬ branches p d)
    (time : (n:ℤ)+3+H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s (n+2) {d}).card:ℤ) + core100O s n d + marker107O s r n d a +
        before104O s r T d a e (value d q) ≤
      (front s n {d}).card + core100O s (n+2) d + marker107O s r (n+2) d a +
        before104O s r T d a e (value d p) := by
  have up : height d p = H s (n+1) d + 2 := by
    have h : height d p = H s (n+3) d := (top95O z.1).1
    have a : H s (n+2) d ≤ H s (n+1) d + 1 := height_change s (n+1) d
    have b : H s (n+3) d ≤ H s (n+2) d + 1 := height_change s (n+2) d
    change H s (n+1) d < H s (n+2) d at on1
    change H s (n+2) d < H s (n+3) d at on2
    omega
  have old := (top95O m.1).1
  have v := (older94O (show height d p = height d q + 2 by omega) e).2.1
  have bill := beforeStep104O s r T d a e (show value d q < value d p by omega)
  by_cases le : height e p ≤ height e q
  · have small := quiet107O h rn on0 on1 on2 z m le
    omega
  have no : ¬∃ x ∈ burn s (n+1), height d x = H s (n+1) d ∧ height e p ≤ height e x := by
    rintro ⟨x,mx,xh,xe⟩
    refine le (xe.trans (m.2 x (mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,?_⟩)))
    intro y my
    have u : height d y ≤ H s n d := peak_lb _ my
    unfold active at on0
    omega
  have w := fromEdge94O h (past_active p z.1).1 up nb no
  have base : M s (r+1) d < value d p := by
    have small : M s (r+1) d ≤ M s (n+1) d := peak_mono _ _ (by omega)
    have mx := labelMax98O m.1
    omega
  have paid := bill.2 (coveredMem104O h w (r:=r) (T:=T)
    (by omega) base (by omega) (by omega))
  have raw := pair107O h rn on0 on1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series110O.lean

```lean
import Growth110O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {r t T : ℕ} {d a e : D} {p : V}

theorem series110O (h : sides d a e) (kt : r ≤ t) (tt : t ≤ T)
    (run : ∀ j, r ≤ j → j ≤ t → active s j d)
    (m : Apex96O s t d e p)
    (time : (t:ℤ)+1 + H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s t {d}).card:ℤ) + core100O s r d + marker107O s r r d a ≤ (front s r {d}).card + firstGain95O r d +
      core100O s t d + marker107O s r t d a + before104O s r T d a e (value d p) := by
  have pos : 0 ≤ firstGain95O r d := by unfold firstGain95O; split <;> omega
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases init : t = r
    · subst t
      omega
    cases t with
    | zero => omega
    | succ u =>
      have ku : r ≤ u := by omega
      have onU := run _ ku (by omega)
      have onS := run (u+1) kt le_rfl
      have onestep := step107O h ku onU
      by_cases twice : u = r
      · subst u
        omega
      obtain ⟨q,mq⟩ := apexExists96O e onU
      obtain ⟨h1,v1⟩ := previous96O onU m mq
      have qt : (u:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e q := by omega
      by_cases br : branches p d
      · have c := firstEq95O m.1
        rw [if_pos br] at c
        have z := gainsPair96O d u
        have b : before104O s r T d a e (value d q) ≤ before104O s r T d a e (value d p) := by
          rcases v1.eq_or_lt with w|w
          · rw [w]
          exact (beforeStep104O s r T d a e w).1
        have prev := ih u (by omega) ku (by omega)
          (fun j l r => run j l (by omega)) mq qt
        omega
      cases u with
      | zero => omega
      | succ n =>
        have kn : r ≤ n := by omega
        have onN := run _ kn (by omega)
        obtain ⟨x,mx⟩ := apexExists96O e onN
        have prev := (previous96O onN mq mx).1
        have xt : (n:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e x := by omega
        have ret := ih n (by omega) kn (by omega)
          (fun j l r => run j l (by omega)) mx xt
        have pay := pairCost110O h onN onU onS tt kn m mx br (by omega)
        change ((front s (n+2) {d}).card:ℤ) + core100O s r d + marker107O s r r d a ≤
          (front s r {d}).card + firstGain95O r d + core100O s (n+2) d + marker107O s r (n+2) d a +
          before104O s r T d a e (value d p)
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Radius110O.lean

```lean
import Bonus107O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {S : Finset D}

theorem first110O (s : Strategy) (side : sides d a e) :
    ((front s 0 {d}).card:ℤ) + firstGain95O 0 d ≤ marker107O s 0 0 d a + 1 := by
  have sub : front s 0 {d} ⊆ forward origin d := by
    intro p mp
    obtain ⟨m,pd⟩ := past_active p mp
    have up := pd origin (origin_burn s 0)
    refine mem_filter.mpr ⟨?_,up⟩
    rw [burn_step] at m
    rcases mem_union.mp m with old|fresh
    · have u : p = origin := mem_singleton.mp old
      rw [u] at up
      exact (lt_irrefl _ up).elim
    obtain ⟨x,mx,g⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
    rw [show x=origin from mem_singleton.mp mx] at g
    exact g
  have h : ((forward origin d).card:ℤ) + firstGain95O 0 d ≤ 2 := by
    fin_cases d <;> decide
  have side' : sides d e a := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨rfl,rfl⟩
  unfold marker107O
  split
  · have z := card_le_card sub
    omega
  rename_i absent
  obtain ⟨u,mu,hu⟩ := ray96O side' origin
  have strict : front s 0 {d} ⊂ forward origin d := by
    refine ⟨sub,fun rev => absent ⟨u,rev mu,?_⟩⟩
    have z : H s 0 a = height a origin := peak_zero _ _
    omega
  have small := card_lt_card strict
  omega

theorem corner110O (s : Strategy) (side : sides d a e) (r : ℕ) :
    (((front s (r+1) {d}).filter fun q => H s (r+1) a < height a q).card:ℤ)
       ≤ marker107O s (r+1) (r+1) d a := by
  let G := (front s (r+1) {d}).filter fun q => H s (r+1) a < height a q
  have small : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    exact meet96O side m n x z
  have low : (G.card:ℤ) ≤ marker107O s (r+1) (r+1) d a := by
    by_cases none : G=∅
    · rw [none,card_empty]
      exact (flag107O s _ _ _ _).1
    obtain ⟨q,mq⟩ := nonempty_iff_ne_empty.mpr none
    obtain ⟨m,x⟩ := mem_filter.mp mq
    have w := heightPast107O le_rfl m a
    have hit : Tall107O s (r+1) (r+1) d a := ⟨q,m,by omega⟩
    unfold marker107O
    rw [if_pos hit]
    omega
  exact low

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fresh110O.lean

```lean
import Radius110O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {S : Finset D}

theorem erased110O (side : sides d a e) (ds : d ∈ S) (es : e ∉ S)
    (md : ¬active s r d) :
    ((front s (r+1) {d}).card:ℤ) + firstGain95O (r+1) d + credit s r S ≤
      marker107O s (r+1) (r+1) d a + 1 + credit s (r+1) S := by
  let G := (front s (r+1) {d}).filter fun q => H s (r+1) a < height a q
  let L := (front s (r+1) {d}).filter fun q =>
    firstGain95O (r+1) d = 0 ∧ H s (r+1) e < height e q
  have small : (G.card:ℤ) ≤ marker107O s (r+1) (r+1) d a := corner110O s side r
  have small' : (L.card:ℤ) + firstGain95O (r+1) d ≤ 1 := by
    rcases L.eq_empty_or_nonempty with no|yes
    · rw [no,card_empty]
      unfold firstGain95O
      split <;> omega
    obtain ⟨p,m⟩ := yes
    rw [(mem_filter.mp m).2.1,add_zero]
    norm_cast
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,_,x⟩ := mem_filter.mp mp
    obtain ⟨n,_,z⟩ := mem_filter.mp mq
    have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    exact meet96O side' m n x z
  have sub : front s (r+1) {d} ⊆ G ∪ L ∪ outside93O s r S := by
    intro q g
    by_cases free : q ∈ outside93O s r S
    · exact mem_union_right _ free
    apply mem_union_left
    rcases lt_or_ge (H s (r+1) a) (height a q) with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,cornerCase98O side ds es md g p free⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have pair := card_union_le G L
  have z := extraStep93O s r S
  unfold extra93O at z
  omega


theorem full110O (side : sides d a e) (ds : d ∈ S)
    (md : ¬active s r d) :
    ((front s (r+1) {d}).card:ℤ) + credit s r S ≤
      marker107O s (r+1) (r+1) d a + 1 + credit s (r+1) S := by
  let G := (front s (r+1) {d}).filter fun q => H s (r+1) a < height a q
  let L := (front s (r+1) {d}).filter fun q =>
    H s (r+1) e < height e q
  have small : (G.card:ℤ) ≤ marker107O s (r+1) (r+1) d a := corner110O s side r
  have small' : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    exact meet96O side' m n x z
  have sub : front s (r+1) {d} ⊆ G ∪ L ∪ outside93O s r S := by
    intro q g
    by_cases free : q ∈ outside93O s r S
    · exact mem_union_right _ free
    apply mem_union_left
    rcases lt_or_ge (H s (r+1) a) (height a q) with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,cornerCase99O side ds md g p free⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have pair := card_union_le G L
  have z := extraStep93O s r S
  unfold extra93O at z
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Initial110O.lean

```lean
import Fresh110O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

/-- At a restart, reserve the first member that owes its existence
to the ongoing advance of a. It will disappear if a later misses. -/
theorem reserve110O (side : sides d a e) (start : r=0 ∨ ¬active s (r-1) d) :
    ((front s r {d}).card:ℤ) + firstGain95O r d + 2 ≤ credit s r univ +
      marker107O s r r d a + min 1 (M s r e) := by
  have pos := nonneg s r e
  have low := first_credit s
  have red := firstErase98O s e
  have ds : d ∈ univ.erase e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have bound := (eraseBound97O s r e).1
  cases r with
  | zero =>
    have h := first110O s side
    omega
  | succ u =>
    have off : ¬active s u d := start.resolve_left (Nat.succ_ne_zero _)
    have x := erased110O side ds (notMem_erase _ _) off
    have y := full110O side (mem_univ _) off
    have z : credit s 0 univ ≤ credit s u univ := credit_mono s _ (Nat.zero_le u)
    have v : credit s 0 (univ.erase e) ≤ credit s u (univ.erase e) :=
      credit_mono s _ (Nat.zero_le u)
    have one : firstGain95O (u+1) d ≤ 1 := by unfold firstGain95O; split <;> omega
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Growth107O.lean

```lean
import Bonus107O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t n T : ℕ} {d a e : D} {p q : V}

/-- Two steps from one nonbranching front to the next. If the upper
endpoint moves toward e, coveredMem107O pays for the new row. If it
does not move, quiet107O accounts for the missing predicted child. -/
theorem pairCost107O (h : ClearWing107O s r T d a e) (on0 : active s n d)
    (on1 : active s (n+1) d) (on2 : active s (n+2) d) (late : n+2 ≤ T)
    (rn : r ≤ n)
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (nb : ¬ branches p d)
    (time : (n:ℤ)+3+H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s (n+2) {d}).card:ℤ) + core100O s n d + marker107O s r n d a +
        before107O s r T d e (value d q) ≤
      (front s n {d}).card + core100O s (n+2) d + marker107O s r (n+2) d a +
        before107O s r T d e (value d p) := by
  have up : height d p = H s (n+1) d + 2 := by
    have h : height d p = H s (n+3) d := (top95O z.1).1
    have a : H s (n+2) d ≤ H s (n+1) d + 1 := height_change s (n+1) d
    have b : H s (n+3) d ≤ H s (n+2) d + 1 := height_change s (n+2) d
    change H s (n+1) d < H s (n+2) d at on1
    change H s (n+2) d < H s (n+3) d at on2
    omega
  have old := (top95O m.1).1
  have v := (older94O (show height d p = height d q + 2 by omega) e).2.1
  have bill := beforeStep107O s r T d e (show value d q < value d p by omega)
  by_cases le : height e p ≤ height e q
  · have small := quiet107O h.side rn on0 on1 on2 z m le
    omega
  have no : ¬∃ x ∈ burn s (n+1), height d x = H s (n+1) d ∧ height e p ≤ height e x := by
    rintro ⟨x,mx,xh,xe⟩
    refine le (xe.trans (m.2 x (mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,?_⟩)))
    intro y my
    have u : height d y ≤ H s n d := peak_lb _ my
    unfold active at on0
    omega
  have w := fromEdge94O h.side (past_active p z.1).1 up nb no
  have base : M s (r+1) d < value d p := by
    have small : M s (r+1) d ≤ M s (n+1) d := peak_mono _ _ (by omega)
    have mx := labelMax98O m.1
    omega
  have paid := bill.2 (coveredMem107O h w (r:=r) (T:=T)
    (by omega) base (by omega) (by omega))
  have raw := pair107O h.side rn on0 on1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series107O.lean

```lean
import Growth107O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {r t T : ℕ} {d a e : D} {p : V}

theorem series107O (h : ClearWing107O s r T d a e) (kt : r ≤ t) (tt : t ≤ T)
    (run : ∀ j, r ≤ j → j ≤ t → active s j d)
    (m : Apex96O s t d e p)
    (time : (t:ℤ)+1 + H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s t {d}).card:ℤ) + core100O s r d + marker107O s r r d a ≤ (front s r {d}).card + firstGain95O r d +
      core100O s t d + marker107O s r t d a + before107O s r T d e (value d p) := by
  have pos : 0 ≤ firstGain95O r d := by unfold firstGain95O; split <;> omega
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases init : t = r
    · subst t
      omega
    cases t with
    | zero => omega
    | succ u =>
      have ku : r ≤ u := by omega
      have onU := run _ ku (by omega)
      have onS := run (u+1) kt le_rfl
      have onestep := step107O h.side ku onU
      by_cases twice : u = r
      · subst u
        omega
      obtain ⟨q,mq⟩ := apexExists96O e onU
      obtain ⟨h1,v1⟩ := previous96O onU m mq
      have qt : (u:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e q := by omega
      by_cases br : branches p d
      · have c := firstEq95O m.1
        rw [if_pos br] at c
        have z := gainsPair96O d u
        have b : before107O s r T d e (value d q) ≤ before107O s r T d e (value d p) := by
          rcases v1.eq_or_lt with w|w
          · rw [w]
          exact (beforeStep107O s r T d e w).1
        have prev := ih u (by omega) ku (by omega)
          (fun j l r => run j l (by omega)) mq qt
        omega
      cases u with
      | zero => omega
      | succ n =>
        have kn : r ≤ n := by omega
        have onN := run _ kn (by omega)
        obtain ⟨x,mx⟩ := apexExists96O e onN
        have prev := (previous96O onN mq mx).1
        have xt : (n:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e x := by omega
        have ret := ih n (by omega) kn (by omega)
          (fun j l r => run j l (by omega)) mx xt
        have pay := pairCost107O h onN onU onS tt kn m mx br (by omega)
        change ((front s (n+2) {d}).card:ℤ) + core100O s r d + marker107O s r r d a ≤
          (front s r {d}).card + firstGain95O r d + core100O s (n+2) d + marker107O s r (n+2) d a +
          before107O s r T d e (value d p)
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Birth107O.lean

```lean
import Bonus107O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

theorem birth107O (h : sides d a e)
    (off : ¬active s r d) (empty : Disjoint (front s (r+1) {d}) (front s (r+1) {e})) :
    ((front s (r+1) {d}).card:ℤ) + credit s r univ ≤
      marker107O s (r+1) (r+1) d a + credit s (r+1) univ := by
  let G := (front s (r+1) {d}).filter fun q => H s (r+1) a < height a q
  have small : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    exact meet96O h m n x z
  have low : (G.card:ℤ) ≤ marker107O s (r+1) (r+1) d a := by
    by_cases none : G=∅
    · rw [none,card_empty]
      exact (flag107O s _ _ _ _).1
    obtain ⟨q,mq⟩ := nonempty_iff_ne_empty.mpr none
    obtain ⟨m,x⟩ := mem_filter.mp mq
    have w := heightPast107O le_rfl m a
    have hit : Tall107O s (r+1) (r+1) d a := ⟨q,m,by omega⟩
    unfold marker107O
    rw [if_pos hit]
    omega
  have sub : front s (r+1) {d} ⊆ G ∪ outside93O s r univ := by
    intro q g
    by_cases free : q ∈ outside93O s r univ
    · exact mem_union_right _ free
    rcases lt_or_ge (H s (r+1) a) (height a q) with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
    have u := cornerCase99O h (mem_univ _) off g p free
    exfalso
    apply disjoint_left.mp empty g
    exact mem_filter.mpr ⟨(past_active q g).1,e,mem_singleton.mpr rfl,
      fun y my => lt_of_le_of_lt (peak_lb _ my) u⟩
  have size := (card_le_card sub).trans (card_union_le _ _)
  have z := extraStep93O s r univ
  unfold extra93O at z
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Anchor106O.lean

```lean
import Strip106O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

/-- Nearly full speed at either end gives an early witness in a
specified column, with no need to choose a consistent path. -/
theorem fast106O (s : Strategy) (d : D) (nr : n ≤ r) :
    H s r d + n ≤ H s n d + r := by
  induction r,nr using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    have := height_change s u d
    omega

theorem cross106O (d : D) (h : (r:ℤ) ≤ H s r d + 22) (pos : 0 ≤ x)
    (low : 2*x+23 ≤ (r:ℤ)) :
    ∃ p ∈ burn s (2*x+23).toNat, value d p = x := by
  let k := (2*x+23).toNat
  obtain ⟨q,mq,eq⟩ := peak_witness (height d) s k
  change height d q = H s k d at eq
  have c := fast106O s d (show k ≤ r by unfold k; omega)
  have e : x ≤ value d q := by
    have b := bitdiff d q
    unfold height at eq
    have : (k:ℤ)=2*x+23 := by unfold k; omega
    omega
  obtain ⟨u,uk,p,mp,col,_⟩ := track100O d mq pos e
  exact ⟨p,burn_mono s uk mp,col⟩

theorem early106O (h : Pocket106O s r d a e) (left : 2*x+23 ≤ (r:ℤ))
    (right : -2*x+23 ≤ (r:ℤ)) :
    ∃ n : ℕ, (n:ℤ)=max (2*x) (-2*x) + 23 ∧
      ∃ p ∈ burn s n, value a p = x ∧ -23 ≤ level106O d e p ∧ level106O d e p ≤ 11 := by
  have ex : ∃ n : ℕ, (n:ℤ)=max (2*x) (-2*x) + 23 ∧ ∃ p ∈ burn s n, value a p = x := by
    rcases le_or_gt 0 x with pos|neg
    · exact ⟨(2*x+23).toNat,by omega,cross106O a h.left pos left⟩
    obtain ⟨p,mp,xp⟩ := cross106O (opp a) h.right (show 0 ≤ -x by omega) (by omega)
    rw [flip] at xp
    exact ⟨(2*(-x)+23).toNat,by omega,p,mp,by omega⟩
  obtain ⟨u,hu,p,mp,xp⟩ := ex
  have hi (i : D) : -(u:ℤ) ≤ height i p := by
    have l : height (opp i) p ≤ H s u (opp i) := peak_lb _ mp
    rw [heightFlip94O] at l
    have h' := height_rate s u (opp i)
    omega
  have z := relation106O h.shape p
  have e1 := hi e
  have d1 := hi d
  have mr := burn_mono s (show u ≤ r by omega) mp
  have d2 := le_trans (peak_lb (height d) mr) h.ceilingD
  have e2 := le_trans (peak_lb (height e) mr) h.ceilingE
  exact ⟨u,hu,p,mp,xp,by unfold level106O; omega,by unfold level106O; omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Datum107O.lean

```lean
import Series107O
import Birth107O
import Anchor106O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v : ℕ}

theorem datum107O (h : ClearWing107O s r t d a e) (rv : r ≤ v) (vt : v ≤ t)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) + marker107O s r r d a ≤
      (front s r {d}).card + firstGain95O r d + credit s t univ -
      credit s r univ + marker107O s r v d a ∨ Short97O s v t d a e := by
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rv le_rfl)
  rcases le_or_gt ((v:ℤ)+1 + H s (t+1) e) ((t:ℤ)+height e p) with time|short
  · have bill := series107O h rv vt run mp time
    have cap := coveredBound107O h (rv.trans vt) (value d p)
    have mono : core100O s v d ≤ core100O s t d := coreMono100O s d vt
    left
    omega
  exact Or.inr (short97O h.side mp short)

theorem erase107O (rk : r ≤ k) (kv : k ≤ v) (miss : ¬active s k a) (d : D) :
    marker107O s r v d a = 0 := by
  unfold marker107O
  rw [if_neg]
  rintro ⟨p,m,h⟩
  have z : height a p ≤ H s (v+1) a := peak_lb _ (past_active p m).1
  have past := fast106O s a rk
  have later := fast106O s a (show k+1 ≤ v+1 by omega)
  unfold active at miss
  omega

theorem isolated107O (h : ClearWing107O s r t d a e) (rk : r ≤ k) (kv : k ≤ v) (vt : v ≤ t)
    (on : ∀ j, r ≤ j → j ≤ v → active s j d)
    (pos : 0 < r) (off : ¬active s (r-1) d)
    (empty : Disjoint (front s r {d}) (front s r {e}))
    (miss : ¬active s k a) (long : ¬Short97O s v t d a e) :
    ((front s v {d}).card:ℤ) + 2 ≤ credit s t univ := by
  have high := (datum107O h (rk.trans kv) vt on).resolve_right long
  have dead := erase107O rk kv miss d
  cases r with
  | zero => omega
  | succ u =>
    have low := birth107O (r:=u) h.side off empty
    have first : credit s 0 univ ≤ credit s u univ := credit_mono s _ (Nat.zero_le u)
    have init := first_credit s
    have b : firstGain95O (u+1) d ≤ 1 := by unfold firstGain95O; split <;> omega
    omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Guard110O.lean

```lean
import Series110O
import Initial110O
import Datum107O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v : ℕ}

/-- One full improvement when d survives a pause of a. The other
neighbour e may stop, restart, and overlap arbitrarily. -/
theorem leader110O (h : sides d a e) (rk : r ≤ k) (kv : k ≤ v) (vt : v ≤ t)
    (start : r=0 ∨ ¬active s (r-1) d) (miss : ¬active s k a)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) + 1 + max 1 (M s r e) ≤ M s t e + credit s t univ ∨
      Short97O s v t d a e := by
  have rv := rk.trans kv
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rv le_rfl)
  rcases le_or_gt ((v:ℤ)+1 + H s (t+1) e) ((t:ℤ)+height e p) with time|short
  · have bill := series110O h rv vt run mp time
    have cap := coveredBound104O (s:=s) h (rv.trans vt) (value d p)
    have mono : core100O s v d ≤ core100O s t d := coreMono100O s d vt
    have price := reserve110O h start
    have gone := erase107O rk kv miss d
    left
    omega
  exact Or.inr (short97O h mp short)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Relax111O.lean

```lean
import Bracket108
import Guard110O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {w y : ℕ}

/-- Neither extended stationarity nor the value of d at the second
loss is needed for this side of the transfer. -/
structure Relax111O (s : Strategy) (k v r w t y : ℕ) (d a e : D) : Prop where
  tr : Transfer98S s k v r w t d a e a e
  ty : t ≤ y
  price : H s k a + H s k (opp d) + 2*M s y e +
    2*(credit s y univ - 3 + spare94 s y) + 1 ≤ 2*(k:ℤ)

theorem relaxedRun111O (f : Relax111O s k v r w t y d a e) :
    k ≤ v ∧ v ≤ y ∧
    (lastIdle s k d = 0 ∨ ¬active s (lastIdle s k d-1) d) ∧
    ∀ j, lastIdle s k d ≤ j → j ≤ v → active s j d := by
  have tr := f.tr
  have kv := tr.old.start
  have run := tr.old.held
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have vy := (vw.trans tr.before).le.trans f.ty
  have now := (tr.three v kv.le vw).1
  have born : lastIdle s k d = 0 ∨ ¬active s (lastIdle s k d-1) d := by
    rcases eq_zero_or_pos (lastIdle s k d) with z|z
    · exact .inl z
    right
    classical
    unfold lastIdle at z ⊢
    split
    next h => rw [if_pos h] at z; omega
    next h =>
      push Not at h
      obtain ⟨i,ik,off⟩ := h
      change ¬active s (pause s k d) d
      rcases pause_cases s k d with eq|p
      · have w : i ≤ pause s k d :=
          le_max' _ i (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr ik,off⟩))
        rw [show pause s k d = i by omega]
        exact off
      exact p.2
  have u := idle_bounds s k d
  have act : ∀ j, lastIdle s k d ≤ j → j ≤ v → active s j d := by
    intro j lo hi
    rcases lt_or_ge j k with l|l
    · exact u.2.2 j lo l
    rcases hi.eq_or_lt with eq|lt
    · exact eq.symm ▸ now
    exact (run j l lt).1
  exact ⟨kv.le,vy,born,act⟩

theorem relaxedCenter111O (f : Relax111O s k v r w t y d a e)
    (long : ¬Short97O s v y d a e) :
    2*((front s v {d}).card:ℤ) + 2*max 1 (M s (lastIdle s k d) e) +
       H s k a + H s k (opp d) + 2*spare94 s y ≤ 2*(k:ℤ) + 3 := by
  have g := f.tr.old.gate
  obtain ⟨kv,vy,born,act⟩ := relaxedRun111O f
  have u := idle_bounds s k d
  have upper := (leader110O g.old.shape u.1 kv vy born g.old.leftOff act).resolve_right long

  have price := f.price
  omega

theorem relaxedBracket111O (f : Relax111O s k v r w t y d a e)
    (long : ¬Short97O s v y d a e) :
    H s k a + 3 + 2*paid s k (opp e) + 2*toll108 s k v y d a e ≤ H s k (opp e) ∧
    H s k (opp e) + 2*bonus d + 2*toll108 s k v y d a e ≤ H s k (opp d) ∧
    H s k (opp d) + 2 + 2*(tick94 v a + (credit s k univ - 3) + spare94 s v +
      (max 1 (M s (lastIdle s k d) e) - 1) + spare94 s y) ≤ H s k (opp a) := by
  have tr := f.tr
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have kt := g.gap
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap; omega)
  obtain ⟨_,cc,bb⟩ := tr.three v kv.le vw
  have upper := relaxedCenter111O f long
  obtain ⟨lo,hi⟩ := pressure105O g.old big kv tr.old.held miss cc bb
  have wing := wingLoad96 g.old big kv tr.old.held miss
  have left := g.old.leftOff
  have lag := rate_from s a (show k+1 ≤ v+1 by omega)
  unfold active at left
  unfold span at wing
  unfold toll108
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## RelaxAge111O.lean

```lean
import Relax111O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {w y : ℕ}

/- If the long alternative falls on the isolated direction, the
opposite direction's current run began within the opening two steps. -/
set_option maxHeartbeats 1300000 in
theorem relaxedAge111O (f : Relax111O s k v r w t y d a e)
    (long : ¬Short97O s v y d a e) :
    (lastIdle s k (opp d):ℤ) +
      2*(slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v:ℤ) +
        spare94 s y) ≤ 2 ∧
    (k:ℤ) + bonus d + 2*(slack105O s k a + paid s k (opp d)) ≤
      H s k (opp d) + 2 := by
  have tr := f.tr
  have g := tr.old.gate
  have kt := g.gap
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have vt : v+1 < t := by have := tr.old.gap; have := tr.order; have := tr.before; omega
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap; omega)
  have center := (tr.three v kv.le vw).2.1
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have pos := slackPos105O g.old big
  have ry := sparePos94 s y
  have rv := sparePos94 s v
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have gp : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have bd : 0 ≤ bonus d := by fin_cases d <;> decide
  have rk := (idle_bounds s k d).1
  obtain ⟨x,h,_⟩ := relaxedBracket111O f long
  unfold toll108 at x h
  have ax := width96 (s:=s) (n:=lastIdle s k d) (fun j l => g.prior j (by omega)) e
  have ee := bonus_upper s (lastIdle s k d) e
  have gi := idle_bounds s k (opp d)
  have gc := bonus_upper s (lastIdle s k (opp d)) (opp d)
  rw [gi.2.1] at gc
  have ag := uninterrupted le_rfl gi.1
  obtain ⟨_,be,bg,_,bb,_⟩ := sign_pattern g.old.shape
  unfold span at ax
  by_cases old : lastIdle s k (opp e) ≤ lastIdle s k d
  · have b := uninterrupted old rk
    omega
  have bi := idle_bounds s k (opp e)
  have bc := bonus_upper s (lastIdle s k (opp e)) (opp e)
  rw [bi.2.1] at bc
  have oldB := height_mono s (opp e) (le_of_not_ge old)
  have cost := spanAdvance105O g kv vt tr.old.held miss center
  have run := uninterrupted le_rfl rk
  have bound := height_rate s k (opp a)
  have bank := bank93 s t
  have wC := width96 (s:=s) (n:=lastIdle s k d) (fun j l => g.prior j (by omega)) d
  unfold span at cost wC
  rcases le_total (lastIdle s k (opp d)) (lastIdle s k d) with l|l
  · have slope := uninterrupted l rk
    omega
  have mono := height_mono s (opp d) l
  have pp : 0 ≤ paid s k (opp e) := nonneg _ _ _
  omega




end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## RelaxRig111O.lean

```lean
import RelaxAge111O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w y : ℕ}

set_option maxHeartbeats 900000 in
theorem relaxedRigid111O (f : Relax111O s k v r w t y d a e)
    (long : ¬Short97O s v y d a e) :
    bonus d = 0 ∧ H s k (opp d) + 2 = (k:ℤ) ∧
    H s k (opp a) = (k:ℤ) ∧ H s k (opp e) + 2 ≤ (k:ℤ) ∧
    H s k a + 3 + 2*paid s k (opp e) ≤ H s k (opp e) ∧
    M s (lastIdle s k d) e ≤ 1 := by
  have tr := f.tr
  have g := tr.old.gate
  have kt := g.gap
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have pos := slackPos105O g.old big
  have ry := sparePos94 s y
  have rv := sparePos94 s v
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have gp : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have bd : 0 ≤ bonus d := by fin_cases d <;> decide
  have age := (relaxedAge111O f long).2
  have cap := height_rate s k (opp a)
  have bank := bank93 s k
  obtain ⟨x,z,p⟩ := relaxedBracket111O f long
  unfold toll108 at x z
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem relaxedTwo111O (f : Relax111O s k v r w t y d a e)
    (long : ¬Short97O s v y d a e) :
    bonus d = 0 ∧ H s (lastIdle s k d) e = 2 ∧ M s (lastIdle s k d) e = 1 := by
  have tr := f.tr
  have g := tr.old.gate
  have kv := tr.old.start
  have kt := g.gap
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have vt : v+1 < t := by have := tr.old.gap; have := tr.order; have := tr.before; omega
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap; omega)
  have center := (tr.three v kv.le vw).2.1
  obtain ⟨bd,gk,dk,bk,lag,cap⟩ := relaxedRigid111O f long
  have rk := (idle_bounds s k d).1
  have cost := spanAdvance105O g kv vt tr.old.held miss center
  have bank := bank93 s t
  have rush := uninterrupted le_rfl rk
  have h0 := h_lo s (lastIdle s k d) d
  have b := idle_bounds s k (opp e)
  have age := uninterrupted le_rfl b.1
  have price := bonus_upper s (lastIdle s k (opp e)) (opp e)
  rw [b.2.1] at price
  have rem := (sign_pattern g.old.shape).2.2.2.2.1
  unfold span at cost
  have order : lastIdle s k (opp e) ≤ lastIdle s k d := by omega
  have recover := uninterrupted order rk
  have early := width96 (s:=s) (n:=lastIdle s k d) (fun j l => g.prior j (by omega)) e
  have ec := bonus_upper s (lastIdle s k d) e
  have be := (sign_pattern g.old.shape).2.1
  unfold span at early
  exact ⟨bd,by omega,by omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Guard111O.lean

```lean
import Guard110O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v : ℕ}

theorem reserve111O (side : sides d a e) (start : r=0 ∨ ¬active s (r-1) d)
    (bd : bonus d = 0) (he : H s r e = 2) :
    ((front s r {d}).card:ℤ) + firstGain95O r d + 2 ≤ credit s r univ +
      marker107O s r r d a := by
  have low := first_credit s
  have cap := height_rate s r e
  cases r with
  | zero => omega
  | succ u =>
    have off : ¬active s u d := start.resolve_left (Nat.succ_ne_zero _)
    have z : credit s 0 univ ≤ credit s u univ := credit_mono s _ (Nat.zero_le u)
    by_cases onE : active s (u+1) e
    · have y := full110O side (mem_univ _) off
      have parity := move_parity onE
      unfold firstGain95O
      split <;> omega
    have empty : Disjoint (front s (u+1) {d}) (front s (u+1) {e}) :=
      disjoint_left.mpr fun p _ m => onE (active_iff.mpr ⟨p,past_active p m⟩)
    have x := birth107O (r:=u) side off empty
    unfold firstGain95O
    split <;> omega

theorem leader111O (h : sides d a e) (rk : r ≤ k) (kv : k ≤ v) (vt : v ≤ t)
    (bd : bonus d = 0) (he : H s r e = 2) (me : M s r e = 1)
    (start : r=0 ∨ ¬active s (r-1) d) (miss : ¬active s k a)
    (run : ∀ j, r ≤ j → j ≤ v → active s j d) :
    ((front s v {d}).card:ℤ) + 3 ≤ M s t e + credit s t univ ∨
      Short97O s v t d a e := by
  have rv := rk.trans kv
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rv le_rfl)
  rcases le_or_gt ((v:ℤ)+1 + H s (t+1) e) ((t:ℤ)+height e p) with time|short
  · have bill := series110O h rv vt run mp time
    have cap := coveredBound104O (s:=s) h (rv.trans vt) (value d p)
    have mono : core100O s v d ≤ core100O s t d := coreMono100O s d vt
    have price := reserve111O h start bd he
    have gone := erase107O rk kv miss d
    left
    omega
  exact Or.inr (short97O h mp short)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Relaxed111O.lean

```lean
import RelaxRig111O
import Guard111O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {w y : ℕ}

theorem relaxed111O (f : Relax111O s k v r w t y d a e)
    : Short97O s v y d a e := by
  by_contra long
  obtain ⟨bd,he,me⟩ := relaxedTwo111O f long
  have fixed := (relaxedRigid111O f long).2.1
  have tr := f.tr
  have g := tr.old.gate
  have kv := tr.old.start
  have run := tr.old.held
  obtain ⟨_,vy,born,act⟩ := relaxedRun111O f
  have u := idle_bounds s k d
  have upper := (leader111O g.old.shape u.1 kv.le vy bd he me born g.old.leftOff act).resolve_right long

  have price := f.price
  have kt := g.gap
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap; omega)
  have wing := wingLoad96 g.old big kv run miss
  have left := g.old.leftOff
  have lag := rate_from s a (show k+1 ≤ v+1 by omega)
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have dr := height_rate s k (opp a)
  have v0 := sparePos94 s v
  have y0 := sparePos94 s y
  have b := bank93 s k
  unfold active at left
  unfold span at wing
  omega


theorem relaxedCase111O (tr : Transfer98S s k v r w t d a e a e)
    (_off : ¬active s w d) (ty : t ≤ y)
    (_flat : H s (t+1) e = H s k e)
    (price : H s k a + H s k (opp d) + 2*M s y e +
      2*(credit s y univ - 3 + spare94 s y) + 1 ≤ 2*(k:ℤ)) :
    Short97O s v y d a e :=
  relaxed111O ⟨tr,ty,price⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Full111Q.lean

```lean
import Barrier108Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

/-- A B pause is charged on the four directions other than B and G.
The saturated D corner costs only a singleton. -/
theorem fullB111Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e)
    (big : 4*(k:ℤ)+1 ≤ high s k)
    (par : H s k a % 2 = (k:ℤ)%2)
    (jk : j ≤ k) (off : j=0 ∨ ¬active s (j-1) (opp e)) :
    window108Q s k a < (k:ℤ)-j := by
  have bill := debitTwo108Q h.shape jk off
  have gain := gain108Q jk h.outerR
  have cap := cutBG108Q h eq
  have mass₀ := forkKick94 h big
  have g := active_mass h.single
  have c := (edgeWidth94 (flipFork96 h).shape h.middle).2 h.leftOff par
  have old := h.leftOff
  have still := h.rightOff
  have up := bonus_upper s k e
  have b := height_rate s k (opp e)
  have ad := height_rate s k (opp a)
  have aa := height_rate s k a
  unfold window108Q
  unfold span
  rw [side_high s k h.shape]
  unfold active at old still
  unfold tick94 at mass₀ gain
  obtain ⟨ba,be,bg,_,bb,alt⟩ := sign_pattern h.shape
  rw [be] at up
  rw [bg] at g
  rw [ba] at mass₀
  rw [bb] at gain
  rcases alt with p|p <;> rw [p] at up g c gain mass₀ <;> omega

/-- On deleting G, only C, B and one point on D remain. -/
theorem fullG111Q (h : Fork94 s k d a e)
    (eq : H s k (opp a) = H s k (opp d) + 2*M s k e)
    (big : 4*(k:ℤ)+1 ≤ high s k)
    (par : H s k a % 2 = (k:ℤ)%2)
    (jk : j ≤ k) (off : j=0 ∨ ¬active s (j-1) (opp d)) :
    window108Q s k a < (k:ℤ)-j := by
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have bill := debitOne108Q jk off
  have gain := gain108Q jk h.single
  have cap := cutG108Q h eq
  have ad := height_rate s k (opp a)
  have aa := height_rate s k a
  have mass₀ := forkKick94 h big
  have c := (edgeWidth94 (flipFork96 h).shape h.middle).2 h.leftOff par
  have b := (edgeWidth94 side h.outerR).2 h.leftOff par
  have g := height_change s k (opp d)
  have old := h.leftOff
  have still := h.rightOff
  have up := bonus_upper s k e
  unfold window108Q
  unfold span
  rw [side_high s k h.shape]
  unfold active at old still
  unfold tick94 at mass₀ gain
  obtain ⟨ba,be,bg,_,bb,alt⟩ := sign_pattern h.shape
  rw [be] at up
  rw [bg] at gain
  rw [ba] at mass₀
  rw [bb] at b
  rcases alt with p|p <;> rw [p] at up c b gain mass₀ <;> omega


#print axioms fullB111Q
#print axioms fullG111Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rim111Q.lean

```lean
import Full111Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

/-- No saturated corner is possible before the first drop below four movers,
including on a previously full axis. -/
theorem rim111Q (h : Fork94 s k d a e) (prior : priorFour93 s k) :
    H s k (opp a) + 2 ≤ H s k (opp d) + 2*M s k e := by
  by_cases lag : span s k a < 2*(k:ℤ)
  · exact strictRim108Q h prior lag
  have full : H s k a = (k:ℤ) := by
    have x := height_rate s k a
    have y := height_rate s k (opp a)
    unfold span at lag
    omega
  have par : H s k a % 2 = (k:ℤ)%2 := by rw [full]
  by_contra bad
  have eq : H s k (opp a) = H s k (opp d) + 2*M s k e := by
    have r := rim100S s k h.shape
    have p := move_parity h.outerL
    have q := move_parity h.single
    omega
  have c := (edgeWidth94 (flipFork96 h).shape h.middle).2 h.leftOff par
  have live : 1 ≤ (front s k {d}).card := by
    obtain ⟨p,m,z⟩ := active_iff.mp h.middle
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨m,_,mem_singleton_self _,z⟩⟩
  have old := h.leftOff
  have still := h.rightOff
  unfold active at old still
  have pos : 0 < k := by
    have x := h_lo s k d
    have y := height_rate s k e
    rcases (sign_pattern h.shape).2.2.2.2.2 with p|p <;> rw [p] at c <;> omega
  have big := fourHigh93 prior pos
  have b := fullB111Q h eq big par (Nat.zero_le k) (.inl rfl)
  have y := (windowMin108Q s k a big).1
  let m := ((k:ℤ) - window108Q s k a - 1).toNat
  have bound : m ≤ k ∧ window108Q s k a + 1 = (k:ℤ) - m := by
    unfold m
    omega
  have all (i : ℕ) (l : m ≤ i) (r : i < k) :
      active s i d ∧ active s i (opp d) ∧ active s i (opp e) := by
    refine ⟨?_,?_,?_⟩
    · by_contra no
      have := (tariffC108Q h eq (j:=i+1) r (.inr no)).2 par
      omega
    · by_contra no
      have := fullG111Q h eq big par (j:=i+1) r (.inr no)
      omega
    by_contra no
    have := fullB111Q h eq big par (j:=i+1) r (.inr no)
    omega
  have rate := windowRate108Q h.shape bound.1 all
  have row := height_mono s e bound.1
  by_cases mp : 0 < m
  · have low := fourHigh93 (s:=s) (n:=m) (fun i l => prior i (by omega)) mp
    have z := (windowMin108Q s m a low).1
    omega
  have x := height_run (s:=s) (d:=d) bound.1 (fun i l r => (all i l r).1)
  have q := height_run (s:=s) (d:=opp d) bound.1 (fun i l r => (all i l r).2.1)
  have u := height_run (s:=s) (d:=opp e) bound.1 (fun i l r => (all i l r).2.2)
  have m₀ := h_lo s m d
  have m₁ := h_lo s m (opp d)
  have m₂ := h_lo s m (opp e)
  unfold window108Q span at bound
  rw [side_high s k h.shape] at bound
  rcases (sign_pattern h.shape).2.2.2.2.2 with p|p <;> rw [p] at c <;> omega

#print axioms rim111Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Stretch110.lean

```lean
import Hold110

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {y z : ℕ}

noncomputable def toll110 (s : Strategy) (j : ℕ) (d a : D) : ℤ :=
  edgeTax93 s j (opp a) + edgeTax93 s j d + (((j:ℤ)+1-bonus a)%2)

theorem mod110 (s : Strategy) (j : ℕ) (d a : D) :
    1 ≤ toll110 s j d a ∨ 1 ≤ toll110 s (j+1) d a := by
  have x := tax93 s j (opp a)
  have b := tax93 s j d
  have c := tax93 s (j+1) (opp a)
  have g := tax93 s (j+1) d
  unfold toll110
  omega

theorem later110 (f : Hold110 s t z d a e)
    (last : ∀ j, y < j → j ≤ z → (moves s j).card = 3 → toll110 s j d a < 1)
    (j : ℕ) (lo : y+1 ≤ j) (hi : j+1 ≤ z) :
    1 ≤ (surplusH s (j+1+1) - surplusH s (j+1)) + (H s (j+1) e - H s j e) := by
  have cnt (i : ℕ) (l : i ≤ z) := before_split s i
    (fun u h => f.clear u (by omega))
  have now := cnt _ hi
  have next := high_step s (j+1)
  have lift := height_mono s e (show j ≤ j+1 by omega)
  unfold surplusH
  by_cases off : active s j e
  · unfold active at off
    omega
  by_contra! bad
  have h := last _ (show y < j+1 by omega) hi (by omega)
  have p := cnt j (by omega)
  have prev : 4 ≤ (moves s j).card := by
    by_contra! small
    have earlier := last j (by omega) (by omega) (by omega)
    have alt := mod110 s j d a
    omega
  have cost : 1 ≤ toll110 s (j+1) d a := by
    unfold toll110
    simpa using lastTax100S f.hint prev off
  omega

theorem stretch110 (f : Hold110 s t z d a e)
    (last : ∀ j, y < j → j ≤ z → (moves s j).card = 3 → toll110 s j d a < 1)
    (n : ℕ) (yn : y ≤ n) (nz : n ≤ z) :
    (n:ℤ)-y ≤ surplusH s n - surplusH s y + (H s n e - H s y e) + 2 := by
  have mono := height_mono s e yn
  have fund := over_span (s:=s) yn 3
    (fun i _ l => before_split s i (fun j p => f.clear j (by omega)))
  by_cases near : n < y+2
  · unfold surplusH; omega
  suffices ∀ j, y+1 ≤ j → j+1 ≤ z →
      (j:ℤ)+1-y ≤ surplusH s (j+1)-surplusH s y + (H s j e-H s y e)+2 by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have x := this j (by omega) (by omega)
    have w := height_mono s e (show j ≤ n by omega)
    rw [show j+1=n from hj.symm] at x
    omega
  intro j l
  induction j,l using Nat.le_induction with
  | base =>
    intro z'
    have m := height_mono s e (show y ≤ y+1 by omega)
    have v := over_span (s:=s) (show y ≤ y+1+1 by omega) 3
      (fun i _ l => before_split s i (fun u p => f.clear u (by omega)))
    unfold surplusH
    omega
  | succ i l ih =>
    intro step
    have x := ih (by omega)
    have p := later110 f last i l (by omega)
    change ((i+1:ℕ):ℤ)+1-y ≤ surplusH s (i+1+1)-surplusH s y + (H s (i+1) e-H s y e)+2
    omega

#print axioms stretch110


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price110.lean

```lean
import Stretch110

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z y : ℕ}

def price110 (s : Strategy) (k y : ℕ) (d a e : D) : Prop :=
  H s k a + H s k (opp d) + 2*M s y e +
    2*(credit s y univ - 3 + spare94 s y) + 1 ≤ 2*(k:ℤ)

theorem chargeE110 (f : Hold110 s t z d a e) (ty : t ≤ y) (yz : y ≤ z) :
    H s y e - H s t e ≤ surplusH s y - surplusH s t := by
  induction y,ty using Nat.le_induction with
  | base => omega
  | succ i ti ih =>
    have prev := ih (by omega)
    have count := before_split s i (fun j l => f.clear j (by omega))
    have rise := high_step s i
    have x := height_change s i e
    change H s (i+1) e - _ ≤ surplusH s (i+1) - _
    unfold surplusH at prev ⊢
    rcases count.eq_or_lt with w|w
    · have off : ¬active s i e := by
        intro bad
        have hit : e ∈ moves s i := mem_filter.mpr ⟨mem_univ _,bad⟩
        rw [stable110 f ti (by omega) w.symm] at hit
        rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
      unfold active at off
      omega
    omega

theorem holdPrice110 (g : Gate94 s k t d a e)
    (held : ∀ j, k < j → j ≤ t → active s j a ∧ active s j (opp d))
    (f : Hold110 s t z d a e) (ty : t ≤ y) (yz : y ≤ z) (three : (moves s y).card = 3) :
    (1 ≤ toll110 s y d a → price110 s k y d a e) ∧
    H s y e - H s k e ≤ score94 s k d a e + 1 := by
  have kt := g.gap
  have one := g.old.single
  have all (j : ℕ) (kj : k+1 ≤ j) (jy : j < y) : active s j a ∧ active s j (opp d) := by
    rcases le_total j t with h|h
    · exact held j kj h
    exact f.pair j h (by omega)
  have cap := massEnd100S g.old.shape (stable110 f ty yz three)
  have x := height_run (s:=s) (d:=a) (show k+1 ≤ y by omega)
    (fun i l r => (all i l r).1)
  have y₁ := height_run (s:=s) (d:=opp d) (show k+1 ≤ y by omega)
    (fun i l r => (all i l r).2)
  have u := height_mono s a (show k ≤ k+1 by omega)
  have z₁ := tax93 s y d
  have z₂ := tax93 s y (opp a)
  have top := bonus_upper s y e
  have bg := (sign_pattern g.old.shape).2.1
  have m := bank93 s y
  have n := sparePos94 s y
  unfold active at one
  unfold price110 score94 toll110
  omega

#print axioms holdPrice110


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Select110.lean

```lean
import Price110

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z : ℕ}

/-- A later three-mover date where the arc estimate is sharp enough.
A stretch of unfavourable parities forces movement of the opposing side. -/
theorem select110 (g : Gate94 s k t d a e)
    (held : ∀ j, k < j → j ≤ t → active s j a ∧ active s j (opp d))
    (delay : surplusH s z - surplusH s t + score94 s k d a e + 4 ≤ (z:ℤ)-t ∨ 1 ≤ toll110 s t d a)
    (f : Hold110 s t z d a e) (endThree : (moves s z).card = 3) :
    ∃ y, t ≤ y ∧ y ≤ z ∧ (moves s y).card = 3 ∧ price110 s k y d a e ∧
      (z:ℤ)-y + (H s (y+1) e - H s k e) ≤
      surplusH s z - surplusH s t + score94 s k d a e + 3 := by
  classical
  have kt := g.gap
  have tz := f.order
  have endPay := (holdPrice110 g held f tz le_rfl endThree).2
  let P := (range (z+1)).filter fun i => t ≤ i ∧ (moves s i).card=3 ∧ 1 ≤ toll110 s i d a
  have full : P.Nonempty := by
    rcases delay with delay|tax
    · by_contra absent
      have no (i : ℕ) (ti : t < i) (iz : i ≤ z) (small : (moves s i).card = 3) :
          toll110 s i d a < 1 := by
        by_contra! bad
        exact absent ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ti.le,small,bad⟩⟩
      have u := stretch110 f no z tz le_rfl
      have m := height_mono s e (show k ≤ t by omega)
      omega
    have start : (moves s t).card = 3 := by
      rw [f.start]
      rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,start,tax⟩⟩

  let y := P.max' full
  have inside : y ∈ P := max'_mem _ _
  obtain ⟨bounded,ty,three,pay⟩ := mem_filter.mp inside
  have yz : y ≤ z := Nat.lt_succ_iff.mp (mem_range.mp bounded)
  have last (i : ℕ) (yi : y < i) (iz : i ≤ z) (small : (moves s i).card = 3) :
      toll110 s i d a < 1 := by
    by_contra! bad
    have x : i ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,small,bad⟩
    exact (not_le_of_gt yi) (le_max' _ _ x)
  have bound := stretch110 f last z yz le_rfl
  have paid := (holdPrice110 g held f ty yz three).1 pay
  refine ⟨y,ty,yz,three,paid,?_⟩
  have off : ¬active s y e := by
    intro act
    have bad : e ∈ moves s y := mem_filter.mpr ⟨mem_univ _,act⟩
    rw [stable110 f ty yz three] at bad
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert bad <;> decide
  have x := chargeE110 f ty yz
  have lower := height_mono s e ty
  unfold active at off
  omega

#print axioms select110


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Single112.lean

```lean
import Relaxed111O
import Rim111Q
import Select110

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {q : V} {S : Finset D}

theorem outside112 (side : sides d a e) (ds : d ∈ S) (md : ¬active s r d)
    (me : ¬active s r e)
    (apart : ∀ p ∈ front s (r+1) {d}, ¬past (burn s (r+1)) (opp a) p)
    (m : q ∈ front s (r+1) {d}) (small : height a q ≤ H s (r+1) a) :
    q ∈ outside93O s r S := by
  obtain ⟨mb,pd⟩ := past_active q m
  have bad : ¬past (burn s (r+1)) a q := by
    obtain ⟨x,mx,hx⟩ := peak_witness (height a) s (r+1)
    change height a x = H s (r+1) a at hx
    intro g
    have := g x mx
    omega
  refine outsideCost93O (mem_union_left _ (mem_filter.mpr ⟨mb,d,ds,pd⟩)) ?_
  intro i _ onI pi
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact md onI
  · have u := pi origin (origin_burn s (r+1))
    have v := pd origin (origin_burn s (r+1))
    rw [heightFlip94O,heightFlip94O] at u
    omega
  · exact bad pi
  · exact apart q m pi
  · exact me onI
  · exact bad (sidePast95O side pd pi)

theorem single112 (side : sides d a e) (ds : d ∈ S) (md : ¬active s r d)
    (me : ¬active s r e)
    (apart : ∀ p ∈ front s (r+1) {d}, ¬past (burn s (r+1)) (opp a) p) :
    ((front s (r+1) {d}).card:ℤ) + credit s r S ≤ 1 + credit s (r+1) S := by
  let G := (front s (r+1) {d}).filter fun q => H s (r+1) a < height a q
  have small : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    exact meet96O side m n x z
  have sub : front s (r+1) {d} ⊆ G ∪ outside93O s r S := by
    intro q g
    rcases lt_or_ge (H s (r+1) a) (height a q) with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
    exact mem_union_right _ (outside112 side ds md me apart g p)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have z := extraStep93O s r S
  unfold extra93O at z
  omega

#print axioms single112


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Apart112.lean

```lean
import Single112

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {y w : ℕ}

/-- There is no common new point of the returning wing and d
while the intervening side has not gained mass. -/
theorem apart112 (tr : Transfer98S s k v r w t d a e a e)
    (vn : v ≤ n) (nw : n < w) (flat : M s (n+1) e ≤ M s k e) :
    ∀ p ∈ front s (n+1) {opp a}, ¬past (burn s (n+1)) (opp (opp d)) p := by
  intro p hit together
  rw [(opp_facts d).2] at together
  obtain ⟨q,mq,x⟩ := peak_witness (height d) s (n+1)
  obtain ⟨u,mu,b⟩ := peak_witness (height (opp a)) s (n+1)
  change height d q = H s (n+1) d at x
  change height (opp a) u = H s (n+1) (opp a) at b
  have p₁ := together q mq
  have p₂ := (past_active p hit).2 u mu
  have h := tr.old.gate.old
  have kv := tr.old.start
  have d₁ := height_run (s:=s) (d:=d) (show k ≤ n+1 by omega)
    (fun i l h => (tr.three i l (by omega)).1)
  have early := h.outerL
  have cont := height_mono s (opp a) (show k+1 ≤ n+1 by omega)
  have side : sides e (opp a) d := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have upper := angular103S s k side
  have price : 2*M s k e - bonus e ≤ H s k e := short_step s k e
  have cap := bonus_upper s (n+1) e
  have bound := height_change s (n+1) e
  have pe : height e p ≤ H s (n+1+1) e := peak_lb _ (past_active p hit).1
  have adj := adj95O side p
  have bit := bitdiff d p
  have he : bonus d ≤ 1 := by fin_cases d <;> decide
  rw [x] at p₁
  unfold height at p₁
  unfold active at early
  omega

theorem phase112 (kn : k ≤ n) (flat : M s (n+1) e ≤ M s k e)
    (h : sides d a e) (gain : firstGain95O (n+1) (opp a) = 1) :
    ¬active s n e := by
  intro bad
  have h₁ := active_mass bad
  have h₂ := next_mass bad
  have h₃ := height_change s n e
  have m : M s k e ≤ M s n e := peak_mono _ _ kn
  have x := move_parity bad
  obtain ⟨_,be,_,ba,_,alt⟩ := sign_pattern h
  unfold active at bad
  unfold firstGain95O at gain
  rw [ba] at gain
  rw [be] at h₁ h₂
  split at gain <;> rcases alt with z|z <;> rw [z] at h₁ h₂ <;> omega

#print axioms apart112
#print axioms phase112


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price112.lean

```lean
import Apart112

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {y w u : ℕ}

theorem wingUpper112 (tr : Transfer98S s u v r w t d a e a e)
    (wy : w ≤ y) (long : ¬Short97O s w y (opp a) (opp d) e) :
    ((front s w {opp a}).card:ℤ) + credit s v univ + M s u e ≤
      2 + credit s y univ + M s y e := by
  classical
  have b := tr.old
  have g := b.gate
  have uv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have miss := b.quiet v le_rfl (by have := b.gap; omega)
  let P := (range w).filter (fun k => ¬active s k (opp a))
  have mv : v ∈ P := mem_filter.mpr ⟨mem_range.mpr vw,miss⟩
  let n := P.max' ⟨v,mv⟩
  have vn : v ≤ n := le_max' _ v mv
  obtain ⟨small,quiet⟩ := mem_filter.mp (show n ∈ P from max'_mem _ _)
  have nw := mem_range.mp small
  have run (k : ℕ) (l : n < k) (r : k ≤ w) : active s k (opp a) := by
    rcases r.eq_or_lt with z|z
    · exact z.symm ▸ tr.onWing
    by_contra no
    have hit : k ∈ P := mem_filter.mpr ⟨mem_range.mpr z,no⟩
    exact (not_le_of_gt l) (le_max' _ k hit)
  have side : sides (opp a) (opp d) e := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have bound := (datum104O side (show n+1 ≤ w by omega) wy run).resolve_right long
  have mono : credit s v univ ≤ credit s n univ := credit_mono s _ vn
  have born := birth99O side (mem_univ _) quiet
  have rise : firstGain95O (n+1) (opp a) = 0 ∨ firstGain95O (n+1) (opp a) = 1 := by
    unfold firstGain95O
    split <;> simp
  have old : M s u e ≤ M s (n+1) e := peak_mono _ _ (by omega)
  by_cases fixed : M s (n+1) e ≤ M s u e
  · rcases rise with x|x
    · omega
    have off := phase112 (show u ≤ n by omega) fixed g.old.shape x
    have apart := apart112 tr vn nw fixed
    have single := single112 side (mem_univ _) quiet off apart
    omega
  omega

theorem wingShort112 (f : Relax111O s k v r w t y d a e)
    (off : ¬active s w d) :
    Short97O s w y (opp a) (opp d) e := by
  by_contra deny
  have tr := f.tr
  have g := tr.old.gate
  have kt := g.gap
  have kw : k < w := by have := tr.old.gap; have := tr.order; have := tr.old.start; omega
  have pay := f.price
  have upper := wingUpper112 tr (tr.before.le.trans f.ty) deny
  have lower := widthCargo99S g.old kw
    (fourHigh93 (fun j l => g.prior j (by omega)) g.pos) tr.three off tr.onWing
  have low := rim111Q g.old (fun j l => g.prior j (by omega))
  have lag := rate_from s a (show k+1 ≤ w+1 by omega)
  have left := g.old.leftOff
  have pos := positiveLoss96 s k w
  have base := bank93 s v
  have spare := sparePos94 s y
  unfold active at left
  unfold span tick94 at lower
  omega

#print axioms wingUpper112
#print axioms wingShort112


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Limit112.lean

```lean
import Price112

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {y z w : ℕ} {i : D}

theorem limit112 (p : Threshold106 s z i) (f : Relax111O s k v r w t y d a e)
    (tz : t ≤ z) (off : ¬active s w d) :
    2*(high s t - 4*(t:ℤ)) + 1 + score94 s k d a e +
      (surplusH s z - surplusH s t) - ((z:ℤ)-y) ≤
        (H s (y+1) e - H s k e) + (H s w e - H s k e) := by
  have tr := f.tr
  have shortC := relaxed111O f
  have shortD := wingShort112 f off
  have b := tr.old
  have g := b.gate
  have kv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have wt := tr.before
  have kt := kv.trans (vw.trans wt)
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have miss := b.quiet _ le_rfl (by have := b.gap; omega)
  have now := (tr.three v kv.le vw).1
  have c := shortC107 g.old big kv b.held miss now shortC
  have l := shortD107 g.old big (kv.trans vw) tr.three off tr.onWing shortD
  have spare := sparePos94 s v
  have bank := bank93 s k
  have loss := positiveLoss96 s k w
  have tick : 0 ≤ tick94 w a := by unfold tick94; omega
  have clk := clock107 p tz
  have mono := height_mono s e (kv.trans vw).le
  have way : lag107 s t i = lag107 s t d ∨ lag107 s t i = lag107 s t a ∨
      lag107 s t i = lag107 s t e := by
    have side := g.old.shape
    have eq : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
    unfold lag107 span
    rcases eq with h|h|h|h|h|h <;> rw [h] <;>
      simp only [(opp_facts d).2,(opp_facts a).2,(opp_facts e).2,add_comm,or_true,true_or]
  rcases way with cc|aa|ee
  · have w₁ := lagMono107 s d kt.le
    have x := height_rate s k a
    have y := height_rate s k (opp a)
    unfold lag107 span at c
    unfold lag107 span at w₁ cc clk
    omega
  · have x := height_rate s t a
    have y := height_rate s k (opp a)
    have rr := rate_from s (opp a) wt.le
    unfold lag107 span at aa clk
    omega
  have pace := rate_from s e wt.le
  have x := height_rate s k e
  have y := height_rate s t (opp e)
  have rr := height_mono s (opp a) (kv.trans vw).le
  unfold lag107 span at ee clk
  omega

#print axioms limit112


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch113Q.lean

```lean
import Restricted105O
import Transfer98S

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t y : ℕ}

theorem retained113Q (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k ≤ v) (run : held94 s k v d a e) (miss : ¬active s v (opp a)) :
    v + 2 + slack105O s k a + tick94 v a + spare94 s v + (rearTotal94O s v : ℤ) + paid s k (opp d) ≤
      ((front s v {d,opp e}).card:ℤ) + M s v (opp d) := by
  let T := ({opp d} : Finset D)
  have sets : T ⊆ carrier94 a e ∧ carrier94 a e \ T = {d,opp a,opp e} := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      fin_cases d <;> unfold T carrier94 <;> decide
  have keep : a ∉ T ∧ opp a ∉ T := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold T <;> decide
  have raw := retained105O h big kv run sets.1 keep.1 keep.2
  have f : front s v {d,opp e} = front s v {d,opp a,opp e} := by
    apply restricted (by intro i m; simp only [mem_insert,mem_singleton] at m ⊢; tauto)
    intro i mi onI
    have no : i ≠ opp a := fun z => miss (z ▸ onI)
    simp only [mem_insert,mem_singleton] at mi ⊢
    tauto
  have extra : ∑ i ∈ T, paid s k i = paid s k (opp d) := by simp [T]
  have cost : mass s v T = M s v (opp d) := by simp [mass,T]
  rw [sets.2,←f,cost] at raw
  omega

theorem move113Q (vw : v < w) (run : ∀ j, v ≤ j → j < w → active s j i) :
    2*M s w i = 2*M s v i + (w:ℤ) - v +
      (2*bonus i-1)*((w:ℤ)%2) - (2*bonus i-1)*((v:ℤ)%2) := by
  have first := run v le_rfl vw
  have span := height_run vw.le run
  have par := move_parity first
  rw [active_mass first, massParity96 s w i (by omega)]
  omega

/-- Carry the joint C,B account after losing D. When B pauses, the entire
account is due on C. -/
theorem switch113Q (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (vw : v < w) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (three : threeHeld96 s k w d e)
    (off : ¬active s w (opp e)) :
    (k:ℤ) + v - H s k (opp d) + 3 + bonus d + tick94 v a + 2*tick94 w a +
      2*(slack105O s k a + paid s k (opp d) + spare94 s w + (rearTotal94O s w : ℤ)) ≤
        2*((front s w {d}).card:ℤ) := by
  have init := retained113Q h big kv.le run miss
  have carry := rearMono94O s {d,opp e} vw.le
  change credit s v {d,opp e} - (rearTotal94O s v:ℤ) ≤
    credit s w {d,opp e} - (rearTotal94O s w:ℤ) at carry
  have f : front s w {d} = front s w {d,opp e} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_self _ _))
    intro i mi onI
    rcases mem_insert.mp mi with rfl|m
    · exact mem_singleton_self _
    exact (off ((mem_singleton.mp m) ▸ onI)).elim
  have ne : d ≠ opp e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  unfold credit mass at carry
  rw [←f,sum_pair ne,sum_pair ne] at carry
  have x := move113Q vw (fun j l h => (three j (by omega) h).1)
  have z := move113Q vw (fun j l h => (three j (by omega) h).2.2)
  have center := active_mass (three v kv.le vw).2.1
  have dist := height_run kv.le (fun j l h => (three j l (h.trans vw)).2.1)
  obtain ⟨ba,_,bg,_,bb,alt⟩ := sign_pattern h.shape
  unfold spare94 tick94 at init ⊢
  rw [ba] at init ⊢
  rw [bg] at center
  rw [bb] at z
  rcases alt with p|p <;> rw [p] at init center x z ⊢ <;> omega

#print axioms switch113Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Oriented113Q.lean

```lean
import Switch113Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem deflate113Q (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (vw : v < w) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (three : threeHeld96 s k w d e)
    (off : ¬active s w (opp e)) :
    (v:ℤ)-k + score94 s w d a e + bonus d + tick94 v a + tick94 w a + H s k d +
      2*(slack105O s k a + paid s k (opp d) + spare94 s w + (rearTotal94O s w : ℤ)) ≤ 0 := by
  have kw := (kv.trans vw).le
  have base := switch113Q h big kv vw run miss three off
  have cap := faceWidth94 s w h.shape
  have x := height_run kw (fun j l u => (three j l u).1)
  have z := height_run kw (fun j l u => (three j l u).2.1)
  have stepA := height_change s w a
  have stepE := height_change s w e
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern h.shape
  unfold score94
  unfold tick94 at base ⊢
  rw [ba] at base ⊢
  rcases alt with p|p <;> rw [p] at base cap ⊢ <;> omega

theorem cannot113Q (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (vw : v < w) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (three : threeHeld96 s k w d e)
    (off : ¬active s w (opp e)) (score : 0 ≤ score94 s w d a e) : False := by
  have gap := deflate113Q h big kv vw run miss three off
  have slack := slackPos105O h big
  have paidpos : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have spare := sparePos94 s w
  have lower := h_lo s k d
  have signs := (sign_pattern h.shape).2.2.2.2.2
  unfold tick94 at gap
  omega

/-- For either orientation, the first of the three survivors to pause
must be the central direction C. -/
theorem oriented113Q (tr : Transfer98S s k v r w t d a e i b) :
    ¬active s w d ∧ active s w (opp b) ∧ r < w ∧
      high s k - 4*(k:ℤ) + 2*loss94 s k w ≤ H s w (opp i) - H s v (opp i) := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have prior : priorFour93 s k := fun j l => g.prior j (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have score : 0 ≤ score94 s w d a e := by
    have := bank93 s t
    have := g.within w (kv.trans vw) tr.before
    omega
  apply tr.cases.resolve_right
  intro pause
  rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cannot113Q g.old big kv vw tr.old.held miss tr.three pause.1 score
  exact cannot113Q (flipFork96 g.old) big kv vw (flipRun96 tr.old.held) miss tr.three pause.1
    (by rwa [flipScore96])

#print axioms oriented113Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Base113.lean

```lean
import Limit112
import Oriented113Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i : D}

theorem lagGate113 (tr : Transfer98S s k v r w t d a e a e) (i : D) :
    score94 s k d a e ≤ lag107 s t i := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vt : v+1 < t := by have := tr.old.gap; have := tr.old.endLt; omega
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have upper := widthPin97 g.old
  have other := widthPin97 (swap96 g.old)
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap; omega)
  have dc := spanAdvance105O g kv vt tr.old.held miss (tr.three v kv.le vw).2.1
  have bank := bank93 s t
  refine le_trans ?_ (lagMono107 s i (show k ≤ t by omega))
  have shape := g.old.shape
  have eq : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  have way : lag107 s k i = lag107 s k d ∨ lag107 s k i = lag107 s k a ∨
      lag107 s k i = lag107 s k e := by
    unfold lag107 span
    rcases eq with h|h|h|h|h|h <;> rw [h] <;>
      simp only [(opp_facts d).2,(opp_facts a).2,(opp_facts e).2,add_comm,or_true,true_or]
  unfold score94 at upper other ⊢
  unfold lag107 at way ⊢
  omega

theorem payE113 (tr : Transfer98S s k v r w t d a e a e)
    (held : ∀ j, k < j → j < w → active s j a) :
    H s w e - H s k e ≤ high s t - 4*(t:ℤ) := by
  have g := tr.old.gate
  have wt := tr.before
  have kw : k < w := by have := tr.old.gap; have := tr.order; have := tr.old.start; omega
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have x := height_run (s:=s) (d:=a) (show k+1 ≤ w by omega) held
  have y := height_run (s:=s) (d:=d) kw.le (fun j l r => (tr.three j l r).1)
  have b := height_run (s:=s) (d:=opp e) kw.le (fun j l r => (tr.three j l r).2.2)
  have c := height_run (s:=s) (d:=opp d) kw.le (fun j l r => (tr.three j l r).2.1)
  have z := height_mono s a (show k ≤ k+1 by omega)
  have h := height_mono s (opp a) kw.le
  have span' := over_span (s:=s) wt.le 4 (fun j _ l => g.prior j l)
  rw [side_high s k g.old.shape] at big
  rw [side_high s w g.old.shape] at span'
  omega

#print axioms lagGate113
#print axioms payE113


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Unload114Q.lean

```lean
import Oriented113Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ}

/-- The first pause of C leaves the whole joint account on the
uninterrupted wing. -/
theorem unload114Q (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (vw : v < w) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (three : threeHeld96 s k w d e)
    (off : ¬active s w d) :
    (k:ℤ) + v - H s k (opp d) + 3 + bonus d + tick94 v a + 2*tick94 w a +
      2*(slack105O s k a + paid s k (opp d) + spare94 s w + (rearTotal94O s w : ℤ)) ≤
        2*((front s w {opp e}).card:ℤ) := by
  have init := retained113Q h big kv.le run miss
  have carry := rearMono94O s {d,opp e} vw.le
  change credit s v {d,opp e} - (rearTotal94O s v:ℤ) ≤
    credit s w {d,opp e} - (rearTotal94O s w:ℤ) at carry
  have f : front s w {opp e} = front s w {d,opp e} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
    intro i mi onI
    rcases mem_insert.mp mi with rfl|m
    · exact (off onI).elim
    exact m
  have ne : d ≠ opp e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  unfold credit mass at carry
  rw [←f,sum_pair ne,sum_pair ne] at carry
  have x := move113Q vw (fun j l h => (three j (by omega) h).1)
  have z := move113Q vw (fun j l h => (three j (by omega) h).2.2)
  have center := active_mass (three v kv.le vw).2.1
  have dist := height_run kv.le (fun j l h => (three j l (h.trans vw)).2.1)
  obtain ⟨ba,_,bg,_,bb,alt⟩ := sign_pattern h.shape
  unfold spare94 tick94 at init ⊢
  rw [ba] at init ⊢
  rw [bg] at center
  rw [bb] at z
  rcases alt with p|p <;> rw [p] at init center x z ⊢ <;> omega

/-- If the B side was the first to pause, then both E and the sum
of E with the gate heights A,G have to grow by a definite amount. -/
theorem swap114Q (tr : Transfer98S s k v r w t d a e e a) :
    (k:ℤ) + v + 1 + 2*bonus d + tick94 v e + tick94 w e +
      (span s k a - H s k (opp d)) +
      2*(slack105O s k e + paid s k (opp d) + spare94 s w + (rearTotal94O s w : ℤ)) ≤
    H s k a + H s k (opp d) + H s (w+1) e := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have kw := (kv.trans vw).le
  have prior : priorFour93 s k := fun j l => g.prior j (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have off := (oriented113Q tr).1
  have base := unload114Q (flipFork96 g.old) big kv vw (flipRun96 tr.old.held) miss tr.three off
  have side : sides (opp a) (opp d) e := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s w side
  have x := height_run kw (fun j l u => (tr.three j l u).2.2)
  have z := rate_from s (opp d) (show k ≤ w+1 by omega)
  obtain ⟨_,be,_,bd,_,alt⟩ := sign_pattern g.old.shape
  unfold span
  unfold tick94 at base ⊢
  rw [be] at base ⊢
  rw [bd] at cap
  rcases alt with p|p <;> rw [p] at base cap ⊢ <;> omega

#print axioms swap114Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## NoSwap114Q.lean

```lean
import Unload114Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t y : ℕ}

theorem severe114Q (tr : Transfer98S s k v r w t d a e e a) :
    (k:ℤ) + v + 1 + 2*bonus d ≤ H s k a + H s k (opp d) + H s (w+1) e := by
  have g := tr.old.gate
  have prior : priorFour93 s k := fun j l => g.prior j (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have slack := slackPos105O (flipFork96 g.old) big
  have paidpos : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have spare := sparePos94 s w
  have width := width96 prior a
  have fast := height_rate s k (opp d)
  have gap := swap114Q tr
  unfold tick94 at gap
  omega

theorem noSwap114Q (tr : Transfer98S s k v r w t d a e e a) (wy : w ≤ y)
    (price : H s k a + H s k (opp d) + 2*M s y e ≤ 2*(k:ℤ)) : False := by
  have low := severe114Q tr
  have up := height_mono s e (show w+1 ≤ y+1 by omega)
  have mass := bonus_upper s y e
  have step := height_change s y e
  have kv := tr.old.start
  obtain ⟨_,be,_,_,_,alt⟩ := sign_pattern tr.old.gate.old.shape
  omega

theorem stall114Q (tr : Transfer98S s k v r w t d a e e a) :
    (v:ℤ) - k + bonus d + 2*(credit s t univ - 3) ≤
      (w:ℤ)-k-1 + H s k a - H s w a := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have score := g.within w (kv.trans vw) tr.before
  have far := height_run (kv.trans vw).le (fun j l u => (tr.three j l u).2.1)
  have step := height_change s w e
  have low := severe114Q tr
  unfold score94 at score
  omega

theorem noRun114Q (tr : Transfer98S s k v r w t d a e e a)
    (run : ∀ j, k < j → j < w → active s j a) : False := by
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have cap := height_run (show k+1 ≤ w by omega) run
  have fee := stall114Q tr
  have bank := bank93 s t
  have alt := (sign_pattern tr.old.gate.old.shape).2.2.2.2.2
  have now := height_mono s a (show k ≤ k+1 by omega)
  omega

#print axioms noSwap114Q
#print axioms noRun114Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Escape112.lean

```lean
import Base113
import NoSwap114Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {i : D} {z : ℕ}

/-- In any gate preceding a first threshold, even intermittent
four-mover steps cannot keep both endpoints moving all the way. -/
theorem release113 (p : Threshold106 s z i) (g : Gate94 s k t d a e)
    (tz : t ≤ z) :
    ∃ j, k < j ∧ j ≤ z ∧ (¬active s j a ∨ ¬active s j (opp d)) := by
  by_contra! both
  obtain ⟨v,r,u,j,b⟩ := rebound97S g
  obtain ⟨w,tr⟩ := transfer98S b
  have gap := g.gap
  have wt := tr.before
  have ori : u=a ∧ j=e := b.orient.resolve_right (by
    rintro ⟨rfl,rfl⟩
    exact noRun114Q tr (fun l q m => (both l q (by omega)).1))
  obtain ⟨rfl,rfl⟩ := ori
  have eq := g.final.resolve_right (by
    intro alt
    have hit : opp d ∈ moves s t :=
      mem_filter.mpr ⟨mem_univ _,(both t (by omega) tz).2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide)
  have f : Hold110 s t z d u j :=
    ⟨g.prior,tz,g.old.shape,eq,fun n l h => both n (by omega) h,p.clean⟩
  have sm : (moves s t).card = 3 := by
    rw [eq]
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have lo := lagGate113 tr i
  have clk := earlyClock107 p g tz
  obtain ⟨y,ty,_,_,cost,mark⟩ :=
    select110 g (fun n l h => both n l (h.trans tz)) (by omega) f p.triple
  have pay := limit112 p (y:=y) ⟨tr,ty,cost⟩ tz (oriented113Q tr).1
  have fee := firstThree101S g.prior (by omega)
  have cap := payE113 tr (fun n l h => (both n l (by omega)).1)
  omega

theorem escape112 (p : Threshold106 s z i) (g : Gate94 s k t d a e)
    (tz : t ≤ z) (flat : H s (t+1) e = H s k e) :
    ∃ j, t < j ∧ j ≤ z ∧ (¬active s j a ∨ ¬active s j (opp d)) := by
  obtain ⟨j,kj,jz,h⟩ := release113 p g tz
  refine ⟨j,?_,jz,h⟩
  by_contra! early
  obtain ⟨x,y⟩ := (fixedPair99S g flat).2 j kj early
  exact h.elim (fun n => n x) (fun n => n y)

#print axioms release113
#print axioms escape112


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Break113S.lean

```lean
import Keep112S
import Escape112
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z y w : ℕ}

theorem tail113S (p : Threshold106 s z i) (g : Gate94 s k t d a e)
    (flat : H s (t+1) e = H s k e)
    (f : Hold110 s t y d a e) (yz : y ≤ z) (small : (moves s y).card = 3) :
    2*(high s t - 4*(t:ℤ)) - 2 + (surplusH s z - surplusH s y) ≤ (z:ℤ)-y := by
  obtain ⟨v,r,j,l,b⟩ := rebound97S g
  obtain ⟨w,tr⟩ := transfer98S b
  obtain ⟨rfl,rfl,off,_⟩ := fixedTurn99S tr flat
  have tax : 1 ≤ toll110 s t d j := by
    have kt := g.gap
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have prev := flatOff99S s l (show k ≤ n by omega) (Nat.le_succ _) flat
    unfold toll110
    simpa using lastTax100S g.old.shape (g.prior n (by omega)) prev
  obtain ⟨u,tu,_,_,cost,mark⟩ :=
    select110 g (fixedPair99S g flat).2 (.inr tax) f small
  have pay := limit112 p (y:=u) ⟨tr,tu,cost⟩ (f.order.trans yz) off
  have cap := height_mono s l (show w ≤ t+1 by have := tr.before;omega)
  omega

/-- The first endpoint loss is preceded by a long interval of dense growth
and followed by a second fall in the rate-four excess. -/
theorem break113S (p : Threshold106 s z i) (g : Gate94 s k t d a e)
    (tz : t ≤ z) (flat : H s (t+1) e = H s k e) :
    ∃ y u, t ≤ y ∧ y < u ∧ u < z ∧
      moves s y = {a,opp e,opp d} ∧ (¬active s u a ∨ ¬active s u (opp d)) ∧
      (∀ j, y < j → j < u → 4 ≤ (moves s j).card) ∧
      min (extra s t a) (extra s t (opp d)) + 2*loss94 s y u ≤ 2*((u:ℤ)-y) ∧
      min (extra s t a) (extra s t (opp d)) + 2*loss94 s y u ≤
        2*(surplusH s u - surplusH s y + 1) ∧
      2*(high s t - 4*(t:ℤ)) - 3 + (surplusH s z - surplusH s u) ≤ (z:ℤ)-u := by
  classical
  obtain ⟨j,tj,jz,deny⟩ := escape112 p g tz flat
  have ex : ∃ j, t < j ∧ j ≤ z ∧ (¬active s j a ∨ ¬active s j (opp d)) := ⟨j,tj,jz,deny⟩
  let u := Nat.find ex
  obtain ⟨tu,uz,miss⟩ : t < u ∧ u ≤ z ∧ (¬active s u a ∨ ¬active s u (opp d)) := Nat.find_spec ex
  have start := (fixedPair99S g flat).1
  have pair (j : ℕ) (lo : t ≤ j) (hi : j < u) : active s j a ∧ active s j (opp d) := by
    rcases lo.eq_or_lt with h|h
    · subst j;exact (fixedPair99S g flat).2 _ (by have := g.gap; omega) le_rfl
    by_contra! bad
    exact Nat.find_min ex hi ⟨h,hi.le.trans uz,or_iff_not_imp_left.mpr (fun w => bad (by tauto))⟩
  have clear (k : ℕ) (ku : k < u) := p.clean k (ku.le.trans uz)
  have find : ∃ y, t ≤ y ∧ y < u ∧ moves s y = {a,opp e,opp d} ∧
      (∀ j, y < j → j < u → 4 ≤ (moves s j).card) ∧
      min (extra s t a) (extra s t (opp d)) + 2*loss94 s y u ≤ 2*((u:ℤ)-y) ∧
      min (extra s t a) (extra s t (opp d)) + 2*loss94 s y u ≤
        2*(surplusH s u - surplusH s y + 1) := by
    rcases miss with lost|lost
    · have side : sides a (opp e) d := by
        rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
      obtain ⟨y,ty,yu,eq,dense,b1,b2⟩ := endPrice111S side start g.prior tu clear pair lost
      exact ⟨y,ty,yu,eq,dense,by omega,by omega⟩
    have side : sides (opp d) (opp e) (opp a) := by
      rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have changed : moves s t = {opp d,opp e,opp (opp a)} := by
      rw [(opp_facts a).2,start]
      ext;simp;tauto
    obtain ⟨y,ty,yu,eq,dense,b1,b2⟩ := endPrice111S side changed g.prior tu clear
      (by rw [(opp_facts _).2]; exact fun j l r => (pair j l r).symm) lost
    rw [(opp_facts a).2] at eq
    exact ⟨y,ty,yu,by rw [eq];ext;simp;tauto,dense,by omega,by omega⟩
  obtain ⟨y,ty,yu,eq,dense,b1,b2⟩ := find
  have f : Hold110 s t y d a e := ⟨g.prior,ty,g.old.shape,start,
    fun j l r => pair j l (r.trans_lt yu),fun j r => clear _ (r.trans_lt yu)⟩
  have small : (moves s y).card = 3 := by
    rw [eq]
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have tail := tail113S p g flat f (yu.le.trans uz) small
  have after := over_span (s:=s) (show y+1 ≤ u by omega) 4 (fun j l r => dense j l r)
  have before := high_step s y
  have high := firstThree101S g.prior (show (moves s t).card < 4 by
    rw [start]
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
  have upper := over_span (s:=s) uz 3
    (fun j _ r => before_split s j (fun h l => p.clean h (by omega)))
  unfold surplusH at tail
  refine ⟨y,u,ty,yu,by omega,eq,miss,dense,b1,b2,?_⟩
  unfold surplusH
  omega

#print axioms break113S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Middle112S.lean

```lean
import Keep112S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- A centre miss while both endpoints continue requires additional
growth above rate four, measured back at the beginning of the triple. -/
theorem middle112S (h : sides a b c) (eq : moves s t = {a,b,opp c})
    (tn : t ≤ n) (live : ∀ j, t ≤ j → j ≤ n → active s j a ∧ active s j (opp c))
    (miss : ¬active s n b) :
    high s t - 4*(t:ℤ) + 2*(H s t a + H s t (opp c)) - H s t b - 2*t +
      H s n (opp b) + 2*loss94 s t n + 2*bonus a ≤ high s n - 4*(n:ℤ) + 3 := by
  let S : Finset D := {opp a,opp b,c}
  have ne : opp a ≠ opp b ∧ opp a ≠ c ∧ opp b ≠ c := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have bill := bankMiss102S (s:=s) (S:=S) tn (by
    intro d m hit
    have live' : d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,hit⟩
    rw [eq] at live'
    unfold S at m
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert m live' <;>
      fin_cases a <;> fin_cases d <;> decide)
  have align : front s n (univ \ S) ⊆ front s n {a} ∪ front s n {opp c} := by
    intro p m
    obtain ⟨past,d,md,go⟩ := mem_filter.mp m
    have keep := (mem_sdiff.mp md).2
    have dir : d=a ∨ d=b ∨ d=opp c ∨ d∈S := by
      unfold S
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases d <;> decide
    have on : active s n d := active_iff.mpr ⟨p,past,go⟩
    rcases dir with rfl|rfl|rfl|bad
    · exact mem_union_left _ (mem_filter.mpr ⟨past,_,mem_singleton_self _,go⟩)
    · exact (miss on).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨past,_,mem_singleton_self _,go⟩)
    exact (keep bad).elim
  have side : sides (opp c) b (opp a) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have num := (card_le_card align).trans (card_union_le _ _)
  have capA := faceWidth94 s n h
  have capG := faceWidth94 s n side
  have ma := bonus_upper s t (opp a)
  have mb := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have b0 := bonus_upper s n b
  have a0 := active_mass (live n tn le_rfl).1
  have g0 := active_mass (live n tn le_rfl).2
  have c1 := height_change s n c
  have d1 := height_change s n (opp a)
  have a1 := height_run (s:=s) (d:=a) tn (fun j l r => (live j l r.le).1)
  have g1 := height_run (s:=s) (d:=opp c) tn (fun j l r => (live j l r.le).2)
  have sm (n) : mass s n S = M s n (opp a) + (M s n (opp b) + M s n c) := by
    simp [mass,S,ne]
  rw [side_mass s n h,sm,sm] at bill
  obtain ⟨bb,bc,bd,be,bg,sign⟩ := sign_pattern h
  rw [side_high s t h,side_high s n h]
  unfold active at miss
  rw [bg] at g0 capG
  rcases sign with z|z <;> rw [z] at a0 g0 capA capG ⊢ <;> omega

#print axioms middle112S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Arc102.lean

```lean
import Outside95

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {p : V}

theorem excluded102 {S : Finset D} (act : active s n d)
    (m : p ∈ front s n S) (outside : p ∉ front s n {d}) :
    value d p + 1 ≤ M s (n+1) d := by
  obtain ⟨x,i,_,z⟩ := mem_filter.mp m
  have fresh := fresh_bit x (fun y => (lt_irrefl _) (z p y))
  have hi : height d p ≤ H s n d := by
    by_contra! bad
    apply outside
    refine mem_filter.mpr ⟨x,_,mem_singleton_self _,?_⟩
    intro q mq
    exact lt_of_le_of_lt (peak_lb _ mq) bad
  have sg : sgn d = 2*bonus d - 1 := by fin_cases d <;> decide
  have price := active_mass act
  have step := next_mass act
  unfold height at hi
  rw [sg,fresh] at hi
  rcases (show bonus d=0 ∨ bonus d=1 by fin_cases d <;> decide) with h|h <;>
    rw [h] at hi price step <;> omega

/-- Count the first adjacent pair, excluding all sites on the second pair.
The common corner cannot use the last position of the projection. -/
theorem interior102 (h : sides a b c) (quiet : ¬active s n c)
    (onG : active s n (opp c)) :
    ((front s n {a,b} \ front s n {opp a,opp c}).card : ℤ) + edgeTax93 s n c ≤
      M s n c + M s (n+1) (opp c) := by
  have card : (front s n {a,b} \ front s n {opp a,opp c}).card ≤
      (Icc (1-M s (n+1) (opp c)) (arcLimit93 s n c)).card := by
    refine card_le_card_of_injOn (value c) ?_
      (fun _ x _ y ex => proj_unique h (mem_sdiff.mp x).1 (mem_sdiff.mp y).1 ex)
    intro p mp
    obtain ⟨x,y⟩ := mem_sdiff.mp mp
    have no : p ∉ front s n {opp c} := by
      intro z
      obtain ⟨v,d,t,g⟩ := mem_filter.mp z
      exact y (mem_filter.mpr ⟨v,d,mem_insert_of_mem t,g⟩)
    have g := excluded102 onG x no
    rw [flip] at g
    exact mem_Icc.mpr ⟨by omega,capPoint93 quiet _ x⟩
  have live : ∃ p, p ∈ front s n {opp c} := by
    obtain ⟨p,m,w⟩ := active_iff.mp onG
    exact ⟨p,mem_filter.mpr ⟨m,_,mem_singleton_self _,w⟩⟩
  obtain ⟨p,x⟩ := live
  have f := capPoint93 quiet p x
  have g : value (opp c) p ≤ M s (n+1) (opp c) := peak_lb _ (mem_filter.mp x).1
  rw [flip] at g
  rw [Int.card_Icc] at card
  unfold edgeTax93
  omega

theorem consecutive102 (h : sides a b c)
    (aa : active s n a) (ab : active s n b) (ag : active s n (opp c)) (ad : active s n (opp a))
    (ce : ¬active s n c) (ee : ¬active s n (opp b)) :
    span s n a + 2*(edgeTax93 s n c + edgeTax93 s n (opp b) +
      (credit s n univ - 3) + spare94 s n) ≤ 2*(n:ℤ) := by
  have side : sides (opp a) (opp c) (opp b) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have x := interior102 h ce ag
  have y := taxedPair95 side ee ad
  rw [(opp_facts b).2] at y
  let X := front s n {a,b}
  let Y := front s n {opp a,opp c}
  have inc : front s n univ ⊆ (X \ Y) ∪ Y := by
    intro p hit
    by_cases z : p ∈ Y
    · exact mem_union_right _ z
    refine mem_union_left _ (mem_sdiff.mpr ⟨?_,z⟩)
    obtain ⟨m,i,_,top⟩ := mem_filter.mp hit
    have e : i=a ∨ i=b ∨ i=opp a ∨ i=opp c ∨ i=c ∨ i=opp b := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
    have onI := active_iff.mpr ⟨p,m,top⟩
    rcases e with rfl|rfl|eq|eq|eq|eq
    · exact mem_filter.mpr ⟨m,_,mem_insert_self _ _,top⟩
    · exact mem_filter.mpr ⟨m,_,mem_insert_of_mem (mem_singleton_self _),top⟩
    · exact (z (mem_filter.mpr ⟨m,i,by simp [eq],top⟩)).elim
    · exact (z (mem_filter.mpr ⟨m,i,by simp [eq],top⟩)).elim
    · exact (ce (eq ▸ onI)).elim
    exact (ee (eq ▸ onI)).elim
  have count := (card_le_card inc).trans (card_union_le _ _)
  unfold X Y at count
  have f := active_mass aa
  have g := active_mass ab
  have l := active_mass ag
  have j := active_mass ad
  have a₁ := next_mass ab
  have a₂ := next_mass ag
  obtain ⟨bb,_,bd,_,bg,alt⟩ := sign_pattern h
  unfold span credit spare94
  rw [side_mass s n h]
  rw [bb] at g a₁
  rw [bd] at j
  rw [bg] at l a₂
  rcases alt with q|q <;> rw [q] at f g j l a₁ a₂ <;> omega

#print axioms consecutive102


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Center112O.lean

```lean
import Guard111O
import Pressure105O
import Pin97
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v y : ℕ}

/-- Orientation follows the first wing which stops. No assumptions
are made about any later transfer, restart, or triple. -/
structure Center112O (s : Strategy) (k v y : ℕ) (d a e : D) : Prop where
  prior : priorFour93 s k
  pos : 1 ≤ k
  old : Fork94 s k d a e
  kv : k < v
  run : held94 s k v d a e
  miss : ¬active s v (opp a)
  now : active s v d
  center : active s v (opp d)
  wing : active s v (opp e)
  vy : v < y
  price : H s (v+1) a + H s (v+1) (opp d) + 2*M s y e +
    2*(credit s y univ - 3) ≤ 2*(v:ℤ) + 1

noncomputable def delta112O (s : Strategy) (k v : ℕ) (a : D) : ℤ :=
  H s (v+1) a + k - v

theorem centerBase112O (f : Center112O s k v y d a e) :
    delta112O s k v a + H s k (opp d) + 2*M s y e +
        2*(credit s y univ - 3) ≤ 2*(k:ℤ) ∧
    H s k d + H s k (opp d) + 2 ≤ delta112O s k v a + H s k (opp a) := by
  have big := fourHigh93 f.prior f.pos
  have bill := f.price
  have shift := height_run (s:=s) (d:=opp d) (show k ≤ v+1 by have := f.kv; omega) (by
    intro i lo hi
    by_cases last : i=v
    · exact last.symm ▸ f.center
    exact (f.run _ lo (by omega)).2.1)
  have bound := wingToll95 f.old big f.kv f.run f.center f.miss
  have near := height_mono s e (show v+1 ≤ y by exact f.vy)
  have cap := bonus_upper s y e
  have be := (sign_pattern f.old.shape).2.1
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have bank := bank93 s k
  have later := bank93 s y
  have spare := sparePos94 s v
  unfold delta112O
  unfold score94 span at bound
  omega

theorem pressure112O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (center : active s v (opp d)) (wing : active s v (opp e)) :
    2*(k:ℤ) + 4 + 2*slack105O s k a + 2*tick94 v a + 2*spare94 s v +
        2*((rearTotal94O s v : ℤ)+paid s k (opp d)+paid s k (opp e)) - H s k (opp d) - H s k (opp e) ≤
        2*((front s v {d}).card:ℤ) ∧
    2*(k:ℤ) + 1 + 2*bonus d + 2*slack105O s k a + 2*tick94 v a + 2*spare94 s v +
        2*((rearTotal94O s v : ℤ)+paid s k (opp d)) - delta112O s k v a - 2*H s k (opp d) + H s k (opp e) ≤ 2*((front s v {d}).card:ℤ) := by
  have x := retainPair105O h big kv.le run miss
  have y := retainSingle105O h big kv.le run miss
  have g := active_mass center
  have b := active_mass wing
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s v side
  have rg := height_run (s:=s) (d:=opp d) kv.le (fun i l h => (run i l h).2.1)
  have rb := height_run (s:=s) (d:=opp e) kv.le (fun i l h => (run i l h).2.2.2)
  have step := height_change s v (opp d)
  unfold delta112O
  obtain ⟨_,_,ng,_,nb,alt⟩ := sign_pattern h.shape
  rw [ng] at g
  rw [nb] at b cap
  rcases alt with z|z <;> rw [z] at g b cap ⊢ <;> omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Brace112O.lean

```lean
import Center112O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v y : ℕ}

theorem run112O (f : Center112O s k v y d a e) :
    (lastIdle s k d = 0 ∨ ¬active s (lastIdle s k d-1) d) ∧
    ∀ j, lastIdle s k d ≤ j → j ≤ v → active s j d := by
  have born : lastIdle s k d = 0 ∨ ¬active s (lastIdle s k d-1) d := by
    rcases eq_zero_or_pos (lastIdle s k d) with z|z
    · exact .inl z
    right
    classical
    unfold lastIdle at z ⊢
    split
    next h => rw [if_pos h] at z; omega
    next h =>
      push Not at h
      obtain ⟨i,ik,off⟩ := h
      change ¬active s (pause s k d) d
      rcases pause_cases s k d with eq|p
      · have w : i ≤ pause s k d :=
          le_max' _ i (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr ik,off⟩))
        rw [show pause s k d = i by omega]
        exact off
      exact p.2
  have u := idle_bounds s k d
  have act : ∀ j, lastIdle s k d ≤ j → j ≤ v → active s j d := by
    intro j lo hi
    rcases lt_or_ge j k with l|l
    · exact u.2.2 j lo l
    rcases hi.eq_or_lt with eq|lt
    · exact eq.symm ▸ f.now
    exact (f.run j l lt).1
  exact ⟨born,act⟩

set_option maxHeartbeats 800000 in
theorem brace112O (f : Center112O s k v y d a e)
    (long : ¬Short97O s v y d a e) :
    let Q := max 1 (M s (lastIdle s k d) e)
    delta112O s k v a + 2*paid s k (opp e) + 2*Q ≤ H s k (opp e) ∧
    H s k (opp e) + 2*bonus d + 2*(Q-1) ≤ H s k (opp d) ∧
    H s k (opp d) + 2*Q ≤ H s k (opp a) := by
  have old := f.old
  have big := fourHigh93 f.prior f.pos
  have p := (centerBase112O f).1
  have slack := slackPos105O old big
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have spare := sparePos94 s v
  have bank := bank93 s k
  have gp : 0 ≤ paid s k (opp d) := nonneg _ _ _
  obtain ⟨born,run⟩ := run112O f
  have upper := (leader110O old.shape (idle_bounds s k d).1 f.kv.le f.vy.le
    born old.leftOff run).resolve_right long
  obtain ⟨x,z⟩ := pressure112O old big f.kv f.run f.miss f.center f.wing
  have wing := wingLoad96 old big f.kv f.run f.miss
  have pp := move_parity old.single
  have qp := move_parity old.outerL
  have rp := move_parity old.outerR
  unfold span at wing
  dsimp
  unfold delta112O at p z ⊢
  exact ⟨by omega, by omega, by omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Finish112O.lean

```lean
import Brace112O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v y : ℕ}

theorem rigidity112O (f : Center112O s k v y d a e)
    (long : ¬Short97O s v y d a e) :
    bonus d = 0 ∧ H s k (opp d) + 2 = (k:ℤ) ∧
      H s (lastIdle s k d) e = 2 ∧ M s (lastIdle s k d) e = 1 := by
  obtain ⟨x,z,p⟩ := brace112O f long
  have rk := (idle_bounds s k d).1
  have near := (centerBase112O f).2
  have cap := height_rate s k (opp a)
  have h0 := h_lo s (lastIdle s k d) d
  have rush := uninterrupted le_rfl rk
  have width := width96 (s:=s) (n:=lastIdle s k d)
    (fun j l => f.prior j (l.trans_le rk)) e
  have ec := bonus_upper s (lastIdle s k d) e
  have be := (sign_pattern f.old.shape).2.1
  have bb := (sign_pattern f.old.shape).2.2.2.2.1
  have bd : 0 ≤ bonus d := by fin_cases d <;> decide
  unfold span at width
  have order : lastIdle s k (opp e) ≤ lastIdle s k d := by
    by_contra! later
    have hb := height_mono s (opp e) later.le
    have bc := bonus_upper s (lastIdle s k (opp e)) (opp e)
    rw [(idle_bounds s k (opp e)).2.1] at bc
    omega
  have recovery := uninterrupted order rk
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- The price need only be measured at the wing pause, so it
includes every preceding missed turn of its opposite direction. -/
theorem finish112O (f : Center112O s k v y d a e) :
    Short97O s v y d a e := by
  by_contra long
  obtain ⟨bd,gk,he,me⟩ := rigidity112O f long
  obtain ⟨born,run⟩ := run112O f
  have upper := (leader111O f.old.shape (idle_bounds s k d).1 f.kv.le f.vy.le
    bd he me born f.old.leftOff run).resolve_right long
  have p := (centerBase112O f).1
  have big := fourHigh93 f.prior f.pos
  have wing := wingLoad96 f.old big f.kv f.run f.miss
  have tick : 0 ≤ tick94 v a := by unfold tick94; omega
  have dr := height_rate s k (opp a)
  have spare := sparePos94 s v
  have bank := bank93 s k
  unfold span at wing
  unfold delta112O at p
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rebound112O.lean

```lean
import Finish112O
import Rebound97S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w y : ℕ} {i j : D}

/-- This cost test is independent of the orientation of the transfer. -/
theorem rebound112O (b : Rebound97S s k v w t d a e i j) (vy : v < y)
    (price : H s (v+1) i + H s (v+1) (opp d) + 2*M s y j +
       2*(credit s y univ - 3) ≤ 2*(v:ℤ) + 1) :
    Short97O s v y d i j := by
  have g := b.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have h : Fork94 s k d i j ∧ held94 s k v d i j := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨g.old,b.held⟩
    exact ⟨swap96 g.old,reflect96 b.held⟩
  have vac := b.gap
  obtain ⟨n,c,o⟩ := b.others v b.start.le (by omega)
  exact finish112O ⟨prior,g.pos,h.1,b.start,h.2,b.quiet v le_rfl (by omega),n,c,o,vy,price⟩

theorem freshEnd112O (b : Rebound97S s k v w t d a e i j) (vy : v < y)
    (long : ¬Short97O s v y d i j) :
    2*(v:ℤ) + 2 ≤ H s (v+1) i + H s (v+1) (opp d) + 2*M s y j +
       2*(credit s y univ - 3) := by
  by_contra! tooSmall
  exact long (rebound112O b vy (by omega))

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Either113O.lean

```lean
import Rebound112O
import Price112
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w btr y u : ℕ} {b c : D}

theorem either113O (rb : Rebound97S s k v u t d b c a e) :
    Fork94 s k d a e := by
  rcases rb.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact rb.gate.old
  exact swap96 rb.gate.old

theorem apart113O (tr : Transfer98S s k v r w t d b c a e)
    (vn : v ≤ n) (nw : n < w) (flat : M s (n+1) e ≤ M s k e) :
    ∀ p ∈ front s (n+1) {opp a}, ¬past (burn s (n+1)) (opp (opp d)) p := by
  intro p hit together
  rw [(opp_facts d).2] at together
  obtain ⟨q,mq,x⟩ := peak_witness (height d) s (n+1)
  obtain ⟨u,mu,b⟩ := peak_witness (height (opp a)) s (n+1)
  change height d q = H s (n+1) d at x
  change height (opp a) u = H s (n+1) (opp a) at b
  have p₁ := together q mq
  have p₂ := (past_active p hit).2 u mu
  have h := either113O tr.old
  have kv := tr.old.start
  have d₁ := height_run (s:=s) (d:=d) (show k ≤ n+1 by omega)
    (fun i l h => (tr.three i l (by omega)).1)
  have early := h.outerL
  have cont := height_mono s (opp a) (show k+1 ≤ n+1 by omega)
  have side : sides e (opp a) d := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have upper := angular103S s k side
  have price : 2*M s k e - bonus e ≤ H s k e := short_step s k e
  have cap := bonus_upper s (n+1) e
  have bound := height_change s (n+1) e
  have pe : height e p ≤ H s (n+1+1) e := peak_lb _ (past_active p hit).1
  have adj := adj95O side p
  have bit := bitdiff d p
  have he : bonus d ≤ 1 := by fin_cases d <;> decide
  rw [x] at p₁
  unfold height at p₁
  unfold active at early
  omega

theorem wing113O (tr : Transfer98S s u v r w t d b c a e)
    (wy : w ≤ y) (long : ¬Short97O s w y (opp a) (opp d) e) :
    ((front s w {opp a}).card:ℤ) + credit s v univ + M s u e ≤
      2 + credit s y univ + M s y e := by
  classical
  have b := tr.old
  have g := either113O b
  have uv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have miss := b.quiet v le_rfl (by have := b.gap; omega)
  let P := (range w).filter (fun k => ¬active s k (opp a))
  have mv : v ∈ P := mem_filter.mpr ⟨mem_range.mpr vw,miss⟩
  let n := P.max' ⟨v,mv⟩
  have vn : v ≤ n := le_max' _ v mv
  obtain ⟨small,quiet⟩ := mem_filter.mp (show n ∈ P from max'_mem _ _)
  have nw := mem_range.mp small
  have run (k : ℕ) (l : n < k) (r : k ≤ w) : active s k (opp a) := by
    rcases r.eq_or_lt with z|z
    · exact z.symm ▸ tr.onWing
    by_contra no
    have hit : k ∈ P := mem_filter.mpr ⟨mem_range.mpr z,no⟩
    exact (not_le_of_gt l) (le_max' _ k hit)
  have side : sides (opp a) (opp d) e := by
    rcases g.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have bound := (datum104O side (show n+1 ≤ w by omega) wy run).resolve_right long
  have mono : credit s v univ ≤ credit s n univ := credit_mono s _ vn
  have born := birth99O side (mem_univ _) quiet
  have rise : firstGain95O (n+1) (opp a) = 0 ∨ firstGain95O (n+1) (opp a) = 1 := by
    unfold firstGain95O
    split <;> simp
  have old : M s u e ≤ M s (n+1) e := peak_mono _ _ (by omega)
  by_cases fixed : M s (n+1) e ≤ M s u e
  · rcases rise with x|x
    · omega
    have off := phase112 (show u ≤ n by omega) fixed g.shape x
    have apart := apart113O tr vn nw fixed
    have single := single112 side (mem_univ _) quiet off apart
    omega
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Both113O.lean

```lean
import Either113O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w y : ℕ} {b c : D}

/-- The same price at the first wing pause controls both deadlines.
The identity of the eventual three movers plays no role here. -/
theorem both113O (tr : Transfer98S s k v r w t d b c a e)
    (off : ¬active s w d) (wy : w ≤ y)
    (price : H s (v+1) a + H s (v+1) (opp d) + 2*M s y e +
       2*(credit s y univ - 3) ≤ 2*(v:ℤ) + 1) :
    Short97O s v y d a e ∧ Short97O s w y (opp a) (opp d) e := by
  have rb := tr.old
  have kv := rb.start
  have vw : v < w := by have := rb.gap; have := tr.order; omega
  refine ⟨rebound112O rb (by omega) price,?_⟩
  by_contra deny
  have g := rb.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have h := either113O rb
  have upper := wing113O tr wy deny
  have lower := widthCargo99S h (kv.trans vw) (fourHigh93 prior g.pos) tr.three off tr.onWing
  have low := rim111Q h prior
  have lag := rate_from s a (show v+1 ≤ w+1 by omega)
  have pos := positiveLoss96 s k w
  have base := bank93 s v
  have growth := height_run (s:=s) (d:=opp d) (show k ≤ v+1 by omega)
    (fun j l r => (tr.three j l (by omega)).2.1)
  unfold span tick94 at lower
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Debit114O.lean

```lean
import Reserve107
import Both113O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {i : D} {z w : ℕ}

/-- A short lateral reach on d limits the time left, up to growth of e. -/
noncomputable def budget114O (s : Strategy) (k v : ℕ) (d a e : D) : ℤ :=
  score94 s k d a e + H s k a + v - k - H s (v+1) a

theorem shortC114O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) (now : active s v d)
    (short : Short97O s v z d a e) :
    (z:ℤ) - v + budget114O s k v d a e + 1 + lag107 s k a +
      2*(credit s k univ - 3 + spare94 s v) ≤
      lag107 s k d + (H s (z+1) e - H s k e) := by
  have bill := wingLoad96 h big kv run miss
  have f := height_run (s:=s) (d:=d) kv.le (fun j l r => (run j l r).1)
  have x := h.leftOff
  have y := rate_from s a (show k+1 ≤ v+1 by omega)
  have sg : sgn d = 2*bonus d - 1 := by fin_cases d <;> decide
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern h.shape
  unfold active at now x
  unfold Short97O at short
  unfold tick94 span at bill
  rw [sg] at short
  rw [ba] at bill
  unfold budget114O score94 lag107 span
  rcases alt with l|l <;> rw [l] at bill short ⊢ <;> omega

theorem shortD114O (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kw : k < w) (vw : v ≤ w) (three : threeHeld96 s k w d e) (off : ¬active s w d)
    (back : active s w (opp a)) (short : Short97O s w z (opp a) (opp d) e) :
    (z:ℤ) - w + budget114O s k v d a e + 1 + 2*loss94 s k w + tick94 w a ≤
    (w:ℤ) - k + H s k (opp a) - H s w (opp a) + (H s (z+1) e - H s k e) := by
  have cargo := widthCargo99S h kw big three off back
  have lag := rate_from s a (show v+1 ≤ w+1 by omega)
  have cap := rate_from s (opp d) (show k ≤ w+1 by omega)
  have x := h.leftOff
  have sg : sgn (opp a) = 2*bonus (opp a) - 1 := by fin_cases a <;> decide
  obtain ⟨ba,_,_,bg,_,alt⟩ := sign_pattern h.shape
  unfold active at x back
  unfold Short97O at short
  rw [sg,bg] at short
  unfold tick94 span at cargo
  unfold budget114O score94 tick94
  rw [ba] at cargo ⊢
  rcases alt with l|l <;> rw [l] at cargo short ⊢ <;> omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Limit116O.lean

```lean
import Debit114O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {y z w : ℕ} {i : D}

theorem limit116O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d c b a e)
    (wy : w ≤ y) (price : H s (v+1) a + H s (v+1) (opp d) + 2*M s y e +
        2*(credit s y univ - 3) ≤ 2*(v:ℤ) + 1)
    (tz : t ≤ z) (off : ¬active s w d) :
    2*(high s t - 4*(t:ℤ)) + ((t:ℤ)-w) + budget114O s k v d a e +
      (surplusH s z - surplusH s t) - ((z:ℤ)-y) ≤
        (H s (y+1) e - H s k e) + (H s w e - H s v e) := by
  obtain ⟨shortC,shortD⟩ := both113O tr off wy price
  have b := tr.old
  have g := b.gate
  have old := either113O b
  have hold : held94 s k v d a e := by
    rcases b.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact b.held
    exact reflect96 b.held
  have kv := b.start
  have vw : v < w := by have := b.gap; have := tr.order; omega
  have wt := tr.before
  have kt := kv.trans (vw.trans wt)
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have miss := b.quiet _ le_rfl (by have := b.gap; omega)
  have now := (tr.three v kv.le vw).1
  have c := shortC114O old big kv hold miss now shortC
  have l := shortD114O old big (kv.trans vw) vw.le tr.three off tr.onWing shortD
  have spare := sparePos94 s v
  have bank := bank93 s k
  have loss := positiveLoss96 s k w
  have tick : 0 ≤ tick94 w a := by unfold tick94; omega
  have clk := clock107 p tz
  have mono := height_mono s e vw.le
  have way : lag107 s t i = lag107 s t d ∨ lag107 s t i = lag107 s t a ∨
      lag107 s t i = lag107 s t e := by
    have side := old.shape
    have eq : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
    unfold lag107 span
    rcases eq with h|h|h|h|h|h <;> rw [h] <;>
      simp only [(opp_facts d).2,(opp_facts a).2,(opp_facts e).2,add_comm,or_true,true_or]
  rcases way with cc|aa|ee
  · have w₁ := lagMono107 s d kt.le
    have x := height_rate s k a
    have y := height_rate s k (opp a)
    unfold lag107 span at c
    unfold lag107 span at w₁ cc clk
    omega
  · have x := height_rate s t a
    have y := height_rate s k (opp a)
    have rr := rate_from s (opp a) wt.le
    unfold lag107 span at aa clk
    omega
  have x := height_rate s v e
  have cost := rate_from s e wt.le
  have dv := height_run (s:=s) (d:=opp a) kv.le (fun j l r => (hold j l r).2.2.1)
  have y := height_rate s t (opp e)
  have rr := height_mono s (opp a) vw.le
  unfold lag107 span at ee clk
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cost114O.lean

```lean
import Debit114O
import Select110
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y : ℕ} {b c : D}

def cost114O (s : Strategy) (v y : ℕ) (d a e : D) : Prop :=
  H s (v+1) a + H s (v+1) (opp d) + 2*M s y e +
    2*(credit s y univ - 3) ≤ 2*(v:ℤ) + 1

theorem holdPrice114O (rb : Rebound97S s k v w t d b c a e)
    (f : Hold110 s t z d a e)
    (pair : ∀ j, v < j → j < t → active s j a ∧ active s j (opp d))
    (ty : t ≤ y) (yz : y ≤ z) (three : (moves s y).card = 3) :
    (1 ≤ toll110 s y d a → cost114O s v y d a e) ∧
    H s y e - H s k e ≤ budget114O s k v d a e + 1 := by
  have kv := rb.start
  have vw := rb.gap
  have wt := rb.endLt
  have all (j : ℕ) (vj : v+1 ≤ j) (jy : j < y) : active s j a ∧ active s j (opp d) := by
    rcases lt_or_ge j t with l|l
    · exact pair j vj l
    exact f.pair j l (by omega)
  have cap := massEnd100S f.hint (stable110 f ty yz three)
  have x := height_run (s:=s) (d:=a) (show v+1 ≤ y by omega)
    (fun i l r => (all i l r).1)
  have y₁ := height_run (s:=s) (d:=opp d) (show v+1 ≤ y by omega)
    (fun i l r => (all i l r).2)
  have g := height_run (s:=s) (d:=opp d) (show k ≤ v+1 by omega)
    (fun j l r => (rb.others j l (by omega)).2.1)
  have z₁ := tax93 s y d
  have z₂ := tax93 s y (opp a)
  have top := bonus_upper s y e
  have bg := (sign_pattern f.hint).2.1
  have m := bank93 s y
  have n := sparePos94 s y
  unfold budget114O cost114O score94 toll110
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tariff115O.lean

```lean
import Cost114O
import Threshold106
import Reserve107
import Height101S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {z : ℕ} {i : D}

theorem scoreLag115O (s : Strategy) (t : ℕ) (h : sides d a e) (i : D) :
    score94 s t d a e ≤ lag107 s t i + 1 := by
  have x := angular103S s t h
  have y := angular103S s t (show sides (opp a) e (opp d) by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide)
  have z := angular103S s t (show sides (opp e) a (opp d) by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide)
  obtain ⟨_,be,bg,_⟩ := sign_pattern h
  have eq : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  unfold score94 lag107 span
  rcases eq with h|h|h|h|h|h <;> rw [h] <;>
    (try simp only [(opp_facts d).2,(opp_facts a).2,(opp_facts e).2]) <;> omega

theorem holdRise115O (f : Hold110 s t z d a e) (endThree : (moves s z).card = 3) :
    H s z e - H s t e ≤ score94 s t d a e + 1 := by
  have cap := massEnd100S f.hint (stable110 f f.order le_rfl endThree)
  have x := height_run (s:=s) (d:=a) f.order (fun i l r => (f.pair i l r.le).1)
  have y := height_run (s:=s) (d:=opp d) f.order (fun i l r => (f.pair i l r.le).2)
  have q := tax93 s z d
  have r := tax93 s z (opp a)
  have top := bonus_upper s z e
  have bg := (sign_pattern f.hint).2.1
  have m := bank93 s z
  have n := sparePos94 s z
  unfold score94
  omega

/-- Even if all tolls vanish at the first triple, the endpoint
cannot be reached before a later positive toll. -/
theorem tariff115O (p : Threshold106 s z i) (f : Hold110 s t z d a e) :
    ∃ j, t < j ∧ j ≤ z ∧ (moves s j).card = 3 ∧ 1 ≤ toll110 s j d a := by
  by_contra! none
  have last (j : ℕ) (tj : t < j) (jz : j ≤ z) (sm : (moves s j).card = 3) :
      toll110 s j d a < 1 := none j tj jz sm
  have dur := stretch110 f last z f.order le_rfl
  have rise := holdRise115O f p.triple
  have small : (moves s t).card = 3 := by
    rw [f.start]
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have time := clock107 p f.order
  have big := firstThree101S f.early (by omega)
  have bound := scoreLag115O s t f.hint i
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cost116O.lean

```lean
import Debit114O
import Cost114O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y : ℕ} {b c : D}

def still116O (s : Strategy) (v t : ℕ) (d a : D) : Prop :=
  H s (v+1) a + H s (v+1) (opp d) + 2*((t:ℤ)-v-1) ≤
      H s t a + H s t (opp d) + 1

theorem holdPrice116O (rb : Rebound97S s k v w t d b c a e)
    (f : Hold110 s t z d a e)
    (pair : still116O s v t d a)
    (ty : t ≤ y) (yz : y ≤ z) (three : (moves s y).card = 3) :
    (1 ≤ toll110 s y d a → cost114O s v y d a e) ∧
    H s y e - H s k e ≤ budget114O s k v d a e + 2 := by
  have kv := rb.start
  have vw := rb.gap
  have wt := rb.endLt
  unfold still116O at pair
  have cap := massEnd100S f.hint (stable110 f ty yz three)
  have x := height_run (s:=s) (d:=a) ty
    (fun i l r => (f.pair i l (r.le.trans yz)).1)
  have y₁ := height_run (s:=s) (d:=opp d) ty
    (fun i l r => (f.pair i l (r.le.trans yz)).2)
  have g := height_run (s:=s) (d:=opp d) (show k ≤ v+1 by omega)
    (fun j l r => (rb.others j l (by omega)).2.1)
  have z₁ := tax93 s y d
  have z₂ := tax93 s y (opp a)
  have top := bonus_upper s y e
  have bg := (sign_pattern f.hint).2.1
  have m := bank93 s y
  have n := sparePos94 s y
  unfold budget114O cost114O score94 toll110
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pick116O.lean

```lean
import Tariff115O
import Cost116O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ}

/-- A later three-mover date where the arc estimate is sharp enough.
A stretch of unfavourable parities forces movement of the opposing side. -/
theorem select116O {i : D} (p : Threshold106 s z i) (rb : Rebound97S s k v w t d b c a e)
    (f : Hold110 s t z d a e)
    (pair : still116O s v t d a)
     :
    ∃ y, t ≤ y ∧ y ≤ z ∧ (moves s y).card = 3 ∧ cost114O s v y d a e ∧
      (z:ℤ)-y + (H s (y+1) e - H s k e) ≤
      surplusH s z - surplusH s t + budget114O s k v d a e + 4 := by
  classical
  have tz := f.order
  have endThree := p.triple
  obtain ⟨j,tj,jz,sm,tax⟩ := tariff115O p f
  let P := (range (z+1)).filter fun i => t ≤ i ∧ (moves s i).card=3 ∧ 1 ≤ toll110 s i d a
  have hit : j ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),tj.le,sm,tax⟩
  let y := P.max' ⟨j,hit⟩
  have inside : y ∈ P := max'_mem _ _
  obtain ⟨bounded,ty,three,pay⟩ := mem_filter.mp inside
  have yz : y ≤ z := Nat.lt_succ_iff.mp (mem_range.mp bounded)
  have last (i : ℕ) (yi : y < i) (iz : i ≤ z) (small : (moves s i).card = 3) :
      toll110 s i d a < 1 := by
    by_contra! bad
    have x : i ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,small,bad⟩
    exact (not_le_of_gt yi) (le_max' _ _ x)
  have bound := stretch110 f last z yz le_rfl
  have paid := (holdPrice116O rb f pair ty yz three).1 pay
  refine ⟨y,ty,yz,three,paid,?_⟩
  have endPay := (holdPrice116O rb f pair tz le_rfl endThree).2
  have off : ¬active s y e := by
    intro act
    have bad : e ∈ moves s y := mem_filter.mpr ⟨mem_univ _,act⟩
    rw [stable110 f ty yz three] at bad
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert bad <;> decide
  have x := chargeE110 f ty yz
  have lower := height_mono s e ty
  unfold active at off
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Miss116O.lean

```lean
import Limit116O
import Pick116O
import Oriented113Q
import Duration99S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i : D}

theorem tally116O (tr : Transfer98S s k v r w t d b c a e)
    (pair : still116O s v t d a) :
    H s w e - H s v e ≤ high s t - 4*(t:ℤ) := by
  have rb := tr.old
  have kv := rb.start
  have vw : v < w := by have := rb.gap; have := tr.order; omega
  have wt := tr.before
  have g := rb.gate
  have hint := (either113O rb).shape
  have early := fourHigh93 (s:=s) (n:=v) (fun j l => g.prior j (by omega)) (by omega)
  have init := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have inc := over_span (s:=s) wt.le 4 (fun j _ h => g.prior _ h)
  have r1 := height_run (s:=s) (d:=d) vw.le
    (fun j l h => (tr.three _ (kv.le.trans l) h).1)
  have r2 := height_run (s:=s) (d:=opp d) vw.le
    (fun j l h => (tr.three _ (kv.le.trans l) h).2.1)
  have r3 := height_run (s:=s) (d:=opp e) vw.le
    (fun j l h => (tr.three _ (kv.le.trans l) h).2.2)
  have wing := (oriented113Q tr).2.2.2
  have cost := positiveLoss96 s k w
  have lag := rate_from s a wt.le
  have later := rate_from s (opp d) (show v+1 ≤ t by omega)
  have low := height_mono s a (show v ≤ v+1 by omega)
  unfold still116O at pair
  rw [side_high s v hint] at early
  rw [side_high s w hint] at inc
  omega

/-- At least two missed endpoint advances are necessary before the
first triple if the endpoints subsequently run to the threshold. -/
theorem miss116O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d b c a e)
    (f : Hold110 s t z d a e) :
    H s t a + H s t (opp d) + 2 ≤
      H s (v+1) a + H s (v+1) (opp d) + 2*((t:ℤ)-v-1) := by
  by_contra! cheap
  have still : still116O s v t d a := by unfold still116O; omega
  obtain ⟨y,ty,_,_,cost,mark⟩ := select116O p tr.old f still
  have off := (oriented113Q tr).1
  have pay := limit116O p tr (tr.before.le.trans ty) cost f.order off
  have cap := tally116O tr still
  have sm : (moves s t).card = 3 := by
    rw [f.start]
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have fee := firstThree101S f.early (by omega)
  have delay : 4 ≤ (t:ℤ)-w := by
    rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := (transferClock99S tr off).2
      have s0 := bank93 s t
      unfold tick94 at h
      omega
    have g := tr.old.gate
    have bad := f.start
    exfalso
    rcases g.final with eq|eq <;> rw [eq] at bad <;>
      rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert bad <;> decide
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Turn116O.lean

```lean
import Miss116O
import Oriented113Q
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {b c i : D}

theorem turn116O (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d b c a e) (tz : t ≤ z) :
    ∃ j, v < j ∧ j ≤ z ∧ (¬active s j a ∨ ¬active s j (opp d)) := by
  by_contra! live
  have rb := tr.old
  have g := rb.gate
  have shape := (either113O rb).shape
  have vt : v < t := by have := rb.gap; have := rb.endLt; omega
  have start : moves s t = {a,opp e,opp d} := by
    have a1 : a ∈ moves s t := mem_filter.mpr ⟨mem_univ _,(live t vt tz).1⟩
    have g1 : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,(live t vt tz).2⟩
    rcases rb.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g.final with eq|eq
    · exact eq
    · exfalso
      rw [eq] at g1
      rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert g1 <;> decide
    · exfalso
      rw [eq] at a1
      rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert a1 <;> decide
    exfalso
    rw [eq] at g1
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert g1 <;> decide
  have f : Hold110 s t z d a e :=
    ⟨g.prior,tz,shape,start,fun j l h => live j (vt.trans_le l) h,p.clean⟩
  have lower := miss116O p tr f
  have x := height_run (s:=s) (d:=a) (show v+1 ≤ t from vt)
    (fun j l h => (live j l (h.le.trans tz)).1)
  have y := height_run (s:=s) (d:=opp d) (show v+1 ≤ t from vt)
    (fun j l h => (live j l (h.le.trans tz)).2)
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

</details>
