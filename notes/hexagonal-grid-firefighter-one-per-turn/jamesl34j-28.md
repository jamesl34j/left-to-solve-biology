# The 1,319-guard bound and a test for maximal winning regions

**Partial result for [one firefighter on the hexagonal grid](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn)** by jamesl34j using Codex, GPT-6. This is an addendum to [desk candidate 23957](https://github.com/jamesl34j/left-to-solve-biology/blob/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md). That candidate and all its sources remain unchanged. The addendum requires its own review. Whether containment is possible remains open.

Every winning strategy needs **at least 1,319 distinct guards**. Every legal schedule infects at least **165,626 sites by date 1,318**. The new argument keeps the surplus of advances measured at the first sparse turn. Its force increases with the date of that turn.

There is a second consequence for a search for counterexamples. If even one winning region exists, every sufficiently large integer occurs as the size of a winning region. Separately, every sufficiently large integer occurs as a boundary size. Thus a proof excluding an unbounded sequence of exact sizes would suffice. We also give a way to reject a region as a largest possible win under a fixed boundary budget.

## Review map

* `Front.soleDelay89` and `Front.soleDelay91` give inequalities in terms of the actual first sparse date. The constants 320 and 38 enter the last numerical step in `Scale91`.
* `Geom.guards1319` and `Geom.date1319` count boundary sites and protection slots. `Bridge.schedule1319` proves strict growth on transitions $t$ to $t+1$ for every $t<1318$ and counts infected points at 1,318. Here $C_t$ is the set at the start of turn $t$, after $t$ vaccinations and spreads.
* `Geom.horizon1329` gives the same-play bound. With final rim at most $K$, the final burned set is reached by $3K-1330$ and the full rim is protected by $3K-1329$. `Screening.screen1319` says that if there is a win with at most 1,319 rim sites, **some** strategy wins by 1,814. This allows up to 1,814 guard placements and a different final region.
* `Bridge.scheduleCalendar91` and `Geom.required91` cover 771 dates from 548 through 1,318. The latter applies to internal balls of a proposed final region.
* `Deadlines.areas91` and `Deadlines.budgets91` are the two consequences for exact sizes. Their proofs use the deadline criterion, the three neighbors of each site and the finite area bound. `Deadlines.burden89` measures how much a shortcut has to accelerate other deadlines.

The setting, hypotheses and notation are those of candidate 23957. The game is due to [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). We use the [brick-wall statement #35](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/35), the normal forms and exact deadline tests of [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), the scheduling and contact work of thatoneguy006 and the earlier switching and screening estimates of desk 22633, 22634 and PythonProgrammer77's 22599. Those sources and the other contributions credited in 23957 are pinned below.

For each of the six signed directions, its adjusted height is the current maximum of twice the coordinate minus the signed parity bit. A mover is a direction in which this height increases. A run is a sequence of consecutive advances by that direction. The width used below for a pair of opposite directions is the sum of their adjusted heights. Write $H(k)$ for the sum over all six directions.

## How long the paired phase must last

Write $Q(t)=H(t)-2t$. Let $m$ be the first turn with a single mover $d$ in a normalized play and let $u$ start its current uninterrupted run. The first sparse turn $n$, with fewer than three movers, occurs before $u$. Put $R=Q(n)$ and $q=R-n$. Let $v$ be the first pair in the run from $u$. Write $j$ for its other mover, $S=Q(v)$ and $L=S-(v-u)\ge R$. We claim $v\ge2R$. This makes the delay scale with the actual first-pair date.

Suppose $v<2R$. Localize the continuity argument of gather40 to $R$ itself. Both run starts at $v$ together cost at most $2v-S-1$, so the restart of $j$ is before $R-1$. Any restart of $j$ later than $n$ would require dense growth up to $R-1$ and violate that same bound. By support88, $j$ runs continuously from $n$ and is adjacent to $d$. Write $c$ for its other neighbor.

Use capital letters $J,C,D$ for their heights at $n$ and $I,F,G$ for the opposite heights of $j,d,c$ respectively. Use primes for heights at $v$. Both first-pair directions have width at least $(R+1)/2$ by width88. For the older mover this follows from the two run starts. For the younger mover with restart $p$, the slope and corner inequalities give $p+q\le J+I+2$, while firstPair54 gives $n+48\le J+I+p$.

At $v$, late_constraints39 gives
$$
 L+J'+I'+D'+F'\le2v,\qquad L+J'\le D'+C'+1.
$$
Here $J'=J+v-n$, $D'\ge D+v-u$, and $I',F'$ cannot decrease.

* If $c$ moved at $n$, charging the run of $j$ at $n$ gives $R+C\le2J+F+1$. If that run never paused, use thirdSpan54 instead. The tension bound is $R+J-D-C\le v-u+1$. Combining with the first display inequality yields $v\ge2R+q-2$.
* Otherwise $d$ moved at $n$. Every advance of $c$ on a dense date costs a unit of excess. If $c$ never joins a pair before $v$, then $C'-C\le S-R$. Adding the displayed inequalities and then using $C\le J+F+1$ gives $v-u\ge2q+J+I-2$. The first display inequality, the corner bound $G\le I+D+1$, and $2(J+I)\ge R+1$ now give $v\ge2R+2q-3$.
* If $c$ first joins a pair at $y<v$, then $y<u$. Its final run up to $y$ has length at most $Q(y)-R$, since all preceding turns of that run were dense. The run of $j$ there started no earlier than $n-J$. Charging both runs gives $y\ge R+n-J+1$. Before $y$ the advances of $c$ cost at most $Q(y)-R\le L-R$. By unit speed after $y$,
  $$
    C'-C\le S-2R+u-(n-J)-1.
  $$
  This is switching89, strengthening the earlier switching70 argument. Adding the displayed inequalities and using $C\le J+F+1$ now gives $v\ge2R+q-1$.

Since $q\ge38$, all three alternatives contradict $v<2R$. Thus $m\ge u+S+1\ge v+R+1\ge3R+1$ by run_end39, and $H(m)-m\ge4R+1$. This is soleDelay89. It forces a long delay but still allows a finite date for the first single mover.

## Retaining the surplus in the final count

The lemmas price91 and support91 use the same proof as Price86 and Support86 with the bound $T=4R+q-2$. Here $\tau_i(n)=Q(n)+h_i(n)-h_{\mathrm{left}(i)}(n)-h_{\mathrm{right}(i)}(n)$, with $h_i$ the adjusted height in direction $i$. The corner inequalities already gave $2\tau_i(n)+\operatorname{lastIdle}_i(n)\ge q-2$. Suppose $2S+u<T$. By support91 the partner $j$ was moving at $n$ and the pair at $v$ is adjacent. The three cases above then give $v\ge2R+q-2$ even without the hypothesis $v<2R$. But $L\ge R$ and $S\ge L$ imply
$$
 2S+u=S+L+v\ge4R+q-2.
$$
Hence $2S+u\ge4R+q-2$ in all cases. By run_end39 and the two advances per turn between $v$ and $m$, we have $H(m)-m\ge 2S+u+1\ge4R+q-1$. With $R\ge320$ and $q\ge38$, receipt54 now gives at least **1,319 guards**.

## Calendar for the strengthened bound

For the formal terminal step, `terminal1316` gives $H(m)-m\ge1317$ at the first sole mover. As in the earlier proof, two movers preserve $Q$ and one mover preserves $H(j)-j$. This allows the baseline of 320 until 997. Use `extent80` at 997 and 1,318 to obtain at least 1,319 occupied rows by 1,318, hence the rim bound for every final region.

Write $V$ for the number of burned sites less the accumulated unused capacity `freed` as in candidate 23957. The proof of `gain86` through 548 remains valid. After that, pairs of turns pay at least 322 through 998. The midpoint of the last such pair is 997. The later pairs use $H(j)\ge j+1317$. This gives
$$
\begin{aligned}
V(548+2k)&\ge67416+322k && (0\le k\le225),\\
V(998+2k)&\ge139866+k(321-k) && (0\le k\le160).
\end{aligned}
$$
At an odd date use the preceding even count and add one by strict growth. At the endpoint $139866+160\cdot161=165626$. In `short80` take $K=1319$ and $r=495$, using monotonicity of the burned set from 1,318 to 1,319.

## Two reductions using a largest winning region

Let $A$ be a finite final region, $R$ its number of distinct exterior neighbors including any holes, and $D_A(t)$ its exterior sites due by date $t$. A site is due by $t>0$ if it touches the radius $t-1$ ball inside $A$. By the deadline theorem, a finite connected set containing the origin is a winning region exactly when $|D_A(t)|\le t$ at every date.

**Extension by one site.** At most $R-1$ sites are due by $R-1$. Choose a rim site $w$ which is still absent from the due set at that date and let $B=A\cup\{w\}$. Up through distance $R-1$, adding $w$ cannot accelerate a path. Thus every deadline through $R$ still fits. Removing $w$ from the rim adds at most two new rim sites, since one of its three neighbors was in $A$. At every later date the whole rim of $B$ fits in the available slots. The enlarged region is connected, so it is itself a winning region.

Iterating proves `extension89`. A win on $A$ yields for every $k\ge0$ a win on some $B\supseteq A$ with $|B|=|A|+k$ and at most $R+k$ rim sites. The schedules may change. Now fix any feasible rim budget $K$. The area bound ensures there exists a largest winning region with rim at most $K$. Its rim must have size exactly $K$, since a smaller rim would permit an extension within the budget. This proves `saturated89`.

**A required acceleration of deadlines.** Let $A$ be a largest winning region under budget $K$. Take a rim site $w$ first due at $d+1$ and let $b$ be the number of neighbors of $w$ in $A$. If $b\ge2$, adding $w$ cannot increase the rim. Thus $B=A\cup\{w\}$ has to violate a deadline. At an overloaded date $j$ put
$$
 P_j=D_B(j)\setminus(D_A(j)\cup N(w)).
$$
These are the sites pulled forward from a later deadline, excluding the neighbors of $w$. We have $P_j\subseteq\operatorname{rim}(A)\setminus D_A(j)$. The conclusion of `burden89` is that for some $j$,
$$
 d+3\le j,\qquad j+b\le K+1,\qquad
 |P_j|\ge j-|D_A(j)|+b-1 .
$$

To see this, any new deadline must involve a path through $w$. That site cannot burn until $d+1$. A deadline caused directly by $w$ can only be due from $d+2$ onward, and at most $3-b$ new exterior sites touch $w$. Since $w$ itself drops off the old list, these direct additions alone cannot overload a date. Thus a path must leave $w$ through an old vertex which was outside the old internal ball of radius $d+2$. A further step is needed to create a remote obligation. This gives $j\ge d+3$ and the delayed neighbor in `Delay89`. At overload,
$$
 j+1\le |D_B(j)|\le |D_A(j)|-1+(3-b)+|P_j|.
$$
Rearranging gives the stated lower bound on $|P_j|$. Using $|D_A(j)|+|P_j|\le K$ gives the upper bound on $j$.

For instance a guard touching two burned sites must be first due by $K-3$. A guard touching three must be first due by $K-4$. These two cutoffs are for a **maximum-area** win at that budget. The check can eliminate a proposed maximum even when all its own deadlines fit.

These reductions do not construct an initial winning region or rule out all sufficiently large ones. They use no assumption that the full conjecture has been solved.

## Checking this note

The new files in dependency order are `Width88`, `Support88`, `Switch88`, `Absent89`, `Switch89`, `Scale89`, `Price91`, `Switch91`, `Scale91`, `Maximal89`, `Shortcut89`, `Burden89`, `Extend89`, `Result1319`, `Calendar91`, `Targets91`. Save the Python block below as `collect28.py`. It downloads the 17 pinned source notes, extracts the 584 modules, including 16 in this note, and verifies their combined source digest. It never downloads an executable. Choose a fresh output directory. With Lean and Mathlib 4.33.1 on the same paths as for the previous note, the second command also runs the build. If you already built candidate 23957, only the new files need compiling, with those prerequisites on `LEAN_PATH`.

    python3 -I collect28.py jamesl34j-28.md extracted
    python3 -I collect28.py jamesl34j-28.md checked --build all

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
local Width88 Support88 Switch88 Absent89 Switch89 Scale89 Price91 Switch91 Scale91 Maximal89 Shortcut89 Burden89 Extend89 Result1319 Calendar91 Targets91"""
roots = "Targets91".split()
expected = "2fa1396309d51d963e218c41b9cea73bf777efd43263556780bb4eed8e05b81a"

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

## Width88.lean

```lean
import Final87

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

/-- At the first sparse turn, either moving axis has at least
half of the whole accumulated excess as its width. -/
theorem width88 (init : Reached s 0) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (few : (moves s n).card < 3) (ai : active s n i) :
    excess39 s n + 1 ≤ 2*span s n i ∧ excess39 s n + 1 ≤ 2*(n:ℤ) := by
  obtain ⟨pressure,width⟩ := firstPair54 init many few
  have lo : 3*(n:ℤ) ≤ high s n := by omega
  obtain ⟨j,ne,aj,pair⟩ := companion39 lo few ai
  obtain ⟨l,el⟩ := first_adjacent39 s n many few
  have il : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,ai⟩
  have jl : j ∈ moves s n := mem_filter.mpr ⟨mem_univ _,aj⟩
  rw [el] at il jl
  have order : j = left i ∨ j = right i := by
    simp only [mem_insert,mem_singleton] at il jl
    rcases il with rfl|rfl <;> rcases jl with rfl|rfl
    · exact (ne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (by fin_cases j <;> decide)
    exact (ne rfl).elim
  obtain ⟨d,side⟩ : ∃ d, sides i j d := order.elim
    (fun e => ⟨right i,Or.inl ⟨e,rfl⟩⟩) (fun e => ⟨left i,Or.inr ⟨e,rfl⟩⟩)
  have both := fun x h => (pair x h).symm

  have rel : sides j i (opp d) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
  have outer : sides (opp d) j (opp i) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> unfold sides <;> decide
  unfold excess39 span
  rcases le_total (lastIdle s n j) (lastIdle s n i) with junior|senior
  · have pos := pos87 aj ai pair junior rel
    have kick := last_idle_step39 s n i pos
    have slope := (slope61 ne aj ai pair (idle_bounds s n i).1 kick (idle_bounds s n i).2.2).2
    rw [adjSum71O s n rel] at slope
    have xy := earlyCap71O s n outer
    have h := width j i ne aj ai pair junior
    have z := both_runs39 (idle_bounds s n i).1 le_rfl kick (idle_bounds s n i).2.2 ne pair
    unfold span at h
    omega
  have pos := pos87 ai aj both senior side
  have kick := last_idle_step39 s n j pos
  have z := both_runs39 (idle_bounds s n j).1 le_rfl kick (idle_bounds s n j).2.2 ne.symm both
  have h := idle_run s n i
  have y := h_lo s (lastIdle s n i) i
  have back := h_lo s n (opp i)
  unfold baseH at h
  omega

#print axioms width88
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Support88.lean

```lean
import Width88

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

/- Localize the continuity argument of Gather40 to the observed
excess, rather than a lower bound obtained before the first split. -/
theorem support88 (init : Reached s 0) (one : sole s m d)
    (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (n99 : 99 ≤ n) (nu : n ≤ u)
    (early : ∀ k < n, 3 ≤ (moves s k).card)
    (two : (moves s n).card < 3)
    (small : (v:ℤ) < 2*excess39 s n) :
    (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
  classical
  let B := (excess39 s n).toNat
  have floor := (package87O init n early two).1
  have price : (B:ℤ) = high s n - 2*(n:ℤ) := by
    unfold B
    unfold excess39 at *
    omega
  unfold excess39 at small
  have mod : 99 ≤ B := by unfold excess39 at floor;omega
  have a₀ := over_span (s:=s) nu 2 (fun r l h => prior r (by omega) h)
  have up := high_three_window s u v uv dense
  have lagged : H s u d + back s u d + 1 ≤ (u:ℤ) := by
    have a := lag one
    have b := height_run (uv.trans vm) run
    have c := back_earlier39 s d (uv.trans vm)
    omega
  have stable (k : ℕ) (ku : k ≤ u) (kb : k + 2 ≤ B) (i : D) :
      (k:ℤ) < H s k i + back s k i + 1 := by
    refine (maintained39 s k ?_).1 _ le_rfl i
    intro z low high'
    unfold surplusH
    rcases le_total z n with zn|nz
    · have x := high_three_window s 2 z low (fun r _ b => early r (by omega))
      have y := second_high s
      omega
    have x := over_span (s:=s) nz 2 (fun r l h => prior r (by omega) (by omega))
    omega
  have late : B-1 ≤ u := by
    by_contra! h
    exact (not_le_of_gt (stable u le_rfl (by omega) d)) lagged
  let p := lastIdle s v j
  have bill : high s v + u + p + 1 ≤ 4*(v:ℤ) := both_runs39 uv vm kick run ne pair
  have few : p + 2 ≤ B := by omega
  have old : p ≤ u := by omega
  have sep : ¬separated39 j d := by
    intro far
    have b := old_lag39 (r:=p) ne aj pair far (idle_bounds s v j).1 old uv
      (idle_bounds s v j).2.2 (Or.inr kick)
    exact (not_le_of_gt (stable p old few j)) b
  constructor
  · rcases positions j d ne with e|e|e|⟨e,_⟩
    · exact (sep (Or.inl e)).elim
    · exact ⟨right j,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨left j,Or.inr ⟨by rw [e];fin_cases d <;> decide,rfl⟩⟩
    exact (sep (Or.inr e)).elim
  change p ≤ n
  by_contra! np
  have z := over_span (s:=s) np.le 2 (fun r l h => prior r (by omega) (by omega))
  have cont : ∀ k, p ≤ k → k < (B-1) → 3 ≤ (moves s k).card := by
    intro k pk smallk
    by_contra! sparse
    have a := (idle_bounds s v j).2.2 k pk (by omega)
    obtain ⟨r,eq,off⟩ : ∃ r, p=r+1 ∧ ¬active s r j := last_idle_step39 s v j (by omega)
    have many : ∀ z, n ≤ z → z < k → 2 ≤ (moves s z).card :=
      fun z l g => prior z (by omega) (by omega)
    have x : (k:ℤ) ≤ excess39 s n := by
      unfold excess39
      omega
    exact off (continuous_free39 many x sparse a r (by omega) (by omega))
  have g := high_three_window s p (B-1) (by omega) cont
  have q := over_span (s:=s) late 2 (fun r l h => prior r (by omega) h)
  omega


#print axioms support88
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch88.lean

```lean
import Support88

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

theorem switch88 (init : Reached s 0) (one : sole s m d)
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
    3*excess39 s n + 2*surplusH s n ≤ 2*(v:ℤ)+1 := by
  by_cases low : (v:ℤ) < 2*excess39 s n
  · obtain ⟨⟨c,side⟩,old⟩ := support88 init one uv vm kick run ne aj pair dense prior n99 nu early two low
    have nv := nu.trans uv
    have jrun : ∀ k, n ≤ k → k < v → active s k j :=
      fun k h => (idle_bounds s v j).2.2 _ (old.trans h)
    have jn : active s n j := nv.eq_or_lt.elim (fun e => e.symm ▸ aj) (jrun n le_rfl)
    have width := (width88 init early two jn).1
    have age := height_run nv jrun
    have hw := height_mono s (opp j) nv
    have bank := (package87O init n early two).1
    have und := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
    have thick := high_three_window s u v uv dense
    let B := (excess39 s n).toNat
    have price : (B:ℤ) = high s n - 2*(n:ℤ) := by
      unfold B
      unfold excess39 at *
      omega
    have cap := (late_constraints39 (L:=B) one uv vm kick run ne aj ad pair (by omega) side).1
    unfold span at cap width
    unfold excess39 at width ⊢
    unfold surplusH
    omega
  obtain ⟨a,h⟩ := first_adjacent39 s n early two
  have ai : active s n a := (mem_filter.mp (show a ∈ moves s n by rw [h];simp)).2
  have cap := (width88 init early two ai).2
  unfold excess39 at cap low ⊢
  unfold surplusH
  omega

/-- Starting from the first sparse date, the first single-mover
date costs a factor of five halves plus seven halves of the surplus. -/
theorem soleDelay88 (init : Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) :
    ∃ n, (∀ k < n, 3 ≤ (moves s k).card) ∧ (moves s n).card < 3 ∧
      5*(n:ℤ) + 7*surplusH s n + 1 ≤ 2*(m:ℤ) ∧
      7*(n:ℤ) + 9*surplusH s n + 1 ≤ 2*(high s m - (m:ℤ)) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ :=
    extract39 (verified39 init) late many one
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 (opening170 init) one uv vm kick run ne aj pair dense prior
  have lower := switch88 init one uv vm kick run ne aj ad pair dense prior kn nu early two
  have middle := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  have tail := over_span (s:=s) vm 2 (fun k h e => many k (by omega) e)
  have stop := run_end39 (uv.trans vm) kick run one
  refine ⟨n,early,two,?_⟩
  unfold excess39 surplusH at lower
  unfold surplusH
  omega

#print axioms switch88
#print axioms soleDelay88
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Absent89.lean

```lean
import Switch88

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n u v : ℕ} {j c : D}

theorem absent89 (nv : n ≤ v)
    (many : ∀ r, n ≤ r → r < v → 2 ≤ (moves s r).card)
    (ex : ∀ t, n ≤ t → t < v → (moves s t).card < 3 → ¬active s t c) :
    H s v c - H s n c ≤ excess39 s v - excess39 s n := by
  suffices main : ∀ t, n ≤ t → t ≤ v →
      H s t c - H s n c ≤ excess39 s t - excess39 s n from
    main v nv le_rfl
  intro t nt
  induction t,nt using Nat.le_induction with
  | base => intro; omega
  | succ t nt ih =>
    intro tv
    have hyp := ih (by omega)
    have a := high_step s t
    have b := height_change s t c
    have g := many t nt tv
    unfold excess39 at *
    by_cases on : active s t c
    · have dense' : 3 ≤ (moves s t).card := le_of_not_gt (fun e => ex t nt tv e on)
      omega
    unfold active at on
    omega

/-- Refine Switching70 using the age of the surviving direction at
the first pair containing the previously missing direction. -/
theorem switching89 (nu : n ≤ u) (uv : u ≤ v)
    (many : ∀ r, n ≤ r → r < v → 2 ≤ (moves s r).card)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (run : ∀ r, n ≤ r → r < v → active s r j)
    (miss : ¬active s n c) :
    H s v c - H s n c ≤ excess39 s v - excess39 s n ∨
    H s v c - H s n c ≤ excess39 s v - 2*excess39 s n +
      u - ((n:ℤ) - H s n j) - 1 := by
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
    have date : excess39 s n + ((n:ℤ)-H s n j) + 1 ≤ y := by
      unfold excess39
      omega
    unfold excess39 at date gain ⊢
    omega
  left
  exact absent89 (nu.trans uv) many (fun t l h g a => ex ⟨t,l,h,g,a⟩)

#print axioms absent89
#print axioms switching89
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch89.lean

```lean
import Absent89

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

theorem switch89 (init : Reached s 0) (one : sole s m d)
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
    2*excess39 s n ≤ (v:ℤ) := by
  by_contra! low
  obtain ⟨⟨c,side⟩,pn⟩ := support88 init one uv vm kick run ne aj pair dense prior n99 nu early two low
  have bank := (package87O init n early two).1
  have und := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  unfold excess39 at bank low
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
    have miss := switching89 nu uv many dense ne_run (c:=c) (by
      intro act
      have z1 : c ≠ d ∧ c ≠ j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      exact (both c act).elim z1.1 z1.2)
    unfold excess39 at miss
    rcases miss with h|h <;>
      linarith only [h,low,width,edge,angC,sign_j,a2,a3,eq,highL,grow,old,oldd,runD,oldD,sums,qj,lo,
        (firstPair54 init early two).1]
  subst i
  have transverse := thirdSpan54 flip both
  unfold span at transverse
  have h : high s n - 2*(n:ℤ) + H s n c ≤ 2*H s n j + H s n (opp d) + 1 := by
    have off := idle_run s n j
    have z := h_lo s (lastIdle s n j) j
    unfold baseH at off
    rcases Nat.eq_zero_or_pos (lastIdle s n j) with h|h
    · omega
    have slope := (slope61 ni ai jn both (idle_bounds s n j).1
      (last_idle_step39 s n j h) (idle_bounds s n j).2.2).2
    rw [adjSum71O s n relC] at slope
    omega
  linarith only [low,h,a2,highL,grow,oldd,runD,oldD,kz,tight,(firstPair54 init early two).1]

/-- Starting from the first sparse date, the first single-mover
date costs a factor of three plus three times the surplus. -/
theorem soleDelay89 (init : Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) :
    ∃ n, (∀ k < n, 3 ≤ (moves s k).card) ∧ (moves s n).card < 3 ∧
      3*(n:ℤ) + 3*surplusH s n + 1 ≤ (m:ℤ) ∧
      4*(n:ℤ) + 4*surplusH s n + 1 ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ :=
    extract39 (verified39 init) late many one
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 (opening170 init) one uv vm kick run ne aj pair dense prior
  have lower := switch89 init one uv vm kick run ne aj ad pair dense prior kn nu early two
  have middle := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  have tail := over_span (s:=s) vm 2 (fun k h e => many k (by omega) e)
  have stop := run_end39 (uv.trans vm) kick run one
  refine ⟨n,early,two,?_⟩
  unfold excess39 at lower
  unfold surplusH
  omega

#print axioms switch89
#print axioms soleDelay89
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Scale89.lean

```lean
import Switch89
import Calendar88

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {T m n j : ℕ}

def Terminal89 (s : Strategy) (T : ℕ) : Prop :=
  ∀ {k : ℕ} {d : D}, 99 ≤ k → (∀ r, 99 ≤ r → r < k → 2 ≤ (moves s r).card) →
    sole s k d → (T:ℤ)+1 ≤ high s k - (k:ℤ)

theorem terminal1280 (init : Reached s 0) : Terminal89 s 1280 := by
  intro m d h many one
  obtain ⟨n,a,b,_,g⟩ := soleDelay89 init h many one
  have x := ((start1270 s init).inputs n a b).1
  unfold surplusH at g
  unfold excess39 at x
  omega

theorem persistent89 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+320 ≤ T+1) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((320:ℤ) ≤ excess39 s n ∧
      ((T:ℤ)+1 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  have bill := Align.start1270 s init
  have loB := bill.lo
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 (Align.opening170 init))
  | succ j h ih =>
    have step := high_step s j
    have paid : (320:ℤ) ≤ excess39 s j ∧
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

theorem steady89 (init : Align.Reached s 0) (cost : Terminal89 s T) (late : 99 ≤ n)
    (early : n+320 ≤ T+1) : min (n+18:ℤ) 320 ≤ excess39 s n := by
  rcases persistent89 init cost late early with dense|price
  · have h := (bridge91 (Align.verified39 init)).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1


theorem ratesFrom89 (init : Reached s 0) (cost : Terminal89 s T) : Rates80 s 320 T := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n dense two
    have u := (start1270 s init).inputs n dense two
    exact ⟨u.1,u.2.1⟩
  · exact fun late early => persistent89 init cost late early
  exact fun late early => steady89 init cost late early

#print axioms terminal1280
#print axioms ratesFrom89
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price91.lean

```lean
import Switch89

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n T : ℕ} {i : D}

/-- The two corner inequalities suffice for this bound in every direction. -/
theorem tariff91 (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) - 2) (_bank : 320 ≤ excess39 s n)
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
  unfold tension39
  unfold excess39
  omega

#print axioms tariff91
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v : ℕ} {j : D}

set_option maxHeartbeats 1400000 in
theorem price91 {T X : ℕ} (init : Align.Reached s 0)
    (bank : 320 ≤ excess39 s n) (price : FirstBill60 s n X) (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) - 2)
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
  have old := tariff91 (i:=i) upper bank price.1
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

#print axioms price91
end Bio.hexagonal_grid_firefighter_one_per_turn.Front


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u m T : ℕ} {i j d : D}

theorem no_restart91 {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) - 2)
    (floorN : 99 ≤ n) (_nu : n ≤ u)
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
  have z := price91 (T:=T) init (by unfold excess39;omega) price upper early0 first (fun k a b => two k a (b.trans yv)) small jy still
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

theorem support91 {T : ℕ} {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (upper : (T:ℤ) ≤ 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) - 2)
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
  have bound := no_restart91 (u:=u) init price upper kn nu first uv early bank many (by omega) aj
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

#print axioms no_restart91
#print axioms support91
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switch91.lean

```lean
import Price91

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

set_option maxHeartbeats 3000000 in
theorem switch91 (init : Reached s 0) (one : sole s m d)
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
    4*excess39 s n + surplusH s n - 2 ≤ 2*(high s v - 2*(v:ℤ)) + u := by
  by_contra! budget
  obtain ⟨bank,pressure,price⟩ := package87O init n early two
  have und := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  unfold excess39 at bank
  unfold excess39 surplusH at budget
  let T := (4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) - 2).toNat
  have t : (T:ℤ) = 4*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) - 2 := by unfold T;omega
  have low : (v:ℤ) < 2*(high s n - 2*(n:ℤ)) + (high s n - 3*(n:ℤ)) - 2 := by omega
  obtain ⟨⟨c,side⟩,pn⟩ := support91 (T:=T) init price t.le two one uv vm kick run
    ne aj ad pair dense prior n99 nu early (by omega) (by omega) (by omega)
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
    have miss := switching89 nu uv many dense ne_run (c:=c) (by
      intro act
      have z1 : c ≠ d ∧ c ≠ j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      exact (both c act).elim z1.1 z1.2)
    unfold excess39 at miss
    rcases miss with h|h <;>
      linarith only [h,low,width,edge,angC,sign_j,a2,a3,eq,highL,grow,old,oldd,runD,oldD,sums,qj,lo,
        (firstPair54 init early two).1]
  subst i
  have transverse := thirdSpan54 flip both
  unfold span at transverse
  have h : high s n - 2*(n:ℤ) + H s n c ≤ 2*H s n j + H s n (opp d) + 1 := by
    have off := idle_run s n j
    have z := h_lo s (lastIdle s n j) j
    unfold baseH at off
    rcases Nat.eq_zero_or_pos (lastIdle s n j) with h|h
    · omega
    have slope := (slope61 ni ai jn both (idle_bounds s n j).1
      (last_idle_step39 s n j h) (idle_bounds s n j).2.2).2
    rw [adjSum71O s n relC] at slope
    omega
  linarith only [low,h,a2,highL,grow,oldd,runD,oldD,kz,tight,(firstPair54 init early two).1]


theorem soleDelay91 (init : Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) :
    ∃ n, (∀ k < n, 3 ≤ (moves s k).card) ∧ (moves s n).card < 3 ∧
      4*excess39 s n + surplusH s n - 1 ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ :=
    extract39 (verified39 init) late many one
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 (opening170 init) one uv vm kick run ne aj pair dense prior
  have lower := switch91 init one uv vm kick run ne aj ad pair dense prior kn nu early two
  have middle := over_span (s:=s) nu 2 (fun k h e => prior k (by omega) e)
  have thick := high_three_window s u v uv dense
  have tail := over_span (s:=s) vm 2 (fun k h e => many k (by omega) e)
  refine ⟨n,early,two,?_⟩
  have stop := run_end39 (uv.trans vm) kick run one
  omega

#print axioms switch91
#print axioms soleDelay91
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Scale91.lean

```lean
import Scale89
import Switch91
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy}

theorem terminal1316 (init : Reached s 0) : Terminal89 s 1316 := by
  intro m d h many one
  obtain ⟨n,a,b,g⟩ := soleDelay91 init h many one
  obtain ⟨x,q,_⟩ := (start1270 s init).inputs n a b
  unfold surplusH at g
  unfold excess39 at x g
  omega

#print axioms terminal1316
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Maximal89.lean

```lean
import Calendar88

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
open Finset Front Geom
variable {s : Strategy} {A B : Finset V} {m K t d : ℕ} {v w : V}

def Maximal89 (A : Finset V) (K : ℕ) : Prop :=
  check A = true ∧ (rim A).card ≤ K ∧
  ∀ B : Finset V, check B = true → (rim B).card ≤ K → B.card ≤ A.card

/-- It suffices to consider a largest final region with the given rim budget. -/
theorem largest89 (stop : Contained (play s m)) (cap : (rim (burn s m)).card ≤ K) :
    ∃ A, Maximal89 A K := by
  classical
  have ex : ∃ n : ℕ, ∃ A, check A = true ∧ (rim A).card ≤ K ∧ K^2 - A.card = n :=
    ⟨_,_,(exact_set _).mpr ⟨s,m,stop,rfl⟩,cap,rfl⟩
  obtain ⟨A,h,fit,eq⟩ := Nat.find_spec ex
  refine ⟨A,h,fit,?_⟩
  intro B good pay
  have cut := (capacity88 good).2
  have sq := Nat.pow_le_pow_left pay 2
  have best : Nat.find ex ≤ K^2 - B.card := Nat.find_min' ex ⟨B,good,pay,rfl⟩
  omega

theorem internal89 (sub : A ⊆ B) (t : ℕ) : ball A t ⊆ ball B t := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    intro v hv
    rw [ball] at hv ⊢
    rcases mem_union.mp hv with old|new
    · exact mem_union_left _ (ih old)
    obtain ⟨a,b⟩ := mem_inter.mp new
    obtain ⟨x,l,e⟩ := mem_biUnion.mp a
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,ih l,e⟩,sub b⟩)

theorem attain89 (o : origin ∈ B) (done : ball B m = B)
    (fits : ∀ j, (due B j).card ≤ j) : check B = true := by
  obtain ⟨q,x⟩ := realize o (show Fits B (m+1) from fun j _ => fits j)
  have now : burn q m = B := (x m (by omega)).trans done
  have last : burn q (m+1) = B := by
    apply Subset.antisymm
    · rw [x _ le_rfl]
      exact inner o _
    rw [←now]
    exact burn_mono q (Nat.le_succ _)
  exact (exact_set B).mpr ⟨q,m+1,Bridge.equality (now.trans last.symm),last⟩

theorem insert_cost89 (hw : w ∈ rim A) (two : 2 ≤ (nbrs w ∩ A).card) :
    (rim (insert w A)).card ≤ (rim A).card := by
  have sub : rim (insert w A) ⊆ (rim A).erase w ∪ (nbrs w \ A) := by
    intro y h
    obtain ⟨off,x,hx,edge⟩ := mem_rim.mp h
    have out : y ∉ A := fun e => off (mem_insert_of_mem e)
    rcases mem_insert.mp hx with rfl|u
    · exact mem_union_right _ (mem_sdiff.mpr ⟨edge,out⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨fun e => off (mem_insert.mpr (.inl e)),
      mem_rim.mpr ⟨out,x,u,edge⟩⟩)
  have f := (card_le_card sub).trans (card_union_le _ _)
  have rem := card_erase_add_one hw
  have deg := card_sdiff_add_card_inter (nbrs w) A
  rw [three] at deg
  omega

/-- Filling a multiply contacted guard cannot increase the rim. Hence
    in a maximum-area win some deadline strictly before K must fail. -/
theorem blocked89 (best : Maximal89 A K) (hw : w ∈ rim A) (two : 2 ≤ (nbrs w ∩ A).card) :
    ∃ j < K, j < (due (insert w A) j).card := by
  have cap := (insert_cost89 hw two).trans best.2.1
  have hit : ∃ m, ball A m = A ∧ origin ∈ A := by
    obtain ⟨s,m,stop,rfl⟩ := (exact_set A).mp best.1
    exact ⟨m,inside_game s le_rfl,origin_burn s m⟩
  obtain ⟨m,h,o⟩ := hit
  have more : A ⊆ ball (insert w A) m := by
    have l := internal89 (subset_insert w A) m
    rwa [h] at l
  have start : origin ∈ insert w A := mem_insert_of_mem o
  have full : ball (insert w A) (m+1) = insert w A := by
    apply Subset.antisymm (inner start _)
    intro y hy
    obtain ⟨_,x,hx,edge⟩ := mem_rim.mp hw
    rcases mem_insert.mp hy with rfl|u
    · exact reach_next (more hx) edge (mem_insert_self _ _)
    exact balls _ (Nat.le_succ m) (more u)
  by_contra! none
  have ok := attain89 start full (fun j => by
    rcases lt_or_ge j K with small|large
    · exact none j small
    exact (rim_cap start _).trans (cap.trans large))
  have q := best.2.2 _ ok cap
  rw [card_insert_of_notMem (mem_rim.mp hw).1] at q
  omega

#print axioms largest89
#print axioms blocked89
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
```

## Shortcut89.lean

```lean
import Maximal89

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
open Finset Front Geom
variable {A : Finset V} {K t d : ℕ} {v w : V}

def Delay89 (A : Finset V) (w : V) (d : ℕ) : Prop :=
  ∃ x ∈ nbrs w, x ∈ A ∧ x ∉ ball A (d+2)

/-- A new path to an old vertex has to leave the inserted site through
    a neighbor previously unreached at d+2. -/
theorem shortcut89 (hit : First A w d) (h : v ∈ ball (insert w A) t) :
    v ∈ ball A t ∨ (v = w ∧ d < t) ∨ (d+2 ≤ t ∧ Delay89 A w d) := by
  induction t generalizing v with
  | zero => exact .inl h
  | succ t ih =>
    rw [ball] at h
    rcases mem_union.mp h with old|fresh
    · rcases ih old with prior|⟨e,lt⟩|⟨e,z⟩
      · exact .inl (balls A (Nat.le_succ _) prior)
      · exact .inr (.inl ⟨e,by omega⟩)
      exact .inr (.inr ⟨by omega,z⟩)
    obtain ⟨p,q⟩ := mem_inter.mp fresh
    obtain ⟨y,f,a⟩ := mem_biUnion.mp p
    rcases ih f with prior|⟨rfl,lt⟩|⟨e,z⟩
    · rcases mem_insert.mp q with eq|inside
      · subst v
        have test := due_next prior a (outside hit.1)
        exact .inr (.inl ⟨rfl,lt_of_not_ge (fun l => hit.2 (obligations A l test))⟩)
      exact .inl (reach_next prior a inside)
    · rcases mem_insert.mp q with eq|inside
      · exact .inr (.inl ⟨eq,by omega⟩)
      by_cases early : v ∈ ball A (d+2)
      · exact .inl (balls A (by omega : d+2 ≤ t+1) early)
      exact .inr (.inr ⟨by omega,v,a,inside,early⟩)
    exact .inr (.inr ⟨by omega,z⟩)

/-- At an overloaded date there is a previously undemanded site
    which does not even touch the newly inserted vertex. -/
theorem remote89 (ok : Eligible A K) (hit : First A w d)
    (two : 2 ≤ (nbrs w ∩ A).card) (bad : t < (due (insert w A) t).card) :
    d+3 ≤ t ∧ Delay89 A w d ∧
    ∃ y ∈ due (insert w A) t, y ∉ due A t ∧ y ∉ nbrs w := by
  cases t with
  | zero => simp [due] at bad
  | succ t =>
    have earlier : (due A (t+1)).card ≤ t+1 := (ok.2 _).1
    have off {y : V} (hy : y ∈ due (insert w A) (t+1)) : y ≠ w ∧ y ∉ A :=
      ⟨fun e => outside hy (mem_insert.mpr (.inl e)),fun e => outside hy (mem_insert_of_mem e)⟩
    have get {y : V} (hy : y ∈ due (insert w A) (t+1)) (miss : y ∉ due A (t+1)) :
        (d < t ∧ y ∈ nbrs w) ∨ (d+2 ≤ t ∧ Delay89 A w d) := by
      rw [due] at hy
      obtain ⟨u,hu,e⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
      rcases shortcut89 hit hu with prev|⟨eq,lt⟩|z
      · exact (miss (due_next prev e (off hy).2)).elim
      · exact .inl ⟨lt,eq ▸ e⟩
      exact .inr z
    have dt : d < t := by
      by_contra! early
      have sub : due (insert w A) (t+1) ⊆ due A (t+1) := by
        intro y hy
        by_contra miss
        rcases get hy miss with h|h <;> omega
      exact (not_le_of_gt bad) ((card_le_card sub).trans earlier)
    have witness : ∃ y ∈ due (insert w A) (t+1), y ∉ due A (t+1) ∧ y ∉ nbrs w := by
      by_contra! no
      have sub : due (insert w A) (t+1) ⊆ (due A (t+1)).erase w ∪ (nbrs w \ A) := by
        intro y hy
        by_cases present : y ∈ due A (t+1)
        · exact mem_union_left _ (mem_erase.mpr ⟨(off hy).1,present⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨no y hy present,(off hy).2⟩)
      have b := (card_le_card sub).trans (card_union_le _ _)
      have live := obligations A (by omega : d+1 ≤ t+1) hit.1
      have f := card_erase_add_one live
      have g := card_sdiff_add_card_inter (nbrs w) A
      rw [three] at g
      omega
    obtain ⟨y,hy,l,g⟩ := witness
    have z := (get hy l).resolve_left (fun u => g u.2)
    exact ⟨by omega,z.2,y,hy,l,g⟩

theorem urgent89 (best : Maximal89 A K) (hit : First A w d)
    (two : 2 ≤ (nbrs w ∩ A).card) :
    d+4 ≤ K ∧ Delay89 A w d ∧
    ∃ j < K, d+3 ≤ j ∧ j < (due (insert w A) j).card ∧
      ∃ y ∈ due (insert w A) j, y ∉ due A j ∧ y ∉ nbrs w := by
  obtain ⟨s,m,h,rfl⟩ := (exact_set A).mp best.1
  have ok := eligible_of h best.2.1
  have hw : w ∈ rim (burn s m) := by
    obtain ⟨q,out⟩ := mem_sdiff.mp hit.1
    obtain ⟨u,e,a⟩ := mem_biUnion.mp q
    exact mem_rim.mpr ⟨out,u,inner ok.1 _ e,a⟩
  obtain ⟨j,lt,bad⟩ := blocked89 best hw two
  have z := remote89 ok hit two bad
  exact ⟨by omega,z.2.1,j,lt,z.1,bad,z.2.2⟩

#print axioms shortcut89
#print axioms remote89
#print axioms urgent89
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
```

## Burden89.lean

```lean
import Shortcut89
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
open Finset Front Geom
variable {A : Finset V} {K d t : ℕ} {w : V}

/-- Previously later obligations, outside the immediate neighborhood of w,
    which have been pulled forward to the cutoff j by the new shortcut. -/
def pulled89 (A : Finset V) (w : V) (j : ℕ) :=
  due (insert w A) j \ (due A j ∪ nbrs w)

theorem pulls89 (o : origin ∈ A) (w : V) (j : ℕ) :
    pulled89 A w j ⊆ rim A \ due A j := by
  intro y hy
  obtain ⟨h,out⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨?_,fun e => out (mem_union_left _ e)⟩
  cases j with
  | zero => exact (notMem_empty _ h).elim
  | succ j =>
    obtain ⟨p,m⟩ := mem_sdiff.mp h
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp p
    have inside := inner (show origin ∈ insert w A from mem_insert_of_mem o) _ hx
    have old := (mem_insert.mp inside).resolve_left (fun q => out (mem_union_right _ (q ▸ e)))
    exact mem_rim.mpr ⟨fun z => m (mem_insert_of_mem z),x,old,e⟩


theorem burden89 (best : Maximal89 A K) (hit : First A w d)
    (two : 2 ≤ (nbrs w ∩ A).card) :
    Delay89 A w d ∧ ∃ j : ℕ, d+3 ≤ j ∧ j+(nbrs w ∩ A).card ≤ (rim A).card+1 ∧
      j < (due (insert w A) j).card ∧
      j+(nbrs w ∩ A).card ≤ (due A j).card + (pulled89 A w j).card + 1 := by
  obtain ⟨_,delay,j,_,dj,bad,_⟩ := urgent89 best hit two
  have o : origin ∈ A := by
    obtain ⟨s,m,_,rfl⟩ := (exact_set A).mp best.1
    exact origin_burn s m
  have sub : due (insert w A) j ⊆ ((due A j).erase w ∪ (nbrs w \ A)) ∪ pulled89 A w j := by
    intro y hy
    have out := outside hy
    by_cases q : y ∈ due A j
    · have e : y ≠ w := fun e => out (mem_insert.mpr (.inl e))
      exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨e,q⟩))
    by_cases k : y ∈ nbrs w
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨k,fun z => out (mem_insert_of_mem z)⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,fun z => (mem_union.mp z).elim q k⟩)
  have f := (card_le_card sub).trans (card_union_le _ _)
  have g := card_union_le ((due A j).erase w) (nbrs w \ A)
  have b := card_erase_add_one (obligations A (by omega : d+1 ≤ j) hit.1)
  have c := card_sdiff_add_card_inter (nbrs w) A
  rw [three] at c
  have cost : j+(nbrs w ∩ A).card ≤ (due A j).card + (pulled89 A w j).card + 1 := by omega
  have h := card_le_card (pulls89 o w j)
  have q : due A j ⊆ rim A := by
    intro y hy
    cases j with
    | zero => exact (notMem_empty _ hy).elim
    | succ j =>
      obtain ⟨e,out⟩ := mem_sdiff.mp hy
      obtain ⟨x,hx,l⟩ := mem_biUnion.mp e
      exact mem_rim.mpr ⟨out,x,inner o _ hx,l⟩
  rw [card_sdiff_of_subset q] at h
  have le := card_le_card q
  exact ⟨delay,j,dj,by omega,bad,cost⟩

#print axioms pulls89
#print axioms burden89
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
```

## Extend89.lean

```lean
import Burden89

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
open Finset Front Geom
variable {A : Finset V} {t K : ℕ} {w : V}

theorem postponed89 (late : w ∉ due A t) :
    ball (insert w A) t ⊆ ball A t := by
  induction t with
  | zero => exact Subset.rfl
  | succ j ih =>
    have early := ih (fun e => late (obligations A (Nat.le_succ _) e))
    intro y hy
    rw [ball] at hy
    rcases mem_union.mp hy with old|fresh
    · exact balls A (Nat.le_succ _) (early old)
    obtain ⟨l,r⟩ := mem_inter.mp fresh
    obtain ⟨u,h,e⟩ := mem_biUnion.mp l
    rcases mem_insert.mp r with rfl|inside
    · by_cases hit : y ∈ A
      · exact reach_next (early h) e hit
      exact (late (due_next (early h) e hit)).elim
    exact reach_next (early h) e inside

theorem expand89 (win : check A = true) :
    ∃ w ∈ rim A, check (insert w A) = true ∧
      (rim (insert w A)).card ≤ (rim A).card + 1 := by
  obtain ⟨s,m,stop,rfl⟩ := (exact_set A).mp win
  let A := burn s m
  let R := (rim A).card
  have big : 1270 ≤ R := Align.guards1270 stop
  have ok : Eligible A R := eligible_of stop le_rfl
  obtain ⟨w,hw,late⟩ : ∃ w ∈ rim A, w ∉ due A (R-1) := by
    by_contra! all
    have le : R ≤ (due A (R-1)).card := card_le_card (show rim A ⊆ due A (R-1) from all)
    have h := (ok.2 (R-1)).1
    omega
  have sub : rim (insert w A) ⊆ (rim A).erase w ∪ (nbrs w \ A) := by
    intro y h
    obtain ⟨off,x,hx,edge⟩ := mem_rim.mp h
    have out : y ∉ A := fun e => off (mem_insert_of_mem e)
    rcases mem_insert.mp hx with rfl|u
    · exact mem_union_right _ (mem_sdiff.mpr ⟨edge,out⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨fun e => off (mem_insert.mpr (.inl e)),
      mem_rim.mpr ⟨out,x,u,edge⟩⟩)
  have cap : (rim (insert w A)).card ≤ R+1 := by
    obtain ⟨_,x,hx,edge⟩ := mem_rim.mp hw
    have g : 0 < (nbrs w ∩ A).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨reverse_nbr edge,hx⟩⟩
    have f := (card_le_card sub).trans (card_union_le _ _)
    have rem := card_erase_add_one hw
    have deg := card_sdiff_add_card_inter (nbrs w) A
    rw [three] at deg
    unfold R
    omega
  have start : origin ∈ insert w A := mem_insert_of_mem ok.1
  have more : A ⊆ ball (insert w A) m := by
    have l := internal89 (subset_insert w A) m
    have e : ball A m = A := inside_game s le_rfl
    rwa [e] at l
  have full : ball (insert w A) (m+1) = insert w A := by
    apply Subset.antisymm (inner start _)
    intro y hy
    obtain ⟨_,x,hx,edge⟩ := mem_rim.mp hw
    rcases mem_insert.mp hy with rfl|u
    · exact reach_next (more hx) edge (mem_insert_self _ _)
    exact balls _ (Nat.le_succ m) (more u)
  refine ⟨w,hw,attain89 start full ?_,cap⟩
  intro j
  by_cases far : R+1 ≤ j
  · exact (rim_cap start j).trans (cap.trans far)
  cases j with
  | zero => simp [due]
  | succ i =>
    have old := postponed89 (show w ∉ due A i from fun h =>
      late (obligations A (by omega : i ≤ R-1) h))
    have debt : due (insert w A) (i+1) ⊆ due A (i+1) := by
      intro x hx
      obtain ⟨l,r⟩ := mem_sdiff.mp hx
      obtain ⟨u,h,e⟩ := mem_biUnion.mp l
      exact due_next (old h) e (fun a => r (mem_insert_of_mem a))
    exact (card_le_card debt).trans (ok.2 _).1

/-- Any attainable final area is followed by every larger integer area.
    The budget need only increase by at most one per additional site. -/
theorem extension89 (win : check A = true) (k : ℕ) :
    ∃ B, A ⊆ B ∧ check B = true ∧ B.card = A.card + k ∧
      (rim B).card ≤ (rim A).card + k := by
  induction k with
  | zero => exact ⟨A,Subset.rfl,win,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨B,sub,ok,size,pay⟩ := ih
    obtain ⟨u,h,good,cap⟩ := expand89 ok
    refine ⟨insert u B,sub.trans (subset_insert _ _),good,?_,by omega⟩
    rw [card_insert_of_notMem (mem_rim.mp h).1,size,Nat.add_assoc]

theorem saturated89 (best : Maximal89 A K) : (rim A).card = K := by
  have hi := best.2.1
  by_contra! diff
  obtain ⟨B,_,ok,size,pay⟩ := extension89 best.1 1
  have le := best.2.2 B ok (by omega)
  omega

#print axioms expand89
#print axioms extension89
#print axioms saturated89
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
```

## Result1319.lean

```lean
import Scale91
import Extend89

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset Front Align Deadlines Load Geom

namespace Align

theorem rates1319 (s : Strategy) (init : Reached s 0) : Rates80 s 320 1316 :=
  ratesFrom89 init (terminal1316 init)

theorem sites165626 (s : Strategy) : 165626 + freed s 1318 ≤ (burn s 1318).card := by
  have h := volume86 (n:=998) (N:=1318) rates1319 price1270 (by decide) 225 160
    rfl (by decide) (by decide) rfl (by decide) s
  change (165626:ℤ) ≤ net50 s 1318 at h
  unfold net50 at h
  omega

#print axioms rates1319
#print axioms sites165626
end Align

namespace Geom
variable {s : Strategy} {m K : ℕ}

theorem wide1319 (s : Strategy) : 1319 ≤ widths (burn s 1318) := by
  refine extent80 (b:=997) (c:=1317) s (by decide) (by decide) ?_
  intro z init
  have h := (rates1319 z init).steady (n:=997) (by decide) (by decide)
  unfold excess39 at h
  omega

theorem guards1319 (stop : Contained (play s m)) :
    1319 ≤ (rim (burn s m)).card :=
  (extent_final80 (c:=1317) stop (wide1319 s)).trans (perimeter _)

theorem date1319 (stop : Contained (play s m)) : 1319 ≤ m :=
  (guards1319 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

theorem lastRise1319 (s : Strategy) : 165626 + freed s 1318 ≤ (burn s 1318).card := by
  have l : ¬Contained (play s 1318) := fun h => absurd (date1319 h) (by decide)
  have h := slopes l (by decide : 1318 ≤ 1318)
  have w := sites165626 s
  omega

theorem horizon1329 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K) :
    burn s (3*K-1330) = burn s m ∧ Contained (play s (3*K-1329)) := by
  have g := (guards1319 stop).trans budget
  have h := past84 (c:=1317) (t:=3*K-1330) stop budget (by decide) (wide1319 s) (by omega)
  rw [show 3*K-1329 = 3*K-1330+1 by omega]
  exact h

theorem prefix1319 (A : Finset V) (budget : (rim A).card ≤ K) (enough : 1319 ≤ K) :
    check A = true ↔ ∃ p : Strategy, burn p (3*K-1330) = A :=
  finite84 (c:=1317) A budget (by decide) enough wide1319

theorem checker1319 (A : Finset V) : region84 1319 165626 A = true ↔ check A = true := by
  refine region_exact84 (fun p n stop => ⟨extent_final80 (c:=1317) stop (wide1319 p),?_⟩) A
  have h := lastRise1319 p
  have u := card_le_card (Deadlines.upper stop 1318)
  omega

#print axioms wide1319
#print axioms guards1319
#print axioms date1319
#print axioms lastRise1319
#print axioms horizon1329
#print axioms prefix1319
#print axioms checker1319
end Geom

namespace Screening
variable {s : Strategy} {m : ℕ}
theorem screen1319 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ 1319) : ByDate 1814 := by
  have count := lastRise1319 s
  have mono := card_le_card (burn_mono s (by decide : 1318 ≤ 1319))
  refine short80 (r:=495) stop budget (by decide) ?_
  norm_num
  omega
#print axioms screen1319
end Screening

namespace Bridge
theorem schedule1319 (p : ℕ → Point) (legal : Legal p) :
    (∀ t : ℕ, t < 1318 → ∃ v, v ∈ infected p (t+1) ∧ v ∉ infected p t) ∧
    (∃ S : Finset Point, 165626 ≤ S.card ∧ ∀ x, x ∈ S ↔ x ∈ infected p 1318) := by
  constructor
  · intro t early
    exact change82 (k:=1319) (fun _ _ stop => date1319 stop) legal (by omega)
  have u := lastRise1319 (readPlan p)
  exact sites82 legal (by omega)
#print axioms schedule1319
end Bridge
end Bio.hexagonal_grid_firefighter_one_per_turn
```

## Calendar91.lean

```lean
import Result1319

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset Front Align Load Geom Deadlines

namespace Align
variable {k t : ℕ}

theorem growthMiddle91 (s : Strategy) (le : k ≤ 225) :
    67416 + k*322 + freed s (548+2*k) ≤ (burn s (548+2*k)).card := by
  obtain ⟨z,init,w⟩ := transfer50 s (548+2*k) (by omega)
  have h := middle86 (n:=548+2*k) init (price1270 z init) (rates1319 z init)
    (by decide) (fun i l => (w i l).1) k rfl (by omega) le_rfl
  unfold net50 at h
  omega

theorem growthTail91 (s : Strategy) (le : k ≤ 160) :
    139866 + k*(321-k) + freed s (998+2*k) ≤ (burn s (998+2*k)).card := by
  have h := volume86 (n:=998) (N:=998+2*k) rates1319 price1270 (by decide) 225 k
    rfl (by decide) (by decide) rfl (by omega) s
  change (139866:ℤ) + (k:ℤ)*(1316+3-998-(k:ℤ)) ≤ _ at h
  unfold net50 at h
  have e : ((k*(321-k) : ℕ):ℤ) = (k:ℤ)*(1316+3-(998:ℤ)-k) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : k ≤ 321)]
    push_cast
    ring
  omega

/-- Guaranteed burned area for every date from 548 to 1318 inclusive. -/
def count91 (t : ℕ) : ℕ :=
  if t < 998 then 67416 + ((t-548)/2)*322 + t%2
  else 139866 + ((t-998)/2)*(321-(t-998)/2) + t%2

theorem calendar91 (s : Strategy) (lo : 548 ≤ t) (hi : t ≤ 1318) :
    count91 t + freed s (t-t%2) ≤ (burn s t).card := by
  have inc : (burn s (t-t%2)).card + t%2 ≤ (burn s t).card := by
    by_cases even : t%2 = 0
    · simp [even]
    have live : ¬Contained (play s t) := fun h => by have := date1319 h; omega
    have z := slopes live (Nat.sub_le t (t%2))
    omega
  unfold count91
  split
  · have e := growthMiddle91 (k:=(t-548)/2) s (by omega)
    rw [show 548+2*((t-548)/2) = t-t%2 by omega] at e
    omega
  have e := growthTail91 (k:=(t-998)/2) s (by omega)
  rw [show 998+2*((t-998)/2) = t-t%2 by omega] at e
  omega

#print axioms calendar91
end Align

namespace Geom
variable {A : Finset V} {t : ℕ}

theorem required91 (win : check A = true) (lo : 548 ≤ t) (hi : t ≤ 1318) :
    count91 t ≤ (ball A t).card := by
  obtain ⟨s,m,stop,rfl⟩ := (exact_set A).mp win
  rw [inside_game s (by have := date1319 stop;omega : t ≤ m)]
  exact le_trans (Nat.le_add_right _ _) (calendar91 s lo hi)

#print axioms required91
end Geom

namespace Bridge
theorem scheduleCalendar91 (p : ℕ → Point) (legal : Legal p) (t : ℕ)
    (lo : 548 ≤ t) (hi : t ≤ 1318) :
    ∃ S : Finset Point, count91 t ≤ S.card ∧ ∀ x, x ∈ S ↔ x ∈ infected p t :=
  sites82 legal (le_trans (Nat.le_add_right _ _) (calendar91 (readPlan p) lo hi))

#print axioms scheduleCalendar91
end Bridge
end Bio.hexagonal_grid_firefighter_one_per_turn
```

## Targets91.lean

```lean
import Calendar91

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
open Finset Front Geom

/-- A single successful schedule implies exact attainability at every
    sufficiently large area, with the original region retained. -/
theorem areas91 : OneContainable ↔
    ∃ A : Finset V, ∀ k : ℕ, ∃ B, A ⊆ B ∧ check B = true ∧
      B.card = A.card+k ∧ (rim B).card ≤ (rim A).card+k := by
  rw [certificate_iff]
  constructor
  · rintro ⟨A,h⟩
    exact ⟨A,extension89 h⟩
  rintro ⟨A,g⟩
  obtain ⟨B,_,b,_⟩ := g 0
  exact ⟨B,b⟩

/-- The rim size and the area here are prescribed in separate statements.
    There is no claim that the two prescribed quantities can be chosen jointly. -/
theorem budgets91 : OneContainable ↔
    ∃ L : ℕ, ∀ K ≥ L, ∃ A, Maximal89 A K ∧ (rim A).card = K ∧
      region84 1319 165626 A = true ∧
      (∀ w d, First A w d → 2 ≤ (nbrs w ∩ A).card →
        Delay89 A w d ∧ ∃ j : ℕ, d+3 ≤ j ∧ j+(nbrs w ∩ A).card ≤ K+1 ∧
          j < (due (insert w A) j).card ∧
          j+(nbrs w ∩ A).card ≤ (due A j).card + (pulled89 A w j).card + 1) := by
  rw [Bridge.models]
  constructor
  · rintro ⟨s,m,h⟩
    refine ⟨(rim (burn s m)).card,?_⟩
    intro K fit
    obtain ⟨A,best⟩ := largest89 h fit
    have eq := saturated89 best
    refine ⟨A,best,eq,(checker1319 A).mpr best.1,?_⟩
    intro w d hit two
    have z := burden89 best hit two
    rwa [eq] at z
  rintro ⟨L,g⟩
  obtain ⟨A,best,_⟩ := g L le_rfl
  obtain ⟨s,m,h,_⟩ := (exact_set A).mp best.1
  exact ⟨s,m,h⟩

#print axioms areas91
#print axioms budgets91
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
```

</details>
