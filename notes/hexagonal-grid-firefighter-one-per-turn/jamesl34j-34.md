# No alternating triples before the first split and a surplus of at least 45

Partial progress by jamesl34j using Codex, GPT-6, on [the honeycomb firefighter question](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). **Unrestricted containment remains open.** We prove restrictions on how a hypothetical containment strategy could reach its first split. The main numerical conclusion, `split126`, holds for every strategy that reaches a split and improves 38 to 45. The structural result `consecutive135S` applies at every three-mover step strictly before the first split.

The starting points are the [first slowdown](https://github.com/jamesl34j/left-to-solve-biology/blob/cc5135aeffcea6c9b830d8608338b95e1d37882f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-30.md) and [first threshold](https://github.com/jamesl34j/left-to-solve-biology/blob/75ceb18133e591015de9fc09c59a097f003794f5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-32.md) notes. They build on the reductions and normal forms of retiredrats [#1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), thatoneguy006, PythonProgrammer77, and our earlier height and restart estimates. The collector retains their sources unchanged.

## Statement and notation

Write $H_i(j)$ for the six adjusted heights, $W_i=H_i+H_{\bar i}$ for the three widths, $H=\sum_i H_i$, $q(j)=H(j)-3j$, and $S(j)=q(j)-j$. Step $j$ advances the fire from date $j$ to $j+1$. Count the directions with a height increase as movers. The dates we use, in order, are

* $t$, the first step with just three movers,
* $z$, the step taking some margin $2q-W_i$ from one to zero for the first time, and
* $T$, the first three-mover step that includes an opposite pair (the first split).

A first split forces these earlier events. Up to and including $z$ the margins are positive on dates starting at 1. We prove

1. Two fixed, nonadjacent directions advance on **every** step from $q(z)$ through $z$. Every three-mover set in this interval is identical. More generally every three-mover set before the first split is consecutive, even after the first threshold.
2. At $T$ we have **$H(T)\ge3T+45$**. The proof combines the cost of the earlier three-mover steps with two axis estimates at a single restart.

## Proof guide

### A pair that survives even the intervening dense steps

At a triple before the first split, let $L_j$ be the start of the current run of each mover. If a mover missed on a positive date, insert the latest such missed direction into the complement at its miss. The advancing front does not change. The enlarged set contains an opposite pair, which permits a charge for the other two movers. Removing the inserted direction pays for it too. `Triple116S` gives
$$q(n)+\sum L_j+1+2(\mathrm{rear}_n+\mathrm{spare}_n)\le2n.$$
The earlier gate guarantees a positive-date miss for the first triple. A different triple includes a mover that missed at the first triple.

Write $m_a=2q-W_a$. If an endpoint $a$ of a consecutive triple at $n$ missed at $u<n$, the restart bound gives $q(n)+2(S(u)-S(n))\ge u+1+m_a(u)$. For an alternating triple, take a missed member $\bar d$ with companions $a,e$ neighbouring $d$. Combine the run bound, the two-face projection and speed limits to get
$$q(n)+3(S(u)-S(n))\ge u+3+m_a(u)+m_e(u).$$
Use the last such miss and the next triple. Intervening steps have at least four movers, so $S$ drops by at most one. A drop means the miss was at a triple with all margins at least two, since zero was still ahead. First apply the estimate to alternating triples, then to endpoints of consecutive triples. `Alt128S` and `End128S` give the uninterrupted runs. The fixed pair at $z$ leaves just two choices for a third mover. An alternating triple requires its third direction on earlier triples in the interval, proving the order in `terminal129S`.

### Alternating triples are excluded up to the first split

The next step removes the alternating option entirely, including after the first margin threshold. Write $Q(y)=H_{\rm total}(y)-2y$ and $E_x(y)=Q(y)-\operatorname{span}_y(x)$. Each $E_x$ is nondecreasing before a split. At the first triple $t$, the estimate $H_{\rm total}(t)\ge4t+3$ gives $E_x(t)\ge3$ for every axis.

Suppose an alternating triple occurs at $n$ before a split. Name its directions $a,d,e$, with $d$ the earliest to begin its current uninterrupted run. Let $y$ be the second of the three run-start dates. The one-face estimate charges the other two directions against the population on $d$. Its two neighbors $\bar a,\bar e$ are both stationary at $n$. Using the parity-corrected masses, then shifting the date to $y$, gives
$
2H_d(y)+H_{\bar d}(y)+H_a(y)+H_e(y)+\operatorname{bonus}(d)\le2y+1.
$
Here $d$ advanced without interruption while $a,e$ both began their runs at or after $y$.

For $\theta=H_{\bar a}+H_{\bar e}-H_d$, the estimate says $\theta\ge Q(y)+\operatorname{bonus}(d)-1$. The two neighboring height inequalities give $2\theta\le \operatorname{span}_y(a)+\operatorname{span}_y(e)+2\operatorname{bonus}(d)$. Thus $E_a(y)+E_e(y)\le2$, impossible if $y\ge t$.

If $y<t$, two alternating directions were already running at the first triple. That triple contains both signs, so the third alternating direction was absent. Turning into the alternating triple would require losses by one of the two continuous directions, by Turn110 and the positive angular excess at the first triple.

Consequently all pre-split triples are consecutive. Hold136S gives a quantitative persistence test for their two endpoints without any margin assumption. Two triple dates differing by at most one in surplus have identical movers. For a first margin threshold $z$, Final137S strengthens the preceding result to a single fixed triple on all three-mover dates from $q_z$ through $z$, with its endpoints uninterrupted even across dense dates.

### Paying for the first triple

Orient the earlier gate as in the first-threshold note, with cyclic directions $A,B,G,D,E,C$. At $k$ only $A,E$ are quiet, $D$ pauses at $v$ and $C$ pauses at $w$. Put $\tau_j=(j+1-\beta_C)\bmod 2$ with $\beta_C$ the sign bonus. Carry the joint $C,B$ balance from $v$ while both advance. A pause of $B$ first would put too much on $C$ for its width. Deleting the inactive directions in succession at $k,v,w$ leaves $B,G$ with a joint front of doubled size at least $v+w+4+\tau_v+\tau_w$. Their masses together advance once per step. When one pauses, the other alone must support the balance. In particular both keep moving through $v+w+2$ (`Range115Q`).

`Surplus119Q` gives $q(t)\ge18$ and $q(t)+S(t)+W_i(t)\ge38$ for every axis. The small cases use the parity of $w-v-\tau_v-\tau_w$. At $q(t)=18$ one must have $k=4,w=10,t=14$ and each width is at least $t+2$.

For $q(t)\le21$ the surviving pair forces the consecutive first triple $ABG$. The endpoint restart estimate (`Shield118S`) already charges a large gain if either endpoint misses again before or at $z$. With both held, the earlier forced interruption must have been paid before $t$. `Wing120`, `Clock125` and `Window125` constrain the time available to pay for it. The small surviving case has $k=5$, $q(t)=21$ and $k-H_A(k)=1$.

There is also a recurring payment. Let $L_j=\mathrm{credit}(j)-3$, $R_j=2j+\beta_C-H_A(j)-H_G(j)-H_E(j)$ and $U=R_k+1-R_t$. `safe124O` gives
$$v-k+S(k)+2U+2L_t\le2(q(z)-q(t))$$
in the aligned consecutive case. When the endpoints hold, take disjoint intervals measured by net length $y-t-(q(y)-q(t))$. Each new unit of this length comes from a triple. On an interval of net length $R_t+1-2L_t$, projecting the rest of the front onto each endpoint axis forces payment in the two complementary masses. The payments telescope (`phase123O`). Using three intervals and the endpoint estimates gives `valve126`. If $q(t)\le21$, then either $q(z)\ge q(t)+7$ or $q(t)=21$ and $q(z)\ge24$.

### Combining the two charges

Reorient at $T$ with movers $A,B,D$ where $D=\bar A$ is isolated and $B$ is adjacent to $A$. Put $r=\mathrm{lastIdle}(T,D)$. `before121` puts $z$ strictly before $r$. The surplus and the quantities $S+W_i$ are nondecreasing between the first triple and $r$. Combining the cases above gives the following alternatives at **the same date** (`reserve126`).

| Lower bound for $q(r)$ | Common lower bound $P$ for $S(r)+W_i(r)$ |
|---:|---:|
| 22 | 22 |
| 24 | 20 |
| 26 | 18 |

`balance122` shows that an even common lower bound on just the $A,B$ axes gives $q(T)\ge q(r)+P+1$. The proof splits according to the intervening triple pattern between the two opposite movers' last pauses, using `Spread122` and `Middle122`. Each row gives 45. This is a necessary condition, with no claim that the extremal patterns can occur.

### Which axis pays at a first split

In this last section $t$ denotes the split date $T$ and $R=q-t$. Write the split movers as $a,b,\bar a$ at time $t$. Let $r$ start the current run of $\bar a$ and $u$ start that of $a$. Existing ordering puts the start for $b$ strictly before $r<u$. Thus $b,\bar a$ move throughout the middle interval $[r,u)$. Every triple there must have $\bar c$ between them, since the alternating option is now excluded.

Write $D=q_u-q_r$. If the interval is dense, $D\ge u-r\ge E_c(r)+1$ by the spacing estimate. Otherwise let $y$ be its first triple. The two-face projection in Row50 gives $E_a(y)\le y-r+1$, while the intervening dense dates give $q_y-q_r\ge y-r$. Since $\bar a$ has been moving continuously, the height of $a$ must already have risen by at least $E_a(r)-1$, and $D\ge E_a(r)-1$.

Set $L=\operatorname{credit}_t-3+\operatorname{spare}_t$, $W=H_b(r)+H_{\bar a}(r)-H_{\bar c}(r)$, and let $X$ count missed advances of $\bar c$ on $[r,u)$. Let $F$ count those misses on $[u,t)$ plus advances of $c,\bar b$ over that same final interval. The earlier split and angular inequalities give
$$
R_r + D + 2L + \max(1,2W+2X+F-1) \le 0.
$$
Substitution bounds $2q_r-\operatorname{span}_r(c)$ in the dense case and $2q_r-\operatorname{span}_r(a)$ otherwise. This retains the angular term and the costs of missed advances, and identifies the charged axis from the observed middle interval.

Finally, the price in FinalOverlap103S is $E_c(r)+H_b(r)+H_c(r)-H_a(r)-\operatorname{offset}(t,a)$. Apply the two neighboring height inequalities to $a$ and $\bar c$. The price is at least $(E_a(r)+E_c(r)-2)/2$. Thus twice the advance of $\bar c$ on $[u,t)$ covers $E_a(r)+E_c(r)-2$ plus twice the advances of $c,\bar b$ in the middle interval. Adding the two earlier spacing inequalities gives $2t\ge E_a(r)+5E_c(r)+2L_b$, where $L_b$ is the run start of $b$.
The surplus at the first split date satisfies $2(q_t-q_r)\ge E_a(r)+E_c(r)-2+2\min(E_a(r)-1,E_c(r)+1)$, with the same middle-interval additions.

## Checking the proof

Save the Python block below as `collect34.py` next to `jamesl34j-34.md`. The first command extracts 675 modules, including 95 new ones, from this note and 12 pinned source notes. It verifies their combined source checksum. The second command also compiles them in order with Lean 4.33.1. Put the matching Mathlib and its dependencies on `LEAN_PATH`. Use fresh output directories.

    python3 -I collect34.py jamesl34j-34.md extracted
    python3 -I collect34.py jamesl34j-34.md checked --build all

The build targets are `Split126`, `Terminal129S`, `Pair120S`, `Safe124O`, `Release119S`, `Fixed137S`, `Gain140S`. To build just one target, replace `all` with its name. The new modules in dependency order are `Triple116S`, `Double116S`, `Centre115S`, `One117S`, `Return117S`, `Full118S`, `Shield118S`, `Release119S`, `End117O`, `Wide117O`, `Rent117O`, `Pool117O`, `Fee117O`, `Charge118O`, `Prices118O`, `Right118O`, `Budget118O`, `Reserve118O`, `Deposit115Q`, `Pair115Q`, `Alive115Q`, `Guard115Q`, `Range115Q`, `Both116Q`, `Relay116Q`, `Long116Q`, `Start117Q`, `Compression118Q`, `Wing120`, `Fork120`, `Price121`, `Surplus121`, `Late119Q`, `After119Q`, `Timing119Q`, `Weight119Q`, `Minimum119Q`, `Floor119Q`, `Price123`, `Spread122`, `Middle122`, `Balance122`, `Thick119Q`, `Surplus119Q`, `Clock118Q`, `Early118Q`, `First118Q`, `Split123`, `Narrow124`, `Clock125`, `Window125`, `End126`, `Window119O`, `Rent119O`, `Visit119O`, `Mark119O`, `Price119O`, `Slot119O`, `Series119O`, `Repeat119O`, `Middle120O`, `Gap120O`, `Bill120O`, `Bank121O`, `Minus122O`, `Toll122O`, `Cover122O`, `Support122O`, `Bid123O`, `Both123O`, `Series123O`, `Wings123O`, `Phase123O`, `High124O`, `Safe124O`, `Valve126`, `Split126`, `Last120S`, `Pair120S`, `Lock121S`, `Angle126S`, `After127S`, `Alt128S`, `End128S`, `Terminal129S`, `AltBill130S`, `Barrier134S`, `Mix134S`, `Consecutive135S`, `Hold136S`, `Fixed137S`, `Row138S`, `Split139S`, `Price140S`, `Gain140S`.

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
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/6ab1bf4344a6ed02cea091737e3f75afeb2db6e5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-6.md Delay Gain Costs Close91 Overlap39 Strong39 Sole39 Near39 Far39 FarPlus39 Large39 Seed39 NearPlus39 FinalBounds39 - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/4faa77a15227f71b03d5ee05c51f067a25124b19/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-8.md Joint39 Middle39 Rotation40 Ledger40 Boost40 Coupled135 Pressure40 Hold40 Continuity40 Gather40 Charge40 Reserve40 Fixed40 Quota40 Results40 - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md Station50 Flank50 Recover52 Critical50 Quiet52 Prices52 Calendar52 - - - - - - - - - - - - Surplus54 Timing55 Timing56 - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/016bbad56904ff2c1e97f2c00a7a268fa7daf28f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-19.md Middle60 - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/be9b41f81f13e2a0430eeae38a20a0d31bc5e015/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-21.md Endpoint61 Debit61 Spread61 Prices61 - - - - - - - - - - -
https://raw.githubusercontent.com/retiredrats/left-to-solve-biology/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md Advance Allowance Alternatives Area Blocks Bound BoundaryTest Brick Budget Burst Busy Calendar Certificate CheckedBits CombinedCost Coupled Deadlines Debit Deferred Economy Envelope Equivalence ExactSchedule Exchange Explore External Fare Feasible FiniteMoves Forecast Glyph Grid Guard Horizon InnerArea - JointCost Ledger Legalize Levels Lists Middle Minimum NormalPrefix OneTurn Ordering Oriented OuterArea Packed Patch PeakArea PrefixCut Pressure Profile Queue Readout Reserves Roll Schedules Screen Settled Sharp SiteBounds Slack Spacing Surplus Transfer TwoSides Validation Waves Window Part000 Part001 Part002 Part003 Part004 Part005 Part006 Part007 Part008 Part009 Part010 Part011 Part012 Part013 Part014 Part015 Part016 Part017 Part018 Part019 Part020 Part021 Part022 Part023 Part024 Part025 Part026 Part027 Part028 Part029 Part030 Part031 Part032 Part033 Part034 Part035 Part036 Part037 Part038 Part039 Part040 Part041 Part042 Part043 Part044 Part045 Part046 Part047 Part048 Part049 Part050 Part051 Part052 Part053 Part054 Part055 Part056 Part057 Part058 Part059 Part060 Part061 Part062 Part063 Part064 Part065 Part066 Part067 Part068 Part069 Part070 Part071 Part072 Part073 Part074 Part075 Part076 Part077 Part078 Part079 Part080 Part081 Part082 Part083 Part084 Part085 Part086 Part087 Part088 Part089 Part090 Part091 Part092 Part093 Part094 Part095 Part096 Part097 Part098 Part099 Part100 Part101 Part102 Part103 Part104 Part105 Part106 Part107 Part108 Part109 Part110 Part111 Part112 Accrue Aligned Driven Early - LastWall Levels18 - Projection Rise00_00 Rise01_00 Rise02_00 Rise02_01 Rise02_02 Rise03_00 Rise04_00 Rise04_01 Rise04_02 Rise05_00 Rise05_01 Rise05_02 Rise05_03 Rise05_04 Rise05_05 Rise05_06 Rise05_07 Rise05_08 Rise05_09 Rise05_10 Rise05_11 Rise05_12 Rise05_13 Rise05_14 Rise05_15 Rise05_16 Rise05_17 Rise05_18 Rise05_19 Rise05_20 Rise05_21 Rise05_22 Rise05_23 Rise05_24 Rise05_25 Rise05_26 Rise06_00 Rise06_01 Rise06_02 Rise06_03 Rise06_04 Rise06_05 Rise06_06 Rise06_07 Rise06_08 Rise06_09 Rise06_10 Rise06_11 Rise06_12 Rise06_13 Rise06_14 Rise06_15 Rise06_16 Rise06_17 Rise06_18 Rise07_00 Rise07_01 Rise07_02 Rise07_03 Rise07_04 Rise08_00 Rise08_01 Rise08_02 Rise08_03 Rise08_04 Rise08_05 Rise08_06 Rise08_07 Rise08_08 Rise09_00 Rise10_00 Rise11_00 Rise12_00 Rise13_00 Rise14_00 Rise14_01 Rise14_02 Rise14_03 Rise14_04 Rise14_05 Rise14_06 Rise14_07 Rise14_08 Rise14_09 Rise14_10 Rise14_11 Rise14_12 Rise14_13 Rise14_14 Rise14_15 Rise14_16 Rise15_00 Rise16_00 Rise17_00 Rise18_00 Rise19_00 Rise20_00 Rise20_01 Rise20_02 Rise21_00 Rise22_00 Rise23_00 Rise23_01 Rise23_02 Rise23_03 Rise23_04 Rise23_05 Rise23_06 Rise23_07 Rise23_08 Rise24_00 Rise25_00 Rise26_00 Rise27_00 Rise28_00 Rise29_00 Rise30_00 Rise30_01 Rise30_02 Rise31_00 Rise32_00 Rise33_00 Rise34_00 Rise34_01 Rise34_02 Rise34_03 Rise34_04 Rise34_05 Rise34_06 Rise34_07 Rise34_08 Rise35_00 Rise36_00 Rise37_00 Rise38_00 Rise39_00 Rise40_00 Rise41_00 Rise42_00 RiseCheck RiseChecked Spin - - - - - - - - - - - - - Rebate - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md Terminal72O - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/2ef4ab5841e9cdde06040afe44566e0aa84bc23c/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-29.md Joint92 Exact92
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/cc5135aeffcea6c9b830d8608338b95e1d37882f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-30.md Cross93 Alternate93 First93 Arc93 Sharp93 Clock93 Imbalance93 Fork94 Carrier94 Prism94 Drop94 Flank94 Spine94 Lone94 Wins93O Gap93O Rear94O Delay94 Gate94 Keep95 Last95 Wing95 Axis94O Cross94O Back94O Lateral94O Corner95O Reach95O Short94 Solo95O Fund96O Child96O Birth96O Growth96O Pair96O Series96O Solo96O Price95 Account97O Shadow97O Growth97O Series97O Datum97O Restart97O Burden96 Width96 Skew96 Pin97 Reach97 Quiet95 Outside95 Accrue96 Corner96S Guard96S Turn96S Hold96S Trim96S Return96S Circuit97 Charge98 Cross98 Renew97S Rejoin97S Rush97S Swarm97S Rebound97S Lead98
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/75ceb18133e591015de9fc09c59a097f003794f5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-32.md Succession98S Later98S Switch98S Case98S Transfer98S Fixed99S Private99S Cargo99S Duration99S Lag99S Mark100S Rim100S Height101S Barrier102S Overlap103S Tilt104S Peak106 Carry102S Flip102S Tile102S Alternate103S Freeze103S Threshold106 Reserve107 Short107 Charge107 Debit108Q Corner108Q Tariff108Q Run108Q Barrier108Q Hold110 End111S Keep112S Tail108 Row98O Shadow98O Growth98O Series98O Datum98O Base98O Birth98O Cap98O Initial99O Clip99O Escrow99O Core100O Trigger100O Early100O Path100O Climb100O Grants100O Cascade100O Covered100O Growth100O Series100O Universal100O Path104O Climb104O Grants104O Cascade104O Covered104O Growth104O Series104O Datum104O Reserve101O Datum101O Sharp101O Restricted105O Pair105O Pressure105O Bracket105O Age105O Lag105O State105O Split105O Quiet105O Threshold105O Ceiling105O Price105O Seed105O Cost108 Rim108 Bracket108 Covered107O Strip106O Tall107O Loss107O Bonus107O Growth110O Series110O Radius110O Fresh110O Initial110O Growth107O Series107O Birth107O Anchor106O Datum107O Guard110O Relax111O RelaxAge111O RelaxRig111O Guard111O Relaxed111O Full111Q Rim111Q Stretch110 Price110 Select110 Single112 Apart112 Price112 - Switch113Q Oriented113Q - Unload114Q - - - Middle112S - Center112O Brace112O Finish112O Rebound112O Either113O Both113O Debit114O Limit116O Cost114O Tariff115O Cost116O Pick116O Miss116O Turn116O
local Triple116S Double116S Centre115S One117S Return117S Full118S Shield118S Release119S End117O Wide117O Rent117O Pool117O Fee117O Charge118O Prices118O Right118O Budget118O Reserve118O Deposit115Q Pair115Q Alive115Q Guard115Q Range115Q Both116Q Relay116Q Long116Q Start117Q Compression118Q Wing120 Fork120 Price121 Surplus121 Late119Q After119Q Timing119Q Weight119Q Minimum119Q Floor119Q Price123 Spread122 Middle122 Balance122 Thick119Q Surplus119Q Clock118Q Early118Q First118Q Split123 Narrow124 Clock125 Window125 End126 Window119O Rent119O Visit119O Mark119O Price119O Slot119O Series119O Repeat119O Middle120O Gap120O Bill120O Bank121O Minus122O Toll122O Cover122O Support122O Bid123O Both123O Series123O Wings123O Phase123O High124O Safe124O Valve126 Split126 Last120S Pair120S Lock121S Angle126S After127S Alt128S End128S Terminal129S AltBill130S Barrier134S Mix134S Consecutive135S Hold136S Fixed137S Row138S Split139S Price140S Gain140S"""
roots = "Split126 Terminal129S Pair120S Safe124O Release119S Fixed137S Gain140S".split()
expected = "35d29b992ccbdabcdf706ff0450543d28005f1cef526a0e5df31eddb131bb8e7"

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

## Triple116S.lean

```lean
import Keep112S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y z : ℕ} {j x : D}

/-- If every active direction has its opposite outside the set,
one positive last pause suffices to charge the entire set. Insert
the latest paused direction first. This leaves an opposite pair
for the usual history lemma. -/
theorem renewed116S (s : Strategy) (n : ℕ) (A : Finset D)
    (clear : ∀ i ∈ A, opp i ∉ A)
    (late : ∃ i ∈ A, 0 < pause s n i) :
    3 + ∑ i ∈ A, paid s n i ≤ credit s n (univ \ A) - (rearTotal94O s n:ℤ) := by
  obtain ⟨j,mj,hi⟩ := late
  obtain ⟨i,mi,big⟩ := exists_max_image A (pause s n) ⟨_,mj⟩
  have pos := hi.trans_le (big j mj)
  obtain ⟨lt,off⟩ := (pause_cases s n i).resolve_left (by omega)
  let S := univ \ A
  have out : i ∉ S := fun m => (mem_sdiff.mp m).2 mi
  have right : opp i ∈ S := mem_sdiff.mpr ⟨mem_univ _,clear i mi⟩
  have pre := history94O (c:=i) s n (A.erase i) (insert i S) (by
    intro k m p
    have b := mem_erase.mp m
    exact (mem_insert.mp p).elim b.1 (fun h => (mem_sdiff.mp h).2 b.2))
    (mem_insert_self _ _) (mem_insert_of_mem right)
    (fun k h => big k (mem_erase.mp h).2)
  have eq : front s (pause s n i) S = front s (pause s n i) (insert i S) := by
    apply restricted (subset_insert _ _)
    intro k m a
    exact (mem_insert.mp m).resolve_left (fun g => off (g ▸ a))
  have tail := rearMono94O s S lt.le
  change credit s (pause s n i) S - (rearTotal94O s (pause s n i):ℤ) ≤
    credit s n S - (rearTotal94O s n:ℤ) at tail
  refine le_trans ?_ tail
  unfold credit mass at pre ⊢
  rw [←eq,sum_insert out] at pre
  rw [←add_sum_erase A _ mi]
  unfold paid at pre ⊢
  omega

/-- Simultaneous last-pause payment for a triple of arbitrary shape. -/
theorem triple116S (small : (moves s n).card = 3) (clear : ¬splitAt s n)
    (eq : moves s n = {i,j,x}) (ij : i ≠ j) (ix : i ≠ x) (jx : j ≠ x)
    (pos : 1 ≤ y) (yn : y < n) (off : ¬active s y i) :
    surplusH s n + lastIdle s n i + lastIdle s n j + lastIdle s n x + 1 +
      2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ 2*(n:ℤ) := by
  let A := moves s n
  have apart (k : D) (m : k ∈ A) : opp k ∉ A := fun q =>
    clear ⟨small,k,(mem_filter.mp m).2,(mem_filter.mp q).2⟩
  have late : y ≤ pause s n i := le_max' _ _ (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_range.mpr yn,off⟩))
  have bill := renewed116S s n A apart ⟨i,by unfold A;rw [eq];simp,by omega⟩
  have quiet : front s n (univ \ A) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨b,k,m,w⟩ := mem_filter.mp h
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,active_iff.mpr ⟨p,b,w⟩⟩)
  have m : mass s n (univ \ A) + mass s n A = mass s n univ := sum_sdiff (subset_univ _)
  let f := fun a : D => 2*M s n a + 1 - bonus a - H s n a
  have h : (∑ k ∈ A, f k) ≤ ∑ k : D, f k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro k _ _
      unfold f
      have := bonus_upper s n k
      omega)
  have val : (∑ k : D, f k) = 2 * mass s n univ + 3 - high s n := by
    unfold f high mass
    rw [six,six,six]
    simp [bonus]
    ring
  rw [val] at h
  unfold credit at bill
  rw [quiet,card_empty] at bill
  have p1 := lower_bill s n i
  have p2 := lower_bill s n j
  have p3 := lower_bill s n x
  have g1 := idle_run s n i
  have g2 := idle_run s n j
  have g3 := idle_run s n x
  have mt : mass s n A = M s n i + (M s n j + M s n x) := by
    simp [mass,A,eq,ij,ix,jx]
  rw [mt] at m
  simp only [A,eq,sum_insert,not_false_eq_true,mem_insert,mem_singleton,ij,ix,jx,
    or_self,sum_singleton,f] at h bill m
  unfold surplusH spare94
  omega

#print axioms triple116S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Double116S.lean

```lean
import Triple116S
import Tile102S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y : ℕ} {j x : D}

/-- Two restarts among the next triple require at least a doubling
of the surplus, even when the two triples are not consecutive arcs. -/
theorem double116S (small : (moves s n).card = 3) (clear : ¬splitAt s n)
    (ai : active s n i) (aj : active s n j) (ne : i ≠ j)
    (pos : 1 ≤ y) (yu : y ≤ u) (un : u < n) (_yv : y ≤ v) (vn : v < n)
    (rise : high s y - 4*(y:ℤ) ≤ high s n - 4*(n:ℤ)+1)
    (off : ¬active s u i) (other : ¬active s v j) :
    2*surplusH s y + ((u:ℤ)-y) + ((v:ℤ)-y) + 1 +
      2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ surplusH s n ∧
    u + surplusH s y + ((v:ℤ)-y) + 2 +
      2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ (n:ℤ) := by
  obtain ⟨x,mx,nx⟩ : ∃ x ∈ moves s n, x ∉ ({i,j} : Finset D) := by
    by_contra! fail
    have ht := card_le_card (show moves s n ⊆ ({i,j} : Finset D) from fun k m => fail k m)
    simp [small,ne] at ht
  have ix : i ≠ x := fun h => nx (by simp [h])
  have jx : j ≠ x := fun h => nx (by simp [h])
  have eq := precise102S small ai aj (mem_filter.mp mx).2 (by simp [ne,ix,jx])
  have bill := triple116S small clear eq ne ix jx (pos.trans yu) un off
  have li : u < lastIdle s n i := by
    by_contra! h
    exact off ((idle_bounds s n i).2.2 _ h un)
  have lj : v < lastIdle s n j := by
    by_contra! h
    exact other ((idle_bounds s n j).2.2 _ h vn)
  unfold surplusH at bill ⊢
  omega

/-- Under a smaller budget, one restarted axis leaves both other
axes uninterrupted, with the same direction as before. -/
theorem persist116S (small : (moves s n).card = 3) (clear : ¬splitAt s n)
    (pos : 1 ≤ y) (yn : y < n)
    (rise : high s y - 4*(y:ℤ) ≤ high s n - 4*(n:ℤ)+1)
    (low : surplusH s n ≤ 2*surplusH s y + 2*((rearTotal94O s n:ℤ) + spare94 s n))
    (lost : ¬active s y (opp a)) (yu : y < u) (un : u ≤ n) (off : ¬active s u a)
    (apart : a ≠ i ∧ a ≠ opp i ∧ opp a ≠ i ∧ opp a ≠ opp i)
    (old : ¬active s y (opp i)) :
    ∀ v, y ≤ v → v ≤ n → active s v i := by
  obtain ⟨j,r,aj,yr,rn,miss,ji,jo⟩ : ∃ j r, active s n j ∧ y ≤ r ∧ r < n ∧
      ¬active s r j ∧ j ≠ i ∧ j ≠ opp i := by
    rcases axis_present small clear a with z|z
    · exact ⟨a,u,z,yu.le,lt_of_le_of_ne un (fun h => off (h ▸ z)),off,apart.1,apart.2.1⟩
    exact ⟨opp a,y,z,le_rfl,yn,lost,apart.2.2.1,apart.2.2.2⟩
  have ai := (axis_present small clear i).resolve_right (fun bad => by
    have z := (double116S small clear aj bad jo pos yr rn le_rfl yn rise miss old).1
    omega)
  intro v yv vn
  rcases vn.eq_or_lt with rfl|lt
  · exact ai
  by_contra offi
  have z := (double116S small clear aj ai ji pos yr rn yv lt rise miss offi).1
  omega

#print axioms persist116S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Centre115S.lean

```lean
import Keep112S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y : ℕ}

/-- A change to an alternating triple retaining only the old centre
charges its losses of height to the width of the old triple. -/
theorem centrePrice115S (h : sides d a e) (start : moves s y = {a,d,e})
    (yn : y ≤ n) (last : moves s n = {d,opp a,opp e}) :
    high s y - 2*(y:ℤ) + H s y d - H s y a - H s y e +
        2*loss94 s y n + bonus d ≤
      2*((n:ℤ) - y + H s y d - H s n d) := by
  let S : Finset D := {opp d,opp a,opp e}
  have ne : opp d ≠ opp a ∧ opp d ≠ opp e ∧ opp a ≠ opp e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have bill := bankMiss102S (s:=s) (S:=S) yn (by
    intro j m hit
    have live : j ∈ moves s y := mem_filter.mpr ⟨mem_univ _,hit⟩
    rw [start] at live
    unfold S at m
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert m live <;>
      fin_cases d <;> fin_cases j <;> decide)
  have align : front s n (univ \ S) ⊆ front s n {d} := by
    intro p m
    obtain ⟨past,j,mj,go⟩ := mem_filter.mp m
    have keep := (mem_sdiff.mp mj).2
    have on : j ∈ moves s n := mem_filter.mpr ⟨mem_univ _,active_iff.mpr ⟨p,past,go⟩⟩
    rw [last,mem_insert,mem_insert,mem_singleton] at on
    refine mem_filter.mpr ⟨past,j,mem_singleton.mpr ?_,go⟩
    rcases on with e|e|e
    · exact e
    · exact (keep (by simp [S,e])).elim
    exact (keep (by simp [S,e])).elim
  have now (j) : active s n j ↔ j=d ∨ j=opp a ∨ j=opp e := by
    have eq : active s n j ↔ j ∈ moves s n := by simp [moves]
    rw [eq,last,mem_insert,mem_insert,mem_singleton]
  have off : ¬active s n a ∧ ¬active s n e := by
    rw [now,now]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have num := card_le_card align
  have cap := faceWidth94 s n h
  have ma := bonus_upper s y (opp a)
  have md := bonus_upper s y (opp d)
  have me := bonus_upper s y (opp e)
  have a0 := bonus_upper s n a
  have e0 := bonus_upper s n e
  have d0 := active_mass ((now d).mpr (.inl rfl))
  have sm (n) : mass s n S = M s n (opp d) + (M s n (opp a) + M s n (opp e)) := by
    simp [mass,S,ne]
  rw [side_mass s n h,sm,sm] at bill
  obtain ⟨ba,be,bd,bc,bg,sign⟩ := sign_pattern h
  rw [side_high s y h]
  unfold active at off
  rcases sign with z|z <;> rw [z] at d0 cap ⊢ <;> omega

/-- A new endpoint after a dense gap must have run for at least
its old off-axis excess. -/
theorem renewPrice115S (h : sides a b c) (yn : y < n)
    (off : ¬active s y a) (last : moves s n = {a,b,opp c})
    (rise : high s y - 4*(y:ℤ) ≤ high s n - 4*(n:ℤ) + 1) :
    extra s y a + 2*loss94 s y n ≤ (n:ℤ) - y := by
  have pay := delay94 h yn off last
  unfold extra
  unfold span at pay
  omega

#print axioms centrePrice115S
#print axioms renewPrice115S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## One117S.lean

```lean
import Double116S
import Centre115S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y : ℕ}

/-- When an endpoint is lost and its two companions keep moving,
returning to the original three costs twice the off-axis excess.
Keeping the opposite endpoint costs at least the excess once. -/
theorem one117S (h : sides a b c) (eq : moves s y = {a,b,opp c})
    (yu : y < u) (un : u ≤ n) (off : ¬active s u a)
    (small : (moves s n).card = 3) (clear : ¬splitAt s n)
    (rise : high s y - 4*(y:ℤ) ≤ high s n - 4*(n:ℤ)+1)
    (run : ∀ v, y ≤ v → v ≤ n → active s v b ∧ active s v (opp c)) :
    extra s y a + 2*loss94 s y n ≤ (n:ℤ) - y ∧
    (active s n a → 2*extra s y a + 2*loss94 s y n ≤ (n:ℤ) - y) := by
  have yn := yu.trans_le un
  have last := run n yn.le le_rfl
  have lost : ¬active s y (opp a) := by
    intro act
    have m : opp a ∈ moves s y := mem_filter.mpr ⟨mem_univ _,act⟩
    rw [eq] at m
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert m <;> fin_cases a <;> decide
  by_cases on : active s n a
  · have final := precise102S small on last.1 last.2 (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide)
    have lt : u < n := lt_of_le_of_ne un (fun z => off (z ▸ on))
    have same := delay94 h lt off final
    have bill := (endLoss111S h eq yu
      (fun j l r => (run j l (r.le.trans un)).2) off).1
    have live := height_run yu.le (fun j l r => (run j l (r.le.trans un)).1)
    have top := rate_from s (opp a) (show y+1 ≤ u+1 by omega)
    have cap := rate_from s (opp a) (show y+1 ≤ u by omega)
    have adv := rate_from s a yu.le
    have miss := positiveLoss96 s y u
    have res := rearMono94O s univ yu.le
    change credit s y univ - (rearTotal94O s y:ℤ) ≤
      credit s u univ - (rearTotal94O s u:ℤ) at res
    unfold active at lost
    unfold span loss94 at same
    unfold loss94 at miss
    unfold extra loss94 at bill ⊢
    omega
  have rel : sides (opp a) (opp c) (opp b) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have now := (axis_present small clear a).resolve_left on
  have final := precise102S small now last.2 last.1 (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide)
  have bill := renewPrice115S rel yn lost (by rw [(opp_facts _).2,final]) rise
  unfold extra at bill ⊢
  rw [(opp_facts _).2] at bill
  exact ⟨by omega,fun z => (on z).elim⟩

#print axioms one117S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Return117S.lean

```lean
import One117S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y : ℕ}

/-- At the next three-mover step after an endpoint is lost, either
the surplus has more than doubled or the two companion directions have
both advanced without a break. In the latter case a return to the old
triple pays twice the off-axis excess. -/
theorem return117S (h : sides a b c) (eq : moves s y = {a,b,opp c})
    (pos : 1 ≤ y) (yu : y < u) (un : u ≤ n) (off : ¬active s u a)
    (small : (moves s n).card = 3) (clear : ¬splitAt s n)
    (gap : ∀ j, y < j → j < n → 4 ≤ (moves s j).card) :
    2 * surplusH s y + 1 + 2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ surplusH s n ∨
    ((∀ v, y ≤ v → v ≤ n → active s v b ∧ active s v (opp c)) ∧
      extra s y a + 2*loss94 s y n ≤ surplusH s n - surplusH s y + 1 ∧
      (active s n a → 2*extra s y a + 2*loss94 s y n ≤ surplusH s n - surplusH s y + 1)) := by
  have yn := yu.trans_le un
  have rise : high s y - 4*(y:ℤ) ≤ high s n - 4*(n:ℤ) + 1 := by
    have dense := over_span (s:=s) (show y+1 ≤ n by omega) 4 (fun j l r => gap j l r)
    have step := high_step s y
    have three : (moves s y).card = 3 := by
      rw [eq]
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
    omega
  have absent (i : D) (m : i ∉ ({a,b,opp c} : Finset D)) : ¬active s y i := by
    intro act
    apply m
    rw [←eq]
    exact mem_filter.mpr ⟨mem_univ _,act⟩
  have quiet : ¬active s y (opp a) ∧ ¬active s y (opp b) ∧ ¬active s y (opp (opp c)) := by
    refine ⟨absent _ ?_,absent _ ?_,absent _ ?_⟩ <;>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  apply or_iff_not_imp_left.mpr
  intro low
  have hold {i : D} := persist116S (i:=i) small clear pos yn rise (by omega) quiet.1 yu un off
  have run (v : ℕ) (l : y ≤ v) (r : v ≤ n) : active s v b ∧ active s v (opp c) := by
    refine ⟨hold (i:=b) ?_ quiet.2.1 v l r,hold (i:=opp c) ?_ quiet.2.2 v l r⟩ <;>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  obtain ⟨p,q⟩ := one117S h eq yu un off small clear rise run
  refine ⟨run,?_,?_⟩
  · unfold surplusH
    omega
  intro on
  have cost := q on
  unfold surplusH
  omega

#print axioms return117S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Full118S.lean

```lean
import Return117S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y z : ℕ}

/-- A first endpoint loss debits at least the *full* original off-axis
excess minus one against new surplus. No restriction on the shape of
the next triple is needed. -/
theorem full118S (h : sides a b c) (eq : moves s y = {a,b,opp c})
    (prior : priorFour93 s t) (ty : t ≤ y) (pos : 1 ≤ y)
    (yu : y < u) (uz : u ≤ z) (off : ¬active s u a)
    (dense : ∀ j, y < j → j < u → 4 ≤ (moves s j).card)
    (clear : ∀ j ≤ z, ¬splitAt s j) (small : (moves s z).card = 3) :
    ∃ n, u ≤ n ∧ n ≤ z ∧ (moves s n).card = 3 ∧
      (∀ j, y < j → j < n → 4 ≤ (moves s j).card) ∧
      extra s t a + 2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ surplusH s n - surplusH s y + 1 ∧
      extra s t a + 2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ surplusH s z - surplusH s t + 1 := by
  classical
  have hit : ∃ j, u ≤ j ∧ (moves s j).card = 3 := ⟨z,uz,small⟩
  let n := Nat.find hit
  obtain ⟨un,three⟩ : u ≤ n ∧ (moves s n).card = 3 := Nat.find_spec hit
  have nz : n ≤ z := Nat.find_min' hit ⟨uz,small⟩
  have gap (j) (yj : y < j) (jn : j < n) : 4 ≤ (moves s j).card := by
    rcases lt_or_ge j u with ju|uj
    · exact dense j yj ju
    have prev := before_split s j (fun k l => clear k (by omega))
    by_contra! bad
    exact Nat.find_min hit jn ⟨uj,by omega⟩
  have q (k l : ℕ) (kl : k ≤ l) (lz : l ≤ z) : surplusH s k ≤ surplusH s l := by
    have gain := over_span (s:=s) kl 3
      (fun j _ r => before_split s j (fun i l => clear i (by omega)))
    unfold surplusH
    omega
  have gain := q _ _ ty (by omega)
  have after := q _ _ nz le_rfl
  have floor := lossFloor94 s y n
  have ex : extra s t a ≤ extra s y a := by
    have axes := other_axes s a ty (fun k l => clear k (by omega))
    unfold extra
    omega
  have cap : extra s t a ≤ surplusH s t := by
    have width := width96 prior a
    unfold span at width
    unfold extra surplusH
    omega
  refine ⟨n,un,nz,three,gap,?_⟩
  rcases return117S h eq pos yu un off three (clear n nz) gap with p|⟨_,p,_⟩ <;> omega

#print axioms full118S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Shield118S.lean

```lean
import Full118S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem endpoint118S (side : sides d a e) (eq : moves s t = {a,d,e})
    (early : priorFour93 s t) (tu : t < u) (pos : 1 ≤ t)
    (pair : ∀ j, t ≤ j → j < u → active s j a ∧ active s j e)
    (miss : ¬active s u a) (un : u ≤ n) (clear : ∀ j ≤ n, ¬splitAt s j)
    (small : (moves s n).card = 3) :
    extra s t a + 2*(rearTotal94O s t:ℤ) ≤ surplusH s n - surplusH s t + 1 := by
  have rel : sides a d (opp e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨k,tk,ku,start,dense,_⟩ := endPrice111S rel (s:=s) (by rw [(opp_facts e).2,eq]) early tu
    (fun i h => clear i (h.le.trans un)) (by rw [(opp_facts e).2];exact pair) miss
  obtain ⟨r,ur,_,_,_,_,bill⟩ := full118S rel start early tk (pos.trans tk) ku un miss dense clear small
  have mono : rearTotal94O s t ≤ rearTotal94O s r :=
    sum_le_sum_of_subset_of_nonneg (range_mono (tu.le.trans ur)) (fun _ _ _ => Nat.zero_le _)
  have spare := sparePos94 s r
  omega

/-- Below the full off-axis budget, both endpoints advance continuously
through every three-mover date, even across intervening dense steps. -/
theorem shield118S (side : sides d a e) (eq : moves s t = {a,d,e})
    (early : priorFour93 s t) (pos : 1 ≤ t)
    (clear : ∀ j ≤ n, ¬splitAt s j) (small : (moves s n).card = 3)
    (budget : surplusH s n - surplusH s t + 1 <
      min (extra s t a) (extra s t e) + 2*(rearTotal94O s t:ℤ)) :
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
  by_cases on : active s u a
  · have rel : sides d e a :=
      side.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)
    have flip : moves s t = {e,d,a} := by rw [eq];ext;simp;tauto
    have price := endpoint118S rel flip early start pos (fun i l r => (pair i l r).symm)
      (fun w => loss ⟨on,w⟩) un clear small
    omega
  have price := endpoint118S side eq early start pos pair on un clear small
  omega

#print axioms shield118S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Release119S.lean

```lean
import Shield118S
import Turn116O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w z : ℕ}

/-- When the returning endpoint and the single direction survive to
the first triple, both the subsequent surplus and the time to a first
vanishing margin are bounded below by their full endpoint bill. -/
theorem release119S (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (tz : t ≤ z)
    (held : ∀ j, v < j → j ≤ t → active s j a ∧ active s j (opp d)) :
    min (extra s t a) (extra s t (opp d)) + 2*(rearTotal94O s t:ℤ) ≤
      surplusH s z - surplusH s t + 1 ∧
    lag107 s t i + min (lag107 s t a) (lag107 s t (opp d)) +
      3*(high s t - 4*(t:ℤ)) + 2*(rearTotal94O s t:ℤ) - 2 ≤ (z:ℤ)-t := by
  have g := tr.old.gate
  have vt : v < t := by have := tr.old.gap;have := tr.old.endLt;omega
  have pos : 1 ≤ t := by omega
  have start : moves s t = {a,opp e,opp d} := by
    apply g.final.resolve_right
    intro alt
    have hit : opp d ∈ moves s t := mem_filter.mpr ⟨mem_univ _,(held t vt le_rfl).2⟩
    rw [alt] at hit
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have side : sides (opp e) a (opp d) := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨j,vj,jz,off⟩ := turn116O p tr tz
  have jt : t < j := by
    by_contra! bad
    exact off.elim (fun h => h (held j vj bad).1) (fun h => h (held j vj bad).2)
  have price : min (extra s t a) (extra s t (opp d)) + 2*(rearTotal94O s t:ℤ) ≤
      surplusH s z - surplusH s t + 1 := by
    by_contra! low
    have keep := shield118S side start g.prior pos p.clean p.triple low j jt.le jz
    exact off.elim (fun h => h keep.1) (fun h => h keep.2)
  refine ⟨price,?_⟩
  have delay := clock107 p tz
  unfold extra at price
  unfold lag107 span at delay ⊢
  omega

#print axioms release119S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## End117O.lean

```lean
import Tariff115O
import Guard111O
import Private99S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}


theorem private117O (h : sides d a e) (eq : moves s t = {a,opp e,opp d}) :
    2*((front s t univ).card:ℤ) ≤
      2*((front s t {a}).card:ℤ) + H s t a + H s t (opp a) + 1 := by
  have live : active s t a := (mem_filter.mp (show a ∈ moves s t by rw [eq];simp)).2
  have off : ¬active s t (opp a) := by
    intro act
    have m : opp a ∈ moves s t := mem_filter.mpr ⟨mem_univ _,act⟩
    rw [eq] at m
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert m <;> decide
  have side : sides (opp d) (opp e) (opp a) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := privatePair99S side (w:=t) (s:=s) (by rw [(opp_facts a).2]; exact live)
  rw [(opp_facts a).2] at cap
  unfold active at off
  have sub : front s t univ ⊆ front s t {a} ∪
      (front s t {opp d,opp e} \ front s t {a}) := by
    intro p mp
    by_cases found : p ∈ front s t {a}
    · exact mem_union_left _ found
    obtain ⟨m,i,_,pi⟩ := mem_filter.mp mp
    have move : i ∈ moves s t := mem_filter.mpr ⟨mem_univ _,active_iff.mpr ⟨p,m,pi⟩⟩
    rw [eq,mem_insert,mem_insert,mem_singleton] at move
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,i,?_,pi⟩,found⟩)
    rcases move with rfl|rfl|rfl
    · exact False.elim (found (mem_filter.mpr ⟨m,i,mem_singleton_self _,pi⟩))
    · simp
    simp
  have bound := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem end117O (h : sides d a e) (eq : moves s t = {a,opp e,opp d}) :
    H s t (opp d) + H s t (opp e) + 2*M s t d + 2*M s t e - 2*(t:ℤ) +
        2*(credit s t univ - 3 + spare94 s t) + 2 + bonus d +
        (1-2*bonus d)*((t:ℤ)%2) ≤ 2*((front s t {a}).card:ℤ) := by
  have live (i : D) (m : i ∈ ({a,opp e,opp d}:Finset D)) : active s t i :=
    (mem_filter.mp (show i ∈ moves s t by rw [eq]; exact m)).2
  have cap := private117O h eq
  have x := active_mass (live a (by simp))
  have z := active_mass (live (opp d) (by simp))
  have p := active_mass (live (opp e) (by simp))
  have w := bonus_upper s t (opp a)
  obtain ⟨ba,_,bg,bd,bb,alt⟩ := sign_pattern h
  rw [ba] at x
  rw [bg] at z
  rw [bb] at p
  rw [bd] at w
  unfold credit spare94
  rw [side_mass s t h]
  rcases alt with b|b <;> rw [b] at x z p w ⊢ <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Wide117O.lean

```lean
import End117O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {z : ℕ} {i : D}

theorem pay117O (f : Hold110 s t z d a e) (ty : t ≤ n) (yz : n ≤ z) :
    H s n d - H s t d ≤ surplusH s n - surplusH s t := by
  induction n,ty using Nat.le_induction with
  | base => omega
  | succ j tj ih =>
    have prev := ih (by omega)
    have count := before_split s j (fun k l => f.clear k (by omega))
    have rise := high_step s j
    have x := height_change s j d
    change H s (j+1) d - _ ≤ surplusH s (j+1) - _
    unfold surplusH at prev ⊢
    rcases count.eq_or_lt with w|w
    · have off : ¬active s j d := by
        intro bad
        have hit : d ∈ moves s j := mem_filter.mpr ⟨mem_univ _,bad⟩
        rw [stable110 f tj (by omega) w.symm] at hit
        rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
      unfold active at off
      omega
    omega

theorem wide117O (p : Threshold106 s z i) (f : Hold110 s t z d a e) :
    ¬Short97O s t z a (opp e) d := by
  intro short
  have lo := end117O f.hint f.start
  have cap := pay117O f f.order le_rfl
  have fee := clock107 p f.order
  have rise := height_change s z d
  have thin := scoreLag115O s t f.hint i
  have sm : (moves s t).card = 3 := by
    rw [f.start]
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have big := firstThree101S f.early (by omega)
  have x := bonus_upper s t d
  have y := bonus_upper s t e
  have act := (f.pair t le_rfl f.order).1
  have upper := height_change s t (opp e)
  have bank := bank93 s t
  have spare := sparePos94 s t
  have sg : sgn a = 2*bonus a - 1 := by fin_cases a <;> decide
  obtain ⟨ba,be,_,_,_,alt⟩ := sign_pattern f.hint
  unfold active at act
  unfold score94 at thin
  unfold Short97O at short
  rw [sg,ba] at short
  rw [be] at y
  rcases alt with h|h <;> rw [h] at short lo x y thin <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rent117O.lean

```lean
import Wide117O
import Bracket105O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {z : ℕ} {i : D}

theorem idle117O (s : Strategy) (k : ℕ) (d : D) :
    lastIdle s k d = 0 ∨ ¬active s (lastIdle s k d-1) d := by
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
  exact born

theorem rent117O (p : Threshold106 s z i) (f : Hold110 s t z d a e) :
    H s t (opp d) + H s t (opp e) + 2*M s t e +
      2*max 1 (M s (lastIdle s t a) d) + 2*spare94 s t + bonus d +
      (1-2*bonus d)*((t:ℤ)%2) ≤ 2*(t:ℤ) + 4 +
      2*(M s z d - M s t d + credit s z univ - credit s t univ) := by
  have side : sides a (opp e) d := by
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨atT,_,run⟩ := idle_bounds s t a
  have onA (j : ℕ) (l : lastIdle s t a ≤ j) (m : j ≤ t) : active s j a := by
    rcases m.eq_or_lt with rfl|lt
    · exact (f.pair _ le_rfl f.order).1
    exact run j l lt
  have upper := (runFifth105O side atT f.order (idle117O s t a) onA).resolve_right (wide117O p f)
  have lower := end117O f.hint f.start
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pool117O.lean

```lean
import Rent117O
import Barrier102S
import Rim111Q
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem score117O (g : Gate94 s k t d a e) (eq : moves s t = {a,opp e,opp d}) :
    score94 s t d a e ≤ score94 s k d a e + 1 := by
  have gap := g.gap
  have step (j : ℕ) (l : k+1 ≤ j) (m : j < t) :
      score94 s j d a e ≤ score94 s k d a e + 1 := by
    induction j,l using Nat.le_induction with
    | base =>
      have live := g.old.single
      have ma := height_mono s a (show k ≤ k+1 by omega)
      have me := height_mono s e (show k ≤ k+1 by omega)
      unfold active at live
      unfold score94
      omega
    | succ j kj ih =>
      have low := ih (by omega)
      have hi := g.slope j kj m
      exact hi.trans low
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have side : sides a (opp e) d := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨x,y⟩ := bothEnds102S side eq (fun j h sp => by
    have c := g.prior j h
    have l := sp.1
    omega)
  have me := height_mono s e (show n ≤ n+1 by omega)
  have prev := step n (by omega) (by omega)
  unfold active at x y
  change score94 s (n+1) d a e ≤ _
  unfold score94 at prev ⊢
  omega

theorem pool117O (p : Threshold106 s z i) (f : Hold110 s t z d a e)
    (g : Gate94 s k t d a e) :
    2*(credit s z univ - 3) + (H s z e - H s t e) ≤ score94 s k d a e + 1 := by
  have cap := massEnd100S f.hint (stable110 f f.order le_rfl p.triple)
  have x := height_run (s:=s) (d:=a) f.order (fun i l r => (f.pair i l r.le).1)
  have y := height_run (s:=s) (d:=opp d) f.order (fun i l r => (f.pair i l r.le).2)
  have q := tax93 s z d
  have r := tax93 s z (opp a)
  have top := bonus_upper s z e
  have bg := (sign_pattern f.hint).2.1
  have n := sparePos94 s z
  have h := score117O g f.start
  unfold score94 at h ⊢
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fee117O.lean

```lean
import Pool117O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

set_option maxHeartbeats 800000 in
theorem fee117O (p : Threshold106 s z i) (f : Hold110 s t z d a e)
    (g : Gate94 s k t d a e) :
    (H s (lastIdle s t a) d - H s k d) +
      ((t:ℤ)-k+H s k a-H s t a-1) + (H s z e-H s t e) +
      2*spare94 s t + 2*(credit s t univ-3) + (high s k-4*(k:ℤ)-1) ≤
      4 + 2*(M s z d-M s t d) + ((t:ℤ)-k+H s k (opp e)-H s t (opp e)) := by
  have rent := rent117O p f
  have pool := pool117O p f g
  have step := score117O g f.start
  have gap := g.gap
  have rim := rim111Q g.old (fun j h => g.prior j (by omega))
  have er : 2*M s k e - bonus e ≤ H s k e := short_step s k e
  have m := bonus_upper s t e
  have r := bonus_upper s (lastIdle s t a) d
  have be := (sign_pattern f.hint).2.1
  have bd := (sign_pattern f.hint).2.2.2.2.2
  rw [side_high s k f.hint]
  unfold score94 at pool step
  rcases bd with b|b <;> rw [b] at rent <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Charge118O.lean

```lean
import Fee117O
import Miss116O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

/-- Total number of missed steps on a support from k to t. -/
noncomputable def gap118O (s : Strategy) (k t : ℕ) (a : D) : ℤ :=
  (t:ℤ)-k + H s k a - H s t a

/-- The amount by which the opening score of the relevant three
directions has declined before the first triple. -/
noncomputable def used118O (s : Strategy) (k t : ℕ) (d a e : D) : ℤ :=
  score94 s k d a e + 1 - score94 s t d a e

theorem endCredit118O (p : Threshold106 s z i) (f : Hold110 s t z d a e) :
    2*(credit s z univ - 3) + (H s z e - H s t e) ≤ score94 s t d a e := by
  have cap := massEnd100S f.hint (stable110 f f.order le_rfl p.triple)
  have x := height_run (s:=s) (d:=a) f.order (fun i l r => (f.pair i l r.le).1)
  have y := height_run (s:=s) (d:=opp d) f.order (fun i l r => (f.pair i l r.le).2)
  have q := tax93 s z d
  have r := tax93 s z (opp a)
  have top := bonus_upper s z e
  have bg := (sign_pattern f.hint).2.1
  have n := sparePos94 s z
  unfold score94
  omega

set_option maxHeartbeats 800000 in
theorem charge118O (p : Threshold106 s z i) (f : Hold110 s t z d a e) (k : ℕ) :
    (H s (lastIdle s t a) d - H s k d) + gap118O s k t a +
      2*used118O s k t d a e + (H s z e-H s t e) +
      2*spare94 s t + 2*(credit s t univ-3) + (high s k-4*(k:ℤ)) +
      (H s k (opp d) + H s k e - H s k (opp a) - bonus d) ≤
      7 + 2*(M s z d-M s t d) + gap118O s k t (opp e) := by
  have rent := rent117O p f
  have pool := endCredit118O p f
  have m := bonus_upper s t e
  have r := bonus_upper s (lastIdle s t a) d
  have be := (sign_pattern f.hint).2.1
  have bd := (sign_pattern f.hint).2.2.2.2.2
  rw [side_high s k f.hint]
  unfold gap118O used118O
  unfold score94 at pool ⊢
  rcases bd with b|b <;> rw [b] at rent <;> omega

theorem shift118O (f : Hold110 s t z d a e) : Hold110 s t z (opp a) (opp d) e := by
  have g : sides (opp a) (opp d) e := by
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  refine ⟨f.early,f.order,g,?_,?_,f.clear⟩
  · rw [f.start,(opp_facts a).2]
    ext; simp; tauto
  rw [(opp_facts a).2]
  exact fun j l u => (f.pair j l u).symm

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Prices118O.lean

```lean
import Charge118O
import Age105O
import Rim111Q
import Height101S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

noncomputable def base118O (s : Strategy) (k t z : ℕ) (d a e : D) : ℤ :=
  2*used118O s k t d a e + (H s z e-H s t e) +
  2*spare94 s t + 2*(credit s t univ-3) + (high s k-4*(k:ℤ))

theorem rim118O (tr : Transfer98S s k v r w t d a e a e) :
    1 ≤ H s k (opp d) + H s k e - H s k (opp a) - bonus d ∧
    3 + 2*(credit s t univ-3) ≤ H s k a + H s k e - H s k d - bonus d := by
  have rb := tr.old
  have kv := rb.start
  have vr := rb.gap
  have rw := tr.order
  have wt := tr.before
  have g := rb.gate
  have m := rim111Q g.old (fun j h => g.prior j (by omega))
  have prior := spanAdvance105O g kv (by omega) rb.held
    (rb.quiet _ le_rfl (by omega)) (tr.three _ kv.le (by omega)).2.1
  have lim : 2*M s k e - bonus e ≤ H s k e := short_step s k e
  have be := (sign_pattern g.old.shape).2.1
  unfold span at prior
  constructor <;> omega

theorem left118O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (on : gap118O s k t (opp d) = 0) :
    (v:ℤ)-k + base118O s k t z d a e ≤
    2*(M s z d-M s t d) + gap118O s k t (opp e) := by
  have kv := tr.old.start
  have vr := tr.old.gap
  have rw := (oriented113Q tr).2.2.1
  have wt := tr.before
  have g := tr.old.gate
  have old := g.old.leftOff
  unfold active at old
  have self := height_change s k a
  have first := rate_from s (opp d) (show k ≤ v+1 by omega)
  have next := rate_from s a (show k+1 ≤ v+1 by omega)
  have cost := miss116O p tr f
  have ht := (idle_bounds s t a).1
  have run := uninterrupted (s:=s) (d:=a) le_rfl ht
  have late : v+3 ≤ lastIdle s t a := by
    unfold gap118O at on
    rcases le_total (v+1) (lastIdle s t a) with h|h
    · have lim := height_mono s a h
      omega
    have lim := uninterrupted h (show v+1 ≤ t by omega)
    omega
  have advance := height_run (s:=s) (d:=d) (show k ≤ v+3 by omega)
    (fun j l u => (tr.three j l (by omega)).1)
  have later := height_mono s d late
  have lim := (rim118O tr).1
  have fee := charge118O p f k
  unfold base118O
  unfold gap118O at fee on ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Right118O.lean

```lean
import Prices118O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem right118O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (off : gap118O s k t (opp d) ≠ 0) :
    (v:ℤ)-k + base118O s k t z d a e + 1 + 4*(credit s t univ-3) ≤
    2*(M s z (opp a)-M s t (opp a)) + gap118O s k t (opp e) := by
  have kv := tr.old.start
  have vr := tr.old.gap
  have rw := tr.order
  have wt := tr.before
  have g := tr.old.gate
  have jump := height_run (s:=s) (d:=opp d) (show k ≤ w by omega)
    (fun j l u => (tr.three _ l u).2.1)
  have late : w+1 ≤ lastIdle s t (opp d) := by
    by_contra! early
    have run := uninterrupted (show lastIdle s t (opp d) ≤ w by omega) wt.le
    unfold gap118O at off
    omega
  have miss : 2 ≤ gap118O s k t (opp d) := by
    have before := move_parity g.old.single
    have after := move_parity (f.pair _ le_rfl f.order).2
    have cap := rate_from s (opp d) (show k ≤ t by omega)
    unfold gap118O at off ⊢
    omega
  have start := height_run (s:=s) (d:=opp a) kv.le (fun j l u => (tr.old.held _ l u).2.2.1)
  have stop := (oriented113Q tr).1
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have load := loadD101S g.old kv (by omega) tr.old.held tr.three
    (tr.old.quiet _ le_rfl (by omega)) big g.atK tr.onWing stop
  have loss := positiveLoss96 s k w
  have back := tr.onWing
  unfold active at back
  have cap := height_mono s (opp a) late
  have rim := (rim118O tr).2
  have fee := charge118O p (shift118O f) k
  obtain ⟨_,_,_,bd,_,_⟩ := sign_pattern f.hint
  unfold base118O
  unfold used118O score94 at fee ⊢
  rw [(opp_facts a).2,(opp_facts d).2,bd] at fee
  unfold tick94 at load
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Budget118O.lean

```lean
import Right118O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem budget118O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    (v:ℤ)-k + 2*used118O s k t d a e + (H s z e-H s t e) +
      2*spare94 s t + 2*(credit s t univ-3) + (high s k-4*(k:ℤ)) ≤
    1 + (surplusH s z - surplusH s t) + gap118O s k t (opp e) := by
  by_cases gap : gap118O s k t (opp d) = 0
  · have charge := left118O p tr f gap
    have cap := pay117O f f.order le_rfl
    have high : 2*M s z d - bonus d ≤ H s z d := short_step s z d
    have low := bonus_upper s t d
    unfold base118O at charge
    omega
  have charge := right118O p tr f gap
  have cap := pay117O (shift118O f) f.order le_rfl
  have high : 2*M s z (opp a) - bonus (opp a) ≤ H s z (opp a) := short_step s z (opp a)
  have low := bonus_upper s t (opp a)
  have bank := bank93 s t
  unfold base118O at charge
  omega

theorem usedPos118O (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) : 0 ≤ used118O s k t d a e := by
  have cost := score117O tr.old.gate f.start
  unfold used118O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Reserve118O.lean

```lean
import Budget118O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem reserve118O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    (v:ℤ)-k + 2*used118O s k t d a e + (H s z e-H s t e) +
      2*spare94 s t + 2*(credit s t univ-3) ≤
    (surplusH s z - surplusH s t) + gap118O s k t (opp e) := by
  have charge := budget118O p tr f
  have g := tr.old.gate
  have kt := g.gap
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  omega

theorem stale118O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (on : ∀ j, k ≤ j → j < t → active s j (opp e)) :
    (v:ℤ)-k + (H s z e-H s t e) ≤ surplusH s z - surplusH s t := by
  have fee := reserve118O p tr f
  have run := height_run (s:=s) (d:=opp e) (show k ≤ t by have := tr.old.gate.gap; omega) on
  have pos := usedPos118O tr f
  have spare := sparePos94 s t
  have bank := bank93 s t
  unfold gap118O at fee
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Deposit115Q.lean

```lean
import Unload114Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem relabel115Q (tr : Transfer98S s k v r w t d a e i b) :
    Fork94 s k d i b ∧ held94 s k v d i b ∧
      2*(credit s t univ - 3) ≤ score94 s k d i b := by
  have g := tr.old.gate
  rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨g.old,tr.old.held,g.atK⟩
  exact ⟨flipFork96 g.old,flipRun96 tr.old.held,by rw [flipScore96]; exact g.atK⟩

/-- Two successive deletions at v and w. Neither deleted direction
has to remain still. -/
theorem deposited115Q (tr : Transfer98S s k v r w t d a e i b) (wm : w ≤ m) :
    credit s k univ + M s k i + M s k b + M s v (opp i) + M s w d +
      (rearTotal94O s m:ℤ) - rearTotal94O s k ≤
      credit s m {opp b,opp d} := by
  have h := (relabel115Q tr).1
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have off := (oriented113Q tr).1
  let U := carrier94 i b
  let S := ({d,opp b,opp d} : Finset D)
  let P := ({opp b,opp d} : Finset D)
  have sets : opp i ∈ U ∧ U.erase (opp i) = S ∧ d ∈ S ∧ S.erase d = P := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      fin_cases d <;> unfold U S P carrier94 <;> decide
  have init : credit s k U = credit s k univ + M s k i + M s k b := by
    unfold credit U
    rw [forkFront94 h, massCarrier94 s k h.shape, side_mass s k h.shape]
    omega
  have first : credit s v S = credit s v U + M s v (opp i) := by
    rw [←sets.2.1,shrinkOff105O sets.1 miss]
  have second : credit s w P = credit s w S + M s w d := by
    rw [←sets.2.2.2,shrinkOff105O sets.2.2.1 off]
  have x : credit s k U - (rearTotal94O s k:ℤ) ≤
      credit s v U - (rearTotal94O s v:ℤ) := rearMono94O s U kv.le
  have y : credit s v S - (rearTotal94O s v:ℤ) ≤
      credit s w S - (rearTotal94O s w:ℤ) := rearMono94O s S vw.le
  have z : credit s w P - (rearTotal94O s w:ℤ) ≤
      credit s m P - (rearTotal94O s m:ℤ) := rearMono94O s P wm
  change _ ≤ credit s m P
  omega

#print axioms deposited115Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair115Q.lean

```lean
import Deposit115Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem toll115Q (t : ℕ) (h : bonus i = 1 - bonus d) :
    (2*bonus d-1)*((t:ℤ)%2) = tick94 t i - bonus i := by
  have alt : bonus d = 0 ∨ bonus d = 1 := by fin_cases d <;> decide
  unfold tick94
  rw [h]
  rcases alt with p|p <;> rw [p] <;> omega

theorem untoll115Q (t : ℕ) (h : bonus i = bonus d) :
    (2*bonus d-1)*((t:ℤ)%2) = bonus i - tick94 t i := by
  have alt : bonus d = 0 ∨ bonus d = 1 := by fin_cases d <;> decide
  unfold tick94
  rw [h]
  rcases alt with p|p <;> rw [p] <;> omega

/-- The remaining two fronts gain exactly one unit of mass in total
per turn. Their joint lower bound therefore lasts until the next pause. -/
theorem pair115Q (tr : Transfer98S s k v r w t d a e i b) (wm : w ≤ m)
    (both : ∀ n, w ≤ n → n < m → active s n (opp b) ∧ active s n (opp d)) :
    (v:ℤ)+w+4 + tick94 v i + tick94 w i + 2*(slack105O s k i + loss94 s k m) ≤
      2*((front s m {opp b,opp d}).card:ℤ) := by
  obtain ⟨h,run,_⟩ := relabel115Q tr
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have kw := kv.trans vw
  have km := lt_of_lt_of_le kw wm
  have full (n) (l : k ≤ n) (q : n < m) :
      active s n (opp b) ∧ active s n (opp d) := by
    rcases lt_or_ge n w with u|u
    · exact ⟨(tr.three n l u).2.2,(tr.three n l u).2.1⟩
    exact both n u q
  have x := move113Q kv (fun n l q => (run n l q).2.2.1)
  have y := move113Q kw (fun n l q => (tr.three n l q).1)
  have z := move113Q km (fun n l q => (full n l q).1)
  have g := move113Q km (fun n l q => (full n l q).2)
  have ne : opp b ≠ opp d := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have cap := deposited115Q tr wm
  have bill : credit s m {opp b,opp d} = ((front s m {opp b,opp d}).card:ℤ) +
      (seen s m).card - (M s m (opp b) + M s m (opp d)) := by
    unfold credit mass
    rw [sum_pair ne]
  unfold slack105O loss94 spare94
  rw [side_mass s k h.shape]
  obtain ⟨ba,_,bg,bd,bb,_⟩ := sign_pattern h.shape
  rw [bd,toll115Q v ba,toll115Q k ba] at x
  rw [toll115Q w ba,toll115Q k ba] at y
  rw [bb,toll115Q m ba,toll115Q k ba] at z
  rw [untoll115Q m (ba.trans bg.symm),untoll115Q k (ba.trans bg.symm)] at g
  linarith only [x,y,z,g,cap,bill]

#print axioms pair115Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Alive115Q.lean

```lean
import Pair115Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem wing115Q (tr : Transfer98S s k v r w t d a e i b) (wm : w < m)
    (run : ∀ n, w ≤ n → n < m → active s n (opp b)) :
    (k:ℤ)+v-H s k (opp d) + 3 + bonus d + tick94 v i + tick94 w i + tick94 m i +
      2*(slack105O s k i + paid s k (opp d) + spare94 s m + (rearTotal94O s m:ℤ)) ≤
      (m:ℤ)-w + 2*((front s m {opp b}).card:ℤ) := by
  obtain ⟨h,old,_⟩ := relabel115Q tr
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have off := (oriented113Q tr).1
  have start := unload114Q h big kv vw old miss tr.three off
  have carry := rearMono94O s {opp b} wm.le
  change credit s w {opp b} - (rearTotal94O s w:ℤ) ≤
    credit s m {opp b} - (rearTotal94O s m:ℤ) at carry
  unfold credit mass at carry
  simp only [sum_singleton] at carry
  have x := move113Q wm run
  obtain ⟨ba,_,_,_,bb,alt⟩ := sign_pattern h.shape
  unfold spare94 tick94 at start ⊢
  rw [ba] at start ⊢
  rw [bb] at x
  rcases alt with p|p <;> rw [p] at start x ⊢ <;> omega

theorem wingDate115Q (tr : Transfer98S s k v r w t d a e i b) (wm : w ≤ m)
    (run : ∀ n, w ≤ n → n < m → active s n (opp b))
    (off : ¬active s m (opp b)) :
    (v:ℤ)+w+3 + (k-H s k (opp d)) + bonus d + tick94 v i + tick94 w i + tick94 m i +
      2*(slack105O s k i + paid s k (opp d) + spare94 s m + (rearTotal94O s m:ℤ)) ≤ m := by
  have live := (oriented113Q tr).2.1
  have lt : w < m := wm.lt_of_ne (fun eq => off (eq ▸ live))
  have low := wing115Q tr lt run
  rw [oneQuiet96 s m _ off,card_empty] at low
  omega

#print axioms wingDate115Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Guard115Q.lean

```lean
import Pair115Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

/-- If the lone side G pauses, every missing advance of i makes the
earliest possible date of that pause one turn later. -/
theorem singleDate115Q (tr : Transfer98S s k v r w t d a e i b) (wm : w ≤ m)
    (both : ∀ n, w ≤ n → n < m → active s n (opp b) ∧ active s n (opp d))
    (off : ¬active s m (opp d)) :
    (v:ℤ)+w+4 + tick94 v i + tick94 w i - tick94 m i +
      2*(slack105O s k i + loss94 s k m) + score94 s k d i b +
      (span s k b - k) + ((m:ℤ)-k+H s k i-H s (m+1) i) ≤ m := by
  obtain ⟨h,_,_⟩ := relabel115Q tr
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have slack := slackPos105O h (fourHigh93 prior g.pos)
  have loss := positiveLoss96 s k m
  have km : k ≤ m := by have := tr.old.start; have := tr.old.gap; have := tr.order; omega
  have full (n) (l : k ≤ n) (q : n < m) :
      active s n (opp b) ∧ active s n (opp d) := by
    rcases lt_or_ge n w with u|u
    · exact ⟨(tr.three n l u).2.2,(tr.three n l u).2.1⟩
    exact both n u q
  have low := pair115Q tr wm both
  have f : front s m {opp b} = front s m {opp b,opp d} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_self _ _))
    intro j mi onI
    rcases mem_insert.mp mi with rfl|q
    · exact mem_singleton_self _
    exact (off ((mem_singleton.mp q) ▸ onI)).elim
  rw [←f] at low
  have live : active s m (opp b) := by
    by_contra no
    rw [oneQuiet96 s m _ no,card_empty] at low
    unfold tick94 at low
    omega
  have x := height_run km (fun n l u => (full n l u).1)
  have z := height_run km (fun n l u => (full n l u).2)
  have par := move_parity h.single
  have side : sides (opp b) i (opp d) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := (edgeWidth94 side live).2 off (by omega)
  obtain ⟨ba,_,_,_,bb,alt⟩ := sign_pattern h.shape
  unfold active at off
  unfold span score94
  unfold tick94 at low ⊢
  rw [ba] at low ⊢
  rw [bb] at cap
  rcases alt with p|p <;> rw [p] at low cap ⊢ <;> omega

#print axioms singleDate115Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Range115Q.lean

```lean
import Alive115Q
import Guard115Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

/-- In either orientation, both G and the wing opposite b remain
uninterrupted through time w+v+2. This conclusion extends beyond t. -/
theorem range115Q (tr : Transfer98S s k v r w t d a e i b)
    (km : k ≤ m) (upper : m ≤ w+v+2) : active s m (opp b) ∧ active s m (opp d) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m w with u|u
    · exact ⟨(tr.three m km u).2.2,(tr.three m km u).2.1⟩
    have g := tr.old.gate
    have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
    obtain ⟨h,_,score⟩ := relabel115Q tr
    have slack := slackPos105O h (fourHigh93 prior g.pos)
    have kw : k < w := by have := tr.old.start; have := tr.old.gap; have := tr.order; omega
    have both (n) (l : w ≤ n) (q : n < m) :
        active s n (opp b) ∧ active s n (opp d) := ih n q (by omega) (by omega)
    constructor
    · by_contra off
      have date := wingDate115Q tr u (fun n l q => (both n l q).1) off
      have fast := height_rate s k (opp d)
      have signs := (sign_pattern h.shape).2.2.2.2.2
      have spare := sparePos94 s m
      have paidpos : 0 ≤ paid s k (opp d) := nonneg _ _ _
      unfold tick94 at date
      omega
    by_contra off
    have date := singleDate115Q tr u both off
    have bank := bank93 s t
    have loss := positiveLoss96 s k m
    have width := width96 prior b
    have rate := rate_from s i (show k+1 ≤ m+1 by omega)
    have late := h.leftOff
    unfold active at late
    unfold tick94 at date
    omega

#print axioms range115Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Both116Q.lean

```lean
import Range115Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b u : D}

/-- An isolated direction carrying a bill cannot drop out until
the same number of half turns has been paid. -/
theorem finish116Q (s : Strategy) (u : D) (mn : m ≤ n)
    (live : ∀ j, m ≤ j → j < n → active s j u) (off : ¬active s n u) :
    2*((front s m {u}).card:ℤ) + (2*bonus u-1)*((n:ℤ)%2) - (2*bonus u-1)*((m:ℤ)%2) +
      2*(spare94 s n + (rearTotal94O s n:ℤ) - spare94 s m - rearTotal94O s m) ≤
        (n:ℤ)-m := by
  rcases mn.eq_or_lt with rfl|lt
  · rw [oneQuiet96 s _ _ off,card_empty]
    omega
  have x : credit s m {u} - (rearTotal94O s m:ℤ) ≤
      credit s n {u} - (rearTotal94O s n:ℤ) := rearMono94O s {u} lt.le
  have y := move113Q lt live
  unfold credit mass at x
  simp only [sum_singleton, oneQuiet96 s _ _ off,card_empty] at x
  unfold spare94
  omega

theorem both116Q (tr : Transfer98S s k v r w t d a e i b) (wm : w ≤ m) (mn : m ≤ n)
    (both : ∀ j, w ≤ j → j < m → active s j (opp b) ∧ active s j (opp d))
    (only : front s m {opp b,opp d} = front s m {u})
    (live : ∀ j, m ≤ j → j < n → active s j u) (off : ¬active s n u) :
    (v:ℤ)+w+4 + tick94 v i + tick94 w i + 2*(slack105O s k i + loss94 s k n) +
      (2*bonus u-1)*((n:ℤ)%2) - (2*bonus u-1)*((m:ℤ)%2) ≤ (n:ℤ)-m := by
  have low := pair115Q tr wm both
  have bill := finish116Q s u mn live off
  rw [only] at low
  unfold loss94 at low ⊢
  omega

#print axioms both116Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Relay116Q.lean

```lean
import Both116Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y : D}

/-- After the first one stops, the other direction alone has to
advance for at least another full interval of length w+v+3. -/
theorem relay116Q (tr : Transfer98S s k v r w t d a e i b)
    (axes : (x=opp b ∧ y=opp d) ∨ (x=opp d ∧ y=opp b))
    (wm : w ≤ m) (mn : m ≤ n)
    (first : ∀ j, w ≤ j → j < m → active s j x) (off : ¬active s m x)
    (last : ∀ j, w ≤ j → j < n → active s j y) (gone : ¬active s n y) :
    w+v+3 ≤ m ∧ m+(w+v+3) ≤ n := by
  have both (j) (l : w ≤ j) (q : j < m) : active s j (opp b) ∧ active s j (opp d) := by
    have small := first j l q
    have big := last j l (lt_of_lt_of_le q mn)
    rcases axes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact by tauto
  have order : w+v+3 ≤ m := by
    by_contra! no
    have kw : k < w := by have := tr.old.start; have := tr.old.gap; have := tr.order; omega
    have live := range115Q tr (show k ≤ m by omega) (by omega)
    apply off
    rcases axes with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> tauto
  have only : front s m {y} = front s m {opp b,opp d} := by
    apply restricted (by
      apply singleton_subset_iff.mpr
      rcases axes with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> simp)
    intro j hit act
    have no : j ≠ x := fun eq => off (eq ▸ act)
    simp only [mem_insert,mem_singleton] at hit ⊢
    rcases axes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  have price := both116Q tr wm mn both only.symm (fun j l q => last j (wm.trans l) q) gone
  have g := tr.old.gate
  have prior : priorFour93 s k := fun j l => g.prior j (by have := g.gap; omega)
  have slack := slackPos105O (relabel115Q tr).1 (fourHigh93 prior g.pos)
  have loss := positiveLoss96 s k n
  have sgn : bonus y = 0 ∨ bonus y = 1 := by fin_cases y <;> decide
  unfold tick94 at price
  refine ⟨order,?_⟩
  rcases sgn with p|p <;> rw [p] at price <;> omega

#print axioms relay116Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Long116Q.lean

```lean
import Relay116Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem earliest116Q (tr : Transfer98S s k v r w t d a e i b) (u : D)
    (no : ¬∀ j, k ≤ j → j ≤ 2*(w+v)+5 → active s j u)
    (hit : u = opp b ∨ u = opp d) :
    ∃ m, w ≤ m ∧ m ≤ 2*(w+v)+5 ∧ (∀ j, w ≤ j → j < m → active s j u) ∧
      ¬active s m u := by
  classical
  push Not at no
  obtain ⟨j,kj,small,off⟩ := no
  have wj : w ≤ j := by
    by_contra! lt
    have onJ := tr.three j kj lt
    apply off
    rcases hit with rfl|rfl <;> tauto
  have ex : ∃ m, w ≤ m ∧ m ≤ 2*(w+v)+5 ∧ ¬active s m u := ⟨j,wj,small,off⟩
  obtain ⟨wm,mh,stop⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,wm,mh,?_,stop⟩
  intro n wn nm
  by_contra bad
  exact Nat.find_min ex nm ⟨wn,by omega,bad⟩

theorem long116Q (tr : Transfer98S s k v r w t d a e i b) :
    (∀ j, k ≤ j → j ≤ 2*(w+v)+5 → active s j (opp b)) ∨
    (∀ j, k ≤ j → j ≤ 2*(w+v)+5 → active s j (opp d)) := by
  by_contra no
  obtain ⟨nx,ny⟩ := not_or.mp no
  obtain ⟨m,wm,mt,liveX,offX⟩ := earliest116Q tr _ nx (.inl rfl)
  obtain ⟨n,wn,nt,liveY,offY⟩ := earliest116Q tr _ ny (.inr rfl)
  rcases le_total m n with h|h
  · have := relay116Q tr (.inl ⟨rfl,rfl⟩) wm h liveX offX liveY offY
    omega
  have := relay116Q tr (.inr ⟨rfl,rfl⟩) wn h liveY offY liveX offX
  omega

#print axioms long116Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Start117Q.lean

```lean
import Long116Q
import Lead98

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y z u : D}

/-- At the first split the opposite pair began their last runs
strictly after the first triple. -/
theorem start117Q (h : pattern s n x y z) (prior : ∀ j < n, ¬splitAt s j)
    (early : priorFour93 s t) :
    t < lastIdle s n (opp x) ∧
    high s t - 3*(t:ℤ) + 1 + 2*(credit s n univ-3+spare94 s n) ≤ lastIdle s n (opp x) := by
  have bill := earlier98 h prior rfl
  have bank := bank93 s n
  have spare := sparePos94 s n
  have lt : t < lastIdle s n (opp x) := by
    by_contra! no
    have lower := fourHigh93 (s:=s) (n:=lastIdle s n (opp x))
      (fun j l => early j (by omega)) (middle_positive h)
    omega
  have before := (idle_bounds s n (opp x)).1
  have span := over_span (s:=s) lt.le 3
    (fun j _ l => before_split s j (fun q u => prior q (by omega)))
  exact ⟨lt,by omega⟩

theorem latest117Q (h : pattern s n x y z) (prior : ∀ j < n, ¬splitAt s j)
    (early : priorFour93 s t) (pos : 1 ≤ k) (kt : k ≤ t)
    (run : ∀ j, k ≤ j → j ≤ n → active s j u) : u=y := by
  have tr := (start117Q h prior early).1
  have b := (idle_bounds s n (opp x)).1
  have now := run n (by omega) le_rfl
  have idle : lastIdle s n u ≤ k := by
    unfold lastIdle
    split
    · omega
    rcases pause_cases s n u with z|p
    · omega
    have no : ¬k ≤ pause s n u := fun l => p.2 (run _ l p.1.le)
    omega
  have later := (run_order h prior).2
  rcases h.2.2.2.2 _ now with rfl|eq|rfl
  · omega
  · exact eq
  omega

theorem split117Q (tr : Transfer98S s k v r w t d a e i b)
    (h : pattern s n x y z) (prior : ∀ j < n, ¬splitAt s j) : w+v+3 ≤ n := by
  by_contra! no
  have g := tr.old.gate
  have kt : k ≤ t := by have := g.gap; omega
  have one := latest117Q (u:=opp b) h prior g.prior g.pos kt
    (fun j kj jn => (range115Q tr kj (by omega)).1)
  have two := latest117Q (u:=opp d) h prior g.prior g.pos kt
    (fun j kj jn => (range115Q tr kj (by omega)).2)
  have ne : opp b ≠ opp d := by
    rcases (relabel115Q tr).1.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  exact ne (one.trans two.symm)

#print axioms split117Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Compression118Q.lean

```lean
import Start117Q
import Height101S
import Pressure105O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y z : D}

/-- By the time C has paid off its front at v, the elapsed time
covers both the lost width of i and the joint lag of the two survivors. -/
theorem compression118Q (tr : Transfer98S s k v r w t d a e i b) :
    2*(k:ℤ)-span s k i + 3 + tick94 v i + tick94 w i ≤ (w:ℤ)-v ∧
    2*(k:ℤ)-H s k (opp b)-H s k (opp d) + 4 + tick94 v i + tick94 w i ≤ (w:ℤ)-v := by
  obtain ⟨h,old,_⟩ := relabel115Q tr
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have off := (oriented113Q tr).1
  have bill := finish116Q s d vw.le (fun j l q => (tr.three j (by omega) q).1) off
  have ba := (sign_pattern h.shape).1
  rw [toll115Q w ba,toll115Q v ba] at bill
  have one := wingLoad96 h big kv old miss
  have two := (pressure105O h big kv old miss
    (tr.three v kv.le vw).2.1 (tr.three v kv.le vw).2.2).1
  have slack := slackPos105O h big
  have bank := bank93 s k
  have spare := sparePos94 s w
  have rear : rearTotal94O s v ≤ rearTotal94O s w :=
    sum_le_sum_of_subset (range_mono vw.le)
  have paid1 : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have paid2 : 0 ≤ paid s k (opp b) := nonneg _ _ _
  have rate := rate_from s i (show k+1 ≤ v+1 by omega)
  have late := h.leftOff
  unfold active at late
  omega

theorem reserve118Q (tr : Transfer98S s k v r w t d a e i b) :
    (w:ℤ)+v-k+3 ≤ surplusH s t := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw := tr.old.gap
  have rw := tr.order
  have wt := tr.before
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have width := width96 prior d
  have fee := transferExcess101S tr
  have loss := positiveLoss96 s k w
  have bank := bank93 s t
  unfold tick94 at fee
  unfold surplusH
  omega

#print axioms compression118Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Wing120.lean

```lean
import Release119S
import Reserve118O
import Range115Q
import Compression118Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem lagWing120 (tr : Transfer98S s k v r w t d a e i j) :
    lag107 s k i + 3 ≤ lag107 s w i := by
  have kv := tr.old.start
  have vr := tr.old.gap
  have rw := tr.order
  have hi := (relabel115Q tr).1.leftOff
  have a1 := rate_from s i (show k+1 ≤ w by omega)
  have d1 := rate_from s (opp i) kv.le
  have x := tr.old.quiet v le_rfl (by omega)
  have y := tr.old.quiet (v+1) (by omega) vr
  have d2 := rate_from s (opp i) (show v+1+1 ≤ w by omega)
  unfold lag107 span
  unfold active at x y hi
  omega

/-- If the endpoints carry on to the threshold, two misses are compulsory
before t. Pay either via the wing front or via the last endpoint restart. -/
theorem turnCost120 (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e)
    (run : ∀ j, k ≤ j → j < t → active s j (opp d)) :
    lag107 s k a + 5 + tick94 w a + tick94 t a ≤ (t:ℤ)-w := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v+1 < w := by have := tr.old.gap;have := tr.order;omega
  have wt := tr.before
  have h := g.old.shape
  by_cases live : ∀ j, w < j → j < t → active s j a
  · have bound := miss116O p tr f
    have full := height_run (s:=s) (d:=opp d) (show v+1 ≤ t by omega)
      (fun j l r => run j (by omega) r)
    have endRun := height_run (s:=s) (d:=a) (show w+1 ≤ t by omega) live
    have rate := rate_from s a (show k+1 ≤ v+1 by omega)
    have old := g.old.leftOff
    have big := fourHigh93 (s:=s) (n:=k) (fun j r => g.prior j (by omega)) g.pos
    have price := widthCargo99S g.old (by omega : k < w) big tr.three
      (oriented113Q tr).1 tr.onWing
    have side : sides (opp a) (opp d) e := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have miss : ¬active s t (opp a) := by
      intro hit
      have m : opp a ∈ moves s t := mem_filter.mpr ⟨mem_univ _,hit⟩
      rw [f.start] at m
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert m <;> decide
    have bill := nextDelay99S side wt tr.onWing miss
    have fee := lossFloor94 s k w
    have tie := (sign_pattern g.old.shape).1
    have swap := (sign_pattern g.old.shape).2.2.1
    unfold active at old
    unfold lag107 tick94
    unfold tick94 at bill price
    omega
  push Not at live
  obtain ⟨m,wm,mt,off⟩ := live
  have side : sides a (opp e) d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cost := delay94 side mt off f.start
  have loss := positiveLoss96 s m t
  have lag := lagWing120 tr
  have mono := lagMono107 s a wm.le
  have card : (moves s t).card = 3 := by
    rw [f.start]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have big := firstThree101S g.prior (by omega)
  unfold lag107 at *
  unfold tick94
  omega

#print axioms turnCost120


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fork120.lean

```lean
import Wing120

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem gap120 (tr : Transfer98S s k v r w t d a e i j) :
    1 ≤ lag107 s k i ∧ lag107 s k i + 2 ≤ lag107 s k d ∧ 4 ≤ k := by
  obtain ⟨h,old,score⟩ := relabel115Q tr
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v+1 < w := by have := tr.old.gap;have := tr.order;omega
  have wt := tr.before
  have prior : priorFour93 s k := fun n l => g.prior n (by omega)
  have big := fourHigh93 prior g.pos
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap; omega)
  have toll := wingToll95 h big kv old (tr.three v kv.le (by omega)).2.1 miss
  have later : 1 + 2*(credit s t univ-3) ≤ score94 s (v+1) d i j := by
    have late := g.within (v+1) (by omega) (by omega)
    rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold score94 at * <;> omega
  have rate := rate_from s i (show k+1 ≤ v+1 by omega)
  have x := h.leftOff
  unfold active at x
  have rim := rim111Q h prior
  have pay : 2*M s k j - bonus j ≤ H s k j := short_step s k j
  have side := (sign_pattern h.shape).2.1
  have bank := bank93 s t
  have init := bank93 s k
  have spare := sparePos94 s v
  have width := width96 prior d
  have ph := move_parity h.middle
  have qh := move_parity h.single
  unfold score94 at score
  unfold lag107
  unfold span tick94 at *
  have base : H s k i + H s k (opp i) + 1 ≤ 2*(k:ℤ) := by omega
  have edge : H s k d + H s k (opp d) + 2 ≤ H s k i + H s k (opp i) := by omega
  omega

theorem thick120 (tr : Transfer98S s k v r w t d a e i j) :
    (v:ℤ)-k + tick94 v i + tick94 w i + 2 ≤ high s t - 4*(t:ℤ) := by
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v+1 < w := by have := tr.old.gap;have := tr.order;omega
  have wt := tr.before
  have width := width96 (s:=s) (n:=k) (fun n l => g.prior n (by omega)) d
  have price := transferExcess101S tr
  have loss := positiveLoss96 s k w
  have bank := bank93 s t
  omega

theorem local120 (tr : Transfer98S s k v r w t d a e i j)
    (small : surplusH s t ≤ 20) : i=a ∧ j=e ∧ t ≤ w+v+2 := by
  have g := tr.old.gate
  have kv := tr.old.start
  have cmp := (compression118Q tr).1
  have fee := thick120 tr
  have ⟨w0,_,k0⟩ := gap120 tr
  have wt := tr.before
  have early : t ≤ w+v+2 := by
    by_contra! big
    have exactK : k=4 ∧ v=5 ∧ lag107 s k i = 1 ∧ w=9 ∧ tick94 v i=0 := by
      unfold lag107 at w0 ⊢
      unfold surplusH at small
      unfold tick94 at *
      omega
    have phase := (compression118Q tr).2
    obtain ⟨h,_,pay⟩ := relabel115Q tr
    have hi := fourHigh93 (s:=s) (n:=k) (fun n l => g.prior n (by omega)) g.pos
    have bound := height_rate s k (opp j)
    have full := height_rate s k (opp d)
    have rest := height_rate s k (opp i)
    have bank := bank93 s t
    have alt := (sign_pattern h.shape).1
    have beta := (sign_pattern h.shape).2.2.2.2.2
    rw [side_high s k h.shape] at hi
    unfold lag107 span at w0 exactK
    have back := (gap120 tr).2.1
    unfold lag107 span at back
    unfold score94 at pay
    have ph := move_parity h.middle
    unfold tick94 at *
    omega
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

#print axioms local120


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price121.lean

```lean
import Fork120

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

set_option maxHeartbeats 1500000 in
theorem small121 (tr : Transfer98S s k v r w t d a e a e)
    (small : (k:ℤ) + 3*((v:ℤ)-k) + (high s k - 4*(k:ℤ)) + 2*tick94 v a ≤ 9)
    (tiny : lag107 s k a = 1)
    (rich : H s k (opp e)+H s k (opp d) = 2*(k:ℤ)) : False := by
  have g := tr.old.gate
  have kt := g.gap
  have kv := tr.old.start
  obtain ⟨l,rel,base⟩ := gap120 tr
  have prior : priorFour93 s k := fun j h => g.prior j (by omega)
  have big := fourHigh93 prior g.pos
  have rim := rim111Q g.old prior
  have cap : 2*M s k e - bonus e ≤ H s k e := short_step s k e
  have score := g.atK
  have bank := bank93 s t
  have bound := height_rate s k (opp e)
  have full := height_rate s k (opp d)
  have rest := height_rate s k (opp a)
  have ar := height_rate s k a
  have phase := move_parity g.old.middle
  have phase2 := move_parity g.old.outerL
  obtain ⟨h1,h2,_,_,_,alt⟩ := sign_pattern g.old.shape
  have exactK : (k=4 ∨ k=5) ∧ v=k+1 ∧ tick94 v a = 0 := by
    unfold tick94 at *
    omega
  rw [side_high s k g.old.shape] at big small
  unfold score94 at score
  unfold lag107 span at tiny rel
  unfold tick94 at *
  rcases exactK.1 with u|u <;> omega

theorem expensive121 (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) : 21 ≤ surplusH s z := by
  by_contra! low
  have g := tr.old.gate
  have kt := g.gap
  have kv := tr.old.start
  have wt := tr.before
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have bill := turnCost120 p tr f
    (fun j h l => (range115Q tr h (by omega)).2)
  have gain := budget118O p tr f
  have run := height_run (s:=s) (d:=opp e) (show k ≤ t by omega)
    (fun j h l => (range115Q tr h (by omega)).1)
  have used := usedPos118O tr f
  have mono := height_mono s e f.order
  have spare := sparePos94 s t
  have bank := bank93 s t
  have l := thick120 tr
  obtain ⟨c1,c2⟩ := compression118Q tr
  obtain ⟨one,_,kk⟩ := gap120 tr
  have b := height_rate s k (opp e)
  have x := height_rate s k (opp d)
  have pb := move_parity g.old.outerR
  have pg := move_parity g.old.single
  have phase : H s k (opp e)+H s k (opp d)=2*(k:ℤ) ∨
      H s k (opp e)+H s k (opp d)+2 ≤ 2*(k:ℤ) := by omega
  unfold surplusH gap118O at *
  unfold lag107 at *
  apply small121 tr <;> unfold tick94 at * <;> try unfold lag107
  all_goals omega

#print axioms expensive121


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Surplus121.lean

```lean
import Price121

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem pocket121 (tr : Transfer98S s k v r w t d a e a e) :
    16 ≤ surplusH s t ∧
    7 ≤ min (extra s t a) (extra s t (opp d)) := by
  have g := tr.old.gate
  have kv := tr.old.start
  have wt := tr.before
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have off := (oriented113Q tr).1
  have m := (transferClock99S tr off).2
  have step := thick120 tr
  have width := (compression118Q tr).1
  have ⟨one,rel,kk⟩ := gap120 tr
  have late := lagWing120 tr
  have now := lagMono107 s a wt.le
  have cost := lagMono107 s d (kv.trans vw).le
  have br := rate_from s d (show w+1 ≤ t by omega)
  have bl := rate_from s (opp d) wt.le
  have bank := bank93 s t
  unfold active at off
  unfold lag107 span at *
  unfold extra surplusH
  rw [(opp_facts d).2]
  unfold tick94 at *
  omega

theorem firstCost121 (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z) : 21 ≤ surplusH s z := by
  by_contra! low
  have le : surplusH s t ≤ surplusH s z := by
    have h := high_three_window s t z tz
      (fun j _ l => before_split s j (fun h r => p.clean h (by omega)))
    unfold surplusH;omega
  obtain ⟨rfl,rfl,small⟩ := local120 tr (by omega)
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
  obtain ⟨one,two⟩ := pocket121 tr
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  exact (not_le_of_gt low) (expensive121 p tr small ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩)

theorem surplus121 (p : Threshold106 s z i) : 21 ≤ surplusH s z := by
  classical
  have ex : ∃ j, (moves s j).card < 4 := ⟨z,by have := p.triple; omega⟩
  have prior : priorFour93 s (Nat.find ex) :=
    fun n h => le_of_not_gt (Nat.find_min ex h)
  obtain ⟨k,d,a,e,g⟩ := gate94 prior (Nat.find_spec ex)
  obtain ⟨v,r,b,c,u⟩ := rebound97S g
  obtain ⟨w,tr⟩ := transfer98S u
  exact firstCost121 p tr (Nat.find_min' ex (by have := p.triple; omega))

theorem before121 (p : pattern s t a b c) (pre : ∀ j < t, ¬splitAt s j) :
    ∃ z i, z < lastIdle s t (opp a) ∧ Threshold106 s z i := by
  classical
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

#print axioms surplus121
#print axioms before121


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late119Q.lean

```lean
import Compression118Q
import Rim111Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y z : D}

theorem tight119Q (h : Fork94 s k d i b) (prior : priorFour93 s k) :
    H s k (opp i) + 1 + bonus d ≤ H s k (opp d) + H s k b := by
  have rim := rim111Q h prior
  have up : 2*M s k b - bonus b ≤ H s k b := short_step _ _ _
  have sign := (sign_pattern h.shape).2.1
  omega

theorem wide119Q (tr : Transfer98S s k v r w t d a e i b) :
    span s k d + 2 ≤ span s k i ∧ span s k i ≤ 2*(k:ℤ)-1 ∧ 4 ≤ k := by
  obtain ⟨h,old,score⟩ := relabel115Q tr
  have g := tr.old.gate
  have kv := tr.old.start
  have gap := tr.old.gap
  have vw : v < w := by have := tr.order; omega
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have miss := tr.old.quiet _ le_rfl (by omega)
  have toll := wingToll95 h big kv old (tr.three v kv.le vw).2.1 miss
  have valid : v+1 < t := gap.trans tr.old.endLt
  have price : 1 + 2*(credit s t univ-3) ≤ score94 s (v+1) d i b := by
    have p := g.within (v+1) (by omega) valid
    rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    rw [flipScore96]
    exact p
  have reserve := bank93 s k
  have spare := sparePos94 s v
  have off := h.leftOff
  have rise := rate_from s i (show k+1 ≤ v+1 by omega)
  have bank := bank93 s t
  have tight := tight119Q h prior
  have minW := width96 prior d
  have x := move_parity h.middle
  have y := move_parity h.single
  unfold active at off
  unfold tick94 span at toll
  unfold score94 at score
  unfold span at minW ⊢
  omega

#print axioms wide119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## After119Q.lean

```lean
import Late119Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem final119Q (tr : Transfer98S s k v r w t d a e i b) :
    ¬active s t (opp i) ∨ ¬active s t (opp b) := by
  by_contra! both
  have p : opp i ∈ moves s t ∧ opp b ∈ moves s t := by simp [moves,both.1,both.2]
  have g := tr.old.gate
  rcases tr.old.orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g.final with eq|eq <;>
    rw [eq] at p <;> rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    fin_cases d <;> revert p <;> decide

theorem after119Q (tr : Transfer98S s k v r w t d a e i b) :
    w+4 ≤ t := by
  classical
  have g := tr.old.gate
  have kv := tr.old.start
  have kw : k < w := by have := tr.old.gap; have := tr.order; omega
  have wt := tr.before
  rcases final119Q tr with endD|endB
  · have ex : ∃ n, w ≤ n ∧ n ≤ t ∧ ¬active s n (opp i) := ⟨t,wt.le,le_rfl,endD⟩
    let m := Nat.find ex
    obtain ⟨wm,mt,off⟩ := Nat.find_spec ex
    have run (j) (l : w ≤ j) (u : j < m) : active s j (opp i) := by
      by_contra no
      exact Nat.find_min ex u ⟨l,u.le.trans mt,no⟩
    obtain ⟨h,_,score⟩ := relabel115Q tr
    have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
    have big := fourHigh93 prior g.pos
    have c := (oriented113Q tr).1
    have low := wingCargo99S h kw big score tr.three c tr.onWing
    have fee := finish116Q s (opp i) wm run off
    have bank := bank93 s t
    have floor := lossFloor94 s k w
    have spare := sparePos94 s m
    change w ≤ m at wm
    change m ≤ t at mt
    change 2*((front s w {opp i}).card:ℤ) + (2*bonus (opp i)-1)*((m:ℤ)%2) -
      (2*bonus (opp i)-1)*((w:ℤ)%2) +
      2*(spare94 s m + (rearTotal94O s m:ℤ) - spare94 s w - rearTotal94O s w) ≤
      (m:ℤ)-w at fee
    obtain ⟨ba,_,_,bd,_⟩ := sign_pattern h.shape
    rw [bd,toll115Q m ba,toll115Q w ba] at fee
    unfold tick94 at low fee
    omega
  have no : ¬t ≤ w+v+2 := fun bound => endB (range115Q tr (kw.trans wt).le bound).1
  omega

#print axioms after119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Timing119Q.lean

```lean
import After119Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

/-- At low surplus the pause interval minus its endpoint ticks
must be four or six. -/
theorem timing119Q (tr : Transfer98S s k v r w t d a e i b) (low : surplusH s t ≤ 18) :
    (w:ℤ)-v-tick94 v i-tick94 w i = 4 ∨
    ((w:ℤ)-v-tick94 v i-tick94 w i = 6 ∧ k=4 ∧ v=k+1 ∧ tick94 v i=0) := by
  have fee := transferExcess101S tr
  have late := after119Q tr
  have kv := tr.old.start
  have age := (wide119Q tr).2.2
  have loss := positiveLoss96 s k w
  have bank := bank93 s t
  have g := tr.old.gate
  have width := width96 (s:=s) (n:=k) (fun j l => g.prior j (by have := g.gap;omega)) d
  have x := height_rate s k (opp b)
  have y := height_rate s k (opp d)
  have gap := (compression118Q tr).2
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have even : ((w:ℤ)-v-tick94 v i-tick94 w i)%2 = 0 := by unfold tick94; omega
  have tick (n : ℕ) : 0 ≤ tick94 n i := by unfold tick94; omega
  have tv := tick v
  have tw := tick w
  unfold surplusH at low
  omega

theorem balance119Q (tr : Transfer98S s k v r w t d a e i b)
    (eq : (w:ℤ)-v-tick94 v i-tick94 w i = 4) :
    H s k (opp b)=k ∧ H s k (opp d)=k ∧ H s k (opp i)=k ∧ H s k i=(k:ℤ)-1 := by
  have x := height_rate s k (opp b)
  have y := height_rate s k (opp d)
  have z := height_rate s k (opp i)
  have a₀ := height_rate s k i
  have gap := compression118Q tr
  have shape := (relabel115Q tr).1
  have par := move_parity shape.outerL
  have tight := (wide119Q tr).2.1
  unfold span at gap tight
  omega

#print axioms timing119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Weight119Q.lean

```lean
import After119Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y z : D}

theorem weight119Q (tr : Transfer98S s k v r w t d a e i b) :
    2*M s k i + 2*M s k b + H s k (opp i) + H s k d + 2*bonus d -
      2*(k:ℤ) + 2 + tick94 v i + tick94 w i ≤ (w:ℤ)-v := by
  obtain ⟨h,old,_⟩ := relabel115Q tr
  have g := tr.old.gate
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have off := (oriented113Q tr).1
  have bill := finish116Q s d vw.le (fun j l q => (tr.three j (by omega) q).1) off
  have ba := (sign_pattern h.shape).1
  rw [toll115Q w ba,toll115Q v ba] at bill
  have two := (pressure105O h big kv old miss
    (tr.three v kv.le vw).2.1 (tr.three v kv.le vw).2.2).1
  have spare := sparePos94 s w
  have paid1 : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have paid2 : 0 ≤ paid s k (opp b) := nonneg _ _ _
  have bal : 2*slack105O s k i = 2*M s k i + 2*M s k b +
      H s k (opp i) + H s k d + H s k (opp d) + H s k (opp b) -
      4*(k:ℤ) - 2 + 2*bonus d := by
    have x := active_mass h.middle
    have y := active_mass h.outerL
    have p := active_mass h.single
    have q := active_mass h.outerR
    obtain ⟨bi,_,bg,bd,bb,_⟩ := sign_pattern h.shape
    rw [toll115Q _ bi] at x
    rw [bd,toll115Q _ bi] at y
    rw [untoll115Q _ (bi.trans bg.symm)] at p
    rw [bb,toll115Q _ bi] at q
    unfold slack105O
    rw [side_mass s k h.shape]
    linarith only [x,y,p,q,bi]
  linarith only [two,bal,bill,spare,paid1,paid2,Int.natCast_nonneg (rearTotal94O s w)]

#print axioms weight119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Minimum119Q.lean

```lean
import Timing119Q
import Weight119Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem lower119Q (h : Fork94 s k d i b) (pos : 1 ≤ k) : 1 - bonus d ≤ H s k d := by
  have alt := (sign_pattern h.shape).2.2.2.2.2
  rcases alt with p|p
  · have neg : d ∉ ({0,1,2} : Finset D) := by
      fin_cases d <;> revert p <;> decide
    have old := minus_one s d neg
    have next := height_mono s d pos
    omega
  have now := h_lo s k d
  omega

theorem neverSix119Q (tr : Transfer98S s k v r w t d a e i b)
    (eq : (w:ℤ)-v-tick94 v i-tick94 w i = 6) (k4 : k=4)
    (one : v=k+1) (off : tick94 v i=0) : False := by
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have h := (relabel115Q tr).1
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern h.shape
  have beta : bonus d = 0 := by unfold tick94 at off; omega
  have p := move_parity h.middle
  have q := move_parity h.outerL
  have j := move_parity h.outerR
  have m := move_parity h.single
  have x := height_rate s k (opp b)
  have y := height_rate s k (opp d)
  have z := height_rate s k (opp i)
  have a₀ := height_rate s k i
  have low := lower119Q h g.pos
  have wide := wide119Q tr
  have pair := (compression118Q tr).2
  unfold span at wide
  have forced : H s k (opp b)=4 ∧ H s k (opp d)=2 ∧ H s k d=2 := by omega
  have big := fourHigh93 prior g.pos
  rw [side_high s k h.shape] at big
  have score := (relabel115Q tr).2.2
  have bank := bank93 s t
  unfold score94 at score
  have fd : H s k (opp i)=4 := by omega
  have first := rim111Q h prior
  have second := rim111Q (flipFork96 h) prior
  have cap : 2*M s k i - bonus i ≤ H s k i := short_step _ _ _
  have price := weight119Q tr
  omega

theorem narrow119Q (tr : Transfer98S s k v r w t d a e i b) (low : surplusH s t ≤ 18) :
    (w:ℤ)-v-tick94 v i-tick94 w i = 4 ∧ 2 ≤ (v:ℤ)-k+tick94 v i := by
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have h := (relabel115Q tr).1
  rcases timing119Q tr low with eq|⟨eq,k4,one,off⟩
  · refine ⟨eq,?_⟩
    obtain ⟨fb,fg,fd,fa⟩ := balance119Q tr eq
    have line := rim111Q h prior
    have p := move_parity h.middle
    have price := weight119Q tr
    have m := bonus_upper s k i
    have ba := (sign_pattern h.shape).1
    have lo := lower119Q h g.pos
    have tight : H s k d = 1 - bonus d := by omega
    have kv := tr.old.start
    unfold tick94
    omega
  exact (neverSix119Q tr eq k4 one off).elim

#print axioms narrow119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Floor119Q.lean

```lean
import Minimum119Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem rare119Q (tr : Transfer98S s k v r w t d a e i b) (low : surplusH s t ≤ 18) :
    surplusH s t = 18 ∧ k=4 ∧ t=14 ∧ w=10 ∧ bonus d=1 ∧ (v:ℤ)+tick94 v i=6 := by
  have age := (wide119Q tr).2.2
  have late := after119Q tr
  have g := tr.old.gate
  have width := width96 (s:=s) (n:=k) (fun j l => g.prior j (by have := g.gap;omega)) d
  have fee := transferExcess101S tr
  have loss := positiveLoss96 s k w
  have bank := bank93 s t
  have kv := tr.old.start
  obtain ⟨gap,start⟩ := narrow119Q tr low
  have tv : 0 ≤ tick94 v i := by unfold tick94;omega
  have tw : 0 ≤ tick94 w i := by unfold tick94;omega
  have equal : surplusH s t = 18 ∧ k=4 ∧ t=14 ∧ w=10 ∧ (v:ℤ)+tick94 v i=6 := by
    unfold surplusH at low ⊢
    omega
  obtain ⟨bi,_,_,_,_,alt⟩ := sign_pattern (relabel115Q tr).1.shape
  have p := equal.2.2.2.2
  unfold tick94 at p
  omega

theorem floor119Q (tr : Transfer98S s k v r w t d a e i b) :
    4 ≤ k ∧ k+12 ≤ surplusH s t ∧ 18 ≤ surplusH s t := by
  have old := (wide119Q tr).2.2
  have late := after119Q tr
  have g := tr.old.gate
  have width := width96 (s:=s) (n:=k) (fun j l => g.prior j (by have := g.gap;omega)) d
  have fee := transferExcess101S tr
  have loss := positiveLoss96 s k w
  have bank := bank93 s t
  have kv := tr.old.start
  have x := height_rate s k (opp b)
  have y := height_rate s k (opp d)
  have gap := (compression118Q tr).2
  have lo : 18 ≤ surplusH s t := by
    by_contra! small
    have := (rare119Q tr small.le).1
    omega
  unfold tick94 at fee gap
  unfold surplusH at lo ⊢
  omega

#print axioms rare119Q
#print axioms floor119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price123.lean

```lean
import Surplus121
import Floor119Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem transfer123 (tr : Transfer98S s k v r w t d a e a e) :
    (high s k-4*(k:ℤ)) + ((v:ℤ)-k) + 1 + tick94 v a + tick94 w a ≤
      high s t - 4*(t:ℤ) := by
  have g := tr.old.gate
  have h := g.old.shape
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap;have := tr.order;omega
  have wt := tr.before
  have kw := kv.trans vw
  have step (j : ℕ) (l : k+1 ≤ j) (m : j < t) :
      score94 s j d a e ≤ score94 s k d a e + 1 := by
    induction j,l using Nat.le_induction with
    | base =>
      have live := g.old.single
      have ma := height_mono s a (show k ≤ k+1 by omega)
      have me := height_mono s e (show k ≤ k+1 by omega)
      unfold active at live
      unfold score94
      omega
    | succ j kj ih =>
      have low := ih (by omega)
      have hi := g.slope j kj m
      exact hi.trans low
  have price := step w kw wt
  have run := tr.old.held
  have miss := tr.old.quiet v le_rfl (by have := tr.old.gap;omega)
  have x := height_run (s:=s) (d:=d) kw.le (fun j l u => (tr.three _ l u).1)
  have y := height_run (s:=s) (d:=opp d) kw.le (fun j l u => (tr.three _ l u).2.1)
  have a1 := height_run (s:=s) (d:=opp a) kv.le (fun j l u => (run _ l u).2.2.1)
  have b1 := height_run (s:=s) (d:=opp e) kw.le (fun j l u => (tr.three _ l u).2.2)
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have bill := loadD101S g.old kv vw run tr.three miss big g.atK tr.onWing (oriented113Q tr).1
  have bank := bank93 s t
  have loss := positiveLoss96 s k w
  have late := over_span (s:=s) wt.le 4 (fun n _ l => g.prior n l)
  rw [side_high s w h] at late
  rw [side_high s k h]
  unfold score94 at price
  omega

theorem pricey123 (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) : 20 ≤ surplusH s t := by
  by_contra! low
  have g := tr.old.gate
  have kt := g.gap
  have kv := tr.old.start
  have wt := tr.before
  have big := fourHigh93 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) g.pos
  have bill := turnCost120 p tr f
    (fun j h l => (range115Q tr h (by omega)).2)
  have l := transfer123 tr
  obtain ⟨c1,c2⟩ := compression118Q tr
  obtain ⟨one,_,kk⟩ := gap120 tr
  have b := height_rate s k (opp e)
  have x := height_rate s k (opp d)
  have pb := move_parity g.old.outerR
  have pg := move_parity g.old.single
  have phase : H s k (opp e)+H s k (opp d)=2*(k:ℤ) ∨
      H s k (opp e)+H s k (opp d)+2 ≤ 2*(k:ℤ) := by omega
  unfold surplusH at *
  unfold lag107 at *
  apply small121 tr <;> unfold tick94 at * <;> try unfold lag107
  all_goals omega

#print axioms pricey123


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Spread122.lean

```lean
import Spread61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n r : ℕ} {a b c : D}

set_option maxHeartbeats 2300000 in
/-- Parity on the two restart dates. If the bill just attains the
previous lower bound, no direction is available to accompany the
three split movers on their preceding turn. -/
theorem debit122 (P₀ n t A B D E X V Y Z F C' E' P R q Q δ α : ℤ)
    (even : P₀%2=0) (pb : n%2=B%2) (pd : n%2=D%2) (sy : α=0 ∨ α=1)
    (p : δ=(2*α-1)*(t%2)) (pn : Q%2=(F+Y+Z)%2)
    (e : n+P₀ ≤ q+B+E) (cm : A ≤ B + 2*C')
    (a : X ≤ 2*P+1-α) (d : D ≤ 2*R+α) (el : E ≤ Y)
    (y : Y ≤ 2*E'+1-α) (z : Z ≤ 2*C'+α)
    (row : n+q ≤ X+D+1) (sharp : n+q ≤ X+D+1-α+V-A+B)
    (cost : 2*B-2*n + 2*C'+2*E'+2*R+2*P+2 ≤ Q-q+A+δ)
    (better : t%2=α → t%2=F%2 →
      2*B-2*n + 2*C'+2*E'+2*R+2*P+4 ≤ Q-q+A+δ)
    (prev : t%2=F%2 ∨ (t%2=Y%2 ∧ E<Y) ∨ (t%2=Z%2 ∧ V<Z)) :
    q+P₀+1 ≤ Q := by
  have cap : δ ≤ α := by rcases sy with h|h <;> rw [h] at p <;> omega
  let b := B+2*E'-n+q-P₀+1-α
  let f := 2*R+2*P-n-q+2
  have b0 : 0 ≤ b := by unfold b;omega
  have f0 : 0 ≤ f := by unfold f;omega
  have low : 1 ≤ b+f := by
    by_contra! bad
    have a1 : b=0 := by omega
    have a2 : f=0 := by omega
    unfold b at a1
    unfold f at a2
    have d1 : D=2*R+α := by omega
    omega
  by_contra! no
  simp only [b,f] at low b0 f0
  have rise : Q=q+P₀ := by omega
  have sat : A=B+2*C' := by omega
  have eq : δ=α := by omega
  have ph : t%2=α := by rcases sy with h|h <;> rw [h] at p <;> omega
  have off : t%2≠F%2 := by intro v;have := better ph v;omega
  rcases prev with g|⟨g,j⟩|⟨g,j⟩
  · exact off g
  · omega
  have tall : n+q ≤ X+D := by omega
  have all : B+2*E'-n+q-P₀+1-α=0 := by omega
  omega

set_option maxHeartbeats 2500000 in
/-- The consecutive case of the first triple between the two restarts
forces an additional unit above the width reserve. -/
theorem spread122 (P₀ : ℤ) (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (gap : lastIdle s t a < t)
    (even : P₀%2=0) (fund : P₀ ≤ bonus_width s (lastIdle s t (opp a)) b) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 →
    high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 - bonus a +
      H s u c - H s n a + H s n b →
    surplusH s n + P₀ + 1 ≤ surplusH s t := by
  intro n u row sharp
  have vn : lastIdle s t b < n := (run_order p prior).1
  have nu : n < u := (run_order p prior).2
  have nt : n < t := nu.trans gap
  have dphase := move_parity ((idle_bounds s t (opp a)).2.2 n le_rfl nt)
  have bphase := move_parity ((idle_bounds s t b).2.2 n vn.le nt)
  have tb := uninterrupted vn.le nt.le
  have td := idle_run s t (opp a)
  have ea := other_axes s a nt.le prior
  have ma := active_mass p.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  obtain ⟨_,bc,bd,be,_,sy⟩ := sign_pattern p.1
  rw [bc] at mc
  rw [bd] at pd
  rw [be] at me
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt.le
  have angle := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angle
  have prev := penultimate61 p prior gap
  have eu := height_mono s (opp b) nu.le
  change u < t at gap
  change H s u a ≤ 2*paid s t a + 1 - bonus a at pa
  change H s n (opp a) ≤ 2*paid s t (opp a)+1-(1-bonus a) at pd
  change H s t (opp a) + n = H s n (opp a) + t at td
  change P₀ ≤ bonus_width s n b at fund
  unfold bonus_width span at fund
  apply debit122 P₀ n t (H s n a) (H s n b) (H s n (opp a)) (H s n (opp b))
    (H s u a) (H s u c) (H s t (opp b)) (H s t c) (H s t (opp c))
    (M s t c) (M s t (opp b)) (paid s t a) (paid s t (opp a)) _ _
    (offsetH t a) (bonus a) even bphase dphase sy rfl
  · have e := side_high s t p.1
    have h := move_parity p.2.1
    have i := move_parity p.2.2.1
    have j := move_parity p.2.2.2.1
    unfold surplusH;omega
  · unfold surplusH;omega
  · omega
  · exact pa
  · omega
  · exact height_mono _ _ nt.le
  · exact me
  · omega
  · unfold surplusH;omega
  · unfold surplusH;omega
  · have fb := (split_accounts p).2.2.2.2
    unfold surplusH offsetH
    linarith only [td,tb,ma,ea,fb]
  · intro hi col
    have fb := split61 p hi col
    unfold surplusH offsetH
    linarith only [td,tb,ma,ea,fb]
  simp only [u] at eu ⊢
  omega

#print axioms spread122
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Middle122.lean

```lean
import Spread122
import Terminal72O
import Surplus121

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

open Align

theorem middle122 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i)
    (gap : lastIdle s t a < t) (base : 19 ≤ surplusH s (lastIdle s t (opp a))) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    let gain := surplusH s u - surplusH s n
    (u:ℤ) - n ≤ gain ∨
    (high s n - 2*(n:ℤ) ≤ span s n a + gain + 1 ∧
      high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 ∧
      high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 - bonus a +
        H s u c - H s n a + H s n b ∧
      (n ≤ 17 ∨ 19 ≤ surplusH s n ∨ 8 ≤ gain ∨
        H s n a + H s n (opp c) + H s n (opp b) + bonus a ≤ 2*(n:ℤ)+3)) ∨
    (high s n - 2*(n:ℤ) ≤ H s n b + H s n c + gain - 1 ∧
      2*H s n b + 2*H s n c + H s n (opp a) ≤ H s n a + 2*(n:ℤ) + gain + 2 ∧
      H s t (opp c) + 2 ≤ t ∧
      2*H s n b + H s n (opp b) + H s n (opp a) + 1 ≤ 2*(n:ℤ) ∧
      2*H s n c + H s n (opp c) + H s n (opp a) + 1 ≤ 2*(n:ℤ)+2*gain ∧
      2*H s n c + H s t (opp c) + H s n (opp a) + 1 ≤ n + (t:ℤ)+gain) := by
  classical
  intro n u gain
  have nu : n < u := (run_order p early).2
  have vn : lastIdle s t b < n := (run_order p early).1
  have ut : u ≤ t := (idle_bounds s t a).1
  have dense (x : ℕ) (xt : x < t) : 3 ≤ (moves s x).card :=
    before_split s x (fun j h => early j (h.trans xt))
  by_cases ex : ∃ r, n ≤ r ∧ r < u ∧ (moves s r).card = 3
  · let r := Nat.find ex
    obtain ⟨nr,ru,three⟩ : n ≤ r ∧ r < u ∧ (moves s r).card = 3 := Nat.find_spec ex
    have tall := over_span (s:=s) nr 4 (by
      intro i ni ir
      have z := dense i (by omega)
      have q : (moves s i).card ≠ 3 := fun e => Nat.find_min ex ir ⟨ni,by omega,e⟩
      omega)
    have past := high_three_window s r u ru.le (fun k _ h => dense k (by omega))
    have cost : (r:ℤ)-n ≤ gain := by unfold gain surplusH;omega
    have rt : r < t := ru.trans_le ut
    have ab := (idle_bounds s t b).2.2 r (by omega) rt
    have ad := (idle_bounds s t (opp a)).2.2 r nr rt
    have oa : ¬active s r a := fun h => early r rt ⟨three,a,h,ad⟩
    have oe : ¬active s r (opp b) := fun h => early r rt ⟨three,b,ab,h⟩
    have cover (d : D) (act : active s r d) : d=opp a ∨ d=b ∨ d=c ∨ d=opp c := by
      have h : d=a ∨ d=opp b ∨ d=opp a ∨ d=b ∨ d=c ∨ d=opp c := by
        rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases d <;> decide
      exact (h.resolve_left (fun e => oa (e ▸ act))).resolve_left (fun e => oe (e ▸ act))
    obtain ⟨k,_,eq,off⟩ := prev_idle (middle_positive p)
    have kick : ∃ k, k+1=n ∧ ¬active s k (opp a) := ⟨k,eq,off⟩
    have ar := rate_from s a nr
    have br := height_run (s:=s) (d:=b) nr
      (fun x nx xr => (idle_bounds s t b).2.2 _ (by omega) (by omega))
    have cr := rate_from s c nr
    have cl := height_mono s c nr
    have dr := rate_from s (opp a) nr
    right
    rcases axis_present three (early r rt) c with ac|ag
    · have og : ¬active s r (opp c) := fun h => early r rt ⟨three,c,ac,h⟩
      have only (d : D) (h : active s r d) : d=opp a ∨ d=b ∨ d=c := by
        rcases cover d h with e|e|e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
        exact (og (e ▸ h)).elim
      obtain ⟨v,w⟩ := alternate50 p.1 nr kick ab ac oa oe og only
      have slow : H s t (opp c)+2 ≤ t := by
        by_contra! bad
        change u < t at gap
        exact og (speed40 (by omega) bad)
      have eb := height_mono s (opp b) nr
      have gc := height_mono s (opp c) nr
      have gr := rate_from s (opp c) rt.le
      have rev : sides a c b := by
        rcases p.1 with ⟨u',v'⟩|⟨u',v'⟩
        · exact Or.inr ⟨v',u'⟩
        exact Or.inl ⟨v',u'⟩
      have ib := isolated60 p.1 nr kick ab oa oe og
      have ic := isolated60 rev nr kick ac oa og oe
      exact Or.inr ⟨by omega,by omega,slow,by omega,by omega,by omega⟩
    have oc : ¬active s r c := fun h => early r rt ⟨three,c,h,ag⟩
    have only (d : D) (h : active s r d) : d=opp a ∨ d=b ∨ d=opp c := by
      rcases cover d h with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact (oc (e ▸ h)).elim
      exact Or.inr (Or.inr e)
    have x := row50 p.1 nr kick ab ag oa only
    left
    constructor
    · unfold span at x ⊢;omega
    constructor
    · have h := height_mono s a ru.le
      unfold span at x
      omega
    constructor
    · have f := row61 p.1 nr kick ab ag oa only
      have h := height_mono s a ru.le
      have w := height_mono s c ru.le
      have u' : M s n c ≤ M s r c := peak_mono _ _ nr
      have v := sharp_corner39 s n
        (show sides (opp b) (opp a) c from by
          rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
      rw [(opp_facts a).2,(opp_facts b).2] at v
      unfold span at f
      omega
    exact .inr (.inl base)
  left
  have tall := over_span (s:=s) nu.le 4 (by
    intro i ni iu
    have z := dense i (by omega)
    have q : (moves s i).card ≠ 3 := fun e => ex ⟨i,ni,iu,e⟩
    omega)
  unfold gain surplusH
  omega




end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Balance122.lean

```lean
import Middle122

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

open Align

set_option maxHeartbeats 2100000 in
/-- At the first split add any even common lower bound for the two
axis reserves to the surplus at the isolated wing's final restart. -/
theorem balance122 (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (P : ℤ) (even : P%2=0)
    (fnA : P ≤ bonus_width s (lastIdle s t (opp a)) a)
    (fnB : P ≤ bonus_width s (lastIdle s t (opp a)) b) :
    surplusH s (lastIdle s t (opp a)) + P + 1 ≤ surplusH s t := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have bn : lastIdle s t b < n := (run_order p prior).1
  have nu : n < u := (run_order p prior).2
  have ut : u < t := by
    have := (finalAdvance103S p prior (r:=n) rfl (n:=u) rfl).2.2
    unfold u at *;omega
  have nt := nu.trans ut
  obtain ⟨z,i,zn,cross⟩ := before121 p prior
  have qz := surplus121 cross
  have qn : 21 ≤ surplusH s n := qz.trans (surplus_before
    (fun k h => prior k (h.trans nt)) zn.le)
  have tr := middle122 p prior ut (by change 19 ≤ surplusH s n;omega)
  change P ≤ bonus_width s n a at fnA
  change P ≤ bonus_width s n b at fnB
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
    simp only [surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ta ua pa pd qt fnA sa none ⊢
    linarith only [p0,nonnegE,h0,qt,ud,td,ta,ua,ma,pa,mb,mc,pd,me,mg,fA,f0,fnA,none,sa,nSum,uSum,tSum]
  · exact spread122 P p prior ut even fnB row sharp
  have h := terminal72O p prior nt ut.le tb ta
  have paid0 := bill_nonneg s t (opp a)
  unfold bonus_width span at fnB
  unfold surplusH at qt alt ⊢
  unfold n u at *
  omega

#print axioms balance122


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Thick119Q.lean

```lean
import Floor119Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

/-- If the surplus at the first triple is only 18, the other gate
direction reaches height 9 already by time 11. -/
theorem thick119Q (tr : Transfer98S s k v r w t d a e i b) (low : surplusH s t ≤ 18) :
    9 ≤ H s (w+1) i ∧ 7 ≤ H s t (opp i) := by
  obtain ⟨_,k4,_,w10,bd,v6⟩ := rare119Q tr low
  obtain ⟨fb,fg,fd,_⟩ := balance119Q tr (narrow119Q tr low).1
  obtain ⟨h,run,_⟩ := relabel115Q tr
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have kw := kv.trans vw
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have off := (oriented113Q tr).1
  have price := unload114Q h big kv vw run miss tr.three off
  have pos := slackPos105O h big
  have pay : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have spare := sparePos94 s w
  have tick : 0 ≤ tick94 w i := by unfold tick94;omega
  have side : sides (opp b) i (opp d) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have top := faceWidth94 s w side
  have bb := (sign_pattern h.shape).2.2.2.2.1
  rw [bb,bd] at top
  have x := height_run kw.le (fun j l q => (tr.three j l q).2.2)
  have y := height_rate s (w+1) (opp d)
  have endD := height_mono s (opp i) (show w+1 ≤ t from tr.before)
  have jump := height_run kv.le (fun j l q => (run j l q).2.2.1)
  have more := (oriented113Q tr).2.2.2
  have loss := positiveLoss96 s k w
  have awake := tr.onWing
  unfold active at awake
  omega

#print axioms thick119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Surplus119Q.lean

```lean
import Thick119Q
import Slack

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b : D}

theorem widthChoice119Q (h : sides d i b) (s : Strategy) (t : ℕ) (x : D) :
    span s t x = span s t d ∨ span s t x = span s t i ∨ span s t x = span s t b := by
  have all : x=d ∨ x=opp d ∨ x=i ∨ x=opp i ∨ x=b ∨ x=opp b := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases x <;> decide
  unfold span
  rcases all with q|q|q|q|q|q <;> rw [q] <;>
    simp only [(opp_facts d).2,(opp_facts i).2,(opp_facts b).2,add_comm,or_true,true_or]

theorem extra119Q (tr : Transfer98S s k v r w t d a e i b) (low : surplusH s t ≤ 18) (x : D) :
    (t:ℤ) + 2 ≤ span s t x := by
  obtain ⟨_,k4,t14,w10,bd,_⟩ := rare119Q tr low
  obtain ⟨fb,fg,fd,_⟩ := balance119Q tr (narrow119Q tr low).1
  obtain ⟨live,wing⟩ := thick119Q tr low
  have h := (relabel115Q tr).1
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have rim := tight119Q h prior
  have hold := height_mono s i (show w+1 ≤ t from tr.before)
  have grow := height_mono s b (show k ≤ t by omega)
  have stop := height_mono s d (show w ≤ t by omega)
  have zero := h_lo s k d
  have kv := tr.old.start
  have full (n) (l : k ≤ n) (q : n < t) := range115Q tr l (by omega)
  have one := height_run (show k ≤ t by omega) (fun n l q => (full n l q).1)
  have two := height_run (show k ≤ t by omega) (fun n l q => (full n l q).2)
  have cd := height_run (show k ≤ w by omega) (fun n l q => (tr.three n l q).1)
  have way := widthChoice119Q h.shape s t x
  unfold span at way ⊢
  omega

/-- The surplus and any of the three width reserves at the first
triple together reach at least 38. -/
theorem surplus119Q (tr : Transfer98S s k v r w t d a e i b) (x : D) :
    38 ≤ surplusH s t + bonus_width s t x := by
  rcases le_or_gt (surplusH s t) 18 with low|high
  · have q := (rare119Q tr low).1
    have width := extra119Q tr low x
    unfold surplusH at q
    unfold surplusH bonus_width
    omega
  have width := width96 tr.old.gate.prior x
  unfold surplusH at high
  unfold surplusH bonus_width
  omega

#print axioms extra119Q
#print axioms surplus119Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Clock118Q.lean

```lean
import Compression118Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y z : D}

/-- Two forms of the original restart bills. The first keeps the actual
height of the isolated side at the first triple instead of discarding it. -/
theorem clock118Q (h : pattern s n x y z) (prior : ∀ j < n, ¬splitAt s j)
    (early : priorFour93 s t) :
    surplusH s t ≤ surplusH s (lastIdle s n (opp x)) ∧
    2*surplusH s (lastIdle s n (opp x)) + H s t (opp x) + 1 ≤ n ∧
    surplusH s (lastIdle s n (opp x)) + H s (lastIdle s n x) y ≤ (n:ℤ)+1 ∧
    2*surplusH s (lastIdle s n (opp x)) + 2 ≤ n := by
  have tr := (start117Q h prior early).1
  have ru := (run_order h prior).2
  have un := (idle_bounds s n x).1
  have earlyPay := over_span (s:=s) tr.le 3
    (fun j _ l => before_split s j (fun q u => prior q (by omega)))
  have latePay := over_span (s:=s) ru.le 3
    (fun j _ l => before_split s j (fun q u => prior q (by omega)))
  obtain ⟨one,two⟩ := limits_at_restart h prior rfl
  have old := (split_horizon h prior rfl).1
  have edge := through_b h prior
  have cap := height_rate s (lastIdle s n x) (opp z)
  have init : H s t (opp x) ≤ baseH s n (opp x) := height_mono s (opp x) tr.le
  obtain ⟨byx,_,_,_,_,alt⟩ := sign_pattern h.1
  have off : offsetH n x ≤ bonus x := by
    unfold offsetH
    rcases alt with p|p <;> rw [p] <;> omega
  unfold surplusH at one two old ⊢
  omega

theorem geometry118Q (h : sides d i b) (corner : sides x y z) (old : y=opp b ∨ y=opp d) :
    (x=i ∨ x=opp i) ∨ (x=opp b ∨ x=opp d) := by
  have side : sides y x (opp z) := by
    rcases corner with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> unfold sides <;> decide
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases old with rfl|rfl <;>
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩ <;> fin_cases d <;> decide

#print axioms clock118Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Early118Q.lean

```lean
import Clock118Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y z : D}

/-- When the latest of the two restarts is on a survivor's axis,
its last run starts at least a turn after the first possible pause. -/
theorem wake118Q (tr : Transfer98S s k v r w t d a e i b)
    (h : pattern s n x y z) (prior : ∀ j < n, ¬splitAt s j)
    (hit : x=opp b ∨ x=opp d) :
    w+v+4 ≤ lastIdle s n x := by
  have g := tr.old.gate
  have kt : k ≤ t := by have := g.gap; omega
  have ru := (run_order h prior).2
  have start := (start117Q h prior g.prior).1
  by_contra! no
  have live : ∀ j, k ≤ j → j < lastIdle s n x → active s j x := by
    intro j kj ju
    have pair := range115Q tr kj (by omega)
    rcases hit with p|p <;> rw [p] <;> tauto
  have ku : k < lastIdle s n x := by omega
  unfold lastIdle at no live ku
  split at ku
  · omega
  rename_i absent
  rw [if_neg absent] at no live
  rcases pause_cases s n x with p|p
  · have pos := g.pos
    omega
  exact p.2 (live _ (by omega) (Nat.lt_succ_self _))

theorem early118Q (tr : Transfer98S s k v r w t d a e i b)
    (h : pattern s n x y z) (prior : ∀ j < n, ¬splitAt s j)
    (survivor : y=opp b ∨ y=opp d)
    (run : ∀ j, k ≤ j → j ≤ n → active s j y) :
    surplusH s (lastIdle s n (opp x)) + 2*(v:ℤ) + 7 ≤ n := by
  have g := tr.old.gate
  have kt : k ≤ t := by have := g.gap; omega
  obtain ⟨gap,lag⟩ := compression118Q tr
  unfold tick94 at gap lag
  obtain ⟨late,one,two,_⟩ := clock118Q h prior g.prior
  rcases geometry118Q (relabel115Q tr).1.shape h.1 survivor with first|first
  · have reserve := reserve118Q tr
    have old := height_mono s (opp x) kt
    have big : span s k i - k ≤ H s k (opp x) := by
      have a₀ := height_rate s k i
      have d₀ := height_rate s k (opp i)
      unfold span
      rcases first with p|p
      · rw [p]
        omega
      rw [p,(opp_facts i).2]
      omega
    omega
  have u := wake118Q tr h prior first
  have kw : k < w := by have := tr.old.start; have := tr.old.gap; have := tr.order; omega
  have ku : k ≤ lastIdle s n x := by omega
  have un := (idle_bounds s n x).1
  have rise := height_run ku (fun j l q => run j l (q.le.trans un))
  have cap₁ := height_rate s k (opp b)
  have cap₂ := height_rate s k (opp d)
  rcases survivor with p|p <;> rw [p] at rise two <;> omega

#print axioms early118Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## First118Q.lean

```lean
import Early118Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k j m n : ℕ} {a d e i : D}

variable {v r w t : ℕ} {b x y z : D}

theorem width118Q (tr : Transfer98S s k v r w t d a e i b) :
    v+4 ≤ w ∧ (k:ℤ)+9 ≤ surplusH s t := by
  have lag := (compression118Q tr).2
  have kv := tr.old.start
  have x := height_rate s k (opp b)
  have y := height_rate s k (opp d)
  have reserve := reserve118Q tr
  unfold tick94 at lag
  omega

/-- Let n be the first split, v the first missed wing after the fork,
and r₀ the start of the later isolated direction's last run. Then
n ≥ Q(r₀) + 2v + 7, where Q(j) is high(j) - 3j. -/
theorem first118Q (tr : Transfer98S s k v r w t d a e i b)
    (h : pattern s n x y z) (prior : ∀ j < n, ¬splitAt s j) :
    surplusH s (lastIdle s n (opp x)) + 2*(v:ℤ) + 7 ≤ n := by
  have g := tr.old.gate
  have kt : k ≤ t := by have := g.gap; omega
  rcases le_or_gt (2*(w+v)+6) n with l|l
  · have cap := (clock118Q h prior g.prior).2.2.2
    have gap := (width118Q tr).1
    omega
  rcases long116Q tr with full|full
  · have run := fun j kj (jn : j ≤ n) => full j kj (by omega)
    have eq := latest117Q h prior g.prior g.pos kt run
    exact early118Q tr h prior (.inl eq.symm) (eq ▸ run)
  have run := fun j kj (jn : j ≤ n) => full j kj (by omega)
  have eq := latest117Q h prior g.prior g.pos kt run
  exact early118Q tr h prior (.inr eq.symm) (eq ▸ run)

theorem firstSplit118Q (tr : Transfer98S s k v r w t d a e i b)
    (split : splitAt s n) (prior : ∀ j < n, ¬splitAt s j) :
    surplusH s t + 2*(v:ℤ) + 7 ≤ n ∧ 3*k+18 ≤ n := by
  obtain ⟨x,y,z,h⟩ := orient split
  have up := (clock118Q h prior tr.old.gate.prior).1
  have low := first118Q tr h prior
  have gap := (width118Q tr).2
  have kv := tr.old.start
  omega

#print axioms width118Q
#print axioms first118Q
#print axioms firstSplit118Q

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split123.lean

```lean
import Price123
import Balance122
import Surplus119Q
import First118Q

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem reserve123 (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (cheap : surplusH s z ≤ 23) : 20 ≤ surplusH s t := by
  by_contra! low
  obtain ⟨rfl,rfl,small⟩ := local120 tr (by omega)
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
  obtain ⟨one,two⟩ := pocket121 tr
  have qty := (floor119Q tr).2.2
  have pair := shield118S side start g.prior (by omega) p.clean p.triple (by omega)
  exact (not_le_of_gt low) (pricey123 p tr small ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩)

theorem restart123 (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    let n := lastIdle s t (opp a)
    21 ≤ surplusH s n ∧ (∀ d, 18 ≤ bonus_width s n d) ∧
    (surplusH s n ≤ 23 → ∀ d, 20 ≤ bonus_width s n d) := by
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
  obtain ⟨k,u,f,g,gate⟩ := gate94 prior (Nat.find_spec ex)
  obtain ⟨v,r,x,l,bill⟩ := rebound97S gate
  obtain ⟨w,tr⟩ := transfer98S bill
  have base (d : D) : surplusH s y ≤ bonus_width s n d := by
    have h := reserve_span s d (yz.trans zn.le) cn
    have z1 := width96 prior d
    unfold bonus_width surplusH n
    omega
  exact ⟨qz.trans lift,fun d => (floor119Q tr).2.2.trans (base d),fun low d =>
    (reserve123 cross tr yz (lift.trans low)).trans (base d)⟩

/-- Uniformly across strategies and orientations, at least 42
units of three-mover surplus have been accrued by the first split. -/
theorem pattern123 (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    42 ≤ surplusH s t := by
  obtain ⟨first,wide,strong⟩ := restart123 p pre
  by_cases cheap : surplusH s (lastIdle s t (opp a)) ≤ 23
  · have bound := balance122 p pre 20 (by decide) (strong cheap a) (strong cheap b)
    omega
  have bound := balance122 p pre 18 (by decide) (wide a) (wide b)
  omega

theorem split123 (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 42 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  exact pattern123 p prior

#print axioms reserve123
#print axioms pattern123
#print axioms split123


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Narrow124.lean

```lean
import Split123

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem tight124 (tr : Transfer98S s k v r w t d a e i j)
    (eq : (w:ℤ)-v-tick94 v i-tick94 w i = 4) :
    2 ≤ (v:ℤ)-k+tick94 v i ∧ (k=4 → bonus d=1) := by
  have g := tr.old.gate
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have h := (relabel115Q tr).1
  obtain ⟨fb,fg,fd,fa⟩ := balance119Q tr eq
  have line := rim111Q h prior
  have p := move_parity h.middle
  have price := weight119Q tr
  have m := bonus_upper s k i
  have ba := (sign_pattern h.shape).1
  have lo := lower119Q h g.pos
  have tight : H s k d = 1 - bonus d := by omega
  have kv := tr.old.start
  have p0 := (sign_pattern h.shape).2.2.2.2.2
  unfold tick94 at *
  omega

theorem clock124 (tr : Transfer98S s k v r w t d a e i j) :
    (w:ℤ)-v-tick94 v i-tick94 w i = 4 ∧ 2 ≤ (v:ℤ)-k+tick94 v i ∧ (k=4 → bonus d=1) ∨
    (w:ℤ)-v-tick94 v i-tick94 w i = 6 ∧ (5 ≤ k ∨ 2 ≤ (v:ℤ)-k+tick94 v i) ∨
    8 ≤ (w:ℤ)-v-tick94 v i-tick94 w i := by
  have x := height_rate s k (opp j)
  have y := height_rate s k (opp d)
  have gap := (compression118Q tr).2
  have kv := tr.old.start
  have age := (gap120 tr).2.2
  have parity : ((w:ℤ)-v-tick94 v i-tick94 w i)%2 = 0 := by unfold tick94; omega
  by_cases eq : (w:ℤ)-v-tick94 v i-tick94 w i = 4
  · exact .inl ⟨eq,tight124 tr eq⟩
  right
  by_cases more : 8 ≤ (w:ℤ)-v-tick94 v i-tick94 w i
  · exact .inr more
  have six : (w:ℤ)-v-tick94 v i-tick94 w i = 6 := by omega
  refine .inl ⟨six,?_⟩
  by_contra! bad
  have tick : 0 ≤ tick94 v i := by unfold tick94;omega
  exact neverSix119Q tr six (by omega) (by omega) (by omega)

theorem local124 (tr : Transfer98S s k v r w t d a e i j)
    (small : surplusH s t ≤ 21) : i=a ∧ j=e ∧ t ≤ w+v+2 := by
  have g := tr.old.gate
  have kv := tr.old.start
  have cmp := clock124 tr
  have fee := thick120 tr
  have kk := (gap120 tr).2.2
  have wt := tr.before
  have early : t ≤ w+v+2 := by
    unfold tick94 at *
    unfold surplusH at small
    omega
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


#print axioms local124


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Clock125.lean

```lean
import Narrow124

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem thin125 (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) (low : surplusH s t ≤ 21) :
    (k=4 ∧ bonus d=1 ∧ (w:ℤ)-v-tick94 v a-tick94 w a = 4 ∨
      k=5 ∧ surplusH s t = 21 ∧ (w:ℤ)-v-tick94 v a-tick94 w a ≤ 6) ∧
      lag107 s k a = 1 ∧ t ≤ w+7 := by
  have kv := tr.old.start
  have u := clock124 tr
  have l := thick120 tr
  have bill := turnCost120 p tr f (fun j h q => (range115Q tr h (by omega)).2)
  have w0 := (compression118Q tr).1
  have ⟨one,_,kk⟩ := gap120 tr
  unfold lag107 surplusH tick94 at *
  rcases u with u|u|u <;> omega

theorem last125 (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) (low : surplusH s t ≤ 21) :
    ∀ j, w < j → j < t → active s j a := by
  have bound := (thin125 p tr early f low).2.2
  have g := tr.old.gate
  have h := g.old.shape
  have old := (gap120 tr).1
  intro m wm mt
  by_contra off
  have side : sides a (opp e) d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cost := delay94 side mt off f.start
  have loss := positiveLoss96 s m t
  have lag := lagWing120 tr
  have mono := lagMono107 s a wm.le
  have large := thick120 tr
  have kv := tr.old.start
  unfold lag107 tick94 at *
  omega

#print axioms last125


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Window125.lean

```lean
import Clock125

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem mark125 (tr : Transfer98S s k v r w t d a e a e) :
    (v:ℤ)+1+tick94 v a+tick94 w a + 2*bonus d +
       (H s k (opp e)-k) + ((k:ℤ)-H s k (opp d)) ≤ H s (w+1) a := by
  have g := tr.old.gate
  have h := g.old
  have prior : priorFour93 s k := fun n l => g.prior n (by have := g.gap; omega)
  have big := fourHigh93 prior g.pos
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have kw := kv.trans vw
  have miss := tr.old.quiet _ le_rfl (by have := tr.old.gap; omega)
  have off := (oriented113Q tr).1
  have price := unload114Q h big kv vw tr.old.held miss tr.three off
  have pos := slackPos105O h big
  have pay : 0 ≤ paid s k (opp d) := nonneg _ _ _
  have spare := sparePos94 s w
  have side : sides (opp e) a (opp d) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have top := faceWidth94 s w side
  obtain ⟨ba,_,_,_,bb,alt⟩ := sign_pattern h.shape
  rw [bb] at top
  have x := height_run kw.le (fun j l q => (tr.three j l q).2.2)
  have y := height_rate s (w+1) (opp d)
  unfold tick94 at *
  rcases alt with h0|h0 <;> rw [h0] at top <;> omega

theorem five125 (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) (low : surplusH s t ≤ 21) :
    k=5 ∧ surplusH s t = 21 ∧ (w:ℤ)-v-tick94 v a-tick94 w a ≤ 6 := by
  rcases (thin125 p tr early f low).1 with ⟨k4,bd,delta⟩|h
  · exfalso
    have kv := tr.old.start
    have wt := tr.before
    have vt : v+1 ≤ t := by have := tr.old.gap;have := tr.order;omega
    have bill := mark125 tr
    obtain ⟨fb,fg,fd,fa⟩ := balance119Q tr delta
    have cap := miss116O p tr f
    have ga := height_run (s:=s) (d:=opp d) vt
      (fun j l r => (range115Q tr (show k ≤ j by omega) (by omega)).2)
    have aa := height_run (s:=s) (d:=a) (show w+1 ≤ t by omega)
      (last125 p tr early f low)
    have rate := rate_from s a (show k+1 ≤ v+1 by omega)
    have old := tr.old.gate.old.leftOff
    unfold active at old
    omega
  exact h

#print axioms five125


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## End126.lean

```lean
import Window125

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

/-- The pause at w costs two missed steps by parity. On the other
axis charge the wing's total growth to the rate-four excess. -/
theorem shield126 (tr : Transfer98S s k v r w t d a e a e) :
    8 ≤ min (extra s t a) (extra s t (opp d)) := by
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
  have late : (k:ℤ)+6 ≤ w := by
    have := clock124 tr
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
  unfold active at off off2 quiet
  unfold lag107 span at *
  unfold extra
  rw [(opp_facts d).2]
  omega

theorem lag126 (tr : Transfer98S s k v r w t d a e a e) (x : D) :
    1 ≤ lag107 s t x := by
  have g := tr.old.gate
  have kt := g.gap
  have way := widthChoice119Q g.old.shape s t x
  have ⟨a1,c1,_⟩ := gap120 tr
  have ma := lagMono107 s a (show k ≤ t by omega)
  have mc := lagMono107 s d (show k ≤ t by omega)
  have miss := g.old.rightOff
  have me := rate_from s e (show k+1 ≤ t by omega)
  have old := height_rate s k e
  have endB := height_rate s t (opp e)
  unfold active at miss
  unfold lag107 at *
  unfold span at *
  omega

#print axioms shield126


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Window119O.lean

```lean
import Reserve118O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

noncomputable def idle119O (s : Strategy) (t y : ℕ) : ℤ :=
  (y:ℤ)-t-(surplusH s y-surplusH s t)

noncomputable def pitch119O (s : Strategy) (t : ℕ) (d a e : D) : ℤ :=
  score94 s t d a e + 1 - 2*(credit s t univ-3)

theorem pay119O (f : Hold110 s t z d a e) (ty : t ≤ y) (lo : y ≤ Y) (hi : Y ≤ z) :
    H s Y d - H s y d ≤ surplusH s Y - surplusH s y := by
  induction Y,lo using Nat.le_induction with
  | base => omega
  | succ j tj ih =>
    have prev := ih (by omega)
    have count := before_split s j (fun k l => f.clear k (by omega))
    have rise := high_step s j
    have x := height_change s j d
    change H s (j+1) d - _ ≤ surplusH s (j+1) - _
    unfold surplusH at prev ⊢
    rcases count.eq_or_lt with w|w
    · have off : ¬active s j d := by
        intro bad
        have hit : d ∈ moves s j := mem_filter.mpr ⟨mem_univ _,bad⟩
        rw [stable110 f (ty.trans tj) (by omega) w.symm] at hit
        rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
      unfold active at off
      omega
    omega

theorem wide119O (f : Hold110 s t z d a e) (ty : t ≤ y) (lo : y ≤ Y) (hi : Y ≤ z)
    (first : (moves s y).card = 3) (last : (moves s Y).card = 3)
    (space : pitch119O s t d a e ≤ idle119O s y Y) :
    ¬Short97O s y Y a (opp e) d := by
  intro short
  have fee := end117O f.hint (stable110 f ty (lo.trans hi) first)
  have pay := pay119O f ty lo hi
  have off : ¬active s Y d := by
    intro bad
    have hit : d ∈ moves s Y := mem_filter.mpr ⟨mem_univ _,bad⟩
    rw [stable110 f (ty.trans lo) hi last] at hit
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> revert hit <;> decide
  have old := (f.pair y ty (lo.trans hi)).1
  have lim := height_change s y (opp e)
  have live1 := height_run (s:=s) (d:=a) ty
    (fun j l u => (f.pair _ l (u.le.trans (lo.trans hi))).1)
  have live2 := height_run (s:=s) (d:=opp d) ty
    (fun j l u => (f.pair _ l (u.le.trans (lo.trans hi))).2)
  have x := bonus_upper s y d
  have h := bonus_upper s y e
  have eway := height_mono s e ty
  have bill : credit s t univ ≤ credit s y univ := credit_mono s _ ty
  have spare := sparePos94 s y
  have sg : sgn a = 2*bonus a - 1 := by fin_cases a <;> decide
  obtain ⟨ba,be,_,_,_,alt⟩ := sign_pattern f.hint
  unfold active at off old
  unfold pitch119O score94 idle119O at space
  unfold Short97O at short
  rw [sg,ba] at short
  rw [be] at h
  rcases alt with b|b <;> rw [b] at space fee x h short <;> omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rent119O.lean

```lean
import Window119O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

theorem rent119O (f : Hold110 s t z d a e) (ty : t ≤ y) (lo : y ≤ Y) (hi : Y ≤ z)
    (first : (moves s y).card = 3) (last : (moves s Y).card = 3)
    (space : pitch119O s t d a e ≤ idle119O s y Y) :
    H s t (opp d) + H s t (opp e) + 2*M s t e +
      2*max 1 (M s (lastIdle s t a) d) + bonus d +
      (1-2*bonus d)*((y:ℤ)%2) ≤ 2*(t:ℤ) + 4 + gap118O s t y (opp e) +
      2*(M s Y d - M s y d + credit s z univ - credit s t univ) := by
  have side : sides a (opp e) d := by
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨atT,_,run⟩ := idle_bounds s t a
  have onA (j : ℕ) (l : lastIdle s t a ≤ j) (m : j ≤ y) : active s j a := by
    rcases lt_or_ge j t with u|u
    · exact run j l u
    exact (f.pair j u (m.trans (lo.trans hi))).1
  have upper := (runFifth105O side (atT.trans ty) lo (idle117O s t a) onA).resolve_right
    (wide119O f ty lo hi first last space)
  have lower := end117O f.hint (stable110 f ty (lo.trans hi) first)
  have live := height_run (s:=s) (d:=opp d) ty
    (fun j l u => (f.pair _ l (u.le.trans (lo.trans hi))).2)
  have eway : M s t e ≤ M s y e := peak_mono _ _ ty
  have bill : credit s t univ ≤ credit s y univ := credit_mono s _ ty
  have endBill : credit s Y univ ≤ credit s z univ := credit_mono s _ hi
  have spare := sparePos94 s y
  unfold gap118O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Visit119O.lean

```lean
import Rent119O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

structure Visit119O (s : Strategy) (t y Y z : ℕ) (d a e : D) : Prop where
  ty : t ≤ y
  lo : y ≤ Y
  hi : Y ≤ z
  first : (moves s y).card = 3
  last : (moves s Y).card = 3
  space : pitch119O s t d a e ≤ idle119O s y Y

theorem shiftVisit119O (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e) :
    Visit119O s t y Y z (opp a) (opp d) e := by
  refine ⟨u.ty,u.lo,u.hi,u.first,u.last,?_⟩
  have q := u.space
  unfold pitch119O score94 at q ⊢
  rw [(opp_facts a).2,(sign_pattern f.hint).2.2.2.1]
  omega

set_option maxHeartbeats 800000 in
theorem charge119O (p : Threshold106 s z i) (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e) (k : ℕ) :
    (H s (lastIdle s t a) d - H s k d) + gap118O s k t a +
      2*used118O s k t d a e + (H s z e-H s t e) +
      2*(credit s t univ-3) + (high s k-4*(k:ℤ)) +
      (H s k (opp d) + H s k e - H s k (opp a) - bonus d) ≤
      7 + 2*(M s Y d-M s y d) + gap118O s k y (opp e) := by
  have rent := rent119O f u.ty u.lo u.hi u.first u.last u.space
  have pool := endCredit118O p f
  have m := bonus_upper s t e
  have r := bonus_upper s (lastIdle s t a) d
  have be := (sign_pattern f.hint).2.1
  have bd := (sign_pattern f.hint).2.2.2.2.2
  rw [side_high s k f.hint]
  unfold gap118O at rent ⊢
  unfold used118O
  unfold score94 at pool ⊢
  rcases bd with b|b <;> rw [b] at rent <;> omega



end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Mark119O.lean

```lean
import Visit119O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

noncomputable def mark119O (s : Strategy) (k t : ℕ) (d a e : D) : ℤ :=
  (H s (lastIdle s t a) d - H s k d) + gap118O s k t a +
    (H s k (opp d) + H s k e - H s k (opp a) - bonus d)

theorem fork119O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    (v:ℤ)-k + 7 ≤ mark119O s k t d a e ∨
    (v:ℤ)-k + 8 + 4*(credit s t univ-3) ≤ mark119O s k t (opp a) (opp d) e := by
  by_cases on : gap118O s k t (opp d) = 0
  · left
    have kv := tr.old.start
    have vr := tr.old.gap
    have rw := (oriented113Q tr).2.2.1
    have wt := tr.before
    have g := tr.old.gate
    have old := g.old.leftOff
    unfold active at old
    have self := height_change s k a
    have first := rate_from s (opp d) (show k ≤ v+1 by omega)
    have next := rate_from s a (show k+1 ≤ v+1 by omega)
    have cost := miss116O p tr f
    have ht := (idle_bounds s t a).1
    have run := uninterrupted (s:=s) (d:=a) le_rfl ht
    have late : v+3 ≤ lastIdle s t a := by
      unfold gap118O at on
      rcases le_total (v+1) (lastIdle s t a) with h|h
      · have lim := height_mono s a h
        omega
      have lim := uninterrupted h (show v+1 ≤ t by omega)
      omega
    have advance := height_run (s:=s) (d:=d) (show k ≤ v+3 by omega)
      (fun j l u => (tr.three j l (by omega)).1)
    have later := height_mono s d late
    have lim := (rim118O tr).1
    unfold mark119O gap118O
    unfold gap118O at on
    omega
  right
  have kv := tr.old.start
  have vr := tr.old.gap
  have rw := tr.order
  have wt := tr.before
  have g := tr.old.gate
  have jump := height_run (s:=s) (d:=opp d) (show k ≤ w by omega)
    (fun j l u => (tr.three _ l u).2.1)
  have late : w+1 ≤ lastIdle s t (opp d) := by
    by_contra! early
    have run := uninterrupted (show lastIdle s t (opp d) ≤ w by omega) wt.le
    unfold gap118O at on
    omega
  have miss : 2 ≤ gap118O s k t (opp d) := by
    have before := move_parity g.old.single
    have after := move_parity (f.pair _ le_rfl f.order).2
    have cap := rate_from s (opp d) (show k ≤ t by omega)
    unfold gap118O at on ⊢
    omega
  have start := height_run (s:=s) (d:=opp a) kv.le (fun j l u => (tr.old.held _ l u).2.2.1)
  have stop := (oriented113Q tr).1
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have load := loadD101S g.old kv (by omega) tr.old.held tr.three
    (tr.old.quiet _ le_rfl (by omega)) big g.atK tr.onWing stop
  have loss := positiveLoss96 s k w
  have back := tr.onWing
  unfold active at back
  have cap := height_mono s (opp a) late
  have rim := (rim118O tr).2
  obtain ⟨_,_,_,bd,_,_⟩ := sign_pattern f.hint
  unfold mark119O
  rw [(opp_facts a).2,(opp_facts d).2,bd]
  unfold tick94 at load
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price119O.lean

```lean
import Mark119O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

noncomputable def price119O (s : Strategy) (k t z : ℕ) (d a e : D) : ℤ :=
  mark119O s k t d a e - 7 + 2*used118O s k t d a e +
    (H s z e - H s t e) + 2*(credit s t univ-3) +
    (high s k-4*(k:ℤ)) - gap118O s k z (opp e)

theorem price119O_le (p : Threshold106 s z i) (f : Hold110 s t z d a e)
    (u : Visit119O s t y Y z d a e) (k : ℕ) :
    price119O s k t z d a e ≤ 2*(M s Y d - M s y d) := by
  have rent := charge119O p f u k
  have cap := rate_from s (opp e) (u.lo.trans u.hi)
  unfold price119O mark119O
  unfold gap118O at rent ⊢
  omega

theorem price119O_ge (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    (v:ℤ)-k + 2*used118O s k t d a e + (H s z e - H s t e) +
        2*(credit s t univ-3) + (high s k-4*(k:ℤ)) - gap118O s k z (opp e) ≤
      max (price119O s k t z d a e) (price119O s k t z (opp a) (opp d) e) := by
  have h := fork119O p tr f
  have swap : used118O s k t (opp a) (opp d) e = used118O s k t d a e := by
    unfold used118O score94
    rw [(opp_facts a).2,(sign_pattern f.hint).2.2.2.1]
    omega
  have bank := bank93 s t
  unfold price119O
  rw [swap]
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Slot119O.lean

```lean
import Price119O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

theorem slot119O (f : Hold110 s t z d a e) {x : ℤ} (lo : t ≤ Y) (hi : Y ≤ z)
    (last : (moves s Y).card = 3) (pos : 0 ≤ x) (cap : x ≤ idle119O s t Y) :
    ∃ y, t ≤ y ∧ y ≤ Y ∧ (moves s y).card = 3 ∧ idle119O s t y = x := by
  classical
  rcases cap.eq_or_lt with h|h
  · exact ⟨Y,lo,le_rfl,last,h.symm⟩
  have ex : ∃ j, t ≤ j ∧ x < idle119O s t j := ⟨Y,lo,h⟩
  obtain ⟨tj,more⟩ := Nat.find_spec ex
  have bound := Nat.find_min' ex (show t ≤ Y ∧ x < idle119O s t Y from ⟨lo,h⟩)
  have early : t < Nat.find ex := by
    by_contra! bad
    rw [show Nat.find ex = t by omega] at more
    unfold idle119O at more
    omega
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  rw [eq] at early more bound
  change x < idle119O s t (j+1) at more
  have prev : idle119O s t j ≤ x :=
    le_of_not_gt (fun g => Nat.find_min ex (show j < Nat.find ex by omega) ⟨by omega,g⟩)
  have cost := high_step s j
  have rate := before_split s j (fun q l => f.clear q (by omega))
  refine ⟨j,by omega,by omega,?_⟩
  unfold idle119O surplusH at prev more ⊢
  omega

theorem pitchPos119O (p : Threshold106 s z i) (f : Hold110 s t z d a e) :
    1 ≤ pitch119O s t d a e := by
  have x := endCredit118O p f
  have h := height_mono s e f.order
  have mono : credit s t univ ≤ credit s z univ := credit_mono s _ f.order
  unfold pitch119O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series119O.lean

```lean
import Slot119O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y m : ℕ} {i : D}

theorem series119O (p : Threshold106 s z i) (f : Hold110 s t z d a e)
    (lo : t ≤ Y) (hi : Y ≤ z) (last : (moves s Y).card = 3)
    (gap : (m:ℤ) * pitch119O s t d a e = idle119O s t Y) (k : ℕ) :
    (m:ℤ) * price119O s k t z d a e ≤ 2*(M s Y d - M s t d) := by
  induction m generalizing Y with
  | zero =>
    have mono : M s t d ≤ M s Y d := peak_mono _ _ lo
    simp only [Nat.cast_zero,zero_mul]
    omega
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at gap ⊢
    have pos := pitchPos119O p f
    have nonneg : 0 ≤ (m:ℤ) * pitch119O s t d a e :=
      mul_nonneg (by omega) (by omega)
    obtain ⟨j,tj,jy,first,eq⟩ := slot119O f lo hi last nonneg (by omega)
    have old := ih tj (jy.trans hi) first eq.symm
    have cost := price119O_le p f (y:=j) (Y:=Y) ⟨tj,jy,hi,first,last,by
      unfold idle119O at eq gap ⊢
      omega⟩ k
    omega

theorem sum119O (p : Threshold106 s z i) (f : Hold110 s t z d a e)
    (gap : (m:ℤ) * pitch119O s t d a e ≤ idle119O s t z) (k : ℕ) :
    (m:ℤ) * price119O s k t z d a e ≤ 1 + (surplusH s z - surplusH s t) := by
  have pos := pitchPos119O p f
  have h := mul_nonneg (show 0 ≤ (m:ℤ) by omega) (show 0 ≤ pitch119O s t d a e by omega)
  obtain ⟨y,ty,yz,last,eq⟩ := slot119O f f.order le_rfl p.triple h gap
  have prior := series119O p f ty yz last eq.symm k
  have mono : M s y d ≤ M s z d := peak_mono _ _ yz
  have cap : 2*M s z d - bonus d ≤ H s z d := short_step s z d
  have low := bonus_upper s t d
  have rise := pay117O f f.order le_rfl
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Repeat119O.lean

```lean
import Series119O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {i : D}

/-- The same endpoint must fund each disjoint interval of sufficient
net length, even when the middle direction is allowed to pause. -/
theorem repeat119O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e)
    (slots : (m:ℤ) * (score94 s t d a e + 1 - 2*(credit s t univ-3)) ≤
      lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1) :
    (m:ℤ) * ((v:ℤ)-k + 2*used118O s k t d a e + (H s z e-H s t e) +
      2*(credit s t univ-3) + (high s k-4*(k:ℤ)) - gap118O s k z (opp e)) ≤
    1 + (surplusH s z - surplusH s t) := by
  have bound := clock107 p f.order
  have enough : (m:ℤ) * pitch119O s t d a e ≤ idle119O s t z := by
    unfold pitch119O idle119O
    omega
  have same : pitch119O s t (opp a) (opp d) e = pitch119O s t d a e := by
    unfold pitch119O score94
    rw [(opp_facts a).2,(sign_pattern f.hint).2.2.2.1]
    omega
  have one := sum119O p f enough k
  rw [←same] at enough
  have two := sum119O p (shift118O f) enough k
  refine le_trans (mul_le_mul_of_nonneg_left (price119O_ge p tr f)
    (show 0 ≤ (m:ℤ) by omega)) ?_
  rcases le_total (price119O s k t z d a e) (price119O s k t z (opp a) (opp d) e) with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Middle120O.lean

```lean
import Repeat119O
import Middle112S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m b : ℕ} {i : D}

theorem middle120O (f : Hold110 s t z d a e) (tb : t ≤ b) (bz : b < z)
    (off : ¬active s b (opp e)) :
    ((b:ℤ)-t) + lag107 s t e - 2*score94 s t d a e +
      (H s b e - H s t e) + 2*loss94 s t b ≤ surplusH s z - surplusH s t := by
  have side : sides a (opp e) d := by
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have fee := middle112S side f.start tb (fun j l h => f.pair j l (h.trans bz.le)) off
  rw [(opp_facts e).2,(sign_pattern f.hint).1] at fee
  have n := before_split s b (fun j l => f.clear j (by omega))
  have rise := high_step s b
  have way := over_span (s:=s) (show b+1 ≤ z by omega) 3
    (fun j _ u => before_split s j (fun h l => f.clear h (by omega)))
  rcases n.eq_or_lt with h|h
  · have hit : opp e ∈ moves s b := by rw [stable110 f tb bz.le h.symm]; simp
    exact (off (mem_filter.mp hit).2).elim
  unfold lag107 span score94 surplusH
  omega

theorem didMiss120O (f : Hold110 s t z d a e) (gap : gap118O s t z (opp e) ≠ 0) :
    ∃ b, t ≤ b ∧ b < z ∧ ¬active s b (opp e) ∧
      gap118O s t z (opp e) + H s b (opp e)-H s t (opp e) = (b:ℤ)+1-t := by
  have order := f.order
  have late : t < lastIdle s z (opp e) := by
    by_contra! bad
    have full := uninterrupted bad order
    unfold gap118O at gap
    omega
  have endLt := (idle_bounds s z (opp e)).1
  have stop := (idle117O s z (opp e)).resolve_left (by omega)
  let b := lastIdle s z (opp e)-1
  have on : H s b (opp e) ≤ H s (b+1) (opp e) := height_mono s _ (Nat.le_succ _)
  have miss : ¬active s b (opp e) := stop
  have id := uninterrupted (s:=s) (d:=opp e) le_rfl endLt
  have eq : lastIdle s z (opp e) = b+1 := by unfold b; omega
  rw [eq] at id
  refine ⟨b,by omega,by omega,miss,?_⟩
  unfold active at miss
  unfold gap118O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gap120O.lean

```lean
import Middle120O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m b : ℕ} {i : D}

theorem gap120O (f : Hold110 s t z d a e) :
    gap118O s t z (opp e) ≤ surplusH s z - surplusH s t ∧
    (gap118O s t z (opp e) = 0 ∨
      gap118O s t z (opp e) + lag107 s t e - 2*score94 s t d a e - 1 ≤
        surplusH s z - surplusH s t) := by
  have span := over_span (s:=s) f.order 3
    (fun j _ u => before_split s j (fun h l => f.clear h (by omega)))
  by_cases gap : gap118O s t z (opp e) = 0
  · unfold surplusH
    omega
  obtain ⟨b,tb,bz,off,eq⟩ := didMiss120O f gap
  have fee := middle120O f tb bz off
  have rise := height_mono s e tb
  have x := height_mono s (opp e) tb
  have loss := positiveLoss96 s t b
  refine ⟨?_,.inr (by omega)⟩
  clear gap fee
  have bill : ∀ j, t ≤ j → j ≤ z → gap118O s t j (opp e) ≤ surplusH s j - surplusH s t := by
    intro j tj
    induction j,tj using Nat.le_induction with
    | base =>
      intro _
      unfold gap118O
      omega
    | succ j tj ih =>
      intro jz
      have prev := ih (by omega)
      have count := before_split s j (fun h l => f.clear h (by omega))
      have rise := high_step s j
      have mono : H s j (opp e) ≤ H s (j+1) (opp e) := height_mono s _ (Nat.le_succ _)
      change gap118O s t (j+1) _ ≤ surplusH s (j+1) - _
      unfold gap118O surplusH at prev ⊢
      rcases count.eq_or_lt with c|c
      · have hit : opp e ∈ moves s j := by rw [stable110 f tj (by omega) c.symm]; simp
        have a := (mem_filter.mp hit).2
        unfold active at a
        omega
      omega
  exact bill z f.order le_rfl


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bill120O.lean

```lean
import Gap120O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {i : D}

noncomputable def unit120O (s : Strategy) (k v t z : ℕ) (d a e : D) : ℤ :=
  (v:ℤ)-k + 2*used118O s k t d a e + (H s z e-H s t e) +
  2*(credit s t univ-3) + (high s k-4*(k:ℤ)) - gap118O s k t (opp e)

theorem bill120O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e)
    (slots : (m:ℤ) * pitch119O s t d a e ≤ lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1) :
    (m:ℤ) * unit120O s k v t z d a e ≤ 1 + (surplusH s z-surplusH s t) +
      (m:ℤ) * max 0 (surplusH s z-surplusH s t -
        max 0 (lag107 s t e - 2*score94 s t d a e - 1)) := by
  have cycle := repeat119O p tr f slots
  have gap := gap120O f
  have cap : gap118O s t z (opp e) ≤ max 0 (surplusH s z-surplusH s t -
      max 0 (lag107 s t e - 2*score94 s t d a e - 1)) := by omega
  have total := mul_le_mul_of_nonneg_left cap (show 0 ≤ (m:ℤ) by omega)
  have split : gap118O s k z (opp e) = gap118O s k t (opp e)+gap118O s t z (opp e) := by
    unfold gap118O
    omega
  rw [split, ←sub_sub] at cycle
  unfold unit120O
  rw [mul_sub] at cycle
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bank121O.lean

```lean
import Bill120O
import Triple116S
import Compression118Q
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z j : ℕ} {i : D}

theorem pause121O (off : ¬active s j d) (lt : j < n) :
    M s j d ≤ paid s n d := by
  have hi : j ≤ pause s n d := le_max' _ j (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_range.mpr lt,off⟩))
  exact peak_mono _ _ hi

theorem bank121O (tr : Transfer98S s k v r w t d a e a e) (wn : w < n)
    (jn : j < n) (eoff : ¬active s j e) (off : ¬active s n (opp e)) :
    M s n a + M s n (opp d) + M s n (opp e) + M s w d + M s v (opp a) + M s j e +
      2 + (rearTotal94O s n:ℤ) + spare94 s n ≤
    (n:ℤ) + (front s n {a}).card + (front s n {opp d}).card := by
  let W : Finset D := {d,opp a,e}
  have side := tr.old.gate.old.shape
  have kv := tr.old.start
  have vr := tr.old.gap
  have rw := tr.order
  have stale := (oriented113Q tr).1
  have prior := tr.old.quiet _ le_rfl (by omega)
  have high : w ≤ pause s n d := le_max' _ w (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_range.mpr wn,stale⟩))
  have clear (i : D) (m : i ∈ W) : opp i ∉ W := by
    unfold W at m ⊢
    rw [mem_insert,mem_insert,mem_singleton] at m
    rcases m with h|h|h <;> rw [h] <;>
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have bill := renewed116S s n W clear ⟨d,by simp [W],by omega⟩
  have u := pause121O stale wn
  have y := pause121O prior (show v < n by omega)
  have l := pause121O eoff jn
  have cover : front s n (univ \ W) ⊆ front s n {a} ∪ front s n {opp d} := by
    intro p mp
    obtain ⟨m,i,hi,g⟩ := mem_filter.mp mp
    have out := (mem_sdiff.mp hi).2
    have ne : i ≠ opp e := by rintro rfl; exact off (active_iff.mpr ⟨p,m,g⟩)
    have eq : i = a ∨ i = opp d := by
      unfold W at out
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        fin_cases d <;> fin_cases i <;> revert out ne <;> decide
    rcases eq with h|h <;> subst i
    · exact mem_union_left _ (mem_filter.mpr ⟨m,a,mem_singleton_self _,g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,opp d,mem_singleton_self _,g⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  have sm : mass s n (univ \ W) + mass s n W = mass s n univ := sum_sdiff (subset_univ _)
  have ne : d ≠ opp a ∧ d ≠ e ∧ opp a ≠ e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have x : mass s n W = M s n d + (M s n (opp a) + M s n e) := by simp [mass,W,ne]
  have price : ∑ i ∈ W, paid s n i = paid s n d + (paid s n (opp a) + paid s n e) :=
    by simp [W,ne]
  rw [x,side_mass s n side] at sm
  rw [price] at bill
  unfold credit at bill
  unfold spare94
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Minus122O.lean

```lean
import Bank121O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

theorem minus122O (h : sides d a e) (start : moves s y = {a,opp e,opp d}) :
    M s y a + M s y (opp d) + M s y e + M s y d + M s y (opp a) +
      paid s y (opp e) + 2 + (rearTotal94O s y:ℤ) ≤
    (y:ℤ) + (front s y {a}).card + (front s y {opp d}).card := by
  have fee := paidNeed94O (c:=d) s y {opp e} {a,opp d}
    (by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
    (by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
    (by
      intro i m
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        fin_cases d <;> fin_cases i <;> revert m <;> decide)
    (by
      intro i m
      have hit : i ∈ moves s y := mem_filter.mpr ⟨mem_univ _,m⟩
      rw [start,mem_insert,mem_insert,mem_singleton] at hit
      simp
      tauto)
  have cover : front s y {a,opp d} ⊆ front s y {a} ∪ front s y {opp d} := by
    intro p m
    obtain ⟨b,i,q,x⟩ := mem_filter.mp m
    rw [mem_insert,mem_singleton] at q
    rcases q with eq|eq <;> subst i
    · exact mem_union_left _ (mem_filter.mpr ⟨b,a,mem_singleton_self _,x⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,opp d,mem_singleton_self _,x⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  unfold need at fee
  rw [side_mass s y h,sum_singleton] at fee
  have small : mass s y {opp e} = M s y (opp e) := by simp [mass]
  omega

theorem upper122O (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e) :
    ((front s y {a}).card:ℤ) + max 1 (M s (lastIdle s t a) d) ≤ M s Y d + credit s Y univ := by
  have side : sides a (opp e) d := by
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  obtain ⟨atT,_,run⟩ := idle_bounds s t a
  have onA (j : ℕ) (l : lastIdle s t a ≤ j) (m : j ≤ y) : active s j a := by
    rcases lt_or_ge j t with h|h
    · exact run j l h
    exact (f.pair j h (m.trans (u.lo.trans u.hi))).1
  exact (runFifth105O side (atT.trans u.ty) u.lo (idle117O s t a) onA).resolve_right
    (wide119O f u.ty u.lo u.hi u.first u.last u.space)


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Toll122O.lean

```lean
import Minus122O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

theorem endStrict122O (p : Threshold106 s z i) (f : Hold110 s t z d a e) :
    2*(credit s z univ - 3 + toll110 s z d a) + (H s z e - H s t e) ≤ score94 s t d a e := by
  have cap := massEnd100S f.hint (stable110 f f.order le_rfl p.triple)
  have x := height_run (s:=s) (d:=a) f.order (fun i l r => (f.pair i l r.le).1)
  have y := height_run (s:=s) (d:=opp d) f.order (fun i l r => (f.pair i l r.le).2)
  have q := tax93 s z d
  have r := tax93 s z (opp a)
  have top := bonus_upper s z e
  have bg := (sign_pattern f.hint).2.1
  have n := sparePos94 s z
  unfold score94 toll110
  omega


set_option maxHeartbeats 800000 in
theorem charge122O (p : Threshold106 s z i) (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e) (k : ℕ) :
    (H s (lastIdle s t a) d - H s k d) + gap118O s k t a +
      2*used118O s k t d a e + (H s z e-H s t e) +
      2*(credit s t univ-3+toll110 s z d a) + (high s k-4*(k:ℤ)) +
      (H s k (opp d) + H s k e - H s k (opp a) - bonus d) ≤
      7 + 2*(M s Y d-M s y d) + gap118O s k y (opp e) := by
  have rent := rent119O f u.ty u.lo u.hi u.first u.last u.space
  have pool := endStrict122O p f
  have m := bonus_upper s t e
  have r := bonus_upper s (lastIdle s t a) d
  have be := (sign_pattern f.hint).2.1
  have bd := (sign_pattern f.hint).2.2.2.2.2
  rw [side_high s k f.hint]
  unfold gap118O at rent ⊢
  unfold used118O
  unfold score94 at pool ⊢
  rcases bd with b|b <;> rw [b] at rent <;> omega




theorem toll122O (s : Strategy) (z : ℕ) (d a : D) : 0 ≤ toll110 s z d a := by
  have x := tax93 s z d
  have y := tax93 s z (opp a)
  unfold toll110
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cover122O.lean

```lean
import Toll122O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

noncomputable def pair122O (s : Strategy) (t : ℕ) (d a : D) : ℤ :=
  max 1 (M s (lastIdle s t a) d) + max 1 (M s (lastIdle s t (opp d)) (opp a))

noncomputable def wings122O (s : Strategy) (t : ℕ) (d a : D) : ℤ := M s t d + M s t (opp a)

theorem cover122O (p : Threshold106 s z i) (f : Hold110 s t z d a e)
    (u : Visit119O s t y Y z d a e) :
    2*(paid s y (opp e) + pair122O s t d a + (rearTotal94O s y:ℤ) + H s z e-H s t e) -
      2*bonus d + 4*toll110 s z d a - 8 - 3*score94 s t d a e ≤
    2*(wings122O s Y d a - wings122O s y d a) := by
  have left := upper122O f u
  have right := upper122O (shift118O f) (shiftVisit119O f u)
  have bill := minus122O f.hint (stable110 f u.ty (u.lo.trans u.hi) u.first)
  have rateA := height_run (s:=s) (d:=a) u.ty
    (fun j l r => (f.pair j l (r.le.trans (u.lo.trans u.hi))).1)
  have rateG := height_run (s:=s) (d:=opp d) u.ty
    (fun j l r => (f.pair j l (r.le.trans (u.lo.trans u.hi))).2)
  have endBill := endStrict122O p f
  have rise := height_mono s e u.ty
  have cap : credit s Y univ ≤ credit s z univ := credit_mono s _ u.hi
  have a0 := bonus_upper s y a
  have g0 := bonus_upper s y (opp d)
  have e0 := bonus_upper s y e
  obtain ⟨ba,be,bg,_,_,_⟩ := sign_pattern f.hint
  unfold pair122O wings122O
  unfold score94 at endBill ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Support122O.lean

```lean
import Cover122O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

theorem support122O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    H s k d + ((v:ℤ)-k) + 3 ≤ H s (lastIdle s t a) d ∨
    H s k (opp a) + ((v:ℤ)-k) + 3 ≤ H s (lastIdle s t (opp d)) (opp a) := by
  by_cases on : gap118O s k t (opp d) = 0
  · left
    have kv := tr.old.start
    have vr := tr.old.gap
    have rw := (oriented113Q tr).2.2.1
    have wt := tr.before
    have g := tr.old.gate
    have old := g.old.leftOff
    unfold active at old
    have self := height_change s k a
    have first := rate_from s (opp d) (show k ≤ v+1 by omega)
    have next := rate_from s a (show k+1 ≤ v+1 by omega)
    have cost := miss116O p tr f
    have ht := (idle_bounds s t a).1
    have run := uninterrupted (s:=s) (d:=a) le_rfl ht
    have late : v+3 ≤ lastIdle s t a := by
      unfold gap118O at on
      rcases le_total (v+1) (lastIdle s t a) with h|h
      · have lim := height_mono s a h
        omega
      have lim := uninterrupted h (show v+1 ≤ t by omega)
      omega
    have advance := height_run (s:=s) (d:=d) (show k ≤ v+3 by omega)
      (fun j l u => (tr.three j l (by omega)).1)
    have later := height_mono s d late

    omega
  right
  have kv := tr.old.start
  have vr := tr.old.gap
  have rw := tr.order
  have wt := tr.before
  have g := tr.old.gate
  have jump := height_run (s:=s) (d:=opp d) (show k ≤ w by omega)
    (fun j l u => (tr.three _ l u).2.1)
  have late : w+1 ≤ lastIdle s t (opp d) := by
    by_contra! early
    have run := uninterrupted (show lastIdle s t (opp d) ≤ w by omega) wt.le
    unfold gap118O at on
    omega
  have miss : 2 ≤ gap118O s k t (opp d) := by
    have before := move_parity g.old.single
    have after := move_parity (f.pair _ le_rfl f.order).2
    have cap := rate_from s (opp d) (show k ≤ t by omega)
    unfold gap118O at on ⊢
    omega
  have start := height_run (s:=s) (d:=opp a) kv.le (fun j l u => (tr.old.held _ l u).2.2.1)
  have stop := (oriented113Q tr).1
  have big := fourHigh93 (s:=s) (n:=k) (fun j h => g.prior j (by omega)) g.pos
  have load := loadD101S g.old kv (by omega) tr.old.held tr.three
    (tr.old.quiet _ le_rfl (by omega)) big g.atK tr.onWing stop
  have loss := positiveLoss96 s k w
  have back := tr.onWing
  unfold active at back
  have cap := height_mono s (opp a) late
  have bank := bank93 s t
  unfold tick94 at load
  omega

theorem start122O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    (k:ℤ) + (high s k - 4*(k:ℤ)) + 2*score94 s k d a e + 2*((v:ℤ)-k) + 8 + bonus d ≤
      2*(M s (w+1) (opp e) + pair122O s t d a) := by
  have h := f.hint
  have kv := tr.old.start
  have vw : v < w := by have := tr.old.gap; have := tr.order; omega
  have on := (oriented113Q tr).2.1
  have run := height_run (s:=s) (d:=opp e) (kv.trans vw).le
    (fun j l r => (tr.three _ l r).2.2)
  have cap := bonus_upper s (w+1) (opp e)
  have clock := (compression118Q tr).1
  have rim := (rim118O tr).1
  have oldA := height_rate s k (opp a)
  have oldD := height_rate s k d
  have x := bonus_upper s (lastIdle s t a) d
  have y := bonus_upper s (lastIdle s t (opp d)) (opp a)
  have q := support122O p tr f
  obtain ⟨_,_,_,bd,bb,_⟩ := sign_pattern h
  unfold active at on
  unfold span tick94 at clock
  unfold pair122O score94
  rw [side_high s k h]
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bid123O.lean

```lean
import Support122O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

noncomputable def bid123O (s : Strategy) (k v t z : ℕ) (d a e : D) : ℤ :=
  (v:ℤ)-k + 2*used118O s k t d a e + (H s z e - H s t e) +
    2*(credit s t univ-3+toll110 s z d a) + (high s k-4*(k:ℤ))

theorem rescue123O (tr : Transfer98S s k v r w t d a e a e) :
    score94 s k d a e + 3 + 2*(credit s t univ-3) ≤ (k:ℤ) := by
  have g := tr.old.gate
  have ka := tr.old.start
  have vr := tr.old.gap
  have rw := tr.order
  have wt := tr.before
  have wid := width96 (s:=s) (n:=k) (fun j l => g.prior j (by omega)) d
  have rim := (rim118O tr).1
  have cost := spanAdvance105O g ka (by omega) tr.old.held (tr.old.quiet _ le_rfl (by omega))
    (tr.three _ ka.le (by omega)).2.1
  unfold span at wid cost
  unfold score94
  omega

theorem returned123O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e)
    (miss : gap118O s k y (opp e) ≠ 0) :
    bid123O s k v t z d a e ≤ 2*(wings122O s Y d a - wings122O s y d a) := by
  have tax := toll122O s z d a
  have clock := rescue123O tr
  have cap := cover122O p f u
  have pay := start122O p tr f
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
  have used := usedPos118O tr f
  have rise := height_mono s e f.order
  have signs := (sign_pattern f.hint).2.2.2.2.2
  unfold bid123O
  unfold used118O at used ⊢
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Both123O.lean

```lean
import Bid123O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y : ℕ} {i : D}

theorem both123O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (u : Visit119O s t y Y z d a e) :
    bid123O s k v t z d a e ≤ 2*(wings122O s Y d a - wings122O s y d a) := by
  by_cases gap : gap118O s k y (opp e) = 0
  · have x := charge122O p f u k
    have ybill := charge122O p (shift118O f) (shiftVisit119O f u) k
    have mark := fork119O p tr f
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
    have bank := bank93 s t
    have m : M s y d ≤ M s Y d := peak_mono _ _ u.lo
    have n : M s y (opp a) ≤ M s Y (opp a) := peak_mono _ _ u.lo
    unfold mark119O at mark
    unfold bid123O wings122O
    omega
  exact returned123O p tr f u gap

theorem wingsMono123O (s : Strategy) (d a : D) (yz : y ≤ z) :
    wings122O s y d a ≤ wings122O s z d a := by
  have m : M s y d ≤ M s z d := peak_mono _ _ yz
  have n : M s y (opp a) ≤ M s z (opp a) := peak_mono _ _ yz
  unfold wings122O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series123O.lean

```lean
import Both123O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z y Y m : ℕ} {i : D}

theorem series123O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e)
    (lo : t ≤ Y) (hi : Y ≤ z) (last : (moves s Y).card = 3)
    (gap : (m:ℤ) * pitch119O s t d a e = idle119O s t Y) :
    (m:ℤ) * bid123O s k v t z d a e ≤ 2*(wings122O s Y d a - wings122O s t d a) := by
  induction m generalizing Y with
  | zero =>
    have mono := wingsMono123O s d a lo
    simp only [Nat.cast_zero,zero_mul]
    omega
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at gap ⊢
    have pos := pitchPos119O p f
    have nonneg : 0 ≤ (m:ℤ) * pitch119O s t d a e :=
      mul_nonneg (by omega) (by omega)
    obtain ⟨j,tj,jy,first,eq⟩ := slot119O f lo hi last nonneg (by omega)
    have old := ih tj (jy.trans hi) first eq.symm
    have cost := both123O p tr f (y:=j) (Y:=Y) ⟨tj,jy,hi,first,last,by
      unfold idle119O at eq gap ⊢
      omega⟩
    omega

theorem sum123O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e)
    (gap : (m:ℤ) * pitch119O s t d a e ≤ idle119O s t z) :
    (m:ℤ) * bid123O s k v t z d a e ≤ 2*(wings122O s z d a - wings122O s t d a) := by
  have pos := pitchPos119O p f
  have h := mul_nonneg (show 0 ≤ (m:ℤ) by omega) (show 0 ≤ pitch119O s t d a e by omega)
  obtain ⟨y,ty,yz,last,eq⟩ := slot119O f f.order le_rfl p.triple h gap
  have prior := series123O p tr f ty yz last eq.symm
  have mono := wingsMono123O s d a yz
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Wings123O.lean

```lean
import Series123O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {i : D}

theorem wings123O (f : Hold110 s t z d a e) :
    2*(wings122O s z d a - wings122O s t d a) + (H s z e-H s t e) ≤
    surplusH s z - surplusH s t + gap118O s t z (opp e) + 2*toll110 s z d a := by
  have x := height_run (s:=s) (d:=a) f.order (fun j l r => (f.pair j l r.le).1)
  have y := height_run (s:=s) (d:=opp d) f.order (fun j l r => (f.pair j l r.le).2)
  have left := bonus_upper s t d
  have right := bonus_upper s t (opp a)
  obtain ⟨ba,_,_,bd,_,alt⟩ := sign_pattern f.hint
  unfold wings122O surplusH gap118O toll110 edgeTax93 arcLimit93
  rw [side_high s z f.hint,side_high s t f.hint,ba,bd]
  rw [bd] at right
  rcases alt with h|h <;> rw [h] at left right ⊢ <;> omega

/-- A clean endpoint price without any middle-direction term before t. -/
noncomputable def unit123O (s : Strategy) (k v t z : ℕ) (d a e : D) : ℤ :=
  (v:ℤ)-k + 2*used118O s k t d a e + (H s z e-H s t e) +
  2*(credit s t univ-3) + (high s k-4*(k:ℤ))

theorem tollPrice123O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (pos : 1 ≤ m)
    (slots : (m:ℤ) * pitch119O s t d a e ≤ lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1) :
    (m:ℤ)*unit123O s k v t z d a e + (H s z e-H s t e) ≤
      surplusH s z - surplusH s t + gap118O s t z (opp e) := by
  have time := clock107 p f.order
  have cost := sum123O p tr f (m:=m) (by unfold idle119O; omega)
  have cap := wings123O f
  have tax := toll122O s z d a
  have bound := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (m:ℤ) by omega)
    (show 0 ≤ 2*toll110 s z d a by omega)
  rw [one_mul] at bound
  have eq : bid123O s k v t z d a e = unit123O s k v t z d a e + 2*toll110 s z d a := by
    unfold bid123O unit123O
    omega
  rw [eq,mul_add] at cost
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Phase123O.lean

```lean
import Wings123O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z m : ℕ} {i : D}

/-- Each interval whose net length covers the original score consumes
a fresh contribution to the subsequent three-mover surplus. -/
theorem phase123O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) (pos : 1 ≤ m)
    (slots : (m:ℤ) * (score94 s t d a e + 1 - 2*(credit s t univ-3)) ≤
      lag107 s t i + 2*(high s t-4*(t:ℤ)) - 1) :
    (m:ℤ)*((v:ℤ)-k + 2*used118O s k t d a e + (H s z e-H s t e) +
      2*(credit s t univ-3) + (high s k-4*(k:ℤ))) + (H s z e-H s t e) ≤
        2*(surplusH s z - surplusH s t) := by
  have x := tollPrice123O p tr f pos slots
  have y := (gap120O f).1
  unfold unit123O at x
  omega

theorem phaseOne123O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (f : Hold110 s t z d a e) :
    (v:ℤ)-k + 2*used118O s k t d a e + 2*(H s z e-H s t e) +
      2*(credit s t univ-3) + (high s k-4*(k:ℤ)) ≤
        2*(surplusH s z - surplusH s t) := by
  have sm : (moves s t).card = 3 := by
    rw [f.start]
    rcases f.hint with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have big := firstThree101S f.early (by omega)
  have lag := scoreLag115O s t f.hint i
  have bank := bank93 s t
  have cost := phase123O p tr f (m:=1) le_rfl
    (by rw [Nat.cast_one,one_mul]; omega)
  rw [Nat.cast_one,one_mul] at cost
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## High124O.lean

```lean
import Phase123O
import Shield118S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

theorem high124O (tr : Transfer98S s k v r w t d a e a e) :
    (v:ℤ)-k + (high s k - 4*(k:ℤ)) ≤ high s t - 4*(t:ℤ) := by
  have rise := (oriented113Q tr).2.2.2
  have x := height_run (s:=s) (d:=opp a) tr.old.start.le
    (fun j l r => (tr.old.held _ l r).2.2.1)
  have q := tr.cost
  have h := over_span (s:=s) tr.before.le 4 (fun j _ u => tr.old.gate.prior j u)
  have loss := positiveLoss96 s k w
  omega

theorem minimum124O (tr : Transfer98S s k v r w t d a e a e) :
    high s t - 4*(t:ℤ) + score94 s k d a e + 1 ≤
      min (extra s t a) (extra s t (opp d)) := by
  have g := tr.old.gate
  have kt := g.gap
  have x := lagMono107 s a (show k ≤ t by omega)
  have y := lagMono107 s (opp d) (show k ≤ t by omega)
  have ris := rim118O tr
  have bank := bank93 s t
  unfold lag107 span at x y
  rw [(opp_facts d).2] at y
  unfold extra score94
  rw [(opp_facts d).2]
  omega

theorem score124O (h : sides d a e) (start : moves s t = {a,opp e,opp d}) :
    2*(credit s t univ-3) ≤ score94 s t d a e := by
  have cap := massEnd100S h start
  have q := tax93 s t d
  have r := tax93 s t (opp a)
  have top := bonus_upper s t e
  have bg := (sign_pattern h).2.1
  have n := sparePos94 s t
  unfold score94
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Safe124O.lean

```lean
import High124O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {d a e : D} {p q : V} {x z : ℤ}

variable {k v w z : ℕ} {i : D}

/-- Uniform cost for an aligned first triple. Neither endpoint nor the
middle direction is assumed to stay active beyond that triple. -/
theorem safe124O (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (tz : t ≤ z) (start : moves s t = {a,opp e,opp d}) :
    (v:ℤ)-k + 2*used118O s k t d a e +
      2*(credit s t univ-3) + (high s k-4*(k:ℤ)) ≤
        2*(surplusH s z - surplusH s t) := by
  have g := tr.old.gate
  have h := g.old.shape
  have kt := g.gap
  have side : sides (opp e) a (opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  by_cases budget : surplusH s z - surplusH s t + 1 <
      min (extra s t a) (extra s t (opp d)) + 2*(rearTotal94O s t:ℤ)
  · have keep := shield118S side start g.prior (by omega) p.clean p.triple budget
    have hold : Hold110 s t z d a e := ⟨g.prior,tz,h,start,keep,p.clean⟩
    have charge := phaseOne123O p tr hold
    have mono := height_mono s e tz
    omega
  have cost := score124O h start
  have pay := minimum124O tr
  have large := high124O tr
  have kv := tr.old.start
  have bank := bank93 s t
  have prior := fourHigh93 (s:=s) (n:=k) (fun j u => g.prior _ (by omega)) g.pos
  unfold used118O
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Valve126.lean

```lean
import End126
import Safe124O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem count126 (p : Threshold106 s z i) (tr : Transfer98S s k v r w t d a e a e)
    (early : t ≤ w+v+2) (f : Hold110 s t z d a e) (low : surplusH s t ≤ 21) :
    surplusH s t = 21 ∧ 24 ≤ surplusH s z := by
  have g := tr.old.gate
  have kt := g.gap
  have kv := tr.old.start
  have side := g.old.shape
  have fee := (five125 p tr early f low).2.1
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
  have lag := lag126 tr i
  have bank := bank93 s t
  have tax : 3 ≤ high s t - 4*(t:ℤ) := by
    have := thick120 tr
    unfold tick94 at *
    omega
  have pay := phase123O p tr f (m:=3) (by decide) (by omega)
  have used := usedPos118O tr f
  have extra := height_mono s e f.order
  omega

theorem valve126 (p : Threshold106 s z i)
    (tr : Transfer98S s k v r w t d a e b c) (tz : t ≤ z)
    (low : surplusH s t ≤ 21) :
    surplusH s t + 7 ≤ surplusH s z ∨ (surplusH s t = 21 ∧ 24 ≤ surplusH s z) := by
  by_cases cost : surplusH s t + 7 ≤ surplusH s z
  · exact .inl cost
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
  exact .inr (count126 p tr small ⟨g.prior,tz,g.old.shape,start,pair,p.clean⟩ low)

#print axioms valve126


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split126.lean

```lean
import Valve126

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

variable {z w : ℕ} {i j : D}

theorem reserve126 (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    let n := lastIdle s t (opp a)
    (22 ≤ surplusH s n ∧ ∀ d, 22 ≤ bonus_width s n d) ∨
    (24 ≤ surplusH s n ∧ ∀ d, 20 ≤ bonus_width s n d) ∨
    (26 ≤ surplusH s n ∧ ∀ d, 18 ≤ bonus_width s n d) := by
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
  by_cases big : 22 ≤ surplusH s y
  · exact .inl ⟨big.trans yq,fun d => big.trans (base d)⟩
  have bill' := valve126 cross tr yz (by omega)
  right
  by_cases mid : 20 ≤ surplusH s y
  · exact .inl ⟨by omega,fun d => mid.trans (base d)⟩
  by_cases smallest : surplusH s y ≤ 18
  · refine .inl ⟨by omega,?_⟩
    intro d
    have cap := surplus119Q tr d
    have h := reserve_span s d (yz.trans zn.le) cn
    unfold bonus_width n at *
    omega
  exact .inr ⟨by omega,fun d => floor.trans (base d)⟩

theorem restart126 (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    22 ≤ surplusH s (lastIdle s t (opp a)) := by
  rcases reserve126 p pre with z|z|z <;> have := z.1 <;> omega

theorem pattern126 (p : pattern s t a b c) (pre : ∀ h < t, ¬splitAt s h) :
    45 ≤ surplusH s t := by
  rcases reserve126 p pre with ⟨h,all⟩|⟨h,all⟩|⟨h,all⟩
  · have := balance122 p pre 22 (by decide) (all a) (all b)
    omega
  · have := balance122 p pre 20 (by decide) (all a) (all b)
    omega
  have := balance122 p pre 18 (by decide) (all a) (all b)
  omega

theorem split126 (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 45 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  exact pattern126 p prior

#print axioms reserve126
#print axioms split126


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Last120S.lean

```lean
import Triple116S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {j x : D}

/-- At any later three-mover step, at least one of the movers was
stationary at the gate or afterwards. -/
theorem recent120S (g : Gate94 s k t d a e) (tn : t ≤ n)
    (small : (moves s n).card = 3) :
    ∃ x u, active s n x ∧ k ≤ u ∧ u < n ∧ ¬active s u x := by
  have sm : (moves s t).card = 3 := by
    rcases g.final with h|h <;> rw [h] <;>
      rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  by_cases same : moves s n ⊆ moves s t
  · have eq := eq_of_subset_of_card_le same (by omega)
    have m : a ∈ moves s n := by
      rw [eq]
      rcases g.final with h|h <;> rw [h] <;> simp
    exact ⟨a,k,(mem_filter.mp m).2,le_rfl,by have := g.gap;omega,g.old.leftOff⟩
  obtain ⟨x,m,out⟩ : ∃ x ∈ moves s n, x ∉ moves s t := by
    by_contra! bad
    exact same (fun i h => bad i h)
  have off : ¬active s t x := fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
  have on := (mem_filter.mp m).2
  exact ⟨x,t,on,by have := g.gap;omega,lt_of_le_of_ne tn (fun h => off (h ▸ on)),off⟩

/-- A parity-corrected sum of the three last-run dates. The positive
miss needed for the simultaneous charge is automatic before a split. -/
theorem late120S (small : (moves s n).card = 3) (clear : ∀ v ≤ n, ¬splitAt s v)
    (eq : moves s n = {i,j,x}) (ij : i ≠ j) (ix : i ≠ x) (jx : j ≠ x) :
    surplusH s n + lastIdle s n i + lastIdle s n j + lastIdle s n x + 1 +
      2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ 2*(n:ℤ) := by
  classical
  have ex : ∃ t, (moves s t).card < 4 := ⟨n,by omega⟩
  let t := Nat.find ex
  have tn : t ≤ n := Nat.find_min' ex (by omega)
  have prior : priorFour93 s t := fun j l => le_of_not_gt (Nat.find_min ex l)
  obtain ⟨k,d,a,e,g⟩ := gate94 prior (Nat.find_spec ex)
  obtain ⟨b,u,on,ku,un,off⟩ := recent120S g tn small
  have pos := g.pos.trans ku
  have z : b ∈ moves s n := mem_filter.mpr ⟨mem_univ _,on⟩
  rw [eq,mem_insert,mem_insert,mem_singleton] at z
  rcases z with rfl|rfl|rfl
  · exact triple116S small (clear n le_rfl) eq ij ix jx pos un off
  · have old := triple116S small (clear n le_rfl)
      (by rw [eq];ext;simp;tauto) ij.symm jx ix pos un off
    omega
  have old := triple116S small (clear n le_rfl)
    (by rw [eq];ext;simp;tauto) ix.symm jx.symm ij pos un off
  omega

#print axioms late120S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair120S.lean

```lean
import Last120S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z : ℕ}

theorem minimum120S (p : Threshold106 s z i) (pos : 1 ≤ n) (nz : n ≤ z) :
    3*(n:ℤ)+3 ≤ 5*surplusH s n := by
  have m := p.positive n pos nz i
  have l := p.positive n pos nz (left i)
  have r := p.positive n pos nz (right i)
  have sum := side_high s n (show sides i (left i) (right i) from .inl ⟨rfl,rfl⟩)
  unfold margin106 span at m l r
  unfold surplusH at m l r ⊢
  omega

/-- Two terminal directions have been running continuously through
at least the last three tenths of the interval. One of these has
been moving through at least the last eight fifteenths. -/
theorem pair120S (p : Threshold106 s z i) (pos : 1 ≤ n) (nz : n ≤ z)
    (small : (moves s n).card = 3) :
    ∃ a b u v, a ≠ b ∧ a ≠ opp b ∧ u ≤ v ∧ v ≤ n ∧
      (∀ j, u ≤ j → j ≤ n → active s j a) ∧ (∀ j, v ≤ j → j ≤ n → active s j b) ∧
      (u:ℤ) + 2*(v:ℤ) + surplusH s n + 1 + 2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ 2*(n:ℤ) ∧
      15*(u:ℤ)+8 ≤ 7*(n:ℤ) ∧ 10*(v:ℤ)+8 ≤ 7*(n:ℤ) := by
  obtain ⟨x,mx,top⟩ := exists_max_image (moves s n) (lastIdle s n)
    (card_pos.mp (by omega))
  have two : ((moves s n).erase x).card = 2 := by rw [card_erase_of_mem mx,small]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
  have make : ∀ a b, a ≠ b → ((moves s n).erase x) = {a,b} →
      lastIdle s n a ≤ lastIdle s n b →
      a ≠ opp b ∧ lastIdle s n b ≤ n ∧
      (∀ j, lastIdle s n a ≤ j → j ≤ n → active s j a) ∧
      (∀ j, lastIdle s n b ≤ j → j ≤ n → active s j b) ∧
      (lastIdle s n a:ℤ) + 2*(lastIdle s n b:ℤ) + surplusH s n + 1 +
        2*((rearTotal94O s n:ℤ) + spare94 s n) ≤ 2*(n:ℤ) ∧
      15*(lastIdle s n a:ℤ)+8 ≤ 7*(n:ℤ) ∧ 10*(lastIdle s n b:ℤ)+8 ≤ 7*(n:ℤ) := by
    intro a b ne same lo
    obtain ⟨ax,ma⟩ := mem_erase.mp (show a ∈ (moves s n).erase x by rw [same];simp)
    obtain ⟨bx,mb⟩ := mem_erase.mp (show b ∈ (moves s n).erase x by rw [same];simp)
    have live (j : D) (m : j ∈ moves s n) (r : ℕ) (l : lastIdle s n j ≤ r) (h : r ≤ n) :
        active s r j := by
      rcases h.eq_or_lt with rfl|lt
      · exact (mem_filter.mp m).2
      exact (idle_bounds s n j).2.2 r l lt
    have both : a ≠ opp b := by
      intro h
      exact p.clean n nz ⟨small,b,(mem_filter.mp mb).2,h ▸ (mem_filter.mp ma).2⟩
    have all : moves s n = {x,a,b} := by
      rw [←same,insert_erase mx]
    have price := late120S small (fun j h => p.clean j (h.trans nz)) all ax.symm bx.symm ne
    have upper := top b mb
    have low := minimum120S p pos nz
    have spare := sparePos94 s n
    exact ⟨both,(idle_bounds s n b).1,live a ma,live b mb,by omega⟩
  rcases le_total (lastIdle s n a) (lastIdle s n b) with lo|lo
  · obtain ⟨op,rest⟩ := make a b ab eq lo
    exact ⟨a,b,_,_,ab,op,lo,rest⟩
  obtain ⟨op,rest⟩ := make b a ab.symm (by rw [eq];ext;simp;tauto) lo
  exact ⟨b,a,_,_,ab.symm,op,lo,rest⟩

#print axioms pair120S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lock121S.lean

```lean
import Pair120S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y z : ℕ}

theorem mass121S (p : Threshold106 s z i) (yz : y ≤ z)
    (small : (moves s y).card = 3) (eq : moves s y = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (y:ℤ) + surplusH s y + 1 + 2*((rearTotal94O s y:ℤ) + spare94 s y) +
      baseH s y a + baseH s y b + baseH s y c ≤ H s y a + H s y b + H s y c := by
  have total := late120S small (fun j l => p.clean j (l.trans yz)) eq ab ac bc
  have x := idle_run s y a
  have w := idle_run s y b
  have u := idle_run s y c
  omega

/-- At an alternating triple the angular excess is positive for every
pair, measured against the direction between them. -/
theorem angle121S (p : Threshold106 s z i) (pos : 1 ≤ y) (yz : y ≤ z)
    (h : sides d a e) (eq : moves s y = {a,e,opp d}) :
    2 ≤ angle103S s y d a e := by
  have good : a ≠ e ∧ a ≠ opp d ∧ e ≠ opp d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have small : (moves s y).card = 3 := by rw [eq];simp [good]
  have cap := mass121S p yz small eq good.1 good.2.1 good.2.2
  have x : 0 ≤ baseH s y a := h_lo _ _ _
  have w : 0 ≤ baseH s y e := h_lo _ _ _
  have v : 0 ≤ baseH s y (opp d) := h_lo _ _ _
  have limit := p.positive y pos yz d
  have spare := sparePos94 s y
  unfold margin106 span at limit
  unfold angle103S
  unfold surplusH at cap limit
  omega

theorem angularRun121S (p : Threshold106 s z i) (yn : y ≤ n) (nz : n ≤ z)
    (d : D) (run : ∀ j, y ≤ j → j < n → active s j a ∧ active s j e) :
    angle103S s y d a e ≤ angle103S s n d a e := by
  have gain := over_span (s:=s) yn 3 (fun j _ r =>
    before_split s j (fun k l => p.clean k (by omega)))
  have x := height_run yn (fun j l r => (run j l r).1)
  have w := height_run yn (fun j l r => (run j l r).2)
  have v := rate_from s d yn
  unfold angle103S
  omega

/-- Once the angular excess is nonnegative, two uninterrupted
endpoints cannot admit a restart of their alternating companion. -/
theorem lock121S (p : Threshold106 s z i) (_yn : y ≤ n) (nz : n ≤ z)
    (h : sides d a e) (last : moves s n = {a,e,opp d})
    (start : 0 ≤ angle103S s y d a e)
    (run : ∀ j, y ≤ j → j < n → active s j a ∧ active s j e) :
    ∀ u, y ≤ u → u < n → active s u (opp d) := by
  intro u yu un
  by_contra off
  have angle := angularRun121S p yu (un.le.trans nz) d
    (fun j l r => run j l (r.trans un))
  have price := turn110 h s un.le off last
  have x := height_run un.le (fun j l r => (run j (yu.trans l) r).1)
  have w := height_run un.le (fun j l r => (run j (yu.trans l) r).2)
  have sg : bonus a ≤ 1 := by fin_cases a <;> decide
  omega

#print axioms lock121S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Angle126S.lean

```lean
import Lock121S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y z : ℕ}

/-- An earlier miss of any member of an alternating triple has a
price in surplus and the accumulated drop from rate four. -/
theorem alt126S (p : Threshold106 s z i) (pos : 1 ≤ u) (un : u < n) (nz : n ≤ z)
    (h : sides d a e) (eq : moves s n = {a,e,opp d}) (off : ¬active s u (opp d)) :
    (u:ℤ) + 3 + margin106 s u a + margin106 s u e + 2*bonus a + 2*loss94 s u n +
      4*((rearTotal94O s n:ℤ) + spare94 s n) ≤
      surplusH s n + 3*(high s u - 4*(u:ℤ) - (high s n - 4*(n:ℤ))) := by
  have good : a ≠ e ∧ a ≠ opp d ∧ e ≠ opp d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have small : (moves s n).card = 3 := by rw [eq];simp [good]
  have cap := mass121S p nz small eq good.1 good.2.1 good.2.2
  have l : 0 ≤ baseH s n a := h_lo _ _ _
  have r : 0 ≤ baseH s n e := h_lo _ _ _
  have li : u < lastIdle s n (opp d) := by
    by_contra! bad
    exact off ((idle_bounds s n (opp d)).2.2 _ bad un)
  have base : H s u (opp d) ≤ baseH s n (opp d) := height_mono _ _ li.le
  have x := p.positive u pos (un.le.trans nz) a
  have w := p.positive u pos (un.le.trans nz) e
  have sum := side_high s u h
  have speed := rate_from s d un.le
  have pace := rate_from s (opp d) (show u+1 ≤ n from un)
  have old := height_rate s u d
  have bill := alternating102S h eq un.le off
  unfold margin106 span at x w ⊢
  unfold active at off
  unfold surplusH at x w cap ⊢
  omega

/-- The corresponding price for an endpoint of a consecutive triple. -/
theorem end126S (p : Threshold106 s z i) (pos : 1 ≤ u) (un : u < n) (nz : n ≤ z)
    (h : sides a b c) (eq : moves s n = {a,b,opp c}) (off : ¬active s u a) :
    (u:ℤ) + 1 + margin106 s u a + 2*loss94 s u n + (((n:ℤ)+1-bonus a)%2) ≤
      surplusH s n + 2*(high s u - 4*(u:ℤ) - (high s n - 4*(n:ℤ))) := by
  have gap := delay94 h un off eq
  have margin := p.positive u pos (un.le.trans nz) a
  unfold margin106 at margin ⊢
  unfold surplusH at margin ⊢
  omega

#print axioms alt126S
#print axioms end126S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## After127S.lean

```lean
import Angle126S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z : ℕ}

/-- Follow the last violation of a desired activity condition to
the first later triple. The rate-four excess falls by at most one. -/
theorem after127S (p : Threshold106 s z i) (nz : n ≤ z) (small : (moves s n).card = 3)
    (P : ℕ → Prop) (un : u ≤ n) (off : ¬ P u) (on : P n) :
    ∃ v y, u ≤ v ∧ v < y ∧ y ≤ n ∧ ¬ P v ∧ P y ∧ (moves s y).card = 3 ∧
      high s v - 4*(v:ℤ) ≤ high s y - 4*(y:ℤ) + 1 ∧
      surplusH s y ≤ surplusH s n ∧
      (high s v - 4*(v:ℤ) ≤ high s y - 4*(y:ℤ) ∨ ∀ d, 2 ≤ margin106 s v d) := by
  classical
  let B := (range n).filter fun j => ¬ P j
  have hit : u ∈ B := mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne un (fun h => off (h ▸ on))),off⟩
  let v := B.max' ⟨u,hit⟩
  have uv : u ≤ v := le_max' _ _ hit
  obtain ⟨mem,miss⟩ := mem_filter.mp (show v ∈ B from max'_mem _ _)
  have vn := mem_range.mp mem
  have ex : ∃ y, v < y ∧ (moves s y).card = 3 := ⟨n,vn,small⟩
  let y := Nat.find ex
  have yn : y ≤ n := Nat.find_min' ex ⟨vn,small⟩
  obtain ⟨vy,three⟩ : v < y ∧ (moves s y).card = 3 := Nat.find_spec ex
  have live : P y := by
    rcases yn.eq_or_lt with eq|lt
    · exact eq ▸ on
    by_contra bad
    have m : y ∈ B := mem_filter.mpr ⟨mem_range.mpr lt,bad⟩
    exact not_lt_of_ge (show y ≤ v from le_max' _ _ m) vy
  have dense := over_span (s:=s) (show v+1 ≤ y from vy) 4 (by
    intro j l r
    have prior := before_split s j (fun k h => p.clean k (by omega))
    by_contra! bad
    exact Nat.find_min ex r ⟨l,by omega⟩)
  have fromV := over_span (s:=s) (show v ≤ v+1 by omega) 3 (fun j _ r =>
    before_split s j (fun k h => p.clean k (by omega)))
  have after := over_span (s:=s) yn 3 (fun j _ r =>
    before_split s j (fun k h => p.clean k (by omega)))
  refine ⟨v,y,uv,vy,yn,miss,live,three,by omega,?_,?_⟩
  · unfold surplusH
    omega
  apply or_iff_not_imp_left.mpr
  intro bad d
  have ok := p.positive (v+1) (by omega) (by omega) d
  have step := high_step s v
  rcases marginStep106 s v d (fun j l => p.clean j (by omega)) with x|x <;> omega

theorem costs127S (p : Threshold106 s z i) (pos : 1 ≤ u) (un : u < n) (nz : n ≤ z)
    (h : sides d a e) (eq : moves s n = {a,e,opp d})
    (off : ¬active s u (opp d)) (fall : high s u - 4*(u:ℤ) ≤ high s n - 4*(n:ℤ)+1)
    (strict : high s u - 4*(u:ℤ) ≤ high s n - 4*(n:ℤ) ∨ ∀ d, 2 ≤ margin106 s u d) :
    (u:ℤ)+4 ≤ surplusH s n := by
  have fee := alt126S p pos un nz h eq off
  have l := positiveLoss96 s u n
  have r := sparePos94 s n
  have sign : 0 ≤ bonus a := by fin_cases a <;> decide
  have x := p.positive u pos (un.le.trans nz) a
  have w := p.positive u pos (un.le.trans nz) e
  rcases strict with stay|more
  · omega
  have ma := more a
  have me := more e
  omega

#print axioms costs127S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Alt128S.lean

```lean
import After127S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z : ℕ}

theorem reorder128S (a b c : D) :
    ({a,b,c} : Finset D) = {b,c,a} ∧ ({a,b,c} : Finset D) = {a,c,b} ∧
      ({a,b,c} : Finset D) = {c,b,a} := by
  refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [mem_insert,mem_singleton] <;> tauto

/-- Every moving direction in an alternating triple was continuously
active from three steps before the surplus date. -/
theorem alt128S (p : Threshold106 s z i) (nz : n ≤ z)
    (h : sides d a e) (eq : moves s n = {a,e,opp d})
    (pos : 1 ≤ u) (un : u ≤ n) (low : surplusH s n ≤ (u:ℤ)+3) :
    active s u a ∧ active s u e ∧ active s u (opp d) := by
  have small : (moves s n).card = 3 := by
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have live (x : D) (m : x ∈ ({a,e,opp d} : Finset D)) : active s n x :=
    (mem_filter.mp (show x ∈ moves s n by rw [eq];exact m)).2
  let P := fun j => active s j a ∧ active s j e ∧ active s j (opp d)
  have on : P n := ⟨live _ (by simp),live _ (by simp),live _ (by simp)⟩
  change P u
  by_contra fail
  obtain ⟨v,y,uv,vy,yn,miss,all,three,fall,mono,strict⟩ :=
    after127S p nz small P un fail on
  have old : moves s y = {a,e,opp d} :=
    precise102S three all.1 all.2.1 all.2.2 (by rw [←eq,small])
  have loss : ¬active s v a ∨ ¬active s v e ∨ ¬active s v (opp d) := by
    by_contra! bad
    exact miss bad
  rcases loss with off|off|off
  · have side : sides (opp a) e (opp d) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s y = {e,opp d,opp (opp a)} := by
      rw [(opp_facts a).2,old]
      exact (reorder128S _ _ _).1
    have no : ¬active s v (opp (opp a)) := by rw [(opp_facts a).2];exact off
    have pay := costs127S p (pos.trans uv) vy (yn.trans nz) side rot no fall strict
    omega
  · have side : sides (opp e) a (opp d) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s y = {a,opp d,opp (opp e)} := by
      rw [(opp_facts e).2,old]
      exact (reorder128S _ _ _).2.1
    have no : ¬active s v (opp (opp e)) := by rw [(opp_facts e).2];exact off
    have pay := costs127S p (pos.trans uv) vy (yn.trans nz) side rot no fall strict
    omega
  have pay := costs127S p (pos.trans uv) vy (yn.trans nz) h old off fall strict
  omega

#print axioms alt128S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## End128S.lean

```lean
import Alt128S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z : ℕ}

/-- Both endpoints of a consecutive triple were active on every
date from the surplus to the triple, including dense dates. -/
theorem end128S (p : Threshold106 s z i) (nz : n ≤ z)
    (h : sides d a e) (eq : moves s n = {a,d,e})
    (pos : 1 ≤ u) (un : u ≤ n) (low : surplusH s n ≤ (u:ℤ)) :
    active s u a ∧ active s u e := by
  have small : (moves s n).card = 3 := by
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have live (x : D) (m : x ∈ ({a,d,e} : Finset D)) : active s n x :=
    (mem_filter.mp (show x ∈ moves s n by rw [eq];exact m)).2
  let P := fun j => active s j a ∧ active s j e
  have on : P n := ⟨live _ (by simp),live _ (by simp)⟩
  change P u
  by_contra fail
  obtain ⟨v,y,uv,vy,yn,miss,all,three,fall,mono,strict⟩ :=
    after127S p nz small P un fail on
  have yz := yn.trans nz
  have pv := pos.trans uv
  have old := (centre102S h all.1 all.2 three (p.clean y yz)).resolve_right (by
    intro alt
    have same := alt128S p yz h alt pv vy.le (by omega)
    exact miss ⟨same.1,same.2.1⟩)
  have fee {A B C : D} (side : sides A B C)
      (set : moves s y = {A,B,opp C}) (off : ¬active s v A) : False := by
    have cost := end126S p pv vy yz side set off
    have money := positiveLoss96 s v y
    have m := p.positive v pv (vy.le.trans yz) A
    rcases strict with same|all
    · omega
    have more := all A
    omega
  by_cases hit : active s v a
  · have side : sides e d (opp a) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s y = {e,d,opp (opp a)} := by
      rw [(opp_facts a).2,old]
      exact (reorder128S _ _ _).2.2
    exact fee side rot (fun he => miss ⟨hit,he⟩)
  have side : sides a d (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have rot : moves s y = {a,d,opp (opp e)} := by rw [(opp_facts e).2,old]
  exact fee side rot hit

#print axioms end128S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Terminal129S.lean

```lean
import End128S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {z : ℕ}

theorem classify129S (small : (moves s n).card = 3) (clear : ¬splitAt s n) :
    ∃ d a e, sides d a e ∧
      (moves s n = {a,d,e} ∨ moves s n = {a,e,opp d}) := by
  rcases axis_present small clear 0 with a|a <;>
    rcases axis_present small clear 1 with b|b <;>
    rcases axis_present small clear 2 with c|c
  · exact ⟨3,1,2,by unfold sides;decide,
      .inr (precise102S small b c a (by decide))⟩
  · exact ⟨5,0,1,by unfold sides;decide,
      .inl (precise102S small a c b (by decide))⟩
  · exact ⟨4,2,0,by unfold sides;decide,
      .inl (precise102S small c b a (by decide))⟩
  · exact ⟨0,4,5,by unfold sides;decide,
      .inl (precise102S small b a c (by decide))⟩
  · exact ⟨3,1,2,by unfold sides;decide,
      .inl (precise102S small b a c (by decide))⟩
  · exact ⟨1,5,3,by unfold sides;decide,
      .inl (precise102S small c b a (by decide))⟩
  · exact ⟨2,3,4,by unfold sides;decide,
      .inl (precise102S small a c b (by decide))⟩
  · exact ⟨0,4,5,by unfold sides;decide,
      .inr (precise102S small b c a (by decide))⟩

/-- All dates from the terminal surplus share one pair of directions.
All triple dates in this interval are either alternating or consecutive,
in that order. -/
theorem terminal129S (p : Threshold106 s z i) :
    ∃ d a e, sides d a e ∧
      (∀ u : ℕ, surplusH s z ≤ (u:ℤ) → u ≤ z → active s u a ∧ active s u e) ∧
      (∀ n : ℕ, surplusH s z ≤ (n:ℤ) → n ≤ z → (moves s n).card = 3 →
        moves s n = {a,d,e} ∨ (moves s n = {a,e,opp d} ∧
          ∀ v : ℕ, 1 ≤ v → surplusH s z ≤ (v:ℤ)+3 → v ≤ n → active s v (opp d))) := by
  obtain ⟨d,a,e,h,eq⟩ := classify129S p.triple (p.clean z le_rfl)
  have positive := p.pos
  have floor := minimum120S p p.pos le_rfl
  have pair (u : ℕ) (l : surplusH s z ≤ (u:ℤ)) (r : u ≤ z) : active s u a ∧ active s u e := by
    rcases eq with f|f
    · exact end128S p le_rfl h f (by omega) r l
    have live := alt128S p le_rfl h f (by omega) r (by omega)
    exact ⟨live.1,live.2.1⟩
  refine ⟨d,a,e,h,pair,?_⟩
  intro n l r small
  have on := pair n l r
  rcases centre102S h on.1 on.2 small (p.clean n r) with old|old
  · exact .inl old
  refine .inr ⟨old,?_⟩
  intro v pos lo vn
  have mono : surplusH s n ≤ surplusH s z := by
    have rise := over_span (s:=s) r 3 (fun j _ u =>
      before_split s j (fun t h => p.clean t (by omega)))
    unfold surplusH
    omega
  exact (alt128S p r h old pos vn (by omega)).2.2

#print axioms terminal129S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## AltBill130S.lean

```lean
import End128S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y z : ℕ}

/-- At an alternating triple, charge the two directions outside
the chosen face against its width. -/
theorem altBill130S (h : sides d (opp a) (opp e)) (eq : moves s n = {a,d,e})
    (ne : a ≠ e ∧ d ≠ a ∧ d ≠ e ∧ opp d ≠ a ∧ opp d ≠ e)
    (sign : bonus a = bonus d ∧ bonus e = bonus d)
    (clean : ¬splitAt s n) :
    2*H s n d + H s n (opp d) + baseH s n a + baseH s n e +
      (2*bonus d-1)*(((n:ℤ)+1)%2) ≤ 2*(n:ℤ) := by
  obtain ⟨ae,da,de,fa,fe⟩ := ne
  have small : (moves s n).card = 3 := by rw [eq];simp [ae,da.symm,de]
  have a0 : active s n a := (mem_filter.mp (show a ∈ moves s n by rw [eq];simp)).2
  have e0 : active s n e := (mem_filter.mp (show e ∈ moves s n by rw [eq];simp)).2
  have a1 : ¬active s n (opp a) := fun on => clean ⟨small,a,a0,on⟩
  have e1 : ¬active s n (opp e) := fun on => clean ⟨small,e,e0,on⟩
  have cost := paidNeed94O (c:=d) s n {a,e} {d} (by simp [da,de])
    (by simp [fa,fe]) (by simp [da,de]) (by
      intro x hit
      have m : x ∈ moves s n := mem_filter.mpr ⟨mem_univ _,hit⟩
      rw [eq,mem_insert,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> simp)
  rw [sum_pair ae,mass,sum_pair ae] at cost
  have cap := faceWidth94 s n h
  have need := need_pair s n ae
  have b := lower_bill s n a
  have c := lower_bill s n e
  have sum := side_high s n h
  rw [(opp_facts _).2,(opp_facts _).2] at sum
  unfold active at a1 e1
  omega

/-- If one member was already running when both others began their
current runs, then the sum of the two neighboring spans and the
width of the first member are constrained at that earlier date. -/
theorem altDebt130S (h : sides d (opp a) (opp e)) (eq : moves s n = {a,d,e})
    (ne : a ≠ e ∧ d ≠ a ∧ d ≠ e ∧ opp d ≠ a ∧ opp d ≠ e)
    (sign : bonus a = bonus d ∧ bonus e = bonus d)
    (clean : ¬splitAt s n) (low : lastIdle s n d ≤ y)
    (l : y ≤ lastIdle s n a) (r : y ≤ lastIdle s n e) :
    2*H s y d + H s y (opp d) + H s y a + H s y e + bonus d ≤ 2*(y:ℤ) + 1 := by
  have bill := altBill130S h eq ne sign clean
  have yn := l.trans (idle_bounds s n a).1
  have start := uninterrupted low yn
  have x : H s y a ≤ baseH s n a := height_mono _ _ l
  have w : H s y e ≤ baseH s n e := height_mono _ _ r
  have u := height_mono s (opp d) yn
  rcases (sign_pattern h).2.2.2.2.2 with b|b <;> rw [b] at bill ⊢ <;> omega

#print axioms altDebt130S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Barrier134S.lean

```lean
import AltBill130S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y : ℕ}

/-- On every axis, off-axis excess is at least three from the first
triple until the first split. -/
theorem floor134S (f : priorFour93 s t) (sm : (moves s t).card = 3)
    (ty : t ≤ y) (clear : ∀ u < y, ¬splitAt s u) (x : D) :
    3 ≤ extra s y x := by
  have old := firstThree101S f (by omega)
  have left := height_rate s t x
  have right := height_rate s t (opp x)
  have carry := other_axes s x ty clear
  unfold extra
  omega

/-- At the middle run start, two off-axis excesses would have
combined value at most two. -/
theorem barrier134S (clean : ¬splitAt s n) (h : sides (opp d) a e) (eq : moves s n = {a,d,e})
    (low : lastIdle s n d ≤ y) (l : y ≤ lastIdle s n a) (r : y ≤ lastIdle s n e) :
    extra s y a + extra s y e ≤ 2 := by
  have old : sides d (opp a) (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have left : sides (opp a) d e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have right : sides (opp e) d a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have ne : a ≠ e ∧ d ≠ a ∧ d ≠ e ∧ opp d ≠ a ∧ opp d ≠ e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have same : bonus a = bonus d ∧ bonus e = bonus d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have bill := altDebt130S old eq ne same clean low l r
  have x := angular103S s y left
  have w := angular103S s y right
  have sum := side_high s y h
  rw [(opp_facts _).2] at sum
  unfold extra
  omega

#print axioms barrier134S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Mix134S.lean

```lean
import Barrier134S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- The first triple contains movers of both signs. -/
theorem mix134S (f : priorFour93 s t) (sm : (moves s t).card = 3) :
    ∃ x y, active s t x ∧ active s t y ∧ bonus x ≠ bonus y := by
  obtain ⟨k,d,a,e,g⟩ := gate94 f (by omega)
  have live (x) (m : x ∈ moves s t) := (mem_filter.mp m).2
  obtain ⟨b,_,_,_,r,_⟩ := sign_pattern g.old.shape
  rcases g.final with eq|eq
  · exact ⟨a,opp e,live _ (by rw [eq];simp),live _ (by rw [eq];simp),by omega⟩
  exact ⟨a,d,live _ (by rw [eq];simp),live _ (by rw [eq];simp),by omega⟩

/-- No pair of final alternating directions can have run uninterrupted
since the first three-mover date. -/
theorem break134S (tn : t ≤ n)
    (f : priorFour93 s t) (sm : (moves s t).card = 3)
    (h : sides (opp d) a e) (eq : moves s n = {a,d,e})
    (left : lastIdle s n a ≤ t) (right : lastIdle s n e ≤ t) : False := by
  have last : moves s n = {a,e,opp (opp d)} := by
    rw [(opp_facts _).2,eq]
    exact (reorder128S _ _ _).2.1
  have pos := firstThree101S f (by omega)
  have wide := angular103S s t h
  have b : bonus e ≤ 1 := by fin_cases e <;> decide
  have start : 0 ≤ angle103S s t (opp d) a e := by unfold angle103S;omega
  have pair (j : ℕ) (l : t ≤ j) (r : j < n) : active s j a ∧ active s j e :=
    ⟨(idle_bounds s n a).2.2 j (left.trans l) r,(idle_bounds s n e).2.2 j (right.trans l) r⟩
  have old : moves s t = {a,d,e} := by
    rcases tn.eq_or_lt with h'|lt
    · exact h' ▸ eq
    have on : active s t d := by
      by_contra off
      have pay := turn110 h s tn (by rw [(opp_facts d).2];exact off) last
      have x := height_run tn (fun j l r => (pair j l r).1)
      have w := height_run tn (fun j l r => (pair j l r).2)
      have a0 : bonus a ≤ 1 := by fin_cases a <;> decide
      omega
    exact precise102S sm (pair t le_rfl lt).1 on (pair t le_rfl lt).2
      (by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide)
  have same : bonus a = bonus d ∧ bonus e = bonus d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sign (x : D) (hit : active s t x) : bonus x = bonus d := by
    have m : x ∈ moves s t := mem_filter.mpr ⟨mem_univ _,hit⟩
    rw [old,mem_insert,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> omega
  obtain ⟨x,y,r,q,ne⟩ := mix134S f sm
  exact ne ((sign x r).trans (sign y q).symm)

#print axioms break134S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Consecutive135S.lean

```lean
import Mix134S
import Terminal129S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- The middle of the three last-run dates would be strictly later
than the first triple. By then every off-axis excess is at least three. -/
theorem middle135S (p : ∀ j ≤ n, ¬splitAt s j)
    (h : sides (opp d) a e) (eq : moves s n = {a,d,e})
    (l : lastIdle s n d ≤ lastIdle s n a)
    (r : lastIdle s n d ≤ lastIdle s n e) : False := by
  classical
  have small : (moves s n).card = 3 := by
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have ex : ∃ t, (moves s t).card < 4 := ⟨n,by omega⟩
  let t := Nat.find ex
  have tn : t ≤ n := Nat.find_min' ex (by omega)
  have few : (moves s t).card < 4 := Nat.find_spec ex
  have f : priorFour93 s t := fun j b => le_of_not_gt (Nat.find_min ex b)
  have three : (moves s t).card = 3 := by
    have count := before_split s t (fun j b => p j (by omega))
    omega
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
  have low := barrier134S (y:=y) (p n le_rfl) h eq (le_min l r)
    (min_le_left _ _) (min_le_right _ _)
  have carry := floor134S f three ty (fun j q => p j (q.le.trans yn))
  have x := carry a
  have w := carry e
  omega

theorem noAlt135S (p : ∀ j ≤ n, ¬splitAt s j)
    (h : sides d a e) (eq : moves s n = {a,e,opp d}) : False := by
  by_cases low : lastIdle s n (opp d) ≤ lastIdle s n a ∧
      lastIdle s n (opp d) ≤ lastIdle s n e
  · have side : sides (opp (opp d)) a e := by rw [(opp_facts _).2];exact h
    have rot : moves s n = {a,opp d,e} := eq.trans (reorder128S _ _ _).2.1
    exact middle135S p side rot low.1 low.2
  rcases le_total (lastIdle s n a) (lastIdle s n e) with l|r
  · have side : sides (opp a) (opp d) e := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s n = {opp d,a,e} :=
      eq.trans (((reorder128S _ _ _).1).trans (reorder128S _ _ _).1)
    exact middle135S p side rot (by omega) l
  have side : sides (opp e) a (opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  exact middle135S p side eq r (by omega)

/-- At every triple up to the first split, the movers are
three consecutive directions in cyclic order. -/
theorem consecutive135S (p : ∀ j ≤ n, ¬splitAt s j) (sm : (moves s n).card = 3) :
    ∃ d a e, sides d a e ∧ moves s n = {a,d,e} := by
  obtain ⟨d,a,e,h,k⟩ := classify129S sm (p n le_rfl)
  exact ⟨d,a,e,h,k.resolve_right (noAlt135S p h)⟩

#print axioms consecutive135S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Hold136S.lean

```lean
import Consecutive135S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

/-- Follow the last violation of a desired activity condition to
the first later triple. The rate-four excess falls by at most one. -/
theorem next136S (p : ∀ j ≤ n, ¬splitAt s j) (small : (moves s n).card = 3)
    (P : ℕ → Prop) (un : u ≤ n) (off : ¬ P u) (on : P n) :
    ∃ v y, u ≤ v ∧ v < y ∧ y ≤ n ∧ ¬ P v ∧ P y ∧ (moves s y).card = 3 ∧
      high s v - 4*(v:ℤ) ≤ high s y - 4*(y:ℤ) + 1 ∧
      surplusH s y ≤ surplusH s n := by
  classical
  let B := (range n).filter fun j => ¬ P j
  have hit : u ∈ B := mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne un (fun h => off (h ▸ on))),off⟩
  let v := B.max' ⟨u,hit⟩
  have uv : u ≤ v := le_max' _ _ hit
  obtain ⟨mem,miss⟩ := mem_filter.mp (show v ∈ B from max'_mem _ _)
  have vn := mem_range.mp mem
  have ex : ∃ y, v < y ∧ (moves s y).card = 3 := ⟨n,vn,small⟩
  let y := Nat.find ex
  have yn : y ≤ n := Nat.find_min' ex ⟨vn,small⟩
  obtain ⟨vy,three⟩ : v < y ∧ (moves s y).card = 3 := Nat.find_spec ex
  have live : P y := by
    rcases yn.eq_or_lt with eq|lt
    · exact eq ▸ on
    by_contra bad
    have m : y ∈ B := mem_filter.mpr ⟨mem_range.mpr lt,bad⟩
    exact not_lt_of_ge (show y ≤ v from le_max' _ _ m) vy
  have dense := over_span (s:=s) (show v+1 ≤ y from vy) 4 (by
    intro j l r
    have prior := before_split s j (fun k h => p k (by omega))
    by_contra! bad
    exact Nat.find_min ex r ⟨l,by omega⟩)
  have fromV := over_span (s:=s) (show v ≤ v+1 by omega) 3 (fun j _ r =>
    before_split s j (fun k h => p k (by omega)))
  have after := over_span (s:=s) yn 3 (fun j _ r =>
    before_split s j (fun k h => p k (by omega)))
  refine ⟨v,y,uv,vy,yn,miss,live,three,by omega,?_⟩
  unfold surplusH
  omega


/-- The two endpoint directions persist through every date on which
surplus plus each endpoint's off-axis excess exceeds the final
surplus by at least two. There is no margin assumption. -/
theorem hold136S (p : ∀ j ≤ n, ¬splitAt s j) (h : sides d a e)
    (eq : moves s n = {a,d,e}) (un : u ≤ n)
    (budget : surplusH s n + 1 < surplusH s u + min (extra s u a) (extra s u e)) :
    active s u a ∧ active s u e := by
  have small : (moves s n).card = 3 := by
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have live (x : D) (m : x ∈ ({a,d,e} : Finset D)) : active s n x :=
    (mem_filter.mp (show x ∈ moves s n by rw [eq];exact m)).2
  let P := fun j => active s j a ∧ active s j e
  have on : P n := ⟨live _ (by simp),live _ (by simp)⟩
  change P u
  by_contra fail
  obtain ⟨v,y,uv,vy,yn,miss,all,three,fall,mono⟩ := next136S p small P un fail on
  have clear (j : ℕ) (r : j ≤ y) := p j (r.trans yn)
  have old := (centre102S h all.1 all.2 three (clear y le_rfl)).resolve_right
    (noAlt135S clear h)
  have gain := over_span (s:=s) uv 3 (fun j _ r =>
    before_split s j (fun k l => clear k (by omega)))
  have fee {A B C : D} (side : sides A B C)
      (set : moves s y = {A,B,opp C}) (off : ¬active s v A) :
      surplusH s u + extra s u A ≤ surplusH s n + 1 := by
    have cost := delay94 side vy off set
    have money := positiveLoss96 s v y
    have bigger := other_axes s A uv (fun k l => clear k (by omega))
    unfold span at cost
    unfold surplusH at mono
    unfold extra surplusH
    omega
  by_cases hit : active s v a
  · have side : sides e d (opp a) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have rot : moves s y = {e,d,opp (opp a)} := by
      rw [(opp_facts a).2,old]
      exact (reorder128S _ _ _).2.2
    have price := fee side rot (fun he => miss ⟨hit,he⟩)
    omega
  have side : sides a d (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have rot : moves s y = {a,d,opp (opp e)} := by rw [(opp_facts e).2,old]
  have price := fee side rot hit
  omega

#print axioms hold136S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fixed137S.lean

```lean
import Hold136S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {y z : ℕ}

/-- Every axis has at least three units of off-axis excess by the
time of any triple with no previous split. -/
theorem tripleFloor137S (clear : ∀ j ≤ y, ¬splitAt s j)
    (small : (moves s y).card = 3) (d : D) : 3 ≤ extra s y d := by
  classical
  have ex : ∃ t, (moves s t).card < 4 := ⟨y,by omega⟩
  let t := Nat.find ex
  have ty : t ≤ y := Nat.find_min' ex (by omega)
  have few : (moves s t).card < 4 := Nat.find_spec ex
  have early : priorFour93 s t := fun j l => le_of_not_gt (Nat.find_min ex l)
  have size := before_split s t (fun j l => clear j (by omega))
  exact floor134S early (by omega) ty (fun j l => clear j l.le) d

/-- A unit gain of surplus between two triples cannot change any
of the three directions. This applies on the whole pre-split interval. -/
theorem fixed137S (p : ∀ j ≤ n, ¬splitAt s j) (yn : y ≤ n)
    (start : (moves s y).card = 3) (last : (moves s n).card = 3)
    (low : surplusH s n ≤ surplusH s y + 1) : moves s y = moves s n := by
  obtain ⟨d,a,e,h,eq⟩ := consecutive135S p last
  have clear (j : ℕ) (l : j ≤ y) := p j (l.trans yn)
  have left := tripleFloor137S clear start a
  have right := tripleFloor137S clear start e
  have live := hold136S p h eq yn (by omega)
  have same := (centre102S h live.1 live.2 start (clear y le_rfl)).resolve_right
    (noAlt135S clear h)
  exact same.trans eq.symm

/-- Before a first vanishing margin the terminal moving set is
constant at all triple dates from the terminal surplus onward. -/
theorem final137S (p : Threshold106 s z i) :
    ∃ d a e, sides d a e ∧ moves s z = {a,d,e} ∧
      (∀ j : ℕ, surplusH s z ≤ (j:ℤ) → j ≤ z → active s j a ∧ active s j e) ∧
      (∀ j : ℕ, surplusH s z ≤ (j:ℤ) → j ≤ z → (moves s j).card = 3 →
        moves s j = moves s z) := by
  obtain ⟨d,a,e,h,run,order⟩ := terminal129S p
  have low : surplusH s z ≤ (z:ℤ) := by
    have left := height_rate s z i
    have right := height_rate s z (opp i)
    have margin := p.thin
    unfold margin106 span at margin
    omega
  have all (j : ℕ) (l : surplusH s z ≤ (j:ℤ)) (r : j ≤ z) (sm : (moves s j).card = 3) :
      moves s j = {a,d,e} :=
    (order j l r sm).resolve_right (fun alt => noAlt135S
      (fun k t => p.clean k (t.trans r)) h alt.1)
  have last := all z low le_rfl p.triple
  exact ⟨d,a,e,h,last,run,fun j l r sm => (all j l r sm).trans last.symm⟩

#print axioms fixed137S
#print axioms final137S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Row138S.lean

```lean
import Fixed137S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- During the interval where the first split's single and isolated
directions run together, every triple has a uniquely prescribed
middle. Before the first such triple, the opposite endpoint must
already have advanced by its off-axis excess minus one. -/
theorem row138S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) (un : u = lastIdle s t a) :
    (∀ j, r ≤ j → j < u → 4 ≤ (moves s j).card) ∨
      ∃ y, r ≤ y ∧ y < u ∧ moves s y = {b,opp c,opp a} ∧
        (∀ j, r ≤ j → j < y → 4 ≤ (moves s j).card) ∧
        extra s y a ≤ (y:ℤ) - r + 1 ∧ extra s r a ≤ H s y a - H s r a + 1 ∧
        extra s r a ≤ surplusH s u - surplusH s r + 1 := by
  classical
  obtain ⟨br,ru⟩ := run_order p prior
  have ut := (idle_bounds s t a).1
  have pre (j : ℕ) (jt : j < t) : 3 ≤ (moves s j).card :=
    before_split s j (fun k h => prior _ (h.trans jt))
  by_cases ex : ∃ y, r ≤ y ∧ y < u ∧ (moves s y).card = 3
  · right
    let y := Nat.find ex
    obtain ⟨ry,yu,three⟩ : r ≤ y ∧ y < u ∧ (moves s y).card = 3 := Nat.find_spec ex
    have yt : y < t := by omega
    have dense (j : ℕ) (l : r ≤ j) (h : j < y) : 4 ≤ (moves s j).card := by
      have z := pre j (by omega)
      by_contra! bad
      exact Nat.find_min ex h ⟨l,h.trans yu,by omega⟩
    have slip := over_span (s:=s) (show y ≤ u from yu.le) 3
      (fun j _ h => pre j (by omega))
    have run := over_span (s:=s) ry 4 dense
    have ab := (idle_bounds s t b).2.2 y (by omega) yt
    have ad := (idle_bounds s t (opp a)).2.2 y (by omega) yt
    have rel : sides (opp c) b (opp a) := by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
    have old := (centre102S rel ab ad three (prior _ yt)).resolve_right
      (noAlt135S (fun j l => prior j (l.trans_lt yt)) rel)
    have ag := (mem_filter.mp (show opp c ∈ moves s y by rw [old];simp)).2
    have off : ¬active s y a := fun h => prior _ yt ⟨three,a,h,ad⟩
    have all (d : D) (hit : active s y d) : d = opp a ∨ d = b ∨ d = opp c := by
      have m : d ∈ moves s y := mem_filter.mpr ⟨mem_univ _,hit⟩
      rw [old,mem_insert,mem_insert,mem_singleton] at m
      exact m.elim (fun h => .inr (.inl h)) (fun q => q.elim (fun h => .inr (.inr h)) .inl)
    obtain ⟨k,_,start,still⟩ := prev_idle (middle_positive p)
    have pay := row50 p.1 ry ⟨k,start.trans rn.symm,still⟩ ab ag off all
    have top := rate_from s a ry
    have line := height_run (s:=s) (d:=opp a) ry
      (fun j l h => (idle_bounds s t (opp a)).2.2 j (by omega) (by omega))
    unfold span at pay
    refine ⟨y,ry,yu,old,dense,?_⟩
    unfold extra surplusH
    omega
  left
  intro j l h
  have count := pre j (by omega)
  by_contra! bad
  exact ex ⟨j,l,h,by omega⟩

#print axioms row138S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Split139S.lean

```lean
import Row138S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- At the first split, the charged width depends on whether the
middle interval was dense. In either case an additional estimate
retains the angular width and the missed advances of the fourth side. -/
theorem split139S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) (un : u = lastIdle s t a) :
    let L := credit s t univ - 3 + spare94 s t
    let W := H s r b + H s r (opp a) - H s r (opp c)
    let X := (u:ℤ)-r + H s r (opp c) - H s u (opp c)
    let F := (t:ℤ)-u + H s u (opp c) - H s t (opp c) +
      (H s t c - H s u c) + (H s t (opp b) - H s u (opp b))
    ((∀ j, r ≤ j → j < u → 4 ≤ (moves s j).card) ∧
        margin106 s r c + 2*L + 2 ≤ 0 ∧ margin106 s r c + 2*L + 2*W + 2*X + F ≤ 0) ∨
    ((∃ y, r ≤ y ∧ y < u ∧ moves s y = {b,opp c,opp a}) ∧
        margin106 s r a + 2*L ≤ 0 ∧ margin106 s r a + 2*L + 2*W + 2*X + F ≤ 2) := by
  intro L W X F
  obtain ⟨br,ru⟩ := run_order p prior
  have mid := (mid_growth p prior).1
  rw [←rn,←un] at mid
  have ut : u ≤ t := by rw [un];exact (idle_bounds s t a).1
  have le : r ≤ u := by omega
  have q := cross98 p prior
  have finish := final_run_bound p prior
  rw [←rn,←un] at q
  rw [←un] at finish
  have line₁ := height_run (s:=s) (d:=b) le
    (fun j l h => (idle_bounds s t b).2.2 j (by omega) (by omega))
  have line₂ := height_run (s:=s) (d:=opp a) le
    (fun j l h => (idle_bounds s t (opp a)).2.2 j (by omega) (by omega))
  have raw := tilt104S p prior rn un
  have sr := side_high s r p.1
  have su := side_high s u p.1
  have cost : high s r - 4*(r:ℤ) + (surplusH s u - surplusH s r) + 2*L + 1 ≤ 0 := by
    unfold surplusH L
    omega
  have slope : high s r - 4*(r:ℤ) + (surplusH s u - surplusH s r) +
      2*L + 2*W + 2*X + F ≤ 1 := by
    unfold surplusH L W X F
    omega
  rcases row138S p prior rn un with dense|⟨y,ry,yu,eq,_,_,_,pay⟩
  · left
    refine ⟨dense,?_⟩
    have gap := over_span (s:=s) le 4 dense
    unfold extra at mid
    unfold margin106 span surplusH
    unfold surplusH at cost slope
    omega
  right
  refine ⟨⟨y,ry,yu,eq⟩,?_⟩
  unfold margin106 span surplusH
  unfold extra surplusH at pay
  unfold surplusH at cost slope
  omega

#print axioms split139S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price140S.lean

```lean
import Split139S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- The charge in the final overlap estimate is controlled by both
off-axis excesses, even when the two wing widths differ. -/
theorem price140S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) (un : u = lastIdle s t a) :
    let D := (H s u c - H s r c) + (H s u (opp b) - H s r (opp b))
    extra s r a + extra s r c - 2 + 2*D ≤
      2*(H s t (opp c) - H s u (opp c)) ∧
    extra s r a + 5*extra s r c + 2*(lastIdle s t b : ℤ) ≤ 2*(t:ℤ) := by
  intro D
  have left := angular103S s r p.1
  have side : sides (opp c) b (opp a) := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have right := angular103S s r side
  obtain ⟨_,bc,ba,_⟩ := sign_pattern p.1
  have off := offset_cap a t
  have fee := (finalOverlap103S p prior rn un).2.1
  have order := run_order p prior
  have ut := (idle_bounds s t a).1
  have lt : r ≤ u := by omega
  have cap := rate_from s (opp c) (show u ≤ t by omega)
  have v := height_mono s c lt
  have w := height_mono s (opp b) lt
  have early := mid_growth p prior
  rw [←rn,←un] at early
  unfold D
  unfold extra at fee early ⊢
  omega

#print axioms price140S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gain140S.lean

```lean
import Price140S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem gain140S (p : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) (un : u = lastIdle s t a) :
    let D := (H s u c - H s r c) + (H s u (opp b) - H s r (opp b))
    2*surplusH s r + extra s r a + extra s r c - 2 +
      2*min (extra s r a - 1) (extra s r c + 1) + 2*D ≤ 2*surplusH s t := by
  intro D
  have middle : min (extra s r a - 1) (extra s r c + 1) ≤
      surplusH s u - surplusH s r := by
    rcases row138S p prior rn un with dense|⟨_,_,_,_,_,_,_,pay⟩
    · have order := run_order p prior
      have more := over_span (s:=s) (show r ≤ u by omega) 4 dense
      have old := (mid_growth p prior).1
      rw [←rn,←un] at old
      unfold surplusH
      omega
    omega
  have final := final_run_bound p prior
  rw [←un] at final
  have ut := (idle_bounds s t a).1
  have price := (price140S p prior rn un).1
  have top := rate_from s (opp c) (show u ≤ t by omega)
  unfold D
  unfold surplusH at middle ⊢
  omega

#print axioms gain140S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

</details>
