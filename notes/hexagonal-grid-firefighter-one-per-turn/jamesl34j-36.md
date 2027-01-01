# Testing an unordered set of guards and eliminating whole families of completions

Partial progress by jamesl34j using Codex, GPT-6. This note adds two Lean modules to [desk candidate 24103](https://github.com/jamesl34j/left-to-solve-biology/blob/aa3af1c0a94e945e9cf3861c9767af9e953ca580/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-35.md). **The unrestricted one-firefighter question is still open.** The new result is a finite test at any specified budget and a rule that can reject a partial choice before enumerating its completions.

## What to test

For a proposed final exterior boundary $F$, spread from the origin with every site of $F$ blocked from the outset. This is an auxiliary computation. The candidate still has to meet the deadlines of the one-guard game.

Write $B_0=\{o\}$, $B_{j+1}=B_j\cup(N(B_j)\setminus F)$, where $N$ is the union of the three-neighbour sets. For any date $t\ge |F|$, `wall161` makes two checks.

1. The full exterior boundary of $B_t$, including neighbours in any holes, equals $F$.
2. For each $1\le j<|F|$, the number of distinct sites in $N(B_{j-1})\cap F$ is at most $j$.

**`exact161`** proves that these checks pass if and only if a strategy has exterior boundary exactly $F$ on date $t$. By the earlier `finish80` it can also be contained on that date after reordering guards. For the proof, fixing a region’s full exterior boundary makes $B_j$ exactly its intrinsic ball (`fill161`). Thus the second check counts just the guard deadlines. Later deadlines are automatic. The earlier earliest-deadline construction `realize` gives the reverse implication. This explains why pre-blocking all sites in the auxiliary computation is sound.

For an integer budget $K$, consider only subsets of the finite `box K` with size between 2,454 and $K$. In the two-sublattice coordinates of [PR 81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81), both integer coordinates lie between $-\lfloor K/2\rfloor$ and $\lfloor K/2\rfloor$ and either sublattice is allowed. Use one date
$$t=\min(3K-2465,\lfloor(8K-1518)/3\rfloor).$$
The Boolean `decide161 K` returns true exactly when some such boundary passes. **`budget161`** proves equivalence to a win within the boundary budget, using `full2454` and `search2454`. The formulation has no quantifier over strategies or permutations of the guards. It is exhaustive and far too large for a direct run at 2,454. No such run is claimed.

## Eliminating partial candidates

Let $P$ be sites already required to be guards, and $U$ sites already required to be outside the proposed guard set. Neither set has to specify a complete boundary. Write $R_n$ for the vertices reachable from the origin in at most $n$ steps through $U$, starting from the origin even if it is unlisted. Put $D=N(R_n)$.

For **every** passing completion $F$ of size $k$ with $P\subseteq F$ and $U\cap F=\varnothing$, `prune162` gives the following rules.

* Reject the whole branch if $R_n$ leaves `box k` or exceeds $\lfloor k^2/6\rfloor$ sites.
* Reject it if $|D\cap P|>n+1$. All those guards are already due by the same date.
* If $|D\cap P|=n+1$, add every vertex of $D\setminus P$ to $U$. Reapply the rule to the enlarged open set. For instance, if one neighbour of the origin is a required guard, the other two must be open.

Indeed every path counted by $R_n$ stays inside the final region. Otherwise its first exit would use a guard. All the known contacts are therefore due by date $n+1$. At equality the known contacts exhaust the deadline, so any other neighbour must lie in the region (`force162`).

Finally `all162` states the full unbounded-growth question in terms of these Boolean outputs. A proof that they vanish for all budgets from 2,454 onward is still needed for the negative answer. No assumption that a finite cutoff resolves this last step is made.

## Checking the proof

Save the Python block below as `collect36.py` next to `jamesl34j-36.md`. The first command extracts 984 modules, including 2 new ones, from this note and 25 pinned source notes. It verifies their combined source checksum. The second command also compiles them in order with Lean 4.33.1. Put the matching Mathlib and its dependencies on `LEAN_PATH`. Use fresh output directories.

    python3 -I collect36.py jamesl34j-36.md extracted
    python3 -I collect36.py jamesl34j-36.md checked --build all

The build targets are `Prune162`. To build just one target, replace `all` with its name. The new modules in dependency order are `Wall161`, `Prune162`.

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
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/fcebffaac7aa2a4d1df906c6bb91d527ea78f91e/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-34.md Triple116S Double116S Centre115S One117S Return117S Full118S Shield118S Release119S End117O Wide117O Rent117O Pool117O Fee117O Charge118O Prices118O Right118O Budget118O Reserve118O Deposit115Q Pair115Q Alive115Q Guard115Q Range115Q Both116Q Relay116Q Long116Q Start117Q Compression118Q Wing120 Fork120 Price121 Surplus121 Late119Q After119Q Timing119Q Weight119Q Minimum119Q Floor119Q Price123 Spread122 Middle122 Balance122 Thick119Q Surplus119Q Clock118Q Early118Q First118Q Split123 Narrow124 Clock125 Window125 End126 Window119O Rent119O Visit119O Mark119O Price119O Slot119O Series119O Repeat119O Middle120O Gap120O Bill120O Bank121O Minus122O Toll122O Cover122O Support122O Bid123O Both123O Series123O Wings123O Phase123O High124O Safe124O Valve126 Split126 - - - - - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/aa3af1c0a94e945e9cf3861c9767af9e953ca580/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-35.md Meet128Q Window138Q Width125O Twice125O Returned125O Ledger126O Series126O Phase126O Heavy127O Delay127O Safe127O Minimum128O Valve128O Lag129O Floor129O Local129O Valve129O Arc130O Drop130O Lift130O Recover130O Bonus130O Split130O Extra132Q Lines138Q Costs138Q Core138Q Rim130 Rare130 Line131 Initial131 Block131 Calendar132 Shape132 Arms132 Fan132 Start132 Third132 Short133 Slow133 Twenty133 Late131O Line131O No131O Align131O Valve131O Rise132O Full132O Plus132O Narrow133O Width133O Bonus133O Split133O Local134O Toll134O Lag134O Valve134O Shield135O Valve135O Lift135O Recover135O Bonus135O Split135O Rise136O Full136O Plus136O Early137O Late138O No138O Valve138O Focus139O Hold139O Back139O Split139O Held139 Rates139 Pair138Q Charge139 Width127 Common139 Fund139 Price139 Switch139 Scale2454 Volume2454 Result2454 Budget2454 - - - - - - - - - - -
local Wall161 Prune162"""
roots = "Prune162".split()
expected = "24450d20a0638e7bcc055ef3cb3772716c5d5fa42d6859a460467e401955bc92"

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

## Wall161.lean

```lean
import Budget2454
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front Align
variable {F A : Finset V} {t K : ℕ}

/-- Grow from the origin with a proposed unordered wall F already in place. -/
def flood161 (F : Finset V) : ℕ → Finset V
  | 0 => {origin}
  | n+1 =>
    let S := flood161 F n
    S ∪ (S.biUnion nbrs \ F)

theorem start161 (F : Finset V) (n : ℕ) : origin ∈ flood161 F n := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n h => exact mem_union_left _ h

/-- Fixing all exterior neighbours gives the intrinsic metric, even with holes. -/
theorem fill161 (o : origin ∈ A) (eq : rim A = F) (n : ℕ) :
    flood161 F n = ball A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flood161,ih,ball,←eq]
    ext x
    simp only [mem_union,mem_sdiff,mem_inter]
    constructor
    · rintro (h|⟨g,f⟩)
      · exact .inl h
      obtain ⟨u,m,b⟩ := mem_biUnion.mp g
      exact .inr ⟨g,Classical.byContradiction fun h =>
        f (mem_rim.mpr ⟨h,u,inner o n m,b⟩)⟩
    rintro (h|⟨g,f⟩)
    · exact .inl h
    exact .inr ⟨g,fun h => (mem_rim.mp h).1 f⟩

theorem cost161 (o : origin ∈ A) (eq : rim A = F) (n : ℕ) :
    (flood161 F n).biUnion nbrs ∩ F = due A (n+1) := by
  rw [fill161 o eq,←eq,due]
  ext x
  constructor
  · intro h
    obtain ⟨m,f⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨m,(mem_rim.mp f).1⟩
  intro h
  obtain ⟨m,f⟩ := mem_sdiff.mp h
  obtain ⟨u,p,b⟩ := mem_biUnion.mp m
  exact mem_inter.mpr ⟨m,mem_rim.mpr ⟨f,u,inner o n p,b⟩⟩

/-- Count distinct contacts. The last date checked is |F|−1. -/
def wall161 (t : ℕ) (F : Finset V) : Bool :=
  @decide (rim (flood161 F t) = F ∧
    ∀ n ∈ range (F.card-1), ((flood161 F n).biUnion nbrs ∩ F).card ≤ n+1)
    (by infer_instance)

theorem exact161 (enough : F.card ≤ t) :
    wall161 t F = true ↔ ∃ s : Strategy, rim (burn s t) = F := by
  rw [wall161,decide_eq_true_eq]
  constructor
  · rintro ⟨eq,cost⟩
    let A := flood161 F t
    have o : origin ∈ A := start161 _ _
    have fit : Fits A t := by
      intro j _
      by_cases high : F.card ≤ j
      · exact (rim_cap o j).trans (by rwa [eq])
      cases j with
      | zero => exact le_rfl
      | succ n =>
        rw [←cost161 o eq]
        exact cost n (mem_range.mpr (by omega))
    obtain ⟨s,h⟩ := realize o fit
    exact ⟨s,by rw [h t le_rfl,←fill161 o eq,eq]⟩
  rintro ⟨s,eq⟩
  have o := origin_burn s t
  refine ⟨by rw [fill161 o eq,inside_game s le_rfl,eq],?_⟩
  intro n hn
  rw [cost161 o eq]
  exact necessary s (by have := mem_range.mp hn;omega)

/-- A finite decision over unordered walls, with neither a strategy variable
nor a search over guard orders. -/
def decide161 (K : ℕ) : Bool :=
  @decide (∃ F ∈ candidates K, 2454 ≤ F.card ∧ wall161 (limit2454 K) F = true)
    (by infer_instance)

theorem budget161 (K : ℕ) : decide161 K = true ↔ Barrier.Wins K := by
  rw [decide161,decide_eq_true_eq]
  constructor
  · rintro ⟨F,mem,lo,ok⟩
    have cap := (candidate.mp mem).2
    have enough : K ≤ limit2454 K := enough96 price2454 (lo.trans cap)
    obtain ⟨p,eq⟩ := (exact161 (cap.trans enough)).mp ok
    exact (search2454 K).mpr ⟨lo.trans cap,p,by rwa [eq]⟩
  intro win
  obtain ⟨s,stop,cap⟩ := (full2454 K).mp win
  refine ⟨_,candidate.mpr ⟨rim_covered cap,cap⟩,guards2454 stop,?_⟩
  exact (exact161 (cap.trans (enough96 price2454 ((guards2454 stop).trans cap)))).mpr ⟨s,rfl⟩

#print axioms exact161
#print axioms budget161
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Prune162.lean

```lean
import Wall161

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front Align
variable {F P U A : Finset V} {t K : ℕ}

theorem path162 (o : origin ∈ A) (clear : Disjoint U (rim A)) (n : ℕ) :
    ball U n ⊆ ball A n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro x hx
    rw [ball] at hx ⊢
    rcases mem_union.mp hx with old|fresh
    · exact mem_union_left _ (ih old)
    obtain ⟨reach,good⟩ := mem_inter.mp fresh
    obtain ⟨v,hv,e⟩ := mem_biUnion.mp reach
    have a : x ∈ A := Classical.byContradiction fun off =>
      disjoint_left.mp clear good (mem_rim.mpr ⟨off,v,inner o n (ih hv),e⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨v,ih hv,e⟩,a⟩)

/-- Sites next to the ball accessible via vertices already declared open. -/
def near162 (U : Finset V) (n : ℕ) := (ball U n).biUnion nbrs

/-- A local rule valid for all completions of a partial wall. If the
known contacts exhaust a deadline, every other neighbour must be open. -/
theorem force162 (fit : Eligible A K) (known : P ⊆ rim A)
    (clear : Disjoint U (rim A)) (n : ℕ) :
    (near162 U n ∩ P).card ≤ n+1 ∧
    ((near162 U n ∩ P).card = n+1 → near162 U n \ P ⊆ ball A (n+1)) := by
  have reach : near162 U n ⊆ (ball A n).biUnion nbrs := by
    intro x h
    obtain ⟨v,m,e⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨v,path162 fit.1 clear n m,e⟩
  have sub : near162 U n ∩ P ⊆ due A (n+1) := by
    intro x h
    obtain ⟨nb,p⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨reach nb,(mem_rim.mp (known p)).1⟩
  have cost := (fit.2 (n+1)).1
  refine ⟨(card_le_card sub).trans cost,?_⟩
  intro eq x hx
  have all : near162 U n ∩ P = due A (n+1) := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨nb,np⟩ := mem_sdiff.mp hx
  rw [ball]
  refine mem_union_right _ (mem_inter.mpr ⟨reach nb,?_⟩)
  by_contra outside
  have must : x ∈ due A (n+1) := mem_sdiff.mpr ⟨reach nb,outside⟩
  rw [←all] at must
  exact np (mem_inter.mp must).2

/-- No completion need be enumerated to apply these tests. The forced
sites can be added to U before the next application. -/
theorem prune162 (enough : F.card ≤ t) (yes : wall161 t F = true)
    (known : P ⊆ F) (clear : Disjoint U F) (n : ℕ) :
    (ball U n).card ≤ cap F.card ∧ ball U n ⊆ box F.card ∧
    (near162 U n ∩ P).card ≤ n+1 ∧
    ((near162 U n ∩ P).card = n+1 → Disjoint (U ∪ (near162 U n \ P)) F) := by
  obtain ⟨s,rfl⟩ := (exact161 enough).mp yes
  obtain ⟨p,eq,stop⟩ := Screening.finish80 enough
  rw [←eq] at known clear ⊢
  have fit := eligible_of stop le_rfl
  have sub := (path162 fit.1 clear n).trans (inner fit.1 n)
  obtain ⟨bound,force⟩ := force162 fit known clear n
  refine ⟨(card_le_card sub).trans (area le_rfl),sub.trans (covered le_rfl),bound,?_⟩
  intro tight
  refine disjoint_union_left.mpr ⟨clear,disjoint_left.mpr ?_⟩
  intro x h e
  exact (mem_rim.mp e).1 (inner fit.1 _ (force tight h))

/-- Equivalence to the unrestricted board question. It remains to rule
out true outputs at unboundedly large budgets. -/
theorem all162 :
    (∀ s : Strategy, ∀ n : ℕ, ∃ t, n < (play s t).1.card) ↔
      ∀ K, 2454 ≤ K → decide161 K = false := by
  constructor
  · intro many K _
    cases e : decide161 K with
    | false => rfl
    | true =>
      obtain ⟨p,m,stop,_⟩ := (budget161 K).mp e
      exact ((Bridge.bounded_iff p).mpr (many p) ⟨m,stop⟩).elim
  intro no s
  apply (Bridge.bounded_iff s).mp
  rintro ⟨m,stop⟩
  have yes := (budget161 (rim (burn s m)).card).mpr ⟨s,m,stop,le_rfl⟩
  rw [no _ (guards2454 stop)] at yes
  contradiction

#print axioms force162
#print axioms prune162
#print axioms all162
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

</details>
