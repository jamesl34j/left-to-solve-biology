# Before the first slowdown, a side must stop and return

A partial result for [one firefighter on the hexagonal grid](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) by jamesl34j using Codex, GPT-6. **The containment question remains open.** These are necessary conditions on any winning strategy. The proof works in [the one-origin model from gabriellignelli](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). Earlier sources and their contributors are credited in [candidate 23957](https://github.com/jamesl34j/left-to-solve-biology/blob/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md). This argument requires only nine prior modules. It does not rely on the computed 1,319-guard bound or on minimizing the winning strategy.

## What a win would have to do

Measure spread by the six outward heights of the burned set. A direction moves on turn $j$ when its height increases from date $j$ to date $j+1$. Any win must have a first turn $t$ with fewer than four movers.

* Exactly three directions move on that turn. They are consecutive around the hexagon.
* At some earlier turn $k$ exactly four directions move. They consist of one opposite pair and two more sides, called the wings below.
* The first of these four to stop, at $v$, must be a wing. It must start again at a turn $w$ before $t$. This takes at least two turns. The original opposite pair advances on every turn from $k$ through $w$. On the return turn $w$, **at least five** directions advance.
* A later turn with three movers including an opposite pair is called a split. The first split can only occur after a further loss of total height, already measurable at the beginning of the isolated mover's uninterrupted run.

For the formal statements start with `Front.mustRebound97S` and the fields of `Rebound97S`, `Front.detour97` for the width and front-size bounds, `Front.fixedSkew97` for a stationary neighbour, and `Front.firstFall98` for the later split. The build target `Lead98` includes all of them. All hypotheses about the game in these results are explicit.

## Measurements

For direction $i$ write $\bar i$ for its opposite, $\beta_i=1$ for the first three coordinate directions and $0$ for their opposites. The height at a vertex is twice its signed coordinate minus $(2\beta_i-1)$ times the vertex's parity bit. Let $h_i(j)$ and $M_i(j)$ be the respective maxima of height and signed coordinate over the burned set at date $j$. Write
$$
 W_i=h_i+h_{\bar i},\qquad H=\sum_i h_i,\qquad S(j)=H(j)-4j.
$$
Let $F_X(j)$ be the number of new fire sites beyond at least one of the old supporting lines in $X$. A subscript consisting of just one direction denotes its singleton. Count as seen all guards encountered by the spread up to and including turn $j$. Put
$$
 C_X(j)=F_X(j)+\mathrm{seen}(j)-\sum_{i\in X}M_i(j),
 \qquad L(j)=C_{\rm all}(j)-3,\qquad U(j)=j+1-\mathrm{seen}(j).
$$
Credit $C_X$ is nondecreasing for fixed $X$. Both $L$ and $U$ are nonnegative. These are the earlier front and guard inequalities in `SplitProof`. The new estimates use the parity of each newly burned site as well.

### Finding the four directions

As long as at least four sides move on every previous turn, $S(j)\ge1$ at positive dates. Every width $W_i(j)$ is at least $j$. Indeed at a simultaneous pause on that axis, projecting each remaining pair onto the silent axis gives $H(j)\le2j+2W_i(j)$. Otherwise the width increases by at least one. This is `width96`.

The previous split necessity result supplies a first split under containment. At a first split a two-face projection plus a one-face bound gives $H(j)\le4j$ (`beforeFour93`). The two possible alternating triples give $H(j)+2\le4j$ or better (`altPos93`, `altNeg93`). The earlier three-mover minimum therefore leaves just a consecutive triple at the first drop below four (`firstThree93`).

The two endpoints of this triple have the same sign. Call their sign class $P$. Over turns $1$ through $t-2$ the number of turns with exactly one mover in $P$ exceeds the number with three movers in $P$ by at least $1+2L(t)$ (`imbalance93`). This follows by projecting the arc of three fronts at turn $t$, retaining the endpoint rounding loss if a support has just stopped, and telescoping the gains of the three heights in $P$.

Choose the last one-mover turn of this count as $k$. Let $a,e$ be the two quiet directions, $d$ their common neighbour and $\bar d$ the single mover of $P$. Then $d,\bar d,\bar a,\bar e$ move at $k$. Interchanging $a,e$ if necessary, the final triple is either $\{a,\bar e,\bar d\}$ or $\{a,d,e\}$. Write
$$
 Z(j)=2j+\beta_d-h_a(j)-h_e(j)-h_{\bar d}(j).
$$
We have $Z(k)\ge2L(t)$. From $k+1$ through $t-1$ the score $Z$ is nonincreasing and at least $1+2L(t)$. These are the conditions in `Gate94`. They use the final triple as well as the earlier steps.

A caution about `free93`, a sufficient criterion only. Its count bound cannot be assumed for arbitrary prefixes. For example, an auxiliary direct simulation in the coordinate convention of `SplitProof` gives a counterexample with $n=10$ and $(a,b,c)=(3,1,2)$ in that lemma. Place these guards in order starting at turn zero.

    (0,0,1) (-1,1,0) (1,-1,1) (-2,1,0) (2,-2,1) (-3,1,0)
    (-4,0,1) (5,-3,0) (5,-4,0) (5,-5,0) (-5,1,0) (-6,-1,1)

At least four sides move on each of turns 0 through 10. Turn 9 gives one mover of the indicated sign, with no three-mover turn of that sign in the count, and $L(11)=0$. This simulation is an illustration outside the Lean proof. The necessary conditions above use no such count assumption.

### First pause and return

Write $\bar i$ for the opposite direction and call $\bar a,\bar e$ the wings. At the gate date $k$ the four directions $d,\bar d,\bar a,\bar e$ carry the entire front. Until one pauses, their combined mass at date $v$ grows by $2(v-k)+p_v-p_k$, with $p_j=(j+\mathrm{bonus}(a))\bmod 2$. Monotonicity of their credit forces at least $v+2+p_v$ front points, plus the excess initial credit and the unused guard allowance.

If $d$ pauses first, both wings must still move by a two-face projection. Projecting the three survivors at the parity of the new vertices then forces the next score to be nonpositive. If $\bar d$ pauses, summing three one-face bounds loses an extra unit on a wing adjacent to the newly quiet support. Again the required score is impossible. On the last step before $t$, movement of a direction quiet at $t$ supplies the needed score by the endpoint tax. The terminal triple itself cannot accommodate the four uninterrupted directions. Thus a wing pauses first at $k<v<t$ and both $d,\bar d$ still move at $v$ (firstPause95).

Suppose $\bar a$ pauses. Until it returns, the other three must continue. If $d$ stops, projecting the remaining pair contradicts the initial total height. If $\bar e$ stops while $\bar d$ moves, the two opposite faces violate the lower bound $k$ on the width of the $d$ axis. If $\bar d$ stops, the earlier uninterrupted interval has already raised the excess height to at least $v-k$. The surviving face bounds and the original corner bound then disagree, with the equality case ruled out by parity.

Finally, charge the directions quiet at $t$ back to $k$. For the central triple this requires $\bar d$ to lose at least the entire original axis width plus the height excess. For the outer triple, the paused wing can be removed from the charged set even if it first returns at $t$. The remaining projection is too small. The first wing to pause must therefore return strictly before $t$ (wingReturn96).

At the first return $w$, charge the original four directions with the paused wing removed on the intervening dates. The bounds on the other three faces still force $d,\bar d$ to move. If the other wing now stops, both $a$ and $e$ must move. Otherwise at least one of $a,e$ moves, including the special case $w=t-1$ where the endpoint parity at $t$ is needed. Thus at least five move on turn $w$, and $S(t)\ge v-k+1\ge2$ (`returnCost97S` and `mustRebound97S`).

For the wing $\bar i$ which stops at $v$, project the surviving pair other than $d$ and round at the colour of the newly reached vertices. Using the two successive corner inequalities at $k$ and $k+1$ gives $W_i(k)+Z(k)\le2k$ (`widthPin97`). Combining the lower bound from transport with the upper bound on the $d$ face yields
$$
 W_d(k)+2+2L(t)\le W_i(k)\le2k-2L(t),\qquad
 F_d(v)\ge 2+L(t)+L(k)+U(v)+p_v.
$$
See `detour97`. Here $p_v=(v+\beta_a)\bmod2$.

### Counting guards on the side of a run

Take $a,e$ adjacent to $d$, with $\bar a$ opposite $a$. Write $F_d(v)$ for the number of sites newly beyond the old $d$ support on step $v$, and $C_S$ for credit restricted to sides $S$. In applications $k$ is the gate, $v$ a wing pause and $t$ the first triple. The estimates below also apply to other runs.

For each parent, count its assigned forward neighbours. Each gaining side has at least one parent that receives both children. Additional such parents and sites outside the assignment increase credit (`extraStep93O`). A newly encountered guard outside the full assignment remains outside every restriction. Thus $C_S$ minus the accumulated count of these guards is nondecreasing (`rearMono94O`). Their cost can be added to the usual claims from paused directions.

Suppose $d$ misses step $r$ and runs from $r+1$ through $v$. Follow the endpoint nearest $e$ in pairs of steps ending at a site with only one forward child. If the endpoint gains lateral ground, walk toward $e$ keeping its $d$ label fixed. The first two steps of the advance rule out earlier contact with a guard ahead on this row (`unseen94O`). Distinct advancing pairs use different rows. Either the walk lacks time to cross the final support by $t+1$ (`Short97O`), or it must meet a guard.

When $e$ is stationary from $r$ through $t$, these guards lie outside the assignment. With no unassigned restart site, the restart occurs at the $a$ corner. Hence `solo95O` bounds $2F_d(v)$ plus the misses of $a$ during the run by $2+2\,\mathrm{firstGain}(r+1,d)$ plus twice the guard count, subject to the time alternative.

To allow arbitrary restarts, charge each additional birth directly. A pair without lateral progress loses a predicted child. Subtract outside sites from credit before counting extra parents, so the same guard cannot fund both charges. With $S$ excluding $e$, `fixed97O` gives $F_d(v)\le 1+\mathrm{firstGain}(r+1,d)+C_{\rm all}(t)-C_{\rm all}(r)$ or the same time alternative. If $e$ resumes, `solo97O` adds its mass gain from an earlier pause, subject to the stated width condition involving $\bar a$.

### A fixed neighbour forces a wide axis

Assume that $d$ misses turn $r$ then moves continuously from $r+1$ through $k$. Suppose also that $e$ stays still on every turn from $r$ through $t$. The run of $d$ continues through the first wing pause $v$. The credit alternatives just proved are too small for the lower bound on $F_d(v)$. Indeed $a$ misses turn $k$, so the doubled inequality in `solo95O` costs at least one additional unit. An unassigned restart site would give $L(k)\ge1$, which rules out the other credit alternative. Therefore the time exception `Short97O` is necessary (`shortForced97`).

The terminal triple forces a delay of at least $S(t)+2k-W_a(k)+1$ between $k$ and $t$, by excluding $a$ from the charged set at its pause (`gateDelay94`). The time exception bounds the same delay from above. Inserting the front-size bound at $v$ gives a contradiction if $\bar e$ stops there. If $\bar a$ stops there it gives
$$
 W_a(k)-W_e(k)\ge 2(W_d(k)-k)+2+2L(t).
$$
Since $W_d(k)\ge k$ and the three widths sum to $H(k)$, this implies $2W_a(k)\ge3k+3+2L(t)$ (`fixedPrice97` and `fixedSkew97`). This still permits a sufficiently wide axis.

### How early the slowdown has to occur

Use fresh letters for the later first split at date $T$. Its movers are $a,b,\bar a$, where $b,c$ are the neighbours of $a$. Let $n,u$ be the starts of the current uninterrupted runs of $\bar a,a$ respectively. The earlier run ordering gives $n<u\le T$ with the current $b$ run starting before $n$.

Project $\{a,b\}$ onto the $c$ axis and add the one-face bound on $\bar a$. The supports of $c,\bar c,\bar b$ are all stationary. Rounding at the new colour charges the discrepancy at $\bar c$ twice. Combine this with the second inequality of `height_bills`. If $h_{\bar c}(T)$ has parity different from $T$, that direction missed turn $T-1$ and loses a unit in the bound transported from $n$. For matching parity the rounding estimate suffices. The result (`cross98`) is
$$
 H(T)+(u-n)+1+2(L(T)+U(T))\le4T.
$$
From $n$ to $u$ there are at least three movers per step. From $u$ to $T$ the opposite pair forces at least four. Hence $S(n)+1+2(L(T)+U(T))\le0$. In particular the first three-mover turn must precede $n$. Since $S(t)\ge2$, even losing a full unit per turn requires
$$
 t+3+2(L(T)+U(T))\le n.
$$
These are `earlier98` and `firstFall98`. A remaining obstacle is to exclude a sequence of consecutive triples capable of accumulating this deficit while their moving directions change.

## Checking the proof

Save the Python block below as `collect30.py` next to `jamesl34j-30.md`. The first command extracts 76 modules, including 67 new ones, from this note and 4 pinned source notes. It verifies their combined source checksum. The second command also compiles them in order with Lean 4.33.1. Put the matching Mathlib and its dependencies on `LEAN_PATH`. Use fresh output directories.

    python3 -I collect30.py jamesl34j-30.md extracted
    python3 -I collect30.py jamesl34j-30.md checked --build all

The build targets are `Lead98`. To build just one target, replace `all` with its name. The new modules in dependency order are `Cross93`, `Alternate93`, `First93`, `Arc93`, `Sharp93`, `Clock93`, `Imbalance93`, `Fork94`, `Carrier94`, `Prism94`, `Drop94`, `Flank94`, `Spine94`, `Lone94`, `Wins93O`, `Gap93O`, `Rear94O`, `Delay94`, `Gate94`, `Keep95`, `Last95`, `Wing95`, `Axis94O`, `Cross94O`, `Back94O`, `Lateral94O`, `Corner95O`, `Reach95O`, `Short94`, `Solo95O`, `Fund96O`, `Child96O`, `Birth96O`, `Growth96O`, `Pair96O`, `Series96O`, `Solo96O`, `Price95`, `Account97O`, `Shadow97O`, `Growth97O`, `Series97O`, `Datum97O`, `Restart97O`, `Burden96`, `Width96`, `Skew96`, `Pin97`, `Reach97`, `Quiet95`, `Outside95`, `Accrue96`, `Corner96S`, `Guard96S`, `Turn96S`, `Hold96S`, `Trim96S`, `Return96S`, `Circuit97`, `Charge98`, `Cross98`, `Renew97S`, `Rejoin97S`, `Rush97S`, `Swarm97S`, `Rebound97S`, `Lead98`.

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
https://raw.githubusercontent.com/retiredrats/left-to-solve-biology/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md - - - - - - - - - - - Calendar - - - - - - - - - - - - - - - - - - - - - - - - - Ledger - - - - - - - Ordering - - - - - - - - - - - - - - - - - - Spacing Surplus - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/2ef4ab5841e9cdde06040afe44566e0aa84bc23c/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-29.md Joint92 Exact92
local Cross93 Alternate93 First93 Arc93 Sharp93 Clock93 Imbalance93 Fork94 Carrier94 Prism94 Drop94 Flank94 Spine94 Lone94 Wins93O Gap93O Rear94O Delay94 Gate94 Keep95 Last95 Wing95 Axis94O Cross94O Back94O Lateral94O Corner95O Reach95O Short94 Solo95O Fund96O Child96O Birth96O Growth96O Pair96O Series96O Solo96O Price95 Account97O Shadow97O Growth97O Series97O Datum97O Restart97O Burden96 Width96 Skew96 Pin97 Reach97 Quiet95 Outside95 Accrue96 Corner96S Guard96S Turn96S Hold96S Trim96S Return96S Circuit97 Charge98 Cross98 Renew97S Rejoin97S Rush97S Swarm97S Rebound97S Lead98"""
roots = "Lead98".split()
expected = "e034f21397cd7a3415646881133c683fc0bb4df8891d4790c96ba32272b2d5f3"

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

## Cross93.lean

```lean
import Surplus

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

/-- A direct projection of the moving pair, plus the opposite moving side. -/
theorem crossMass93 (h : pattern s t a b c) :
    M s t a + M s t b + 2*M s t (opp a) - M s t (opp c) + 1 ≤
      (t:ℤ) + bonus (opp a) := by
  have sub : front s t univ ⊆ front s t {a,b} ∪ front s t {opp a} := by
    intro v hv
    obtain ⟨x,i,_,p⟩ := mem_filter.mp hv
    rcases h.2.2.2.2 i (active_iff.mpr ⟨v,x,p⟩) with rfl|rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨x,_,mem_insert_self _ _,p⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨x,_,mem_insert_of_mem (mem_singleton_self _),p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨x,_,mem_singleton_self _,p⟩)
  have cover := (card_le_card sub).trans (card_union_le _ _)
  have side : left (opp a) = opp c ∧ right (opp a) = opp b ∨
      left (opp a) = opp b ∧ right (opp a) = opp c := by
    rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  obtain ⟨off1,off2,off3⟩ := pat_quiet h
  have single := fresh_capacity h.2.2.2.1
  have pair := proj_card s t h.1
  rw [stationary off1, stationary off2] at pair
  have x := need_bound s t
  unfold need at x
  rw [side_mass s t h.1] at x
  rcases side with ⟨l,r⟩|⟨l,r⟩ <;>
    rw [l,r,stationary off2,stationary off3] at single <;> omega

/-- At a first split, every unit of separation of the last two restarts,
and twice every subsequent missed step by the intervening side, comes out
of the height budget. -/
theorem cross93 (h : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k) :
    high s t + lastIdle s t a + 2*(H s (lastIdle s t a) (opp c) + t) ≤
    4*(t:ℤ) + 2 + lastIdle s t (opp a) +
      2*(H s t (opp c) + lastIdle s t a) := by
  have low := crossMass93 h
  have av := active_mass h.2.1
  have bv := active_mass h.2.2.1
  have dv := active_mass h.2.2.2.1
  have gv := short_step s t (opp c)
  change 2*M s t (opp c) - bonus (opp c) ≤ H s t (opp c) at gv
  have up := (height_bills h).2
  unfold offsetH at up
  have ha := idle_run s t a
  have hd := idle_run s t (opp a)
  have hg := through_b h prior
  obtain ⟨r,l⟩ := run_order h prior
  have hb := uninterrupted (r.le.trans l.le) (idle_bounds s t a).1
  rw [side_high s t h.1]
  obtain ⟨bb,_,bd,_,bg,sg⟩ := sign_pattern h.1
  rw [bb] at hg bv
  rw [bd] at low dv
  rw [bg] at gv
  rcases sg with j|j <;> rw [j] at low av bv dv gv up hg <;> omega

theorem loss93 (h : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k) :
    high s t + lastIdle s t a ≤ 4*(t:ℤ) + 2 + lastIdle s t (opp a) := by
  have := cross93 h prior
  have r := rate_from s (opp c) (idle_bounds s t a).1
  omega

theorem beforeFour93 (sp : splitAt s t) (prior : ∀ k < t, ¬splitAt s k) :
    high s t ≤ 4*(t:ℤ) := by
  obtain ⟨a,b,c,h⟩ := orient sp
  have z := loss93 h prior
  have mid := (mid_growth h prior).1
  have pos := middle_positive h
  have le := (idle_bounds s t (opp a)).1
  have low := prior_surplus s _ pos (fun i hi => prior i (lt_of_lt_of_le hi le)) c
  unfold extra at mid
  unfold span at low
  omega

#print axioms cross93
#print axioms beforeFour93

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Alternate93.lean

```lean
import GrowthProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

/-- A collection of stationary supports that detects all three first steps
has a strict bound on its mass. -/
theorem silentMass93 (S : Finset D)
    (covers : ∀ p ∈ nbrs origin, ∃ i ∈ S, 0 < height i p)
    (off : ∀ i ∈ S, ¬active s n i) :
    mass s n S + 2 ≤ (n:ℤ) := by
  have start : nbrs origin ⊆ front s 0 S ∪ seen s 0 := by
    intro p e
    rcases spread (origin_burn s 0) e with hit|guard
    · obtain ⟨i,mi,up⟩ := covers p e
      refine mem_union_left _ (mem_filter.mpr ⟨hit,i,mi,?_⟩)
      intro z mz
      rw [show z=origin from mem_singleton.mp mz,(origin_val i).2]
      exact up
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨origin,origin_burn s 0,e⟩,guard⟩)
  have ini : mass s 0 S = 0 := by
    apply sum_eq_zero
    intro i _
    exact (peak_zero _ s).trans (origin_val i).1
  have none : front s n S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨i,m,a⟩ := nonzero v hv
    exact off _ m a
  have cnt := (card_le_card start).trans (card_union_le _ _)
  rw [three] at cnt
  have mon := credit_mono s S (Nat.zero_le n)
  change credit s 0 S ≤ credit s n S at mon
  unfold credit at mon
  rw [ini,none,card_empty] at mon
  have cap := seen_le s n
  omega

theorem coverThree93 (eq : moves s n = {a,b,c}) :
    need s n ≤ ((front s n {a}).card:ℤ) + (front s n {b}).card + (front s n {c}).card := by
  have sub : front s n univ ⊆ (front s n {a} ∪ front s n {b}) ∪ front s n {c} := by
    intro v hv
    obtain ⟨x,i,_,p⟩ := mem_filter.mp hv
    have m : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,active_iff.mpr ⟨v,x,p⟩⟩
    rw [eq,mem_insert,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨x,_,mem_singleton_self _,p⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨x,_,mem_singleton_self _,p⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨x,_,mem_singleton_self _,p⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have j := card_union_le (front s n {a}) (front s n {b})
  have low := need_bound s n
  omega

theorem highMass93 (s : Strategy) (n : ℕ) :
    high s n ≤ 2 * mass s n univ + 3 := by
  unfold high mass
  rw [six,six]
  have h := upper s n
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  have f := h 5
  norm_num at a b c d e f
  omega

theorem altPos93 (eq : moves s n = {0,1,2}) :
    high s n + 2 ≤ 4*(n:ℤ) := by
  have mem (i : D) : active s n i ↔ i ∈ ({0,1,2} : Finset D) := by
    rw [←eq]; simp [moves]
  have off (i : D) (m : i ∈ ({3,4,5} : Finset D)) : ¬active s n i := by
    rw [mem]
    revert m; fin_cases i <;> decide
  have bound := silentMass93 {3,4,5} (s:=s) (n:=n) (by
    intro v h
    simp [origin,nbrs] at h
    rcases h with rfl|rfl|rfl <;> decide) off
  have sizes := coverThree93 eq
  have hm := highMass93 s n
  have h0 := fresh_capacity ((mem 0).mpr (by decide))
  rw [stationary (off _ (by decide)),stationary (off _ (by decide))] at h0
  have h1 := fresh_capacity ((mem 1).mpr (by decide))
  rw [stationary (off _ (by decide)),stationary (off _ (by decide))] at h1
  have h2 := fresh_capacity ((mem 2).mpr (by decide))
  rw [stationary (off _ (by decide)),stationary (off _ (by decide))] at h2
  unfold need mass at sizes
  unfold mass at hm bound
  rw [six] at sizes hm
  simp [sum_insert] at bound
  norm_num [left,right,bonus] at h0 h1 h2
  omega

theorem altNeg93 (eq : moves s n = {3,4,5}) :
    high s n + 5 ≤ 4*(n:ℤ) := by
  have mem (i : D) : active s n i ↔ i ∈ ({3,4,5} : Finset D) := by
    rw [←eq]; simp [moves]
  have off (i : D) (m : i ∈ ({0,1,2} : Finset D)) : ¬active s n i := by
    rw [mem]
    revert m; fin_cases i <;> decide
  have bound := silentMass93 {0,1,2} (s:=s) (n:=n) (by
    intro v h
    simp [origin,nbrs] at h
    rcases h with rfl|rfl|rfl <;> decide) off
  have sizes := coverThree93 eq
  have hm := highMass93 s n
  have h3 := fresh_capacity ((mem 3).mpr (by decide))
  rw [stationary (off _ (by decide)),stationary (off _ (by decide))] at h3
  have h4 := fresh_capacity ((mem 4).mpr (by decide))
  rw [stationary (off _ (by decide)),stationary (off _ (by decide))] at h4
  have h5 := fresh_capacity ((mem 5).mpr (by decide))
  rw [stationary (off _ (by decide)),stationary (off _ (by decide))] at h5
  unfold need mass at sizes
  unfold mass at hm bound
  rw [six] at sizes hm
  simp [sum_insert] at bound
  norm_num [left,right,bonus] at h3 h4 h5
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## First93.lean

```lean
import Cross93
import Alternate93
import Exact92
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

/-- All earlier turns had at least four moving directions. -/
def priorFour93 (s : Strategy) (n : ℕ) : Prop :=
  ∀ k < n, 4 ≤ (moves s k).card

theorem fourHigh93 (h : priorFour93 s n) (pos : 0 < n) :
    4*(n:ℤ)+1 ≤ high s n := by
  induction n,pos using Nat.le_induction with
  | base => exact first_high s
  | succ k _ ih =>
    have x := ih (fun j hj => h j (by omega))
    have y := h k (Nat.lt_succ_self _)
    have z := high_step s k
    omega

theorem shapeThree93 (three : (moves s n).card = 3)
    (v : 4*(n:ℤ)+1 ≤ high s n) (off : ¬splitAt s n) :
    ∃ a b c, sides a b c ∧ moves s n = {a,b,opp c} := by
  have union (a b c : D) (aa : active s n a) (ab : active s n b)
      (ac : active s n c) (size : ({a,b,c} : Finset D).card = 3) :
      moves s n = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le _ (three.le.trans size.ge)
    intro i m
    rw [mem_insert,mem_insert,mem_singleton] at m
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rcases m with rfl|rfl|rfl <;> assumption⟩
  have l : active s n 0 ∨ active s n 3 := axis_present three off 0
  have m : active s n 1 ∨ active s n 4 := axis_present three off 1
  have r : active s n 2 ∨ active s n 5 := axis_present three off 2
  rcases l with l|l <;> rcases m with m|m <;> rcases r with r|r
  · have := altPos93 (union 0 1 2 l m r (by decide))
    omega
  · exact ⟨0,5,4,by unfold sides; decide,(union 0 1 5 l m r (by decide)).trans (by decide)⟩
  · exact ⟨0,4,5,by unfold sides; decide,(union 0 4 2 l m r (by decide)).trans (by decide)⟩
  · exact ⟨4,0,2,by unfold sides; decide,(union 0 4 5 l m r (by decide)).trans (by decide)⟩
  · exact ⟨1,3,5,by unfold sides; decide,(union 3 1 2 l m r (by decide)).trans (by decide)⟩
  · exact ⟨3,1,2,by unfold sides; decide,(union 3 1 5 l m r (by decide)).trans (by decide)⟩
  · exact ⟨3,2,1,by unfold sides; decide,(union 3 4 2 l m r (by decide)).trans (by decide)⟩
  · have := altNeg93 (union 3 4 5 l m r (by decide))
    omega

theorem firstThree93 (h : priorFour93 s n) (few : (moves s n).card < 4) :
    (moves s n).card = 3 ∧ ¬splitAt s n ∧
    ∃ a b c, sides a b c ∧ moves s n = {a,b,opp c} := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro e; subst n; have := initial s; omega)
  have large := fourHigh93 h pos
  have prior : ∀ k < n, ¬splitAt s k := by
    intro k lt sp
    have := h k lt
    have eq := sp.1
    omega
  have cnt := before_split s n prior
  have eq : (moves s n).card = 3 := by omega
  have off : ¬ splitAt s n := by
    intro sp
    have := beforeFour93 sp prior
    omega
  exact ⟨eq,off,shapeThree93 eq large off⟩

theorem beforeSplit93 (sp : splitAt s t) :
    ∃ n < t, priorFour93 s n ∧ ∃ a b c, sides a b c ∧ moves s n = {a,b,opp c} := by
  classical
  have ex : ∃ n, (moves s n).card < 4 := ⟨t,by rw [sp.1]; decide⟩
  have f : priorFour93 s (Nat.find ex) := fun k hk => le_of_not_gt (Nat.find_min ex hk)
  obtain ⟨_,off,r⟩ := firstThree93 f (Nat.find_spec ex)
  have z : Nat.find ex ≤ t := Nat.find_min' ex (by rw [sp.1]; decide)
  exact ⟨_,lt_of_le_of_ne z (fun e => off (e.symm ▸ sp)),f,r⟩

#print axioms firstThree93
#print axioms beforeSplit93

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Arc93.lean

```lean
import Exact92
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n : ℕ} {a b c d : D} {p : V}

private theorem peak93 (m : p ∈ burn s (n+1)) (h : past (burn s n) d p) :
    value d p = M s (n+1) d := by
  obtain ⟨q,hq,e⟩ := peak_witness (value d) s (n+1)
  change value d q = M s (n+1) d at e
  have z := past_max s n m h q hq
  have upper : value d p ≤ M s (n+1) d := peak_lb _ m
  have bp := (side d p).2
  have bq := (side d q).2
  unfold height at z
  rcases (side d p).1 with eq|eq <;> rw [eq] at z <;> omega

private theorem recover93 {x y X Y K l u : ℤ}
    (xl : l ≤ x) (xu : x ≤ X) (yl : -u ≤ y) (yu : y ≤ Y)
    (xy : x+y ≤ K) (edge : x=X ∨ x+y=K ∨ y=Y) :
    let r := if x=X then K-y else x
    l ≤ r ∧ r ≤ K+u ∧ x=min r X ∧ y=min Y (K-r) := by
  dsimp only
  split <;> omega

/-- The parametrization of Joint92 with lower limits imposed at the
actual parity of the new front. The two end limits need only hold on the
front itself, not on the entire ball. -/
theorem arc93 (h : sides a b c) {l u : ℤ}
    (live : (front s n {a,b,opp c}).Nonempty)
    (lo : ∀ p ∈ front s n {a,b,opp c}, value (opp a) p ≤ l)
    (hiLim : ∀ p ∈ front s n {a,b,opp c}, value c p ≤ u) :
    ((front s n {a,b,opp c}).card : ℤ) ≤
      l + u + M s (n+1) b +
      (2*bonus a-1)*(((n:ℤ)+1)%2) + 1 := by
  have geom : ((left b = a ∧ right b = opp c) ∨ (left b = opp c ∧ right b = a)) ∧
      sgn b = -(2*bonus a-1) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  let e := ((n:ℤ)+1)%2
  let K := M s (n+1) b + (2*bonus a-1)*e
  let f := fun p : V => if value a p = M s (n+1) a then K-value (opp c) p else value a p
  have rel (p : V) : value a p + value (opp c) p = value b p - sgn b * bit p := by
    have z := relation b p
    rcases geom.1 with ⟨l₁,r⟩|⟨l₁,r⟩ <;> rw [l₁,r] at z <;> omega
  have hit (p : V) (mp : p ∈ front s n {a,b,opp c}) :
      -l ≤ f p ∧ f p ≤ K+u ∧
      value a p = min (f p) (M s (n+1) a) ∧
      value (opp c) p = min (M s (n+1) (opp c)) (K-f p) ∧ bit p=e := by
    obtain ⟨m,i,hi,t⟩ := mem_filter.mp mp
    have bp : bit p=e := fresh_bit m (fun q => (lt_irrefl _) (t p q))
    have x := lo p mp
    have y := hiLim p mp
    have z : value b p ≤ M s (n+1) b := peak_lb _ m
    have r := rel p
    rw [geom.2,bp,neg_mul] at r
    have v := peak93 m t
    simp only [mem_insert,mem_singleton] at hi
    have ed : value a p = M s (n+1) a ∨ value a p + value (opp c) p = K ∨
        value (opp c) p = M s (n+1) (opp c) := by
      rcases hi with rfl|rfl|rfl <;> unfold K <;> omega
    rw [flip] at x
    have recov := recover93 (x:=value a p) (y:=value (opp c) p)
      (l:= -l) (u:= u)
      (by omega) (peak_lb _ m) (by rw [flip]; omega) (peak_lb _ m)
      (by unfold K; omega) ed
    exact ⟨recov.1,recov.2.1,recov.2.2.1,recov.2.2.2,bp⟩
  have card : (front s n {a,b,opp c}).card ≤
      (Icc (-l) (K+u)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p mp
      exact mem_Icc.mpr ⟨(hit p mp).1,(hit p mp).2.1⟩
    intro p mp q mq eq
    obtain ⟨_,_,xp,yp,bp⟩ := hit p mp
    obtain ⟨_,_,xq,yq,bq⟩ := hit q mq
    rw [eq] at xp yp
    have u := rel p
    have v := rel q
    rw [bp] at u
    rw [bq] at v
    refine by_point b ?_ ?_
    · unfold height
      rw [bp,bq]
      omega
    · rcases geom.1 with ⟨l,_⟩|⟨l,_⟩ <;> rw [l] <;> omega
  rw [Int.card_Icc] at card
  have pos := card_pos.mpr live
  unfold K e at card
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Sharp93.lean

```lean
import First93
import Arc93

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

noncomputable def arcLimit93 (s : Strategy) (n : ℕ) (d : D) : ℤ :=
  (H s n d + (2*bonus d-1)*(((n:ℤ)+1)%2))/2

theorem capPoint93 {S : Finset D} (off : ¬active s n d) (p : V)
    (m : p ∈ front s n S) : value d p ≤ arcLimit93 s n d := by
  obtain ⟨x,i,_,z⟩ := mem_filter.mp m
  have bit := fresh_bit x (fun r => (lt_irrefl _) (z p r))
  have y : height d p ≤ H s (n+1) d := peak_lb _ x
  have sg : sgn d = 2*bonus d - 1 := by fin_cases d <;> decide
  unfold active at off
  unfold height at y
  rw [sg,bit] at y
  unfold arcLimit93
  rcases (show bonus d = 0 ∨ bonus d = 1 by fin_cases d <;> decide) with b|b <;>
    rw [b] at y ⊢ <;> omega

noncomputable def edgeTax93 (s : Strategy) (n : ℕ) (d : D) : ℤ :=
  M s n d - arcLimit93 s n d

theorem tax93 (s : Strategy) (n : ℕ) (d : D) :
    0 ≤ edgeTax93 s n d := by
  have cap := bonus_upper s n d
  unfold edgeTax93 arcLimit93
  rcases (show bonus d = 0 ∨ bonus d = 1 by fin_cases d <;> decide) with b|b <;>
    rw [b] at cap ⊢ <;> omega

theorem taxActive93 (m : active s n d) :
    1 ≤ edgeTax93 s (n+1) d + (((n:ℤ)+1+bonus d)%2) := by
  have h := active_mass m
  have e := next_mass m
  have r := height_change s n d
  unfold active at m
  unfold edgeTax93 arcLimit93
  rcases (show bonus d = 0 ∨ bonus d = 1 by fin_cases d <;> decide) with b|b <;>
    rw [b] at h e ⊢ <;> omega

noncomputable def band93 (s : Strategy) (n : ℕ) (a b c : D) : ℤ :=
  H s n a + H s n (opp c) + H s n (opp b)

theorem fromTriple93 (side : sides a b c)
    (eq : moves s n = {a,b,opp c}) :
    band93 s n a b c + bonus a +
      2*(edgeTax93 s n (opp a) + edgeTax93 s n c + (((n:ℤ)+1-bonus a)%2)) +
      2*(credit s n univ - 3) ≤ 2*(n:ℤ) + 1 := by
  have triple (i : D) : active s n i ↔ i = a ∨ i = b ∨ i = opp c := by
    have e : active s n i ↔ i ∈ moves s n := by simp [moves]
    rw [e,eq,mem_insert,mem_insert,mem_singleton]
  have A := (triple a).mpr (.inl rfl)
  have B := (triple b).mpr (.inr (.inl rfl))
  have G := (triple (opp c)).mpr (.inr (.inr rfl))
  have miss : ¬ (opp a = a ∨ opp a = b ∨ opp a = opp c) ∧
      ¬ (c = a ∨ c = b ∨ c = opp c) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have live : (front s n {a,b,opp c}).Nonempty := by
    obtain ⟨v,m,x⟩ := active_iff.mp A
    exact ⟨v,mem_filter.mpr ⟨m,a,mem_insert_self _ _,x⟩⟩
  have est := arc93 side live (capPoint93 (mt (triple _).mp miss.1))
    (capPoint93 (mt (triple _).mp miss.2))
  have full : front s n {a,b,opp c} = front s n univ :=
    restricted (subset_univ _) (fun i _ ai => by simpa using (triple i).mp ai)
  rw [full] at est
  obtain ⟨_,_,_,e,f,g⟩ := sign_pattern side
  have ha := active_mass A
  have hg := active_mass G
  have he := bonus_upper s n (opp b)
  rw [f] at hg
  rw [e] at he
  have turn := turn92 side B
  have sz := seen_le s n
  unfold band93 credit edgeTax93
  rw [side_mass s n side]
  rcases g with x|x <;> rw [x] at ha hg he turn est ⊢ <;> omega

#print axioms fromTriple93

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Clock93.lean

```lean
import Sharp93

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

theorem bandStep93 (h : sides a b c) (f : 4 ≤ (moves s n).card) :
    band93 s n a b c + 1 ≤ band93 s (n+1) a b c ∧
    band93 s (n+1) a b c ≤ band93 s n a b c + 3 ∧
    (band93 s (n+1) a b c ≤ band93 s n a b c + 2 →
      active s n (opp a) ∨ active s n c) ∧
    (band93 s (n+1) a b c = band93 s n a b c + 1 →
      (moves s n).card = 4 ∧ active s n (opp a) ∧ active s n b ∧ active s n c) := by
  have step := high_step s n
  rw [side_high s (n+1) h,side_high s n h] at step
  have da := height_change s n a
  have db := height_change s n b
  have dc := height_change s n c
  have dd := height_change s n (opp a)
  have de := height_change s n (opp b)
  have dg := height_change s n (opp c)
  unfold band93 active
  omega

theorem bandStart93 (s : Strategy) (h : sides a b c) :
    3 ≤ band93 s 1 a b c + bonus a := by
  have low := first_high s
  rw [side_high s 1 h] at low
  have neg (i : D) (e : bonus i = 0) := minus_one s i (by revert e; fin_cases i <;> decide)
  obtain ⟨_,_,_,e,f,g⟩ := sign_pattern h
  have b₁ := height_rate s 1 b
  have c₁ := height_rate s 1 c
  have d₁ := height_rate s 1 (opp a)
  unfold band93
  rcases g with z|z
  · have a₁ := neg a z
    have e₁ := neg _ (e.trans z)
    have g₁ := neg _ (f.trans z)
    omega
  omega

/-- One entire turn before the first three, an alternating sum of
heights is already short. The estimate charges all accumulated excess
credit twice in height units. -/
theorem beforeTriple93 (h : sides a b c) (eq : moves s (n+1) = {a,b,opp c})
    (many : 4 ≤ (moves s n).card) :
    band93 s n a b c + bonus a + 2*(credit s (n+1) univ - 3) ≤ 2*(n:ℤ) := by
  have main := fromTriple93 h eq
  have x := tax93 s (n+1) (opp a)
  have y := tax93 s (n+1) c
  obtain ⟨rise,_,prev,_⟩ := bandStep93 h many
  rcases le_or_gt (band93 s (n+1) a b c) (band93 s n a b c + 2) with small|large
  · obtain ⟨_,zc,zd,_⟩ := sign_pattern h
    rcases prev small with w|w
    · have e := taxActive93 w
      rw [zd] at e
      omega
    · have e := taxActive93 w
      rw [zc] at e
      omega
  omega

noncomputable def rareCount93 (s : Strategy) (t : ℕ) (a b c : D) (v : ℤ) : ℕ :=
  ((range t).filter (fun k => 1 ≤ k ∧ band93 s (k+1) a b c = band93 s k a b c + v)).card

theorem clock93 (h : sides a b c) (f : priorFour93 s t) (pos : 1 ≤ t) :
    band93 s t a b c + rareCount93 s t a b c 1 + 2 =
      band93 s 1 a b c + 2*(t:ℤ) + rareCount93 s t a b c 3 := by
  induction t,pos using Nat.le_induction with
  | base =>
    have nil (v : ℤ) : rareCount93 s 1 a b c v = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i e
      obtain ⟨l,r,_⟩ := mem_filter.mp e
      have := mem_range.mp l
      omega
    rw [nil,nil]
    simp
  | succ k hk ih =>
    have e := ih (fun j hj => f j (by omega))
    obtain ⟨x,y,_⟩ := bandStep93 h (f k (Nat.lt_succ_self _))
    have plus (v : ℤ) : rareCount93 s (k+1) a b c v = rareCount93 s k a b c v +
        if band93 s (k+1) a b c = band93 s k a b c + v then 1 else 0 := by
      unfold rareCount93
      rw [range_add_one,filter_insert]
      simp only [hk,true_and]
      split
      · rw [card_insert_of_notMem (by simp)]
      simp
    rw [plus,plus]
    split_ifs <;> omega

#print axioms clock93
#print axioms beforeTriple93

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Imbalance93.lean

```lean
import Clock93
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

theorem bank93 (s : Strategy) (n : ℕ) : 3 ≤ credit s n univ :=
  (first_credit s).trans (credit_mono s _ (Nat.zero_le n))

/-- The excess number of steps that have a single mover of the outer
sign, over those with all three movers of that sign, pays twice for the
global excess credit, with a full extra turn to spare. -/
theorem imbalance93 (h : sides a b c) (f : priorFour93 s (n+1))
    (eq : moves s (n+1) = {a,b,opp c}) :
    (rareCount93 s n a b c 3:ℤ) + 1 + 2*(credit s (n+1) univ-3) ≤
    rareCount93 s n a b c 1 := by
  have pos : 1 ≤ n := by
    by_contra! early
    have y := second_moves s
    have small : ({a,b,opp c} : Finset D).card ≤ 3 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
    rw [show n+1 = 1 by omega] at eq
    rw [eq] at y
    omega
  have cost := beforeTriple93 h eq (f n (by omega))
  have cnt := clock93 h (show priorFour93 s n from fun k hk => f k (by omega)) pos
  have start := bandStart93 s h
  omega

theorem onlyOne93 (h : sides a b c) (f : priorFour93 s (n+1))
    (eq : moves s (n+1) = {a,b,opp c}) :
    ∃ k < n, 1 ≤ k ∧ (moves s k).card = 4 ∧
      active s k (opp a) ∧ active s k b ∧ active s k c ∧
      band93 s (k+1) a b c = band93 s k a b c + 1 := by
  have paid := imbalance93 h f eq
  have init := bank93 s (n+1)
  have pos : 0 < rareCount93 s n a b c 1 := by omega
  unfold rareCount93 at pos
  obtain ⟨k,w⟩ := card_pos.mp pos
  obtain ⟨l,y,u⟩ := mem_filter.mp w
  have lk := mem_range.mp l
  obtain ⟨z,a₁,a₂,a₃⟩ := (bandStep93 h (f k (by omega))).2.2.2 u
  exact ⟨k,lk,y,z,a₁,a₂,a₃,u⟩

/-- A sufficient criterion for unbounded growth. Only steps before the
first reduction below four moving sides are tested. -/
theorem free93 (s : Strategy)
    (bound : ∀ (n : ℕ) (a b c : D), sides a b c → priorFour93 s (n+1) →
      (rareCount93 s n a b c 1:ℤ) ≤ rareCount93 s n a b c 3 +
        2*(credit s (n+1) univ-3)) (r : ℕ) :
    ∃ t, r < (play s t).1.card := by
  apply no_split_unbounded s _ r
  intro t sp
  obtain ⟨n,_,f,a,b,c,h,eq⟩ := beforeSplit93 sp
  cases n with
  | zero =>
    have y := initial s
    rw [eq] at y
    have small : ({a,b,opp c} : Finset D).card ≤ 3 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
    omega
  | succ k =>
    have x := imbalance93 h f eq
    have y := bound k a b c h f
    omega

#print axioms imbalance93
#print axioms onlyOne93
#print axioms free93

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fork94.lean

```lean
import Imbalance93

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

variable {e : D}

/-- A single moving direction of one sign and the three of the
other sign. Here d points opposite the single moving direction. -/
structure Fork94 (s : Strategy) (k : ℕ) (d a e : D) : Prop where
  shape : sides d a e
  single : active s k (opp d)
  middle : active s k d
  outerL : active s k (opp a)
  outerR : active s k (opp e)
  leftOff : ¬ active s k a
  rightOff : ¬ active s k e

/-- The number of guard slots yet to be charged when advancing to k+1. -/
noncomputable def spare94 (s : Strategy) (k : ℕ) : ℤ :=
  (k:ℤ)+1-(seen s k).card

theorem sparePos94 (s : Strategy) (k : ℕ) : 0 ≤ spare94 s k := by
  have := seen_le s k
  unfold spare94
  omega

theorem forkMass94 (h : Fork94 s k d a e) :
    M s k d + M s k (opp a) + M s k (opp e) + credit s k univ +
      edgeTax93 s k a + edgeTax93 s k e + spare94 s k ≤
    ((front s k {d}).card:ℤ) + k + 2 + bonus d := by
  have side : sides (opp a) (opp d) e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have pair : opp (opp a) = a := (opp_facts _).2
  have sub : front s k univ ⊆ front s k {d} ∪ front s k {opp a,opp d,opp e} := by
    intro p m
    obtain ⟨z,i,_,t⟩ := mem_filter.mp m
    have aa : i ≠ a := by
      intro q; subst i; exact h.leftOff (active_iff.mpr ⟨p,z,t⟩)
    have ae : i ≠ e := by
      intro q; subst i; exact h.rightOff (active_iff.mpr ⟨p,z,t⟩)
    by_cases test : i = d
    · exact mem_union_left _ (mem_filter.mpr ⟨z,i,mem_singleton.mpr test,t⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨z,i,?_,t⟩)
    revert aa ae test
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  have live : (front s k {opp a,opp d,opp e}).Nonempty := by
    obtain ⟨v,m,p⟩ := active_iff.mp h.outerL
    exact ⟨v,mem_filter.mpr ⟨m,opp a,mem_insert_self _ _,p⟩⟩
  have shape := arc93 side live
    (capPoint93 (show ¬active s k (opp (opp a)) by rw [pair]; exact h.leftOff))
    (capPoint93 h.rightOff)
  rw [pair] at shape
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  have center := turn92 side h.single
  obtain ⟨_,_,_,ad,_⟩ := sign_pattern h.shape
  rw [ad] at shape center
  unfold credit spare94 edgeTax93
  rw [side_mass s k h.shape]
  omega

noncomputable def score94 (s : Strategy) (k : ℕ) (d a e : D) : ℤ :=
  2*(k:ℤ) + bonus d - H s k a - H s k e - H s k (opp d)

noncomputable def net94 (s : Strategy) (k : ℕ) (a e : D) : ℤ :=
  credit s k univ - 3 + edgeTax93 s k a + edgeTax93 s k e + spare94 s k

theorem forkHeight94 (h : Fork94 s k d a e) :
    high s k - 4*(k:ℤ) + score94 s k d a e + 2*net94 s k a e +
      3*(((k:ℤ)+1-bonus d)%2) ≤ 2*((front s k {d}).card:ℤ) + 1 := by
  have cost := forkMass94 h
  have x := active_mass h.middle
  have y := active_mass h.outerL
  have z := active_mass h.outerR
  obtain ⟨_,_,_,i,j,q⟩ := sign_pattern h.shape
  rw [i] at y
  rw [j] at z
  rw [side_high s k h.shape]
  unfold score94 net94
  rcases q with w|w <;> rw [w] at x y z cost ⊢ <;> omega

#print axioms forkMass94
#print axioms forkHeight94

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Carrier94.lean

```lean
import Fork94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

/-- The four directions active at the earlier fork. -/
def carrier94 (a e : D) : Finset D := univ \ {a,e}

/-- Whether the sign of a can gain an ordinary coordinate on this date. -/
def tick94 (t : ℕ) (a : D) : ℤ := ((t:ℤ)+bonus a)%2

theorem massCarrier94 (s : Strategy) (k : ℕ) (side : sides d a e) :
    mass s k (carrier94 a e) =
    M s k d + M s k (opp d) + M s k (opp a) + M s k (opp e) := by
  have ne : a ≠ e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have eq : mass s k (carrier94 a e) + mass s k {a,e} = mass s k univ :=
    sum_sdiff (subset_univ _)
  rw [side_mass s k side] at eq
  have z : mass s k {a,e} = M s k a + M s k e := by unfold mass; rw [sum_pair ne]
  omega

theorem forkFront94 (h : Fork94 s u d a e) :
    front s u (carrier94 a e) = front s u univ := by
  apply restricted (subset_univ _)
  intro i _ m
  exact mem_sdiff.mpr ⟨mem_univ _,by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact h.leftOff m
    · exact h.rightOff m⟩

theorem forkKick94 (h : Fork94 s u d a e) (big : 4*(u:ℤ)+1 ≤ high s u) :
    2*(u:ℤ)+tick94 u a ≤ mass s u univ := by
  have act := active_mass h.middle
  have opp := active_mass h.single
  have hl := active_mass h.outerL
  have hr := active_mass h.outerR
  have x := bonus_upper s u a
  have y := bonus_upper s u e
  rw [side_high s u h.shape] at big
  rw [side_mass s u h.shape]
  obtain ⟨za,ze,zd,zl,zr,alt⟩ := sign_pattern h.shape
  rw [za] at x
  rw [ze] at y
  rw [zd] at opp
  rw [zl] at hl
  rw [zr] at hr
  unfold tick94
  rw [za]
  rcases alt with b0|b0 <;> rw [b0] at x y act opp hl hr ⊢ <;> omega

/-- A continuous run of all four initial movers up to, but excluding, v. -/
def held94 (s : Strategy) (u v : ℕ) (d a e : D) : Prop :=
  ∀ k, u ≤ k → k < v →
    active s k d ∧ active s k (opp d) ∧ active s k (opp a) ∧ active s k (opp e)

set_option maxHeartbeats 1500000 in
theorem massAdvance94 (side : sides d a e)
    (uv : u ≤ v) (run : held94 s u v d a e) :
    mass s v (carrier94 a e) + 2*(u:ℤ) + tick94 u a =
      mass s u (carrier94 a e) + 2*(v:ℤ) + tick94 v a := by
  induction v,uv using Nat.le_induction with
  | base => rfl
  | succ k uk ih =>
    have old := ih (fun j l g => run j l (by omega))
    obtain ⟨a₁,a₂,a₃,a₄⟩ := run k uk (Nat.lt_succ_self _)
    have p₁ := next_mass a₁
    have p₂ := next_mass a₂
    have p₃ := next_mass a₃
    have p₄ := next_mass a₄
    have c₁ := active_mass a₁
    have c₂ := active_mass a₂
    have c₃ := active_mass a₃
    have c₄ := active_mass a₄
    obtain ⟨za,_,zd,zl,zr,alt⟩ := sign_pattern side
    rw [zd] at p₂ c₂
    rw [zl] at p₃ c₃
    rw [zr] at p₄ c₄
    rw [massCarrier94 s k side] at old
    rw [massCarrier94 s (k+1) side]
    unfold tick94 at old ⊢
    rw [za] at old ⊢
    rcases alt with b0|b0 <;> rw [b0] at old p₁ p₂ p₃ p₄ c₁ c₂ c₃ c₄ ⊢ <;> omega

theorem forwardLoad94 (h : Fork94 s u d a e) (big : 4*(u:ℤ)+1 ≤ high s u)
    (uv : u ≤ v) (run : held94 s u v d a e) :
    v + 2 + tick94 v a + (credit s u univ-3) + spare94 s v ≤
    ((front s v (carrier94 a e)).card:ℤ) := by
  have old := credit_mono s (carrier94 a e) uv
  have rise := massAdvance94 h.shape uv run
  have start := forkKick94 h big
  change credit s u (carrier94 a e) ≤ credit s v (carrier94 a e) at old
  unfold credit at old ⊢
  rw [forkFront94 h] at old
  unfold spare94
  omega

#print axioms forwardLoad94
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Prism94.lean

```lean
import Carrier94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n : ℕ} {a b c d : D} {p : V}

private theorem peak94S (m : p ∈ burn s (n+1)) (h : past (burn s n) d p) :
    value d p = M s (n+1) d := by
  obtain ⟨q,hq,e⟩ := peak_witness (value d) s (n+1)
  change value d q = M s (n+1) d at e
  have z := past_max s n m h q hq
  have upper : value d p ≤ M s (n+1) d := peak_lb _ m
  have bp := (side d p).2
  have bq := (side d q).2
  unfold height at z
  rcases (side d p).1 with eq|eq <;> rw [eq] at z <;> omega

private theorem recover94S {x y X Y K l u : ℤ}
    (xl : l ≤ x) (xu : x ≤ X) (yl : -u ≤ y) (yu : y ≤ Y)
    (xy : x+y ≤ K) (edge : x=X ∨ x+y=K ∨ y=Y) :
    let r := if x=X then K-y else x
    l ≤ r ∧ r ≤ K+u ∧ x=min r X ∧ y=min Y (K-r) := by
  dsimp only
  split <;> omega

/-- The parametrization of Joint92 with lower limits imposed at the
actual parity of the new front, as in Arc93. Here the middle coordinate
also uses the same parity, so all three limits hold on this front. -/
theorem prism94 (h : sides a b c) {l u j : ℤ}
    (live : (front s n {a,b,opp c}).Nonempty)
    (lo : ∀ p ∈ front s n {a,b,opp c}, value (opp a) p ≤ l)
    (hiLim : ∀ p ∈ front s n {a,b,opp c}, value c p ≤ u)
    (mid : ∀ p ∈ front s n {a,b,opp c}, value b p ≤ j)
    (up : j ≤ M s (n+1) b) :
    ((front s n {a,b,opp c}).card : ℤ) ≤
      l + u + j +
      (2*bonus a-1)*(((n:ℤ)+1)%2) + 1 := by
  have geom : ((left b = a ∧ right b = opp c) ∨ (left b = opp c ∧ right b = a)) ∧
      sgn b = -(2*bonus a-1) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  let e := ((n:ℤ)+1)%2
  let K := j + (2*bonus a-1)*e
  let f := fun p : V => if value a p = M s (n+1) a then K-value (opp c) p else value a p
  have rel (p : V) : value a p + value (opp c) p = value b p - sgn b * bit p := by
    have z := relation b p
    rcases geom.1 with ⟨l₁,r⟩|⟨l₁,r⟩ <;> rw [l₁,r] at z <;> omega
  have hit (p : V) (mp : p ∈ front s n {a,b,opp c}) :
      -l ≤ f p ∧ f p ≤ K+u ∧
      value a p = min (f p) (M s (n+1) a) ∧
      value (opp c) p = min (M s (n+1) (opp c)) (K-f p) ∧ bit p=e := by
    obtain ⟨m,i,hi,t⟩ := mem_filter.mp mp
    have bp : bit p=e := fresh_bit m (fun q => (lt_irrefl _) (t p q))
    have x := lo p mp
    have y := hiLim p mp
    have z := mid p mp
    have r := rel p
    rw [geom.2,bp,neg_mul] at r
    have v := peak94S m t
    simp only [mem_insert,mem_singleton] at hi
    have ed : value a p = M s (n+1) a ∨ value a p + value (opp c) p = K ∨
        value (opp c) p = M s (n+1) (opp c) := by
      rcases hi with rfl|rfl|rfl <;> unfold K <;> omega
    rw [flip] at x
    have recov := recover94S (x:=value a p) (y:=value (opp c) p)
      (l:= -l) (u:= u)
      (by omega) (peak_lb _ m) (by rw [flip]; omega) (peak_lb _ m)
      (by unfold K; omega) ed
    exact ⟨recov.1,recov.2.1,recov.2.2.1,recov.2.2.2,bp⟩
  have card : (front s n {a,b,opp c}).card ≤
      (Icc (-l) (K+u)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p mp
      exact mem_Icc.mpr ⟨(hit p mp).1,(hit p mp).2.1⟩
    intro p mp q mq eq
    obtain ⟨_,_,xp,yp,bp⟩ := hit p mp
    obtain ⟨_,_,xq,yq,bq⟩ := hit q mq
    rw [eq] at xp yp
    have u := rel p
    have v := rel q
    rw [bp] at u
    rw [bq] at v
    refine by_point b ?_ ?_
    · unfold height
      rw [bp,bq]
      omega
    · rcases geom.1 with ⟨l,_⟩|⟨l,_⟩ <;> rw [l] <;> omega
  rw [Int.card_Icc] at card
  have pos := card_pos.mpr live
  unfold K e at card
  omega

noncomputable def adjusted94 (s : Strategy) (n : ℕ) (d : D) : ℤ :=
  (H s (n+1) d + (2*bonus d-1)*(((n:ℤ)+1)%2))/2

theorem cover94 {S : Finset D} (d : D) (p : V)
    (m : p ∈ front s n S) : value d p ≤ adjusted94 s n d := by
  obtain ⟨x,i,_,z⟩ := mem_filter.mp m
  have fr := fresh_bit x (fun r => (lt_irrefl _) (z p r))
  have y : height d p ≤ H s (n+1) d := peak_lb _ x
  have sg : sgn d = 2*bonus d - 1 := by fin_cases d <;> decide
  unfold height at y
  rw [sg,fr] at y
  unfold adjusted94
  rcases (show bonus d = 0 ∨ bonus d = 1 by fin_cases d <;> decide) with b|b <;>
    rw [b] at y ⊢ <;> omega

theorem limit94 (s : Strategy) (n : ℕ) (d : D) : adjusted94 s n d ≤ M s (n+1) d := by
  have cap := bonus_upper s (n+1) d
  unfold adjusted94
  rcases (show bonus d = 0 ∨ bonus d = 1 by fin_cases d <;> decide) with b|b <;>
    rw [b] at cap ⊢ <;> omega

theorem heightPrism94 (h : sides a b c)
    (live : (front s n {a,b,opp c}).Nonempty) :
    2*((front s n {a,b,opp c}).card:ℤ) ≤
      H s (n+1) (opp a) + H s (n+1) c + H s (n+1) b +
      (2*bonus b-1)*(((n:ℤ)+1)%2) + 2 := by
  have p := prism94 h live (cover94 (opp a)) (cover94 c) (cover94 b) (limit94 s n b)
  obtain ⟨e₁,e₂,e₃,_,_,alt⟩ := sign_pattern h
  unfold adjusted94 at p
  rw [e₁,e₂,e₃] at p
  rw [e₁]
  rcases alt with q|q <;> rw [q] at p ⊢ <;> omega

#print axioms heightPrism94
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Drop94.lean

```lean
import Prism94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem remain94 (side : sides d a e) (off : ¬active s v d) :
    front s v {opp a,opp d,opp e} = front s v (carrier94 a e) := by
  have pos : ({opp a,opp d,opp e} : Finset D) ⊆ carrier94 a e ∧
      ∀ x ∈ carrier94 a e, x=d ∨ x ∈ ({opp a,opp d,opp e} : Finset D) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  apply restricted pos.1
  intro i m q
  exact (pos.2 i m).resolve_left (by intro h; subst i; exact off q)

theorem smallPair94 (side : sides d a e) (off : ¬active s v (opp a)) :
    ((front s v {opp a,opp d,opp e}).card:ℤ) ≤ v + 1 + tick94 v a := by
  have p : sides (opp e) (opp d) a := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have eq : front s v {opp e,opp d} = front s v {opp a,opp d,opp e} := by
    apply restricted (by intro i; simp; tauto)
    intro i m act
    simp only [mem_insert,mem_singleton] at m ⊢
    refine Or.symm (m.resolve_left ?_)
    rintro rfl
    exact off act
  have pair := proj_card s v p
  rw [stationary off,eq] at pair
  have x : 2*M s v (opp a) - bonus (opp a) ≤ H s v (opp a) := short_step _ _ _
  have y : 2*M s (v+1) a - bonus a ≤ H s (v+1) a := short_step _ _ _
  have x₀ := height_rate s v (opp a)
  have y₀ := height_rate s (v+1) a
  obtain ⟨ba,_,_,boa,_,alt⟩ := sign_pattern side
  unfold tick94
  omega

/-- At the first miss of one of the four old directions, a miss of d
requires both other directions of its sign to be still advancing. -/
theorem bothOuter94 (h : Fork94 s u d a e) (big : 4*(u:ℤ)+1 ≤ high s u)
    (uv : u ≤ v) (run : held94 s u v d a e) (off : ¬active s v d) :
    active s v (opp a) ∧ active s v (opp e) := by
  have low := forwardLoad94 h big uv run
  rw [←remain94 h.shape off] at low
  have credit := bank93 s u
  have rem := sparePos94 s v
  constructor
  · by_contra bad
    have cut := smallPair94 h.shape bad
    omega
  by_contra bad
  have flip : sides d e a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold sides <;> simp
  have cut := smallPair94 flip bad
  have eq : ({opp e,opp d,opp a} : Finset D) = {opp a,opp d,opp e} := by
    ext; simp; tauto
  rw [eq] at cut
  obtain ⟨ba,be,_⟩ := sign_pattern h.shape
  unfold tick94 at cut low
  omega

theorem stopped94 (h : Fork94 s u d a e) (big : 4*(u:ℤ)+1 ≤ high s u)
    (uv : u ≤ v) (run : held94 s u v d a e) (off : ¬active s v d) :
    score94 s (v+1) d a e + tick94 v a +
      2*(credit s u univ - 3 + spare94 s v) ≤ 0 := by
  have low := forwardLoad94 h big uv run
  rw [←remain94 h.shape off] at low
  have live : (front s v {opp a,opp d,opp e}).Nonempty := by
    obtain ⟨p,m,g⟩ := active_iff.mp (bothOuter94 h big uv run off).1
    exact ⟨p,mem_filter.mpr ⟨m,opp a,mem_insert_self _ _,g⟩⟩
  have side : sides (opp a) (opp d) e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := heightPrism94 side live
  rw [(opp_facts a).2] at cap
  obtain ⟨ba,_,bd,_,_,alt⟩ := sign_pattern h.shape
  unfold score94 tick94
  unfold tick94 at low
  rw [bd] at cap
  rcases alt with w|w <;> rw [w] at cap <;> omega

#print axioms bothOuter94
#print axioms stopped94
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Flank94.lean

```lean
import Drop94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

/-- The single-face projection in GrowthProof with limits adjusted to
the common colour of all new vertices. -/
theorem sharpFace94 (act : active s n d) :
    ((front s n {d}).card : ℤ) + M s n d ≤ adjusted94 s n (left d) + adjusted94 s n (right d) + bonus d := by
  let u := M s n d + 1 - bonus d - adjusted94 s n (right d)
  let v := adjusted94 s n (left d)
  have sub (p : V) (mp : p ∈ front s n {d}) : value (left d) p ∈ Icc u v := by
    have h := lower_sum mp
    have l : value (left d) p ≤ adjusted94 s n (left d) := cover94 _ _ mp
    have r : value (right d) p ≤ adjusted94 s n (right d) := cover94 _ _ mp
    apply mem_Icc.mpr
    unfold u v
    omega
  have card : (front s n {d}).card ≤ (Icc u v).card := by
    refine card_le_card_of_injOn (value (left d)) sub ?_
    intro p mp q mq e
    obtain ⟨a,b⟩ := past_active p mp
    obtain ⟨c,g⟩ := past_active q mq
    exact by_point d (le_antisymm (past_max _ _ c g _ a) (past_max _ _ a b _ c)) e
  obtain ⟨p,hp,k⟩ := active_iff.mp act
  have b := mem_Icc.mp (sub p (mem_filter.mpr ⟨hp,d,mem_singleton.mpr rfl,k⟩))
  rw [Int.card_Icc] at card
  unfold u v at *
  omega


theorem edgeWidth94 (h : sides d a e) (act : active s n d) :
    2*((front s n {d}).card:ℤ) + H s n d ≤
    H s (n+1) a + H s (n+1) e + 1 - (2*bonus d-1)*(((n:ℤ)+1)%2) ∧
    (¬active s n e → H s n e % 2 = (n:ℤ)%2 →
      2*((front s n {d}).card:ℤ) + H s n d + 1 ≤
      H s (n+1) a + H s (n+1) e + 1 - (2*bonus d-1)*(((n:ℤ)+1)%2)) := by
  have cap : ((front s n {d}).card:ℤ) + M s n d ≤
      adjusted94 s n a + adjusted94 s n e + bonus d := by
    have p := sharpFace94 act
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have q := active_mass act
  have rate : H s n e ≤ H s (n+1) e := height_mono s e (Nat.le_succ n)
  obtain ⟨ba,be,_,_,_,alt⟩ := sign_pattern h
  unfold adjusted94 at cap
  rw [ba,be] at cap
  unfold active
  rcases alt with z|z <;> rw [z] at cap q ⊢ <;> omega

theorem faceWidth94 (s : Strategy) (n : ℕ) (h : sides d a e) :
    2*((front s n {d}).card:ℤ) + H s n d ≤
    H s (n+1) a + H s (n+1) e + 1 - (2*bonus d-1)*(((n:ℤ)+1)%2) := by
  by_cases act : active s n d
  · exact (edgeWidth94 h act).1
  have empty : front s n {d} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨m,z⟩ := past_active p hp
    exact act (active_iff.mpr ⟨p,m,z⟩)
  have side : sides (opp a) (opp d) e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have high := corner s (n+1) side
  rw [(opp_facts d).2,(opp_facts a).2] at high
  have rate : H s n d ≤ H s (n+1) d := height_mono s d (Nat.le_succ n)
  obtain ⟨_,be,_,_,_,alt⟩ := sign_pattern h
  rw [empty,card_empty]
  rcases alt with z|z <;> rw [z] <;> omega

theorem oppositeSigns94 (h : Fork94 s u d a e) (uv : u < v)
    (run : held94 s u v d a e) : H s v (opp d) % 2 = (v:ℤ)%2 := by
  have p := move_parity h.single
  have q := height_run (s:=s) (d:=opp d) uv.le (fun k l g => (run _ l g).2.1)
  omega

#print axioms faceWidth94
#print axioms edgeWidth94
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Spine94.lean

```lean
import Flank94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem thinCarrier94 (side : sides d a e) (off : ¬active s v (opp d)) :
    ((front s v (carrier94 a e)).card:ℤ) ≤
    (front s v {d}).card + (front s v {opp a}).card + (front s v {opp e}).card := by
  have pos : ∀ x ∈ carrier94 a e, x=opp d ∨ x=d ∨ x=opp a ∨ x=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sub : front s v (carrier94 a e) ⊆
      (front s v {d} ∪ front s v {opp a}) ∪ front s v {opp e} := by
    intro p hp
    obtain ⟨m,i,y,b⟩ := mem_filter.mp hp
    rcases pos _ y with rfl|rfl|rfl|rfl
    · exact False.elim (off (active_iff.mpr ⟨p,m,b⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,_,mem_singleton_self _,b⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,_,mem_singleton_self _,b⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨m,_,mem_singleton_self _,b⟩)
  have first := (card_le_card sub).trans (card_union_le _ _)
  have last := card_union_le (front s v {d}) (front s v {opp a})
  omega

theorem oneEdge94 (shape : sides d a e) (four : 4 ≤ (moves s v).card)
    (off : ¬active s v (opp d)) :
    active s v (opp a) ∨ active s v (opp e) := by
  by_contra! bad
  have all : ∀ i : D, i = d ∨ i = a ∨ i = e ∨ i = opp d ∨ i = opp a ∨ i = opp e := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sub : moves s v ⊆ {d,a,e} := by
    intro i hi
    have act := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton]
    rcases all i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact False.elim (off act)
    · exact False.elim (bad.1 act)
    exact False.elim (bad.2 act)
  have x := card_le_card sub
  have y : ({d,a,e} : Finset D).card ≤ 3 := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  omega

set_option maxHeartbeats 2100000 in
theorem spine94 (h : Fork94 s u d a e)
    (big : 4*(u:ℤ)+1 ≤ high s u) (uv : u < v) (run : held94 s u v d a e)
    (now : 4*(v:ℤ)+1 ≤ high s v) (four : 4 ≤ (moves s v).card)
    (old : 1 ≤ score94 s v d a e) (next : 1 ≤ score94 s (v+1) d a e) :
    active s v (opp d) := by
  by_contra off
  have low := forwardLoad94 h big uv.le run
  have prev := bank93 s u
  have unused := sparePos94 s v
  have cut := thinCarrier94 h.shape off
  have angle₁ : sides (opp a) e (opp d) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have angle₂ : sides (opp e) a (opp d) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have a0 := faceWidth94 s v h.shape
  have a1 := faceWidth94 s v angle₁
  have a2 := faceWidth94 s v angle₂
  have par := oppositeSigns94 h uv run
  rw [side_high s v h.shape] at now
  obtain ⟨ba,_,_,b1,b2,alt⟩ := sign_pattern h.shape
  rw [b1] at a1
  rw [b2] at a2
  unfold tick94 at low
  unfold score94 at old next
  rcases oneEdge94 h.shape four off with o1|o2
  · have tax := (edgeWidth94 angle₁ o1).2 off par
    rw [b1] at tax
    rcases alt with z|z <;> rw [z] at a0 a1 a2 tax <;> omega
  have tax := (edgeWidth94 angle₂ o2).2 off par
  rw [b2] at tax
  rcases alt with z|z <;> rw [z] at a0 a1 a2 tax <;> omega

#print axioms spine94
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lone94.lean

```lean
import Fork94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

variable {e : D}

/-- A last step gaining only one height unit in the designated class. -/
theorem deficit94 (h : sides a b c) (f : priorFour93 s (n+1))
    (eq : moves s (n+1) = {a,b,opp c}) :
    ∃ k, 1 ≤ k ∧ k < n ∧ band93 s (k+1) a b c = band93 s k a b c + 1 ∧
      (∀ j, k < j → j < n → band93 s j a b c + 2 ≤ band93 s (j+1) a b c) ∧
      band93 s k a b c + bonus a + 2*(credit s (n+1) univ - 3) ≤ 2*(k:ℤ)+1 := by
  let S := (range n).filter (fun j => band93 s (j+1) a b c = band93 s j a b c + 1)
  obtain ⟨r,lt,pos,_,_,_,_,one⟩ := onlyOne93 h f eq
  have y : r ∈ S := mem_filter.mpr ⟨mem_range.mpr lt,one⟩
  let k := S.max' ⟨r,y⟩
  have rk : r ≤ k := le_max' _ _ y
  obtain ⟨small,run⟩ := mem_filter.mp (show k ∈ S from max'_mem _ _)
  have s₁ := mem_range.mp small
  have tail (j : ℕ) (l : k < j) (u : j < n) :
      band93 s j a b c + 2 ≤ band93 s (j+1) a b c := by
    have few := (bandStep93 h (f j (by omega))).1
    by_contra! small
    have m : j ∈ S := mem_filter.mpr ⟨mem_range.mpr u,by omega⟩
    exact (not_le_of_gt l) (le_max' _ _ m)
  have pay (j : ℕ) (le : k+1 ≤ j) (u : j ≤ n) :
      band93 s k a b c + 2*(j:ℤ) ≤ band93 s j a b c + 2*(k:ℤ) + 1 := by
    induction j,le using Nat.le_induction with
    | base => omega
    | succ i li ih =>
      have := ih (by omega)
      have z := tail i li (by omega)
      omega
  have fin := beforeTriple93 h eq (f n (by omega))
  have z := pay n s₁ le_rfl
  exact ⟨k,pos.trans rk,s₁,run,tail,by omega⟩

/-- The three orientations of the last step. In the first two the
isolated side is quiet at the triple. In the third it becomes the middle. -/
theorem classify94 (h : sides a b c) (cnt : 4 ≤ (moves s k).card)
    (one : band93 s (k+1) a b c = band93 s k a b c + 1) :
    Fork94 s k (opp a) (opp c) (opp b) ∨
    Fork94 s k c a (opp b) ∨ Fork94 s k b a (opp c) := by
  obtain ⟨_,ad,ab,ac⟩ := (bandStep93 h cnt).2.2.2 one
  have x := height_mono s a (show k ≤ k+1 by omega)
  have y := height_mono s (opp b) (show k ≤ k+1 by omega)
  have z := height_mono s (opp c) (show k ≤ k+1 by omega)
  unfold band93 at one
  have ha := (opp_facts a).2
  have hb := (opp_facts b).2
  have hc := (opp_facts c).2
  by_cases aa : active s k a
  · left
    have edge : sides (opp a) (opp c) (opp b) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
    refine ⟨edge,by rw [ha]; exact aa,ad,?_,?_,?_,?_⟩
    · rw [hc]; exact ac
    · rw [hb]; exact ab
    · unfold active at aa ⊢; omega
    · unfold active at aa ⊢; omega
  by_cases ag : active s k (opp c)
  · right; left
    have edge : sides c a (opp b) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
    refine ⟨edge,ag,ac,ad,?_,aa,?_⟩
    · rw [hb]; exact ab
    unfold active at ag ⊢; omega
  right; right
  have edge : sides b a (opp c) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  refine ⟨edge,?_,ab,ad,?_,aa,ag⟩
  · unfold active at aa ag ⊢; omega
  rw [hc]; exact ac

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Wins93O.lean

```lean
import GrowthProof
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
local instance branchDec93O (p : V) (d : D) : Decidable (branches p d) := by
  unfold branches
  infer_instance
variable {s : Strategy} {n : ℕ} {d : D} {p : V} {S : Finset D}

/-- Count every parent on a gaining side that receives all its forward
children. A direction can have several such parents when its front splits. -/
def wins93O (s : Strategy) (n : ℕ) (S : Finset D) (d : D) :=
  (front s n S).filter fun p =>
    branches p d ∧ 0 < value d p ∧
    forward p d ⊆ award S (burn s n) (burn s (n+1)) p

def awarded93O (s : Strategy) (n : ℕ) (S : Finset D) :=
  (front s n S).biUnion (award S (burn s n) (burn s (n+1)))

/-- Sites on the next front or newly encountered guards without a parent
in the forward assignment from this set of sides. -/
def outside93O (s : Strategy) (n : ℕ) (S : Finset D) :=
  (front s (n+1) S ∪ (seen s (n+1) \ seen s n)) \ awarded93O s n S

def extra93O (s : Strategy) (n : ℕ) (S : Finset D) :=
  (outside93O s n S).card + ∑ d ∈ plus s n S, ((wins93O s n S d).card - 1)

theorem winsPos93O (m : d ∈ plus s n S) : 1 ≤ (wins93O s n S d).card := by
  obtain ⟨p,x,y⟩ := winning m
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨x,y⟩⟩

theorem awardCount93O (s : Strategy) (n : ℕ) (S : Finset D) :
    (front s n S).card + ∑ d ∈ plus s n S, (wins93O s n S d).card ≤
      (awarded93O s n S).card := by
  classical
  have dis : (↑(front s n S) : Set V).PairwiseDisjoint (award S (burn s n) (burn s (n+1))) := by
    intro p hp q hq ne
    refine disjoint_left.mpr fun y m k => ne ?_
    obtain ⟨a,b,_⟩ := mem_filter.mp m
    obtain ⟨c,g,_⟩ := mem_filter.mp k
    exact tie (reverse_nbr a) (reverse_nbr c)
      (le_antisymm (b q (mem_filter.mp hq).1 c) (g p (mem_filter.mp hp).1 a))
  have count : ∑ d ∈ plus s n S, (wins93O s n S d).card =
      ∑ p ∈ front s n S, ((plus s n S).filter fun d =>
        branches p d ∧ 0 < value d p ∧
        forward p d ⊆ award S (burn s n) (burn s (n+1)) p).card := by
    simp only [wins93O,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  unfold awarded93O
  rw [card_biUnion dis,count,card_eq_sum_ones (front s n S),← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  exact count_at hp _ fun i hi => (mem_filter.mp hi).2

theorem awardSub93O (s : Strategy) (n : ℕ) (S : Finset D) :
    awarded93O s n S ⊆ front s (n+1) S ∪ (seen s (n+1) \ seen s n) := by
  intro y hy
  obtain ⟨p,mp,won⟩ := mem_biUnion.mp hy
  obtain ⟨e,_,d,md,live,top⟩ := mem_filter.mp won
  have mb := (mem_filter.mp mp).1
  rcases spread mb e with hit|guard
  · exact mem_union_left _ (mem_filter.mpr ⟨hit,d,md,top⟩)
  refine mem_union_right _ (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,mb,e⟩,guard⟩,?_⟩)
  intro old
  obtain ⟨v,mv,f⟩ := mem_biUnion.mp (mem_inter.mp old).1
  have a := live v mv
  have b := (local_step d f).1
  have c := top p mb
  omega

theorem extraStep93O (s : Strategy) (n : ℕ) (S : Finset D) :
    credit s n S + (extra93O s n S : ℤ) ≤ credit s (n+1) S := by
  have w : ∑ d ∈ plus s n S, ((wins93O s n S d).card - 1) + (plus s n S).card =
      ∑ d ∈ plus s n S, (wins93O s n S d).card := by
    rw [card_eq_sum_ones (plus s n S),← sum_add_distrib]
    exact sum_congr rfl fun _ h => Nat.sub_add_cancel (winsPos93O h)
  have a := awardCount93O s n S
  have b := card_sdiff_add_card_eq_card (awardSub93O s n S)
  have c := card_sdiff_add_card_eq_card (show seen s n ⊆ seen s (n+1) from seen_mono s (Nat.le_succ n))
  have u := card_union_le (front s (n+1) S) (seen s (n+1) \ seen s n)
  unfold credit extra93O outside93O
  rw [plus_mass]
  omega

def totalExtra93O (s : Strategy) (n : ℕ) (S : Finset D) :=
  ∑ k ∈ range n, extra93O s k S

theorem creditTotal93O (s : Strategy) (n : ℕ) (S : Finset D) :
    credit s 0 S + (totalExtra93O s n S : ℤ) ≤ credit s n S := by
  induction n with
  | zero => simp [totalExtra93O]
  | succ n ih =>
    have step := extraStep93O s n S
    unfold totalExtra93O at ih ⊢
    rw [sum_range_succ]
    omega

theorem needTotal93O (s : Strategy) (n : ℕ) :
    need s n + (totalExtra93O s n univ : ℤ) ≤ ((front s n univ).card : ℤ) := by
  have start := first_credit s
  have cost := creditTotal93O s n univ
  have bound := seen_le s n
  unfold credit at start cost
  unfold need
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gap93O.lean

```lean
import Wins93O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {n k : ℕ} {d i : D} {p q y : V} {S : Finset D} {r : ℤ}

/-- A missing integer between two values on a single advancing side. -/
def Hole93O (s : Strategy) (n : ℕ) (d i : D) (r : ℤ) :=
  (∃ p ∈ front s n {d}, value i p < r) ∧
  (∃ p ∈ front s n {d}, r < value i p) ∧
  ∀ p ∈ front s n {d}, value i p ≠ r

theorem sibling93O (i : D) (pqn : y ∈ nbrs p) (qqn : y ∈ nbrs q) :
    value i q ≤ value i p + 1 := by
  have x := reverse_nbr pqn
  have z := reverse_nbr qqn
  clear pqn qqn
  rcases y with ⟨u,v,b⟩
  fin_cases b <;> simp [nbrs] at x z <;> rcases x with rfl|rfl|rfl <;>
    rcases z with rfl|rfl|rfl <;> fin_cases i <;>
    simp [value,X,Y,Z,bit] <;> omega

/-- A nonempty part of the gaining side closed under sharing a forward
child has at least one parent counted in wins93O. -/
theorem localWin93O (h : d ∈ plus s n S) (P : V → Prop)
    (ex : ∃ p ∈ front s n {d}, P p)
    (closed : ∀ p ∈ front s n {d}, P p → ∀ q ∈ front s n {d},
      ∀ y ∈ nbrs p, y ∈ nbrs q → P q) :
    ∃ p ∈ wins93O s n S d, P p := by
  classical
  obtain ⟨x,xm,xp⟩ := ex
  obtain ⟨p,mp,lo⟩ := exists_min_image ((front s n {d}).filter P) rank
    ⟨x,mem_filter.mpr ⟨xm,xp⟩⟩
  obtain ⟨f,t⟩ := mem_filter.mp mp
  obtain ⟨mb,pastp⟩ := past_active p f
  obtain ⟨ds,w,hw⟩ := mem_filter.mp h
  obtain ⟨mw,gw⟩ := mem_filter.mp hw
  have gp : gained (burn s n) d p := by
    have a := past_max s n mb pastp w mw
    have eq : bit p = bit w := by
      rw [fresh_bit mb (fun m => (lt_irrefl _) (pastp p m)),
        fresh_bit mw (fun m => (lt_irrefl _) (gw w m))]
    unfold height at a
    rw [eq] at a
    intro z mz
    have := gw z mz
    omega
  have pos := gp origin (origin_burn s n)
  rw [(origin_val d).1] at pos
  refine ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mb,d,ds,pastp⟩,
    (gain_facts s n mb gp).2,pos,?_⟩,t⟩
  intro y my
  obtain ⟨a,b⟩ := past_forward mb pastp my
  have yn := (mem_filter.mp my).1
  refine mem_filter.mpr ⟨yn,?_,d,ds,pastp,a⟩
  intro q mq nq
  have fq : q ∈ front s n {d} := by
    refine mem_filter.mpr ⟨mq,d,mem_singleton.mpr rfl,?_⟩
    intro z mz
    rw [b q mq nq]
    exact pastp z mz
  exact lo q (mem_filter.mpr ⟨fq,closed p f t q fq y yn nq⟩)

theorem holeWins93O (h : d ∈ plus s n S) (hole : Hole93O s n d i r) :
    2 ≤ (wins93O s n S d).card := by
  obtain ⟨p,mp,lp⟩ := localWin93O h (fun p => value i p < r) hole.1 (by
    intro x _ lt y my z zx zy
    have a := sibling93O i zx zy
    have b := hole.2.2 y my
    omega)
  obtain ⟨q,mq,lq⟩ := localWin93O h (fun p => r < value i p) hole.2.1 (by
    intro x _ lt y my z zx zy
    have a := sibling93O i zy zx
    have b := hole.2.2 y my
    omega)
  exact one_lt_card.mpr ⟨p,mp,q,mq,fun e => by rw [e] at lp; omega⟩

theorem holeCost93O (h : d ∈ plus s n S) (hole : Hole93O s n d i r) :
    (outside93O s n S).card + 1 ≤ extra93O s n S := by
  unfold extra93O
  apply Nat.add_le_add_left
  have z := holeWins93O h hole
  exact le_trans (show 1 ≤ (wins93O s n S d).card - 1 by omega)
    (single_le_sum (f:=fun j => (wins93O s n S j).card - 1) (fun _ _ => Nat.zero_le _) h)

theorem outsideCost93O (x : y ∈ front s (n+1) S ∪ (seen s (n+1) \ seen s n))
    (old : ∀ i ∈ S, active s n i → ¬past (burn s (n+1)) i y) :
    y ∈ outside93O s n S := by
  refine mem_sdiff.mpr ⟨x,?_⟩
  intro m
  obtain ⟨p,mp,a⟩ := mem_biUnion.mp m
  obtain ⟨_,_,d,md,h,u⟩ := mem_filter.mp a
  exact old d md (active_iff.mpr ⟨p,(mem_filter.mp mp).1,h⟩) u

theorem eventCost93O (lt : k < n) :
    extra93O s k S ≤ totalExtra93O s n S :=
  single_le_sum (f:=fun j => extra93O s j S) (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rear94O.lean

```lean
import Gap93O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t : ℕ} {p : V} {c : D} {S : Finset D}

/-- A newly encountered guard outside the full assignment cannot pay for
any restriction of the moving sides. -/
def rear94O (s : Strategy) (n : ℕ) :=
  (seen s (n+1) \ seen s n) \ awarded93O s n univ

def rearTotal94O (s : Strategy) (n : ℕ) :=
  ∑ k ∈ range n, (rear94O s k).card

theorem rearMember94O (fresh : p ∈ seen s (n+1) \ seen s n)
    (off : ∀ i ∈ (univ : Finset D), active s n i → ¬past (burn s (n+1)) i p) :
    p ∈ rear94O s n :=
  mem_sdiff.mpr ⟨fresh,(mem_sdiff.mp
    (outsideCost93O (mem_union_right _ fresh) off)).2⟩

theorem rearLe94O (s : Strategy) (n : ℕ) (S : Finset D) :
    (rear94O s n).card ≤ extra93O s n S := by
  refine le_trans (card_le_card (show rear94O s n ⊆ outside93O s n S from ?_))
    (Nat.le_add_right _ _)
  intro p x
  obtain ⟨fresh,old⟩ := mem_sdiff.mp x
  refine mem_sdiff.mpr ⟨mem_union_right _ fresh,?_⟩
  intro y
  obtain ⟨v,mv,a⟩ := mem_biUnion.mp y
  obtain ⟨m,d,_,high⟩ := mem_filter.mp mv
  obtain ⟨q,r,i,_,top,hit⟩ := mem_filter.mp a
  exact old (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨m,d,mem_univ _,high⟩,
    mem_filter.mpr ⟨q,r,i,mem_univ _,top,hit⟩⟩)

theorem rearTotalLe94O (s : Strategy) (n : ℕ) (S : Finset D) :
    rearTotal94O s n ≤ totalExtra93O s n S :=
  sum_le_sum fun k _ => rearLe94O s k S

theorem rearMono94O (s : Strategy) (S : Finset D) :
    Monotone fun n => credit s n S - (rearTotal94O s n : ℤ) := by
  apply monotone_nat_of_le_succ
  intro n
  change credit s n S - _ ≤ credit s (n+1) S - _
  have x := extraStep93O s n S
  have y := rearLe94O s n S
  unfold rearTotal94O
  rw [sum_range_succ]
  omega

/-- Refunds for paid directions and the lateral guard count are additive. -/
theorem history94O (s : Strategy) (t : ℕ) (A S : Finset D)
    (apart : ∀ i ∈ A, i ∉ S) (x : c ∈ S) (y : opp c ∈ S)
    (le : ∀ i ∈ A, pause s t i ≤ n) :
    3 + ∑ i ∈ A, paid s t i ≤ credit s n S - (rearTotal94O s n : ℤ) := by
  classical
  induction A using Finset.strongInductionOn generalizing S n with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with e|h
    · rw [e,sum_empty,add_zero]
      apply le_trans _ (rearMono94O s S (Nat.zero_le n))
      simpa [rearTotal94O] using away_credit s c x y
    obtain ⟨i,mi,big⟩ := exists_max_image A (pause s t) h
    have small (j : D) (e : j ∈ A.erase i) := big j (mem_erase.mp e).2
    have out := apart i mi
    have pre := ih (A.erase i) (erase_ssubset mi) (n:=pause s t i)
    rw [←add_sum_erase A _ mi]
    apply le_trans _ (rearMono94O s S (le i mi))
    rcases pause_cases s t i with z|⟨_,off⟩
    · have cost : paid s t i = 0 := by
        unfold paid
        rw [z]
        exact (peak_zero _ s).trans (origin_val _).1
      rw [cost,zero_add]
      exact pre S (fun j e => apart j (mem_erase.mp e).2) x y small
    have w := pre (S:=insert i S) (by
      intro j e m
      exact (mem_insert.mp m).elim (mem_erase.mp e).1 (apart j (mem_erase.mp e).2))
      (mem_insert_of_mem x) (mem_insert_of_mem y) small
    have eq : front s (pause s t i) S = front s (pause s t i) (insert i S) := by
      apply restricted (subset_insert _ _)
      intro j m a
      exact (mem_insert.mp m).resolve_left (fun g => off (g ▸ a))
    unfold credit mass at w ⊢
    rw [←eq,sum_insert out] at w
    unfold paid at w ⊢
    dsimp only
    omega

theorem paidNeed94O (s : Strategy) (t : ℕ) (A S : Finset D)
    (out : c ∉ A) (out' : opp c ∉ A) (apart : ∀ i ∈ S, i ∉ A)
    (all : ∀ i, active s t i → i ∈ A ∨ i ∈ S) :
    need s t + ∑ i ∈ A, paid s t i + (rearTotal94O s t : ℤ) ≤
      ((front s t S).card : ℤ) + mass s t A := by
  have hist := history94O (c:=c) (n:=t) s t A (univ \ A)
    (fun i e g => (mem_sdiff.mp g).2 e)
    (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_sdiff.mpr ⟨mem_univ _,out'⟩) (by
      intro i _
      have := pause_cases s t i
      omega)
  have eq : front s t S = front s t (univ \ A) := by
    apply restricted (by intro i e; exact mem_sdiff.mpr ⟨mem_univ _,apart i e⟩)
    exact fun i m h => (all i h).resolve_left (mem_sdiff.mp m).2
  have add : mass s t (univ \ A) + mass s t A = mass s t univ :=
    sum_sdiff (subset_univ _)
  unfold credit at hist
  rw [←eq] at hist
  have := seen_le s t
  unfold need
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Delay94.lean

```lean
import Lone94
import Rear94O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}


noncomputable def loss94 (s : Strategy) (k t : ℕ) : ℤ :=
  credit s k univ - 3 + (rearTotal94O s t : ℤ) - rearTotal94O s k + spare94 s t

theorem lossFloor94 (s : Strategy) (k t : ℕ) :
    (rearTotal94O s t:ℤ) + spare94 s t ≤ loss94 s k t := by
  have q := rearMono94O s univ (Nat.zero_le k)
  change credit s 0 univ - (rearTotal94O s 0:ℤ) ≤
    credit s k univ - (rearTotal94O s k:ℤ) at q
  have z : rearTotal94O s 0 = 0 := by simp [rearTotal94O]
  have h := first_credit s
  unfold loss94
  omega

/-- At the triple, charge the complete history up to an earlier miss
of a, then all later guards that cannot be assigned to a moving front. -/
theorem pairLag94 (h : sides a b c) (kt : k < t) (off : ¬active s k a)
    (eq : moves s t = {a,b,opp c}) :
    mass s t univ - M s t (opp a) + M s k a + loss94 s k t + 1 ≤
      t + H s t a + bonus a := by
  have tri (i : D) : active s t i ↔ i=a ∨ i=b ∨ i=opp c := by
    have m : active s t i ↔ i ∈ moves s t := by simp [moves]
    rw [m,eq,mem_insert,mem_insert,mem_singleton]
  have pos : sides b (opp c) a ∧ opp a ≠ a ∧ opp a ≠ b ∧ opp a ≠ opp c ∧ a ≠ b ∧ a ≠ opp c := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  obtain ⟨side,x,y,z,ab,ag⟩ := pos
  have now : ¬active s t (opp a) := by rw [tri]; tauto
  have proj := proj_card s t side
  rw [stationary now] at proj
  have fronts : front s t {b,opp c} = front s t (univ.erase a) := by
    apply restricted
    · intro i m
      have one : i=b ∨ i=opp c := by simpa using m
      exact mem_erase.mpr ⟨by rcases one with rfl|rfl <;> solve | exact ab.symm | exact ag.symm,
        mem_univ _⟩
    intro i mi ai
    have v := (tri i).mp ai
    rw [mem_insert,mem_singleton]
    exact v.resolve_left (mem_erase.mp mi).1
  have r := rearMono94O s (univ.erase a) kt.le
  change credit s k (univ.erase a) - (rearTotal94O s k:ℤ) ≤
    credit s t (univ.erase a) - (rearTotal94O s t:ℤ) at r
  unfold credit at r
  have rm (n : ℕ) : mass s n (univ.erase a) = mass s n univ - M s n a :=
    sum_erase_eq_sub (mem_univ a)
  rw [inactive_eq off,← fronts,rm,rm] at r
  have assign := next_mass ((tri _).mpr (.inl rfl))
  unfold loss94 spare94 credit
  omega

theorem pairHeight94 (h : sides a b c) (kt : k < t) (off : ¬active s k a)
    (eq : moves s t = {a,b,opp c}) :
    high s t - H s t (opp a) + H s k a + 2*loss94 s k t +
      (2*bonus a-1)*((t:ℤ)%2) ≤ 2*(t:ℤ) + 2*H s t a + bonus a := by
  have tri (i : D) : active s t i ↔ i=a ∨ i=b ∨ i=opp c := by
    have m : active s t i ↔ i ∈ moves s t := by simp [moves]
    rw [m,eq,mem_insert,mem_insert,mem_singleton]
  have pay := pairLag94 h kt off eq
  rw [side_mass s t h] at pay
  rw [side_high s t h]
  have A := active_mass ((tri a).mpr (.inl rfl))
  have B := active_mass ((tri b).mpr (.inr (.inl rfl)))
  have G := active_mass ((tri (opp c)).mpr (.inr (.inr rfl)))
  have C := bonus_upper s t c
  have E := bonus_upper s t (opp b)
  have a₀ := bonus_upper s k a
  obtain ⟨b₁,c₁,_,e₁,g₁,alt⟩ := sign_pattern h
  rw [b₁] at B
  rw [g₁] at G
  rw [c₁] at C
  rw [e₁] at E
  rcases alt with w|w <;> rw [w] at A B G E C pay a₀ ⊢ <;> omega

/-- If an end direction of the triple missed at k, there must be
enough time to recover the lost width on its axis. -/
theorem delay94 (h : sides a b c) (kt : k < t) (off : ¬active s k a)
    (eq : moves s t = {a,b,opp c}) :
    high s t - 4*(t:ℤ) + 2*(k:ℤ) - span s k a + 2*loss94 s k t +
      1 + (((t:ℤ)+1-bonus a)%2) ≤ (t:ℤ)-k := by
  have p := pairHeight94 h kt off eq
  have x := rate_from s a (show k+1 ≤ t by omega)
  have y := rate_from s (opp a) kt.le
  unfold active at off
  unfold span
  rcases (sign_pattern h).2.2.2.2.2 with z|z <;> rw [z] at p ⊢ <;> omega

#print axioms delay94

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gate94.lean

```lean
import Delay94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

variable {e : D}

/-- The oriented last one-versus-three step before a first adjacent triple.
In the outer case e is quiet at t. In the central case both a and e move. -/
structure Gate94 (s : Strategy) (k t : ℕ) (d a e : D) : Prop where
  pos : 1 ≤ k
  gap : k+1 < t
  prior : priorFour93 s t
  old : Fork94 s k d a e
  final : moves s t = {a,opp e,opp d} ∨ moves s t = {a,d,e}
  atK : 2*(credit s t univ-3) ≤ score94 s k d a e
  within : ∀ j, k < j → j < t → 1 + 2*(credit s t univ-3) ≤ score94 s j d a e
  slope : ∀ j, k < j → j+1 < t → score94 s (j+1) d a e ≤ score94 s j d a e

theorem gateCase94 {x y z : D} (h : sides x y z) (f : priorFour93 s (n+1))
    (eq : moves s (n+1) = {x,y,opp z}) (pos : 1 ≤ k) (lt : k < n)
    (tail : ∀ j, k < j → j < n → band93 s j x y z + 2 ≤ band93 s (j+1) x y z)
    (old : band93 s k x y z + bonus x + 2*(credit s (n+1) univ-3) ≤ 2*(k:ℤ)+1)
    (fork : Fork94 s k d a e)
    (endCase : ({x,y,opp z} : Finset D) = {a,opp e,opp d} ∨
      ({x,y,opp z} : Finset D) = {a,d,e})
    (align : ∀ j, score94 s j d a e = 2*(j:ℤ)+1-bonus x-band93 s j x y z) :
    Gate94 s k (n+1) d a e := by
  have later (j : ℕ) (lo : k < j) (hi : j ≤ n) :
      band93 s j x y z + 2*(n:ℤ) ≤ band93 s n x y z + 2*(j:ℤ) := by
    suffices ∀ m, j ≤ m → m ≤ n →
        band93 s j x y z + 2*(m:ℤ) ≤ band93 s m x y z + 2*(j:ℤ) from this _ hi le_rfl
    intro m jm
    induction m,jm using Nat.le_induction with
    | base => intro; omega
    | succ i ji ih =>
      intro last
      have r := tail i (by omega) (by omega)
      have w := ih (by omega)
      omega
  refine ⟨pos,by omega,f,fork,by rw [eq]; exact endCase,by rw [align]; omega,?_,?_⟩
  · intro j lo hi
    have z := later j lo (by omega)
    have w := beforeTriple93 h eq (f n (by omega))
    rw [align]
    omega
  intro j lo hi
  rw [align,align]
  have r := tail j lo (by omega)
  omega

theorem gate94 (f : priorFour93 s t) (small : (moves s t).card < 4) :
    ∃ k d a e, Gate94 s k t d a e := by
  have pos : t ≠ 0 := by intro w; subst t; have := initial s; omega
  cases t with
  | zero => exact (pos rfl).elim
  | succ n =>
    obtain ⟨_,_,x,y,z,h,eq⟩ := firstThree93 f small
    obtain ⟨k,p,l,one,tail,bound⟩ := deficit94 h f eq
    obtain ⟨by₁,bz,bd,_,_,_⟩ := sign_pattern h
    rcases classify94 h (f k (by omega)) one with fork|fork|fork
    · refine ⟨k,_,_,_,gateCase94 h f eq p l tail bound fork (.inl ?_) ?_⟩
      · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
      intro j
      unfold score94 band93
      rw [(opp_facts x).2]
      omega
    · refine ⟨k,_,_,_,gateCase94 h f eq p l tail bound fork (.inl ?_) ?_⟩
      · rw [(opp_facts y).2]
      intro j
      unfold score94 band93
      omega
    refine ⟨k,_,_,_,gateCase94 h f eq p l tail bound fork (.inr rfl) ?_⟩
    intro j
    unfold score94 band93
    omega

theorem gateDelay94 (g : Gate94 s k t d a e) :
    high s t - 4*(t:ℤ) + 2*(k:ℤ) - span s k a + 2*loss94 s k t +
      1 + (((t:ℤ)+1-bonus a)%2) ≤ (t:ℤ)-k := by
  have h := g.old.shape
  have kt : k < t := by have := g.gap; omega
  rcases g.final with eq|eq
  · have side : sides a (opp e) d := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    exact delay94 side kt g.old.leftOff eq
  have side : sides a d (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  exact delay94 side kt g.old.leftOff (by rw [(opp_facts e).2,eq])

theorem forced94 (s : Strategy) (m : ℕ) (win : Contained (play s m)) :
    ∃ k t d a e, t < m ∧ Gate94 s k t d a e := by
  obtain ⟨i,im,sp⟩ := split_necessary win
  obtain ⟨t,ti,f,x,y,z,h,eq⟩ := beforeSplit93 sp
  have card : (moves s t).card < 4 := by
    rw [eq]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
  obtain ⟨k,d,a,e,g⟩ := gate94 f card
  exact ⟨k,t,d,a,e,ti.trans im,g⟩

#print axioms gateDelay94
#print axioms forced94

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Keep95.lean

```lean
import Spine94
import Gate94
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem paid95 (g : Gate94 s u (n+1) d a e)
    (y : active s n (opp a) ∨ (active s n d ∧ active s n (opp e))) :
    2 + 2*(credit s (n+1) univ - 3) ≤ score94 s (n+1) d a e := by
  have h := g.old.shape
  obtain ⟨ba,be,_,boa,boe,_⟩ := sign_pattern h
  have x := tax93 s (n+1) (opp a)
  unfold score94
  rcases g.final with eq | eq
  · have side : sides a (opp e) d := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
    have pay := fromTriple93 side eq
    unfold band93 at pay
    rw [(opp_facts e).2] at pay
    have z := tax93 s (n+1) d
    rcases y with p|p
    · have q := taxActive93 p
      omega
    have q := taxActive93 p.1
    omega
  have side : sides a d (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have pay := fromTriple93 side (s:=s) (n:=n+1) (by rw [(opp_facts e).2,eq])
  unfold band93 at pay
  rw [(opp_facts e).2] at pay
  have z := tax93 s (n+1) (opp e)
  rcases y with p|p
  · have q := taxActive93 p
    omega
  have q := taxActive93 p.2
  omega

theorem extraEdge95 (h : sides d a e) (four : 4 ≤ (moves s v).card)
    (off : ¬active s v (opp d)) :
    active s v (opp a) ∨ (active s v d ∧ active s v (opp e)) := by
  by_cases x : active s v (opp a)
  · exact .inl x
  refine .inr ⟨?_, (oneEdge94 h four off).resolve_left x⟩
  by_contra y
  have pos : ∀ i : D, i = opp a ∨ i = d ∨ i = opp d ∨ i ∈ ({a,e,opp e} : Finset D) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sub : moves s v ⊆ {a,e,opp e} := by
    intro i hi
    have m := (mem_filter.mp hi).2
    rcases pos i with rfl|rfl|rfl|z
    · exact False.elim (x m)
    · exact False.elim (y m)
    · exact False.elim (off m)
    exact z
  have count := card_le_card sub
  have cap : ({a,e,opp e} : Finset D).card ≤ 3 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  omega

theorem keep95 (g : Gate94 s u t d a e) (uv : u < v) (vt : v < t)
    (run : held94 s u v d a e) : active s v d ∧ active s v (opp d) := by
  have pos := g.pos
  have early (k : ℕ) (p : 0 < k) (q : k ≤ t) : 4*(k:ℤ)+1 ≤ high s k :=
    fourHigh93 (s:=s) (n:=k) (fun i r => g.prior i (by omega)) p
  have big := early u pos (by omega)
  have suf := bank93 s t
  have four := g.prior v vt
  have next (y : active s v (opp a) ∨ (active s v d ∧ active s v (opp e))) :
      1 ≤ score94 s (v+1) d a e := by
    by_cases endAt : t = v+1
    · subst t; have z := paid95 g y; omega
    have z := g.within (v+1) (by omega) (by omega)
    omega
  constructor
  · by_contra bad
    have stop := stopped94 g.old big uv.le run bad
    have a₀ := next (.inl (bothOuter94 g.old big uv.le run bad).1)
    have a₁ := bank93 s u
    have a₂ := sparePos94 s v
    unfold tick94 at stop
    omega
  by_contra bad
  have first := g.within v uv vt
  have after := next (extraEdge95 g.old.shape four bad)
  exact bad (spine94 g.old big uv run (early v (by omega) vt.le) four (by omega) after)

#print axioms keep95
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Last95.lean

```lean
import Keep95
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem middleWidth95 (g : Gate94 s u t d a e)
    (eq : moves s t = {a,d,e}) :
    2*((front s t (carrier94 a e)).card:ℤ) + H s t d ≤
    2*(t:ℤ) + 1 - (2*bonus d-1)*(((t:ℤ)+1)%2) := by
  have h := g.old.shape
  have tri (i : D) : active s t i ↔ i=a ∨ i=d ∨ i=e := by
    have m : active s t i ↔ i ∈ moves s t := by simp [moves]
    rw [m,eq,mem_insert,mem_insert,mem_singleton]
  have pos : d ∈ carrier94 a e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have trim : front s t {d} = front s t (carrier94 a e) := by
    apply restricted (singleton_subset_iff.mpr pos)
    intro i m act
    have ne := (mem_sdiff.mp m).2
    simp only [mem_insert,mem_singleton] at ne
    rcases (tri i).mp act with z|z|z
    · exact False.elim (ne (.inl z))
    · exact mem_singleton.mpr z
    exact False.elim (ne (.inr z))
  have cap := faceWidth94 s t h
  rw [trim] at cap
  have gap := g.gap
  have old (i : D) (off : ¬active s u i) : H s (t+1) i ≤ (t:ℤ) := by
    have r := rate_from s i (show u+1 ≤ t+1 by omega)
    have q := height_rate s u i
    unfold active at off
    omega
  have p := old _ g.old.leftOff
  have q := old _ g.old.rightOff
  omega

theorem mustMiss95 (g : Gate94 s u t d a e) : ¬held94 s u t d a e := by
  intro run
  have h := g.old.shape
  have lt : u < t := by have := g.gap; omega
  have big := fourHigh93 (s:=s) (n:=u) (fun k l => g.prior k (by omega)) g.pos
  rcases g.final with eq|eq
  · have x : ∀ i, active s t i → i ∈ ({a,opp e,opp d} : Finset D) := by
      intro i m
      rw [←eq]
      exact mem_filter.mpr ⟨mem_univ _,m⟩
    have no : d ∉ ({a,opp e,opp d} : Finset D) ∧ opp a ∉ ({a,opp e,opp d} : Finset D) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
    have both := bothOuter94 g.old big lt.le run (fun y => no.1 (x _ y))
    exact no.2 (x _ both.1)
  have cap := middleWidth95 g eq
  have low := forwardLoad94 g.old big lt.le run
  have prev := bank93 s u
  have spare := sparePos94 s t
  have one := h_lo s t d
  unfold tick94 at low
  rcases (sign_pattern h).2.2.2.2.2 with z|z <;> rw [z] at cap <;> omega

/-- On the first date an original mover stays still it must be a wing,
and the two opposite directions are both still advancing. -/
theorem firstPause95 (g : Gate94 s u t d a e) :
    ∃ v, u < v ∧ v < t ∧ held94 s u v d a e ∧
      active s v d ∧ active s v (opp d) ∧
      (¬active s v (opp a) ∨ ¬active s v (opp e)) := by
  by_contra bad
  apply mustMiss95 g
  have extend (v : ℕ) (lo : u ≤ v) (hi : v ≤ t) : held94 s u v d a e := by
    induction v,lo using Nat.le_induction with
    | base => intro k l r; omega
    | succ i ui ih =>
      have run := ih (by omega)
      intro j low high
      by_cases ji : j < i
      · exact run j low ji
      have eq : j = i := by omega
      subst j
      by_cases z : u=i
      · subst i
        exact ⟨g.old.middle,g.old.single,g.old.outerL,g.old.outerR⟩
      have activePair := keep95 g (by omega) hi run
      refine ⟨activePair.1,activePair.2,?_⟩
      by_contra missed
      have out : ¬active s i (opp a) ∨ ¬active s i (opp e) := not_and_or.mp missed
      exact bad ⟨i,by omega,hi,run,activePair.1,activePair.2,out⟩
  exact extend _ (by have := g.gap; omega) le_rfl

#print axioms firstPause95
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Wing95.lean

```lean
import Last95
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- A two-face projection, accounting for the parity of a support
which has just stopped. -/
theorem trimPair95 (h : sides a b c) (miss : ¬active s v (opp c))
    (par : H s v (opp c) % 2 = (v:ℤ)%2) :
    2*((front s v {a,b}).card : ℤ) ≤ H s (v+1) c + H s v (opp c) + 1 := by
  have card : (front s v {a,b}).card ≤
      (Icc (-arcLimit93 s v (opp c)) (adjusted94 s v c)).card := by
    refine card_le_card_of_injOn (value c) ?_ (fun _ x _ y e => proj_unique h x y e)
    intro p mp
    have y := capPoint93 miss p mp
    rw [flip] at y
    exact mem_Icc.mpr ⟨by omega,cover94 c _ mp⟩
  rw [Int.card_Icc] at card
  have l := h_lo s (v+1) c
  have r := h_lo s v (opp c)
  unfold arcLimit93 adjusted94 at card
  obtain ⟨_,bc,_,_,bo,alt⟩ := sign_pattern h
  rw [bc,bo] at card
  rcases alt with z|z <;> rw [z] at card <;> omega

theorem broken95 (h : sides d a e) (miss : ¬active s v (opp a)) :
    ((front s v (carrier94 a e)).card:ℤ) ≤ (front s v {d}).card +
      (front s v {opp e,opp d}).card := by
  have pos : ∀ i ∈ carrier94 a e, i = d ∨ i = opp a ∨ i ∈ ({opp e,opp d} : Finset D) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sub : front s v (carrier94 a e) ⊆ front s v {d} ∪ front s v {opp e,opp d} := by
    intro p hp
    obtain ⟨m,i,y,z⟩ := mem_filter.mp hp
    rcases pos i y with rfl|rfl|q
    · exact mem_union_left _ (mem_filter.mpr ⟨m,_,mem_singleton_self _,z⟩)
    · exact False.elim (miss (active_iff.mpr ⟨p,m,z⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨m,i,q,z⟩)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  omega

set_option maxHeartbeats 1900000 in
theorem wingToll95 (h : Fork94 s u d a e) (big : 4*(u:ℤ)+1 ≤ high s u)
    (uv : u < v) (run : held94 s u v d a e) (center : active s v (opp d))
    (miss : ¬active s v (opp a)) :
    span s u d + 1 + tick94 v a + 2*(credit s u univ - 3 + spare94 s v) +
      score94 s (v+1) d a e + (H s u a + (v:ℤ) - u - H s (v+1) a) ≤ span s u a := by
  have load := forwardLoad94 h big uv.le run
  have cap := broken95 h.shape miss
  have old := move_parity h.outerL
  have r₁ := height_run (s:=s) (d:=opp a) uv.le (fun k l g => (run _ l g).2.2.1)
  have r₂ := height_run (s:=s) (d:=d) uv.le (fun k l g => (run _ l g).1)
  have r₃ := height_run (s:=s) (d:=opp d) uv.le (fun k l g => (run _ l g).2.1)
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have mid := faceWidth94 s v h.shape
  have pair := trimPair95 side miss (by omega)
  have inc := height_change s v (opp d)
  unfold active at center
  unfold span score94 tick94
  unfold tick94 at load
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern h.shape
  rw [ba] at load ⊢
  rcases alt with z|z <;> rw [z] at load mid ⊢ <;> omega

#print axioms wingToll95
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Axis94O.lean

```lean
import Gap93O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k t : ℕ} {a d e i : D} {p q : V}

/-- Opposite sides are negatives of one another, in height as well as value. -/
theorem heightFlip94O (d : D) (p : V) : height (opp d) p = -height d p := by
  have sg : sgn (opp d) = -sgn d := by fin_cases d <;> decide
  unfold height
  rw [flip,sg,neg_mul]
  omega

theorem coord94O (h : sides d a e) (p : V) :
    height a p + height e p = 2 * value d p := by
  have v := relation d p
  have l : value a p + value e p = value d p - sgn d * bit p := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have sg : sgn a = -sgn d ∧ sgn e = -sgn d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  unfold height
  rw [sg.1,sg.2,neg_mul]
  omega

/-- Taking a step along a line of constant value d. -/
theorem along94O (h : sides d a e) (p : V) :
    ∃ q ∈ nbrs p, value d q = value d p ∧ height e q = height e p + 1 := by
  rcases p with ⟨x,y,b⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases b <;>
    simp [nbrs,value,height,sgn,left,right,X,Y,Z,bit] <;> omega

theorem sameBand94O (nb : ¬ branches p d) (same : value d q = value d p) :
    height d p - 1 ≤ height d q ∧ height d q ≤ height d p := by
  have a := (side d p).2
  have b := (side d q).2
  unfold branches at nb
  unfold height
  rcases (side d p).1 with z|z <;> rw [z] at nb ⊢ <;> omega

theorem straight94O (h : sides d a e) (pq : q ∈ nbrs p) (nb : ¬ branches p d)
    (rise : height d q = height d p + 1) : height a q = height a p + 1 := by
  have s : 2 * value d q = 2 * value d p + 2 := by
    have a := (side d p).2
    have b := change_color pq
    unfold height at rise
    unfold branches at nb
    rcases (side d p).1 with z|z <;> rw [z] at nb rise <;> omega
  have x := coord94O h p
  have y := coord94O h q
  have z := (local_step a pq).1
  have w := (local_step e pq).1
  omega

theorem parent94O (m : q ∈ burn s (k+1)) (high : H s k d < height d q) :
    ∃ p ∈ burn s k, q ∈ nbrs p ∧ height d p = H s k d := by
  rw [burn_step] at m
  rcases mem_union.mp m with old|fresh
  · have : height d q ≤ H s k d := peak_lb _ old
    omega
  obtain ⟨p,mp,pq⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
  have bound : height d p ≤ H s k d := peak_lb _ mp
  have up := (local_step d pq).1
  exact ⟨p,mp,pq,by omega⟩

/-- A two-step advance of d in which the outermost e-coordinate can be
achieved without shifting the minimum a-coordinate. The terminal date
is the one at which d has only a single forward child. -/
structure Edge94O (s : Strategy) (k : ℕ) (d a : D) (p : V) : Prop where
  hit : p ∈ burn s (k+2)
  up : height d p = H s k d + 2
  single : ¬ branches p d
  start : ∀ x ∈ burn s k, height d x = H s k d → height a p ≤ height a x

theorem edgeMiddle94O (h : sides d a e) (w : Edge94O s k d a p)
    (m : q ∈ burn s (k+1)) (hi : H s k d + 1 ≤ height d q) :
    height a p + 1 ≤ height a q := by
  obtain ⟨x,mx,nx,ex⟩ := parent94O m (show H s k d < height d q by omega)
  have rise : height d q = height d x + 1 := by
    have := (local_step d nx).1
    omega
  have col : bit x = bit p := by
    have z := w.up
    rw [←ex] at z
    have lx := (side d x).2
    have lp := (side d p).2
    unfold height at z
    rcases (side d p).1 with g|g <;> rw [g] at z <;> omega
  have nb := w.single
  unfold branches at nb
  rw [←col] at nb
  have ax := w.start x mx ex
  have rel := straight94O h nx nb rise
  omega

theorem unseen94O (h : sides d a e) (w : Edge94O s k d a p)
    (same : value d q = value d p) (rise : height e p < height e q) :
    q ∉ seen s (k+1) := by
  intro seen
  obtain ⟨x,mx,nx⟩ := mem_biUnion.mp (mem_inter.mp seen).1
  have z := (sameBand94O w.single same).1
  have iz := w.up
  have xa := coord94O h q
  have pa := coord94O h p
  have r := (local_step a (reverse_nbr nx)).1
  have b := (local_step d nx).1
  by_cases high : H s k d + 1 ≤ height d x
  · have := edgeMiddle94O h w mx high
    omega
  have eh : height d x = H s k d := by omega
  have nb : ¬ branches x d := by
    have lx := (side d x).2
    have lp := (side d p).2
    have hyp := w.single
    rw [←eh] at iz
    unfold height at iz
    unfold branches at *
    rcases (side d p).1 with g|g <;> rw [g] at iz hyp ⊢ <;> omega
  have cb := change_color nx
  have xeq : bit x = bit p := by
    have lx := (side d x).2
    have lp := (side d p).2
    rw [←eh] at iz
    unfold height at iz
    rcases (side d p).1 with g|g <;> rw [g] at iz <;> omega
  have fresh : x ∈ burn s k := by
    by_contra m
    have f := fresh_bit mx m
    have bp : bit p = (((k+1:ℕ):ℤ)+1)%2 := fresh_bit w.hit (by
      intro old
      have max : height d p ≤ H s (k+1) d := peak_lb _ old
      have := height_change s k d
      omega)
    omega
  have x0 := w.start x fresh eh
  have up := straight94O h nx nb (show height d q = height d x + 1 by omega)
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cross94O.lean

```lean
import Axis94O
import Rear94O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t k j u : ℕ} {d a e : D} {p q : V}

/-- Values on side d which have incurred an outside charge by t. -/
def spent94O (s : Strategy) (t : ℕ) (d : D) :=
  ((range t).biUnion fun j => rear94O s j).image (value d)

theorem spentCount94O (s : Strategy) (t : ℕ) (d : D) :
    (spent94O s t d).card ≤ rearTotal94O s t := by
  unfold spent94O rearTotal94O
  exact card_image_le.trans card_biUnion_le

theorem seenCross94O (yes : q ∈ seen s u) (no : q ∉ seen s k) :
    ∃ j, k ≤ j ∧ j < u ∧ q ∈ seen s (j+1) \ seen s j := by
  induction u with
  | zero => exact (no (seen_mono s (Nat.zero_le _) yes)).elim
  | succ u ih =>
    by_cases z : q ∈ seen s u
    · obtain ⟨j,a,b,c⟩ := ih z
      exact ⟨j,a,by omega,c⟩
    have gt : k ≤ u := by
      by_contra! bad
      exact no (seen_mono s bad yes)
    exact ⟨u,gt,by omega,mem_sdiff.mpr ⟨yes,z⟩⟩

/-- A guard in this strip cannot be assigned to any advancing parent
once the two steps have passed. -/
theorem stripBill94O (h : sides d a e) (w : Edge94O s k d a p)
    (kj : k+1 ≤ j) (jt : j < t) (flat : H s (t+1) e = H s (k+1) e)
    (room : H s (t+1) e + 1 ≤ 2*value d p + H s (k+1) (opp a))
    (same : value d q = value d p)
    (more : height e p < height e q) (stop : height e q ≤ H s (t+1) e + 1)
    (fresh : q ∈ seen s (j+1) \ seen s j) :
    value d p ∈ spent94O s t d := by
  apply mem_image.mpr
  refine ⟨q,mem_biUnion.mpr ⟨j,mem_range.mpr jt,?_⟩,same⟩
  refine rearMember94O fresh ?_
  intro i _ onI older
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
  · have u1 : H s (k+1) (opp a) ≤ H s (j+1) (opp a) := peak_mono _ _ (by omega)
    have a1 := coord94O h q
    rw [heightFlip94O] at above
    omega
  · have u1 : H s (k+1) i ≤ H s j i := peak_mono _ _ kj
    have u2 : H s (j+1) i ≤ H s (t+1) i := peak_mono _ _ (by omega)
    unfold active at onI
    omega
  · have ub : height (opp e) p ≤ H s (j+1) (opp e) := peak_lb _ m
    rw [heightFlip94O] at above ub
    omega

/-- As long as e stays stationary, a sideways walk from p either
incurs an outside charge or reaches the next e layer by its own deadline. -/
theorem strip94O (h : sides d a e) (w : Edge94O s k d a p)
    (flat : H s (t+1) e = H s (k+1) e)
    (room : H s (t+1) e + 1 ≤ 2*value d p + H s (k+1) (opp a))
    (time : (k:ℤ) + 2 + H s (t+1) e ≤ (t:ℤ) + height e p) :
    value d p ∈ spent94O s t d := by
  by_contra debt
  by_cases late : t+1 < k+2
  · have m : H s (k+2) e ≤ H s (k+1) e + 1 := height_change s (k+1) e
    have ub : height e p ≤ H s (k+2) e := peak_lb _ w.hit
    omega
  have ub : height e p ≤ H s (t+1) e :=
    peak_lb _ (burn_mono s (show k+2 ≤ t+1 by omega) w.hit)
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
      exact debt (stripBill94O h w kj (by omega) flat room same more (by omega) fresh)
  let v := (H s (t+1) e + 1 + ((k:ℤ)+2) - height e p).toNat
  have eq : (v:ℤ) = H s (t+1) e + 1 + ((k:ℤ)+2) - height e p := by unfold v; omega
  have vt : v ≤ t+1 := by omega
  obtain ⟨y,my,_,ey⟩ := along v (by omega) vt (by omega)
  have lb : height e y ≤ H s (t+1) e := peak_lb _ (burn_mono s vt my)
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Back94O.lean

```lean
import Cross94O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t k n : ℕ} {d a e : D} {p q : V}

theorem older94O (same : height d p = height d q + 2) (i : D) :
    bit p = bit q ∧ value d p = value d q + 1 ∧
    (height i q < height i p → height i q + 2 ≤ height i p) := by
  have col : bit p = bit q := by
    have x := (side d p).2
    have y := (side d q).2
    unfold height at same
    rcases (side d p).1 with z|z <;> rw [z] at same <;> omega
  unfold height at same ⊢
  rw [col] at same ⊢
  omega

theorem grand94O (m : p ∈ burn s (k+2)) (up : height d p = H s k d + 2) (e : D) :
    ∃ q ∈ burn s k, height d q = H s k d ∧ height e p ≤ height e q + 2 := by
  have r := height_change s k d
  obtain ⟨x,mx,xp,xh⟩ := parent94O m (show H s (k+1) d < height d p by omega)
  have xd := (local_step d xp).1
  obtain ⟨q,mq,qx,qh⟩ := parent94O mx (show H s k d < height d x by omega)
  have a := (local_step e xp).1
  have b := (local_step e qx).1
  exact ⟨q,mq,qh,by omega⟩

theorem fromEdge94O (side : sides d a e) (m : p ∈ burn s (k+2))
    (up : height d p = H s k d + 2) (nb : ¬branches p d)
    (no : ¬∃ q ∈ burn s k, height d q = H s k d ∧ height e p ≤ height e q) :
    Edge94O s k d a p := by
  refine ⟨m,up,nb,?_⟩
  intro x mx ex
  obtain ⟨_,z,w⟩ := older94O (show height d p = height d x + 2 by omega) e
  have less : height e x < height e p := by
    by_contra! bad
    exact no ⟨x,mx,ex,bad⟩
  have y := w less
  have a1 := coord94O side p
  have a2 := coord94O side x
  omega

def before94O (s : Strategy) (t : ℕ) (d : D) (v : ℤ) :=
  ((spent94O s t d).filter fun i => i ≤ v).card

theorem beforeStep94O (s : Strategy) (t : ℕ) (d : D) {x y : ℤ} (lt : x < y) :
    before94O s t d x ≤ before94O s t d y ∧
    (y ∈ spent94O s t d → before94O s t d x < before94O s t d y) := by
  have sub : (spent94O s t d).filter (fun i => i ≤ x) ⊆
      (spent94O s t d).filter (fun i => i ≤ y) := by
    intro i mi
    obtain ⟨m,v⟩ := mem_filter.mp mi
    exact mem_filter.mpr ⟨m,v.trans lt.le⟩
  refine ⟨card_le_card sub,fun m => card_lt_card ⟨sub,?_⟩⟩
  intro rev
  have z := (mem_filter.mp (rev (mem_filter.mpr ⟨m,le_refl _⟩))).2
  omega

theorem twoBill94O (side : sides d a e) (m : p ∈ burn s (k+2))
    (up : height d p = H s k d + 2) (nb : ¬branches p d)
    (flat : H s (t+1) e = H s (k+1) e)
    (room : H s (t+1) e ≤ H s k d + H s (k+1) (opp a))
    (time : (k:ℤ) + 2 + H s (t+1) e ≤ (t:ℤ) + height e p) :
    ∃ q ∈ burn s k, height d q = H s k d ∧ ¬branches q d ∧
      (k:ℤ) + H s (t+1) e ≤ (t:ℤ) + height e q ∧
      height e p + 2*(before94O s t d (value d q):ℤ) ≤
        height e q + 2*(before94O s t d (value d p):ℤ) := by
  by_cases yes : ∃ q ∈ burn s k, height d q = H s k d ∧ height e p ≤ height e q
  · obtain ⟨q,mq,qh,qe⟩ := yes
    obtain ⟨col,vq,_⟩ := older94O (show height d p = height d q + 2 by omega) e
    have c := (beforeStep94O s t d (show value d q < value d p by omega)).1
    refine ⟨q,mq,qh,?_,by omega,by omega⟩
    unfold branches at nb ⊢
    rwa [col] at nb
  obtain ⟨q,mq,qh,qe⟩ := grand94O m up e
  obtain ⟨col,vq,_⟩ := older94O (show height d p = height d q + 2 by omega) e
  have z : H s (t+1) e + 1 ≤ 2*value d p + H s (k+1) (opp a) := by
    have w := bitdiff d p
    unfold height at up
    omega
  have hit := strip94O side (fromEdge94O side m up nb yes) flat z time
  have c := (beforeStep94O s t d (show value d q < value d p by omega)).2 hit
  refine ⟨q,mq,qh,?_,by omega,by omega⟩
  unfold branches at nb ⊢
  rwa [col] at nb

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lateral94O.lean

```lean
import Back94O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {t k n : ℕ} {d a e : D} {p q : V}

/-- In a single advance ending at a branching point, the value on
either neighbouring side stays unchanged or decreases. -/
theorem forwardBound94O (side : sides d a e) (pq : p ∈ nbrs q) (br : branches p d) :
    value e p ≤ value e q := by
  have signs : sgn e = -sgn d := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have col := change_color pq
  have up := (local_step e pq).1
  unfold height at up
  rcases br with ⟨u,v⟩|⟨u,v⟩ <;> rw [signs,u,v] at up <;> omega

theorem sideValue94O (side : sides d a e) (kt : k ≤ n) (nt : n ≤ t+1)
    (flat : H s (t+1) e = H s (k+1) e)
    (room : H s (t+1) e ≤ H s k d + H s (k+1) (opp a))
    (run : ∀ j, k ≤ j → j < n → active s j d)
    (m : p ∈ burn s n) (top : height d p = H s n d)
    (time : (n:ℤ)+H s (t+1) e ≤ (t:ℤ)+height e p) :
    ∃ q ∈ burn s k, height d q = H s k d ∧
      value e p ≤ value e q + (before94O s t d (value d p) : ℤ) +
      (if branches q d then 1 else 0) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero =>
      have eq : k=0 := by omega
      subst k
      exact ⟨p,m,top,by split <;> omega⟩
    | succ u =>
      by_cases eq : k=u+1
      · subst k
        exact ⟨p,m,top,by split <;> omega⟩
      have ku : k ≤ u := by omega
      have inc : H s u d < H s (u+1) d := run u ku (by omega)
      obtain ⟨x,mx,xp,xh⟩ := parent94O m (show H s u d < height d p by omega)
      have follow : height e p ≤ height e x + 1 := (local_step e xp).1
      have time' : (u:ℤ)+H s (t+1) e ≤ (t:ℤ)+height e x := by omega
      by_cases br : branches p d
      · obtain ⟨q,mq,qh,z⟩ := ih u (by omega) ku (by omega)
          (fun j l r => run j l (by omega)) mx xh time'
        have one := forwardBound94O side xp br
        have old : value d x ≤ value d p := by
          have c := bitdiff d p
          have z := bitdiff d x
          have up : height d x < height d p := by omega
          unfold height at up
          omega
        have cost : before94O s t d (value d x) ≤ before94O s t d (value d p) := by
          rcases old.eq_or_lt with w|w
          · rw [w]
          exact (beforeStep94O s t d w).1
        exact ⟨q,mq,qh,by omega⟩
      by_cases first : k=u
      · subst k
        have bx : branches x d := by
          have c := change_color xp
          have b := (Front.side d p).2
          unfold branches at br ⊢
          rcases (Front.side d p).1 with u|u <;> rw [u] at br ⊢ <;> omega
        have := (local_step e xp).2
        exact ⟨x,mx,xh,by rw [if_pos bx]; omega⟩
      cases u with
      | zero => omega
      | succ v =>
        have kv : k ≤ v := by omega
        have up : height d p = H s v d + 2 := by
          have r := height_run (s:=s) (d:=d) (show v ≤ v+2 by omega)
            (fun j l r => run j (by omega) r)
          change height d p = H s (v+2) d at top
          omega
        have flat' : H s (t+1) e = H s (v+1) e := by
          have lo : H s (k+1) e ≤ H s (v+1) e := peak_mono _ _ (by omega)
          have hi : H s (v+1) e ≤ H s (t+1) e := peak_mono _ _ (by omega)
          omega
        have room' : H s (t+1) e ≤ H s v d + H s (v+1) (opp a) := by
          have lo : H s k d ≤ H s v d := peak_mono _ _ kv
          have hi : H s (k+1) (opp a) ≤ H s (v+1) (opp a) := peak_mono _ _ (by omega)
          omega
        obtain ⟨y,my,yh,_,yt,bill⟩ := twoBill94O side m up br flat' room' (by omega)
        obtain ⟨q,mq,qh,z⟩ := ih v (by omega) kv (by omega)
          (fun j l r => run j l (by omega)) my yh yt
        have col := (older94O (show height d p = height d y + 2 by omega) e).1
        unfold height at bill
        rw [col] at bill
        exact ⟨q,mq,qh,by omega⟩

/-- At a deadline on a fixed neighbouring side, every net lateral
advance after the first step is paid for by an outside guard. -/
theorem lateral94O (side : sides d a e) (kt : k ≤ n) (nt : n ≤ t+1)
    (flat : H s (t+1) e = H s (k+1) e)
    (room : H s (t+1) e ≤ H s k d + H s (k+1) (opp a))
    (run : ∀ j, k ≤ j → j < n → active s j d)
    (m : p ∈ burn s n) (top : height d p = H s n d)
    (time : (n:ℤ)+H s (t+1) e ≤ (t:ℤ)+height e p) :
    ∃ q ∈ burn s k, height d q = H s k d ∧
      value e p ≤ value e q + (rearTotal94O s t : ℤ) +
      (if branches q d then 1 else 0) := by
  obtain ⟨q,mq,qh,w⟩ := sideValue94O side kt nt flat room run m top time
  have lo : before94O s t d (value d p) ≤ (spent94O s t d).card :=
    card_le_card (filter_subset _ _)
  have hi := spentCount94O s t d
  exact ⟨q,mq,qh,by omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Corner95O.lean

```lean
import Lateral94O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k t T : ℕ} {d a e i : D} {p q : V}

theorem adj95O (side : sides d a e) (p : V) :
    height a p = height d p - 2 * value e p := by
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (adjacent_rel d p).1
  exact (adjacent_rel d p).2

theorem angle95O (side : sides d a e) (s : Strategy) (k : ℕ) :
    H s k e ≤ H s k d + H s k (opp a) + 1 := by
  obtain ⟨p,m,h⟩ := peak_witness (height e) s k
  change height e p = H s k e at h
  have z := coord94O side p
  have u : height d p ≤ H s k d := peak_lb _ m
  have v : height (opp a) p ≤ H s k (opp a) := peak_lb _ m
  have y := bitdiff d p
  rw [heightFlip94O] at v
  unfold height at u
  omega

theorem sidePast95O (side : sides d a e) (pastD : past (burn s k) d p)
    (other : past (burn s k) (opp e) p) :
    past (burn s k) a p := by
  intro x mx
  have dx := pastD x mx
  have ex := other x mx
  rw [heightFlip94O,heightFlip94O] at ex
  have a1 := coord94O side p
  have a2 := coord94O side x
  have z := bitdiff d p
  have w := bitdiff d x
  unfold height at dx
  omega

def Orphan95O (s : Strategy) (k : ℕ) (d : D) :=
  ∃ p ∈ front s (k+1) {d}, p ∈ outside93O s k univ

theorem orphanCost95O (x : Orphan95O s k d) :
    (rear94O s k).card + 1 ≤ extra93O s k univ := by
  obtain ⟨p,m,f⟩ := x
  have sub : rear94O s k ⊆ outside93O s k univ := by
    intro q mq
    obtain ⟨a,b⟩ := mem_sdiff.mp mq
    exact mem_sdiff.mpr ⟨mem_union_right _ a,b⟩
  have strict : rear94O s k ⊂ outside93O s k univ := by
    refine ⟨sub,fun g => ?_⟩
    have w := (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp (g f)).1).1).2
    have b := (mem_filter.mp m).1
    exact (disjoint_left.mp (burn_free s (k+2)) b w)
  exact (card_lt_card strict).trans_le (Nat.le_add_right _ _)

/-- After a missed d step while e is also stationary, every site seeing
d for the first time must see the other adjacent side a or be an orphan. -/
theorem corner95O (side : sides d a e) (md : ¬active s k d)
    (me : ¬active s k e) (me' : ¬active s (k+1) e)
    (mob : active s (k+1) d) (clean : ¬Orphan95O s k d)
    (m : q ∈ burn s (k+2)) (top : height d q = H s (k+2) d) :
    H s (k+1) a + 1 ≤ height a q := by
  have pd : past (burn s (k+1)) d q := by
    intro x mx
    have z : height d x ≤ H s (k+1) d := peak_lb _ mx
    exact z.trans_lt (top.symm ▸ mob)
  have need : past (burn s (k+1)) a q := by
    by_contra bad
    refine clean ⟨q,mem_filter.mpr ⟨m,d,mem_singleton.mpr rfl,pd⟩,
      outsideCost93O (mem_union_left _ (mem_filter.mpr ⟨m,d,mem_univ _,pd⟩)) ?_⟩
    intro i _ onI pi
    have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
    rcases six with rfl|rfl|rfl|rfl|rfl|rfl
    · exact md onI
    · have u := pi origin (origin_burn s (k+1))
      have v := pd origin (origin_burn s (k+1))
      rw [heightFlip94O,heightFlip94O] at u
      omega
    · exact bad pi
    · have side' : sides d e a := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩
        exact Or.inl ⟨rfl,rfl⟩
      exact me' (active_iff.mpr ⟨q,m,sidePast95O side' pd pi⟩)
    · exact me onI
    · exact bad (sidePast95O side pd pi)
  obtain ⟨x,mx,eq⟩ := peak_witness (height a) s (k+1)
  change height a x = H s (k+1) a at eq
  have := need x mx
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Reach95O.lean

```lean
import Corner95O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {k t T : ℕ} {d a e : D} {p q : V}

theorem top95O (m : p ∈ front s t {d}) : height d p = H s (t+1) d ∧
    bit p = ((t:ℤ)+1)%2 := by
  obtain ⟨m,pd⟩ := past_active p m
  refine ⟨le_antisymm (peak_lb _ m) ?_,fresh_bit m (fun z => (lt_irrefl _) (pd p z))⟩
  exact peak_le (past_max _ _ m pd)

theorem span95O (side : sides d a e) (act : active s t d) :
    ∃ p ∈ front s t {d}, ∃ q ∈ front s t {d},
      ((front s t {d}).card:ℤ) ≤ value e p - value e q + 1 := by
  obtain ⟨x,mx,px⟩ := active_iff.mp act
  have pos : (front s t {d}).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,px⟩⟩
  obtain ⟨p,mp,hi⟩ := exists_max_image (front s t {d}) (value e) pos
  obtain ⟨q,mq,lo⟩ := exists_min_image (front s t {d}) (value e) pos
  refine ⟨p,mp,q,mq,?_⟩
  have bound : (front s t {d}).card ≤ (Icc (value e q) (value e p)).card := by
    refine card_le_card_of_injOn (value e) (fun y my => mem_Icc.mpr ⟨lo y my,hi y my⟩) ?_
    intro u mu v mv eq
    have eqh := (top95O mu).1.trans (top95O mv).1.symm
    refine by_point d eqh ?_
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have z := (adjacent_rel d u).2
      have w := (adjacent_rel d v).2
      have cu := (top95O mu).2
      have cv := (top95O mv).2
      have rev : height (right d) u = height (right d) v := by
        unfold height
        rw [cu,cv,eq]
      omega
    exact eq
  have pq := hi q mq
  rw [Int.card_Icc] at bound
  omega

def firstGain95O (r : ℕ) (d : D) : ℤ :=
  if ((r:ℤ)+1)%2 = bonus d then 1 else 0

theorem firstEq95O (m : p ∈ front s t {d}) :
    (if branches p d then (1:ℤ) else 0) = firstGain95O t d := by
  have h := (top95O m).2
  have b : branches p d ↔ ((t:ℤ)+1)%2 = bonus d := by
    unfold branches sgn bonus
    split <;> omega
  unfold firstGain95O
  exact if_congr b rfl rfl

/-- The accumulated misses of the other adjacent side during d's run. -/
noncomputable def misses95O (s : Strategy) (r t : ℕ) (a : D) :=
  (t:ℤ)+1-r+H s r a-H s (t+1) a

theorem reach95O (side : sides d a e) (kt : k+1 ≤ t) (tt : t ≤ T)
    (md : ¬active s k d) (me : ¬active s k e)
    (stop : H s (T+1) e = H s (k+1) e)
    (run : ∀ j, k+1 ≤ j → j ≤ t → active s j d)
    (clean : ¬Orphan95O s k d)
    (m : p ∈ front s t {d})
    (time : (t:ℤ)+1 + H s (T+1) e ≤ (T:ℤ)+height e p) :
    ∀ q ∈ front s t {d}, 2*(value e p - value e q) + misses95O s (k+1) t a ≤
      2*firstGain95O (k+1) d + 2*(rearTotal94O s T:ℤ) := by
  have shift (j : ℕ) (l : k+1 ≤ j) (r : j ≤ T+1) :
      H s j e = H s (T+1) e := by
    have x : H s (k+1) e ≤ H s j e := peak_mono _ _ l
    have y : H s j e ≤ H s (T+1) e := peak_mono _ _ r
    omega
  have br : H s (k+2) d = H s (k+1) d + 1 := by
    have x : H s (k+1) d < H s (k+2) d := run (k+1) le_rfl kt
    have y : H s (k+2) d ≤ H s (k+1) d + 1 := height_change s (k+1) d
    omega
  have room : H s (T+1) e ≤ H s (k+2) d + H s (k+2+1) (opp a) := by
    have hi : H s (k+1) (opp a) ≤ H s (k+2+1) (opp a) := peak_mono _ _ (by omega)
    have angle := angle95O side s (k+1)
    omega
  obtain ⟨x,mx,xh,z⟩ := lateral94O (s:=s) (k:=k+2) (n:=t+1) (t:=T)
    side (by omega) (by omega) (by
      by_cases eq : t=T
      · subst t
        have : height e p ≤ H s (T+1) e := peak_lb _ (past_active p m).1
        omega
      exact (shift _ (by omega) (by omega)).symm)
    room (fun j l r => run j (by omega) (by omega)) (past_active p m).1 (top95O m).1 (by omega)
  have me' : ¬active s (k+1) e := by
    have v : H s (k+1+1) e = H s (T+1) e := shift (k+1+1) (by omega) (by omega)
    unfold active
    omega
  have qx := corner95O side md me me' (run _ le_rfl kt) clean mx xh
  have xi : x ∈ front s (k+1) {d} := by
    refine mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,?_⟩
    intro v mv
    have y : height d v ≤ H s (k+1) d := peak_lb _ mv
    omega
  rw [firstEq95O xi] at z
  intro q mq
  have qt := (top95O mq).1
  have qb : height a q ≤ H s (t+1) a := peak_lb _ (past_active q mq).1
  have full := height_run (s:=s) (d:=d) (show k+1 ≤ t+1 by omega)
    (fun j l r => run j l (by omega))
  have ax := adj95O side x
  have aq := adj95O side q
  unfold misses95O
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Short94.lean

```lean
import Gate94
import Reach95O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}

variable {e : D} {r : ℕ}

/-- If a d-front point cannot reach the stationary e-side in time,
its full size bound simplifies. The start of its run drops out. -/
theorem shortClean94 (g : Gate94 s k t d a e)
    (flat : H s (t+1) e = H s k e) (rk : r ≤ k)
    (run : ∀ j, r ≤ j → j ≤ k → active s j d)
    (short : 2*((front s k {d}).card:ℤ) + misses95O s r k a ≤
        2 + H s (t+1) e + H s r a - H s r d + k - t -
          sgn d * (((k:ℤ)+1)%2)) :
    2*((front s k {d}).card:ℤ) + t - k + H s k d +
      (2*bonus d-1)*(((k:ℤ)+1)%2) ≤ 1 + H s k a + H s k e := by
  have h := height_run rk (fun j x y => run j x y.le)
  have off := g.old.leftOff
  have sg : sgn d = 2*bonus d - 1 := by fin_cases d <;> decide
  rw [sg] at short
  unfold active at off
  unfold misses95O at short
  omega

/-- A test at the four-mover date for the short-time exception at
the eventual triple. All higher terms on the left are costs. -/
theorem shortSkew94 (g : Gate94 s k t d a e)
    (short : 2*((front s k {d}).card:ℤ) + t - k + H s k d +
      (2*bonus d-1)*(((k:ℤ)+1)%2) ≤ 1 + H s k a + H s k e) :
    H s k (opp e) + 2*H s k d + (high s t - 4*(t:ℤ)) +
      2*net94 s k a e + 2*loss94 s k t + 2*bonus d +
      2*(((k:ℤ)+1-bonus d)%2) + (((t:ℤ)+1-bonus a)%2) ≤
      1 + 2*H s k a + H s k e := by
  have upper := gateDelay94 g
  have lower := forkHeight94 g.old
  rw [side_high s k g.old.shape] at lower
  unfold score94 at lower
  unfold span at upper
  rcases (sign_pattern g.old.shape).2.2.2.2.2 with z|z <;>
    rw [z] at short lower ⊢ <;> omega

theorem gateFront94 (g : Gate94 s k t d a e) :
    high s k - 4*(k:ℤ) + 2*(credit s t univ-3) + 2*net94 s k a e +
      3*(((k:ℤ)+1-bonus d)%2) ≤ 2*((front s k {d}).card:ℤ) + 1 := by
  have cost := forkHeight94 g.old
  have floor := g.atK
  omega

theorem netFloor94 (s : Strategy) (k : ℕ) (a e : D) :
    0 ≤ net94 s k a e := by
  have x := tax93 s k a
  have y := tax93 s k e
  have z := sparePos94 s k
  have p := bank93 s k
  unfold net94
  omega

#print axioms shortSkew94
#print axioms gateFront94

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Solo95O.lean

```lean
import Reach95O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k t T : ℕ} {d a e : D} {p q : V}

theorem short95O (side : sides d a e) (kt : k+1 ≤ t)
    (run : ∀ j, k+1 ≤ j → j ≤ t → active s j d)
    (mp : p ∈ front s t {d}) (mq : q ∈ front s t {d})
    (short : (T:ℤ) + height e p < (t:ℤ)+1 + H s (T+1) e) :
    2*(value e p - value e q) + misses95O s (k+1) t a ≤
      H s (T+1) e + H s (k+1) a - H s (k+1) d + t - T -
        sgn d * (((t:ℤ)+1)%2) := by
  obtain ⟨pt,pc⟩ := top95O mp
  obtain ⟨qt,qc⟩ := top95O mq
  have z := coord94O side q
  have ub : height a q ≤ H s (t+1) a := peak_lb _ (past_active q mq).1
  have full := height_run (s:=s) (d:=d) (show k+1 ≤ t+1 by omega)
    (fun j l r => run j l (by omega))
  have diff : 2*(value e p-value e q) = height e p-height e q := by
    unfold height
    rw [pc,qc]
    omega
  unfold height at qt
  rw [qc] at qt
  unfold misses95O
  omega

/-- If d restarts with e frozen and keeps advancing, then each two
misses of a remove a slot from its front. The alternatives are an
uncharged birth, a later outside guard, or insufficient time to reach e. -/
theorem solo95O (side : sides d a e) (kt : k+1 ≤ t) (tt : t ≤ T)
    (md : ¬active s k d) (me : ¬active s k e)
    (stop : H s (T+1) e = H s (k+1) e)
    (run : ∀ j, k+1 ≤ j → j ≤ t → active s j d) :
    Orphan95O s k d ∨
    2*((front s t {d}).card:ℤ) + misses95O s (k+1) t a ≤
      2 + 2*firstGain95O (k+1) d + 2*(rearTotal94O s T:ℤ) ∨
    2*((front s t {d}).card:ℤ) + misses95O s (k+1) t a ≤
      2 + H s (T+1) e + H s (k+1) a - H s (k+1) d + t - T -
        sgn d * (((t:ℤ)+1)%2) := by
  by_cases loose : Orphan95O s k d
  · exact .inl loose
  right
  obtain ⟨p,mp,q,mq,z⟩ := span95O side (run _ kt le_rfl)
  rcases le_or_gt ((t:ℤ)+1 + H s (T+1) e) ((T:ℤ)+height e p) with time|short
  · have x := reach95O side kt tt md me stop run loose mp time q mq
    left
    omega
  · have x := short95O side kt run mp mq short
    right
    omega

theorem orphanBound95O (x : Orphan95O s k d) (kt : k < t) :
    (rearTotal94O s t : ℤ) + 4 ≤ credit s t univ := by
  have z := orphanCost95O x
  have v := sum_le_sum (s:=(range t).erase k) (f:=fun j => (rear94O s j).card)
    (g:=fun j => extra93O s j univ) (fun j _ => rearLe94O s j univ)
  have h := creditTotal93O s t univ
  have f := first_credit s
  unfold rearTotal94O
  unfold totalExtra93O at h
  rw [←add_sum_erase (range t) _ (mem_range.mpr kt)] at h ⊢
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fund96O.lean

```lean
import Solo95O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {k t T : ℕ} {d a e : D} {p q : V}

/-- Cumulative fragmentation and new front charges, excluding guards. -/
def fund96O (s : Strategy) (n : ℕ) : ℤ :=
  (totalExtra93O s n univ : ℤ) - (rearTotal94O s n : ℤ)

theorem fundPos96O (s : Strategy) (n : ℕ) : 0 ≤ fund96O s n := by
  have := rearTotalLe94O s n univ
  unfold fund96O
  omega

theorem fundStep96O (s : Strategy) (t : ℕ) :
    fund96O s (t+1) + (rear94O s t).card =
      fund96O s t + extra93O s t univ := by
  unfold fund96O totalExtra93O rearTotal94O
  rw [sum_range_succ,sum_range_succ]
  omega

theorem fundLe96O (s : Strategy) : Monotone (fund96O s) := by
  apply monotone_nat_of_le_succ
  intro n
  have := fundStep96O s n
  have := rearLe94O s n univ
  omega

theorem fundCredit96O (s : Strategy) (t T : ℕ) (tt : t ≤ T) :
    3 + fund96O s t + (rearTotal94O s T:ℤ) ≤ credit s T univ := by
  have c := creditTotal93O s T univ
  have h := first_credit s
  have w := fundLe96O s tt
  unfold fund96O at *
  omega

/-- Every additional fully assigned parent of d earns one unit of
the non-guard account. -/
theorem fundWins96O (s : Strategy) (t : ℕ) (d : D) (act : active s t d) :
    fund96O s t + (wins93O s t univ d).card ≤
      fund96O s (t+1) + firstGain95O t d := by
  by_cases x : (wins93O s t univ d).Nonempty
  · obtain ⟨p,m⟩ := x
    obtain ⟨_,br,_,all⟩ := mem_filter.mp m
    obtain ⟨y,my,_⟩ := forward_one d p
    obtain ⟨_,_,i,_,pi,_⟩ := mem_filter.mp (all my)
    have mb := (mem_filter.mp (mem_filter.mp m).1).1
    have col := fresh_bit mb (fun h => (lt_irrefl _) (pi p h))
    have eq : ((t:ℤ)+1)%2 = bonus d := by
      unfold branches sgn at br
      unfold bonus
      split <;> split at br <;> omega
    have charge : d ∈ plus s t univ := by
      obtain ⟨x,mx,pd⟩ := active_iff.mp act
      have cx := fresh_bit mx (fun h => (lt_irrefl _) (pd x h))
      refine mem_filter.mpr ⟨mem_univ _,x,mem_filter.mpr ⟨mx,?_⟩⟩
      intro z mz
      have u := pd z mz
      have low := (side d z).2
      unfold height sgn at u
      unfold bonus at eq
      split at eq <;> split at u <;> omega
    have cost : (outside93O s t univ).card + ((wins93O s t univ d).card - 1)
        ≤ extra93O s t univ :=
      Nat.add_le_add_left (single_le_sum (f:=fun j => (wins93O s t univ j).card - 1)
        (fun _ _ => Nat.zero_le _) charge) _
    have u := fundStep96O s t
    have sub : rear94O s t ⊆ outside93O s t univ := by
      intro p w
      obtain ⟨a,b⟩ := mem_sdiff.mp w
      exact mem_sdiff.mpr ⟨mem_union_right _ a,b⟩
    have z := card_le_card sub
    unfold firstGain95O
    rw [if_pos eq]
    omega
  have z := not_nonempty_iff_eq_empty.mp x
  have w : fund96O s t ≤ fund96O s (t+1) := fundLe96O s (Nat.le_succ t)
  rw [z,card_empty]
  unfold firstGain95O
  split <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Child96O.lean

```lean
import Fund96O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {k t : ℕ} {d a e : D} {p q : V}

def children96O (s : Strategy) (t : ℕ) (d : D) :=
  (front s t {d}).biUnion fun p => forward p d

theorem childSub96O (act : active s t d) :
    front s (t+1) {d} ⊆ children96O s t d := by
  intro p mp
  obtain ⟨m,pd⟩ := past_active p mp
  obtain ⟨x,mx,xh⟩ := peak_witness (height d) s (t+1)
  change height d x = H s (t+1) d at xh
  have high : H s (t+1) d < height d p := xh ▸ pd x mx
  obtain ⟨q,mq,pq,qh⟩ := parent94O m high
  refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mq,d,mem_singleton.mpr rfl,?_⟩,
    mem_filter.mpr ⟨pq,by omega⟩⟩
  intro y my
  have z : height d y ≤ H s t d := peak_lb _ my
  unfold active at act
  omega

theorem childAward96O (s : Strategy) (t : ℕ) (d : D) :
    children96O s t d ⊆ awarded93O s t {d} := by
  intro y my
  obtain ⟨p,fp,yp⟩ := mem_biUnion.mp my
  obtain ⟨mp,pd⟩ := past_active p fp
  obtain ⟨top,old⟩ := past_forward mp pd yp
  obtain ⟨q,fq,lo⟩ := exists_min_image ((burn s (t+1)).filter fun x => y ∈ nbrs x)
    rank ⟨p,mem_filter.mpr ⟨mp,(mem_filter.mp yp).1⟩⟩
  obtain ⟨mq,yq⟩ := mem_filter.mp fq
  have qd : past (burn s t) d q := by
    intro x mx
    rw [old q mq yq]
    exact pd x mx
  exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mq,d,mem_singleton.mpr rfl,qd⟩,
    mem_filter.mpr ⟨yq,fun x xm xy => lo x (mem_filter.mpr ⟨xm,xy⟩),
      d,mem_singleton.mpr rfl,qd,top⟩⟩

theorem forwardCap96O (m : p ∈ front s t {d}) :
    (forward p d).card ≤ 2 := by
  obtain ⟨mb,pd⟩ := past_active p m
  obtain ⟨x,mx,xh⟩ := peak_witness (height d) s t
  change height d x = H s t d at xh
  have hi : H s t d < height d p := xh ▸ pd x mx
  obtain ⟨q,mq,pq,hq⟩ := parent94O mb hi
  have sub : forward p d ⊂ nbrs p := by
    refine ⟨filter_subset _ _,fun r => ?_⟩
    have z := (mem_filter.mp (r (reverse_nbr pq))).2
    omega
  have w := card_lt_card sub
  rw [three] at w
  omega

theorem forwardBranches96O (many : 2 ≤ (forward p d).card) : branches p d := by
  by_contra nb
  obtain ⟨x,mx,y,my,ne⟩ := one_lt_card.mp many
  obtain ⟨px,hx⟩ := mem_filter.mp mx
  obtain ⟨py,hy⟩ := mem_filter.mp my
  have sx : height d x = height d p + 1 := by have := (local_step d px).1; omega
  have sy : height d y = height d p + 1 := by have := (local_step d py).1; omega
  have s : sides d (right d) (left d) := Or.inr ⟨rfl,rfl⟩
  have xx := straight94O s px nb sx
  have yy := straight94O s py nb sy
  have vx := (adjacent_rel d x).2
  have vy := (adjacent_rel d y).2
  exact ne (by_point d (sx.trans sy.symm) (by omega))

theorem localCap96O (m : p ∈ front s t {d}) :
    (award {d} (burn s t) (burn s (t+1)) p).card ≤
      1 + if p ∈ wins93O s t univ d then 1 else 0 := by
  have sub : award {d} (burn s t) (burn s (t+1)) p ⊆ forward p d := by
    intro q mq
    obtain ⟨pq,_,i,id',_,pastq⟩ := mem_filter.mp mq
    rw [mem_singleton.mp id'] at pastq
    exact mem_filter.mpr ⟨pq,pastq p (past_active p m).1⟩
  have le := card_le_card sub
  have c := forwardCap96O m
  split
  · omega
  rename_i h
  by_contra! bad
  have eq := eq_of_subset_of_card_le sub (by omega)
  have br := forwardBranches96O (show 2 ≤ (forward p d).card by omega)
  obtain ⟨mp,pd⟩ := past_active p m
  have positive : 0 < value d p := by
    have w := pd origin (origin_burn s t)
    rw [(origin_val d).2] at w
    unfold height at w
    rcases br with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at w <;> omega
  refine h (mem_filter.mpr ⟨mem_filter.mpr ⟨mp,d,mem_univ _,pd⟩,br,positive,?_⟩)
  rw [←eq]
  intro q mq
  obtain ⟨a,b,i,_,f,r⟩ := mem_filter.mp mq
  exact mem_filter.mpr ⟨a,b,i,mem_univ _,f,r⟩

theorem childrenCap96O (s : Strategy) (t : ℕ) (d : D) :
    (children96O s t d).card ≤ (front s t {d}).card + (wins93O s t univ d).card := by
  let W := wins93O s t univ d
  let F := front s t {d}
  have z : ∑ p ∈ F, (if p ∈ W then (1:ℕ) else 0) ≤ W.card := by
    rw [←sum_filter]
    simpa using card_le_card (show F.filter (· ∈ W) ⊆ W from fun _ h => (mem_filter.mp h).2)
  apply le_trans (card_le_card (childAward96O s t d))
  unfold awarded93O
  refine card_biUnion_le.trans (le_trans ?_ (Nat.add_le_add_left z _))
  rw [card_eq_sum_ones (front s t {d}),←sum_add_distrib]
  exact sum_le_sum fun _ h => localCap96O h

theorem childFund96O (onD : active s t d) :
    ((children96O s t d).card:ℤ) + fund96O s t ≤
      ((front s t {d}).card:ℤ) + fund96O s (t+1) + firstGain95O t d := by
  have lo := childrenCap96O s t d
  have hi := fundWins96O s t d onD
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Birth96O.lean

```lean
import Child96O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k t : ℕ} {d a e : D} {p q : V}

theorem meet96O (side : sides d a e) (m : p ∈ front s t {d}) (n : q ∈ front s t {d})
    (mp : H s t a < height a p) (nq : H s t a < height a q) : p=q := by
  have z := height_change s t a
  have x : height a p ≤ H s (t+1) a := peak_lb _ (past_active p m).1
  have y : height a q ≤ H s (t+1) a := peak_lb _ (past_active q n).1
  have eq : height a p = height a q := by omega
  obtain ⟨dp,bp⟩ := top95O m
  obtain ⟨dq,bq⟩ := top95O n
  refine by_point d (dp.trans dq.symm) ?_
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold height at eq
    rw [bp,bq] at eq
    omega
  · have u := (adjacent_rel d p).2
    have v := (adjacent_rel d q).2
    omega

theorem alone96O (side : sides d a e) (md : ¬active s k d)
    (me : ¬active s k e) (me' : ¬active s (k+1) e)
    (m : q ∈ front s (k+1) {d}) (small : height a q ≤ H s (k+1) a) :
    q ∈ outside93O s k univ := by
  obtain ⟨mb,pd⟩ := past_active q m
  have bad : ¬ past (burn s (k+1)) a q := by
    obtain ⟨x,mx,hx⟩ := peak_witness (height a) s (k+1)
    change height a x = H s (k+1) a at hx
    intro g
    have := g x mx
    omega
  refine outsideCost93O (mem_union_left _ (mem_filter.mpr ⟨mb,d,mem_univ _,pd⟩)) ?_
  intro i _ onI pi
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact md onI
  · have u := pi origin (origin_burn s (k+1))
    have v := pd origin (origin_burn s (k+1))
    rw [heightFlip94O,heightFlip94O] at u
    omega
  · exact bad pi
  · have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    exact me' (active_iff.mpr ⟨q,mb,sidePast95O side' pd pi⟩)
  · exact me onI
  · exact bad (sidePast95O side pd pi)

/-- All but at most one site at this restart are paid births, counted
separately from guard charges. -/
theorem birth96O (side : sides d a e) (md : ¬active s k d)
    (me : ¬active s k e) (me' : ¬active s (k+1) e) :
    ((front s (k+1) {d}).card:ℤ) + fund96O s k ≤ 1 + fund96O s (k+1) := by
  let G := (front s (k+1) {d}).filter fun q => H s (k+1) a < height a q
  have small : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨m,x⟩ := mem_filter.mp mp
    obtain ⟨n,z⟩ := mem_filter.mp mq
    exact meet96O side m n x z
  have sub : front s (k+1) {d} ∪ rear94O s k ⊆ G ∪ outside93O s k univ := by
    intro q mq
    rcases mem_union.mp mq with g|f
    · rcases lt_or_ge (H s (k+1) a) (height a q) with p|p
      · exact mem_union_left _ (mem_filter.mpr ⟨g,p⟩)
      exact mem_union_right _ (alone96O side md me me' g p)
    obtain ⟨fresh,p⟩ := mem_sdiff.mp f
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ fresh,p⟩)
  have dis : Disjoint (front s (k+1) {d}) (rear94O s k) := by
    refine disjoint_left.mpr fun q m h => ?_
    have w := (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).2
    exact disjoint_left.mp (burn_free s (k+2)) (past_active q m).1 w
  have size := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at size
  have z := fundStep96O s k
  unfold extra93O at z
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Growth96O.lean

```lean
import Birth96O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k t : ℕ} {d a e : D} {p q : V}

def Apex96O (s : Strategy) (t : ℕ) (d e : D) (p : V) :=
  p ∈ front s t {d} ∧ ∀ x ∈ front s t {d}, height e x ≤ height e p

theorem apexExists96O (e : D) (onD : active s t d) : ∃ p, Apex96O s t d e p := by
  obtain ⟨x,mx,f⟩ := active_iff.mp onD
  exact exists_max_image (front s t {d}) (height e)
    ⟨x,mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,f⟩⟩

theorem ray96O (side : sides d a e) (p : V) :
    ∃ y ∈ forward p d, height e y = height e p + 1 := by
  suffices v : ∃ y ∈ nbrs p, height d p < height d y ∧ height e y = height e p + 1 by
    obtain ⟨y,my,h,e⟩ := v
    exact ⟨y,mem_filter.mpr ⟨my,h⟩,e⟩
  rcases p with ⟨x,y,b⟩
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases b <;>
    simp [nbrs,value,height,sgn,left,right,X,Y,Z,bit] <;> omega

theorem gainsPair96O (d : D) (t : ℕ) :
    firstGain95O t d + firstGain95O (t+1) d = 1 := by
  have eq : bonus d = 0 ∨ bonus d = 1 := by fin_cases d <;> decide
  unfold firstGain95O
  split <;> split <;> omega

theorem one96O (onD : active s t d) :
    ((front s (t+1) {d}).card:ℤ) + fund96O s t ≤
      (front s t {d}).card + fund96O s (t+1) + firstGain95O t d := by
  have x := card_le_card (childSub96O onD)
  have y := childFund96O onD
  omega

theorem two96O (onD : active s t d) (next : active s (t+1) d) :
    ((front s (t+2) {d}).card:ℤ) + fund96O s t ≤
      (front s t {d}).card + fund96O s (t+2) + 1 := by
  have x := one96O onD
  have y : ((front s (t+2) {d}).card:ℤ) + fund96O s (t+1) ≤
      (front s (t+1) {d}).card + fund96O s (t+2) + firstGain95O (t+1) d := one96O next
  have z := gainsPair96O d t
  omega

/-- Unless the highest e-coordinate grows, a predicted child is
absent at one of the two steps. This cancels the uncharged unit. -/
theorem quiet96O (side : sides d a e) (onD : active s t d) (next : active s (t+1) d)
    (z : Apex96O s (t+2) d e p) (m : q ∈ front s t {d}) (win : height e p ≤ height e q) :
    ((front s (t+2) {d}).card:ℤ) + fund96O s t ≤
      (front s t {d}).card + fund96O s (t+2) := by
  have x := childFund96O onD
  have y : ((children96O s (t+1) d).card:ℤ) + fund96O s (t+1) ≤
      (front s (t+1) {d}).card + fund96O s (t+2) + firstGain95O (t+1) d := childFund96O next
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

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair96O.lean

```lean
import Growth96O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n T : ℕ} {d a e : D} {p q : V}

theorem previous96O (onD : active s n d) (fp : Apex96O s (n+1) d e p)
    (fq : Apex96O s n d e q) :
    height e p ≤ height e q + 1 ∧ value d q ≤ value d p := by
  obtain ⟨x,mx,fx⟩ := mem_biUnion.mp (childSub96O onD fp.1)
  have z := (local_step e (mem_filter.mp fx).1).1
  have w := fq.2 x mx
  have high := (past_active p fp.1).2 q (past_active q fq.1).1
  have dx := bitdiff d p
  have dy := bitdiff d q
  unfold height at high
  omega

/-- Two steps from one nonbranching front to the next. If the upper
endpoint moves toward e, strip94O charges an additional guard. If it
does not move, quiet96O accounts for the missing predicted child. -/
theorem pairCost96O (side : sides d a e) (on0 : active s n d)
    (on1 : active s (n+1) d) (on2 : active s (n+2) d) (late : n+2 ≤ T)
    (flat : H s (T+1) e = H s n e)
    (z : Apex96O s (n+2) d e p) (m : Apex96O s n d e q)
    (nb : ¬ branches p d)
    (time : (n:ℤ)+3+H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s (n+2) {d}).card:ℤ) + fund96O s n + before94O s T d (value d q) ≤
      (front s n {d}).card + fund96O s (n+2) + before94O s T d (value d p) := by
  have up : height d p = H s (n+1) d + 2 := by
    have h : height d p = H s (n+3) d := (top95O z.1).1
    have a : H s (n+2) d ≤ H s (n+1) d + 1 := height_change s (n+1) d
    have b : H s (n+3) d ≤ H s (n+2) d + 1 := height_change s (n+2) d
    change H s (n+1) d < H s (n+2) d at on1
    change H s (n+2) d < H s (n+3) d at on2
    omega
  have old := (top95O m.1).1
  have v := (older94O (show height d p = height d q + 2 by omega) e).2.1
  have bill := beforeStep94O s T d (show value d q < value d p by omega)
  by_cases le : height e p ≤ height e q
  · have small := quiet96O side on0 on1 z m.1 le
    omega
  have no : ¬∃ x ∈ burn s (n+1), height d x = H s (n+1) d ∧ height e p ≤ height e x := by
    rintro ⟨x,mx,xh,xe⟩
    refine le (xe.trans (m.2 x (mem_filter.mpr ⟨mx,d,mem_singleton.mpr rfl,?_⟩)))
    intro y my
    have u : height d y ≤ H s n d := peak_lb _ my
    unfold active at on0
    omega
  have w := fromEdge94O side (past_active p z.1).1 up nb no
  have room : H s (T+1) e + 1 ≤ 2 * value d p + H s (n+1+1) (opp a) := by
    have g := angle95O side s n
    have j : H s n (opp a) ≤ H s (n+1+1) (opp a) := peak_mono _ _ (by omega)
    have c := bitdiff d p
    unfold height at up
    unfold active at on0
    omega
  have flat' : H s (T+1) e = H s (n+1+1) e := by
    have l : H s n e ≤ H s (n+1+1) e := peak_mono _ _ (by omega)
    have r : H s (n+1+1) e ≤ H s (T+1) e := peak_mono _ _ (by omega)
    omega
  have paid := bill.2 (strip94O side w flat' room (by omega))
  have raw := two96O on0 on1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series96O.lean

```lean
import Pair96O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {k t T : ℕ} {d a e : D} {p : V}

theorem series96O (side : sides d a e) (kt : k+1 ≤ t) (tt : t ≤ T)
    (md : ¬active s k d) (me : ¬active s k e)
    (stop : H s (T+1) e = H s (k+1) e)
    (run : ∀ j, k+1 ≤ j → j ≤ t → active s j d)
    (m : Apex96O s t d e p)
    (time : (t:ℤ)+1 + H s (T+1) e ≤ (T:ℤ)+height e p) :
    ((front s t {d}).card:ℤ) + fund96O s k ≤ 1 + firstGain95O (k+1) d +
      fund96O s t + before94O s T d (value d p) := by
  have off : ¬active s (k+1) e := by
    have lo : H s (k+1+1) e ≤ H s (T+1) e := peak_mono _ _ (by omega)
    unfold active
    omega
  have first := birth96O side md me off
  have pos : 0 ≤ firstGain95O (k+1) d := by unfold firstGain95O; split <;> omega
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases init : t = k+1
    · subst t
      omega
    cases t with
    | zero => omega
    | succ u =>
      have ku : k+1 ≤ u := by omega
      have onU := run _ ku (by omega)
      have onS := run (u+1) kt le_rfl
      have onestep := one96O onU
      by_cases twice : u = k+1
      · subst u
        omega
      obtain ⟨q,mq⟩ := apexExists96O e onU
      obtain ⟨h1,v1⟩ := previous96O onU m mq
      have qt : (u:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e q := by omega
      by_cases br : branches p d
      · have c := firstEq95O m.1
        rw [if_pos br] at c
        have z := gainsPair96O d u
        have b : before94O s T d (value d q) ≤ before94O s T d (value d p) := by
          rcases v1.eq_or_lt with w|w
          · rw [w]
          exact (beforeStep94O s T d w).1
        have prev := ih u (by omega) ku (by omega)
          (fun j l r => run j l (by omega)) mq qt
        omega
      cases u with
      | zero => omega
      | succ n =>
        have kn : k+1 ≤ n := by omega
        have onN := run _ kn (by omega)
        obtain ⟨x,mx⟩ := apexExists96O e onN
        have prev := (previous96O onN mq mx).1
        have xt : (n:ℤ)+1+H s (T+1) e ≤ (T:ℤ)+height e x := by omega
        have ret := ih n (by omega) kn (by omega)
          (fun j l r => run j l (by omega)) mx xt
        have flat : H s (T+1) e = H s n e := by
          have lo : H s (k+1) e ≤ H s n e := peak_mono _ _ kn
          have hi : H s n e ≤ H s (T+1) e := peak_mono _ _ (by omega)
          omega
        have pay := pairCost96O side onN onU onS tt flat m mx br (by omega)
        change ((front s (n+2) {d}).card:ℤ) + fund96O s k ≤
          1 + firstGain95O (k+1) d + fund96O s (n+2) + before94O s T d (value d p)
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Solo96O.lean

```lean
import Series96O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k t T : ℕ} {d a e : D}

/-- Capacity after a restart beside a fixed supporting line. The extra
sites may come from a fragmented front or from a late guard, and both
are charged once in the global account. The final alternative says the
lateral path would not yet have had enough time to reach e. -/
theorem charged96O (side : sides d a e) (kt : k+1 ≤ t) (tt : t ≤ T)
    (md : ¬active s k d) (me : ¬active s k e)
    (stop : H s (T+1) e = H s (k+1) e)
    (run : ∀ j, k+1 ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) + fund96O s k ≤
      1 + firstGain95O (k+1) d + credit s T univ - 3 ∨
    2*((front s t {d}).card:ℤ) + misses95O s (k+1) t a ≤
      2 + H s (T+1) e + H s (k+1) a - H s (k+1) d + t - T -
        sgn d * (((t:ℤ)+1)%2) := by
  obtain ⟨p,mp⟩ := apexExists96O e (run _ kt le_rfl)
  rcases le_or_gt ((t:ℤ)+1 + H s (T+1) e) ((T:ℤ)+height e p) with time|short
  · have bill := series96O side kt tt md me stop run mp time
    have ub : before94O s T d (value d p) ≤ (spent94O s T d).card :=
      card_le_card (filter_subset _ _)
    have room := spentCount94O s T d
    have paid := fundCredit96O s t T tt
    left
    omega
  · obtain ⟨x,mx,q,mq,z⟩ := span95O side (run _ kt le_rfl)
    have low := mp.2 x mx
    have bound := short95O (T:=T) side kt run mx mq (by omega)
    right
    omega

theorem solo96O (side : sides d a e) (kt : k+1 ≤ t) (tt : t ≤ T)
    (md : ¬active s k d) (me : ¬active s k e)
    (stop : H s (T+1) e = H s (k+1) e)
    (run : ∀ j, k+1 ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ 1 + firstGain95O (k+1) d + credit s T univ - 3 ∨
    2*((front s t {d}).card:ℤ) + misses95O s (k+1) t a ≤
      2 + H s (T+1) e + H s (k+1) a - H s (k+1) d + t - T -
        sgn d * (((t:ℤ)+1)%2) := by
  have pos := fundPos96O s k
  exact (charged96O side kt tt md me stop run).imp_left (fun _ => by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price95.lean

```lean
import Short94
import Solo96O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- A restart at r+1 followed by a stationary e leaves only two
possibilities. Either the accumulated costs are bounded by a small
absolute constant, or the time obstruction forces a skew at k. -/
theorem price95 (g : Gate94 s k t d a e) (rk : r+1 ≤ k)
    (md : ¬active s r d) (me : ¬active s r e)
    (stop : H s (t+1) e = H s (r+1) e)
    (run : ∀ j, r+1 ≤ j → j ≤ k → active s j d) :
    high s k - 4*(k:ℤ) + 2*net94 s k a e + 2*fund96O s r +
      3*(((k:ℤ)+1-bonus d)%2) ≤ 3 + 2*firstGain95O (r+1) d ∨
    H s k (opp e) + 2*H s k d + (high s t - 4*(t:ℤ)) +
      2*net94 s k a e + 2*loss94 s k t + 2*bonus d +
      2*(((k:ℤ)+1-bonus d)%2) + (((t:ℤ)+1-bonus a)%2) ≤
      1 + 2*H s k a + H s k e := by
  have kt := g.gap
  rcases charged96O g.old.shape rk (by omega : k ≤ t) md me stop run with bill|short
  · have z := gateFront94 g
    left
    omega
  have flat : H s (t+1) e = H s k e := by
    have x := height_mono s e rk
    have y := height_mono s e (show k ≤ t+1 by omega)
    omega
  exact .inr (shortSkew94 g (shortClean94 g flat rk run short))

#print axioms price95


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Account97O.lean

```lean
import Solo96O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {k r t T : ℕ} {d a e : D} {p : V} {S : Finset D}

def outCount97O (s : Strategy) (t : ℕ) (S : Finset D) :=
  ∑ k ∈ range t, (outside93O s k S).card

noncomputable def net97O (s : Strategy) (t : ℕ) (S : Finset D) :=
  credit s t S - outCount97O s t S

theorem netStep97O (s : Strategy) (t : ℕ) (S : Finset D) :
    net97O s t S + (extra93O s t S:ℤ) ≤
      net97O s (t+1) S + (outside93O s t S).card := by
  have z := extraStep93O s t S
  unfold net97O outCount97O
  rw [sum_range_succ]
  omega

theorem netMono97O (s : Strategy) (S : Finset D) : Monotone fun n => net97O s n S := by
  apply monotone_nat_of_le_succ
  intro n
  change net97O s n S ≤ net97O s (n+1) S
  have z := netStep97O s n S
  unfold extra93O at z
  omega

theorem fundWins97O (act : active s t d) (ds : d ∈ S) :
    net97O s t S + (wins93O s t S d).card ≤
      net97O s (t+1) S + firstGain95O t d := by
  by_cases x : (wins93O s t S d).Nonempty
  · obtain ⟨p,m⟩ := x
    obtain ⟨_,br,_,all⟩ := mem_filter.mp m
    obtain ⟨y,my,_⟩ := forward_one d p
    obtain ⟨_,_,i,_,pi,_⟩ := mem_filter.mp (all my)
    have mb := (mem_filter.mp (mem_filter.mp m).1).1
    have col := fresh_bit mb (fun h => (lt_irrefl _) (pi p h))
    have eq : ((t:ℤ)+1)%2 = bonus d := by
      unfold branches sgn at br
      unfold bonus
      split <;> split at br <;> omega
    have charge : d ∈ plus s t S := by
      obtain ⟨x,mx,pd⟩ := active_iff.mp act
      have cx := fresh_bit mx (fun h => (lt_irrefl _) (pd x h))
      refine mem_filter.mpr ⟨ds,x,mem_filter.mpr ⟨mx,?_⟩⟩
      intro z mz
      have u := pd z mz
      have low := (side d z).2
      unfold height sgn at u
      unfold bonus at eq
      split at eq <;> split at u <;> omega
    have cost : (outside93O s t S).card + ((wins93O s t S d).card - 1)
        ≤ extra93O s t S :=
      Nat.add_le_add_left (single_le_sum (f:=fun j => (wins93O s t S j).card - 1)
        (fun _ _ => Nat.zero_le _) charge) _
    have y := netStep97O s t S
    unfold firstGain95O
    rw [if_pos eq]
    omega
  have z := not_nonempty_iff_eq_empty.mp x
  have w : net97O s t S ≤ net97O s (t+1) S := netMono97O s S (Nat.le_succ t)
  rw [z,card_empty]
  unfold firstGain95O
  split <;> omega

/-- On an active side the restricted assignment still receives
every forward child assigned to a fully winning d parent. -/
theorem localCap97O (m : p ∈ front s t {d}) (ds : d ∈ S) :
    (award {d} (burn s t) (burn s (t+1)) p).card ≤
      1 + if p ∈ wins93O s t S d then 1 else 0 := by
  have z := localCap96O m
  split
  · split at z <;> omega
  rename_i bad
  split at z
  · rename_i won
    obtain ⟨_,br,pos,all⟩ := mem_filter.mp won
    obtain ⟨mp,pd⟩ := past_active p m
    exfalso
    refine bad (mem_filter.mpr ⟨mem_filter.mpr ⟨mp,d,ds,pd⟩,br,pos,?_⟩)
    intro q mq
    obtain ⟨a,b,_⟩ := mem_filter.mp (all mq)
    exact mem_filter.mpr ⟨a,b,d,ds,pd,(past_forward mp pd mq).1⟩
  exact z

theorem childNet97O (act : active s t d) (ds : d ∈ S) :
    ((children96O s t d).card:ℤ) + net97O s t S ≤
      ((front s t {d}).card:ℤ) + net97O s (t+1) S + firstGain95O t d := by
  have low : (children96O s t d).card ≤ (front s t {d}).card + (wins93O s t S d).card := by
    let W := wins93O s t S d
    let F := front s t {d}
    have z : ∑ p ∈ F, (if p ∈ W then (1:ℕ) else 0) ≤ W.card := by
      rw [←sum_filter]
      simpa using card_le_card (show F.filter (· ∈ W) ⊆ W from fun _ h => (mem_filter.mp h).2)
    apply le_trans (card_le_card (childAward96O s t d))
    unfold awarded93O
    refine card_biUnion_le.trans (le_trans ?_ (Nat.add_le_add_left z _))
    rw [card_eq_sum_ones (front s t {d}),←sum_add_distrib]
    exact sum_le_sum fun _ h => localCap97O h ds
  have z := fundWins97O act ds
  omega

def spent97O (s : Strategy) (r T : ℕ) (S : Finset D) (d : D) :=
  ((range T \ range r).biUnion fun j => outside93O s j S).image (value d)

def before97O (s : Strategy) (r T : ℕ) (S : Finset D) (d : D) (v : ℤ) :=
  ((spent97O s r T S d).filter fun i => i ≤ v).card

theorem beforeStep97O (s : Strategy) (r T : ℕ) (S : Finset D) (d : D)
    {x y : ℤ} (lt : x < y) :
    before97O s r T S d x ≤ before97O s r T S d y ∧
    (y ∈ spent97O s r T S d → before97O s r T S d x < before97O s r T S d y) := by
  have sub : (spent97O s r T S d).filter (fun i => i ≤ x) ⊆
      (spent97O s r T S d).filter (fun i => i ≤ y) := by
    intro i mi
    obtain ⟨m,v⟩ := mem_filter.mp mi
    exact mem_filter.mpr ⟨m,v.trans lt.le⟩
  refine ⟨card_le_card sub,fun m => card_lt_card ⟨sub,?_⟩⟩
  intro rev
  have z := (mem_filter.mp (rev (mem_filter.mpr ⟨m,le_refl _⟩))).2
  omega

theorem entry97O (s : Strategy) (rt : r ≤ t) (tt : t ≤ T) (S : Finset D) (d : D) (v : ℤ) :
    net97O s t S + before97O s r T S d v - net97O s r S ≤
      credit s T S - credit s r S := by
  have u : before97O s r T S d v ≤ (spent97O s r T S d).card := card_le_card (filter_subset _ _)
  have amount : (spent97O s r T S d).card ≤
      ∑ j ∈ range T \ range r, (outside93O s j S).card := card_image_le.trans card_biUnion_le
  have z := sum_sdiff (range_mono (rt.trans tt)) (f:=fun j => (outside93O s j S).card)
  have x : net97O s t S ≤ net97O s T S := netMono97O s S tt
  unfold net97O outCount97O at x ⊢
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Shadow97O.lean

```lean
import Account97O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t k j u : ℕ} {d a e : D} {p q : V} {S : Finset D}

/-- A guard in this strip cannot be assigned to any advancing parent
once the two steps have passed. -/
theorem stripBill97O (h : sides d a e) (w : Edge94O s k d a p)
    (kj : k+1 ≤ j) (jt : j < t) (rk : r ≤ k+1) (es : e ∉ S)
    (room : H s (t+1) e + 1 ≤ 2*value d p + H s (k+1) (opp a) ∨ opp a ∉ S)
    (same : value d q = value d p)
    (more : height e p < height e q) (stop : height e q ≤ H s (t+1) e + 1)
    (fresh : q ∈ seen s (j+1) \ seen s j) :
    value d p ∈ spent97O s r t S d := by
  apply mem_image.mpr
  refine ⟨q,mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_range.mpr jt,fun h => by have := mem_range.mp h; omega⟩,?_⟩,same⟩
  refine outsideCost93O (mem_union_right _ fresh) ?_
  intro i mi _ older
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
  · have z := room.resolve_right (fun bad => bad mi)
    have u1 : H s (k+1) (opp a) ≤ H s (j+1) (opp a) := peak_mono _ _ (by omega)
    have a1 := coord94O h q
    rw [heightFlip94O] at above
    omega
  · exact es mi
  · have ub : height (opp e) p ≤ H s (j+1) (opp e) := peak_lb _ m
    rw [heightFlip94O] at above ub
    omega

/-- A sideways walk with e omitted from the assignment. The neighbouring
side e may move during this interval. -/
theorem strip97O (h : sides d a e) (w : Edge94O s k d a p)
    (rk : r ≤ k+1) (es : e ∉ S)
    (room : H s (t+1) e + 1 ≤ 2*value d p + H s (k+1) (opp a) ∨ opp a ∉ S)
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
      exact debt (stripBill97O h w kj (by omega) rk es room same more (by omega) fresh)
  let v := (H s (t+1) e + 1 + ((k:ℤ)+2) - height e p).toNat
  have eq : (v:ℤ) = H s (t+1) e + 1 + ((k:ℤ)+2) - height e p := by unfold v; omega
  have vt : v ≤ t+1 := by omega
  obtain ⟨y,my,_,ey⟩ := along v (by omega) vt (by omega)
  have lb : height e y ≤ H s (t+1) e := peak_lb _ (burn_mono s vt my)
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Growth97O.lean

```lean
import Shadow97O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t n T : ℕ} {d a e : D} {p q : V} {S : Finset D}

theorem one97O (ds : d ∈ S) (onD : active s t d) :
    ((front s (t+1) {d}).card:ℤ) + net97O s t S ≤
      (front s t {d}).card + net97O s (t+1) S + firstGain95O t d := by
  have x := card_le_card (childSub96O onD)
  have y := childNet97O onD ds
  omega

theorem two97O (ds : d ∈ S) (onD : active s t d) (next : active s (t+1) d) :
    ((front s (t+2) {d}).card:ℤ) + net97O s t S ≤
      (front s t {d}).card + net97O s (t+2) S + 1 := by
  have x := one97O ds onD
  have y : ((front s (t+2) {d}).card:ℤ) + net97O s (t+1) S ≤
      (front s (t+1) {d}).card + net97O s (t+2) S + firstGain95O (t+1) d := one97O ds next
  have z := gainsPair96O d t
  omega

/-- Unless the highest e-coordinate grows, a predicted child is
absent at one of the two steps. This cancels the uncharged unit. -/
theorem quiet97O (side : sides d a e) (ds : d ∈ S) (onD : active s t d) (next : active s (t+1) d)
    (z : Apex96O s (t+2) d e p) (m : q ∈ front s t {d}) (win : height e p ≤ height e q) :
    ((front s (t+2) {d}).card:ℤ) + net97O s t S ≤
      (front s t {d}).card + net97O s (t+2) S := by
  have x := childNet97O onD ds
  have y : ((children96O s (t+1) d).card:ℤ) + net97O s (t+1) S ≤
      (front s (t+1) {d}).card + net97O s (t+2) S + firstGain95O (t+1) d := childNet97O next ds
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
endpoint moves toward e, strip97O charges an additional guard. If it
does not move, quiet97O accounts for the missing predicted child. -/
theorem pairCost97O (side : sides d a e) (on0 : active s n d)
    (on1 : active s (n+1) d) (on2 : active s (n+2) d) (late : n+2 ≤ T)
    (rn : r ≤ n) (ds : d ∈ S) (es : e ∉ S)
    (width : H s (T+1) e ≤ H s (r+1) d + H s (r+2) (opp a) + bonus d ∨ opp a ∉ S)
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
  have room : H s (T+1) e + 1 ≤ 2 * value d p + H s (n+1+1) (opp a) ∨ opp a ∉ S := by
    rcases width with h|h
    · left
      have j : H s (r+2) (opp a) ≤ H s (n+1+1) (opp a) := peak_mono _ _ (by omega)
      have g : H s (r+1) d ≤ H s (n+1) d := peak_mono _ _ (by omega)
      have c := (Front.side d p).2
      unfold height sgn at up
      unfold bonus at h
      unfold branches sgn at nb
      split at up <;> split at h <;> split at nb <;> omega
    exact Or.inr h
  have paid := bill.2 (strip97O side w (by omega) es room (by omega) (by omega))
  have raw := two97O ds on0 on1
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Series97O.lean

```lean
import Growth97O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
attribute [local instance] branchDec93O
variable {s : Strategy} {r t T : ℕ} {d a e : D} {p : V} {S : Finset D}

theorem series97O (side : sides d a e) (kt : r ≤ t) (tt : t ≤ T)
    (ds : d ∈ S) (es : e ∉ S)
    (width : H s (T+1) e ≤ H s (r+1) d + H s (r+2) (opp a) + bonus d ∨ opp a ∉ S)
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
        have pay := pairCost97O side onN onU onS tt kn ds es width m mx br (by omega)
        change ((front s (n+2) {d}).card:ℤ) + net97O s r S ≤
          (front s r {d}).card + firstGain95O r d + net97O s (n+2) S +
          before97O s r T S d (value d p)
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Datum97O.lean

```lean
import Series97O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k r t T : ℕ} {d a e : D} {p q : V} {S : Finset D}

def Short97O (s : Strategy) (t T : ℕ) (d a e : D) : Prop :=
  2*((front s t {d}).card:ℤ) ≤
    2 + H s (T+1) e + H s (t+1) a - H s (t+1) d + t - T -
      sgn d * (((t:ℤ)+1)%2)

theorem short97O (side : sides d a e) (top : Apex96O s t d e p)
    (short : (T:ℤ) + height e p < (t:ℤ)+1 + H s (T+1) e) :
    Short97O s t T d a e := by
  have act : active s t d :=
    active_iff.mpr ⟨p,(past_active p top.1).1,(past_active p top.1).2⟩
  obtain ⟨x,mx,y,my,z⟩ := span95O side act
  have lo := top.2 x mx
  obtain ⟨_,cx⟩ := top95O mx
  obtain ⟨dy,cy⟩ := top95O my
  have w := coord94O side y
  have ub : height a y ≤ H s (t+1) a := peak_lb _ (past_active y my).1
  have diff : 2*(value e x-value e y) = height e x-height e y := by
    unfold height
    rw [cx,cy]
    omega
  unfold height at dy
  rw [cy] at dy
  unfold Short97O
  omega

theorem shortForm97O (rt : r ≤ t)
    (run : ∀ j, r ≤ j → j ≤ t → active s j d)
    (short : Short97O s t T d a e) :
    2*((front s t {d}).card:ℤ) + misses95O s r t a ≤
      2 + H s (T+1) e + H s r a - H s r d + t - T -
        sgn d * (((t:ℤ)+1)%2) := by
  have full := height_run (s:=s) (d:=d) (show r ≤ t+1 by omega)
    (fun j l r => run j l (by omega))
  unfold Short97O at short
  unfold misses95O
  omega

/-- An arbitrary starting datum from the current run. Only the charged
set S has to exclude the lateral direction e, which may keep moving. -/
theorem datum97O (side : sides d a e) (rt : r ≤ t) (tt : t ≤ T)
    (ds : d ∈ S) (es : e ∉ S)
    (width : H s (T+1) e ≤ H s (r+1) d + H s (r+2) (opp a) + bonus d ∨ opp a ∉ S)
    (run : ∀ j, r ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s T S - credit s r S ∨ Short97O s t T d a e := by
  obtain ⟨p,mp⟩ := apexExists96O e (run _ rt le_rfl)
  rcases le_or_gt ((t:ℤ)+1 + H s (T+1) e) ((T:ℤ)+height e p) with time|short
  · have bill := series97O side rt tt ds es width run mp time
    have room := entry97O s rt tt S d (value d p)
    left
    omega
  exact Or.inr (short97O side mp short)

theorem eraseBound97O (s : Strategy) (k : ℕ) (e : D) :
    credit s k (univ.erase e) ≤ credit s k univ + M s k e ∧
    (¬active s k e → credit s k (univ.erase e) = credit s k univ + M s k e) := by
  have m : mass s k (univ.erase e) = mass s k univ - M s k e :=
    sum_erase_eq_sub (mem_univ e)
  have f : front s k (univ.erase e) ⊆ front s k univ := by
    intro p h
    obtain ⟨z,i,_,pi⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨z,i,mem_univ _,pi⟩
  have u := card_le_card f
  unfold credit
  rw [m]
  constructor
  · omega
  intro no
  rw [inactive_eq no]
  omega

theorem eraseDelta97O (kr : k ≤ r) (me : ¬active s k e) (T : ℕ) :
    credit s T (univ.erase e) - credit s r (univ.erase e) ≤
      credit s T univ - credit s k univ + M s T e - M s k e := by
  have init := (eraseBound97O s k e).2 me
  have fin := (eraseBound97O s T e).1
  have mid : credit s k (univ.erase e) ≤ credit s r (univ.erase e) := credit_mono s _ kr
  omega

/-- The e-side may advance or resume. Each unit of its mass
increase is charged once in addition to the global change of credit. -/
theorem slice97O (side : sides d a e) (kr : k ≤ r) (rt : r ≤ t) (tt : t ≤ T)
    (me : ¬active s k e)
    (width : H s (T+1) e ≤ H s (r+1) d + H s (r+2) (opp a) + bonus d)
    (run : ∀ j, r ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ ((front s r {d}).card:ℤ) + firstGain95O r d +
      credit s T univ - credit s k univ + M s T e - M s k e ∨ Short97O s t T d a e := by
  have ds : d ∈ (univ.erase e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have cost := eraseDelta97O kr me T
  exact (datum97O side rt tt ds (notMem_erase _ _) (.inl width) run).imp_left
    (fun _ => by omega)

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Restart97O.lean

```lean
import Datum97O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k r t T : ℕ} {d a e : D} {p q : V} {S : Finset D}

/-- A d birth not on the a-corner is charged to the restricted set.
The e side may have been moving on the preceding step. -/
theorem absent97O (side : sides d a e) (ds : d ∈ S) (es : e ∉ S)
    (md : ¬active s r d) (me : ¬active s (r+1) e)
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
  intro i mi onI pi
  have six : i=d ∨ i=opp d ∨ i=a ∨ i=opp a ∨ i=e ∨ i=opp e := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> fin_cases i <;> decide
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact md onI
  · have u := pi origin (origin_burn s (r+1))
    have v := pd origin (origin_burn s (r+1))
    rw [heightFlip94O,heightFlip94O] at u
    omega
  · exact bad pi
  · have side' : sides d e a := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    exact me (active_iff.mpr ⟨q,mb,sidePast95O side' pd pi⟩)
  · exact es mi
  · exact bad (sidePast95O side pd pi)

theorem birth97O (side : sides d a e) (ds : d ∈ S) (es : e ∉ S)
    (md : ¬active s r d) (me : ¬active s (r+1) e) :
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
    exact mem_union_right _ (absent97O side ds es md me g p)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have z := extraStep93O s r S
  unfold extra93O at z
  omega

theorem restart97O (side : sides d a e) (rt : r+1 ≤ t) (tt : t ≤ T)
    (ds : d ∈ S) (es : e ∉ S)
    (md : ¬active s r d) (me : ¬active s (r+1) e)
    (width : H s (T+1) e ≤ H s (r+2) d + H s (r+3) (opp a) + bonus d ∨ opp a ∉ S)
    (run : ∀ j, r+1 ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ 1 + firstGain95O (r+1) d +
      credit s T S - credit s r S ∨ Short97O s t T d a e := by
  have init := birth97O side ds es md me
  exact (datum97O side rt tt ds es width run).imp_left (fun _ => by omega)

/-- With d starting at r+1, e need only miss that step and some
earlier step k. Charge each mass gain of e after k once. -/
theorem solo97O (side : sides d a e) (kr : k ≤ r) (rt : r+1 ≤ t) (tt : t ≤ T)
    (off : ¬active s k e) (md : ¬active s r d) (me : ¬active s (r+1) e)
    (width : H s (T+1) e ≤ H s (r+2) d + H s (r+3) (opp a) + bonus d)
    (run : ∀ j, r+1 ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ 1 + firstGain95O (r+1) d +
      credit s T univ - credit s k univ + M s T e - M s k e ∨ Short97O s t T d a e := by
  have ds : d ∈ (univ.erase e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have cost := eraseDelta97O kr off T
  exact (restart97O side rt tt ds (notMem_erase _ _) md me (.inl width) run).imp_left
    (fun _ => by omega)

/-- When e never resumes, the width condition follows automatically. -/
theorem fixed97O (side : sides d a e) (rt : r+1 ≤ t) (tt : t ≤ T)
    (md : ¬active s r d) (me : ¬active s r e)
    (stop : H s (T+1) e = H s (r+1) e)
    (run : ∀ j, r+1 ≤ j → j ≤ t → active s j d) :
    ((front s t {d}).card:ℤ) ≤ 1 + firstGain95O (r+1) d +
      credit s T univ - credit s r univ ∨ Short97O s t T d a e := by
  have flat (u : ℕ) (lo : r ≤ u) (hi : u ≤ T) : ¬active s u e := by
    rcases lo.eq_or_lt with w|w
    · exact w ▸ me
    have l : H s (r+1) e ≤ H s u e := peak_mono _ _ w
    have h : H s (u+1) e ≤ H s (T+1) e := peak_mono _ _ (by omega)
    unfold active
    omega
  have eq (v : ℕ) (l : r ≤ v) (h : v ≤ T) : M s v e = M s r e := by
    induction v,l using Nat.le_induction with
    | base => rfl
    | succ v l ih => rw [stationary (flat v l (by omega)),ih (by omega)]
  have bound : H s (T+1) e ≤ H s (r+2) d + H s (r+3) (opp a) + bonus d := by
    have y := angle95O side s (r+1)
    have z : H s (r+1) d < H s (r+2) d := run _ le_rfl rt
    have a1 : H s (r+1) (opp a) ≤ H s (r+3) (opp a) := peak_mono _ _ (by omega)
    have b : 0 ≤ bonus d := by fin_cases d <;> decide
    omega
  have pay := solo97O side le_rfl rt tt me md (flat _ (by omega) (by omega)) bound run
  rw [eq T (by omega) le_rfl,add_sub_cancel_right] at pay
  exact pay

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Burden96.lean

```lean
import Wing95
import Price95
import Restart97O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- When the wing opposite a is the first to pause, its lost width
sets a lower bound on the number of sites crossing the d support. -/
theorem wingLoad96 (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) :
    2*(k:ℤ) - span s k a + 3 + 2*tick94 v a +
      2*(credit s k univ - 3 + spare94 s v) +
      (H s k a + (v:ℤ) - k - H s (v+1) a) ≤ 2*((front s v {d}).card:ℤ) := by
  have load := forwardLoad94 h big kv.le run
  have cap := broken95 h.shape miss
  have old := move_parity h.outerL
  have r₁ := height_run (s:=s) (d:=opp a) kv.le (fun j l w => (run _ l w).2.2.1)
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have pair := trimPair95 side miss (by omega)
  unfold span
  omega

/-- The height of the stopped wing was reached on the preceding
turn. Its colour determines the sharp loss at the adjacent corner. -/
theorem wingCorner96 (h : Fork94 s k d a e)
    (kv : k < v) (run : held94 s k v d a e) :
    H s k (opp a) + tick94 v a + bonus d ≤ H s k (opp d) + H s v e + 1 := by
  have old := move_parity h.outerL
  have x := height_run (s:=s) (d:=opp a) kv.le (fun j l w => (run _ l w).2.2.1)
  have y := height_run (s:=s) (d:=opp d) kv.le (fun j l w => (run _ l w).2.1)
  obtain ⟨p,m,hp⟩ := peak_witness (height (opp a)) s v
  change height (opp a) p = H s v (opp a) at hp
  have side : sides (opp a) (opp d) e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have z := adj95O side p
  have w : height (opp d) p ≤ H s v (opp d) := peak_lb _ m
  have u : height e p ≤ H s v e := peak_lb _ m
  have b := (Bio.hexagonal_grid_firefighter_one_per_turn.Front.side d p).2
  obtain ⟨ba,be,_,boa,_,alt⟩ := sign_pattern h.shape
  have sg (i : D) : sgn i = 2*bonus i - 1 := by fin_cases i <;> decide
  unfold tick94
  rw [hp] at z
  unfold height at hp u
  rw [sg,boa] at hp
  rw [sg,be] at u
  rw [ba]
  rcases alt with p|p <;> rw [p] at hp u ⊢ <;> omega

theorem gateLoad96 (g : Gate94 s k t d a e)
    (kv : k < v) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) :
    2*(credit s t univ-3) + 2 + 3*tick94 v a +
      2*(credit s k univ - 3 + spare94 s v) ≤
      2*((front s v {d}).card:ℤ) + H s v e - H s k e := by
  have gap := g.gap
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have x := wingLoad96 g.old big kv run miss
  have y := wingCorner96 g.old kv run
  have z := g.atK
  have p := g.old.leftOff
  have q := rate_from s a (show k+1 ≤ v+1 by omega)
  unfold active at p
  unfold score94 at z
  unfold span at x
  omega

#print axioms gateLoad96


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Width96.lean

```lean
import Burden96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- Before the first drop to three movers, no pair of opposite
supports can have lost more than half of their combined advances. -/
theorem width96 (f : priorFour93 s n) (d : D) :
    (n:ℤ) ≤ span s n d := by
  induction n with
  | zero =>
    unfold span
    have x := h_lo s 0 d
    have y := h_lo s 0 (opp d)
    omega
  | succ k ih =>
    have bound := ih (fun i hi => f _ (by omega))
    have first : ∀ j < k+1, ¬splitAt s j := by
      intro j hj split
      have x := f j hj
      have y := split.1
      omega
    have p := height_mono s d (show k ≤ k+1 by omega)
    have q := height_mono s (opp d) (show k ≤ k+1 by omega)
    by_cases m : active s k d ∨ active s k (opp d)
    · unfold span at *
      unfold active at m
      omega
    have cap := strip_four (not_or.mp m).1 (not_or.mp m).2 first
    by_cases z : k = 0
    · subst k
      exact opening_width s d 0 (by decide)
    have big := fourHigh93 (s:=s) (n:=k) (fun i hi => f _ (by omega)) (by omega)
    have mono := span_mono s d (show k ≤ k+1 by omega)
    omega

theorem rise96 (h : Fork94 s k d a e) (kv : k ≤ v)
    (run : held94 s k v d a e) :
    high s v - 4*(v:ℤ) = high s k - 4*(k:ℤ) +
      (H s v a - H s k a) + (H s v e - H s k e) := by
  have r₁ := height_run (s:=s) (d:=opp a) kv (fun j l w => (run _ l w).2.2.1)
  have r₂ := height_run (s:=s) (d:=opp e) kv (fun j l w => (run _ l w).2.2.2)
  have r₃ := height_run (s:=s) (d:=opp d) kv (fun j l w => (run _ l w).2.1)
  have r₄ := height_run (s:=s) (d:=d) kv (fun j l w => (run _ l w).1)
  rw [side_high s k h.shape,side_high s v h.shape]
  omega

theorem toll96 (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (run : held94 s k v d a e) (now : active s v d)
    (short : Short97O s v t d a e) :
    2*((front s v {d}).card:ℤ) + high s k - 4*(k:ℤ) + 2*(k:ℤ) - span s k a +
        H s k d + 2*loss94 s k t + (((t:ℤ)+1-bonus a)%2) +
        (2*bonus d-1)*(((v:ℤ)+1)%2) + H s v e - H s k e ≤
      H s (t+1) e + H s k a + 1 := by
  have delay := gateDelay94 g
  have rise := rise96 g.old kv.le run
  have more := over_span (s:=s) vt.le 4 (fun j _ l => g.prior j l)
  have r := height_run (s:=s) (d:=d) kv.le (fun j l w => (run _ l w).1)
  have next := height_change s v a
  have sg : sgn d = 2*bonus d-1 := by fin_cases d <;> decide
  unfold Short97O at short
  rw [sg] at short
  unfold active at now
  omega

#print axioms width96
#print axioms toll96


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Skew96.lean

```lean
import Width96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

theorem swap96 (h : Fork94 s k d a e) : Fork94 s k d e a where
  shape := by rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold sides <;> simp
  single := h.single
  middle := h.middle
  outerL := h.outerR
  outerR := h.outerL
  leftOff := h.rightOff
  rightOff := h.leftOff

theorem reflect96 (run : held94 s k v d a e) : held94 s k v d e a := by
  intro j l w
  have y := run j l w
  exact ⟨y.1,y.2.1,y.2.2.2,y.2.2.1⟩

noncomputable def price96 (s : Strategy) (k v t : ℕ) (d a e : D) : ℤ :=
  2*(span s k d - k) + score94 s k d a e + 2 + tick94 v a +
  2*(credit s k univ - 3 + spare94 s v + loss94 s k t) + (((t:ℤ)+1-bonus a)%2)

theorem positive96 (g : Gate94 s k t d a e) (v : ℕ) :
    2 + 2*(credit s t univ-3) ≤ price96 s k v t d a e := by
  have gap := g.gap
  have early := width96 (s:=s) (n:=k) (fun i hi => g.prior i (by omega)) d
  have z := g.atK
  have x := sparePos94 s v
  have y := bank93 s k
  have w := lossFloor94 s k t
  have r := sparePos94 s t
  unfold price96 tick94
  omega

/-- The right wing cannot pause under the short-time alternative
without a subsequent gain on its opposite axis. -/
theorem rightCost96 (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (run : held94 s k v d a e) (now : active s v d)
    (miss : ¬active s v (opp e)) (short : Short97O s v t d a e) :
    price96 s k v t d a e + (v:ℤ) - k + H s v e - H s (v+1) e ≤
      H s (t+1) e - H s k e := by
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have low := wingLoad96 (swap96 g.old) big kv (reflect96 run) miss
  have cap := toll96 g kv vt run now short
  rw [side_high s k g.old.shape] at cap
  obtain ⟨ba,be,_,_,_,alt⟩ := sign_pattern g.old.shape
  unfold price96
  unfold span at low cap ⊢
  unfold score94
  unfold tick94 at low ⊢
  rw [be] at low
  rw [ba]
  rcases alt with x|x <;> rw [x] at low cap ⊢ <;> omega

theorem leftCost96 (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (run : held94 s k v d a e) (now : active s v d)
    (miss : ¬active s v (opp a)) (short : Short97O s v t d a e) :
    price96 s k v t d a e + span s k e - span s k a +
      H s k a + (v:ℤ) - k - H s (v+1) a ≤ H s (t+1) e - H s v e := by
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have low := wingLoad96 g.old big kv run miss
  have cap := toll96 g kv vt run now short
  rw [side_high s k g.old.shape] at cap
  obtain ⟨ba,_,_,_,_,alt⟩ := sign_pattern g.old.shape
  unfold price96
  unfold span at low cap ⊢
  unfold score94
  unfold tick94 at low ⊢
  rw [ba] at low ⊢
  rcases alt with x|x <;> rw [x] at low cap ⊢ <;> omega

#print axioms rightCost96
#print axioms leftCost96


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pin97.lean

```lean
import Skew96

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

theorem corner97 (h : sides d a e) (s : Strategy) (k : ℕ)
    (par : H s k d % 2 = (k:ℤ)%2) :
    H s k d + ((k:ℤ)+1-bonus d)%2 + bonus d ≤
      H s k a + H s k e + 1 := by
  obtain ⟨p,m,hp⟩ := peak_witness (height d) s k
  change height d p = H s k d at hp
  have z := adj95O h p
  have w : height a p ≤ H s k a := peak_lb _ m
  have u : height e p ≤ H s k e := peak_lb _ m
  have b := (side d p).2
  obtain ⟨_,be,_,_,_,alt⟩ := sign_pattern h
  have sg (i : D) : sgn i = 2*bonus i - 1 := by fin_cases i <;> decide
  rw [hp] at z
  unfold height at hp u
  rw [sg] at hp
  rw [sg,be] at u
  rcases alt with p|p <;> rw [p] at hp u ⊢ <;> omega

/-- The wing advances through both colours while e stays fixed.
One of the two corner estimates therefore gains a full unit. -/
theorem widthPin97 (h : Fork94 s k d a e) :
    span s k a + score94 s k d a e ≤ 2*(k:ℤ) := by
  have adj : sides (opp a) (opp d) e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have par := move_parity h.outerL
  have inc := h.outerL
  have off := h.rightOff
  have x := height_change s k (opp a)
  have y := height_change s k (opp d)
  unfold active at inc off
  have first := corner97 adj s k par.symm
  have second := corner97 adj s (k+1) (by omega)
  have ba := (sign_pattern h.shape).2.2.2.1
  unfold score94 span
  omega

theorem strictLoad97 (h : Fork94 s k d a e) (big : 4*(k:ℤ)+1 ≤ high s k)
    (kv : k < v) (run : held94 s k v d a e)
    (miss : ¬active s v (opp a)) :
    score94 s k d a e + 3 + 2*(credit s k univ - 3 + spare94 s v + tick94 v a) ≤
    2*((front s v {d}).card:ℤ) := by
  have x := wingLoad96 h big kv run miss
  have y := widthPin97 h
  have p := h.leftOff
  have q := rate_from s a (show k+1 ≤ v+1 by omega)
  unfold active at p
  omega

theorem loaded97 (g : Gate94 s k t d a e) (kv : k < v)
    (run : held94 s k v d a e)
    (miss : ¬active s v (opp a) ∨ ¬active s v (opp e)) :
    2 + (credit s t univ - 3) + (credit s k univ - 3) + spare94 s v +
        tick94 v a ≤ ((front s v {d}).card:ℤ) := by
  have gap := g.gap
  have big := fourHigh93 (s:=s) (n:=k) (fun i l => g.prior i (by omega)) g.pos
  have bound := g.atK
  rcases miss with x|y
  · have pay := strictLoad97 g.old big kv run x
    omega
  have pay := strictLoad97 (swap96 g.old) big kv (reflect96 run) y
  obtain ⟨ba,be,_⟩ := sign_pattern g.old.shape
  unfold tick94 at pay ⊢
  unfold score94 at pay bound
  omega

#print axioms loaded97


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Reach97.lean

```lean
import Pin97

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- A d restart alongside an e support that stays fixed all the way
through the triple must be in the short-time case at the first pause.
The miss of a at k charges even an odd unit thanks to parity. -/
theorem shortForced97 (g : Gate94 s k t d a e) (kv : k < v) (vt : v < t)
    (held : held94 s k v d a e) (now : active s v d)
    (miss : ¬active s v (opp a) ∨ ¬active s v (opp e))
    (rk : r+1 ≤ k) (md : ¬active s r d) (me : ¬active s r e)
    (stop : H s (t+1) e = H s (r+1) e)
    (run : ∀ j, r+1 ≤ j → j ≤ k → active s j d) :
    Short97O s v t d a e := by
  have full : ∀ j, r+1 ≤ j → j ≤ v → active s j d := by
    intro j l h
    by_cases early : j ≤ k
    · exact run j l early
    rcases h.eq_or_lt with z|z
    · exact z.symm ▸ now
    exact (held _ (by omega) z).1
  have load := loaded97 g kv held miss
  have bank := bank93 s k
  have old := bank93 s r
  have spare := sparePos94 s v
  have fg : firstGain95O (r+1) d ≤ 1 := by unfold firstGain95O; split <;> omega
  unfold tick94 at load
  have rv : r+1 ≤ v := by omega
  rcases solo95O g.old.shape rv vt.le md me stop full with orphan|low|short
  · have extra := orphanBound95O orphan (show r < k by omega)
    rcases fixed97O g.old.shape rv vt.le md me stop full with small|x
    · omega
    exact x
  · have firstA := rate_from s a rk
    have b := rate_from s a (show k+1 ≤ v+1 by omega)
    have c := g.old.leftOff
    have rear := rearMono94O s univ (Nat.zero_le t)
    change credit s 0 univ - (rearTotal94O s 0:ℤ) ≤
      credit s t univ - (rearTotal94O s t:ℤ) at rear
    have z : rearTotal94O s 0 = 0 := by simp [rearTotal94O]
    have init := first_credit s
    unfold active at c
    unfold misses95O at low
    omega
  have road := height_run (s:=s) (d:=d) (show r+1 ≤ v+1 by omega)
    (fun j l h => full j l (by omega))
  unfold Short97O
  unfold misses95O at short
  omega

theorem fixedPrice97 (g : Gate94 s k t d a e)
    (rk : r+1 ≤ k) (md : ¬active s r d) (me : ¬active s r e)
    (stop : H s (t+1) e = H s (r+1) e)
    (run : ∀ j, r+1 ≤ j → j ≤ k → active s j d) :
    ∃ v, k < v ∧ v < t ∧ held94 s k v d a e ∧ ¬active s v (opp a) ∧
      Short97O s v t d a e ∧ price96 s k v t d a e + span s k e ≤ span s k a := by
  obtain ⟨v,kv,vt,held,now,_,miss⟩ := firstPause95 g
  have short := shortForced97 g kv vt held now miss rk md me stop run
  have p := positive96 g v
  have q := bank93 s t
  have g₀ := height_mono s e rk
  have g₁ := height_mono s e kv.le
  have left : ¬active s v (opp a) := by
    rcases miss with z|z
    · exact z
    have charge := rightCost96 g kv vt held now z short
    have e := height_change s v e
    omega
  have low := leftCost96 g kv vt held now left short
  have off := g.old.leftOff
  have width := rate_from s a (show k+1 ≤ v+1 by omega)
  unfold active at off
  exact ⟨v,kv,vt,held,left,short,by omega⟩

#print axioms shortForced97
#print axioms fixedPrice97


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Quiet95.lean

```lean
import Wing95
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- The supports which are quiet at t can be charged at every earlier u.
At most the points in the final set of directions escape this charge. -/
theorem quietBill95 {A : Finset D} (ut : u ≤ t) (eq : moves s t = A) :
    mass s t (univ \ A) + mass s u A + 2 + loss94 s u t ≤
      (t:ℤ) + (front s u A).card := by
  have empty : front s t (univ \ A) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨i,mi,q⟩ := nonzero p hp
    apply (mem_sdiff.mp mi).2
    rw [←eq]
    exact mem_filter.mpr ⟨mem_univ _,q⟩
  have split : front s u univ ⊆ front s u (univ \ A) ∪ front s u A := by
    intro p hp
    obtain ⟨m,i,y,z⟩ := mem_filter.mp hp
    by_cases ia : i ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨m,i,ia,z⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨m,i,mem_sdiff.mpr ⟨y,ia⟩,z⟩)
  have cnt := (card_le_card split).trans (card_union_le _ _)
  have add : mass s u (univ \ A) + mass s u A = mass s u univ :=
    sum_sdiff (subset_univ _)
  have carry := rearMono94O s (univ \ A) ut
  change credit s u (univ \ A) - (rearTotal94O s u:ℤ) ≤
    credit s t (univ \ A) - (rearTotal94O s t:ℤ) at carry
  unfold loss94 spare94 credit
  unfold credit at carry
  rw [empty,card_empty] at carry
  omega

theorem quietMass95 (s : Strategy) (u : ℕ) {x y z : D}
    (ne : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    mass s u {x,y,z} = M s u x + M s u y + M s u z := by
  unfold mass
  rw [sum_insert (show x ∉ ({y,z} : Finset D) by simp [ne]), sum_pair ne.2.2]
  omega

theorem middleBill95 (g : Gate94 s u t d a e) (eq : moves s t = {a,d,e}) :
    M s t (opp d) + M s t (opp a) + M s t (opp e) +
    M s u a + M s u d + M s u e + 2 + loss94 s u t ≤
    (t:ℤ) + (front s u {d}).card := by
  have h := g.old.shape
  have ne : a ≠ d ∧ a ≠ e ∧ d ≠ e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have pos : front s u {d} = front s u {a,d,e} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))
    intro i m q
    simp only [mem_insert,mem_singleton] at m ⊢
    rcases m with rfl|rfl|rfl
    · exact False.elim (g.old.leftOff q)
    · rfl
    exact False.elim (g.old.rightOff q)
  have bill := quietBill95 (u:=u) (by have := g.gap; omega) eq
  have add : mass s t (univ \ {a,d,e}) + mass s t {a,d,e} = mass s t univ :=
    sum_sdiff (subset_univ _)
  rw [side_mass s t h,quietMass95 s t ne] at add
  rw [←pos,quietMass95 s u ne] at bill
  omega

theorem middleHeight95 (g : Gate94 s u t d a e) (eq : moves s t = {a,d,e}) :
    H s t (opp d) + 2*H s u d + (high s t - 4*(t:ℤ)) + score94 s t d a e +
      2*loss94 s u t ≤ H s t d := by
  have bill := middleBill95 g eq
  have cap := faceWidth94 s u g.old.shape
  have a₁ := g.old.leftOff
  have e₁ := g.old.rightOff
  unfold active at a₁ e₁
  have x := active_mass g.old.middle
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  have c₀ := bonus_upper s t (opp d)
  have g₀ := bonus_upper s t (opp a)
  have j₀ := bonus_upper s t (opp e)
  obtain ⟨ba,be,bc,bg,bj,alt⟩ := sign_pattern g.old.shape
  rw [ba] at a₀
  rw [be] at e₀
  rw [bc] at c₀
  rw [bg] at g₀
  rw [bj] at j₀
  rw [side_high s t g.old.shape]
  unfold score94
  rcases alt with z|z <;> rw [z] at a₀ e₀ c₀ g₀ j₀ cap x ⊢ <;> omega

/-- In the central case the single mover must lose at least its whole
axis width at the fork, plus the excess and imbalance costs. These losses
must all be incurred strictly after the first pause of a wing. -/
theorem middleWait95 (g : Gate94 s u t d a e) (eq : moves s t = {a,d,e})
    (uv : u ≤ v) (vt : v < t) (run : held94 s u v d a e)
    (act : active s v (opp d)) :
    span s u d + (high s t - 4*(t:ℤ)) + score94 s t d a e + 2*loss94 s u t ≤
      (t:ℤ) - (v+1) + H s (v+1) (opp d) - H s t (opp d) := by
  have p := middleHeight95 g eq
  have x := rate_from s d (uv.trans vt.le)
  have y := height_run (s:=s) (d:=opp d) uv (fun k l q => (run k l q).2.1)
  unfold active at act
  unfold span
  omega

#print axioms middleWait95
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Outside95.lean

```lean
import Quiet95
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


theorem taxedPair95 (h : sides a b c) (miss : ¬active s u c)
    (live : active s u a) :
    ((front s u {a,b}).card : ℤ) + edgeTax93 s u c ≤ M s u c + M s (u+1) (opp c) + 1 := by
  have card : (front s u {a,b}).card ≤
      (Icc (-M s (u+1) (opp c)) (arcLimit93 s u c)).card := by
    refine card_le_card_of_injOn (value c) ?_ (fun _ x _ y e => proj_unique h x y e)
    intro p mp
    have y : value (opp c) p ≤ M s (u+1) (opp c) := peak_lb _ (mem_filter.mp mp).1
    rw [flip] at y
    exact mem_Icc.mpr ⟨by omega,capPoint93 miss _ mp⟩
  have pos : 0 < (front s u {a,b}).card := by
    obtain ⟨p,m,q⟩ := active_iff.mp live
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨m,a,mem_insert_self _ _,q⟩⟩
  rw [Int.card_Icc] at card
  unfold edgeTax93
  omega

theorem outerBill95 (g : Gate94 s u t d a e) (eq : moves s t = {a,opp e,opp d}) :
    M s t d + M s t (opp a) + M s t e +
    M s u (opp e) + M s u (opp d) + 1 + loss94 s u t + edgeTax93 s u a ≤
    (t:ℤ) + M s (u+1) (opp a) := by
  have h := g.old.shape
  have ne : a ≠ opp e ∧ a ≠ opp d ∧ opp e ≠ opp d := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have pos : front s u {opp e,opp d} = front s u {a,opp e,opp d} := by
    apply restricted (subset_insert _ _)
    intro i m q
    exact (mem_insert.mp m).resolve_left (fun z => g.old.leftOff (z ▸ q))
  have bill := quietBill95 (u:=u) (by have := g.gap; omega) eq
  have add : mass s t (univ \ {a,opp e,opp d}) + mass s t {a,opp e,opp d} =
      mass s t univ := sum_sdiff (subset_univ _)
  have side : sides (opp e) (opp d) a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := taxedPair95 side g.old.leftOff g.old.outerR
  rw [side_mass s t h,quietMass95 s t ne] at add
  rw [←pos,quietMass95 s u ne] at bill
  omega

theorem outerHeight95 (g : Gate94 s u t d a e) (eq : moves s t = {a,opp e,opp d}) :
    H s t e + H s u (opp e) + H s u (opp d) +
      (high s t - 4*(t:ℤ)) + score94 s t d a e +
      2*(loss94 s u t + edgeTax93 s u a) ≤
    H s t (opp e) + H s u (opp a) + 1 + (2*bonus d-1)*(((u:ℤ)+1)%2) := by
  have bill := outerBill95 g eq
  have d₀ := bonus_upper s t d
  have g₀ := bonus_upper s t (opp a)
  have e₀ := bonus_upper s t e
  have h₀ := active_mass g.old.outerR
  have c₀ := active_mass g.old.single
  have a₀ := active_mass g.old.outerL
  have a₁ := next_mass g.old.outerL
  obtain ⟨_,be,bc,bg,bj,alt⟩ := sign_pattern g.old.shape
  rw [be] at e₀
  rw [bc] at c₀
  rw [bg] at a₀ a₁ g₀
  rw [bj] at h₀
  rw [side_high s t g.old.shape]
  unfold score94
  rcases alt with z|z <;> rw [z] at d₀ g₀ e₀ h₀ c₀ a₀ a₁ ⊢ <;> omega

theorem outerWait95 (g : Gate94 s u t d a e) (eq : moves s t = {a,opp e,opp d}) :
    2*((front s u {opp a}).card:ℤ) + (high s t - 4*(t:ℤ)) + score94 s t d a e +
      2*(loss94 s u t + edgeTax93 s u a) + H s t e - H s u e ≤
    H s t (opp e) - H s u (opp e) + 3 := by
  have height := outerHeight95 g eq
  have side : sides (opp a) (opp d) e := by
    rcases g.old.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s u side
  have x := g.old.rightOff
  unfold active at x
  have y := height_change s u (opp d)
  obtain ⟨_,_,_,bg,_⟩ := sign_pattern g.old.shape
  rw [bg] at cap
  omega

#print axioms outerWait95
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Accrue96.lean

```lean
import Outside95
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


/-- Carry the earlier full credit on the four original directions. -/
theorem carrierBill96 (h : Fork94 s u d a e) (uv : u ≤ v) :
    M s v d + M s v (opp d) + M s v (opp a) + M s v (opp e) +
      M s u a + M s u e + 2 + loss94 s u v ≤
    (v:ℤ) + (front s v (carrier94 a e)).card := by
  have carry := rearMono94O s (carrier94 a e) uv
  change credit s u (carrier94 a e) - (rearTotal94O s u:ℤ) ≤
    credit s v (carrier94 a e) - (rearTotal94O s v:ℤ) at carry
  unfold loss94 spare94 credit
  unfold credit at carry
  rw [forkFront94 h,massCarrier94 s u h.shape,massCarrier94 s v h.shape] at carry
  rw [side_mass s u h.shape]
  omega

theorem cornerBill96 (h : Fork94 s u d a e) (uv : u ≤ v)
    (off : ¬active s v (opp d)) (quiet : ¬active s v (opp a)) :
    M s v d + M s v (opp d) + M s v (opp a) + M s v (opp e) +
      M s u a + M s u e + 2 + loss94 s u v ≤
    (v:ℤ) + (front s v {d}).card + (front s v {opp e}).card := by
  have cap := broken95 h.shape quiet
  have low := carrierBill96 h uv
  have pos : front s v {opp e} = front s v {opp e,opp d} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_self _ _))
    intro i m q
    simp only [mem_insert,mem_singleton] at m ⊢
    exact m.resolve_right (fun z => off (z ▸ q))
  rw [←pos] at cap
  omega

theorem adjacent96 (h : sides d a e) (four : 4 ≤ (moves s v).card)
    (off : ¬active s v (opp d)) (quiet : ¬active s v (opp a)) :
    moves s v = {d,opp e,a,e} := by
  have pos : ∀ i : D, i = opp a ∨ i = opp d ∨ i ∈ ({d,opp e,a,e} : Finset D) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have sub : moves s v ⊆ {d,opp e,a,e} := by
    intro i hi
    have m := (mem_filter.mp hi).2
    rcases pos i with rfl|rfl|z
    · exact False.elim (quiet m)
    · exact False.elim (off m)
    exact z
  exact eq_of_subset_of_card_le sub (le_trans (show ({d,opp e,a,e} : Finset D).card ≤ 4 by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide) four)

theorem cornerFour96 (h : sides d a e) (four : 4 ≤ (moves s v).card)
    (off : ¬active s v (opp d)) (quiet : ¬active s v (opp a)) :
    active s v d ∧ active s v (opp e) ∧ active s v a ∧ active s v e := by
  have pos := adjacent96 h four off quiet
  have mem (i : D) : active s v i ↔ i ∈ moves s v := by simp [moves]
  simp only [mem,pos,mem_insert,mem_singleton]
  tauto

theorem massParity96 (s : Strategy) (v : ℕ) (i : D) (par : H s v i %2 = (v:ℤ)%2) :
    2*M s v i = H s v i + (2*bonus i - 1)*((v:ℤ)%2) := by
  have l := bonus_upper s v i
  have u : 2*M s v i - bonus i ≤ H s v i := short_step _ _ _
  rcases (show bonus i = 0 ∨ bonus i = 1 by fin_cases i <;> decide) with z|z <;>
    rw [z] at u l ⊢ <;> omega

#print axioms carrierBill96
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Corner96S.lean

```lean
import Accrue96
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


set_option maxHeartbeats 2500000 in
theorem cornerScale96 (h : Fork94 s u d a e) (uv : u ≤ v)
    (four : 4 ≤ (moves s v).card) (par : H s v (opp d) %2 = (v:ℤ)%2)
    (off : ¬active s v (opp d)) (quiet : ¬active s v (opp a)) :
    H s v (opp d) + H s u a + H s u e + 2*(high s v - 4*(v:ℤ)) +
      3*score94 s v d a e + 2*loss94 s u v ≤
    H s (v+1) a + H s v (opp a) + 2*bonus d + 2 + (2*bonus d - 1)*((v:ℤ)%2) := by
  have bill := cornerBill96 h uv off quiet
  obtain ⟨onD,onJ,_,_⟩ := cornerFour96 h.shape four off quiet
  have side : sides (opp e) a (opp d) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap₁ := faceWidth94 s v h.shape
  have cap₂ := (edgeWidth94 side onJ).2 off par
  have d₀ := active_mass onD
  have j₀ := active_mass onJ
  have c₀ := massParity96 s v (opp d) par
  have g₀ := bonus_upper s v (opp a)
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  have x := height_change s v a
  have y := height_change s v e
  unfold active at off
  obtain ⟨ba,be,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at a₀
  rw [be] at e₀
  rw [bc] at c₀
  rw [bg] at g₀
  rw [bj] at j₀ cap₂
  rw [side_high s v h.shape]
  unfold score94
  rcases alt with z|z <;> rw [z] at a₀ e₀ c₀ d₀ g₀ j₀ cap₁ cap₂ ⊢ <;> omega

/- When the single mover pauses for the first time with a quiet wing,
that wing must have advanced past the sum of both of its original
neighbouring heights. -/
set_option maxHeartbeats 2500000 in
theorem cornerCross96 (g : Gate94 s u t d a e) (uv : u < v) (vt : v < t)
    (run : ∀ k, u ≤ k → k < v → active s k (opp d))
    (off : ¬active s v (opp d)) (quiet : ¬active s v (opp a)) :
    H s u (opp d) + H s u e + 1 + 2*loss94 s u v + 2*(high s v - 4*(v:ℤ)-1) +
      4*(credit s t univ - 3) + (H s u a + (v:ℤ) - u - H s (v+1) a) ≤ H s v (opp a) := by
  have c₀ := height_run uv.le run
  have pc := move_parity g.old.single
  have par : H s v (opp d) % 2 = (v:ℤ)%2 := by omega
  have f := g.prior v vt
  have scale := cornerScale96 g.old uv.le f par off quiet
  obtain ⟨_,_,actA,actE⟩ := cornerFour96 g.old.shape f off quiet
  have p₁ := move_parity actA
  have p₂ := move_parity actE
  have bound := g.within _ uv vt
  have money := bank93 s t
  unfold score94 at scale bound
  rcases (sign_pattern g.old.shape).2.2.2.2.2 with z|z <;> rw [z] at scale bound <;> omega

#print axioms cornerCross96
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Guard96S.lean

```lean
import Corner96S
import Width96
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}


def threeHeld96 (s : Strategy) (u v : ℕ) (d e : D) : Prop :=
  ∀ k, u ≤ k → k < v → active s k d ∧ active s k (opp d) ∧ active s k (opp e)

theorem oneQuiet96 (s : Strategy) (v : ℕ) (i : D) (off : ¬active s v i) :
    front s v {i} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨m,z⟩ := past_active p hp
  exact off (active_iff.mpr ⟨p,m,z⟩)

theorem positiveLoss96 (s : Strategy) (u v : ℕ) : 0 ≤ loss94 s u v := by
  have x := lossFloor94 s u v
  have y := sparePos94 s v
  omega

set_option maxHeartbeats 2400000

/-- In the absence of one wing, the opposite pair cannot lose its
isolated member first. The other two survivors would have to fit
inside one axial projection. -/
theorem guardD96 (h : Fork94 s u d a e) (big : 4*(u:ℤ)+1 ≤ high s u)
    (uv : u ≤ v) (run : threeHeld96 s u v d e) (quiet : ¬active s v (opp a)) :
    active s v d := by
  by_contra off
  have bill := carrierBill96 h uv
  have cap := broken95 h.shape quiet
  rw [oneQuiet96 s v d off,card_empty] at cap
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have pair := proj_card s v side
  rw [stationary quiet] at pair
  have r₁ := height_run (s:=s) (d:=d) uv (fun k l q => (run k l q).1)
  have r₂ := height_run (s:=s) (d:=opp d) uv (fun k l q => (run k l q).2.1)
  have r₃ := height_run (s:=s) (d:=opp e) uv (fun k l q => (run k l q).2.2)
  have p₁ := move_parity h.middle
  have p₂ := move_parity h.single
  have p₃ := move_parity h.outerR
  have d₀ := massParity96 s v d (by omega)
  have c₀ := massParity96 s v (opp d) (by omega)
  have j₀ := massParity96 s v (opp e) (by omega)
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  have a₁ : 2*M s (v+1) a - bonus a ≤ H s (v+1) a := short_step _ _ _
  have x := rate_from s a (show u+1 ≤ v+1 by omega)
  have p := h.leftOff
  unfold active at p
  have tax := positiveLoss96 s u v
  have la := height_rate s u a
  have lg := height_rate s u (opp a)
  rw [side_high s u h.shape] at big
  obtain ⟨ba,be,bc,_,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at a₀ a₁
  rw [be] at e₀
  rw [bc] at c₀
  rw [bj] at j₀
  rcases alt with z|z <;> rw [z] at a₀ a₁ e₀ d₀ c₀ j₀ <;> omega

/-- While the first paused wing remains quiet, the opposite wing
also cannot stop first. -/
theorem guardJ96 (h : Fork94 s u d a e) (wide : (u:ℤ) ≤ span s u d)
    (uv : u ≤ v) (run : threeHeld96 s u v d e)
    (quiet : ¬active s v (opp a)) (pair : active s v (opp d)) :
    active s v (opp e) := by
  by_contra miss
  have bill := carrierBill96 h uv
  have cap := broken95 h.shape quiet
  have trim : front s v {opp d} = front s v {opp e,opp d} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
    intro i m q
    exact (mem_insert.mp m).resolve_left (fun z => miss (z ▸ q))
  rw [←trim] at cap
  have side : sides (opp d) (opp a) (opp e) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have r₁ := height_run (s:=s) (d:=d) uv (fun k l q => (run k l q).1)
  have r₂ := height_run (s:=s) (d:=opp d) uv (fun k l q => (run k l q).2.1)
  have r₃ := height_run (s:=s) (d:=opp e) uv (fun k l q => (run k l q).2.2)
  have p₁ := move_parity h.middle
  have p₃ := move_parity h.outerR
  have face := faceWidth94 s v h.shape
  have edge := (edgeWidth94 side pair).2 miss (by omega)
  have d₀ := massParity96 s v d (by omega)
  have c₀ := active_mass pair
  have g₀ := bonus_upper s v (opp a)
  have j₀ := bonus_upper s v (opp e)
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  have x := rate_from s a (show u+1 ≤ v+1 by omega)
  have y := rate_from s e (show u+1 ≤ v+1 by omega)
  have p := h.leftOff
  have q := h.rightOff
  unfold active at p q miss quiet
  have tax := positiveLoss96 s u v
  unfold span at wide
  obtain ⟨ba,be,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at a₀
  rw [be] at e₀
  rw [bc] at c₀ edge
  rw [bg] at g₀
  rw [bj] at j₀
  rcases alt with z|z <;> rw [z] at a₀ e₀ d₀ c₀ g₀ j₀ face edge <;> omega

#print axioms guardD96
#print axioms guardJ96
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Turn96S.lean

```lean
import Guard96S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

theorem firstCorner96 (h : Fork94 s u d a e) :
    H s u (opp a) + (2*bonus d - 1)*(((u:ℤ)+1)%2) ≤ H s u (opp d) + H s u e := by
  have side : sides (opp a) (opp d) e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s u side
  have onG : 0 < (front s u {opp a}).card := by
    obtain ⟨p,m,q⟩ := active_iff.mp h.outerL
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨m,_,mem_singleton_self _,q⟩⟩
  obtain ⟨_,_,_,bg,_⟩ := sign_pattern h.shape
  rw [bg] at cap
  have x := height_change s u (opp d)
  have y := h.rightOff
  unfold active at y
  omega

theorem consistent96 (h : Fork94 s u d a e) (uv : u < v) (vw : v ≤ w)
    (run : held94 s u v d a e)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a)) :
    H s w (opp a) = H s u (opp a) + (v:ℤ)-u ∧ H s w (opp a) % 2 = (v:ℤ)%2 := by
  have r := height_run (s:=s) (d:=opp a) uv.le (fun k l q => (run k l q).2.2.1)
  have m := move_parity h.outerL
  have const : H s w (opp a) = H s v (opp a) := by
    induction w,vw using Nat.le_induction with
    | base => rfl
    | succ j vj ih =>
      have x := ih (fun k l q => still k l (by omega))
      have y := still j vj (by omega)
      have z := height_mono s (opp a) (show j ≤ j+1 by omega)
      unfold active at y
      omega
  omega

/-- The only equality case in the first two estimates has inconsistent
parities for the score and the total of the other sign. -/
theorem payConflict96 {B X Y : ℤ}
    (uv : u < v) (alt : B=0 ∨ B=1)
    (small : 1 ≤ X) (large : (v:ℤ)-u ≤ Y)
    (odd : X%2 = (B+(w:ℤ))%2) (odd' : (Y+X-B)%2 = (v:ℤ)%2)
    (pay : 2*Y + 3*X + (2*B-1)*(((u:ℤ)+1)%2) ≤
      (v:ℤ) - u + 2*B + 2 + (2*B-1)*((w:ℤ)%2)) : False := by
  rcases alt with h|h <;> rw [h] at pay odd odd' <;> omega

set_option maxHeartbeats 2200000 in
theorem guardC96 (h : Fork94 s u d a e) (uv : u < v) (vw : v ≤ w)
    (run : held94 s u v d a e) (three : threeHeld96 s u w d e)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (four : 4 ≤ (moves s w).card) (quiet : ¬active s w (opp a))
    (low : 1 ≤ score94 s w d a e)
    (highCost : (v:ℤ) - u ≤ high s w - 4*(w:ℤ)) : active s w (opp d) := by
  by_contra off
  have c₀ := height_run (s:=s) (d:=opp d) (uv.le.trans vw)
    (fun k l q => (three k l q).2.1)
  have pc := move_parity h.single
  have par : H s w (opp d) %2 = (w:ℤ)%2 := by omega
  have x := cornerScale96 h (uv.le.trans vw) four par off quiet
  have y := firstCorner96 h
  have z := positiveLoss96 s u w
  obtain ⟨wg,pg⟩ := consistent96 h uv vw run still
  have a₁ := rate_from s a (show u+1 ≤ w+1 by omega)
  have a₀ := h.leftOff
  unfold active at a₀
  obtain ⟨onD,onJ,onA,onE⟩ := cornerFour96 h.shape four off quiet
  apply payConflict96 (w:=w) uv (sign_pattern h.shape).2.2.2.2.2 low highCost
  · have pa := move_parity onA
    have pe := move_parity onE
    unfold score94
    omega
  · have pd := move_parity onD
    have pj := move_parity onJ
    rw [side_high s w h.shape]
    unfold score94
    omega
  omega

#print axioms guardC96
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Hold96S.lean

```lean
import Turn96S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

theorem pulseStep96 (h : Fork94 s u d a e) :
    score94 s (u+1) d a e = score94 s u d a e + 1 := by
  have x := h.leftOff
  have y := h.rightOff
  have z := h.single
  have c := height_change s u (opp d)
  have a₀ := height_mono s a (show u ≤ u+1 by omega)
  have e₀ := height_mono s e (show u ≤ u+1 by omega)
  unfold active at x y z
  unfold score94
  omega

theorem pulsePrior96 (h : Fork94 s u d a e)
    (f : priorFour93 s t) (pos : 1 ≤ u) (uv : u < v) (vw : v ≤ w) (wt : w ≤ t)
    (vt : v < t) (run : held94 s u v d a e)
    (slope : ∀ j, u < j → j+1 < t → score94 s (j+1) d a e ≤ score94 s j d a e) :
    (v:ℤ) - u ≤ high s w - 4*(w:ℤ) := by
  have upper (i : ℕ) (lo : u+1 ≤ i) (hi : i < t) :
      score94 s i d a e ≤ score94 s u d a e + 1 := by
    induction i,lo using Nat.le_induction with
    | base => exact (pulseStep96 h).le
    | succ j l p => exact (slope _ l hi).trans (p (by omega))
  have cost := upper v uv vt
  have b := fourHigh93 (s:=s) (n:=u) (fun k l => f k (by omega)) pos
  have rate := over_span (s:=s) vw 4 (fun i _ l => f i (by omega))
  have jump := rise96 h uv.le run
  have r := height_run (s:=s) (d:=opp d) uv.le (fun k l q => (run k l q).2.1)
  unfold score94 at cost
  omega

/-- As long as the first paused wing remains stationary, the other
three original movers stay active, up to the first triple. -/
theorem holdThree96 (h : Fork94 s u d a e)
    (f : priorFour93 s t) (pos : 1 ≤ u) (uv : u < v) (vw : v ≤ w) (wt : w ≤ t)
    (run : held94 s u v d a e)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (slope : ∀ j, u < j → j+1 < t → score94 s (j+1) d a e ≤ score94 s j d a e)
    (cost : ∀ j, u < j → j < t → 1 ≤ score94 s j d a e) :
    threeHeld96 s u w d e := by
  have earlier : priorFour93 s u := fun k l => f k (by omega)
  have big := fourHigh93 earlier pos
  have wide := width96 earlier d
  induction w,vw using Nat.le_induction with
  | base =>
    intro j l r
    have all := run j l r
    exact ⟨all.1,all.2.1,all.2.2.2⟩
  | succ i vi ih =>
    have old := ih (by omega) (fun j l r => still j l (by omega))
    intro j lo hi
    by_cases small : j < i
    · exact old j lo small
    have same : j=i := by omega
    subst j
    have off := still i vi (Nat.lt_succ_self _)
    have paid := pulsePrior96 h f pos uv vi (by omega) (by omega) run slope
    have mid := guardC96 h uv vi run old (fun k l r => still k l (by omega))
      (f _ wt) off (cost i (by omega) wt) paid
    exact ⟨guardD96 h big (by omega) old off,mid,guardJ96 h wide (by omega) old off mid⟩

theorem flipFork96 (h : Fork94 s u d a e) : Fork94 s u d e a := by
  refine ⟨?_,h.single,h.middle,h.outerR,h.outerL,h.rightOff,h.leftOff⟩
  rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

theorem flipRun96 (run : held94 s u v d a e) : held94 s u v d e a := by
  intro k l r
  have h := run _ l r
  exact ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩

theorem flipScore96 (s : Strategy) (w : ℕ) (d a e : D) :
    score94 s w d e a = score94 s w d a e := by
  unfold score94
  omega

#print axioms holdThree96
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Trim96S.lean

```lean
import Hold96S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

/-- A stationary wing can be removed from the carried set. Its front
on its first date of return does not offset any of the previous costs. -/
theorem trimBill96 (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a)) :
    M s w d + M s w (opp d) + M s w (opp a) + M s w (opp e) +
      M s u a + M s u e + 2 + loss94 s u w ≤
    (w:ℤ) + (front s w ((carrier94 a e).erase (opp a))).card := by
  have mem : opp a ∈ carrier94 a e := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have cut : front s v ((carrier94 a e).erase (opp a)) = front s v (carrier94 a e) := by
    apply restricted (erase_subset _ _)
    intro i mi q
    exact mem_erase.mpr ⟨fun eq => still v le_rfl vw (eq ▸ q),mi⟩
  have hold (j : ℕ) (lo : v ≤ j) (hi : j ≤ w) : M s j (opp a) = M s v (opp a) := by
    induction j,lo using Nat.le_induction with
    | base => rfl
    | succ i vi ih => rw [stationary (still _ vi hi),ih (by omega)]
  have carry := rearMono94O s ((carrier94 a e).erase (opp a)) vw.le
  change credit s v ((carrier94 a e).erase (opp a)) - (rearTotal94O s v:ℤ) ≤
    credit s w ((carrier94 a e).erase (opp a)) - (rearTotal94O s w:ℤ) at carry
  have rm (i : ℕ) : mass s i ((carrier94 a e).erase (opp a)) =
      mass s i (carrier94 a e) - M s i (opp a) := sum_erase_eq_sub mem
  have bill := carrierBill96 h uv
  unfold credit at carry
  rw [cut,rm,rm,massCarrier94 s v h.shape,massCarrier94 s w h.shape] at carry
  have z := hold w vw.le le_rfl
  unfold loss94 spare94 at bill ⊢
  omega

set_option maxHeartbeats 2300000 in
theorem oneOld96 (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (big : 4*(u:ℤ)+1 ≤ high s u) (wide : (u:ℤ) ≤ span s u d)
    (three : threeHeld96 s u w d e) (off : ¬active s w d) :
    active s w (opp e) := by
  by_contra quiet
  have bill := trimBill96 h uv vw still
  have pos : opp d ∈ (carrier94 a e).erase (opp a) ∧
      ∀ i ∈ (carrier94 a e).erase (opp a), i = d ∨ i = opp e ∨ i = opp d := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
  have cut : front s w {opp d} = front s w ((carrier94 a e).erase (opp a)) := by
    apply restricted (singleton_subset_iff.mpr pos.1)
    intro i mi q
    rcases pos.2 i mi with rfl|rfl|rfl
    · exact False.elim (off q)
    · exact False.elim (quiet q)
    exact mem_singleton_self _
  rw [←cut] at bill
  have side : sides (opp d) (opp a) (opp e) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := faceWidth94 s w side
  have way := uv.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have p := move_parity h.middle
  have q := move_parity h.single
  have r := move_parity h.outerR
  have d₀ := massParity96 s w d (by omega)
  have c₀ := massParity96 s w (opp d) (by omega)
  have j₀ := massParity96 s w (opp e) (by omega)
  have g₀ := bonus_upper s w (opp a)
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  have rise := height_change s w (opp a)
  have tax := positiveLoss96 s u w
  have d₁ := height_rate s u d
  have g₁ := height_rate s u (opp a)
  have j₁ := height_rate s u (opp e)
  rw [side_high s u h.shape] at big
  unfold span at wide
  unfold active at quiet
  obtain ⟨ba,be,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at a₀
  rw [be] at e₀
  rw [bc] at c₀ cap
  rw [bg] at g₀
  rw [bj] at j₀
  rcases alt with z₀|z₀ <;> rw [z₀] at a₀ e₀ d₀ c₀ j₀ g₀ cap <;> omega

#print axioms oneOld96
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Return96S.lean

```lean
import Trim96S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

theorem centralEnd96 (g : Gate94 s u t d a e) (eq : moves s t = {a,d,e})
    (run : ∀ k, u ≤ k → k < t → active s k (opp d)) : False := by
  have h := g.old.shape
  have side : sides a d (opp e) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have score : 0 ≤ score94 s t d a e := by
    have pay := fromTriple93 side (s:=s) (n:=t) (by rw [(opp_facts e).2,eq])
    unfold band93 at pay
    rw [(opp_facts e).2] at pay
    have z := tax93 s t (opp e)
    have x := tax93 s t (opp a)
    have bank := bank93 s t
    obtain ⟨ba,_⟩ := sign_pattern h
    unfold score94
    omega
  have gap := g.gap
  have p := middleHeight95 g eq
  have x := rate_from s d (show u ≤ t by omega)
  have y := height_run (show u ≤ t by omega) run
  have z := fourHigh93 g.prior (by omega)
  have a₀ := h_lo s u d
  have e₀ := h_lo s u (opp d)
  have charge := positiveLoss96 s u t
  omega

theorem wingReturn96 (g : Gate94 s u t d a e) (uv : u < v) (vt : v < t)
    (run : held94 s u v d a e) (orient : (i=a ∧ j=e) ∨ (i=e ∧ j=a))
    (miss : ¬active s v (opp i)) :
    ∃ r, v < r ∧ r < t ∧ active s r (opp i) := by
  have h := g.old.shape
  have prior : priorFour93 s u := fun k l => g.prior _ (by omega)
  have big := fourHigh93 prior g.pos
  have wide := width96 prior d
  have low (k : ℕ) (uk : u < k) (kt : k < t) : 1 ≤ score94 s k d a e := by
    have money := bank93 s t
    have cost := g.within _ uk kt
    omega
  by_contra bad
  have still (k : ℕ) (l : v ≤ k) (r : k < t) : ¬active s k (opp i) := by
    rcases l.eq_or_lt with z|z
    · exact z ▸ miss
    exact fun y => bad ⟨k,z,r,y⟩
  have three : threeHeld96 s u t d j := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact holdThree96 g.old g.prior g.pos uv vt.le le_rfl run still g.slope low
    refine holdThree96 (flipFork96 g.old) g.prior g.pos uv vt.le le_rfl
      (flipRun96 run) still ?_ ?_
    · intro k l r
      rw [flipScore96 s (k+1),flipScore96 s k]
      exact g.slope k l r
    intro k l r
    rw [flipScore96]
    exact low k l r
  rcases g.final with eq|eq
  · have no : ¬active s t d ∧ ¬active s t (opp a) := by
      have pos : d ∉ ({a,opp e,opp d} : Finset D) ∧ opp a ∉ ({a,opp e,opp d} : Finset D) := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
      rw [←eq] at pos
      simpa [moves] using pos
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no.1 (guardD96 g.old big (by omega) three no.2)
    exact no.2 (oneOld96 (flipFork96 g.old) uv.le vt still big wide three no.1)
  exact centralEnd96 g eq (fun k l r => (three k l r).2.1)

#print axioms wingReturn96
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Circuit97.lean

```lean
import Reach97
import Return96S

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- A possible win must pass through a four-direction turn with an
opposite pair and two wings. The first old direction to stop is a
wing. It must return before the first three-direction turn. -/
theorem detour97 {m : ℕ} (win : Contained (play s m)) :
    ∃ k v w t d a e i,
      k < v ∧ v+1 < w ∧ w < t ∧ t < m ∧ Gate94 s k t d a e ∧
      (i = a ∨ i = e) ∧ held94 s k v d a e ∧
      active s v d ∧ active s v (opp d) ∧
      ¬active s v (opp i) ∧ active s w (opp i) ∧
      2 + (credit s t univ - 3) + (credit s k univ - 3) + spare94 s v +
          tick94 v a ≤ ((front s v {d}).card:ℤ) ∧
      span s k d + 2 + 2*(credit s t univ - 3) ≤ span s k i ∧
      span s k i + 2*(credit s t univ - 3) ≤ 2*(k:ℤ) := by
  obtain ⟨k,t,d,a,e,tm,g⟩ := forced94 s m win
  obtain ⟨v,kv,vt,run,dv,ov,miss⟩ := firstPause95 g
  have claim : ∃ i j, ((i=a ∧ j=e) ∨ (i=e ∧ j=a)) ∧ ¬active s v (opp i) := by
    rcases miss with x|x
    · exact ⟨a,e,.inl ⟨rfl,rfl⟩,x⟩
    exact ⟨e,a,.inr ⟨rfl,rfl⟩,x⟩
  obtain ⟨i,j,orient,x⟩ := claim
  obtain ⟨w,vw,wt,back⟩ := wingReturn96 g kv vt run orient x
  have big := fourHigh93 (s:=s) (n:=k) (fun y hy => g.prior y (by omega)) g.pos
  have side : Fork94 s k d i j := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.old
    exact swap96 g.old
  have keep : held94 s k v d i j := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact run
    exact reflect96 run
  have gap : v+1 < w := by
    have par := move_parity side.outerL
    have rise := height_run (s:=s) (d:=opp i) kv.le (fun r l h => (keep r l h).2.2.1)
    have now := move_parity back
    have mono := height_mono s (opp i) (show v ≤ v+1 by omega)
    by_contra! bad
    have eq : w = v+1 := by omega
    rw [eq] at now
    unfold active at x
    omega
  have same (n : ℕ) : score94 s n d i j = score94 s n d a e := by
    unfold score94
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have atK := g.atK
  have later := g.within (v+1) (by omega) (by omega)
  rw [←same] at atK later
  have cap := widthPin97 side
  have width := wingToll95 side big kv keep ov x
  have bank := bank93 s k
  have spare := sparePos94 s v
  have off := side.leftOff
  have rise := rate_from s i (show k+1 ≤ v+1 by omega)
  unfold active at off
  unfold tick94 at width
  exact ⟨k,v,w,t,d,a,e,i,kv,gap,wt,tm,g,by tauto,run,dv,ov,x,back,
    loaded97 g kv run miss,by omega,by omega⟩

theorem fixedSkew97 (g : Gate94 s k t d a e)
    (rk : r+1 ≤ k) (md : ¬active s r d) (me : ¬active s r e)
    (stop : H s (t+1) e = H s (r+1) e)
    (run : ∀ j, r+1 ≤ j → j ≤ k → active s j d) :
    3*(k:ℤ) + 3 + 2*(credit s t univ-3) ≤ 2*span s k a := by
  obtain ⟨v,kv,vt,_,_,_,w⟩ := fixedPrice97 g rk md me stop run
  have big := fourHigh93 (s:=s) (n:=k) (fun y hy => g.prior y (by omega)) g.pos
  have dim := width96 (s:=s) (n:=k) (fun y hy => g.prior y (by omega)) d
  have cost := positiveLoss96 s k t
  have score := g.atK
  have bank := bank93 s k
  have spare := sparePos94 s v
  rw [side_high s k g.old.shape] at big
  unfold price96 tick94 at w
  unfold span at w dim ⊢
  omega

#print axioms detour97
#print axioms fixedSkew97


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Charge98.lean

```lean
import Circuit97

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- At a split the two supports along the projection axis are
stationary. Both endpoints can be rounded to the new colour. -/
theorem pair98 (h : pattern s t a b c) :
    ((front s t {a,b}).card:ℤ) ≤ arcLimit93 s t c + arcLimit93 s t (opp c) + 1 := by
  obtain ⟨x,y,_⟩ := pat_quiet h
  have card : (front s t {a,b}).card ≤
      (Icc (-arcLimit93 s t (opp c)) (arcLimit93 s t c)).card := by
    refine card_le_card_of_injOn (value c) ?_ (fun _ u _ v z => proj_unique h.1 u v z)
    intro p mp
    have m := capPoint93 y p mp
    rw [flip] at m
    exact mem_Icc.mpr ⟨by omega,capPoint93 x _ mp⟩
  obtain ⟨p,mp,z⟩ := active_iff.mp h.2.1
  have act : p ∈ front s t {a,b} := mem_filter.mpr ⟨mp,a,mem_insert_self _ _,z⟩
  have lo := capPoint93 y p act
  rw [flip] at lo
  have hi := capPoint93 x p act
  rw [Int.card_Icc] at card
  omega

theorem single98 (h : pattern s t a b c) :
    ((front s t {opp a}).card:ℤ) + M s t (opp a) ≤
    arcLimit93 s t (opp c) + arcLimit93 s t (opp b) + bonus (opp a) := by
  have face := sharpFace94 h.2.2.2.1
  have side : left (opp a) = opp c ∧ right (opp a) = opp b ∨
      left (opp a) = opp b ∧ right (opp a) = opp c := by
    rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  obtain ⟨_,y,z⟩ := pat_quiet h
  have eq (i : D) (off : ¬active s t i) : adjusted94 s t i = arcLimit93 s t i := by
    have mono := height_mono s i (show t ≤ t+1 by omega)
    unfold active at off
    unfold adjusted94 arcLimit93
    rw [show H s (t+1) i = H s t i by omega]
  rcases side with ⟨l,r⟩|⟨l,r⟩
  · rwa [l,r,eq _ y,eq _ z] at face
  rw [l,r,eq _ z,eq _ y] at face
  omega

theorem splitCharge98 (h : pattern s t a b c) :
    M s t a + M s t b + 2*M s t (opp a) - M s t (opp c) + 1 +
      (credit s t univ-3) + spare94 s t + edgeTax93 s t c +
      2*edgeTax93 s t (opp c) + edgeTax93 s t (opp b) ≤ (t:ℤ) + bonus (opp a) := by
  have sub : front s t univ ⊆ front s t {a,b} ∪ front s t {opp a} := by
    intro v hv
    obtain ⟨x,i,_,p⟩ := mem_filter.mp hv
    rcases h.2.2.2.2 i (active_iff.mpr ⟨v,x,p⟩) with rfl|rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨x,_,mem_insert_self _ _,p⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨x,_,mem_insert_of_mem (mem_singleton_self _),p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨x,_,mem_singleton_self _,p⟩)
  have cover := (card_le_card sub).trans (card_union_le _ _)
  have single := single98 h
  have pair := pair98 h
  unfold credit spare94 edgeTax93
  rw [side_mass s t h.1]
  omega

#print axioms splitCharge98


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Cross98.lean

```lean
import Charge98

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- The projected wing reached the corner estimate only if it
advanced at the penultimate step. -/
theorem reachCorner98 (h : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) :
    H s t (opp c) ≤ H s t b + baseH s t (opp a) + bonus b ∧
    (H s t (opp c) % 2 ≠ (t:ℤ)%2 →
     H s t (opp c) + 1 ≤ H s t b + baseH s t (opp a) + bonus b) := by
  obtain ⟨x,y⟩ := run_order h prior
  have rt : r < t := by rw [rn]; exact y.trans_le (idle_bounds s t a).1
  have z := corner s r (show sides a c b from
    h.1.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩))
  have m := height_run (s:=s) (d:=b) rt.le
    (fun j u v => (idle_bounds s t b).2.2 j (x.le.trans (rn ▸ u)) v)
  have g := rate_from s (opp c) rt.le
  have p : baseH s t (opp a) = H s r (opp a) := by rw [rn]
  refine ⟨by omega,?_⟩
  intro unaligned
  obtain ⟨q,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  change t = q+1 at eq
  have off : ¬active s q (opp c) := by
    intro a
    have u := move_parity a
    have v := height_change s q (opp c)
    unfold active at a
    rw [eq] at unaligned
    omega
  have u := rate_from s (opp c) (show r ≤ q by omega)
  unfold active at off
  rw [←eq] at off
  omega

set_option maxHeartbeats 1800000 in
theorem cross98 (h : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j) :
    high s t + lastIdle s t a + 1 + 2*(credit s t univ - 3 + spare94 s t) ≤
      4*(t:ℤ) + lastIdle s t (opp a) := by
  have low := splitCharge98 h
  have av := active_mass h.2.1
  have bv := active_mass h.2.2.1
  have dv := active_mass h.2.2.2.1
  have gv := short_step s t (opp c)
  change 2*M s t (opp c) - bonus (opp c) ≤ H s t (opp c) at gv
  have gl := bonus_upper s t (opp c)
  have up := (height_bills h).2
  unfold offsetH at up
  have ha := idle_run s t a
  have hd := idle_run s t (opp a)
  obtain ⟨cap,gap⟩ := reachCorner98 h prior rfl
  have e := tax93 s t (opp b)
  have x := tax93 s t c
  have g := tax93 s t (opp c)
  have trim : edgeTax93 s t (opp c) =
      M s t (opp c) - (H s t (opp c) + (2*bonus (opp c)-1)*(((t:ℤ)+1)%2))/2 := rfl
  rw [side_high s t h.1]
  obtain ⟨bb,_,bd,_,bg,sg⟩ := sign_pattern h.1
  rw [bb] at cap gap bv
  rw [bd] at low dv
  rw [bg] at gv gl trim
  rcases sg with j|j <;> rw [j] at low av bv dv gv gl up cap gap trim <;>
    by_cases par : H s t (opp c) % 2 = (t:ℤ)%2 <;> omega

#print axioms cross98


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Renew97S.lean

```lean
import Return96S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

theorem liftCarrier97S (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a)) :
    M s w d + M s w (opp d) + M s w (opp a) + M s w (opp e) +
      M s u a + M s u e + 2 + loss94 s u w ≤
    (w:ℤ) + (front s w {d}).card + (front s w {opp e,opp d}).card := by
  have bill := trimBill96 h uv vw still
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

theorem straightPair97S (s : Strategy) (w : ℕ) (h : sides a b c) :
    2*((front s w {a,b}).card:ℤ) ≤ H s (w+1) c + H s (w+1) (opp c) + 2 := by
  have card : (front s w {a,b}).card ≤
      (Icc (-adjusted94 s w (opp c)) (adjusted94 s w c)).card := by
    refine card_le_card_of_injOn (value c) ?_ (fun _ x _ y e => proj_unique h x y e)
    intro p mp
    have y := cover94 (opp c) p mp
    rw [flip] at y
    exact mem_Icc.mpr ⟨by omega,cover94 c _ mp⟩
  rw [Int.card_Icc] at card
  have x := h_lo s (w+1) c
  have y := h_lo s (w+1) (opp c)
  unfold adjusted94 at card
  obtain ⟨_,bc,_,_,bo,alt⟩ := sign_pattern h
  rw [bc,bo] at card
  rcases alt with z|z <;> rw [z] at card <;> omega

theorem leaveLag97S (h : Fork94 s u d a e) (uw : u < w) :
    H s (w+1) a ≤ (w:ℤ)-1 := by
  have x := h.leftOff
  have y := height_rate s u a
  have z := rate_from s a (show u+1 ≤ w by omega)
  by_cases act : active s w a
  · have p := move_parity act
    have q := height_change s w a
    unfold active at x
    omega
  unfold active at x act
  omega

set_option maxHeartbeats 2400000 in
theorem renewD97S (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (three : threeHeld96 s u w d e) (back : active s w (opp a)) :
    active s w d := by
  by_contra off
  have bill := liftCarrier97S h uv vw still
  rw [oneQuiet96 s w d off,card_empty] at bill
  have side : sides (opp e) (opp d) a := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have cap := straightPair97S s w side
  have way := uv.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have p := move_parity h.middle
  have q := move_parity h.single
  have r := move_parity h.outerR
  have d₀ := massParity96 s w d (by omega)
  have c₀ := massParity96 s w (opp d) (by omega)
  have j₀ := massParity96 s w (opp e) (by omega)
  have g₀ := active_mass back
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  have rise := height_change s w (opp a)
  have tax := positiveLoss96 s u w
  have z₀ := leaveLag97S h (by omega : u < w)
  have g₁ := height_rate s u (opp a)
  rw [side_high s u h.shape] at big
  obtain ⟨ba,be,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at a₀
  rw [be] at e₀
  rw [bc] at c₀
  rw [bg] at g₀
  rw [bj] at j₀
  rcases alt with z₁|z₁ <;> rw [z₁] at a₀ e₀ d₀ c₀ j₀ g₀ <;> omega

#print axioms renewD97S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rejoin97S.lean

```lean
import Renew97S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

set_option maxHeartbeats 2200000 in
theorem originalCost97S (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (three : threeHeld96 s u w d e) (back : active s w (opp a)) :
    H s w d + H s w (opp d) + H s w (opp a) + H s w (opp e) +
      H s u a + H s u e + 2 + 2*tick94 w a ≤
    2*(w:ℤ) + 2*((front s w {d}).card:ℤ) + 2*((front s w {opp e,opp d}).card:ℤ) := by
  have bill := liftCarrier97S h uv vw still
  have way := uv.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have p := move_parity h.middle
  have q := move_parity h.single
  have r := move_parity h.outerR
  have d₀ := massParity96 s w d (by omega)
  have c₀ := massParity96 s w (opp d) (by omega)
  have j₀ := massParity96 s w (opp e) (by omega)
  have g₀ := active_mass back
  have a₀ := bonus_upper s u a
  have e₀ := bonus_upper s u e
  have tax := positiveLoss96 s u w
  unfold tick94
  obtain ⟨ba,be,bc,bg,bj,alt⟩ := sign_pattern h.shape
  rw [ba] at a₀ ⊢
  rw [be] at e₀
  rw [bc] at c₀
  rw [bg] at g₀
  rw [bj] at j₀
  rcases alt with z₁|z₁ <;> rw [z₁] at a₀ e₀ d₀ c₀ j₀ g₀ ⊢ <;> omega

theorem noDouble97S (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (three : threeHeld96 s u w d e) (back : active s w (opp a))
    (sane : 1 ≤ score94 s w d a e) (off : ¬active s w (opp d)) :
    active s w (opp e) := by
  by_contra quiet
  have bill := originalCost97S h uv vw still three back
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
  have way := uv.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have x₁ := height_mono s (opp e) way
  have y₁ := height_mono s (opp a) way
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

theorem renewJ97S (h : Fork94 s u d a e) (uv : u ≤ v) (vw : v < w)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (wide : (u:ℤ) ≤ span s u d)
    (three : threeHeld96 s u w d e) (back : active s w (opp a))
    (onC : active s w (opp d)) (quiet : ¬active s w (opp e)) :
    active s w a ∧ active s w e := by
  have bill := originalCost97S h uv vw still three back
  have cut : front s w {opp d} = front s w {opp e,opp d} := by
    apply restricted (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
    intro i m q
    exact (mem_insert.mp m).resolve_left (fun z => quiet (z ▸ q))
  rw [←cut] at bill
  have side : sides (opp d) (opp a) (opp e) := by
    rcases h.shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> unfold sides <;> decide
  have way := uv.trans vw.le
  have x := height_run (s:=s) (d:=d) way (fun k l q => (three k l q).1)
  have y := height_run (s:=s) (d:=opp d) way (fun k l q => (three k l q).2.1)
  have z := height_run (s:=s) (d:=opp e) way (fun k l q => (three k l q).2.2)
  have p := move_parity h.outerR
  have cap := faceWidth94 s w h.shape
  have edge := (edgeWidth94 side onC).2 quiet (by omega)
  have rise := height_change s w (opp a)
  have a₀ := h.leftOff
  have e₀ := h.rightOff
  have ra := rate_from s a (show u+1 ≤ w by omega)
  have re := rate_from s e (show u+1 ≤ w by omega)
  have la := height_change s w a
  have le := height_change s w e
  unfold active at a₀ e₀ quiet ⊢
  unfold span at wide
  unfold tick94 at bill
  obtain ⟨_,_,bc,_,_,alt⟩ := sign_pattern h.shape
  rw [bc] at edge
  rcases alt with z|z <;> rw [z] at cap edge <;> omega

#print axioms noDouble97S
#print axioms renewJ97S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rush97S.lean

```lean
import Rejoin97S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ}

set_option maxHeartbeats 2500000 in
theorem renewC97S (h : Fork94 s u d a e) (uv : u < v) (vw : v < w)
    (run : held94 s u v d a e)
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp a))
    (big : 4*(u:ℤ)+1 ≤ high s u)
    (three : threeHeld96 s u w d e) (back : active s w (opp a))
    (low : 1 ≤ score94 s w d a e)
    (highCost : (v:ℤ) - u ≤ high s w - 4*(w:ℤ)) : active s w (opp d) := by
  by_contra off
  have onJ := noDouble97S h uv.le vw still big three back low off
  have bill := originalCost97S h uv.le vw still three back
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
  have late := (consistent96 h uv vw.le run still).1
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

theorem lastGate97S (g : Gate94 s u t d a e) (uw : u < w) (wt : w < t)
    (run : ∀ k, u ≤ k → k < w → active s k (opp d))
    (mid : active s w d) (one : active s w (opp d))
    (g₁ : active s w (opp a)) (g₂ : active s w (opp e)) :
    active s w a ∨ active s w e := by
  by_contra! both
  have h := g.old.shape
  have new : Fork94 s w d a e := ⟨h,one,mid,g₁,g₂,both.1,both.2⟩
  by_cases last : w+1=t
  · subst t
    rcases g.final with eq|eq
    · have no : ¬active s (w+1) d ∧ ¬active s (w+1) (opp a) := by
        have pos : d ∉ ({a,opp e,opp d} : Finset D) ∧
            opp a ∉ ({a,opp e,opp d} : Finset D) := by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide
        rw [←eq] at pos
        simpa [moves] using pos
      have big := fourHigh93 (s:=s) (n:=w) (fun i l => g.prior _ (by omega))
        (by have := g.pos; omega)
      have held : threeHeld96 s w (w+1) d e := by
        intro k l r
        rw [show k=w by omega]
        exact ⟨mid,one,g₂⟩
      exact no.1 (guardD96 new big (Nat.le_succ _) held no.2)
    apply centralEnd96 g eq
    intro k l r
    by_cases small : k < w
    · exact run k l small
    rw [show k=w by omega]
    exact one
  have x := g.slope _ uw (by omega)
  have y := pulseStep96 new
  omega

#print axioms renewC97S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Swarm97S.lean

```lean
import Rush97S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

theorem five97S (side : sides d a e)
    (m : active s w d) (c₀ : active s w (opp d)) (back : active s w (opp a))
    (rest : (active s w (opp e) ∧ (active s w a ∨ active s w e)) ∨
      (active s w a ∧ active s w e)) : 5 ≤ (moves s w).card := by
  have count (x y : D) (p : active s w x) (q : active s w y)
      (size : ({d,opp d,opp a,x,y} : Finset D).card = 5) : 5 ≤ (moves s w).card := by
    rw [←size]
    apply card_le_card
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact m
    · exact c₀
    · exact back
    · exact p
    exact q
  rcases rest with ⟨p,q|q⟩|⟨p,q⟩ <;> apply count _ _ p q <;>
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases d <;> decide

/-- At the first return of a paused wing, d and its opposite are still
moving. The other wing cannot leave unless both originally quiet
directions move. The return therefore costs at least one excess step. -/
theorem returnCost97S (g : Gate94 s u t d a e)
    (uv : u < v) (vw : v < w) (wt : w < t) (run : held94 s u v d a e)
    (orient : (i=a ∧ j=e) ∨ (i=e ∧ j=a))
    (still : ∀ k, v ≤ k → k < w → ¬active s k (opp i))
    (back : active s w (opp i)) :
    threeHeld96 s u w d j ∧ active s w d ∧ active s w (opp d) ∧
      (¬active s w (opp j) → active s w i ∧ active s w j) ∧
      5 ≤ (moves s w).card ∧ (v:ℤ) - u + 1 ≤ high s t - 4*(t:ℤ) := by
  have prior : priorFour93 s u := fun k l => g.prior _ (by omega)
  have wide := width96 prior d
  have big := fourHigh93 prior g.pos
  have fork : Fork94 s u d i j := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.old
    exact flipFork96 g.old
  have go : held94 s u v d i j := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact run
    exact flipRun96 run
  have same (k : ℕ) : score94 s k d i j = score94 s k d a e := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact flipScore96 _ _ _ _ _
  have low (k : ℕ) (l : u < k) (r : k < t) : 1 ≤ score94 s k d i j := by
    rw [same]
    have money := bank93 s t
    have cost := g.within _ l r
    omega
  have drop (k : ℕ) (l : u < k) (r : k+1 < t) :
      score94 s (k+1) d i j ≤ score94 s k d i j := by
    rw [same,same]
    exact g.slope _ l r
  have three := holdThree96 fork g.prior g.pos uv vw.le wt.le go still drop low
  have toll := pulsePrior96 fork g.prior g.pos uv vw.le wt.le (by omega) go drop
  have mid := renewD97S fork uv.le vw still big three back
  have one := renewC97S fork uv vw go still big three back (low _ (by omega) wt) toll
  have two := renewJ97S fork uv.le vw still wide three back one
  have cnt : 5 ≤ (moves s w).card := by
    apply five97S fork.shape mid one back
    by_cases x : active s w (opp j)
    · refine .inl ⟨x,?_⟩
      have r : ∀ k, u ≤ k → k < w → active s k (opp d) :=
        fun k l h => (three k l h).2.1
      rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact lastGate97S g (by omega) wt r mid one back x
      exact (lastGate97S g (by omega) wt r mid one x back).symm
    exact .inr (two x)
  have rise := high_step s w
  have future := over_span (s:=s) (show w+1 ≤ t by omega) 4 (fun k _ r => g.prior k r)
  exact ⟨three,mid,one,two,cnt,by omega⟩

#print axioms returnCost97S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rebound97S.lean

```lean
import Swarm97S
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n t u v r : ℕ} {a b c d e i : D}

variable {w : ℕ} {j : D}

/-- Dates v and w mark the first wing pause and its first return.
The roles i,j record which of a,e lies opposite that wing. -/
structure Rebound97S (s : Strategy) (u v w t : ℕ) (d a e i j : D) : Prop where
  gate : Gate94 s u t d a e
  orient : (i=a ∧ j=e) ∨ (i=e ∧ j=a)
  start : u < v
  gap : v+1 < w
  endLt : w < t
  parity : (w:ℤ)%2 = (v:ℤ)%2
  held : held94 s u v d a e
  quiet : ∀ k, v ≤ k → k < w → ¬active s k (opp i)
  restored : active s w (opp i)
  others : threeHeld96 s u w d j
  middle : active s w d
  single : active s w (opp d)
  swap : ¬active s w (opp j) → active s w i ∧ active s w j
  count : 5 ≤ (moves s w).card
  toll : (v:ℤ) - u + 1 ≤ high s t - 4*(t:ℤ)

theorem rebound97S (g : Gate94 s u t d a e) :
    ∃ v w i j, Rebound97S s u v w t d a e i j := by
  obtain ⟨v,uv,vt,run,_,_,miss⟩ := firstPause95 g
  have pick : ∃ i j, ((i=a ∧ j=e) ∨ (i=e ∧ j=a)) ∧ ¬active s v (opp i) := by
    rcases miss with x|x
    · exact ⟨a,e,.inl ⟨rfl,rfl⟩,x⟩
    exact ⟨e,a,.inr ⟨rfl,rfl⟩,x⟩
  obtain ⟨i,j,orient,off⟩ := pick
  obtain ⟨r,vr,rt,y⟩ := wingReturn96 g uv vt run orient off
  let S := (range t).filter (fun k => v < k ∧ active s k (opp i))
  have m : r ∈ S := mem_filter.mpr ⟨mem_range.mpr rt,vr,y⟩
  let w := S.min' ⟨r,m⟩
  obtain ⟨small,vw,back⟩ := mem_filter.mp (show w ∈ S from min'_mem _ _)
  have wt := mem_range.mp small
  have still (k : ℕ) (l : v ≤ k) (q : k < w) : ¬active s k (opp i) := by
    intro act
    rcases l.eq_or_lt with z|z
    · exact off (z.symm ▸ act)
    have m : k ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),z,act⟩
    exact (not_le_of_gt q) (min'_le _ _ m)
  obtain ⟨three,mid,one,two,cnt,pay⟩ := returnCost97S g uv vw wt run orient still back
  have even : (w:ℤ)%2 = (v:ℤ)%2 := by
    rw [move_parity back]
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (consistent96 g.old uv vw.le run still).2
    exact (consistent96 (flipFork96 g.old) uv vw.le (flipRun96 run) still).2
  exact ⟨v,w,i,j,g,orient,uv,by omega,wt,even,run,still,back,three,mid,one,two,cnt,pay⟩

theorem mustRebound97S (s : Strategy) (m : ℕ) (win : Contained (play s m)) :
    ∃ u v w t d a e i j, t < m ∧ Rebound97S s u v w t d a e i j := by
  obtain ⟨u,t,d,a,e,lt,g⟩ := forced94 s m win
  obtain ⟨v,w,i,j,b⟩ := rebound97S g
  exact ⟨u,v,w,t,d,a,e,i,j,lt,b⟩

#print axioms rebound97S
#print axioms mustRebound97S
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lead98.lean

```lean
import Cross98
import Rebound97S

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t n k : ℕ} {a b c d : D}
variable {e : D} {v r : ℕ}

/-- The deficit required for the first split must already be present
when the isolated direction begins its uninterrupted run. -/
theorem earlier98 (h : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j)
    (rn : r = lastIdle s t (opp a)) :
    high s r + 1 + 2*(credit s t univ - 3 + spare94 s t) ≤ 4*(r:ℤ) := by
  have x := cross98 h prior
  have y := final_run_bound h prior
  have lt := (run_order h prior).2
  have ut := (idle_bounds s t a).1
  have z := over_span (s:=s) lt.le 3 (fun j _ p =>
    before_split s j (fun i l => prior i (by omega)))
  rw [rn]
  omega

theorem firstFall98 (h : pattern s t a b c) (prior : ∀ j < t, ¬splitAt s j) :
    ∃ n, priorFour93 s n ∧ (moves s n).card = 3 ∧ 4*(n:ℤ)+2 ≤ high s n ∧
      (n:ℤ)+3+2*(credit s t univ-3+spare94 s t) ≤ lastIdle s t (opp a) := by
  have endAt := earlier98 h prior rfl
  have bank := bank93 s t
  have spare := sparePos94 s t
  let r := lastIdle s t (opp a)
  have rt : r ≤ t := (idle_bounds s t (opp a)).1
  have ex : ∃ n, n < r ∧ (moves s n).card < 4 := by
    by_contra! fail
    have hi := fourHigh93 fail (middle_positive h)
    unfold r at hi
    omega
  classical
  let n := Nat.find ex
  obtain ⟨nr,small⟩ := Nat.find_spec ex
  have p : priorFour93 s n := by
    intro j l
    exact le_of_not_gt (fun q => Nat.find_min ex l ⟨by change j < n at l; unfold n at l; omega,q⟩)
  have eq := (firstThree93 p small).1
  obtain ⟨k,d,i,e,g⟩ := gate94 p small
  obtain ⟨v,w,_,_,b⟩ := rebound97S g
  have height := b.toll
  have lt := b.start
  have z := over_span (s:=s) nr.le 3 (fun j _ a =>
    before_split s j (fun i l => prior i (by omega)))
  unfold r at nr z
  unfold n at height
  exact ⟨_,p,eq,by unfold n; omega,by unfold n; omega⟩

#print axioms earlier98
#print axioms firstFall98


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

</details>
