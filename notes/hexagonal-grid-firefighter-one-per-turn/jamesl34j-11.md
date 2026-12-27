# A fire front must split around an old path

Partial Lean results by jamesl34j with Codex (GPT-6), for [one firefighter per turn on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

**A sufficiently deep, narrow wave needs at least two active branches besides its tip, separated by the earlier fire.** Otherwise one firefighter can close the wave. The separation test allows a connecting walk even through protected sites. The proof also gives bounds on speed in a strip and on how often entire gaps must persist between burned sites.

These are sufficient conditions for containment and necessary conditions for the negative conjecture. We have not constructed a legal play meeting a sufficient condition. The full question remains open.

Use coordinates A(x,y), B(x,y) with A(x,y) adjacent to B(x,y), B(x,y+1), B(x+1,y+1). In the game of [PR #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) they are (u−x,v+x−y,ε), with ε=0 on A and ε=1 on B. Both offsets are free.

## Testing a single wave

Choose any positive turn T. Call sites first burning on T fresh and sites burned earlier old. Take a fresh tip p=A(0,h) and integers W,R≥0. Require the following.

* Every old site has x≤0.
* Every fresh site is A(x,y) with −R≤x≤0 and 0≤y≤W.
* Some old site c has 0≤y≤W and x≤−10(W+R+2).

An active site is fresh and has at least one neighbor that is neither burned nor protected at T. Remove the old sites and the tip from the slab x(c)<x≤0. Keep every other site of the slab, including the protected sites.

**If all active sites other than p are connected to one another in this remaining graph, containment is possible.** This is `cap_joined`. Equivalently, if containment is impossible, `separated_wave` gives two distinct active sites other than p that cannot be joined there. It follows in particular that either of these simpler observations suffices.

* At most one other active site exists, by `cap_active_pair`.
* At most one other fresh site exists, by `cap_pair`.

The tip need not be highest. A first A arrival on x=m gives the old x inequality after translating by −m. In a fixed strip with bounded lag, the source supplies sufficient depth at all late record dates. Hence a pattern with only two simultaneous first arrivals at those dates cannot persist under noncontainment.

## Two orientations of one walk

Keep x unchanged and reflect the labels to x−y on A and x−y+1 on B. Both orientations preserve the honeycomb edges. Put Z=2y−ε and Z′=2x−Z for their respective vertical levels before any label translations. In the reflected orientation add W+R to the labels to keep the fresh wave nonnegative. The Lean proof transforms strategies and histories under this reflection.

Take a walk P from p to c through old sites after the first step. For another fresh q=A(i,b), count the passages of P from q's level to the next higher one to the right of q, in each of the two level systems. Use the x of the lower endpoint. Count upward passages positively and downward passages negatively. Write C₁ and C₂ for the two counts.

For a site v let

    J(v) = 1{ Z(v)>2b and Z′(v)>2(i−b) }.

The central identity is

    C₁+C₂ = J(c)−J(p) = −J(p).

For a step crossing the Z threshold, the lower endpoint has Z=2b and thus has color A. Its x cannot equal i since that would be q. There Z′ differs from 2(i−b) by 2(x−i). Therefore Z′ is strictly above its threshold at both endpoints exactly when this step is counted. Crossing the Z′ threshold is symmetric. A simultaneous crossing would need an A endpoint equal to q, which the walk avoids. Thus the two signed contributions add to the change in J on each step. The endpoint c has x<i so J(c)=0.

In either orientation prepend the edge from its first spiral guard to p. The discrepancies between the indicator called `above` and the extended counts at q are

    D₁ = 1{ b≥h } − C₁,        D₂ = 1{ i−b≥−h } − C₂.

The prepended downward step accounts for the equality case when i<0. For i=0 a tie would give q=p, excluded. The two predicates cannot both hold, and both fail exactly when J(p)=1. Thus

    D₁+D₂=1.

Exactly one orientation gives even discrepancy at q.

## Why parity suffices

The lemma `cap_side` starts the closing spiral in an orientation where every relevant off-tip site has even discrepancy. A site matters only if it has an available successor other than that orientation's first guard. The first guard is B(0,h+1) in the original orientation and B(0,h) in the reflected one, expressed in original coordinates.

The construction uses the closing spiral from our earlier row argument. With w equal to the chosen tip label plus two, first request B(0,w−1) and A(1,w−1) in that orientation. The following legs request the listed pairs in order, taking (a,b) to be the endpoint of the preceding leg.

| First site | Second site | Length |
| --- | --- | --- |
| B(a+i,b+1−i) | A(a+i,b−i) | w−1 |
| B(a+1−i,b+2−2i) | A(a−i,b−2i) | w |
| B(a+1−2i,b+1−i) | A(a−2i,b−i) | 2w+R |
| B(a+1−i,b+i) | A(a−i,b+i) | continue |

Each leg starts with i=1. The functions 2x−ε, 2(x−y)+ε, −2y+ε and −2x+ε−2R change by at most one per edge. They show the requested guards are in time. The local inequalities prevent crossing the spiral. On a first-arrival path above the initial wave, the change in the signed count is exactly the change in `above`. This propagates agreement modulo two. The tip's own first step is treated separately. At x≥0 the count is zero, so parity agreement forces the binary indicator to vanish. The same reasoning excludes arrivals above the entire finite walk, giving a finite enclosing region.

This proves that under noncontainment, there are active off-tip sites of both parities. The Lean theorem `opposite_sides` also tracks a successor avoiding the first guard in each orientation.

Finally the index 1{Z≥2h}−C₁, using the unextended walk, stays constant on every walk through the slab avoiding the old sites and p. Its change across an upward edge vanishes by the signed-count difference formula. The far endpoint lies to the left, and a site at level 2h on x=0 would be p itself. At each off-tip fresh site this index equals D₁. Opposite parities therefore force the separation in the single-wave test.

## A finite speed test

Now take x=0 at the source and translate the y labels as needed. Fix nonnegative integer W. Suppose every burn through turn K is in 0≤y≤W, some A(N,H) has burned by K, and K≥2W+2.

The Lean theorem `speed_width` shows that **if one firefighter cannot contain the fire**, then

    2(W+1)(N−2W−1)₊ + (N−16W−16)₊ ≤ (W+1)K,

where positive part is denoted by a subscript plus. Thus violating this inequality suffices for containment. For example, in width W=10 at K=2N the bound requires N≤638. An arrival at N=639 by turn 1278 within that strip would imply containment. The threshold is illustrative. We do not have an example of such a play.

For N≥16W+16 one can write the same test as

    N ≤ 16W+16 + (W+1)(K−2N+4W+2).

Under noncontainment, a bounded delay K−2N from the fastest possible arrival requires W=Ω(√N). In a fixed strip the maximum x coordinate divided by time has upper limit at most (W+1)/(2W+3). The latter follows by applying the test to the leading A at each date, since a B is at most one row farther right. These asymptotic consequences are elementary rearrangements on paper.

## A record date and its oblique rows

The next geometric step is `cap_record`. Look at the first date T when any A(m,y) burns. Call the sites first burning on T fresh. All are A sites by parity. Choose the largest fresh y on x=m, say h. Write d=x−y. A row with d fixed is a zigzag of sites

    …, B(d+j,j), A(d+j,j), B(d+j+1,j+1), A(d+j+1,j+1), …

Each row in this argument fixes d. Use a cutoff Q≥T and a later cutoff K≥Q. A row is intact if for **any two A sites already burning there by Q**, the intervening zigzag segment has entirely burned by K. The Lean predicate is `intact`.

Suppose m≥15W+16. If every fresh A has d strictly greater than at the source and belongs to an intact row, containment is possible. Here is why.

* Fix a fresh A(i,b) with d=i−b. On any first-arrival path from the source to an A with larger d, there is an A(z,z−d) on this row. This follows from the clock 2d+ε, which changes by one per edge.
* If b≥h and i<m, apply this observation to the path to A(m,h). The crossing A is old, so z<m. The intact row lets the fire travel from there to A(i,b) in 2|i−z| steps. If i≥z, the remaining path to the tip needs at least 2(m−z)>2|i−z| steps. If i<z, it needs at least 2(m−h−d)≥2(m−i)>2|i−z|. Either possibility contradicts freshness. Hence A(m,h) is the unique highest fresh site.
* If an old A(j,b) has j>i, use the path to that old site. When i≥z its remaining length is at least 2(j−z). When i<z its remaining length is at least 2((z−d)−b)=2(z−i) by the height clock. The intact row would give arrival at A(i,b) by the old date. Thus no older A is to the right at the same height.
* When d<m−h, use the same path to the tip. Crossing the intact row to A(i,b) takes at most 2W steps, while the remainder to the tip takes at least 2(m−h−d). Freshness forces d≥m−h−W and hence i≥m−2W. The same bound is automatic if d≥m−h.

Translate x by −m. The row closing lemma `cap_rows` now applies with horizontal range 2W and height h. The source has translated x+y−ε≤−m+W≤−14W−16, enough for the closing spiral. Its first guards start beside the highest fresh site, and the earlier burn closes the last side. This uses the earlier `cap_rows` theorem as a lemma.

## Counting the obstruction

Take Q=K−2W−2. Under noncontainment, each integer record m in [15W+16,N−W−1] requires at least one fresh A either in a row d≤0 or in a row that fails the intact test. Every record date is at most Q, by the clock 2x−ε applied on the path to A(N,H). Count all rows of these two kinds containing an A by Q, and call their number D. Every row has at most W+1 A sites. A fresh site identifies its date and the record m uniquely. Consequently

    (N−16W−16)₊ ≤ (W+1)D.

Every row d from 1 to N−2W−1 has an A by Q. This time use the clock 2d+ε on the path to A(N,H). The remaining distance from that row is at least 2(N−H−d)≥2W+2.

A row with an A by Q needs two distinct protections by K, one on each side of that A along the zigzag. Otherwise it could burn outside the strip by K. If the intact test fails, choose the two A sites witnessing failure. They need an extra protection between them as well as the two outer ones. Rows with d≤0 have no charge in the positive range, so they too can contribute an additional unit. Since the rows are disjoint,

    2(N−2W−1)₊ + D ≤ K.

The two counts give the test. All finite estimates, the geometric reduction and its spiral continuation are verified in the standalone Lean proof below.

## Persistent gaps along a strip

The last two theorems consider a play for which all burns, at all times, stay in 0≤y≤W and x≥L. There is no speed assumption. Call a row with x−y=d broken if two A sites there burn but the intervening zigzag never burns completely. Equivalently, for some finite Q there is no K≥Q making that row intact. Count as exceptions the broken rows and all rows with d≤0. Write E(N) for the number of exceptions in [L−W,N].

Under noncontainment the Lean theorem `strip_density` gives a sharper estimate in this setting. Every arrival at A(N,H) would require

    (N−15W−15)₊ ≤ (W+1)E(N).

Fix a date Q by which A(N,H) has burned. On each of the finitely many unbroken rows in [L−W,N], all A sites present by Q eventually have their intervening segments burned. Choose one later cutoff K that works for these rows simultaneously. Each first A date on x=m, for m from 15W+16 through N, now requires a fresh A on an exceptional row by the record argument. Every such witness lies in [L−W,N] in the d coordinate. Since each row has at most W+1 A sites, the estimate follows.

In particular a play escaping to arbitrarily large x in this strip must have lower asymptotic density at least 1/(W+1) of broken positive rows if containment is impossible. The nonpositive indices contribute only a fixed constant and a path to arbitrarily large x visits every positive x on color A.

The final Lean theorem `cap_strip` proves containment directly from the hypothesis that every sufficiently large d is unbroken. Under noncontainment the inequality would bound x for every A and hence also every B. That leaves a finite set of sites, where strict growth cannot continue indefinitely. This is an existence result for a strategy. The original strip play itself need not stop.

## Verification

This extends [the narrow-wave result #1376](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1376) (Desk 21754, independently checked in Desk 21775). The additional parity and strip results below are for independent review.

The file reuses the game definitions of [PR #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) and elementary preliminary lemmas from [PR #1281](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1281). The closing strategy extends the spiral of [Dean et al., Section 2.4](https://arxiv.org/abs/2010.05060). The earlier row closing lemma is recovered as a special case of the parity test. The new record and counting arguments begin at `xClock`. This finite trigger uses no hypothesis on the speed after K, on the placement of earlier guards, or on the number of connected components of a general burning row.

Checked in Lean and Mathlib 4.33.1 with autoImplicit and relaxedAutoImplicit disabled and warnings treated as errors. All eleven reports use only propext, Classical.choice and Quot.sound.

## DualProof.lean

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Honeycomb firefighter. Two sides of an old walk, speed and strip density.
Game definitions from PR 81 (gabriellignelli). No conjecture imported.
The first sections establish the spiral and a separation criterion.
The new proofs give sufficient conditions without asserting their attainability.
-/

namespace Bio
namespace hexagonal_grid_firefighter_one_per_turn

/-- Vertices of the hexagonal grid: `(i, j, ε)`, `ε = 0` for sublattice `A`,
`ε = 1` for sublattice `B`. -/
abbrev V := ℤ × ℤ × Fin 2

/-- The three neighbours of a vertex in the honeycomb graph. -/
def nbrs (x : V) : Finset V :=
  if x.2.2 = 0 then
    {(x.1, x.2.1, 1), (x.1 - 1, x.2.1, 1), (x.1, x.2.1 - 1, 1)}
  else
    {(x.1, x.2.1, 0), (x.1 + 1, x.2.1, 0), (x.1, x.2.1 + 1, 0)}

/-- One turn of the game: the defender protects the vertex chosen by the strategy
(no effect if the strategy illegally chooses an infected vertex), then the
infection spreads to all unprotected neighbours of infected vertices. -/
def step (strat : ℕ → Finset V → Finset V → V) (t : ℕ)
    (st : Finset V × Finset V) : Finset V × Finset V :=
  let v := strat t st.1 st.2
  let prot' := if v ∈ st.1 then st.2 else insert v st.2
  (st.1 ∪ ((st.1.biUnion nbrs) \ prot'), prot')

/-- The play of a strategy: at time `0` the origin `(0, 0, 0)` is infected and
nothing is protected; each step is one turn (protect, then spread). -/
def play (strat : ℕ → Finset V → Finset V → V) : ℕ → Finset V × Finset V
  | 0 => ({(0, 0, 0)}, ∅)
  | t + 1 => step strat t (play strat t)

/-- A state is contained when every neighbour of every infected vertex is
protected or already infected: the spread has stopped. -/
def Contained (st : Finset V × Finset V) : Prop :=
  ∀ u ∈ st.1, ∀ w ∈ nbrs u, w ∈ st.1 ∨ w ∈ st.2

end hexagonal_grid_firefighter_one_per_turn
end Bio
namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
abbrev Strategy := ℕ → Finset V → Finset V → V
def origin : V := (0,0,0)
abbrev burn (s : Strategy) (t : ℕ) := (play s t).1
abbrev walls (s : Strategy) (t : ℕ) := (play s t).2

def rim (A : Finset V) := A.biUnion nbrs \ A

variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V}

theorem mem_rim : v ∈ rim A ↔ v ∉ A ∧ ∃ u ∈ A, v ∈ nbrs u := by
  simp only [rim, mem_sdiff, mem_biUnion, and_comm]

theorem wall_step (s : Strategy) (t : ℕ) :
    walls s (t+1) = if s t (burn s t) (walls s t) ∈ burn s t then walls s t
      else insert (s t (burn s t) (walls s t)) (walls s t) := by
  rfl

theorem burn_step (s : Strategy) (t : ℕ) :
    burn s (t+1) = burn s t ∪ ((burn s t).biUnion nbrs \ walls s (t+1)) := by
  rfl

theorem burn_mono (s : Strategy) : Monotone (burn s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [burn_step]
  exact subset_union_left

theorem walls_mono (s : Strategy) : Monotone (walls s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [wall_step]
  split
  · exact le_rfl
  · exact subset_insert _ _

theorem origin_burn (s : Strategy) (n : ℕ) : origin ∈ burn s n :=
  burn_mono s (Nat.zero_le n) (mem_singleton.mpr rfl)

theorem walls_card (s : Strategy) (t : ℕ) : (walls s t).card ≤ t := by
  induction t with
  | zero => exact le_of_eq (card_empty)
  | succ t ih =>
    rw [wall_step]
    split
    · omega
    · exact (card_insert_le _ _).trans (by omega)

theorem spread (hu : u ∈ burn s n) (hv : v ∈ nbrs u) :
    v ∈ burn s (n+1) ∨ v ∈ walls s (n+1) := by
  by_cases hw : v ∈ walls s (n+1)
  · exact Or.inr hw
  left
  rw [burn_step]
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hu,hv⟩,hw⟩)

theorem strict_growth (h : ¬ Contained (play s (n+1))) :
    (burn s n).card < (burn s (n+1)).card := by
  by_contra! e
  have eq := eq_of_subset_of_card_le (burn_mono s (Nat.le_succ n)) e
  apply h
  intro x hx y hy
  exact spread (eq.symm ▸ (show x ∈ burn s (n+1) from hx) : x ∈ burn s n) hy

theorem burn_free (s : Strategy) (n : ℕ) : Disjoint (burn s n) (walls s n) := by
  induction n with
  | zero => exact disjoint_empty_right _
  | succ n ih =>
    rw [burn_step, disjoint_union_left]
    constructor
    · rw [wall_step]
      split
      · exact ih
      · exact disjoint_insert_right.mpr ⟨by assumption, ih⟩
    · exact sdiff_disjoint

theorem rim_walls (h : Contained (play s n)) : rim (burn s n) ⊆ walls s n := by
  intro x hx
  obtain ⟨a,y,b,c⟩ := mem_rim.mp hx
  exact (h y b x c).resolve_left a

def X (p : V) := p.1
def Y (p : V) := p.2.1
def bit (p : V) : ℤ := p.2.2.val
def Z (p : V) := X p + Y p + bit p

theorem reverse_nbr (hu : u ∈ nbrs v) : v ∈ nbrs u := by
  rcases v with ⟨i,j,b⟩
  fin_cases b <;> simp [nbrs] at hu <;> rcases hu with rfl|rfl|rfl <;> simp [nbrs]

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
abbrev O := ℤ × ℤ
def A (o : O) (x y : ℤ) : V := (o.1 - x, o.2 + x - y, 0)
def B (o : O) (x y : ℤ) : V := (o.1 - x, o.2 + x - y, 1)
def ex (o : O) (v : V) := o.1 - v.1
def sy (o : O) (v : V) := o.2 + ex o v - v.2.1
variable {o : O} {x y : ℤ} {u v : V}
@[simp] lemma exA (o : O) (x y : ℤ) : ex o (A o x y) = x := by simp [ex,A]
@[simp] lemma exB (o : O) (x y : ℤ) : ex o (B o x y) = x := by simp [ex,B]
@[simp] lemma syA (o : O) (x y : ℤ) : sy o (A o x y) = y := by simp [sy,A,ex]
@[simp] lemma syB (o : O) (x y : ℤ) : sy o (B o x y) = y := by simp [sy,B,ex]
@[simp] lemma bitA (o : O) (x y : ℤ) : bit (A o x y) = 0 := rfl
@[simp] lemma bitB (o : O) (x y : ℤ) : bit (B o x y) = 1 := rfl
lemma types (o : O) (v : V) : v = A o (ex o v) (sy o v) ∨ v = B o (ex o v) (sy o v) := by
  rcases v with ⟨a,b,c⟩
  fin_cases c <;> simp [ex,sy,A,B]
lemma atA (h : u ∈ nbrs (A o x y)) :
    u = B o x y ∨ u = B o x (y+1) ∨ u = B o (x+1) (y+1) := by
  simp [A,B,nbrs] at *
  rcases h with rfl|rfl|rfl <;> simp <;> omega
lemma atB (h : u ∈ nbrs (B o x y)) :
    u = A o x y ∨ u = A o x (y-1) ∨ u = A o (x-1) (y-1) := by
  simp [A,B,nbrs] at *
  rcases h with rfl|rfl|rfl <;> simp <;> omega

def clock (o : O) (R t : ℤ) (v : V) : Prop :=
  2 * ex o v - bit v ≤ t ∧
  2 * (ex o v - sy o v) + bit v ≤ t ∧
  -2 * sy o v + bit v ≤ t ∧
  -2 * ex o v + bit v - 2*R ≤ t

def bounds (o : O) (w R : ℤ) (v : V) : Prop :=
  ex o v + sy o v - bit v < w ∧
  0 < sy o v - 2 * ex o v + 2*w ∧
  0 < 2 * sy o v - ex o v - bit v + 4*w ∧
  0 < ex o v + sy o v - bit v + 8*w + 3*R

def weak (o : O) (w R : ℤ) (v : V) : Prop :=
  ex o v + sy o v - bit v ≤ w ∧
  0 ≤ sy o v - 2 * ex o v + 2*w ∧
  0 ≤ 2 * sy o v - ex o v - bit v + 4*w ∧
  0 ≤ ex o v + sy o v - bit v + 8*w + 3*R

variable {w R j : ℤ}

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j : ℤ} {u v : V}
def site (o : O) (w R r : ℤ) : V :=
  let k := r / 2
  if r = 1 then B o 0 (w-1) else
  if r % 2 = 0 then
    if r ≤ 2*w then A o k (w-k) else
    if r ≤ 4*w then A o (2*w-k) (2*w-2*k) else
    if r ≤ 8*w+2*R then A o (4*w-2*k) (-k) else
    A o (-k-R) (k-8*w-2*R)
  else
    if r ≤ 2*w then B o (k+1) (w-k) else
    if r ≤ 4*w then B o (2*w-k) (2*w-2*k) else
    if r ≤ 8*w+2*R then B o (4*w-2*k-1) (-k) else
    B o (-k-R) (k-8*w-2*R+1)

def avoid (o : O) (w R j : ℤ) (v : V) : Prop :=
  ∀ r : ℤ, 1 ≤ r → r ≤ j → v ≠ site o w R r

set_option maxHeartbeats 2000000 in
lemma strictA (hw : 2 ≤ w) (_hr : 0 ≤ R)
    (a : clock o R j (A o x y)) (b : weak o w R (A o x y))
    (h : 1 ≤ x ∨ x+y < w)
    (d : avoid o w R j (A o x y)) : bounds o w R (A o x y) := by
  simp only [clock,weak,bounds,exA,syA,bitA] at a b ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra bad
  · apply d (2*x) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega
  · apply d (2*(x-y)) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega
  · apply d (-2*y) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega
  · apply d (-2*x-2*R) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega

set_option maxHeartbeats 2000000 in
lemma strictB (hw : 2 ≤ w) (_hr : 0 ≤ R)
    (a : clock o R j (B o x y)) (b : weak o w R (B o x y))
    (h : 2 ≤ x ∨ x+y-1 < w)
    (d : avoid o w R j (B o x y)) : bounds o w R (B o x y) := by
  simp only [clock,weak,bounds,exB,syB,bitB] at a b ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra bad
  · apply d (2*x-1) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega
  · apply d (2*(x-y)+1) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega
  · apply d (-2*y+1) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega
  · apply d (-2*x+1-2*R) (by omega) (by omega)
    unfold site
    split_ifs <;> first | omega | congr 1 <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j : ℤ} {u v : V}
variable {s : Strategy} {n t : ℕ}

def fresh (s : Strategy) (t : ℕ) (v : V) :=
  v ∈ burn s (t+1) ∧ v ∉ burn s t

def turn (s : Strategy) (t : ℕ) (o : O) (w R : ℤ) : Strategy :=
  fun k a b => if k ≤ t then s k a b else site o w R (k - (t:ℤ))

lemma copy (s : Strategy) (o : O) (w R : ℤ) (tn : n ≤ t+1) :
    play (turn s t o w R) n = play s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,play,ih (by omega)]
    simp only [step,turn,if_pos (show n ≤ t by omega)]

lemma prior (a : fresh s (t+1) v) :
    ∃ u, fresh s t u ∧ v ∈ nbrs u := by
  obtain ⟨h,nv⟩ := a
  rw [burn_step] at h
  obtain ⟨m,nw⟩ := mem_sdiff.mp ((mem_union.mp h).resolve_left nv)
  obtain ⟨u,mm,e⟩ := mem_biUnion.mp m
  refine ⟨u,⟨mm,?_⟩,e⟩
  intro oldu
  exact nw (walls_mono s (Nat.le_succ _) ((spread oldu e).resolve_left nv))

lemma prior_miss (a : fresh s n v) (hn : t ≤ n) :
    v ≠ s t (burn s t) (walls s t) := by
  intro e
  have nv : v ∉ burn s t := fun h => a.2 (burn_mono s hn h)
  have hw : v ∈ walls s (t+1) := by
    rw [wall_step,e]
    rw [if_neg (by rw [← e]; exact nv)]
    exact mem_insert_self ..
  exact disjoint_left.mp (burn_free s (n+1)) a.1
    (walls_mono s (Nat.succ_le_succ hn) hw)

lemma prior_avoid (a : fresh (turn s t o w R) (t+n) v) : avoid o w R n v := by
  intro r hr lr
  have h := prior_miss a (show t + r.toNat ≤ t+n by omega)
  simp only [turn, if_neg (show ¬ t + r.toNat ≤ t by omega)] at h
  rw [show ((t + r.toNat : ℕ) : ℤ) - (t:ℤ) = r by omega] at h
  exact h

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j : ℤ} {u v : V}
def level (o : O) (v : V) := 2*sy o v - bit v

def climb (o : O) (u v : V) : Prop :=
  level o v = level o u + 1 ∧ ex o u ≤ ex o v ∧ ex o v ≤ ex o u + 1

lemma uphill (o : O) (e : v ∈ nbrs u) : climb o u v ∨ climb o v u := by
  rcases types o u with a|a <;> rw [a] at e ⊢
  · rcases atA e with rfl|rfl|rfl <;> simp [climb,level] <;> omega
  · rcases atB e with rfl|rfl|rfl <;> simp [climb,level] <;> omega

lemma same (lo : level o u = level o v) (x : ex o u = ex o v) : u = v := by
  rcases u with ⟨i,j,k⟩
  rcases v with ⟨i',j',k'⟩
  simp [level,ex,sy,bit] at lo x ⊢
  omega

def mark (o : O) (q a : V) : ℤ :=
  if level o q = level o a ∧ ex o q < ex o a then 1 else 0

variable {p q a b c : V} {pool : Finset V}

lemma parallel (pq : climb o p q) (ab : climb o a b) (pa : p ≠ a) (qb : q ≠ b) :
    mark o p a = mark o q b := by
  have e : level o p = level o a → ex o p ≠ ex o a := fun h t => pa (same h t)
  have f : level o q = level o b → ex o q ≠ ex o b := fun h t => qb (same h t)
  unfold climb at pq ab
  unfold mark
  split_ifs <;> omega

def impossible := ∀ r : Strategy, ∀ k : ℕ, ¬ Contained (play r k)

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


/-! Coupled counts in the two orientations. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j k : ℤ} {u v : V}
variable {s : Strategy} {n t : ℕ}

/-- Reflection swapping the two companion labels while keeping x. -/
def mirror (v : V) : V := (v.1,-v.1-v.2.1-bit v,v.2.2)

def other (o : O) (k : ℤ) : O := (o.1,k-o.2-o.1)

@[simp] lemma sameBit (v : V) : bit (mirror v) = bit v := rfl
@[simp] lemma mirrorTwice (v : V) : mirror (mirror v) = v := by
  rcases v with ⟨i,j,c⟩
  simp [mirror,bit]
  omega

@[simp] lemma mirrorSource : mirror origin = origin := by decide

@[simp] lemma otherX (o : O) (k : ℤ) (v : V) : ex (other o k) (mirror v) = ex o v := rfl
@[simp] lemma otherY (o : O) (k : ℤ) (v : V) :
    sy (other o k) (mirror v) = ex o v-sy o v+bit v+k := by
  simp [sy]
  simp [other,mirror,ex]
  omega
@[simp] lemma otherZ (o : O) (k : ℤ) (v : V) :
    level (other o k) (mirror v) = 2*ex o v - level o v + 2*k := by
  simp [level]
  omega

lemma mirrorA (o : O) (k x y : ℤ) :
    mirror (A o x y) = A (other o k) x (x-y+k) := by
  simp [mirror,A,other,bit]
  omega

lemma mirrorB (o : O) (k x y : ℤ) :
    mirror (B o x y) = B (other o k) x (x-y+1+k) := by
  simp [mirror,B,other,bit]
  omega

lemma reflected_adj (e : v ∈ nbrs u) : mirror v ∈ nbrs (mirror u) := by
  rcases u with ⟨i,j,b⟩
  fin_cases b <;> simp [nbrs] at e <;> rcases e with rfl|rfl|rfl <;>
    simp [nbrs,mirror,bit] <;> omega

def reflected (s : Strategy) : Strategy :=
  fun k a b => mirror (s k (a.image mirror) (b.image mirror))

@[simp] lemma mirrorImage (B : Finset V) (v : V) :
    mirror v ∈ B.image mirror ↔ v ∈ B := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := mem_image.mp h
    have q := congrArg mirror e
    simp only [mirrorTwice] at q
    exact q ▸ hw
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

@[simp] lemma mirrorImageTwice (B : Finset V) : (B.image mirror).image mirror = B := by
  ext v
  simpa only [mirrorTwice] using (mirrorImage (B.image mirror) (mirror v)).trans (mirrorImage B v)

lemma mirrorNbrs (B : Finset V) :
    (B.image mirror).biUnion nbrs = (B.biUnion nbrs).image mirror := by
  ext v
  obtain ⟨v,rfl⟩ : ∃ w, v = mirror w := ⟨_,(mirrorTwice v).symm⟩
  rw [mirrorImage,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨p,h,e⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ⟨q,hq,by simpa using reflected_adj e⟩
  · rintro ⟨p,h,e⟩
    exact ⟨mirror p,(mirrorImage B p).mpr h,reflected_adj e⟩

lemma mirrorSDiff (B D : Finset V) :
    B.image mirror \ D.image mirror = (B \ D).image mirror := by
  ext v
  obtain ⟨v,rfl⟩ : ∃ w, v = mirror w := ⟨_,(mirrorTwice v).symm⟩
  simp only [mem_sdiff,mirrorImage]

lemma reflected_hist (s : Strategy) (n : ℕ) :
    burn (reflected s) n = (burn s n).image mirror ∧
    walls (reflected s) n = (walls s n).image mirror := by
  induction n with
  | zero =>
    change ({origin} : Finset V) = ({origin} : Finset V).image mirror ∧
      (∅ : Finset V) = (∅ : Finset V).image mirror
    simp
  | succ n ih =>
    have g : walls (reflected s) (n+1) = (walls s (n+1)).image mirror := by
      rw [wall_step,wall_step,ih.1,ih.2]
      simp only [reflected,mirrorImageTwice,mirrorImage]
      split <;> simp
    refine ⟨?_,g⟩
    rw [burn_step,burn_step,ih.1,g,mirrorNbrs,mirrorSDiff,image_union]

@[simp] lemma reflected_fresh (s : Strategy) (t : ℕ) (v : V) :
    fresh (reflected s) t (mirror v) ↔ fresh s t v := by
  simp only [fresh,mirrorImage,(reflected_hist s t).1,(reflected_hist s (t+1)).1]


variable {a b c p q : V} {pool pool' : Finset V} {C D : V → ℤ}

structure Passage (o : O) (pool : Finset V) (a b : V) (C : V → ℤ) : Prop where
  clear : ∀ q, (∀ v ∈ pool, level o q = level o v → ex o v ≤ ex o q) → C q = 0
  edge : ∀ p q, climb o p q → p ∉ pool → q ∉ pool →
    C q - C p = mark o q a - mark o q b

lemma Passage.add (h : Passage o pool a b C) (g : Passage o pool b c D) :
    Passage o pool a c (fun v => C v + D v) := by
  constructor
  · intro u x
    rw [h.clear _ x,g.clear _ x]
    omega
  · intro p q e f r
    have k := h.edge p q e f r
    have m := g.edge p q e f r
    omega

lemma Passage.more (h : Passage o pool a b C) (sub : pool ⊆ pool') :
    Passage o pool' a b C := by
  constructor
  · intro v m
    exact h.clear v fun u hu => m u (sub hu)
  · intro p q e np nq
    exact h.edge p q e (fun g => np (sub g)) (fun g => nq (sub g))

def jump (o : O) (a b q : V) : ℤ :=
  if level o a < level o b then mark o q a else -mark o q b

lemma jump_reverse (o : O) (e : b ∈ nbrs a) (q : V) :
    jump o b a q = -jump o a b q := by
  rcases uphill o e with h|h <;> unfold climb at h <;>
    unfold jump <;> split_ifs <;> omega

lemma jumpPassage (o : O) (ha : a ∈ pool) (hb : b ∈ pool) (e : b ∈ nbrs a) :
    Passage o pool a b (jump o a b) := by
  have up : ∀ i k, i ∈ pool → k ∈ pool → climb o i k →
      Passage o pool i k (jump o i k) := by
    intro i k hi hk ik
    have step : level o i < level o k := by unfold climb at ik; omega
    constructor
    · intro q h
      simp only [jump,if_pos step,mark]
      split
      · next eq => exact False.elim ((h i hi eq.1).not_gt eq.2)
      rfl
    · intro p q pq np nq
      have pp : p ≠ i := fun h => np (h.symm ▸ hi)
      have qq : q ≠ k := fun h => nq (h.symm ▸ hk)
      simp only [jump,if_pos step,parallel pq ik pp qq]
  rcases uphill o e with ab|ba
  · exact up a b ha hb ab
  · have g := up b a hb ha ba
    constructor
    · intro q h
      rw [jump_reverse o (reverse_nbr e),g.clear _ h]
      omega
    · intro p q pq np nq
      have h := g.edge p q pq np nq
      rw [jump_reverse o (reverse_nbr e),jump_reverse o (reverse_nbr e) p]
      omega

def both (o : O) (q a : V) : ℤ :=
  if level o q < level o a ∧ 2*ex o q-level o q < 2*ex o a-level o a then 1 else 0

set_option maxHeartbeats 2000000 in
lemma jumpAB (o : O) (k : ℤ) {i j : ℤ} (e : b ∈ nbrs (A o x y))
    (ne : A o i j ≠ A o x y) :
    jump o (A o x y) b (A o i j) +
      jump (other o k) (mirror (A o x y)) (mirror b) (mirror (A o i j)) =
      both o (A o i j) b - both o (A o i j) (A o x y) := by
  have diff : i ≠ x ∨ j ≠ y := by
    by_contra! h
    exact ne (by rw [h.1,h.2])
  rcases atA e with rfl|rfl|rfl <;>
    simp only [jump,mark,both,otherX,level,exA,exB,syA,syB,bitA,bitB,otherY,sameBit] <;>
    split_ifs <;> omega

lemma jumpBoth (o : O) (k : ℤ) (e : b ∈ nbrs a) (qa : q ≠ a)
    (qb : q ≠ b) (col : bit q = 0) :
    jump o a b q + jump (other o k) (mirror a) (mirror b) (mirror q) =
    both o q b - both o q a := by
  have eq : q = A o (ex o q) (sy o q) := by
    rcases types o q with g|g
    · exact g
    · rw [g,bitB] at col
      omega
  rw [eq] at qa qb ⊢
  rcases types o a with aa|aa
  · rw [aa] at qa e ⊢
    exact jumpAB o k e qa
  · have rev := reverse_nbr e
    have endA : b = A o (ex o b) (sy o b) := by
      rw [aa] at e
      rcases atB e with rfl|rfl|rfl <;> simp
    rw [jump_reverse o rev,jump_reverse (other o k) (reflected_adj rev)]
    rw [endA] at rev qb ⊢
    have h := jumpAB o k rev qb
    omega


def Sides (o : O) (k : ℤ) (pool : Finset V) (a b : V) :=
  ∃ C D, Passage o pool a b C ∧
    Passage (other o k) (pool.image mirror) (mirror a) (mirror b) D ∧
    ∀ q, q ∉ pool → bit q = 0 → C q + D (mirror q) = both o q b - both o q a

lemma Sides.edge (o : O) (k : ℤ) (ha : a ∈ pool) (hb : b ∈ pool) (e : b ∈ nbrs a) :
    Sides o k pool a b := by
  refine ⟨_,_,jumpPassage o ha hb e,
    jumpPassage _ ((mirrorImage _ _).mpr ha) ((mirrorImage _ _).mpr hb) (reflected_adj e),?_⟩
  intro q nq col
  exact jumpBoth o k e (fun h => nq (h.symm ▸ ha)) (fun h => nq (h.symm ▸ hb)) col

lemma Sides.add (h : Sides o k pool a b) (g : Sides o k pool b c) :
    Sides o k pool a c := by
  obtain ⟨C,D,x,y,z⟩ := h
  obtain ⟨C',D',x',y',z'⟩ := g
  refine ⟨_,_,x.add x',y.add y',?_⟩
  intro q nq col
  have t := z _ nq col
  have t' := z' _ nq col
  omega

lemma Passage.rev (h : Passage o pool a b C) : Passage o pool b a (fun v => -C v) := by
  constructor
  · intro v z
    rw [h.clear _ z]
    omega
  · intro p q e np nq
    have g := h.edge p q e np nq
    omega

lemma Sides.rev (h : Sides o k pool a b) : Sides o k pool b a := by
  obtain ⟨C,D,x,y,z⟩ := h
  refine ⟨_,_,x.rev,y.rev,?_⟩
  intro q nq col
  have g := z _ nq col
  omega

lemma Sides.zero (o : O) (k : ℤ) (pool : Finset V) (a : V) : Sides o k pool a a :=
  ⟨fun _ => 0, fun _ => 0, ⟨fun _ _ => rfl,fun _ _ _ _ _ => by simp⟩,
    ⟨fun _ _ => rfl,fun _ _ _ _ _ => by simp⟩,fun _ _ _ => by simp⟩

lemma Sides.root (o : O) (k : ℤ) (s : Strategy) (t : ℕ) (sub : burn s t ⊆ pool)
    (ha : a ∈ burn s t) : Sides o k pool a origin := by
  induction t generalizing a with
  | zero =>
    have eq : a = origin := mem_singleton.mp ha
    subst a
    exact Sides.zero ..
  | succ t ih =>
    have sub' := (burn_mono s (Nat.le_succ t)).trans sub
    rw [burn_step] at ha
    rcases mem_union.mp ha with old|new
    · exact ih sub' old
    obtain ⟨v,hv,e⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
    have inc : a ∈ burn s (t+1) := by rw [burn_step]; exact mem_union_right _ new
    exact (edge o k (sub inc) (sub' hv) (reverse_nbr e)).add (ih sub' hv)

lemma Sides.path (o : O) (k : ℤ) (tip : fresh s t p) (far : c ∈ burn s t) :
    Sides o k (insert p (burn s t)) p c := by
  have sub : burn s t ⊆ insert p (burn s t) := subset_insert ..
  obtain ⟨h,n⟩ := tip
  rw [burn_step] at h
  obtain ⟨q,hq,e⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp h).resolve_left n)).1
  exact ((edge o k (mem_insert_self ..) (sub hq) (reverse_nbr e)).add
    (root o k s t sub hq)).add (root o k s t sub far).rev


end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j : ℤ} {u v : V}
def lo (o : O) (w R : ℤ) (v : V) :=
  0 < sy o v - 2 * ex o v + 2*w ∧
  0 < 2 * sy o v - ex o v - bit v + 4*w ∧
  0 < ex o v + sy o v - bit v + 8*w + 3*R

def soft (o : O) (w R : ℤ) (v : V) :=
  0 ≤ sy o v - 2 * ex o v + 2*w ∧
  0 ≤ 2 * sy o v - ex o v - bit v + 4*w ∧
  0 ≤ ex o v + sy o v - bit v + 8*w + 3*R

def cage (o : O) (w R : ℤ) (v : V) :=
  lo o w R v ∧ (0 ≤ ex o v → ex o v + sy o v - bit v < w ∧ sy o v ≤ w-2 + bit v)

def room (o : O) (w R : ℤ) (v : V) :=
  lo o w R v ∧ (0 < ex o v → ex o v + sy o v - bit v < w)

lemma hops (u v : V) (o : O) (w R j : ℤ) (e : v ∈ nbrs u)
    (a : cage o w R u) (b : clock o R j u) :
    soft o w R v ∧ clock o R (j+1) v ∧
    (0 < ex o v →
      ex o v + sy o v - bit v ≤ w ∧
      (bit v = 1 → ex o v = 1 → ex o v + sy o v - bit v < w)) := by
  rcases types o u with h|h <;> rw [h] at a b e
  · rcases atA e with rfl|rfl|rfl <;>
      simp [lo,cage,clock,soft] at a b ⊢ <;> omega
  · rcases atB e with rfl|rfl|rfl <;>
      simp [lo,cage,clock,soft] at a b ⊢ <;> omega

lemma brace (hw : 2 ≤ w) (hr : 0 ≤ R) (a : cage o w R u) (b : clock o R j u)
    (e : v ∈ nbrs u) (d : avoid o w R (j+1) v) :
    room o w R v ∧ clock o R (j+1) v := by
  obtain ⟨sv,cv,near⟩ := hops u v o w R j e a b
  refine ⟨?_,cv⟩
  by_cases edge : ex o v + sy o v - bit v < w ∨ 0 < ex o v
  · have d1 : ex o v + sy o v - bit v ≤ w := by
      by_cases g : 0 < ex o v
      · exact (near g).1
      omega
    have weakv : weak o w R v := ⟨d1,sv⟩
    have bd : bounds o w R v := by
      rcases types o v with eq|eq <;> rw [eq] at cv d weakv ⊢
      · have h : bit v = 0 := by simpa only [bitA] using congrArg bit eq
        exact strictA hw hr cv weakv (by omega) d
      · have h : bit v = 1 := by simpa only [bitB] using congrArg bit eq
        exact strictB hw hr cv weakv (by
          by_cases g : 0 < ex o v
          · have y := (near g).2 h
            omega
          omega) d
    exact ⟨bd.2,fun _ => bd.1⟩
  · have e : bit v = 0 ∨ bit v = 1 := by unfold bit; omega
    unfold room lo
    omega
def top (o : O) (w : ℤ) := B o 0 (w-1)
def peakA (o : O) (w : ℤ) := A o 0 (w-2)

def above (o : O) (w : ℤ) (q : V) : ℤ :=
  if 2*w-3 < level o q ∨ (2*w-3 = level o q ∧ ex o q < 0) then 1 else 0

lemma above_jump {p q : V} (e : climb o p q) (good : room o w R q)
    (avoid_top : p ≠ top o w) :
    above o w q - above o w p = mark o q (top o w) := by
  have bp : bit p = 0 ∨ bit p = 1 := by unfold bit; omega
  have bq : bit q = 0 ∨ bit q = 1 := by unfold bit; omega
  have avoid : level o p = 2*w-3 → ex o p ≠ 0 := by
    intro lv eq
    apply avoid_top
    apply same (o:=o)
    · simp only [level,top,syB,bitB]
      unfold level at lv
      omega
    · simp [eq,top]
  have g := good.2
  unfold climb at e
  unfold above mark
  simp only [level,top,syB,exB,bitB] at e avoid ⊢
  by_cases r : 0 < ex o q
  · have h := g r
    split_ifs <;> omega
  · split_ifs <;> omega

lemma finish_mark {p q : V} (deep : ex o p + sy o p - bit p ≤ -8*w-3*R)
    (good : room o w R q) : mark o q p = 0 := by
  have g := good.1.2.2
  have bp : bit p = 0 ∨ bit p = 1 := by unfold bit; omega
  have bq : bit q = 0 ∨ bit q = 1 := by unfold bit; omega
  unfold mark
  rw [if_neg (by unfold level; omega)]

variable {C : V → ℤ} {pool : Finset V} {c : V}

structure Wind (o : O) (w R : ℤ) (pool : Finset V) (c : V) (C : V → ℤ) : Prop where
  far : ex o c + sy o c - bit c ≤ -8*w-3*R
  west : ∀ v ∈ pool, ex o v ≤ 0
  first : top o w ∈ pool
  edge : ∀ p q, climb o p q → p ∉ pool → q ∉ pool →
    C q - C p = mark o q (top o w) - mark o q c
  clear : ∀ q, (∀ v ∈ pool, level o q = level o v → ex o v ≤ ex o q) → C q = 0

lemma Wind.east (h : Wind o w R pool c C) (a : 0 ≤ ex o v) : C v = 0 :=
  h.clear _ fun z m _ => (h.west z m).trans a

def stakes (o : O) (w : ℤ) (s : Strategy) (t : ℕ) :=
  insert (top o w) (insert (peakA o w) (burn s t))

lemma Wind.tip_jump (h : Wind o w R pool c C) (e : v ∈ nbrs (peakA o w)) :
    C v = above o w v := by
  unfold peakA at e
  rcases atA e with rfl|rfl|rfl <;>
    rw [h.east (by simp)] <;> simp only [above,level,exB,syB,bitB] <;>
    split <;> omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Curl

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j : ℤ} {u v : V}
def depth (w R : ℤ) := 8*w + 3*R + (w-2)

def region (o : O) (w R : ℤ) : Finset V :=
  let k := 3*depth w R+3*w+10
  let b : Finset ℤ := Icc (-k) k
  ((b ×ˢ b).image fun q => A o q.1 q.2) ∪ ((b ×ˢ b).image fun q => B o q.1 q.2)

lemma stop_by_bound (s : Strategy) (b : Finset V) (t : ℕ)
    (all : ∀ n, burn s (t+n) ⊆ b) : ∃ n, Contained (play s n) := by
  by_contra! h
  have grow : ∀ n : ℕ, n ≤ (burn s (t+n)).card := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have e := strict_growth (h (t+n+1))
      rw [Nat.add_succ t n]
      exact (Nat.succ_le_succ ih).trans e
  have g := card_le_card (all (b.card+1))
  have gg := grow (b.card+1)
  omega

variable {s : Strategy} {t n : ℕ} {pool : Finset V} {c : V} {C : V → ℤ}

lemma labelBound (o : O) (pool : Finset V) (w : ℤ) :
    ∃ K : ℤ, w ≤ K ∧ ∀ v ∈ pool, sy o v ≤ K := by
  induction pool using Finset.induction_on with
  | empty => exact ⟨w,le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k,hw,h⟩ := ih
    refine ⟨max k (sy o a),by omega,?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|h'
    · omega
    have m := h v h'
    omega



end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


/-! The spiral works with agreement modulo two on the active part of the wave. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j : ℤ} {u v : V}
variable {s : Strategy} {t n : ℕ} {pool : Finset V} {c : V} {C : V → ℤ}

lemma Wind.winMod (h : Wind o w R pool c C) (g : room o w R v) (cv : C v % 2 = above o w v % 2) :
    cage o w R v := by
  refine ⟨g.1,?_⟩
  intro a
  rw [h.east a] at cv
  have bv : bit v = 0 ∨ bit v = 1 := by unfold bit; omega
  by_cases z : 0 < ex o v
  · have f := g.2 z
    omega
  unfold above level at cv
  split at cv <;> omega

lemma Wind.advanceMod (h : Wind o w R pool c C) (gu : room o w R u) (gv : room o w R v)
    (e : v ∈ nbrs u) (nu : u ∉ pool) (nv : v ∉ pool) (cu : C u % 2 = above o w u % 2) :
    C v % 2 = above o w v % 2 := by
  rcases uphill o e with k|k
  · have z := h.edge u v k nu nv
    have b := above_jump k gv (fun he => nu (he.symm ▸ h.first))
    have l := finish_mark h.far gv
    omega
  · have z := h.edge v u k nv nu
    have b := above_jump k gu (fun he => nv (he.symm ▸ h.first))
    have l := finish_mark h.far gu
    omega

def thin (s : Strategy) (t : ℕ) (o : O) (R : ℤ) :=
  ∀ v, fresh s t v →
    ∃ x y, v = A o x y ∧ -R ≤ x ∧ x ≤ 0 ∧ 0 ≤ y

lemma frameMod {n : ℕ} (rows : thin s t o R) (h : fresh (turn s t o w R) (t+n) v)
    (tip : fresh s t (peakA o w)) (live : n ≠ 0 ∨ v ≠ peakA o w) :
    v ∉ stakes o w s t := by
  have first : v ≠ top o w := by
    by_cases z : n=0
    · subst n
      by_contra e
      subst v
      have eq : top o w ∈ burn s (t+1) := by
        have h' := h.1
        simpa only [Nat.add_zero,burn,copy s o w R (show t+1 ≤ t+1 by omega)] using h'
      have nt : top o w ∉ burn s t := by
        simpa only [Nat.add_zero,burn,copy s o w R (show t ≤ t+1 by omega)] using h.2
      obtain ⟨i,k,e,_⟩ := rows _ ⟨eq,nt⟩
      have z := congrArg bit e
      simp [top] at z
    · have ne := prior_avoid h 1 le_rfl (by omega)
      simpa [site,top] using ne
  intro hv
  simp only [stakes,mem_insert] at hv
  rcases hv with e|e|e
  · exact first e
  · subst v
    have ne := live.resolve_right (not_not_intro rfl)
    have sub : peakA o w ∈ burn (turn s t o w R) (t+1) := by
      unfold burn
      rw [copy s o w R (show t+1 ≤ t+1 by omega)]
      exact tip.1
    exact h.2 (burn_mono _ (show t+1 ≤ t+n by omega) sub)
  · have sub : v ∈ burn (turn s t o w R) t := by
      unfold burn
      rw [copy s o w R (show t ≤ t+1 by omega)]
      exact e
    exact h.2 (burn_mono _ (show t ≤ t+n by omega) sub)
/-- A possible new contact immediately after the observed wave. -/
def openSite (s : Strategy) (t : ℕ) (v : V) :=
  v ∉ burn s (t+1) ∧ v ∉ walls s (t+1)

lemma openMirror (s : Strategy) (t : ℕ) (v : V) :
    openSite (reflected s) t (mirror v) ↔ openSite s t v := by
  simp only [openSite,(reflected_hist s (t+1)).1,(reflected_hist s (t+1)).2,mirrorImage]

def drives (s : Strategy) (t : ℕ) (o : O) (w : ℤ) (u : V) :=
  ∃ v ∈ nbrs u, openSite s t v ∧ v ≠ top o w

lemma firstDrive {p : V} (e : v ∈ nbrs p)
    (h : fresh (turn s t o w R) (t+1) v) : drives s t o w p := by
  have av := prior_avoid (n:=1) h 1 le_rfl (by omega)
  have next := h.2
  have wall : v ∉ walls (turn s t o w R) (t+1) := by
    intro hw
    exact disjoint_left.mp (burn_free _ _) h.1 (walls_mono _ (Nat.le_succ _) hw)
  unfold walls at wall
  unfold burn at next
  rw [copy s o w R (show t+1 ≤ t+1 by omega)] at next wall
  exact ⟨v,e,⟨next,wall⟩,by simpa [site,top] using av⟩

lemma waveMod (hw : 2 ≤ w) (hr : 0 ≤ R) (h : Wind o w R (stakes o w s t) c C)
    (tip : fresh s t (peakA o w)) (f : thin s t o R)
    (init : ∀ v, fresh s t v → drives s t o w v → C v % 2 = above o w v % 2)
    (hv : fresh (turn s t o w R) (t+n) v) (liveNow : n ≠ 0 ∨ drives s t o w v) :
    cage o w R v ∧ clock o R n v ∧ C v % 2 = above o w v % 2 := by
  induction n generalizing v with
  | zero =>
    have c0 := copy s o w R (show t ≤ t+1 by omega)
    have c1 := copy s o w R (show t+1 ≤ t+1 by omega)
    simp only [Nat.add_zero,fresh,burn,c0,c1] at hv
    have eq := init _ hv (liveNow.resolve_left (by simp))
    obtain ⟨i,k,rfl,lo1,hi1,lo2⟩ := f _ hv
    refine ⟨h.winMod ?_ eq,by simp [clock]; omega,eq⟩
    simp [room,lo]
    omega
  | succ n ih =>
    obtain ⟨p,live,e⟩ := prior hv
    have prev : n ≠ 0 ∨ drives s t o w p := by
      by_cases eq : n = 0
      · subst n
        exact Or.inr (firstDrive e hv)
      · exact Or.inl eq
    obtain ⟨u,k,i⟩ := ih live prev
    have av := prior_avoid hv
    simp only [Nat.cast_succ] at av ⊢
    obtain ⟨roomv,cv⟩ := brace hw hr u k e av
    have eq : C v % 2 = above o w v % 2 := by
      by_cases special : p = peakA o w
      · subst p
        rw [h.tip_jump e]
      exact h.advanceMod ⟨u.1, fun c => (u.2 c.le).1⟩ roomv e
        (frameMod f live tip (Or.inr special)) (frameMod f hv tip (Or.inl (by omega))) i
    exact ⟨h.winMod roomv eq,cv,eq⟩

lemma areaMod (hw : 2 ≤ w) (hr : 0 ≤ R) (h : Wind o w R pool c C)
    (K : ℤ) (large : w ≤ K) (high : ∀ v ∈ pool, sy o v ≤ K)
    (a : cage o w R v) (b : C v % 2 = above o w v % 2) :
    v ∈ region o K R := by
  have e : bit v = 0 ∨ bit v = 1 := by unfold bit; omega
  have syy : sy o v ≤ K := by
    by_contra! gr
    have z : C v = 0 := by
      apply h.clear
      intro p m l
      have m' := high _ m
      have eb : bit p = 0 ∨ bit p = 1 := by unfold bit; omega
      unfold level at l
      omega
    rw [z] at b
    unfold above level at b
    split at b <;> omega
  have g := a.1
  unfold lo at g
  let k := 3*depth K R + 3*K + 10
  have p : (ex o v,sy o v) ∈ Icc (-k) k ×ˢ Icc (-k) k := by
    simp only [mem_product,mem_Icc,k,depth]
    omega
  rcases types o v with q|q
  · exact mem_union_left _ (mem_image.mpr ⟨_,p,q.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,p,q.symm⟩)


def distSide (o : O) (w : ℤ) (C : V → ℤ) (v : V) :=
  above o w v - (jump o (top o w) (peakA o w) v + C v)

theorem cap_side (hw : 2 ≤ w) (hr : 0 ≤ R) (rows : thin s t o R)
    (tip : fresh s t (peakA o w)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (pass : Passage o (insert (peakA o w) (burn s t)) (peakA o w) c C)
    (deep : ex o c + sy o c - bit c ≤ -8*w-3*R)
    (matchSide : ∀ q, fresh s t q → q ≠ peakA o w → drives s t o w q → distSide o w C q % 2 = 0) :
    ∃ n, Contained (play (turn s t o w R) n) := by
  let D := fun v => jump o (top o w) (peakA o w) v + C v
  have h : Wind o w R (stakes o w s t) c D := by
    have ha : top o w ∈ stakes o w s t := mem_insert_self ..
    have hb : peakA o w ∈ stakes o w s t := mem_insert_of_mem (mem_insert_self ..)
    have ab : peakA o w ∈ nbrs (top o w) := by
      simp [nbrs,peakA,top,A,B]
      omega
    have count := (jumpPassage o ha hb ab).add (pass.more (subset_insert ..))
    refine ⟨deep,?_,ha,count.edge,count.clear⟩
    intro p m
    simp only [stakes,mem_insert] at m
    rcases m with rfl|rfl|a
    · simp [top]
    · simp [peakA]
    exact back _ a
  have g : ∀ v, fresh s t v → drives s t o w v → D v % 2 = above o w v % 2 := by
    intro v f can
    by_cases eq : v = peakA o w
    · subst v
      rw [h.east (by simp [peakA])]
      simp [above,level,peakA]
      omega
    · have bad := matchSide v f eq can
      unfold distSide at bad
      unfold D
      omega
  obtain ⟨K,b0,b1⟩ := labelBound o (stakes o w s t) w
  apply stop_by_bound _ (burn s (t+1) ∪ region o K R) (t+1)
  intro n
  induction n with
  | zero =>
    simp only [Nat.add_zero,burn,copy s o w R (show t+1 ≤ t+1 by omega)]
    exact subset_union_left
  | succ k ih =>
    intro v hv
    by_cases old : v ∈ burn (turn s t o w R) (t+1+k)
    · exact ih old
    have f : fresh (turn s t o w R) (t+(k+1)) v := by
      rw [show t+(k+1)=t+1+k by omega]
      exact ⟨hv,old⟩
    obtain ⟨a,_,e⟩ := waveMod hw hr h tip rows g f (Or.inl (by omega))
    exact mem_union_right _ (areaMod hw hr h K b0 b1 a e)

#print axioms cap_side


end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


/-! The two discrepancies add to one away from the chosen tip. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j k h W i b : ℤ} {u v p q c : V}
variable {s : Strategy} {n t : ℕ} {C D : V → ℤ}

lemma sideA (o : O) (h : ℤ) (C : V → ℤ) (hi : i ≤ 0) (sep : i = 0 → b ≠ h) :
    distSide o (h+2) C (A o i b) = (if h ≤ b then 1 else 0) - C (A o i b) := by
  simp only [distSide,above,jump,mark,peakA,top,level,exA,syA,bitA,exB,syB,bitB]
  split_ifs <;> omega

lemma sidePair (k : ℤ) (hi : i ≤ 0) (sep : i = 0 → b ≠ h)
    (west : ex o c < i)
    (path : C (A o i b) + D (mirror (A o i b)) =
      both o (A o i b) c - both o (A o i b) (A o 0 h)) :
    distSide o (h+2) C (A o i b) +
      distSide (other o k) (k-h+2) D (mirror (A o i b)) = 1 := by
  have left : both o (A o i b) c = 0 := by
    simp only [both,exA]
    split <;> omega
  rw [left,mirrorA o k] at path
  rw [sideA _ _ _ hi sep,mirrorA o k,sideA _ _ _ hi (by omega)]
  simp only [both,level,exA,syA,bitA] at path
  split_ifs at path ⊢ <;> omega

def ribbon (s : Strategy) (t : ℕ) (o : O) (W R : ℤ) :=
  ∀ v, fresh s t v → ∃ x y, v = A o x y ∧ -R ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ W

lemma ribbon.isThin (f : ribbon s t o W R) : thin s t o R := by
  intro v hv
  obtain ⟨x,y,a,b,c,d,_⟩ := f _ hv
  exact ⟨x,y,a,b,c,d⟩

lemma ribbon.otherThin (f : ribbon s t o W R) :
    thin (reflected s) t (other o (W+R)) R := by
  intro v hv
  obtain ⟨v,rfl⟩ : ∃ w, v = mirror w := ⟨_,(mirrorTwice v).symm⟩
  obtain ⟨x,y,rfl,a,b,c,d⟩ := f _ ((reflected_fresh s t _).mp hv)
  exact ⟨x,x-y+(W+R),mirrorA o (W+R) x y,a,b,by omega⟩

lemma side_failure (neg : impossible) (hw : 2 ≤ w) (hr : 0 ≤ R)
    (rows : thin s t o R) (tip : fresh s t (peakA o w))
    (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (pass : Passage o (insert (peakA o w) (burn s t)) (peakA o w) c C)
    (deep : ex o c + sy o c - bit c ≤ -8*w-3*R) :
    ∃ q, fresh s t q ∧ q ≠ peakA o w ∧ drives s t o w q ∧ distSide o w C q % 2 = 1 := by
  by_contra! no
  obtain ⟨n,held⟩ := cap_side hw hr rows tip back pass deep
    (fun q f g d => by have z := no q f g d; omega)
  exact neg _ n held

lemma otherPassage (k : ℤ)
    (pass : Passage (other o k) ((insert (A o 0 h) (burn s t)).image mirror)
      (mirror (A o 0 h)) (mirror c) D) :
    Passage (other o k) (insert (peakA (other o k) (k-h+2)) (burn (reflected s) t))
      (peakA (other o k) (k-h+2)) (mirror c) D := by
  rw [image_insert,mirrorA o k,show 0-h+k=k-h by omega] at pass
  rw [(reflected_hist s t).1,peakA,show k-h+2-2=k-h by omega]
  exact pass


/-- Against an old path from the tip to c, both parity classes must have
    surviving representatives. Neither counts the leading tip itself. -/
theorem opposite_sides (neg : impossible)
    (rows : ribbon s t o W R) (tip : fresh s t (A o 0 h))
    (back : ∀ v ∈ burn s t, ex o v ≤ 0) (anchor : c ∈ burn s t)
    (far : ex o c < -R)
    (depth1 : ex o c + sy o c - bit c ≤ -8*(h+2)-3*R)
    (depth2 : 2*ex o c - sy o c + (W+R) ≤ -8*(W+R-h+2)-3*R) :
    ∃ C, Passage o (insert (A o 0 h) (burn s t)) (A o 0 h) c C ∧
      (∃ p, fresh s t p ∧ p ≠ A o 0 h ∧ drives s t o (h+2) p ∧ distSide o (h+2) C p % 2 = 1) ∧
      (∃ q, fresh s t q ∧ q ≠ A o 0 h ∧
        (∃ z ∈ nbrs q, openSite s t z ∧ z ≠ B o 0 h) ∧ distSide o (h+2) C q % 2 = 0) := by
  have limits : 0 ≤ h ∧ h ≤ W ∧ 0 ≤ R := by
    obtain ⟨x,y,e,a,b,d,g⟩ := rows _ tip
    have e1 := congrArg (ex o) e
    have e2 := congrArg (sy o) e
    simp only [exA,syA] at e1 e2
    omega
  obtain ⟨C,D,cnt,cnt',joint⟩ := Sides.path o (W+R) tip anchor
  refine ⟨C,cnt,?_,?_⟩
  · have p : peakA o (h+2) = A o 0 h := by simp [peakA]
    have a := side_failure (C:=C) neg (show 2 ≤ h+2 by omega) (by omega) rows.isThin
      (by rw [p]; exact tip) back (by rw [p]; exact cnt) depth1
    rwa [p] at a
  · have pp : peakA (other o (W+R)) (W+R-h+2) = mirror (A o 0 h) := by
      rw [mirrorA o (W+R),peakA,show W+R-h+2-2=0-h+(W+R) by omega]
    have b : ∀ v ∈ burn (reflected s) t, ex (other o (W+R)) v ≤ 0 := by
      intro v hv
      rw [(reflected_hist s t).1] at hv
      obtain ⟨z,g,rfl⟩ := mem_image.mp hv
      rw [otherX]
      exact back z g
    have deep : ex (other o (W+R)) (mirror c) + sy (other o (W+R)) (mirror c) -
        bit (mirror c) ≤ -8*(W+R-h+2)-3*R := by
      rw [otherX,otherY,sameBit]
      omega
    obtain ⟨u,f,ne,drive,g⟩ := side_failure neg (by omega) (by omega) rows.otherThin
      (by rw [pp]; exact (reflected_fresh _ _ _).mpr tip) b (otherPassage _ cnt') deep
    obtain ⟨q,rfl⟩ : ∃ q, u = mirror q := ⟨_,(mirrorTwice u).symm⟩
    rw [pp] at ne
    have diff : q ≠ A o 0 h := fun e => ne (congrArg mirror e)
    have live := (reflected_fresh _ _ _).mp f
    have contact : ∃ z ∈ nbrs q, openSite s t z ∧ z ≠ B o 0 h := by
      obtain ⟨z,e,j,notTop⟩ := drive
      refine ⟨mirror z,by simpa only [mirrorTwice] using reflected_adj e,?_,?_⟩
      · rw [← openMirror,mirrorTwice]
        exact j
      · intro bad
        apply notTop
        have d := congrArg mirror bad
        rw [mirrorTwice,mirrorB o (W+R)] at d
        rw [d,top,show W+R-h+2-1=0-h+1+(W+R) by omega]
    refine ⟨q,live,diff,contact,?_⟩
    obtain ⟨i,j,rfl,lo,hi,_,_⟩ := rows _ live
    have c1 : i = 0 → j ≠ h := by
      intro eq e
      exact diff (by rw [eq,e])
    have notIn : A o i j ∉ insert (A o 0 h) (burn s t) :=
      fun he => live.2 ((mem_insert.mp he).resolve_left diff)
    have cross := sidePair (W+R) hi c1 (show ex o c < i by omega) (joint _ notIn rfl)
    omega

#print axioms opposite_sides

theorem cap_active_pair (rows : ribbon s t o W R) (tip : fresh s t (A o 0 h))
    (pair : ∀ v, fresh s t v → (∃ z ∈ nbrs v, openSite s t z) → v = A o 0 h ∨ v = q)
    (back : ∀ v ∈ burn s t, ex o v ≤ 0) (anchor : c ∈ burn s t)
    (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2)) :
    ∃ r : Strategy, ∃ n : ℕ, Contained (play r n) := by
  by_contra! neg
  obtain ⟨x,y,e,a,b,d,g⟩ := rows _ tip
  have e1 := congrArg (ex o) e
  have e2 := congrArg (sy o) e
  simp only [exA,syA] at e1 e2
  have col : 0 ≤ bit c := by unfold bit; omega
  obtain ⟨C,_,⟨p,f,n1,⟨a1,b1,d1,_⟩,u⟩,v,t1,n2,⟨a2,b2,d2,_⟩,z⟩ :=
    opposite_sides neg rows tip back anchor (by omega) (by omega) (by omega)
  rw [(pair _ f ⟨a1,b1,d1⟩).resolve_left n1] at u
  rw [(pair _ t1 ⟨a2,b2,d2⟩).resolve_left n2] at z
  omega

#print axioms cap_active_pair

theorem cap_pair (rows : ribbon s t o W R) (tip : fresh s t (A o 0 h))
    (pair : ∀ v, fresh s t v → v = A o 0 h ∨ v = q)
    (back : ∀ v ∈ burn s t, ex o v ≤ 0) (anchor : c ∈ burn s t)
    (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2)) :
    ∃ r : Strategy, ∃ n : ℕ, Contained (play r n) :=
  cap_active_pair rows tip (fun v hv _ => pair v hv) back anchor band deep

#print axioms cap_pair


end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


/-! A path through the unburned part of the slab has constant index. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {h W R : ℤ} {p q c u v : V} {s : Strategy} {t : ℕ} {C : V → ℤ}

/-- Allowed sites for testing whether the old fire separates two branches.
    Previously protected sites may be used here. -/
def gap (s : Strategy) (t : ℕ) (o : O) (h : ℤ) (c v : V) :=
  v ∉ insert (A o 0 h) (burn s t) ∧ ex o c < ex o v ∧ ex o v ≤ 0

inductive Joined (s : Strategy) (t : ℕ) (o : O) (h : ℤ) (c p : V) : V → Prop
  | base : gap s t o h c p → Joined s t o h c p p
  | extend {a b : V} : Joined s t o h c p a → b ∈ nbrs a → gap s t o h c b →
      Joined s t o h c p b

def indexAt (o : O) (h : ℤ) (C : V → ℤ) (q : V) : ℤ :=
  (if 2*h ≤ level o q then 1 else 0) - C q

lemma indexClimb (pass : Passage o (insert (A o 0 h) (burn s t)) (A o 0 h) c C)
    (a : gap s t o h c p) (b : gap s t o h c q) (e : climb o p q) :
    indexAt o h C p = indexAt o h C q := by
  have diff := pass.edge p q e a.1 b.1
  have left := b.2.1
  have right := b.2.2
  have tip : level o q = 2*h → ex o q < 0 := by
    intro f
    by_contra! g
    have eq : q = A o 0 h := same (o:=o) (by simp [level] at f ⊢; omega) (by simp; omega)
    exact b.1 (mem_insert.mpr (Or.inl eq))
  have form : level o (A o 0 h) = 2*h := by simp [level]
  unfold climb at e
  simp only [mark,form,exA] at diff
  unfold indexAt
  split_ifs at diff ⊢ <;> omega


lemma Joined.index (pass : Passage o (insert (A o 0 h) (burn s t)) (A o 0 h) c C)
    (path : Joined s t o h c p q) :
    gap s t o h c q ∧ indexAt o h C p = indexAt o h C q := by
  induction path with
  | base a => exact ⟨a,rfl⟩
  | @extend a b _ e g ih =>
    refine ⟨g,ih.2.trans ?_⟩
    rcases uphill o e with up|down
    · exact indexClimb pass ih.1 g up
    · exact (indexClimb pass g ih.1 down).symm

lemma ribbon.index (rows : ribbon s t o W R) (live : fresh s t p) (ne : p ≠ A o 0 h) :
    distSide o (h+2) C p = indexAt o h C p := by
  obtain ⟨i,j,rfl,_,west,_,_⟩ := rows _ live
  have sep : i = 0 → j ≠ h := by intro e g; exact ne (by rw [e,g])
  rw [sideA _ _ _ west sep]
  simp [indexAt,level]

def liveOther (s : Strategy) (t : ℕ) (o : O) (h : ℤ) (v : V) :=
  fresh s t v ∧ v ≠ A o 0 h ∧ ∃ z ∈ nbrs v, openSite s t z

theorem separated_wave (neg : impossible) (rows : ribbon s t o W R)
    (tip : fresh s t (A o 0 h)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2)) :
    ∃ p q, liveOther s t o h p ∧ liveOther s t o h q ∧ p ≠ q ∧ ¬ Joined s t o h c p q := by
  obtain ⟨x,y,e,a,b,d,g⟩ := rows _ tip
  have e1 := congrArg (ex o) e
  have e2 := congrArg (sy o) e
  simp only [exA,syA] at e1 e2
  have col : 0 ≤ bit c := by unfold bit; omega
  obtain ⟨C,walk,⟨p,f,n1,⟨a1,b1,d1,_⟩,i⟩,q,f',n2,⟨a2,b2,d2,_⟩,j⟩ :=
    opposite_sides neg rows tip back anchor (by omega) (by omega) (by omega)
  rw [rows.index f n1] at i
  rw [rows.index f' n2] at j
  have ne : indexAt o h C p ≠ indexAt o h C q := by omega
  exact ⟨p,q,⟨f,n1,a1,b1,d1⟩,⟨f',n2,a2,b2,d2⟩,
    fun eq => ne (congrArg _ eq),fun path => ne (path.index walk).2⟩

#print axioms separated_wave

theorem cap_joined (rows : ribbon s t o W R)
    (tip : fresh s t (A o 0 h)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2))
    (joined : ∀ p q, liveOther s t o h p → liveOther s t o h q →
      p ≠ q → Joined s t o h c p q) :
    ∃ r : Strategy, ∃ n : ℕ, Contained (play r n) := by
  by_contra! neg
  obtain ⟨p,q,a,b,ne,apart⟩ := separated_wave neg rows tip back anchor band deep
  exact apart (joined p q a b ne)

#print axioms cap_joined


end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


/-! The earlier row test as a special case. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y w R j : ℤ} {u v : V}
variable {s : Strategy} {t : ℕ} {c : V}

def rowWave (s : Strategy) (t : ℕ) (o : O) (w R : ℤ) :=
  ∀ v, fresh s t v →
    ∃ x y, v = A o x y ∧ -R ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ w-2 ∧
    (y = w-2 → x = 0) ∧
    ∀ z, A o z y ∈ burn s t → z ≤ x

theorem cap_rows (hw : 2 ≤ w) (hr : 0 ≤ R) (rows : rowWave s t o w R)
    (tip : fresh s t (peakA o w)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (deep : ex o c + sy o c - bit c ≤ -8*w-3*R) :
    ∃ n, Contained (play (turn s t o w R) n) := by
  have plain : thin s t o R := by
    intro p hp
    obtain ⟨i,j,e,g,h,a,_⟩ := rows _ hp
    exact ⟨i,j,e,g,h,a⟩
  obtain ⟨C,_,cnt,_,_⟩ := Sides.path o 0 tip anchor
  apply cap_side hw hr plain tip back cnt deep
  intro v hv ne _
  obtain ⟨i,k,e,d,g,a,b,r,m⟩ := rows _ hv
  subst v
  have eq : C (A o i k) = 0 := by
    apply cnt.clear
    intro p hp he
    rcases mem_insert.mp hp with rfl|hp
    · simp [level,peakA] at he
      simp [peakA]
      omega
    · rcases types o p with jp|jp
      · have e : p = A o (ex o p) k := by
          apply same (o:=o)
          · simpa [level] using he.symm
          · simp
        simpa using m (ex o p) (by rw [←e]; exact hp)
      · rw [jp] at he
        simp [level] at he
        omega
  have low : k < w-2 := by
    by_contra! bad
    have hk : k = w-2 := by omega
    exact ne (by rw [r hk,hk]; rfl)
  have val := sideA o (w-2) C g (b:=k) (by omega)
  rw [show w-2+2=w by omega] at val
  rw [val,eq,if_neg (by omega)]
  rfl

#print axioms cap_rows


end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y z d W H : ℤ} {u v : V}
variable {s : Strategy} {n t Q K : ℕ}

/-! Record dates and connectivity of oblique rows through two cutoffs. -/

def xClock (o : O) (v : V) := 2 * ex o v - bit v
def uClock (o : O) (v : V) := 2 * (ex o v - sy o v) + bit v
def yClock (o : O) (v : V) := -2 * sy o v + bit v

lemma recordStep (o : O) (e : v ∈ nbrs u) :
    xClock o v ≤ xClock o u + 1 ∧ uClock o v ≤ uClock o u + 1 ∧
    yClock o v ≤ yClock o u + 1 := by
  rcases types o u with p|p <;> rw [p] at e ⊢
  · rcases atA e with rfl|rfl|rfl <;> simp [xClock,uClock,yClock] <;> omega
  · rcases atB e with rfl|rfl|rfl <;> simp [xClock,uClock,yClock] <;> omega

lemma recordCross (left : uClock o origin < 2*d)
    (goal : v ∈ burn s n) (right : 2*d ≤ uClock o v) :
    ∃ (z : ℤ) (m : ℕ), A o z (z-d) ∈ burn s m ∧ m ≤ n ∧
      (m:ℤ) + xClock o v - 2*z ≤ n ∧
      (m:ℤ) + uClock o v - 2*d ≤ n ∧
      (m:ℤ) + yClock o v + 2*(z-d) ≤ n := by
  induction n generalizing v with
  | zero =>
    have eq : v = origin := mem_singleton.mp goal
    rw [eq] at right
    omega
  | succ n ih =>
    by_cases eq : 2*d = uClock o v
    · rcases types o v with p|p <;> rw [p] at goal eq ⊢
      · simp [uClock] at eq
        refine ⟨ex o v,n+1,?_,le_rfl,?_⟩
        · rw [show ex o v - d = sy o v by omega]
          exact goal
        · simp [xClock,uClock,yClock]; omega
      · simp [uClock] at eq
        omega
    rw [burn_step] at goal
    rcases mem_union.mp goal with old|new
    · obtain ⟨z,m,g,a,b,c,h⟩ := ih old right
      exact ⟨z,m,g,by omega,by omega,by omega,by omega⟩
    obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
    obtain ⟨i,j,k⟩ := recordStep o e
    obtain ⟨z,m,g,a,b,c,h⟩ := ih hp (by omega)
    exact ⟨z,m,g,by omega,by omega,by omega,by omega⟩

lemma along (prev : u ∈ burn s n) (e : v ∈ nbrs u) (hit : v ∈ burn s K) :
    v ∈ burn s (n+1) := by
  rcases spread prev e with a|b
  · exact a
  rcases le_total K (n+1) with a|a
  · exact burn_mono s a hit
  exact (disjoint_left.mp (burn_free s K) hit (walls_mono s a b)).elim

/-- All A sites seen in this row by Q are joined along it by K. -/
def intact (s : Strategy) (Q K : ℕ) (o : O) (d : ℤ) :=
  ∀ i j : ℤ, i < j → A o i (i-d) ∈ burn s Q → A o j (j-d) ∈ burn s Q →
    ∀ k : ℤ, i ≤ k → k < j →
      A o k (k-d) ∈ burn s K ∧ B o (k+1) (k+1-d) ∈ burn s K ∧
      A o (k+1) (k+1-d) ∈ burn s K

lemma bridgeEdge (o : O) (i d : ℤ) :
    B o (i+1) (i+1-d) ∈ nbrs (A o i (i-d)) ∧
    A o (i+1) (i+1-d) ∈ nbrs (B o (i+1) (i+1-d)) := by
  simp [nbrs,A,B]
  omega


lemma rowTime (ok : intact s Q K o d) (a : A o z (z-d) ∈ burn s n)
    (b : fresh s t (A o x (x-d))) (cut : t+1 ≤ Q) (prev : n ≤ t) :
    (t:ℤ)+1 ≤ (n:ℤ)+2*|x-z| := by
  have aa := burn_mono s (show n ≤ Q by omega) a
  have bb := burn_mono s cut b.1
  have miss := b.2
  rcases le_total z x with le|le
  · have reach : ∀ j : ℕ, z+j ≤ x →
        A o (z+j) (z+j-d) ∈ burn s (n+2*j) := by
      intro j
      induction j with
      | zero => simpa using fun (_ : z+(0:ℤ) ≤ x) => a
      | succ j ih =>
        intro bound
        obtain ⟨_,hB,hA⟩ := ok z x (by omega) aa bb (z+j) (by omega) (by omega)
        obtain ⟨ab,ba⟩ := bridgeEdge o (z+j) d
        have hit := along (along (ih (by omega)) ab hB) ba hA
        rwa [Nat.cast_succ, ← add_assoc, show n+2*(j+1)=n+2*j+1+1 by omega]
    rw [abs_of_nonneg (by omega)]
    by_contra! small
    apply miss
    have h := reach (x-z).toNat (by omega)
    rw [show z + ((x-z).toNat:ℤ) = x by omega] at h
    exact burn_mono s (by omega) h
  · have reach : ∀ j : ℕ, x ≤ z-j →
        A o (z-j) (z-j-d) ∈ burn s (n+2*j) := by
      intro j
      induction j with
      | zero => simpa using fun (_ : x ≤ z-(0:ℤ)) => a
      | succ j ih =>
        intro bound
        obtain ⟨hA,hB,_⟩ := ok x z (by omega) bb aa (z-j-1) (by omega) (by omega)
        obtain ⟨ab,ba⟩ := bridgeEdge o (z-j-1) d
        rw [show z-(j:ℤ)-1+1=z-j by omega] at ab ba hB
        have hit := along (along (ih (by omega)) (reverse_nbr ba) hB) (reverse_nbr ab) hA
        rwa [Nat.cast_succ, show z-((j:ℤ)+1)=z-j-1 by omega,
          show n+2*(j+1)=n+2*j+1+1 by omega]
    rw [abs_of_nonpos (by omega)]
    by_contra! small
    apply miss
    have h := reach (z-x).toNat (by omega)
    rw [show z - ((z-x).toNat:ℤ) = x by omega] at h
    exact burn_mono s (by omega) h


lemma recordRows (hhw : H ≤ W)
    (tip : fresh s t (A o 0 H)) (cut : t+1 ≤ Q)
    (old : ∀ z a, A o z a ∈ burn s t → z < 0 ∧ 0 ≤ a ∧ a ≤ W)
    (current : fresh s t (A o x y)) (west : x ≤ 0)
    (strip : 0 ≤ y ∧ y ≤ W) (upper : x = 0 → y ≤ H)
    (left : uClock o origin < 2*(x-y)) (ok : intact s Q K o (x-y)) :
    -(2*W) ≤ x ∧ y ≤ H ∧ (y = H → x = 0) ∧
      ∀ j, A o j y ∈ burn s t → j ≤ x := by
  have cur : fresh s t (A o x (x-(x-y))) := by simpa using current
  have right : ∀ j, A o j y ∈ burn s t → j ≤ x := by
    intro j hj
    by_contra! bad
    obtain ⟨z,n,hz,d,xc,uc,yc⟩ := recordCross left hj (by simp [uClock]; omega)
    simp [xClock,uClock,yClock] at xc uc yc
    have g := rowTime ok hz cur cut d
    rcases le_total z x with a|a
    · rw [abs_of_nonneg (by omega)] at g
      omega
    · rw [abs_of_nonpos (by omega)] at g
      omega
  by_cases before : x-y < -H
  · obtain ⟨z,n,hz,d,xc,uc,yc⟩ := recordCross left tip.1 (by simp [uClock]; omega)
    simp [xClock,uClock,yClock] at xc uc yc
    have nt : n ≤ t := by omega
    have oz := old z (z-(x-y)) (burn_mono s nt hz)
    have g := rowTime ok hz cur cut nt
    rcases le_total z x with a|a
    · rw [abs_of_nonneg (by omega)] at g
      exact ⟨by omega,by omega,by omega,right⟩
    · rw [abs_of_nonpos (by omega)] at g
      exact ⟨by omega,by omega,by omega,right⟩
  · exact ⟨by omega,by omega,by omega,right⟩

lemma freshColor (a : fresh s t u) (b : fresh s t v) : bit u = bit v := by
  induction t generalizing u v with
  | zero =>
    have first : ∀ p, fresh s 0 p → bit p = 1 := by
      intro p hp
      obtain ⟨h,hn⟩ := hp
      rw [burn_step] at h
      obtain ⟨q,hq,e⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp h).resolve_left hn)).1
      have eq : q = origin := mem_singleton.mp hq
      subst q
      simp [origin,nbrs] at e
      rcases e with rfl|rfl|rfl <;> rfl
    exact (first _ a).trans (first _ b).symm
  | succ t ih =>
    obtain ⟨p,f,e⟩ := prior a
    obtain ⟨q,g,d⟩ := prior b
    have next : ∀ i j, j ∈ nbrs i → bit i + bit j = 1 := by
      intro i j h
      rcases types (0,0) i with m|m <;> rw [m] at h ⊢
      · rcases atA h with rfl|rfl|rfl <;> simp
      · rcases atB h with rfl|rfl|rfl <;> simp
    have c := ih f g
    have a1 := next _ _ e
    have a2 := next _ _ d
    omega

theorem cap_record (hw : 0 ≤ W) (cut : t+1 ≤ Q)
    (strip : ∀ v ∈ burn s (t+1), ex o v ≤ 0 ∧ 0 ≤ sy o v ∧ sy o v ≤ W)
    (lead : ∀ a, A o 0 a ∉ burn s t)
    (sight : ∃ a, fresh s t (A o 0 a))
    (far : ex o origin ≤ -15*W-16)
    (good : ∀ x y, fresh s t (A o x y) →
      uClock o origin < 2*(x-y) ∧ intact s Q K o (x-y)) :
    ∃ (H : ℤ) (n : ℕ), Contained (play (turn s t o (H+2) (2*W)) n) := by
  obtain ⟨a,ha⟩ := sight
  have topFresh : ∃ H, fresh s t (A o 0 H) ∧ ∀ y, fresh s t (A o 0 y) → y ≤ H := by
    classical
    let F := (Icc (0:ℤ) W).filter (fun y => fresh s t (A o 0 y))
    have mem : ∀ y, fresh s t (A o 0 y) → y ∈ F := by
      intro y g
      exact mem_filter.mpr ⟨mem_Icc.mpr (by simpa using (strip _ g.1).2),g⟩
    have ne : F.Nonempty := ⟨a,mem _ ha⟩
    exact ⟨F.max' ne,(mem_filter.mp (F.max'_mem ne)).2, fun y hy => le_max' F y (mem y hy)⟩
  obtain ⟨H,tip,highest⟩ := topFresh
  have hh := strip _ tip.1
  simp only [exA,syA] at hh
  have old : ∀ z b, A o z b ∈ burn s t → z < 0 ∧ 0 ≤ b ∧ b ≤ W := by
    intro z b g
    have f := strip _ (burn_mono s (Nat.le_succ _) g)
    simp only [exA,syA] at f
    have ne : z ≠ 0 := by rintro rfl; exact lead _ g
    omega
  have rows : rowWave s t o (H+2) (2*W) := by
    intro v g
    rcases types o v with eq|eq <;> rw [eq] at g ⊢
    · have h := strip _ g.1
      simp only [exA,syA] at h
      obtain ⟨left,ok⟩ := good _ _ g
      have high : ex o v = 0 → sy o v ≤ H := by
        intro e
        exact highest _ (by rw [← e]; exact g)
      obtain ⟨a1,b1,c1,d1⟩ := recordRows hh.2.2 tip cut old g h.1 h.2 high left ok
      exact ⟨_,_,rfl,a1,h.1,h.2.1,by omega,by omega,d1⟩
    · have e := freshColor tip g
      simp at e
  have orig := strip _ (origin_burn s (t+1))
  refine ⟨H,cap_rows (by omega) (by omega) rows ?_
    (fun v g => (strip _ (burn_mono s (Nat.le_succ _) g)).1) (origin_burn s t) ?_⟩
  · simpa [peakA] using tip
  · have col : bit origin = 0 := rfl
    omega

#print axioms cap_record

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl



namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y z d W H a b : ℤ} {u v : V}
variable {s : Strategy} {n t Q K : ℕ}

/-! Counting protections in one oblique row and across disjoint rows. -/

def oblique (o : O) (v : V) := ex o v - sy o v

def pos (o : O) (d z : ℤ) :=
  if z % 2 = 0 then A o (d+z/2) (z/2) else B o (d+z/2+1) (z/2+1)

@[simp] lemma atPos (o : O) (d y : ℤ) : pos o d (2*y) = A o (d+y) y := by
  unfold pos
  rw [if_pos (by omega)]
  congr 1 <;> omega

@[simp] lemma betweenPos (o : O) (d y : ℤ) : pos o d (2*y-1) = B o (d+y) y := by
  unfold pos
  rw [if_neg (by omega)]
  congr 1 <;> omega

@[simp] lemma dPos (o : O) (d z : ℤ) : oblique o (pos o d z) = d := by
  unfold pos
  split <;> simp [oblique]

@[simp] lemma hPos (o : O) (d z : ℤ) : level o (pos o d z) = z := by
  unfold pos
  split <;> simp [level] <;> omega

lemma nextPos (o : O) (d z : ℤ) : pos o d (z+1) ∈ nbrs (pos o d z) := by
  unfold pos
  split_ifs <;> first | omega | (simp [nbrs,A,B]; omega)

lemma advancePos (a : ℤ) (start : pos o d a ∈ burn s Q)
    (length : a ≤ b) (time : (Q:ℤ)+b-a ≤ K)
    (free : ∀ z, a ≤ z → z ≤ b → pos o d z ∉ walls s K) :
    pos o d b ∈ burn s K := by
  have reach : ∀ j : ℕ, a+j ≤ b → pos o d (a+j) ∈ burn s (Q+j) := by
    intro j
    induction j with
    | zero => simpa using fun (_ : a+(0:ℤ) ≤ b) => start
    | succ j ih =>
      intro h
      have k := spread (ih (by omega)) (nextPos o d (a+j))
      rw [Nat.cast_succ, show a+((j:ℤ)+1)=a+j+1 by omega]
      exact k.resolve_right (fun g => free _ (by omega) (by omega)
        (walls_mono s (show Q+j+1 ≤ K by omega) g))
  have h := reach (b-a).toNat (by omega)
  rw [show a+((b-a).toNat:ℤ)=b by omega] at h
  exact burn_mono s (by omega) h

lemma retractPos (a : ℤ) (start : pos o d a ∈ burn s Q)
    (length : b ≤ a) (time : (Q:ℤ)+a-b ≤ K)
    (free : ∀ z, b ≤ z → z ≤ a → pos o d z ∉ walls s K) :
    pos o d b ∈ burn s K := by
  have reach : ∀ j : ℕ, b ≤ a-j → pos o d (a-j) ∈ burn s (Q+j) := by
    intro j
    induction j with
    | zero => simpa using fun (_ : b ≤ a-(0:ℤ)) => start
    | succ j ih =>
      intro h
      have e := nextPos o d (a-j-1)
      rw [show a-(j:ℤ)-1+1=a-j by omega] at e
      have k := spread (ih (by omega)) (reverse_nbr e)
      rw [Nat.cast_succ, show a-((j:ℤ)+1)=a-j-1 by omega]
      exact k.resolve_right (fun g => free _ (by omega) (by omega)
        (walls_mono s (show Q+j+1 ≤ K by omega) g))
  have h := reach (a-b).toNat (by omega)
  rw [show a-((a-b).toNat:ℤ)=b by omega] at h
  exact burn_mono s (by omega) h


def span (s : Strategy) (K : ℕ) (o : O) (W : ℤ) :=
  ∀ v ∈ burn s K, 0 ≤ sy o v ∧ sy o v ≤ W

def fence (s : Strategy) (K : ℕ) (o : O) (d : ℤ) :=
  (walls s K).filter fun v => oblique o v = d

def active (s : Strategy) (Q : ℕ) (o : O) (d : ℤ) :=
  ∃ z, A o z (z-d) ∈ burn s Q

lemma endPosts (width : span s K o W) (time : (Q:ℤ)+2*W+2 ≤ K)
    (hw : 0 ≤ W) (early : A o z (z-d) ∈ burn s Q) :
    (∃ p ∈ fence s K o d, level o p < 2*(z-d)) ∧
    (∃ p ∈ fence s K o d, 2*(z-d) < level o p) := by
  have hit : pos o d (2*(z-d)) ∈ burn s Q := by simpa using early
  have ran := width _ (burn_mono s (show Q ≤ K by omega) early)
  simp only [syA] at ran
  have safe : pos o d (2*(z-d)) ∉ walls s K :=
    fun g => disjoint_left.mp (burn_free s K) (burn_mono s (by omega) hit) g
  constructor
  · by_contra! h
    have outside : pos o d (-2) ∈ burn s K := by
      apply retractPos _ hit (by omega) (by omega)
      intro k _ g m
      have low := h (pos o d k) (mem_filter.mpr ⟨m,dPos ..⟩)
      rw [hPos] at low
      exact safe ((show k = 2*(z-d) by omega) ▸ m)
    have fail := width _ outside
    have h1 := hPos o d (-2)
    unfold level bit at h1
    omega
  · by_contra! h
    have outside : pos o d (2*W+1) ∈ burn s K := by
      apply advancePos _ hit (by omega) (by omega)
      intro k g _ m
      have high := h (pos o d k) (mem_filter.mpr ⟨m,dPos ..⟩)
      rw [hPos] at high
      exact safe ((show k = 2*(z-d) by omega) ▸ m)
    have fail := width _ outside
    rw [show 2*W+1=2*(W+1)-1 by omega,betweenPos,syB] at fail
    omega

lemma outsideCost (width : span s K o W) (time : (Q:ℤ)+2*W+2 ≤ K)
    (hw : 0 ≤ W) (early : active s Q o d) :
    2 ≤ (fence s K o d).card := by
  obtain ⟨z,hz⟩ := early
  obtain ⟨⟨p,m,g⟩,q,n,h⟩ := endPosts width time hw hz
  have ne : p ≠ q := by rintro rfl; omega
  have sub : ({p,q}: Finset V) ⊆ fence s K o d := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption
  simpa [ne] using card_le_card sub

lemma interiorCost (width : span s K o W) (time : (Q:ℤ)+2*W+2 ≤ K)
    (hw : 0 ≤ W) (broken : ¬ intact s Q K o d) :
    3 ≤ (fence s K o d).card := by
  unfold intact at broken
  push Not at broken
  obtain ⟨i,j,ij,hi,hj,k,ki,kj,gap⟩ := broken
  have ri := width _ (burn_mono s (show Q ≤ K by omega) hi)
  have rj := width _ (burn_mono s (show Q ≤ K by omega) hj)
  simp only [syA] at ri rj
  have hit : pos o d (2*(i-d)) ∈ burn s Q := by simpa using hi
  have between : ∃ p ∈ fence s K o d, 2*(i-d) ≤ level o p ∧ level o p ≤ 2*(j-d) := by
    by_contra! h
    have walk : ∀ b, 2*(i-d) ≤ b → b ≤ 2*(j-d) → pos o d b ∈ burn s K := by
      intro b lb ub
      apply advancePos _ hit lb (by omega)
      intro a low high m
      have g := h (pos o d a) (mem_filter.mpr ⟨m,dPos ..⟩)
      rw [hPos] at g
      omega
    have e1 := walk (2*(k-d)) (by omega) (by omega)
    have e2 := walk (2*(k+1-d)-1) (by omega) (by omega)
    have e3 := walk (2*(k+1-d)) (by omega) (by omega)
    apply gap
    · simpa using e1
    · simpa using e2
    · simpa using e3
  obtain ⟨p,m,g⟩ := (endPosts width time hw hi).1
  obtain ⟨q,n,u⟩ := (endPosts width time hw hj).2
  obtain ⟨r,l,b,c⟩ := between
  have ne : p ≠ q := by rintro rfl; omega
  have nr : p ≠ r := by rintro rfl; omega
  have qr : q ≠ r := by rintro rfl; omega
  have sub : ({p,q,r}: Finset V) ⊆ fence s K o d := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  simpa [ne,nr,qr] using card_le_card sub

/-- Occupied oblique A rows that can pay for a late record, at cutoffs Q and K. -/
noncomputable def debt (s : Strategy) (Q K : ℕ) (o : O) : Finset ℤ := by
  classical
  exact ((burn s Q).image (oblique o)).filter fun d =>
    active s Q o d ∧ (d ≤ 0 ∨ ¬ intact s Q K o d)

lemma in_debt (early : A o x y ∈ burn s Q) (bad : x-y ≤ 0 ∨ ¬ intact s Q K o (x-y)) :
    x-y ∈ debt s Q K o := by
  classical
  unfold debt
  refine mem_filter.mpr ⟨mem_image.mpr ⟨_,early,by simp [oblique]⟩,⟨x,?_⟩,bad⟩
  simpa using early

lemma costs (width : span s K o W) (time : (Q:ℤ)+2*W+2 ≤ K) (hw : 0 ≤ W)
    {I : Finset ℤ} (regular : ∀ d ∈ I, 0 < d ∧ active s Q o d) :
    2 * I.card + (debt s Q K o).card ≤ K := by
  classical
  let D := debt s Q K o
  let S := I ∪ D
  have dis : (S : Set ℤ).PairwiseDisjoint (fence s K o) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro v hi hj
    exact h (((mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2)
  have sub : S.biUnion (fence s K o) ⊆ walls s K := by
    intro v hv
    obtain ⟨i,_,g⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp g).1
  have estimate : ∑ i ∈ S, ((if i ∈ I then 2 else 0) + (if i ∈ D then 1 else 0))
      ≤ ∑ i ∈ S, (fence s K o i).card := by
    apply sum_le_sum
    intro i _
    by_cases h : i ∈ D
    · rw [if_pos h]
      have g : active s Q o i ∧ (i ≤ 0 ∨ ¬ intact s Q K o i) := (mem_filter.mp h).2
      by_cases a : i ∈ I
      · rw [if_pos a]
        exact interiorCost width time hw (g.2.resolve_left (not_le.mpr (regular i a).1))
      · rw [if_neg a]
        have g1 := outsideCost width time hw g.1
        omega
    · rw [if_neg h]
      by_cases a : i ∈ I
      · rw [if_pos a]
        exact outsideCost width time hw (regular i a).2
      · simp [a]
  have ii : S ∩ I = I := inter_eq_right.mpr subset_union_left
  have dd : S ∩ D = D := inter_eq_right.mpr subset_union_right
  rw [sum_add_distrib, ← card_biUnion dis, ← sum_filter, ← sum_filter, filter_mem_eq_inter,
      filter_mem_eq_inter, ii, dd] at estimate
  have lim := estimate.trans ((card_le_card sub).trans (walls_card s K))
  simpa [D,mul_comm] using lim

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl


/-! Each late record requires a distinct newly burning site in an exceptional row. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y z d W H N m : ℤ} {u v : V}
variable {s : Strategy} {n t Q K : ℕ}

/-- At a first x-record the upper x-clock equals 2 m for the first time. -/
def marked (s : Strategy) (t : ℕ) (o : O) (m : ℤ) :=
  (∀ v ∈ burn s (t+1), ex o v ≤ m) ∧
  (∀ y, A o m y ∉ burn s t) ∧
  ∃ y, fresh s t (A o m y)

lemma atDate (source : ex o origin = 0) (hm : 0 < m)
    (goal : v ∈ burn s n) (above : 2*m ≤ xClock o v) :
    ∃ t, marked s t o m ∧ (t:ℤ)+1+xClock o v-2*m ≤ n := by
  induction n generalizing v with
  | zero =>
    have eq : v = origin := mem_singleton.mp goal
    rw [eq] at above
    have col : bit origin = 0 := rfl
    unfold xClock at above
    omega
  | succ n ih =>
    by_cases early : ∃ w ∈ burn s n, 2*m ≤ xClock o w
    · by_cases old : v ∈ burn s n
      · obtain ⟨k,h,g⟩ := ih old above
        exact ⟨k,h,by omega⟩
      rw [burn_step] at goal
      obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp goal).resolve_left old)).1
      have prev := (recordStep o e).1
      by_cases a : 2*m ≤ xClock o p
      · obtain ⟨k,h,g⟩ := ih hp a
        exact ⟨k,h,by omega⟩
      obtain ⟨p',f,b⟩ := early
      obtain ⟨k,h,g⟩ := ih f b
      exact ⟨k,h,by omega⟩
    push Not at early
    have top : ∀ w ∈ burn s (n+1), xClock o w ≤ 2*m := by
      intro w hw
      rw [burn_step] at hw
      rcases mem_union.mp hw with old|new
      · exact (early w old).le
      obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
      have prev := (recordStep o e).1
      have low := early p hp
      omega
    have lim := top _ goal
    have no : ∀ y, A o m y ∉ burn s n := by
      intro y h
      have e := early _ h
      simp [xClock] at e
    refine ⟨n,⟨?_,no,?_⟩,by omega⟩
    · intro w h
      have g := top _ h
      unfold xClock bit at g
      omega
    · rcases types o v with g|g <;> rw [g] at goal above lim
      · simp [xClock] at above lim
        rw [show ex o v = m by omega] at goal
        exact ⟨_,goal,no _⟩
      · simp [xClock] at above lim
        omega


def slide (o : O) (m : ℤ) : O := (o.1-m,o.2+m)

@[simp] lemma slideA (o : O) (m i j : ℤ) : A (slide o m) i j = A o (i+m) j := by
  simp [slide,A]
  omega

@[simp] lemma slideB (o : O) (m i j : ℤ) : B (slide o m) i j = B o (i+m) j := by
  simp [slide,B]
  omega

@[simp] lemma slideX (o : O) (m : ℤ) (v : V) : ex (slide o m) v = ex o v - m := by
  simp [slide,ex]
  omega

@[simp] lemma slideY (o : O) (m : ℤ) (v : V) : sy (slide o m) v = sy o v := by
  simp [slide,sy,ex]
  omega

lemma intactShift (ok : intact s Q K o (d+m)) : intact s Q K (slide o m) d := by
  intro i j ij hi hj k a b
  simp only [slideA] at hi hj
  have g := ok (i+m) (j+m) (by omega) (by simpa using hi) (by simpa using hj)
    (k+m) (by omega) (by omega)
  rw [show k+m+1=k+1+m by omega] at g
  simpa using g



lemma debtAt (neg : impossible) (source : ex o origin = 0)
    (width : span s K o W) (hw : 0 ≤ W) (low : 15*W+16 ≤ m)
    (date : marked s t o m) (when : t+1 ≤ Q) (cut : Q ≤ K) :
    ∃ d ∈ debt s Q K o, ∃ y ∈ Icc (0:ℤ) W, fresh s t (A o (d+y) y) := by
  by_contra! none
  obtain ⟨z,hz⟩ := date.2.2
  have strip : ∀ v ∈ burn s (t+1),
      ex (slide o m) v ≤ 0 ∧ 0 ≤ sy (slide o m) v ∧ sy (slide o m) v ≤ W := by
    intro v hv
    rw [slideX,slideY]
    exact ⟨sub_nonpos.mpr (date.1 _ hv),width _ (burn_mono s (when.trans cut) hv)⟩
  have lead : ∀ b, A (slide o m) 0 b ∉ burn s t := by simpa using date.2.1
  have sight : ∃ b, fresh s t (A (slide o m) 0 b) := ⟨z,by simpa using hz⟩
  have far : ex (slide o m) origin ≤ -15*W-16 := by rw [slideX]; omega
  have good : ∀ x y, fresh s t (A (slide o m) x y) →
      uClock (slide o m) origin < 2*(x-y) ∧
      intact s Q K (slide o m) (x-y) := by
    intro x y f
    have band : 0 ≤ y ∧ y ≤ W := by simpa using (strip _ f.1).2
    rw [slideA] at f
    have g : ¬ (x+m-y ≤ 0 ∨ ¬ intact s Q K o (x+m-y)) := by
      intro bad
      have here := in_debt (burn_mono s when f.1) bad
      exact none _ here y (mem_Icc.mpr band) (by simpa using f)
    push Not at g
    refine ⟨?_,intactShift ?_⟩
    · have orig := width _ (origin_burn s K)
      have bit0 : bit origin = 0 := rfl
      simp only [uClock,slideX,slideY]
      omega
    · rw [show x-y+m=x+m-y by omega]
      exact g.2
  obtain ⟨_,n,h⟩ := cap_record hw when strip lead sight far good
  exact neg _ n h


def pays (s : Strategy) (o : O) (m : ℤ) (p : ℤ × ℤ) :=
  ∃ t, marked s t o m ∧ fresh s t (A o (p.1+p.2) p.2)

lemma pays_unique {m' : ℤ} {p : ℤ × ℤ} (a : pays s o m p) (b : pays s o m' p) :
    m = m' := by
  obtain ⟨t,e,g⟩ := a
  obtain ⟨k,f,h⟩ := b
  have eq : t = k := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with l|l
    · exact h.2 (burn_mono s l g.1)
    · exact g.2 (burn_mono s l h.1)
  subst k
  obtain ⟨_,g1⟩ := e.2.2
  obtain ⟨_,h1⟩ := f.2.2
  have i := e.1 _ h1.1
  have j := f.1 _ g1.1
  simp only [exA] at i j
  omega

/-- Records at different dates pay with different sites. This argument works with
    any set of rows covering the obstructions that occur by the last record. -/
lemma countThrough {j : ℤ} {R : Finset ℤ}
    (neg : impossible) (source : ex o origin = 0)
    (width : span s K o W) (hw : 0 ≤ W) (cut : Q ≤ K)
    (goal : A o N H ∈ burn s n) (last : j ≤ N) (avail : (n:ℤ)-2*(N-j) ≤ Q)
    (cover : ∀ i ∈ debt s Q K o, i ≤ j → i ∈ R) :
    (j-15*W-15).toNat ≤ R.card * (W+1).toNat := by
  classical
  let J := Icc (15*W+16) j
  let Vals := R ×ˢ Icc (0:ℤ) W
  have all : ∀ m ∈ J, ∃ p ∈ Vals, pays s o m p := by
    intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    obtain ⟨k,d,dt⟩ := atDate source (show 0 < m by omega) goal (by simp [xClock]; omega)
    simp only [xClock,exA,bitA] at dt
    obtain ⟨z,a,y,b,f⟩ := debtAt neg source width hw lo d (show k+1 ≤ Q by omega) cut
    have ub := d.1 _ f.1
    have yr := mem_Icc.mp b
    simp only [exA] at ub
    exact ⟨(z,y),mem_product.mpr ⟨cover z a (by omega),b⟩,k,d,f⟩
  let pick := fun m => if hm : m ∈ J then (all m hm).choose else (0,0)
  have ok : ∀ m ∈ J, pick m ∈ Vals ∧ pays s o m (pick m) := by
    intro m hm
    simp only [pick,dif_pos hm]
    exact (all m hm).choose_spec
  have card : J.card ≤ Vals.card := by
    apply card_le_card_of_injOn pick (fun m hm => (ok m hm).1)
    intro i hi j hj eq
    exact pays_unique ((show pick i = pick j from eq) ▸ (ok i hi).2) (ok j hj).2
  simp only [J,Vals,card_product,Int.card_Icc] at card
  rw [show j+1-(15*W+16)=j-15*W-15 by omega,sub_zero] at card
  exact card

lemma countDates (neg : impossible) (source : ex o origin = 0)
    (width : span s K o W) (hw : 0 ≤ W) (splitAt : (Q:ℤ)+2*W+2 = K)
    (goal : A o N H ∈ burn s K) :
    (N-16*W-16).toNat ≤ (debt s Q K o).card * (W+1).toNat := by
  rw [show N-16*W-16=N-W-1-15*W-15 by omega]
  exact countThrough neg source width hw (show Q ≤ K by omega) goal (by omega) (by omega)
    (fun _ a _ => a)

lemma rowsPresent (source : ex o origin = 0)
    (width : span s K o W) (splitAt : (Q:ℤ)+2*W+2 = K)
    (goal : A o N H ∈ burn s K) :
    ∀ d ∈ Icc (1:ℤ) (N-2*W-1), 0 < d ∧ active s Q o d := by
  intro d hd
  have coord := mem_Icc.mp hd
  have orig := width _ (origin_burn s K)
  have limits := width _ goal
  simp only [syA] at limits
  have col : bit origin = 0 := rfl
  have left : uClock o origin < 2*d := by unfold uClock; omega
  obtain ⟨z,n,hz,_,_,u,_⟩ := recordCross left goal (by simp [uClock]; omega)
  simp only [uClock,exA,syA,bitA] at u
  exact ⟨by omega,z,burn_mono s (by omega) hz⟩

theorem speed_width (neg : impossible) (source : ex o origin = 0)
    (width : span s K o W) (hw : 0 ≤ W) (long : 2*W+2 ≤ (K:ℤ))
    (goal : A o N H ∈ burn s K) :
    2*(N-2*W-1).toNat*(W+1).toNat + (N-16*W-16).toNat ≤ K*(W+1).toNat := by
  let Q := ((K:ℤ)-2*W-2).toNat
  have cut : (Q:ℤ)+2*W+2=K := by unfold Q; omega
  have paid := countDates neg source width hw cut goal
  have cost := costs width cut.le hw (rowsPresent source width cut goal)
  rw [Int.card_Icc,show N-2*W-1+1-1=N-2*W-1 by omega] at cost
  exact (Nat.add_le_add_left paid _).trans (by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ cost)

#print axioms speed_width

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl

/-! One-ended strips and the limiting oblique rows. -/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y z d W H N L m : ℤ} {u v : V}
variable {s : Strategy} {n t Q K : ℕ}

def eventuallyIntact (s : Strategy) (o : O) (d : ℤ) :=
  ∀ Q : ℕ, ∃ K : ℕ, intact s Q K o d

lemma intact_mono (ok : intact s Q K o d) (grow : K ≤ n) : intact s Q n o d := by
  intro i j ij hi hj k a b
  obtain ⟨f,g,h⟩ := ok i j ij hi hj k a b
  exact ⟨burn_mono s grow f,burn_mono s grow g,burn_mono s grow h⟩

lemma commonCutoff (s : Strategy) (o : O) (Q : ℕ) (F : Finset ℤ) :
    ∃ K : ℕ, Q ≤ K ∧ ∀ d ∈ F, eventuallyIntact s o d → intact s Q K o d := by
  induction F using Finset.induction_on with
  | empty => exact ⟨Q,le_rfl,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨k,cut,h⟩ := ih
    by_cases ok : eventuallyIntact s o i
    · obtain ⟨n,g⟩ := ok Q
      refine ⟨max k n,by omega,?_⟩
      intro d hd a
      rcases mem_insert.mp hd with rfl|b
      · exact intact_mono g (by omega)
      · exact intact_mono (h _ b a) (by omega)
    · refine ⟨k,cut,?_⟩
      intro d hd a
      rcases mem_insert.mp hd with rfl|b
      · exact (ok a).elim
      · exact h _ b a

noncomputable def exceptions (s : Strategy) (o : O) (L W N : ℤ) : Finset ℤ := by
  classical
  exact (Icc (L-W) N).filter fun d => d ≤ 0 ∨ ¬ eventuallyIntact s o d

theorem strip_density (neg : impossible) (source : ex o origin = 0)
    (width : ∀ K, span s K o W) (hw : 0 ≤ W)
    (left : ∀ n, ∀ v ∈ burn s n, L ≤ ex o v)
    (goal : A o N H ∈ burn s Q) :
    (N-15*W-15).toNat ≤ (exceptions s o L W N).card * (W+1).toNat := by
  classical
  obtain ⟨K,c,h⟩ := commonCutoff s o Q (Icc (L-W) N)
  apply countThrough neg source (width K) hw c goal le_rfl (by omega)
  intro d hd top
  have f : active s Q o d ∧ (d ≤ 0 ∨ ¬ intact s Q K o d) := (mem_filter.mp hd).2
  obtain ⟨z,hz⟩ := f.1
  have lb := left _ _ hz
  have ub := width _ _ hz
  simp only [exA,syA] at lb ub
  have pair : d ∈ Icc (L-W) N := mem_Icc.mpr (by omega)
  exact mem_filter.mpr ⟨pair,f.2.imp id (fun no ok => no (h _ pair ok))⟩

#print axioms strip_density

/-- One-ended strip confinement with only finitely many exceptional positive rows
    implies that some strategy contains the fire. No escape-speed assumption. -/
theorem cap_strip (source : ex o origin = 0)
    (width : ∀ K, span s K o W) (hw : 0 ≤ W)
    (left : ∀ n, ∀ v ∈ burn s n, L ≤ ex o v)
    (regular : ∃ D : ℤ, ∀ d, D < d → eventuallyIntact s o d) :
    ∃ r : Strategy, ∃ n, Contained (play r n) := by
  classical
  by_contra! neg
  obtain ⟨D,ok⟩ := regular
  let I := Icc (L-W) (max D 0)
  let Bnd : ℤ := (↑(I.card * (W+1).toNat) : ℤ) + 15*W + 15
  have top : ∀ n x y, A o x y ∈ burn s n → x ≤ Bnd := by
    intro n x y h
    have sub : exceptions s o L W x ⊆ I := by
      intro i hi
      have g : i ∈ Icc (L-W) x ∧ (i ≤ 0 ∨ ¬ eventuallyIntact s o i) :=
        mem_filter.mp hi
      have lo := (mem_Icc.mp g.1).1
      apply mem_Icc.mpr
      refine ⟨lo,?_⟩
      by_contra! high
      exact g.2.resolve_left (by omega) (ok _ (by omega))
    have g := (strip_density neg source width hw left h).trans
      (Nat.mul_le_mul_right _ (card_le_card sub))
    unfold Bnd
    omega
  have lim : ∀ n, ∀ v ∈ burn s n, ex o v ≤ Bnd+1 := by
    intro n
    induction n with
    | zero =>
      intro v h
      have e : v = origin := mem_singleton.mp h
      rw [e,source]
      unfold Bnd
      omega
    | succ n ih =>
      intro v h
      rcases types o v with eq|eq <;> rw [eq] at h ⊢
      · rw [exA]
        exact (top _ _ _ h).trans (by omega)
      · rw [burn_step] at h
        rcases mem_union.mp h with old|new
        · exact ih _ old
        obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
        rcases atB (reverse_nbr e) with rfl|rfl|rfl <;>
          have bound := top _ _ _ hp <;> rw [exB] <;> omega
  let cells := Icc L (Bnd+1) ×ˢ Icc (0:ℤ) W
  let area := (cells.image (fun z => A o z.1 z.2)) ∪ (cells.image (fun z => B o z.1 z.2))
  have bounded : ∀ n, burn s (0+n) ⊆ area := by
    intro n v hv
    have pair : (ex o v,sy o v) ∈ cells :=
      mem_product.mpr ⟨mem_Icc.mpr ⟨left _ _ hv,lim _ _ hv⟩,mem_Icc.mpr (width _ _ hv)⟩
    rcases types o v with eq|eq
    · exact mem_union_left _ (mem_image.mpr ⟨_,pair,eq.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,pair,eq.symm⟩)
  obtain ⟨n,h⟩ := stop_by_bound s area 0 bounded
  exact neg _ n h

#print axioms cap_strip

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl

```
