# Width and directional progress for one firefighter on the honeycomb

Partial Lean results by jamesl34j with Codex (GPT-6), for [the one-firefighter problem](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

**If the fire cannot be contained by any strategy, then any play with at least 2K total directional advances by turn K must already have spread across at least √(K/316) − 4 coordinate units on each of the three lattice axes.** More generally we bound how much directional progress a play can make if it stays narrow. The bound allows arbitrary intervening turns. We also obtain a local test for closing off the tip of a wave.

Here W is an upper bound on the maximum coordinate minus the minimum coordinate over all burned vertices at time K. Directional progress H is the sum of the six signed height maxima defined in SplitProof. For the square-root statement below use D = 0 and 316W² + 2114W + 1755 ≤ 316(W+4)². No qualifying prefix that proves containment is known to us. The full problem remains open.

## Replaying the Lean proofs

Use Lean and Mathlib 4.33.1. Start with [SplitProof.lean](https://github.com/jamesl34j/left-to-solve-biology/blob/e856f6a018489e6b5777426bc5d9f725b8754cc7/research/hexagonal-grid-firefighter-one-per-turn/round2/SplitProof.lean) and the GrowthProof block from [the growth note](https://github.com/jamesl34j/left-to-solve-biology/blob/0236516837293b176572cef9cfd8f6a09579eb67/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-3.md). From the pinned [retiredrats #1367 note](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md), extract these modules in order.

    Rows Edges Calendar Ledger Ordering Spacing Surplus Window Transfer Area
    Brick Schedules Legalize Equivalence Deadlines Lines Perimeter Chains
    Capacity Receipts Trails

Save each new Lean block below under its heading. Compile in order with the dependencies and this directory on LEAN_PATH, checking the exit status after each file X.

    lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Axiom reports should use only propext, Classical.choice and Quot.sound.

The first group of modules ends at Span48.lean. For the separate local test, use SplitProof and [DualProof.lean in note 11](https://github.com/jamesl34j/left-to-solve-biology/blob/2b29d755ddd6416e0aa56cd6db090370edb3c17d/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-11.md), then Adjoin.lean and Outlets48.lean. Compile the two groups as separate roots because they include overlapping auxiliary declarations. Neither requires the numbered growth computation tables.

## All three axes and a sharper terminal estimate

Write $H(t)$ for the sum of the six signed heights, $Q(t)=H(t)-2t$ and $C(t)$ for the global front credit. Let $W$ bound the range of **any one** of $X,Y,Z$ in the set burnt by date $K$. Assume universal noncontainment and $H(K)\ge2K-D$ for an integer $D\ge0$. Then
\[
 K\le316W^2+2114W+1755+(158W+144)D.
\]
This is `all_axis48`. Its contrapositive `all_witness48` gives a finite sufficient witness for existence of a containing strategy. No assumption is made on the moving directions at intermediate dates.

The rotation $(X,Y,\varepsilon)\mapsto(Y,-Z,\varepsilon)$ fixes the origin and has order three. It preserves adjacency, and conjugating the strategy by it rotates both the burning and defended sets. The six coordinate maxima and six heights are permuted, so the total height is unchanged. Both the set of seen guards and the full front rotate with the strategy, preserving the global credit. Thus every axis can serve as the $Z$ axis, by `change_axis47`. In particular the credit bound
\[
              K\le316WU+402W+288U+456
\]
also holds for any axis if $C(K)\le U$ and $W\le U$.

### The last transverse pause

Suppose $K\ge2W+2$, as the smaller cases follow immediately. Take the last date $r<K$ when both signs of $Z$ stay still, and let $w$ be the actual transverse coordinate range there. Such a date exists because the transverse height width $w_2$ is at most $2W+1$. Every later date before $K$ increases $w_2$ by at least one. Since $w_2(r)\ge2w-1$, we have
\[
               K-r\le2(W-w)+3.
\]
The four other heights increase by at most four per date in total, so
\[
 H(K)-H(r)\le4(K-r)+2(W-w)+2.
\]
At the pause the two-end projection gives $2C(r)+Q(r)\le4w+9$. Together these inequalities yield
\[
       2U+2w\le6W+D+17,\qquad U=\max(W,C(r)).
\]

If $r<(2w+1)(68U+68)$, substituting the upper bound on $U$ and using $0\le w\le W$ proves the result. This case uses $2wW\le w^2+W^2$ in `short_tail48`.

Otherwise the one-way theorem applies at $r$ with width $w$ and credit cap $U$. All fresh points at $r$ have the same sign of longitudinal height, with absolute value at least $4U+4$. Each fresh point through $K$ has a predecessor chain to such a point and the remaining time is at most $2W+3$. Its longitudinal height therefore has the same sign and absolute value at least $2W+1$. Since the other longitudinal coordinate differs by at most $2W$, both directions at the opposite end remain stationary through the whole tail.

Now only one end contributes to the front at $r$, so it contains at most $w+1$ sites. Also the four longitudinal heights together can grow by at most two per date. Hence
\[
 2C(r)+Q(r)\le2w+7,\qquad H(K)-H(r)\le2(K-r)+2(W-w)+2,
 \qquad 2U\le2W+D+9.
\]
Apply the credit bound at $r$ using $W,U$ and add $K-r\le2W+3$ to obtain the claimed inequality.

In particular, putting $B(W)=316W^2+2114W+1755$, `deficit48` proves the following explicit loss once $K>B(W)$.
\[
       H(K)\le 2K+\left\lfloor\frac{B(W)-K}{158W+144}\right\rfloor.
\]
Indeed $D=0$ would be impossible, so use the actual nonnegative deficit $2K-H(K)$.

## Consequences for a stretch of turns

These examples use the constants in `Front.all_axis48`. Assume no strategy contains the fire. Take a prefix through date K with range of any one axis at most W. Define

    F(W) = 316W²+2114W+1755
    G(W) = 158W+144
    d(i) = max(0,2i−H(i)).

For any i≤K, let m(r) count the moving directions on turn r, from date r to r+1. Let L be the sum of max(0,2−m(r)) over i≤r<K, and N the number of those turns with m(r)≤1. Then

    K ≤ F(W)+G(W)·max(0,2i−H(i)+L) ≤ F(W)+G(W)·(d(i)+2N).

Indeed H(r+1)=H(r)+m(r), so the total height deficit at K cannot exceed the initial signed deficit plus L. A stall costs two units and a singleton costs one. This is the content of `weighted_interval48` and `low_density48`. In a fixed strip, for any fixed i, the proportion of turns with at most one mover has lower limit at least 1/(2G(W)).

When there are at least two movers on every turn from i through K−1, `many_interval48` gives

    K ≤ F(W)+G(W)·d(i).

The same conclusion holds if singleton turns alone are excluded and

    H(i)+2C(i) ≥ 2i+6,

where C is the global credit. To see this, suppose r is the first turn with zero movers. The front is empty, so C(r)≤r+1−mass(r). Since H(r)≤2·mass(r)+3 one gets H(r)+2C(r)≤2r+5. Before r every turn had at least two movers, and C is nondecreasing. This contradicts the displayed condition (`protected47`, `interval48`). The initial condition holds automatically when H(i)≥2i because C(i)≥3. For general starting dates the distinction between a singleton and a stall matters.

## Illustrative arithmetic

Take W=64. These are conditional tests on prefixes, without assuming any such prefix has been found.

- Starting at zero, the first singleton must occur on some turn r<1,431,388 if the width bound lasts that long (`first_singleton48`).
- Starting at a date i with H(i)=2i−8 and C(i)≥7, an interval with no singleton ends by date 1,513,435. This is an absolute terminal date, so its length is at most 1,513,435−i.
- If H(i)=2i−8 and K=100,000,000, there must be at least 4,802 turns with at most one mover in [i,K), regardless of the credit at i.

The estimates apply to the total range across the burnt set at K, including everything burnt before i. Merely bounding the width of the latest advancing sites does not suffice.

## Derivation of the intermediate bound in Horizon47

The next argument proves the preliminary estimate used before the sharper terminal analysis above.

Write H(t) for the sum of the six maximum directional heights at date t. Each directional maximum increases by zero or one per turn, so H(t) counts all such increases through t. Write W for an upper bound on the range of Z across the burnt set at date K, and let D be any nonnegative integer such that H(K) ≥ 2K−D.

Under the hypothesis that no strategy ever contains the fire, `Front.horizon_strip47` proves

    K ≤ 3160W² + 6444W + 3338 + (316W+288)D.

Only the terminal width and total height are needed. There is no condition on how many directions moved at any earlier turn. With D = max(0,2K−H(K)), this gives a linear lower bound on height lost relative to speed two in any fixed strip. With D = 0, the transverse range must grow at least on the order of √K.

Equivalently, any finite violation proves that some strategy contains the fire by some finite date (`Front.finite_strip47`). The containing strategy may differ from the one producing the tested prefix. The argument gives a sufficient test and leaves the existence of a passing prefix open.

## Path variation

Take the coordinates (X,Y,ε), with ε in {0,1}, Z=X+Y+ε, and h=−2X−ε the height in direction 0. Put C(t)=|front(t)|+|seen(t)|−∑Mᵢ(t), the global credit from SplitProof. Assume U≥W and U≥C(K). We prove the intermediate estimate

    K ≤ 316WU + 402W + 288U + 456.                         (1)

Fix 2U+2 ≤ t ≤ K and set R=t−2U−2. Inside A=burn(t), the intrinsic balls around the origin up to t are precisely the earlier burnt sets. For each of the row families d=X,Y, consider the connected segments of constant d in A reached by R. Let F_d be their lower feet, and J_d their distinct row labels.

The in-row zigzag distance within one such segment is at most 2U+1. By t, a guard is due at each lower foot, and at least one additional guard is due at the far end of each occupied row. Thus |F_d|+|J_d| ≤ due(t) separately for each d. Since guards due are seen, credit is monotone and 2∑Mᵢ(t)≤H(t)+3, twice due(t) is at most H(t)+2U+3. The four longitudinal extrema at t have predecessors at R within height t−R. Counting labels between these extrema gives

    2(|J_X|+|J_Y|) ≥ H₀(t)+H₃(t)+H₁(t)+H₄(t)−4(t−R)+2.

Subtract this from the two guard bounds and use H₂(t)+H₅(t)≤2U+1. The total number of segments beyond one per occupied label is bounded by

    ∑_d (|F_d|−|J_d|) ≤ 12U+10.                            (2)

These are `Geom.charge_count41`, `Front.due45`, `Geom.amount42` and `Geom.component_cost46`.

For a vertex x first burnt at t, take its first-arrival path to the origin and keep the prefix ending at y at R. Write v for the total number of X and Y changes on this prefix. When d changes, the new d-segment cannot have been entered earlier. The changing step has zero displacement in the along-row distance coordinate, so a return would give an earlier arrival along the intact segment. If c changes of d have occurred, at least c+1 distinct feet have been visited. Writing l and r for the minimum and maximum visited labels, one needs c≥2(r−l)−|d(y)| changes to visit both extrema and end at d(y). Unvisited segments contribute at most |F_d|−c−1 additional labels. Combining these two counts yields c≤|d(y)|+2(|F_d|−|J_d|) (`Geom.travel46`). Thus (2) gives

    v ≤ |X(y)|+|Y(y)|+24U+20 ≤ |h(y)|+25U+21 ≤ |h(x)|+27U+23.

There is a complementary lower bound (`Geom.variation_lower46`)

    (W+1)R ≤ (2W+1)v+2W.

For a strip a≤Z≤a+W track the remaining room a+W−Z at color zero and Z−a at color one. Let b=(2W+1)v−(W+1)R+W. At every step b is at least this room, except immediately after a step preserving X and Y, when b is at least its negative. Indeed b increases by W on a change and decreases by W+1 on a preserving step. Two preserving steps in a row would backtrack, impossible on a shortest path. Since the room stays in [0,W], b≥−W. This argument retains the true width W even when U is much larger.

It follows that every first arrival x at t satisfies (`Geom.path_speed47`)

    (W+1)t ≤ (2W+1)(|h(x)|+30U+30).                       (3)

## All late arrivals have the same sign

Take L=(2W+1)(68U+68). For t≥L, (3) gives |h(x)|≥4U+4. Two opposite signs at the same date would force a large sum H₀(t)+H₃(t). In fact that sum is at most t+7U+5 (`Geom.short_height46`). Within the preceding 2U+2 turns at least one turn r has neither transverse direction moving. Projecting the moving front onto the strip gives 2C(r)+H(r)≤2r+4U+9 (`Front.local_budget43`). Now use C(r)≥3, the growth bound H(t)≤H(r)+6(t−r) and the longitudinal height comparisons in `shape43`.

Applying (3) twice to opposite signs now gives t≤(2W+1)(67U+65), contrary to t≥L. A predecessor one step earlier differs in height by at most one. Thus the sign at L persists through K (`Geom.one_way47`).

## Stopping the remaining end

Suppose all first arrivals from L to K have h≥4U+4. Then `Front.stop_limit47` yields

    H₀(K) ≤ L+(22U+65)(W+2).

The argument replays only guards seen at K, preserving every burnt set through K. The credit bound limits their number to H₀(K)+H₃(K)+3U+2. Count the oblique rows which must each have two guards and charge an additional guard to every positive row with two early arrivals separated by a zigzag still incomplete at K. At most 11U+16 positive rows can have such a gap. On the other hand, each sufficiently late new longitudinal record requires a fresh point on a row with such a gap, since otherwise the strip construction would contain the fire. The one-sided sign ensures this row is positive. Each row supplies at most W+2 distinct points. The full row count is given by `StripCredit` and the geometric construction by `StripAdd`.

For the other sign, exchange X and Y. This preserves the width and global credit, and −h≤h₁+2W. Hence for either sign, a first arrival x at K satisfies

    |h(x)| ≤ L+(22U+65)(W+2)+2U.

If there were no such first arrival the strategy would already have contained the fire. Inserting the estimate into (3) with t=K and using (2W+1)/(W+1)≤2 yields (1) by expansion. When K<L, (1) already holds.

## Eliminating the credit hypothesis

If K≥2W+2, choose a turn T in the preceding 2W+2 turns with neither transverse direction moving. The local budget at T and H(K)≥2K−D give C(T)≤10W+D+10 (`Front.tail45`). Apply (1) to T with U=10W+D+10 and the original width W. Adding the missing K−T≤2W+2 turns gives the claimed terminal test. The shorter prefixes satisfy it directly.

## Two open neighbors away from a leading tip suffice

Use the same deep-wave hypotheses as `cap_joined`. For a fresh tip p=A(0,h), mark every unburnt, unprotected neighbor of every other fresh site, counting each marked vertex once. **At most two marked vertices suffice for containment.** The finite computation is `outlets48 old now guards p` and the theorem is `cap_outlets48`. A second test uses the next observed spread. Under universal noncontainment, at least two new sites other than B(1,h+1) must ignite then, however the next guard is chosen (`two_next48`).

Why three distinct neighbors are necessary under noncontainment follows from two features of the spiral. Each orientation needs a surviving neighbor of a fresh site on its obstructing side. The old predecessor of the tip has to be B(0,h) or B(0,h+1), since no old site has positive x. That predecessor is the first requested guard of one orientation, so that turn can guard *any* chosen vertex instead. Consequently that side needs two different open neighbors. The other side needs at least one, and the sides cannot share an open neighbor. If its x is nonpositive then the two parents connect through it in the slab, forcing equal indices. If its x is positive it has a unique possible fresh parent. None of these three neighbors is the forward neighbor B(1,h+1), whose only possible parent here is the tip. At most one of the three can be guarded on the next turn.

Lean files are `Adjoin.lean` importing `DualProof`, then `Outlets48.lean` importing `Adjoin`. All the names above are in `Bio.hexagonal_grid_firefighter_one_per_turn.Curl`. This is a sufficient test. We do not know a legal opening meeting it.

## Thin41.lean

```lean
import Trails

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {A : Finset V} {x y b : V} {d : Axis} {t j k R w : ℕ}

def Narrow41 (A : Finset V) (d : Axis) (w : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, coord d x = coord d y → gap d x y ≤ w

def Arrives41 (A : Finset V) (t : ℕ) (x : V) : Prop :=
  x ∈ ball A t ∧ ∀ j < t, x ∉ ball A j

/-- Any foot of a cell reached by the cutoff, provided that the cutoff
leaves time to walk one full row. -/
def Mark41 (A : Finset V) (d : Axis) (R : ℕ) (b : V) : Prop :=
  b ∈ rim A ∧ ∃ x ∈ ball A R, Foot A d b x

/-- Every counted lower end has a strictly higher guard on its row.
Both guards are due within w+1 turns of reaching the component. -/
theorem charge41 (o : origin ∈ A) (thin : Narrow41 A d w)
    (mark : Mark41 A d R b) :
    b ∈ due A (R+w+1) ∧
    ∃ y ∈ due A (R+w+1), coord d y = coord d b ∧ along d b < along d y := by
  obtain ⟨hb,x,hx,fx⟩ := mark
  have origin' := inner o _ hx
  have hit : ahead d b ∈ ball A (R+w) := by
    have r := (oriented_ends d b).2.2.2.2.2.1
    have e := (spacing d b).2
    have e' : along d b < along d x := fx.2.1
    have ft : Foot A d b (ahead d b) :=
      ⟨r.symm,by omega,fun z s l u => fx.2.2 _ (s.trans (r.trans fx.1)) l (by omega)⟩
    exact walk_line fx ft hx (thin _ origin' _ (entered fx) (fx.1.symm.trans r.symm))
  constructor
  · rw [due]
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hit,reverse_nbr (oriented_ends d b).2.2.2.2.1⟩,
      (mem_rim.mp hb).1⟩
  classical
  let U := A.filter fun z => Foot A d b z
  have nu : U.Nonempty := ⟨x,mem_filter.mpr ⟨origin',fx⟩⟩
  obtain ⟨z,hz,maximal⟩ := exists_max_image U (along d) nu
  obtain ⟨inA,fz⟩ := mem_filter.mp hz
  have zhit := walk_line fx fz hx (thin _ origin' _ inA (fx.1.symm.trans fz.1))
  obtain ⟨edge,rise,abv,_⟩ := (oriented_ends d z).2.2.2.2
  have below := fz.2.1
  refine ⟨ahead d z,?_,rise.trans fz.1.symm,by omega⟩
  rw [due]
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,zhit,edge⟩,?_⟩
  intro inside
  apply (not_le_of_gt abv)
  apply maximal
  refine mem_filter.mpr ⟨inside,fz.1.trans rise.symm,by omega,?_⟩
  intro v r l h
  have step := (spacing d z).2
  rcases lt_or_eq_of_le h with low|eq
  · exact fz.2.2 v (r.trans rise) l (by omega)
  exact (alone r eq).symm ▸ inside

/-- Counted lower ends pay separately from one highest guard per occupied row. -/
theorem charge_count41 (o : origin ∈ A) (thin : Narrow41 A d w)
    (U : Finset V) (used : ∀ b ∈ U, Mark41 A d R b) :
    U.card + (U.image (coord d)).card ≤ (due A (R+w+1)).card := by
  classical
  let B := due A (R+w+1)
  have sub : U ⊆ B := fun b h => (charge41 o thin (used b h)).1
  have extra : U.image (coord d) ⊆ (B \ U).image (coord d) := by
    intro r hr
    obtain ⟨x,hx,e⟩ := mem_image.mp hr
    have nz : (row U d r).Nonempty := ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    obtain ⟨z,hz,hi⟩ := exists_max_image (row U d r) (along d) nz
    obtain ⟨u,g⟩ := mem_filter.mp hz
    obtain ⟨y,hy,f,lt⟩ := (charge41 o thin (used z u)).2
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,?_⟩,f.trans g⟩
    exact fun k => (not_le_of_gt lt) (hi y (mem_filter.mpr ⟨k,f.trans g⟩))
  have size : (U.image (coord d)).card ≤ (B \ U).card := (card_le_card extra).trans card_image_le
  have sum := card_sdiff_add_card_eq_card sub
  change U.card + (U.image (coord d)).card ≤ B.card
  omega

#print axioms charge_count41
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Shared42.lean

```lean
import Thin41

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {A : Finset V} {x y b : V} {d : Axis} {t j k R w : ℕ} {F : V → ℤ}

def Late42 (A : Finset V) (d : Axis) (R : ℕ) (F : V → ℤ) (b : V) : Prop :=
  b ∈ rim A ∧ ∃ x t, Arrives41 A t x ∧ t ≤ R ∧ Foot A d b x ∧ F x < t

def Early42 (A : Finset V) (d : Axis) (R : ℕ) (F : V → ℤ) (b : V) : Prop :=
  b ∈ rim A ∧ ∃ x t, x ∈ ball A t ∧ t ≤ R ∧ Foot A d b x ∧ (t:ℤ) ≤ F x

/-- A time bound increasing by at most one along an edge. -/
def Clock42 (F : V → ℤ) : Prop :=
  ∀ {u v : V}, v ∈ nbrs u → F v ≤ F u + 1

def Across42 (F : V → ℤ) (d : Axis) : Prop :=
  ∀ {u v : V}, coord d u = coord d v → F u ≤ F v + gap d u v

theorem split_labels42 (o : origin ∈ A) (thin : Narrow41 A d w)
    (span' : Across42 F d) (a : Early42 A d R F b) (z : Late42 A d R (fun v => F v + 2*w) b) : False := by
  obtain ⟨_,x,i,hx,_,fx,low⟩ := a
  obtain ⟨_,y,j,hy,_,fy,high⟩ := z
  change F y + 2*w < j at high
  have same := fx.1.symm.trans fy.1
  have close := thin _ (inner o _ hx) _ (inner o _ hy.1) same
  have h := span' same
  exact hy.2 (i+w) (by omega) (walk_line fx fy hx close)

open scoped Classical in
noncomputable def marks42 (A : Finset V) (d : Axis) (R : ℕ) (F : V → ℤ) :=
  (rim A).filter (Late42 A d R F)

open scoped Classical in
noncomputable def base42 (A : Finset V) (d : Axis) (R : ℕ) (F : V → ℤ) :=
  (rim A).filter (Early42 A d R F)

theorem slack42 (o : origin ∈ A) (thin : Narrow41 A d w) (R : ℕ) (F : V → ℤ)
    (span' : Across42 F d) :
    (marks42 A d R (fun v => F v + 2*w)).card + 2 * ((base42 A d R F).image (coord d)).card ≤
      (due A (R+w+1)).card := by
  classical
  let U := marks42 A d R (fun v => F v + 2*w)
  let B := base42 A d R F
  have dis : Disjoint U B := disjoint_left.mpr fun _ x y =>
    split_labels42 o thin span' (mem_filter.mp y).2 (mem_filter.mp x).2
  have bill := charge_count41 (R:=R) o thin (U ∪ B) (by
    intro b hb
    rcases mem_union.mp hb with z|z
    · obtain ⟨e,x,t,hx,tr,f,_⟩ := (mem_filter.mp z).2
      exact ⟨e,x,balls A tr hx.1,f⟩
    obtain ⟨e,x,t,hx,tr,f,_⟩ := (mem_filter.mp z).2
    exact ⟨e,x,balls A tr hx,f⟩)
  rw [card_union_of_disjoint dis] at bill
  have under : (B.image (coord d)).card ≤ B.card := card_image_le
  have high := card_le_card (image_mono (coord d) (show B ⊆ U ∪ B from subset_union_right))
  change U.card + 2*(B.image (coord d)).card ≤ _
  omega

#print axioms slack42
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## DelayMarks42.lean

```lean
import Shared42

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {A : Finset V} {x y z b : V} {d : Axis} {t j k R w : ℕ} {F : V → ℤ}
  {U : Finset (Axis × V)}

noncomputable def panels42 (A : Finset V) (R : ℕ) (F : V → ℤ) : Finset (Axis × V) :=
  ({(0:Axis)} ×ˢ marks42 A 0 R F) ∪ ({(1:Axis)} ×ˢ marks42 A 1 R F)

def Track42 (A : Finset V) (R : ℕ) (F : V → ℤ) (t : ℕ) (x : V)
    (U : Finset (Axis × V)) : Prop :=
  U ⊆ panels42 A R F ∧ ∀ e ∈ U, Link A e.1 e.2 t x

theorem arrive_prev42 (a : Arrives41 A (t+1) x) :
    ∃ y, Arrives41 A t y ∧ x ∈ nbrs y := by
  obtain ⟨h,f⟩ := a
  rw [ball] at h
  obtain ⟨u,i⟩ := mem_inter.mp ((mem_union.mp h).resolve_left (f t (by omega)))
  obtain ⟨y,g,e⟩ := mem_biUnion.mp u
  refine ⟨y,⟨g,?_⟩,e⟩
  intro j jt m
  apply f (j+1) (by omega)
  rw [ball]
  exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,m,e⟩,i⟩)

theorem arrive_earlier42 (f : Clock42 F) (rt : R ≤ t) (a : Arrives41 A t x) :
    ∃ y, Arrives41 A R y ∧ F y + R ≤ F x + t := by
  induction t,rt using Nat.le_induction generalizing x with
  | base => exact ⟨x,a,le_rfl⟩
  | succ t _ ih =>
    obtain ⟨y,b,e⟩ := arrive_prev42 a
    obtain ⟨z,c,k⟩ := ih b
    have h := f (reverse_nbr e)
    exact ⟨z,c,by omega⟩

theorem two_steps42 (a : y ∈ nbrs x) (e : z ∈ nbrs y) (ne : x ≠ z) :
    (∃ d : Axis, (d=0 ∨ d=1) ∧ along d y = along d x) ∨
    (∃ d : Axis, (d=0 ∨ d=1) ∧ along d z = along d y) := by
  have f {u v : V} (a : v ∈ nbrs u)
      (h : ¬∃ d : Axis, (d=0 ∨ d=1) ∧ along d v = along d u) :
      v.1=u.1 ∧ v.2.1=u.2.1 ∧ v.2.2 ≠ u.2.2 := by
    have q : along 0 v ≠ along 0 u := fun g => h ⟨0,Or.inl rfl,g⟩
    have r : along 1 v ≠ along 1 u := fun g => h ⟨1,Or.inr rfl,g⟩
    rcases u with ⟨i,j,b⟩
    fin_cases b <;> simp [nbrs] at a <;> rcases a with rfl|rfl|rfl <;>
      simp [along] at * <;> omega
  by_contra no
  obtain ⟨g,h,r⟩ := f a (fun l => no (Or.inl l))
  obtain ⟨i,j,s⟩ := f e (fun l => no (Or.inr l))
  apply ne
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem track_step42 (h : Track42 A R F t x U) (e : y ∈ nbrs x) :
    Track42 A R F (t+1) y U := by
  refine ⟨h.1,?_⟩
  intro m u
  obtain ⟨v,j,hv,av,len⟩ := h.2 m u
  have := slope e m.1
  exact ⟨v,j,hv,av,by unfold gap at len ⊢; omega⟩

theorem track_gain42 (o : origin ∈ A) (h : Track42 A R F t x U) (e : y ∈ nbrs x)
    (new : Arrives41 A (t+1) y) (small : t+1 ≤ R)
    (lag : F y < ((t+1:ℕ):ℤ))
    (side : ∃ d : Axis, (d=0 ∨ d=1) ∧ along d y = along d x) :
    ∃ V', Track42 A R F (t+1) y V' ∧ U.card + 1 ≤ V'.card := by
  classical
  obtain ⟨d,g,eq⟩ := side
  obtain ⟨b,hb,fy⟩ := foot_exists (inner o _ new.1) d
  have late : b ∈ marks42 A d R F := mem_filter.mpr ⟨hb,hb,y,t+1,new,small,fy,lag⟩
  have good : (d,b) ∈ panels42 A R F := by
    rcases g with rfl|rfl
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,late⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,late⟩)
  have fresh : (d,b) ∉ U := by
    intro m
    obtain ⟨v,j,hv,fv,short⟩ := h.2 _ m
    change Foot A d b v at fv
    change (j:ℤ) + gap d v x ≤ t at short
    unfold gap at short
    have len : gap d v y ≤ ((t-j:ℕ):ℤ) := by unfold gap;omega
    have passed := walk_line fv fy hv len
    rw [Nat.add_sub_of_le (by omega : j ≤ t)] at passed
    exact new.2 t (by omega) passed
  refine ⟨insert (d,b) U,⟨insert_subset good h.1,?_⟩,by simp [fresh]⟩
  intro m u
  rcases mem_insert.mp u with rfl|f
  · exact ⟨y,t+1,new.1,fy,by simp [gap]⟩
  exact (track_step42 h e).2 m f

#print axioms track_gain42
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Walk42.lean

```lean
import DelayMarks42

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {A : Finset V} {x y z : V} {t R : ℕ} {F : V → ℤ}

theorem track_delay42 (o : origin ∈ A) (clock : Clock42 F) (pos : 0 ≤ F origin) (a : Arrives41 A t x) (end' : t ≤ R) :
    ∃ U, Track42 A R F t x U ∧ (t:ℤ) ≤ F x + 4*U.card + 2 := by
  have short (k : ℕ) (x : V) (bound : (k:ℤ) ≤ F x + 2) :
      ∃ U, Track42 A R F k x U ∧ (k:ℤ) ≤ F x + 4*U.card + 2 :=
    ⟨∅,⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,by simpa using bound⟩
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases lag : (t:ℤ) ≤ F x + 2
    · exact short t x lag
    cases t with
    | zero =>
      have eq := mem_singleton.mp (show x ∈ ({origin} : Finset V) from a.1)
      rw [eq] at lag
      omega
    | succ t =>
      obtain ⟨y,b,e⟩ := arrive_prev42 a
      have yx := clock (reverse_nbr e)
      cases t with
      | zero =>
        have eq := mem_singleton.mp (show y ∈ ({origin} : Finset V) from b.1)
        rw [eq] at yx
        omega
      | succ t =>
        obtain ⟨z,c,f⟩ := arrive_prev42 b
        have zy := clock (reverse_nbr f)
        have ne : z ≠ x := fun h => a.2 t (by omega) (h ▸ c.1)
        obtain ⟨U,onpath,size⟩ := ih t (by omega) c (by omega)
        rcases two_steps42 f e ne with dir|dir
        · obtain ⟨V',n,more⟩ := track_gain42 o onpath f b (by omega) (by omega) dir
          exact ⟨V',track_step42 n e,by omega⟩
        obtain ⟨V',n,more⟩ := track_gain42 o (track_step42 onpath f) e a end' (by omega) dir
        exact ⟨V',n,by omega⟩

theorem slow_bound42 (o : origin ∈ A) (clock : Clock42 F) (pos : 0 ≤ F origin) (a : Arrives41 A t x) (rt : R ≤ t) :
    (t:ℤ) ≤ F x + 4*((marks42 A 0 R F).card + (marks42 A 1 R F).card)
      + 2 + 2*(t-R:ℤ) := by
  obtain ⟨y,h,cl⟩ := arrive_earlier42 clock rt a
  obtain ⟨U,tr,le⟩ := track_delay42 o clock pos h le_rfl
  have all := card_le_card tr.1
  unfold panels42 at all
  have size := all.trans (card_union_le _ _)
  rw [card_product,card_product,card_singleton,card_singleton,one_mul,one_mul] at size
  omega

#print axioms slow_bound42
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Quick42.lean

```lean
import Shared42

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {A : Finset V} {x y : V} {d : Axis} {t j k R w : ℕ} {F : V → ℤ}

theorem predecessor42 (f : Clock42 F) (x : V) (hit : x ∈ ball A (t+1)) (fast : ((t+1:ℕ):ℤ) ≤ F x) :
    ∃ y ∈ ball A t, (t:ℤ) ≤ F y ∧ (y=x ∨ x ∈ nbrs y) := by
  rw [ball] at hit
  rcases mem_union.mp hit with a|a
  · exact ⟨x,a,by omega,Or.inl rfl⟩
  obtain ⟨y,hy,e⟩ := mem_biUnion.mp (mem_inter.mp a).1
  have v := f e
  exact ⟨y,hy,by omega,Or.inr e⟩

theorem fast_segment42 (f : Clock42 F) (o : origin ∈ A) (tr : t ≤ R)
    (hit : x ∈ ball A t) (fast : (t:ℤ) ≤ F x) (d : Axis) (z : ℤ)
    (between : coord d x ≤ z ∧ z ≤ 0 ∨ 0 ≤ z ∧ z ≤ coord d x) :
    z ∈ (base42 A d R F).image (coord d) := by
  classical
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases eq : coord d x = z
    · obtain ⟨b,hb,fx⟩ := foot_exists (inner o _ hit) d
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hb,x,t,hit,tr,fx,fast⟩,fx.1.trans eq⟩
    cases t with
    | zero =>
      rw [show x=origin from mem_singleton.mp hit,zero] at eq between
      omega
    | succ t =>
      obtain ⟨y,hy,fy,e⟩ := predecessor42 f x hit fast
      apply ih t (by omega) (by omega) hy fy
      rcases e with rfl|e
      · exact between
      have u := little d e
      omega

theorem quick_rows42 (f : Clock42 F) (o : origin ∈ A)
    (x y : V) (hx : x ∈ ball A R) (hy : y ∈ ball A R)
    (fx : (R:ℤ) ≤ F x) (fy : (R:ℤ) ≤ F y) (d : Axis) :
    coord d y + 1 - coord d x ≤ (((base42 A d R F).image (coord d)).card:ℤ) := by
  have sub : Icc (coord d x) (coord d y) ⊆ (base42 A d R F).image (coord d) := by
    intro z hz
    obtain ⟨l,r⟩ := mem_Icc.mp hz
    rcases le_total z 0 with g|g
    · exact fast_segment42 f o le_rfl hx fx d z (Or.inl ⟨l,g⟩)
    exact fast_segment42 f o le_rfl hy fy d z (Or.inr ⟨g,r⟩)
  have a := card_le_card sub
  rw [Int.card_Icc] at a
  omega

#print axioms quick_rows42
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Clock42.lean

```lean
import Quick42

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {s : Strategy} {R K : ℕ} {x y : V}

/-- All four outward heights on the two long axes of the strip. -/
noncomputable def quad42 (s : Strategy) (K : ℕ) (x : V) : ℤ :=
  max (max (height 0 x + K - H s K 0) (height 3 x + K - H s K 3))
    (max (height 1 x + K - H s K 1) (height 4 x + K - H s K 4))

theorem quad_clock42 (s : Strategy) (K : ℕ) : Clock42 (quad42 s K) := by
  intro x y e
  have a := (local_step 0 e).1
  have b := (local_step 3 e).1
  have c := (local_step 1 e).1
  have d := (local_step 4 e).1
  unfold quad42
  omega

theorem quad_seed42 (s : Strategy) (K : ℕ) : 0 ≤ quad42 s K origin := by
  have := height_rate s K 0
  unfold quad42
  rw [(origin_val 0).2]
  omega

theorem quad_across42 (s : Strategy) (K : ℕ) (d : Axis) : Across42 (quad42 s K) d := by
  intro x y eq
  have a : height 0 x ≤ height 0 y + gap d x y ∧
      height 3 x ≤ height 3 y + gap d x y ∧
      height 1 x ≤ height 1 y + gap d x y ∧
      height 4 x ≤ height 4 y + gap d x y := by
    rcases x with ⟨a,b,c⟩
    rcases y with ⟨p,q,e⟩
    fin_cases d <;> simp [gap,along,height,value,sgn,X,Y,bit,coord] at * <;> omega
  unfold quad42
  omega

theorem pace42 (s : Strategy) (d : D) (rk : R ≤ K) :
    H s K d + R ≤ H s R d + K := by
  induction K,rk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have := height_change s k d
    omega

theorem amount42 (s : Strategy) (rk : R ≤ K) :
    H s K 0 + H s K 3 + H s K 1 + H s K 4 + 4*R + 2 ≤ 4*(K:ℤ)
      + 2*(((base42 (burn s K) 0 R (quad42 s K)).image (coord 0)).card:ℤ)
      + 2*(((base42 (burn s K) 1 R (quad42 s K)).image (coord 1)).card:ℤ) := by
  have first (d : D) (mem : d=0 ∨ d=3 ∨ d=1 ∨ d=4) :
      ∃ x ∈ ball (burn s K) R, (R:ℤ) ≤ quad42 s K x ∧ H s K d + R ≤ height d x + K := by
    obtain ⟨x,hx,e⟩ := peak_witness (height d) s R
    have xz : height d x = H s R d := e
    have a := pace42 s d rk
    rw [inside_game s rk]
    refine ⟨x,hx,?_,by omega⟩
    unfold quad42
    rcases mem with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨a,ha,fa,ga⟩ := first 0 (by simp)
  obtain ⟨b,hb,fb,gb⟩ := first 3 (by simp)
  obtain ⟨c,hc,fc,gc⟩ := first 1 (by simp)
  obtain ⟨d,hd,fd,gd⟩ := first 4 (by simp)
  have o := origin_burn s K
  have f : Clock42 (quad42 s K) := quad_clock42 s K
  have i := quick_rows42 f o a b ha hb fa fb 0
  have j := quick_rows42 f o c d hc hd fc fd 1
  simp [coord,height,value,sgn,X,Y,bit] at i j ga gb gc gd
  omega

#print axioms amount42
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Band42.lean

```lean
import Walk42
import Clock42

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {A : Finset V} {x y z : V} {K R W : ℕ} {D : ℤ} {s : Strategy}

/-- Width measured by the difference of the extreme Z values. -/
def Band42 (A : Finset V) (W : ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ A, Z x ≤ Z y + W

theorem two_narrow42 (h : Band42 A W) :
    Narrow41 A 0 (2*W+1) ∧ Narrow41 A 1 (2*W+1) := by
  constructor <;> intro x hx y hy eq <;>
    have a := h x hx y hy <;> have b := h y hy x hx <;>
    simp [coord,gap,along,Z,X,Y,bit] at a b eq ⊢ <;> omega

theorem profile42 (band : Band42 (burn s K) W) (cut : K=R+(2*W+1)+1)
    {F : V → ℤ} (clock : Clock42 F) (seed : 0 ≤ F origin)
    (along₀ : Across42 F 0) (along₁ : Across42 F 1)
    (fresh : Arrives41 (burn s K) K x) :
    (K:ℤ) - F x + 8*(((base42 (burn s K) 0 R F).image (coord 0)).card:ℤ)
      + 8*(((base42 (burn s K) 1 R F).image (coord 1)).card:ℤ)
        ≤ 8*(K:ℤ) + 8*W + 8 := by
  have o := origin_burn s K
  have a := slack42 o (two_narrow42 band).1 R F along₀
  have b := slack42 o (two_narrow42 band).2 R F along₁
  rw [←cut] at a b
  have g := necessary s (le_refl K)
  let G := fun v => F v + 2*((2*W+1:ℕ):ℤ)
  have good : Clock42 G := by
    intro v u e
    have := clock e
    unfold G
    omega
  have lag := slow_bound42 o good (by unfold G;omega) fresh (show R ≤ K by omega)
  unfold G at lag
  omega

theorem reaches42 (fresh : x ∈ burn s K) (first : ∀ j < K, x ∉ burn s j) :
    Arrives41 (burn s K) K x := by
  refine ⟨by rw [inside_game s le_rfl]; exact fresh,?_⟩
  intro j hj
  rw [inside_game s hj.le]
  exact first j hj

theorem transverse42 (band : Band42 (burn s K) W) :
    H s K 2 + H s K 5 ≤ 2*(W:ℤ)+1 := by
  obtain ⟨a,ha,ea⟩ := peak_witness (height 2) s K
  obtain ⟨b,hb,eb⟩ := peak_witness (height 5) s K
  have z := band a ha b hb
  have a' : H s K 2 = height 2 a := ea.symm
  have b' : H s K 5 = height 5 b := eb.symm
  rw [a',b']
  simp [height,value,sgn,bit]
  omega

theorem inward42 (band : Band42 (burn s K) W)
    (fresh : x ∈ burn s K) (first : ∀ j < K, x ∉ burn s j) :
    (K:ℤ) - quad42 s K x ≤ 4*(2*(K:ℤ) - high s K) + 48*W + 36 := by
  have f := reaches42 fresh first
  have sides := transverse42 band
  by_cases small : K < 2*W+2
  · have start := quad_seed42 s K
    obtain ⟨y,g,h⟩ := arrive_earlier42 (quad_clock42 s K) (Nat.zero_le K) f
    have eq : y = origin := mem_singleton.mp g.1
    rw [eq] at h
    have a := height_rate s K 0
    have b := height_rate s K 1
    have c := height_rate s K 3
    have d := height_rate s K 4
    unfold high
    rw [six]
    omega
  let R := K-(2*W+2)
  have cut : K=R+(2*W+1)+1 := by unfold R;omega
  have total := profile42 band cut (quad_clock42 s K) (quad_seed42 s K)
    (quad_across42 s K 0) (quad_across42 s K 1) f
  have amount := amount42 s (show R ≤ K by omega)
  unfold high
  rw [six]
  omega

#print axioms inward42
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Clock44.lean

```lean
import Band42

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {s : Strategy} {R K : ℕ} {x y : V}

/-- All four outward heights on the two long axes of the strip. -/
noncomputable def quad44 (s : Strategy) (p q : ℕ) (x : V) : ℤ :=
  max (max (height 0 x + p - H s p 0) (height 3 x + q - H s q 3))
    (max (height 1 x + q - H s q 1) (height 4 x + p - H s p 4))

theorem quad_clock44 (s : Strategy) (p q : ℕ) : Clock42 (quad44 s p q) := by
  intro x y e
  have a := (local_step 0 e).1
  have b := (local_step 3 e).1
  have c := (local_step 1 e).1
  have d := (local_step 4 e).1
  unfold quad44
  omega

theorem quad_seed44 (s : Strategy) (p q : ℕ) : 0 ≤ quad44 s p q origin := by
  have := height_rate s p 0
  unfold quad44
  rw [(origin_val 0).2]
  omega

theorem quad_across44 (s : Strategy) (p q : ℕ) (d : Axis) : Across42 (quad44 s p q) d := by
  intro x y eq
  have a : height 0 x ≤ height 0 y + gap d x y ∧
      height 3 x ≤ height 3 y + gap d x y ∧
      height 1 x ≤ height 1 y + gap d x y ∧
      height 4 x ≤ height 4 y + gap d x y := by
    rcases x with ⟨a,b,c⟩
    rcases y with ⟨p,q,e⟩
    fin_cases d <;> simp [gap,along,height,value,sgn,X,Y,bit,coord] at * <;> omega
  unfold quad44
  omega

variable {A : Finset V} {F : V → ℤ} {p q W : ℕ}

theorem step_rows44 (f : Clock42 F) (o : origin ∈ A)
    (x y : V) (hx : x ∈ ball A p) (hy : y ∈ ball A q)
    (px : p ≤ R) (qy : q ≤ R)
    (fx : (p:ℤ) ≤ F x) (fy : (q:ℤ) ≤ F y) (d : Axis) :
    coord d y + 1 - coord d x ≤ (((base42 A d R F).image (coord d)).card:ℤ) := by
  have sub : Icc (coord d x) (coord d y) ⊆ (base42 A d R F).image (coord d) := by
    intro z hz
    obtain ⟨l,r⟩ := mem_Icc.mp hz
    rcases le_total z 0 with g|g
    · exact fast_segment42 f o px hx fx d z (Or.inl ⟨l,g⟩)
    exact fast_segment42 f o qy hy fy d z (Or.inr ⟨g,r⟩)
  have a := card_le_card sub
  rw [Int.card_Icc] at a
  omega

theorem allowance44 (s : Strategy) (pr : p ≤ R) (qr : q ≤ R) (rk : R ≤ K) :
    H s p 0 + H s q 3 + H s q 1 + H s p 4 + 2 ≤
      2*(((base42 (burn s K) 0 R (quad44 s p q)).image (coord 0)).card:ℤ)
      + 2*(((base42 (burn s K) 1 R (quad44 s p q)).image (coord 1)).card:ℤ) := by
  obtain ⟨a,ha,ea⟩ := peak_witness (height 0) s p
  obtain ⟨b,hb,eb⟩ := peak_witness (height 3) s q
  obtain ⟨c,hc,ec⟩ := peak_witness (height 1) s q
  obtain ⟨d,hd,ed⟩ := peak_witness (height 4) s p
  change height 0 a = H s p 0 at ea
  change height 3 b = H s q 3 at eb
  change height 1 c = H s q 1 at ec
  change height 4 d = H s p 4 at ed
  have o := origin_burn s K
  have f : Clock42 (quad44 s p q) := quad_clock44 s p q
  rw [←inside_game s (pr.trans rk)] at ha hd
  rw [←inside_game s (qr.trans rk)] at hb hc
  have i := step_rows44 f o a b ha hb pr qr
    (by unfold quad44;omega) (by unfold quad44;omega) 0
  have j := step_rows44 f o c d hc hd qr pr
    (by unfold quad44;omega) (by unfold quad44;omega) 1
  simp [coord,height,value,sgn,X,Y,bit] at i j ea eb ec ed
  omega

/-- Independent clocks for the two ends. The budget counts extremes
reached at their separate dates p and q. -/
theorem lag44 (band : Band42 (burn s K) W) (cut : K=R+(2*W+1)+1)
    (pr : p ≤ R) (qr : q ≤ R) (fresh : Arrives41 (burn s K) K x) :
    (K:ℤ) - quad44 s p q x + 4*(H s p 0 + H s q 3 + H s q 1 + H s p 4) ≤
      8*(K:ℤ) + 8*W := by
  have f := profile42 band cut (quad_clock44 s p q) (quad_seed44 s p q)
    (quad_across44 s p q 0) (quad_across44 s p q 1) fresh
  have g := allowance44 s pr qr (show R ≤ K by omega)
  omega

#print axioms lag44
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Credit43.lean

```lean
import GrowthProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k W : ℕ} {D' : ℤ}

/-- Uniform bound on the range of Z=X+Y+bit. -/
def fixed43 (s : Strategy) (W : ℕ) : Prop :=
  ∀ t, M s t 2 + M s t 5 ≤ (W:ℤ)

/-- A sequence of arbitrarily late dates with height at least twice
elapsed time, less a bounded deficit. -/
def often43 (s : Strategy) (D' : ℤ) : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧ 2*(t:ℤ) ≤ high s t + D'

/-- A nondecreasing integer sequence bounded on arbitrarily late dates
is eventually constant. -/
theorem flat43 (f : ℕ → ℤ) (b : ℤ) (k : ℕ)
    (up : ∀ n, k ≤ n → f n ≤ f (n+1))
    (top : ∀ n, ∃ t, n ≤ t ∧ f t ≤ b) :
    ∃ u, k ≤ u ∧ ∀ n, u ≤ n → f n = f (n+1) := by
  classical
  have mono (i j : ℕ) (ki : k ≤ i) (ij : i ≤ j) : f i ≤ f j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j g ih => exact ih.trans (up j (ki.trans g))
  have cap (i : ℕ) (ki : k ≤ i) : f i ≤ b := by
    obtain ⟨t,it,m⟩ := top i
    exact (mono i t ki it).trans m
  have ex : ∃ d : ℕ, ∃ u : ℕ, k ≤ u ∧ f u + d = b :=
    ⟨(b - f k).toNat,k,le_rfl,by have := cap k le_rfl;omega⟩
  obtain ⟨u,h,g⟩ := Nat.find_spec ex
  refine ⟨u,h,?_⟩
  intro n l
  have p := mono u n h l
  have q := up n (h.trans l)
  have r := cap (n+1) (by omega)
  have e : Nat.find ex ≤ (b-f (n+1)).toNat :=
    Nat.find_min' ex ⟨n+1,by omega,by omega⟩
  omega

theorem width_height43 (width : fixed43 s W) (n : ℕ) :
    H s n 2 + H s n 5 ≤ 2*(W:ℤ)+1 := by
  have a := upper s n 2
  have b := upper s n 5
  have c := width n
  simp at a b
  omega

theorem locked43 (width : fixed43 s W) :
    ∃ k, ∀ n, k ≤ n → ¬active s n 2 ∧ ¬active s n 5 := by
  have h (d : D) (e : d=2 ∨ d=5) : ∃ k, ∀ n, k ≤ n → ¬active s n d := by
    obtain ⟨k,_,fixed⟩ := flat43 (fun t => H s t d) (2*(W:ℤ)+1) 0
      (fun n _ => peak_mono _ _ (Nat.le_succ n)) (by
        intro n
        have h := width_height43 width n
        have x := h_lo s n 2
        have y := h_lo s n 5
        exact ⟨n,le_rfl,by rcases e with rfl|rfl <;> omega⟩)
    exact ⟨k,fun n g => not_lt_of_ge (fixed n g).ge⟩
  obtain ⟨i,x⟩ := h 2 (Or.inl rfl)
  obtain ⟨j,y⟩ := h 5 (Or.inr rfl)
  exact ⟨max i j,fun n g => ⟨x n (by omega),y n (by omega)⟩⟩

theorem local_budget43 (width : M s (n+1) 2 + M s (n+1) 5 ≤ (W:ℤ)) (a : ¬active s n 2) (b : ¬active s n 5) :
    2 * credit s n univ + high s n ≤ 2*(n:ℤ) + 4*W + 9 := by
  have cap₁ := proj_card s n (show sides 0 4 5 by unfold sides;decide)
  have cap₂ := proj_card s n (show sides 3 1 2 by unfold sides;decide)
  rw [show opp 5=2 by decide] at cap₁
  rw [show opp 2=5 by decide] at cap₂
  have sub : front s n univ ⊆ front s n {0,4} ∪ front s n {3,1} := by
    intro x hx
    obtain ⟨m,i,_,f⟩ := mem_filter.mp hx
    have live := active_iff.mpr ⟨x,m,f⟩
    have e : i=2 ∨ i=5 ∨ i ∈ ({0,4}:Finset D) ∨ i ∈ ({3,1}:Finset D) := by
      fin_cases i <;> decide
    rcases e with rfl|rfl|g|g
    · exact (a live).elim
    · exact (b live).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨m,i,g,f⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,i,g,f⟩)
  have both := (card_le_card sub).trans (card_union_le _ _)
  have seen := seen_le s n
  have mass := total_bound s n
  unfold credit
  omega

theorem budget43 (width : fixed43 s W) (a : ¬active s n 2) (b : ¬active s n 5) :
    2 * credit s n univ + high s n ≤ 2*(n:ℤ) + 4*W + 9 :=
  local_budget43 (width (n+1)) a b

/-- High growth on a subsequence bounds the global credit. -/
theorem settle43 (width : fixed43 s W) (often : often43 s D') :
    ∃ u, ∀ n, u ≤ n → ¬active s n 2 ∧ ¬active s n 5 ∧
      credit s n univ = credit s (n+1) univ := by
  obtain ⟨k,stop⟩ := locked43 width
  obtain ⟨u,h,e⟩ := flat43 (fun n => credit s n univ) (4*(W:ℤ)+9+D') k
    (fun n _ => credit_mono s _ (Nat.le_succ n)) (by
      intro n
      obtain ⟨t,lt,growth⟩ := often (max n k)
      obtain ⟨a,b⟩ := stop t (by omega)
      have bound := budget43 width a b
      have positive : 3 ≤ credit s t univ := by
        have := global_bound s t
        unfold credit
        omega
      exact ⟨t,by omega,by omega⟩)
  exact ⟨u,fun n un => ⟨(stop _ (h.trans un)).1,(stop _ (h.trans un)).2,e n un⟩⟩

#print axioms settle43
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Transfer43.lean

```lean
import Credit43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n W : ℕ} {D' : ℤ} {i j : D} {x : V}

/-- Equality in the global front credit forces the next front to be
entirely visible in the old set of moving directions. -/
theorem inherit43 (flat : credit s n univ = credit s (n+1) univ) :
    front s (n+1) (moves s n) = front s (n+1) univ := by
  classical
  let U := moves s n
  have previous : front s n U = front s n univ :=
    restricted (subset_univ _) (fun _ h a => mem_filter.mpr ⟨h,a⟩)
  have sub : front s (n+1) U ⊆ front s (n+1) univ := by
    intro x hx
    obtain ⟨h,i,_,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,i,mem_univ _,e⟩
  have outside : mass s (n+1) (univ \ U) = mass s n (univ \ U) := by
    apply sum_congr rfl
    intro i hi
    exact stationary fun a => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
  have before : mass s n (univ \ U) + mass s n U = mass s n univ := sum_sdiff (subset_univ _)
  have after : mass s (n+1) (univ \ U) + mass s (n+1) U = mass s (n+1) univ :=
    sum_sdiff (subset_univ _)
  have mono : credit s n U ≤ credit s (n+1) U := credit_mono s _ (Nat.le_succ n)
  unfold credit at mono flat
  rw [previous] at mono
  change front s (n+1) U = front s (n+1) univ
  exact eq_of_subset_of_card_le sub (by omega)

theorem shape43 (s : Strategy) (n : ℕ) :
    H s n 4 ≤ H s n 0 + 2*M s n 2 ∧ H s n 0 ≤ H s n 4 + 2*M s n 5 ∧
    H s n 1 ≤ H s n 3 + 2*M s n 5 ∧ H s n 3 ≤ H s n 1 + 2*M s n 2 := by
  have bound (i j k : D) (eq : ∀ v, height i v = height j v + 2*value k v) :
      H s n i ≤ H s n j + 2*M s n k := by
    apply peak_le
    intro v h
    have a : height j v ≤ H s n j := peak_lb _ h
    have b : value k v ≤ M s n k := peak_lb _ h
    rw [eq]
    omega
  exact ⟨bound 4 0 2 (by intro v; simp [height,value,sgn,Z]; omega),
    bound 0 4 5 (by intro v; simp [height,value,sgn,Z]; omega),
    bound 1 3 5 (by intro v; simp [height,value,sgn,Z]; omega),
    bound 3 1 2 (by intro v; simp [height,value,sgn,Z]; omega)⟩

theorem far43 (width : fixed43 s W) (often : often43 s D') :
    ∃ k, ∀ n, k ≤ n → 4*(W:ℤ) < H s n 0 + H s n 3 := by
  obtain ⟨k,late,date⟩ := often (8*(W:ℤ)+max D' 0+2).toNat
  have a := width_height43 width k
  have b := width k
  obtain ⟨g,_,f,_⟩ := shape43 s k
  unfold high at date
  rw [six] at date
  refine ⟨k,?_⟩
  intro n kn
  have l : H s k 0 ≤ H s n 0 := peak_mono _ _ kn
  have r : H s k 3 ≤ H s n 3 := peak_mono _ _ kn
  omega

def end43 (i : D) : Prop := i=0 ∨ i=4

theorem side_cases43 (i : D) (a : i ≠ 2) (b : i ≠ 5) (e : ¬end43 i) :
    i=1 ∨ i=3 := by
  revert a b e
  fin_cases i <;> unfold end43 <;> decide

/-- A single new site cannot realize directions belonging to opposite
ends when the longitudinal span is large enough. -/
theorem no_share43 (width : M s (n+1) 2 + M s (n+1) 5 ≤ (W:ℤ)) (long : 4*(W:ℤ) < H s n 0 + H s n 3)
    (hit : x ∈ burn s (n+1)) (a : past (burn s n) i x) (b : past (burn s n) j x)
    (lo : end43 i) (hi : j=1 ∨ j=3) : False := by
  have exceed (d : D) (h : past (burn s n) d x) : H s n d < height d x := by
    obtain ⟨u,g,e⟩ := peak_witness (height d) s n
    exact lt_of_eq_of_lt e.symm (h u g)
  have u := exceed _ a
  have v := exceed _ b
  have m : value 2 x ≤ M s (n+1) 2 := peak_lb _ hit
  have q : value 5 x ≤ M s (n+1) 5 := peak_lb _ hit
  have p : M s n 2 ≤ M s (n+1) 2 := peak_mono _ _ (Nat.le_succ _)
  have r : M s n 5 ≤ M s (n+1) 5 := peak_mono _ _ (Nat.le_succ _)
  obtain ⟨_,g,_,f⟩ := shape43 s n
  have l := nonneg s (n+1) 2
  have z := nonneg s (n+1) 5
  rcases lo with rfl|rfl <;> rcases hi with rfl|rfl <;>
    simp [height,value,sgn,Z] at u v m q <;> omega

def continues43 (s : Strategy) (n : ℕ) : Prop :=
  ∀ i, active s (n+1) i → ∃ j, active s n j ∧ active s (n+1) j ∧ (end43 i ↔ end43 j)

theorem local_resumes43 (width : M s (n+2) 2 + M s (n+2) 5 ≤ (W:ℤ))
    (long : 4*(W:ℤ) < H s (n+1) 0 + H s (n+1) 3)
    (flat : credit s n univ = credit s (n+1) univ)
    (a : ¬active s (n+1) 2) (b : ¬active s (n+1) 5) : continues43 s n := by
  intro i live
  obtain ⟨v,hv,g⟩ := active_iff.mp live
  have m : v ∈ front s (n+1) (moves s n) := by
    rw [inherit43 flat]
    exact mem_filter.mpr ⟨hv,i,mem_univ _,g⟩
  obtain ⟨_,j,mj,f⟩ := mem_filter.mp m
  have aj := active_iff.mpr ⟨v,hv,f⟩
  refine ⟨j,(mem_filter.mp mj).2,aj,?_⟩
  have side (d : D) (h : active s (n+1) d) : ¬end43 d → d=1 ∨ d=3 :=
    side_cases43 d (fun e => a (e ▸ h)) (fun e => b (e ▸ h))
  constructor
  · exact fun e => of_not_not fun bad => no_share43 width long hv g f e (side j aj bad)
  exact fun e => of_not_not fun bad => no_share43 width long hv f g e (side i live bad)

theorem resumes43 (width : fixed43 s W)
    (long : 4*(W:ℤ) < H s (n+1) 0 + H s (n+1) 3)
    (flat : credit s n univ = credit s (n+1) univ)
    (a : ¬active s (n+1) 2) (b : ¬active s (n+1) 5) : continues43 s n :=
  local_resumes43 (width (n+2)) long flat a b

#print axioms inherit43
#print axioms resumes43
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gap44.lean

```lean
import Clock44
import Transfer43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Geom
variable {s : Strategy} {i R t K W : ℕ} {a : D} {x : V}

theorem earlier_width44 (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (tk : t ≤ K) :
    M s t 2 + M s t 5 ≤ (W:ℤ) :=
  (add_le_add (peak_mono _ _ tk) (peak_mono _ _ tk)).trans width

theorem earlier_band44 (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (tk : t ≤ K) :
    Band42 (burn s t) W := by
  intro x hx y hy
  have a : Z x ≤ M s K 2 := peak_lb (value 2) (burn_mono s tk hx)
  have b : -Z y ≤ M s K 5 := peak_lb (value 5) (burn_mono s tk hy)
  omega

theorem bottom44 (prior : ∀ r < K, 2 ≤ (moves s r).card) (tk : t ≤ K) :
    2*(t:ℤ) ≤ high s t := by
  have h := over_span (s:=s) (Nat.zero_le t) 2 (fun r _ u => prior r (u.trans_le tk))
  have c : 0 ≤ high s 0 := sum_nonneg (fun d _ => h_lo s 0 d)
  omega

theorem room44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (prior : ∀ r < K, 2 ≤ (moves s r).card) (tk : t ≤ K) :
    2*(t:ℤ) ≤ H s t 0 + H s t 3 + H s t 1 + H s t 4 + 2*W + 1 ∧
    (t:ℤ) ≤ H s t 0 + H s t 3 + 2*W ∧
    (t:ℤ) ≤ H s t 1 + H s t 4 + 2*W := by
  have h := bottom44 prior tk
  unfold high at h
  rw [six] at h
  have c := transverse42 (earlier_band44 width tk)
  have b := earlier_width44 width tk
  obtain ⟨l,g,f,u⟩ := shape43 s t
  omega

theorem touch44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (prior : ∀ r < K, 2 ≤ (moves s r).card) (rk : R ≤ K) (v : x ∈ burn s K) :
    ((H s R 0 < height 0 x ∨ H s R 4 < height 4 x) →
      height 1 x + R - H s R 1 ≤ 4*W ∧ height 3 x + R - H s R 3 ≤ 4*W) ∧
    ((H s R 1 < height 1 x ∨ H s R 3 < height 3 x) →
      height 0 x + R - H s R 0 ≤ 4*W ∧ height 4 x + R - H s R 4 ≤ 4*W) := by
  obtain ⟨_,l,r⟩ := room44 width prior rk
  have a : Z x ≤ M s K 2 := peak_lb (value 2) v
  have b : -Z x ≤ M s K 5 := peak_lb (value 5) v
  have x₂ : M s R 2 ≤ M s K 2 := peak_mono _ _ rk
  have x₅ : M s R 5 ≤ M s K 5 := peak_mono _ _ rk
  obtain ⟨j,g,f,u⟩ := shape43 s R
  simp [height,value,sgn,Z] at a b ⊢
  omega

theorem breach44 (act : active s t a) :
    ∃ x, Arrives41 (burn s (t+1)) (t+1) x ∧ H s t a < height a x := by
  obtain ⟨x,h,p⟩ := active_iff.mp act
  have first (j : ℕ) (e : j < t+1) (old : x ∈ burn s j) : False :=
    (lt_irrefl _) (p x (burn_mono s (by omega : j ≤ t) old))
  obtain ⟨y,g,eq⟩ := peak_witness (height a) s t
  exact ⟨x,reaches42 h first,lt_of_eq_of_lt eq.symm (p _ g)⟩

theorem stationary44 (it : i ≤ t)
    (quiet : ∀ r, i ≤ r → r < t → ¬active s r a) :
    H s i a = H s t a := by
  induction t,it using Nat.le_induction with
  | base => rfl
  | succ t it ih =>
    have low : H s t a ≤ H s (t+1) a := peak_mono _ _ (Nat.le_succ _)
    exact (ih (fun r l u => quiet r l (by omega))).trans
      (le_antisymm low (not_lt.mp (quiet _ it (by omega))))

#print axioms touch44
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Swap41.lean

```lean
import SplitProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

def reflect41 (v : V) : V := (v.2.1,v.1,v.2.2)

def reflected41 (s : Strategy) : Strategy :=
  fun t b p => reflect41 (s t (b.image reflect41) (p.image reflect41))

theorem refl_image41 (A : Finset V) :
    (A.image reflect41).image reflect41 = A := by
  rw [image_image]
  have eq : reflect41 ∘ reflect41 = id := rfl
  rw [eq,image_id]

theorem refl_mem41 (v : V) (A : Finset V) :
    reflect41 v ∈ A.image reflect41 ↔ v ∈ A := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨x,m,e⟩ := mem_image.mp h
  have eq : x=v := congrArg reflect41 e
  exact eq ▸ m

theorem refl_nbr41 (u v : V) :
    reflect41 v ∈ nbrs (reflect41 u) ↔ v ∈ nbrs u := by
  rcases u with ⟨i,j,e⟩
  rcases v with ⟨x,y,f⟩
  fin_cases e <;> simp [nbrs,reflect41,and_left_comm,or_comm]

theorem refl_play41 (s : Strategy) (t : ℕ) :
    burn (reflected41 s) t = (burn s t).image reflect41 ∧
    walls (reflected41 s) t = (walls s t).image reflect41 := by
  induction t with
  | zero => simp [burn,walls,play,reflect41]
  | succ t ih =>
    have w : walls (reflected41 s) (t+1) = (walls s (t+1)).image reflect41 := by
      rw [wall_step,wall_step,ih.1,ih.2]
      simp only [reflected41,refl_image41,refl_mem41]
      split <;> simp
    refine ⟨?_,w⟩
    rw [burn_step,burn_step,w,ih.1]
    ext v
    let x := reflect41 v
    change reflect41 x ∈ _ ↔ reflect41 x ∈ _
    rw [refl_mem41,mem_union,mem_union,mem_sdiff,mem_sdiff,refl_mem41,refl_mem41]
    simp only [mem_biUnion,mem_image]
    constructor
    · rintro (h|⟨⟨y,⟨u,m,rfl⟩,e⟩,out⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨u,m,(refl_nbr41 u x).mp e⟩,out⟩
    · rintro (h|⟨⟨u,m,e⟩,out⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨reflect41 u,⟨u,m,rfl⟩,(refl_nbr41 u x).mpr e⟩,out⟩

theorem refl_peak41 (s : Strategy) (t : ℕ) (f g : V → ℤ)
    (rel : ∀ v, f (reflect41 v) = g v) :
    peak f (reflected41 s) t = peak g s t := by
  apply le_antisymm
  · apply peak_le
    intro v m
    rw [(refl_play41 s t).1] at m
    obtain ⟨u,p,rfl⟩ := mem_image.mp m
    rw [rel]
    exact peak_lb _ p
  · apply peak_le
    intro v m
    rw [← rel]
    apply peak_lb
    rw [(refl_play41 s t).1]
    exact mem_image_of_mem _ m

theorem swap41 (s : Strategy) : ∃ q : Strategy, (∀ t, H q t 0 = H s t 1) ∧
    (∀ t, M q t 2 = M s t 2) ∧ (∀ t, M q t 5 = M s t 5) := by
  refine ⟨reflected41 s,fun t => refl_peak41 s t _ _ (fun _ => rfl),
    fun t => refl_peak41 s t _ _ ?_,fun t => refl_peak41 s t _ _ ?_⟩
  · intro v
    change Z (reflect41 v) = Z v
    simp [Z,X,Y,bit,reflect41,add_comm]
  · intro v
    change -Z (reflect41 v) = -Z v
    simp [Z,X,Y,bit,reflect41,add_comm]


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Fresh44.lean

```lean
import Gap44
import Swap41

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Geom
variable {s : Strategy} {W K i t : ℕ} {x : V}

/-- After a long silent period at the negative end, every fresh
site lies strictly beyond the central band. -/
theorem positive44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (prior : ∀ r < K, 2 ≤ (moves s r).card)
    (quiet : ∀ r, i ≤ r → r < K → ¬active s r 1 ∧ ¬active s r 3)
    (late : i + 42*W + 30 ≤ t) (tk : t ≤ K)
    (fresh : x ∈ burn s t) (first : ∀ j < t, x ∉ burn s j) :
    2*(W:ℤ)+2 ≤ height 0 x := by
  let R := t-(2*W+2)
  have rt : R ≤ t := by unfold R;omega
  have ir : i ≤ R := by unfold R;omega
  have cut : t=R+(2*W+1)+1 := by unfold R;omega
  have band := earlier_band44 width tk
  have f := reaches42 fresh first
  have price := lag44 band cut (le_refl R) ir f
  have a := stationary44 (ir.trans rt) (a:=(1:D))
    (fun r l h => (quiet r l (h.trans_le tk)).1)
  have b := stationary44 (ir.trans rt) (a:=(3:D))
    (fun r l h => (quiet r l (h.trans_le tk)).2)
  have total := (room44 width prior tk).1
  have g := pace42 s 0 rt
  have h := pace42 s 4 rt
  have lag : (t:ℤ) ≤ quad44 s R i x + 32*W + 20 := by omega
  have u : height 1 x ≤ H s t 1 := peak_lb _ fresh
  have v : height 3 x ≤ H s t 3 := peak_lb _ fresh
  have angle : height 4 x ≤ height 0 x + 2*M s t 2 := by
    have m : Z x ≤ M s t 2 := peak_lb (value 2) fresh
    simp [height,value,sgn,Z] at m ⊢
    omega
  have lo : (t:ℤ) ≤ H s t 0 + i + 2*W := by
    have side := (room44 width prior tk).2.1
    have bound := height_rate s i 3
    omega
  have relation := (shape43 s t).2.1
  have w := earlier_width44 width tk
  unfold quad44 at lag
  omega

theorem reflect_high44 (s : Strategy) (t : ℕ) : high (reflected41 s) t = high s t := by
  have a : H (reflected41 s) t 0 = H s t 1 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have b : H (reflected41 s) t 1 = H s t 0 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have c : H (reflected41 s) t 2 = H s t 2 := refl_peak41 _ _ _ _
    (by intro v;simp [height,value,sgn,Z,X,Y,bit,reflect41,add_comm])
  have d : H (reflected41 s) t 3 = H s t 4 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have e : H (reflected41 s) t 4 = H s t 3 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have f : H (reflected41 s) t 5 = H s t 5 := refl_peak41 _ _ _ _
    (by intro v;simp [height,value,sgn,Z,X,Y,bit,reflect41,add_comm])
  unfold high
  rw [six,six]
  omega

theorem reflect_stop44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (prior : ∀ r < K, 2 ≤ (moves s r).card)
    (quiet : ∀ r, i ≤ r → r < K → ¬active s r 0 ∧ ¬active s r 4) :
    M (reflected41 s) K 2 + M (reflected41 s) K 5 ≤ (W:ℤ) ∧
    (∀ r < K, 2 ≤ (moves (reflected41 s) r).card) ∧
    ∀ r, i ≤ r → r < K → ¬active (reflected41 s) r 1 ∧ ¬active (reflected41 s) r 3 := by
  have a : M (reflected41 s) K 2 = M s K 2 := refl_peak41 _ _ _ _
    (by intro v;simp [value,Z,X,Y,bit,reflect41,add_comm])
  have b : M (reflected41 s) K 5 = M s K 5 := refl_peak41 _ _ _ _
    (by intro v;simp [value,Z,X,Y,bit,reflect41,add_comm])
  refine ⟨by rw [a,b];exact width,?_,?_⟩
  · intro r h
    have st := high_step (reflected41 s) r
    rw [reflect_high44,reflect_high44] at st
    have p := prior r h
    have g := high_step s r
    omega
  intro r l h
  have eq (t : ℕ) : H (reflected41 s) t 1 = H s t 0 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have eq' (t : ℕ) : H (reflected41 s) t 3 = H s t 4 := refl_peak41 _ _ _ _ (fun _ => rfl)
  unfold active
  rw [eq,eq,eq',eq']
  exact quiet _ l h

#print axioms positive44
#print axioms reflect_stop44
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Capital45.lean

```lean
import Fresh44

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Geom Deadlines
variable {s : Strategy} {K W t p q R : ℕ} {x : V}

theorem paid45 (s : Strategy) (t : ℕ) : due (burn s t) t ⊆ seen s t := by
  cases t with
  | zero => exact empty_subset _
  | succ n =>
    rw [due,inside_game s (Nat.le_succ n)]
    intro y m
    obtain ⟨old,f⟩ := mem_sdiff.mp m
    obtain ⟨v,hv,e⟩ := mem_biUnion.mp old
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨v,burn_mono s (Nat.le_succ n) hv,e⟩,
      walls_mono s (Nat.le_succ _) ((spread hv e).resolve_left f)⟩

theorem mass_upper45 (s : Strategy) (t : ℕ) :
    2 * mass s t univ ≤ high s t + 3 := by
  have a : ∀ d : D, 2*M s t d ≤ H s t d + bonus d := by
    intro d
    have g : 2*M s t d - bonus d ≤ H s t d := short_step s t d
    omega
  have u := sum_le_sum (s:=(univ:Finset D)) (fun i _ => a i)
  rw [←mul_sum,sum_add_distrib] at u
  have e : ∑ i : D, bonus i = 3 := by decide
  rw [e] at u
  exact u

/-- An upper bound on global credit controls the number of guards
already due, even on dates where the total height may be small. -/
theorem due45 (cap : credit s K univ ≤ (W:ℤ)) (tk : t ≤ K) :
    2*((due (burn s t) t).card:ℤ) ≤ high s t + 2*W + 3 := by
  have z := card_le_card (paid45 s t)
  have c : credit s t univ ≤ (W:ℤ) := (credit_mono s univ tk).trans cap
  have m := mass_upper45 s t
  unfold credit at c
  omega

theorem profile45 (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (cap : credit s K univ ≤ (W:ℤ))
    (tk : t ≤ K) (cut : t=R+(2*W+1)+1)
    {F : V → ℤ} (clock : Clock42 F) (seed : 0 ≤ F origin)
    (along₀ : Across42 F 0) (along₁ : Across42 F 1)
    (fresh : Arrives41 (burn s t) t x) :
    (t:ℤ) - F x + 8*(((base42 (burn s t) 0 R F).image (coord 0)).card:ℤ)
      + 8*(((base42 (burn s t) 1 R F).image (coord 1)).card:ℤ)
        ≤ 4*high s t + 16*W + 20 := by
  have band := earlier_band44 width tk
  have o := origin_burn s t
  have a := slack42 o (two_narrow42 band).1 R F along₀
  have b := slack42 o (two_narrow42 band).2 R F along₁
  rw [←cut] at a b
  have g := due45 cap tk
  let G := fun v => F v + 2*((2*W+1:ℕ):ℤ)
  have good : Clock42 G := by
    intro v u e
    have := clock e
    unfold G
    omega
  have lag := slow_bound42 o good (by unfold G;omega) fresh (show R ≤ t by omega)
  unfold G at lag
  omega

theorem lag45 (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (cap : credit s K univ ≤ (W:ℤ))
    (tk : t ≤ K) (cut : t=R+(2*W+1)+1)
    (pr : p ≤ R) (qr : q ≤ R) (fresh : Arrives41 (burn s t) t x) :
    (t:ℤ) - quad44 s p q x + 4*(H s p 0 + H s q 3 + H s q 1 + H s p 4) ≤
      4*high s t + 16*W + 12 := by
  have f := profile45 width cap tk cut (quad_clock44 s p q) (quad_seed44 s p q)
    (quad_across44 s p q 0) (quad_across44 s p q 1) fresh
  have g := allowance44 s pr qr (show R ≤ t by omega)
  omega

#print axioms due45
#print axioms lag45
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Mirror45.lean

```lean
import Capital45

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

theorem refl_dir45 (d : D) : ∃ e : D, ∀ v, height d (reflect41 v) = height e v := by
  fin_cases d
  · exact ⟨1,fun _ => rfl⟩
  · exact ⟨0,fun _ => rfl⟩
  · exact ⟨2,by intro v;simp [height,value,sgn,Z,X,Y,bit,reflect41,add_comm]⟩
  · exact ⟨4,fun _ => rfl⟩
  · exact ⟨3,fun _ => rfl⟩
  exact ⟨5,by intro v;simp [height,value,sgn,Z,X,Y,bit,reflect41,add_comm]⟩

theorem refl_front45 (s : Strategy) (t : ℕ) :
    (front (reflected41 s) t univ).card = (front s t univ).card := by
  have eq : front (reflected41 s) t univ = (front s t univ).image reflect41 := by
    apply Subset.antisymm
    · intro x h
      obtain ⟨g,d,_,p⟩ := mem_filter.mp h
      rw [(refl_play41 s (t+1)).1] at g
      obtain ⟨v,m,rfl⟩ := mem_image.mp g
      obtain ⟨e,r⟩ := refl_dir45 d
      apply mem_image_of_mem
      refine mem_filter.mpr ⟨m,e,mem_univ _,?_⟩
      intro z u
      rw [←r,←r]
      exact p _ (by rw [(refl_play41 s t).1];exact mem_image_of_mem _ u)
    intro x h
    obtain ⟨v,g,rfl⟩ := mem_image.mp h
    obtain ⟨m,d,_,p⟩ := mem_filter.mp g
    obtain ⟨e,r⟩ := refl_dir45 d
    refine mem_filter.mpr ⟨by rw [(refl_play41 s (t+1)).1];exact mem_image_of_mem _ m,
      e,mem_univ _,?_⟩
    intro z u
    rw [(refl_play41 s t).1] at u
    obtain ⟨y,q,rfl⟩ := mem_image.mp u
    rw [←r,←r]
    exact p y q
  rw [eq]
  exact card_image_of_injective _ (fun _ _ e => congrArg reflect41 e)

theorem refl_seen45 (s : Strategy) (t : ℕ) :
    (seen (reflected41 s) t).card = (seen s t).card := by
  have eq : seen (reflected41 s) t = (seen s t).image reflect41 := by
    unfold seen
    rw [(refl_play41 s t).1,(refl_play41 s (t+1)).2]
    ext v
    let x := reflect41 v
    change reflect41 x ∈ _ ↔ reflect41 x ∈ _
    rw [mem_inter,refl_mem41,refl_mem41,mem_inter]
    have hit : reflect41 x ∈ ((burn s t).image reflect41).biUnion nbrs ↔
        x ∈ (burn s t).biUnion nbrs := by
      constructor
      · intro h
        obtain ⟨y,f,g⟩ := mem_biUnion.mp h
        obtain ⟨u,m,rfl⟩ := mem_image.mp f
        exact mem_biUnion.mpr ⟨u,m,(refl_nbr41 u x).mp g⟩
      intro h
      obtain ⟨y,f,g⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ f,(refl_nbr41 _ _).mpr g⟩
    rw [hit]
  rw [eq]
  exact card_image_of_injective _ (fun _ _ e => congrArg reflect41 e)

theorem refl_credit45 (s : Strategy) (t : ℕ) :
    credit (reflected41 s) t univ = credit s t univ := by
  have a : M (reflected41 s) t 0 = M s t 1 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have b : M (reflected41 s) t 1 = M s t 0 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have c : M (reflected41 s) t 2 = M s t 2 := refl_peak41 _ _ _ _
    (by intro v;simp [value,Z,X,Y,bit,reflect41,add_comm])
  have d : M (reflected41 s) t 3 = M s t 4 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have e : M (reflected41 s) t 4 = M s t 3 := refl_peak41 _ _ _ _ (fun _ => rfl)
  have f : M (reflected41 s) t 5 = M s t 5 := refl_peak41 _ _ _ _
    (by intro v;simp [value,Z,X,Y,bit,reflect41,add_comm])
  unfold credit mass
  rw [refl_seen45,refl_front45,six,six]
  omega

#print axioms refl_credit45
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Settle43.lean

```lean
import Transfer43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n k W : ℕ} {D' : ℤ} {i j : D}

/-- Both ends have a moving direction on this date. -/
def double43 (s : Strategy) (n : ℕ) : Prop :=
  ∃ i j, active s n i ∧ active s n j ∧ end43 i ∧ ¬end43 j

theorem both_card43 (h : double43 s n) : 2 ≤ (moves s n).card := by
  obtain ⟨i,j,ai,aj,a,b⟩ := h
  have ne : i ≠ j := fun e => b (e ▸ a)
  exact one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,ai⟩,j,mem_filter.mpr ⟨mem_univ _,aj⟩,ne⟩

theorem single_card43 (a : ¬ active s n 2) (b : ¬ active s n 5)
    (no : ¬double43 s n) : (moves s n).card ≤ 2 := by
  by_cases exists' : ∃ i, active s n i ∧ end43 i
  · obtain ⟨i,g,h⟩ := exists'
    have sub : moves s n ⊆ {0,4} := by
      intro j e
      have good : end43 j := of_not_not fun p => no ⟨i,j,g,(mem_filter.mp e).2,h,p⟩
      simpa [end43] using good
    exact (card_le_card sub).trans (by decide)
  have sub : moves s n ⊆ {1,3} := by
    intro j e
    have live := (mem_filter.mp e).2
    have good := side_cases43 j (fun h => a (h ▸ live)) (fun h => b (h ▸ live))
      (fun h => exists' ⟨j,live,h⟩)
    simpa using good
  exact (card_le_card sub).trans (by decide)

theorem stable_ends43 (cont : ∀ n, k ≤ n → continues43 s n) :
    ∃ r, k ≤ r ∧ ((∀ n, r ≤ n → double43 s n) ∨ (∀ n, r ≤ n → ¬double43 s n)) := by
  by_cases b : ∀ n, k ≤ n → double43 s n
  · exact ⟨k,le_rfl,Or.inl b⟩
  push Not at b
  obtain ⟨r,kr,no⟩ := b
  refine ⟨r,kr,Or.inr ?_⟩
  intro n rn
  induction n,rn using Nat.le_induction with
  | base => exact no
  | succ n a ih =>
    rintro ⟨x,y,ax,ay,ex,ey⟩
    obtain ⟨i,ai,_,ei⟩ := cont n (kr.trans a) x ax
    obtain ⟨j,aj,_,ej⟩ := cont n (kr.trans a) y ay
    exact ih ⟨i,j,ai,aj,ei.mp ex,fun g => ey (ej.mpr g)⟩

/-- After the active ends stabilize, the excess is monotone in one
of the two directions. Both cases force an eventual two-mover tail. -/
theorem stable_count43 (width : fixed43 s W) (often : often43 s D')
    (off : ∀ n, k ≤ n → ¬active s n 2 ∧ ¬active s n 5)
    (same : (∀ n, k ≤ n → double43 s n) ∨ (∀ n, k ≤ n → ¬double43 s n)) :
    ∃ r, k ≤ r ∧ ∀ n, r ≤ n → (moves s n).card = 2 := by
  rcases same with both|one
  · let f := fun n => high s n - 2*(n:ℤ)
    have step (n : ℕ) (h : k ≤ n) : f n ≤ f (n+1) := by
      have a := high_step s n
      have b := both_card43 (both _ h)
      unfold f
      omega
    have ub : ∀ n, ∃ t, n ≤ t ∧ f t ≤ 4*(W:ℤ)+9 := by
      intro n
      obtain ⟨x,y⟩ := off (max n k) (by omega)
      have g := budget43 width x y
      have cost : 3 ≤ credit s (max n k) univ := by
        have := global_bound s (max n k)
        unfold credit
        omega
      exact ⟨max n k,by omega,by unfold f;omega⟩
    obtain ⟨r,kr,h⟩ := flat43 f _ k step ub
    refine ⟨r,kr,?_⟩
    intro n g
    have a := high_step s n
    have q := h n g
    unfold f at q
    omega
  let f := fun n : ℕ => 2*(n:ℤ) - high s n
  have step (n : ℕ) (h : k ≤ n) : f n ≤ f (n+1) := by
    obtain ⟨x,y⟩ := off n h
    have a := high_step s n
    have b := single_card43 x y (one n h)
    unfold f
    omega
  have ub : ∀ n, ∃ t, n ≤ t ∧ f t ≤ D' := by
    intro n
    obtain ⟨t,nt,h⟩ := often n
    exact ⟨t,nt,by unfold f;omega⟩
  obtain ⟨r,kr,h⟩ := flat43 f _ k step ub
  refine ⟨r,kr,?_⟩
  intro n g
  have a := high_step s n
  have q := h n g
  unfold f at q
  omega

#print axioms stable_count43
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pair43.lean

```lean
import Settle43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n W : ℕ} {D' : ℤ} {i j : D}

theorem same_movers43
    (off : ¬active s n 2 ∧ ¬active s n 5)
    (off' : ¬active s (n+1) 2 ∧ ¬active s (n+1) 5)
    (count : (moves s n).card = 2) (count' : (moves s (n+1)).card = 2)
    (c : continues43 s n) (same : double43 s n ↔ double43 s (n+1)) :
    moves s (n+1) = moves s n := by
  apply eq_of_subset_of_card_le _ (by omega)
  intro i mi
  have ai := (mem_filter.mp mi).2
  obtain ⟨j,old,new,eq⟩ := c i ai
  by_contra bad
  have ne : i ≠ j := fun g => bad (mem_filter.mpr ⟨mem_univ _,g.symm ▸ old⟩)
  have sub : ({i,j}:Finset D) ⊆ moves s (n+1) := by
    intro r hr
    rcases mem_insert.mp hr with rfl|h
    · exact mi
    exact mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp h).symm ▸ new⟩
  have pair := eq_of_subset_of_card_le sub (by simp [ne,count'])
  have next (a : D) (h : active s (n+1) a) : end43 a ↔ end43 j := by
    have e : a ∈ ({i,j}:Finset D) := by rw [pair];exact mem_filter.mpr ⟨mem_univ _,h⟩
    rcases mem_insert.mp e with rfl|h'
    · exact eq
    rw [mem_singleton.mp h']
  have no : ¬double43 s n := by
    intro b
    obtain ⟨u,v,x,y,h,g⟩ := same.mp b
    exact g ((next v y).mpr ((next u x).mp h))
  have all (a : D) (h : a ∈ moves s n) : end43 a ↔ end43 j := by
    have u := (mem_filter.mp h).2
    exact ⟨fun m => of_not_not (fun z => no ⟨a,j,u,old,m,z⟩),
      fun m => of_not_not (fun z => no ⟨j,a,old,u,m,z⟩)⟩
  by_cases positive : end43 j
  · have st : moves s n ⊆ {0,4} := by
      intro x h
      simpa [end43] using (all x h).mpr positive
    have same' := eq_of_subset_of_card_le st (by rw [count];decide)
    rw [same'] at bad
    exact bad (by simpa [end43] using eq.mpr positive)
  have st : moves s n ⊆ {1,3} := by
    intro x h
    have e := (mem_filter.mp h).2
    simpa using side_cases43 x (fun g => off.1 (g ▸ e)) (fun g => off.2 (g ▸ e))
      (fun b => positive ((all x h).mp b))
  have same' := eq_of_subset_of_card_le st (by rw [count];decide)
  rw [same'] at bad
  apply bad
  simpa using side_cases43 i (fun g => off'.1 (g ▸ ai)) (fun g => off'.2 (g ▸ ai))
    (fun b => positive (eq.mp b))

/-- On a bounded strip, heights above twice the time minus a constant
on arbitrarily late dates force an eventual fixed pair of movers. -/
theorem fixed_pair43 (width : fixed43 s W) (often : often43 s D') :
    ∃ k, (moves s k).card = 2 ∧ ¬active s k 2 ∧ ¬active s k 5 ∧
      ∀ n, k ≤ n → moves s n = moves s k := by
  obtain ⟨u,flat⟩ := settle43 width often
  obtain ⟨v,long⟩ := far43 width often
  have off (n : ℕ) (h : max u v ≤ n) : ¬active s n 2 ∧ ¬active s n 5 :=
    ⟨(flat n (by omega)).1,(flat n (by omega)).2.1⟩
  have c (n : ℕ) (h : max u v ≤ n) : continues43 s n :=
    resumes43 width (long (n+1) (by omega)) (flat n (by omega)).2.2
      (off (n+1) (by omega)).1 (off (n+1) (by omega)).2
  obtain ⟨r,hr,ends⟩ := stable_ends43 c
  obtain ⟨k,rk,count⟩ := stable_count43 width often (fun n a => off n (by omega)) ends
  refine ⟨k,count k le_rfl,(off k (by omega)).1,(off k (by omega)).2,?_⟩
  intro n kn
  induction n,kn using Nat.le_induction with
  | base => exact rfl
  | succ n h ih =>
    have g : double43 s n ↔ double43 s (n+1) := by
      rcases ends with b|b
      · exact iff_of_true (b n (by omega)) (b (n+1) (by omega))
      exact iff_of_false (b n (by omega)) (b (n+1) (by omega))
    exact (same_movers43 (off n (by omega)) (off (n+1) (by omega))
      (count n h) (count (n+1) (by omega)) (c n (by omega)) g).trans ih

#print axioms fixed_pair43
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Score44.lean

```lean
import Gap44
import Pair43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

variable {s : Strategy} {W K n r i j : ℕ}

def start44 (W : ℕ) := 8*W+4
def interval44 (W : ℕ) := 34*W+22
def horizon44 (W : ℕ) := start44 W + (6*W+5)*interval44 W

theorem span_before44 (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (nk : n ≤ K) :
    span s n 2 ≤ 2*(W:ℤ)+1 := by
  have a := bonus_upper s n 2
  have b := bonus_upper s n 5
  have g := earlier_width44 width nk
  change H s n 2 + H s n 5 ≤ _
  simp [bonus] at a b
  omega

theorem full_length44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (prior : ∀ r < K, 2 ≤ (moves s r).card) (late : start44 W ≤ n) (nk : n ≤ K) :
    4*(W:ℤ) < H s n 0 + H s n 3 := by
  have g := (room44 width prior nk).2.1
  unfold start44 at late
  omega

noncomputable def score44 (s : Strategy) (n : ℕ) : ℤ :=
  high s n - 2*n + 2*credit s n univ + span s n 2

theorem score_mono44 (prior : ∀ r < K, 2 ≤ (moves s r).card)
    (ij : i ≤ j) (jk : j ≤ K) : score44 s i ≤ score44 s j := by
  have h := over_span ij 2 (fun r _ l => prior r (l.trans_le jk))
  have g : credit s i univ ≤ credit s j univ := credit_mono s univ ij
  have f := span_mono s 2 ij
  unfold score44
  omega

theorem score_lower44 (prior : ∀ r < K, 2 ≤ (moves s r).card)
    (nk : n ≤ K) : 6 ≤ score44 s n := by
  have g := bottom44 prior nk
  have h : credit s 0 univ ≤ credit s n univ := credit_mono s univ (Nat.zero_le n)
  have h' := first_credit s
  have a := h_lo s n 2
  have b := h_lo s n (opp 2)
  unfold score44 span
  omega

theorem late_idle44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (tail : n + 2*W+2 ≤ K) :
    ∃ r, n ≤ r ∧ r < K ∧ ¬active s r 2 ∧ ¬active s r 5 := by
  by_contra! never
  have inc (j : ℕ) (nj : n ≤ j) (jk : j ≤ K) :
      (j:ℤ) ≤ span s j 2 + n := by
    induction j,nj using Nat.le_induction with
    | base =>
      have := h_lo s n 2
      have := h_lo s n (opp 2)
      unfold span
      omega
    | succ j nj ih =>
      have prev := ih (by omega)
      have x : H s j 2 ≤ H s (j+1) 2 := peak_mono _ _ (Nat.le_succ _)
      have y : H s j 5 ≤ H s (j+1) 5 := peak_mono _ _ (Nat.le_succ _)
      have live : active s j 2 ∨ active s j 5 := or_iff_not_imp_left.mpr (never j nj jk)
      change (j:ℤ) ≤ H s j 2 + H s j 5 + n at prev
      change ((j+1:ℕ):ℤ) ≤ H s (j+1) 2 + H s (j+1) 5 + n
      unfold active at live
      omega
  have g := inc K (by omega) le_rfl
  have t := span_before44 width le_rfl
  omega

theorem score_upper44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (prior : ∀ r < K, 2 ≤ (moves s r).card) (tail : n + 2*W+2 ≤ K) :
    score44 s n ≤ 6*(W:ℤ)+10 := by
  obtain ⟨r,nr,rk,a,b⟩ := late_idle44 width tail
  have mono := score_mono44 prior nr rk.le
  have bound := local_budget43 (earlier_width44 width (show r+1 ≤ K from rk)) a b
  have w := span_before44 width rk.le
  unfold score44 at mono ⊢
  omega

/-- A bounded integer ledger forces an interval of constant pressure,
credit and transverse width. -/
theorem plateau44 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (prior : ∀ r < K, 2 ≤ (moves s r).card) (tail : horizon44 W + 2*W+2 ≤ K) :
    ∃ i, start44 W ≤ i ∧ i + interval44 W ≤ horizon44 W ∧
      score44 s i = score44 s (i + interval44 W) := by
  let at' := fun n => start44 W + n * interval44 W
  have end' : at' (6*W+5) = horizon44 W := rfl
  have mono (m n : ℕ) (mn : m ≤ n) : at' m ≤ at' n :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ mn) _
  by_contra! bad
  have rise (r : ℕ) (h : r ≤ 6*W+5) : 6 + (r:ℤ) ≤ score44 s (at' r) := by
    induction r with
    | zero =>
      have first := mono 0 (6*W+5) h
      have := score_lower44 prior (show at' 0 ≤ K by omega)
      omega
    | succ r ih =>
      have low := ih (by omega)
      have early : start44 W ≤ at' r := Nat.le_add_right _ _
      have e : at' (r+1) = at' r + interval44 W := by
        unfold at'
        rw [Nat.succ_mul, Nat.add_assoc]
      have last := mono (r+1) (6*W+5) h
      have ne := bad (at' r) early (by omega)
      have up := score_mono44 prior (mono r (r+1) (by omega)) (by omega)
      rw [← e] at ne
      omega
  have g := rise (6*W+5) le_rfl
  rw [end'] at g
  have upper := score_upper44 width prior tail
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tail45.lean

```lean
import Score44

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

abbrev budget45 (W D' : ℕ) := 10*W+D'+10

theorem high_late45 (s : Strategy) {T K : ℕ} (tk : T ≤ K) :
    high s K + 6*T ≤ high s T + 6*K := by
  have h0 := Geom.pace42 s 0 tk
  have h1 := Geom.pace42 s 1 tk
  have h2 := Geom.pace42 s 2 tk
  have h3 := Geom.pace42 s 3 tk
  have h4 := Geom.pace42 s 4 tk
  have h5 := Geom.pace42 s 5 tk
  unfold high
  rw [six,six]
  omega

theorem tail45 {s : Strategy} {K W D' : ℕ}
    (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (high' : 2*(K:ℤ) ≤ high s K + D') (late : 2*W+2 ≤ K) :
    ∃ T, T ≤ K ∧ K ≤ T+2*W+2 ∧ M s T 2 + M s T 5 ≤ (budget45 W D':ℤ) ∧
      credit s T univ ≤ (budget45 W D':ℤ) ∧
      (T:ℤ) ≤ H s T 0 + H s T 3 + 2*(budget45 W D':ℤ) ∧
      (T:ℤ) ≤ H s T 1 + H s T 4 + 2*(budget45 W D':ℤ) := by
  obtain ⟨T,lo,hi,a,b⟩ := late_idle44 width (n:=K-(2*W+2)) (by omega)
  have tw := earlier_width44 width hi.le
  have cap := local_budget43 (earlier_width44 width (show T+1 ≤ K from hi)) a b
  have bound := high_late45 s hi.le
  have gap : 2*(T:ℤ) ≤ high s T + D' + 8*W + 8 := by omega
  have wt := span_before44 width hi.le
  change H s T 2 + H s T 5 ≤ _ at wt
  have ⟨p,q,r,u⟩ := shape43 s T
  unfold budget45
  refine ⟨T,hi.le,by omega,by omega,by omega,?_⟩
  unfold high at gap
  rw [six] at gap
  omega

#print axioms tail45
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Axis47.lean

```lean
import Mirror45
import Tail45

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {s : Strategy} {K W t R : ℕ} {x : V}

theorem early_marks46 (s : Strategy) (t R : ℕ) (d : Axis) (F : V → ℤ)
    {U : Finset V} (included : ∀ b, Mark41 (burn s t) d R b → b ∈ U) :
    base42 (burn s t) d R F ⊆ U := by
  classical
  intro b h
  obtain ⟨m,y,j,p,k,g,_⟩ := (mem_filter.mp h).2
  exact included b ⟨m,y,balls _ k p,g⟩

theorem component_cost46 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (cap : credit s K univ ≤ (W:ℤ)) (tk : t ≤ K) (cut : t=R+(2*W+1)+1)
    (U V' : Finset V)
    (a : ∀ b, b ∈ U ↔ Mark41 (burn s t) 0 R b)
    (b : ∀ b, b ∈ V' ↔ Mark41 (burn s t) 1 R b) :
    (U.card:ℤ) - (U.image (coord 0)).card + V'.card - (V'.image (coord 1)).card ≤
      12*W + 10 := by
  have band := earlier_band44 width tk
  have o := origin_burn s t
  have y := charge_count41 (R:=R) o (two_narrow42 band).1 U (fun x => (a x).mp)
  have z := charge_count41 (R:=R) o (two_narrow42 band).2 V' (fun x => (b x).mp)
  rw [←cut] at y z
  have i := card_le_card (image_mono (coord 0)
    (early_marks46 s t R 0 (quad42 s t) (U:=U) (fun x => (a x).mpr)))
  have j := card_le_card (image_mono (coord 1)
    (early_marks46 s t R 1 (quad42 s t) (U:=V') (fun x => (b x).mpr)))
  have m := amount42 s (show R ≤ t by omega)
  have h := due45 cap tk
  have small := transverse42 band
  unfold high at h
  rw [six] at h
  omega

theorem compare_axes46 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (hit : x ∈ burn s K) :
    |coord 0 x| + |coord 1 x| ≤ |height 0 x| + W + 1 := by
  have a : Z x ≤ M s K 2 := peak_lb (value 2) hit
  have b : -Z x ≤ M s K 5 := peak_lb (value 5) hit
  have c := nonneg s K 2
  have d := nonneg s K 5
  simp [coord,height,value,sgn,Z,X,Y,bit,abs_eq_max_neg] at a b ⊢
  omega

theorem short_height46 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (late : 2*W+2 ≤ t) (tk : t ≤ K) :
    H s t 0 + H s t 3 ≤ (t:ℤ) + 7*W + 5 := by
  obtain ⟨r,lo,hi,a,b⟩ := late_idle44 (earlier_width44 width tk)
    (n:=t-(2*W+2)) (by omega)
  have bound := local_budget43 (earlier_width44 width (show r+1 ≤ K by omega)) a b
  have u : 3 ≤ credit s r univ := by
    have := global_bound s r
    unfold credit
    omega
  have gap := high_late45 s hi.le
  have w := earlier_width44 width tk
  have x := h_lo s t 2
  have y := h_lo s t 5
  obtain ⟨_,g,_,f⟩ := shape43 s t
  unfold high at gap bound
  rw [six,six] at gap
  rw [six] at bound
  omega

theorem ancestor46 {A : Finset V} (a : Arrives41 A t x) (rt : R ≤ t) :
    ∃ y, Arrives41 A R y ∧ |height 0 y| + R ≤ |height 0 x| + t := by
  induction t,rt using Nat.le_induction generalizing x with
  | base => exact ⟨x,a,le_rfl⟩
  | succ t _ ih =>
    obtain ⟨y,b,e⟩ := arrive_prev42 a
    obtain ⟨z,c,h⟩ := ih b
    have u := (local_step 0 e).1
    have v := (local_step 0 (reverse_nbr e)).1
    refine ⟨z,c,?_⟩
    simp only [abs_eq_max_neg] at h ⊢
    omega

#print axioms component_cost46
#print axioms short_height46
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Far47.lean

```lean
import Axis47

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {s : Strategy} {K W U t : ℕ} {x y : V}

def away47 (s : Strategy) (K W U : ℕ) : Prop :=
  ∀ t, 2*U+2 ≤ t → t ≤ K → ∀ x, Arrives41 (burn s K) t x →
    ((W:ℤ)+1)*t ≤ (2*(W:ℤ)+1)*(|height 0 x| + 30*U + 30)

def cutoff47 (W U : ℕ) := (2*W+1)*(68*U+68)

theorem cutoff_late47 (W U : ℕ) : 2*U+2 ≤ cutoff47 W U := by
  unfold cutoff47
  nlinarith

theorem distant47 (fast : away47 s K W U) (late : cutoff47 W U ≤ t) (tk : t ≤ K)
    (a : Arrives41 (burn s K) t x) :
    4*(U:ℤ)+4 ≤ height 0 x ∨ height 0 x ≤ -(4*(U:ℤ)+4) := by
  have far := fast t ((cutoff_late47 W U).trans late) tk x a
  by_contra! close
  have short : |height 0 x| < 4*(U:ℤ)+4 := by rw [abs_lt];omega
  have near : (2*(W:ℤ)+1) * (|height 0 x| + 30*U + 30) <
      (2*(W:ℤ)+1)*(34*U+34) :=
    mul_lt_mul_of_pos_left (by omega) (by omega)
  have z : (2*(W:ℤ)+1)*(68*U+68) ≤ t := by unfold cutoff47 at late; exact_mod_cast late
  nlinarith only [z,far,near,show (0:ℤ) ≤ W*t from mul_nonneg (by omega) (by omega),show (0:ℤ) ≤ t by omega]

theorem different_ends47 (width : M s K 2 + M s K 5 ≤ (U:ℤ))
    (fast : away47 s K W U) (late : cutoff47 W U ≤ t) (tk : t ≤ K)
    (a : Arrives41 (burn s K) t x) (b : Arrives41 (burn s K) t y)
    (left' : 0 ≤ height 0 x) (right' : height 0 y ≤ 0) : False := by
  have lo := (cutoff_late47 W U).trans late
  have h := fast t lo tk x a
  have g := fast t lo tk y b
  rw [abs_of_nonneg left'] at h
  rw [abs_of_nonpos right'] at g
  have i : height 0 x ≤ H s t 0 := peak_lb _ (by rw [←inside_game s tk];exact a.1)
  have j : height 3 y ≤ H s t 3 := peak_lb _ (by rw [←inside_game s tk];exact b.1)
  have eq : height 3 y = -height 0 y := by simp [height,value,sgn];omega
  have size := short_height46 width lo tk
  have bound : (height 0 x+30*(U:ℤ)+30) + (-height 0 y+30*U+30) ≤
      (t:ℤ) + 67*U + 65 := by omega
  have bill := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(W:ℤ)+1 by omega)
  have z : (2*(W:ℤ)+1)*(68*U+68) ≤ t := by unfold cutoff47 at late;exact_mod_cast late
  nlinarith only [h,g,bill,z,show (0:ℤ) ≤ W by omega,show (0:ℤ) ≤ U by omega]

/-- Beyond the quadratic cutoff every newly burnt point is on the same
side of the central band, throughout the remaining interval. -/
theorem one_way47 (width : M s K 2 + M s K 5 ≤ (U:ℤ))
    (fast : away47 s K W U) (late : cutoff47 W U ≤ K) :
    (∀ t, cutoff47 W U ≤ t → t ≤ K → ∀ x, Arrives41 (burn s K) t x →
      4*(U:ℤ)+4 ≤ height 0 x) ∨
    (∀ t, cutoff47 W U ≤ t → t ≤ K → ∀ x, Arrives41 (burn s K) t x →
      height 0 x ≤ -(4*(U:ℤ)+4)) := by
  by_cases all : ∀ x, Arrives41 (burn s K) (cutoff47 W U) x → 4*(U:ℤ)+4 ≤ height 0 x
  · left
    intro t lt
    induction t,lt using Nat.le_induction with
    | base => exact fun _ => all
    | succ t l ih =>
      intro h x a
      obtain ⟨y,e,f⟩ := arrive_prev42 a
      have last := ih (by omega) y e
      have step := (local_step 0 (reverse_nbr f)).1
      have gap := distant47 fast (by omega) h a
      omega
  push Not at all
  obtain ⟨y,b,q⟩ := all
  have earlier := distant47 fast le_rfl late b
  right
  intro t lt
  induction t,lt using Nat.le_induction with
  | base =>
    intro h x a
    rcases distant47 fast le_rfl h a with e|e
    · exact (different_ends47 width fast le_rfl h a b (by omega) (by omega)).elim
    exact e
  | succ t l ih =>
    intro h x a
    obtain ⟨z,e,f⟩ := arrive_prev42 a
    have last := ih (by omega) z e
    have step := (local_step 0 f).1
    have gap := distant47 fast (by omega) h a
    omega

#print axioms one_way47
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Path46.lean

```lean
import DelayMarks42

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {A : Finset V} {x : V} {t : ℕ}

def countD46 (d : Axis) (f : ℕ → V) (t : ℕ) : ℕ :=
  ((range t).filter fun i => coord d (f (i+1)) ≠ coord d (f i)).card

def count46 (f : ℕ → V) (t : ℕ) : ℕ :=
  countD46 0 f t + countD46 1 f t

theorem chain46 (a : Arrives41 A t x) :
    ∃ f : ℕ → V, f 0 = origin ∧ f t = x ∧
      (∀ i ≤ t, Arrives41 A i (f i)) ∧ (∀ i < t, f (i+1) ∈ nbrs (f i)) := by
  induction t generalizing x with
  | zero =>
    have eq := mem_singleton.mp (show x ∈ ({origin} : Finset V) from a.1)
    refine ⟨fun _ => x,eq,rfl,?_,?_⟩
    · intro i hi
      have k : i = 0 := by omega
      subst i
      exact a
    · intro i hi
      omega
  | succ t ih =>
    obtain ⟨y,g,e⟩ := arrive_prev42 a
    obtain ⟨f,h,z,r,l⟩ := ih g
    let q := fun i => if i ≤ t then f i else x
    have early (i : ℕ) (b : i ≤ t) : q i = f i := by simp [q,b]
    have last : q (t+1) = x := by simp [q]
    refine ⟨q,(early 0 (by omega)).trans h,last,?_,?_⟩
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl|b
      · rw [last]; exact a
      · rw [early _ (by omega)]
        exact r _ (by omega)
    · intro i hi
      rw [early i (by omega)]
      rcases eq_or_lt_of_le (show i ≤ t by omega) with same|b
      · rw [same,last,z]
        exact e
      rw [early _ (by omega)]
      exact l _ b

theorem path46 (a : Arrives41 A t x) :
    ∃ f : ℕ → V, f 0 = origin ∧ f t = x ∧
      (∀ i ≤ t, Arrives41 A i (f i)) ∧ (∀ i < t, f (i+1) ∈ nbrs (f i)) ∧
      ∀ i, i+2 ≤ t → f (i+2) ≠ f i := by
  obtain ⟨f,h,z,r,l⟩ := chain46 a
  refine ⟨f,h,z,r,l,?_⟩
  intro i b e
  have old := (r i (by omega)).1
  exact (r _ b).2 i (by omega) (e.symm ▸ old)

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Speed46.lean

```lean
import Path46

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {f : ℕ → V} {W n t : ℕ} {a : ℤ} {x y z : V}

def room46 (a : ℤ) (W : ℕ) (x : V) : ℤ :=
  if x.2.2=0 then a + W - Z x else Z x - a

theorem range46 (h : a ≤ Z x ∧ Z x ≤ a + W) :
    0 ≤ room46 a W x ∧ room46 a W x ≤ W := by
  unfold room46
  split <;> omega

theorem count_step46 (d : Axis) (f : ℕ → V) (n : ℕ) :
    countD46 d f (n+1) = countD46 d f n +
      if coord d (f (n+1)) ≠ coord d (f n) then 1 else 0 := by
  unfold countD46
  rw [range_add_one,filter_insert]
  have out : n ∉ (range n).filter fun i => coord d (f (i+1)) ≠ coord d (f i) := by simp
  split
  · rw [card_insert_of_notMem out]
  · simp

theorem room_step46 (e : f (n+1) ∈ nbrs (f n)) (a : ℤ) (W : ℕ) :
    (count46 f (n+1) = count46 f n + 1 ∧ room46 a W (f n) + room46 a W (f (n+1)) = W) ∨
    (count46 f (n+1) = count46 f n ∧ room46 a W (f n) + room46 a W (f (n+1)) = (W:ℤ)+1 ∧
      X (f (n+1)) = X (f n) ∧ Y (f (n+1)) = Y (f n)) := by
  have rel (x y : V) (edge : y ∈ nbrs x) :
      ((if coord 0 y ≠ coord 0 x then (1:ℕ) else 0) +
       (if coord 1 y ≠ coord 1 x then (1:ℕ) else 0) = 1 ∧
       room46 a W x + room46 a W y = W) ∨
      ((if coord 0 y ≠ coord 0 x then (1:ℕ) else 0) +
       (if coord 1 y ≠ coord 1 x then (1:ℕ) else 0) = 0 ∧
       room46 a W x + room46 a W y = (W:ℤ)+1 ∧ X y = X x ∧ Y y = Y x) := by
    rcases x with ⟨i,j,b⟩
    fin_cases b <;> simp [nbrs] at edge <;> rcases edge with rfl|rfl|rfl <;>
      simp [coord,room46,Z,X,Y,bit] <;> omega
  have p := rel _ _ e
  unfold count46
  rw [count_step46,count_step46]
  omega

theorem no_pause46 (e : y ∈ nbrs x) (g : z ∈ nbrs y) (ne : z ≠ x)
    (p : X y = X x ∧ Y y = Y x) (q : X z = X y ∧ Y z = Y y) : False := by
  have flip (x y : V) (h : y ∈ nbrs x) : bit x + bit y = 1 := by
    rcases x with ⟨i,j,b⟩
    fin_cases b <;> simp [nbrs] at h <;> rcases h with rfl|rfl|rfl <;> simp [bit]
  have l := flip _ _ e
  have r := flip _ _ g
  unfold bit at l r
  exact ne (Prod.ext (q.1.trans p.1)
    (Prod.ext (q.2.trans p.2) (Fin.ext (by omega))))

def bill46 (W : ℕ) (f : ℕ → V) (n : ℕ) : ℤ :=
  (2*(W:ℤ)+1)*count46 f n - ((W:ℤ)+1)*n + W

/-- A step preserving both longitudinal coordinates must be followed
by a step changing one of them. Track the remaining transverse room
in the direction of the next possible bit change. -/
theorem saw46 (bound : ∀ i ≤ t, a ≤ Z (f i) ∧ Z (f i) ≤ a + W)
    (step : ∀ i < t, f (i+1) ∈ nbrs (f i))
    (ne : ∀ i, i+2 ≤ t → f (i+2) ≠ f i) :
    room46 a W (f t) ≤ bill46 W f t ∨
    (-room46 a W (f t) ≤ bill46 W f t ∧
      ∃ j, t=j+1 ∧ X (f t)=X (f j) ∧ Y (f t)=Y (f j)) := by
  induction t with
  | zero =>
    left
    have h := (range46 (bound 0 le_rfl)).2
    simpa [bill46,count46,countD46] using h
  | succ t ih =>
    have old := ih (fun i h => bound i (by omega))
      (fun i h => step i (by omega)) (fun i h => ne i (by omega))
    have room := (range46 (bound t (by omega))).1
    have edge := step t (by omega)
    rcases room_step46 edge a W with ⟨h,z⟩|⟨h,z,u,v⟩
    · left
      have eq : bill46 W f (t+1) = bill46 W f t + W := by
        unfold bill46
        rw [h]
        push_cast
        ring
      change room46 a W (f (t+1)) ≤ bill46 W f (t+1)
      rcases old with low|⟨low,_⟩ <;> omega
    · have eq : bill46 W f (t+1) = bill46 W f t - W - 1 := by
        unfold bill46
        rw [h]
        push_cast
        ring
      rcases old with low|⟨_,j,k,p,q⟩
      · right
        exact ⟨by omega,t,rfl,u,v⟩
      subst t
      exact (no_pause46 (step j (by omega)) edge (ne j (by omega)) ⟨p,q⟩ ⟨u,v⟩).elim

theorem variation_lower46 (band : ∀ i ≤ t, ∀ j ≤ t, Z (f i) ≤ Z (f j) + (W:ℤ))
    (step : ∀ i < t, f (i+1) ∈ nbrs (f i))
    (ne : ∀ i, i+2 ≤ t → f (i+2) ≠ f i) :
    (W+1)*t ≤ (2*W+1)*count46 f t + 2*W := by
  let S := (range (t+1)).image fun i => Z (f i)
  have m (i : ℕ) (h : i ≤ t) : Z (f i) ∈ S := mem_image_of_mem _ (mem_range.mpr (by omega))
  have e : S.Nonempty := ⟨_,m 0 (by omega)⟩
  let a := S.min' e
  obtain ⟨j,hj,eq⟩ := mem_image.mp (show a ∈ S from min'_mem _ e)
  have jt := mem_range.mp hj
  have b (i : ℕ) (h : i ≤ t) : a ≤ Z (f i) ∧ Z (f i) ≤ a + W :=
    ⟨min'_le _ _ (m i h),by rw [←eq]; exact band i h j (by omega)⟩
  have p := range46 (b t le_rfl)
  have q : -(W:ℤ) ≤ bill46 W f t := by
    rcases saw46 b step ne with low|⟨low,_⟩ <;> omega
  unfold bill46 at q
  apply Int.ofNat_le.mp
  push_cast
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Travel46.lean

```lean
import Thin41

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines

open scoped Classical in
noncomputable def feet46 (A : Finset V) (d : Axis) (R : ℕ) :=
  (rim A).filter (Mark41 A d R)

def changes46 (d : Axis) (f : ℕ → V) (R : ℕ) :=
  ((range R).filter fun i => coord d (f (i+1)) ≠ coord d (f i)).card

variable {A : Finset V} {x y : V} {R t : ℕ} {f : ℕ → V}

theorem unit46 (d : Axis) (adj : y ∈ nbrs x) :
    coord d x - 1 ≤ coord d y ∧ coord d y ≤ coord d x + 1 ∧
      (coord d y ≠ coord d x → along d y = along d x) := by
  rcases x with ⟨i,j,e⟩
  fin_cases d <;> fin_cases e <;> simp [nbrs] at adj <;>
    rcases adj with rfl|rfl|rfl <;> simp [coord,along] <;> omega

theorem tick46 (d : Axis) (f : ℕ → V) (t : ℕ) :
    changes46 d f (t+1) = changes46 d f t +
      (if coord d (f (t+1)) = coord d (f t) then 0 else 1) := by
  unfold changes46
  rw [range_add_one,filter_insert]
  split
  · rename_i h
    rw [card_insert_of_notMem (fun g => notMem_range_self (mem_filter.mp g).1)]
  rename_i h
  rw [if_pos (not_not.mp h),Nat.add_zero]

theorem travel_range46 (d : Axis) (o : f 0 = origin)
    (steps : ∀ i < R, f (i+1) ∈ nbrs (f i)) :
    ∃ l h : ℤ, (∀ i ≤ R, l ≤ coord d (f i) ∧ coord d (f i) ≤ h) ∧
      2*(h-l) ≤ (changes46 d f R:ℤ) + |coord d (f R)| := by
  have init : coord d (f 0) = 0 := by rw [o]; fin_cases d <;> rfl
  induction R with
  | zero => exact ⟨0,0,by simp [init],by simp [changes46,init]⟩
  | succ t ih =>
    obtain ⟨l,h,sub,bound⟩ := ih (fun i a => steps i (by omega))
    have e := unit46 d (steps t (by omega))
    have last := sub t le_rfl
    have base := sub 0 (Nat.zero_le _)
    refine ⟨min l (coord d (f (t+1))), max h (coord d (f (t+1))),?_,?_⟩
    · intro i g
      rcases lt_or_eq_of_le g with b|rfl
      · have := sub i (by omega)
        omega
      omega
    rw [tick46]
    rw [abs_eq_max_neg] at bound ⊢
    split <;> omega

/-- Each change of coordinate enters a new component of its destination row. -/
theorem travel_labels46 (d : Axis) (source : origin ∈ A)
    (fresh : ∀ i ≤ R, Arrives41 A i (f i))
    (steps : ∀ i < R, f (i+1) ∈ nbrs (f i)) (tr : t ≤ R) :
    ∃ U : Finset V, U ⊆ feet46 A d R ∧ U.card = changes46 d f t + 1 ∧
      ∀ b ∈ U, ∃ j ≤ t, Foot A d b (f j) ∧ (j:ℤ) + gap d (f j) (f t) ≤ t := by
  classical
  have label (i : ℕ) (ir : i ≤ R) : ∃ b ∈ feet46 A d R, Foot A d b (f i) := by
    have seen := (fresh i ir).1
    obtain ⟨b,hb,x⟩ := foot_exists (inner source _ seen) d
    exact ⟨b,mem_filter.mpr ⟨hb,hb,_,balls A ir seen,x⟩,x⟩
  induction t with
  | zero =>
    obtain ⟨b,hb,x⟩ := label 0 tr
    refine ⟨{b},singleton_subset_iff.mpr hb,by simp [changes46],?_⟩
    intro c hc
    rw [mem_singleton.mp hc]
    exact ⟨0,le_rfl,x,by simp [gap]⟩
  | succ t ih =>
    obtain ⟨U,inside,size,link⟩ := ih (by omega)
    have adj := steps t tr
    have keep (c : V) (hc : c ∈ U) :
        ∃ j ≤ t+1, Foot A d c (f j) ∧ (j:ℤ) + gap d (f j) (f (t+1)) ≤ (t+1:ℕ) := by
      obtain ⟨j,a,b,u⟩ := link _ hc
      have := slope adj d
      exact ⟨j,by omega,b,by unfold gap at u ⊢; omega⟩
    rw [tick46]
    split
    · exact ⟨U,inside,by omega,keep⟩
    rename_i changed
    have flat' := (unit46 d adj).2.2 changed
    obtain ⟨b,hb,fy⟩ := label (t+1) tr
    have unused : b ∉ U := by
      intro used
      obtain ⟨j,hj,fj,short⟩ := link b used
      unfold gap at short
      have len : gap d (f j) (f (t+1)) ≤ ((t-j:ℕ):ℤ) := by unfold gap; omega
      have passed := walk_line fj fy (fresh j (by omega)).1 len
      rw [Nat.add_sub_of_le hj] at passed
      exact (fresh _ tr).2 t (by omega) passed
    refine ⟨insert b U,insert_subset hb inside,?_,?_⟩
    · rw [card_insert_of_notMem unused]
      omega
    intro c hc
    rcases mem_insert.mp hc with rfl|m
    · exact ⟨t+1,le_rfl,fy,by simp [gap]⟩
    exact keep c m

theorem travel46 (d : Axis) (source : origin ∈ A) (o : f 0 = origin)
    (fresh : ∀ i ≤ R, Arrives41 A i (f i))
    (steps : ∀ i < R, f (i+1) ∈ nbrs (f i)) :
    ((((range R).filter fun i => coord d (f (i+1)) ≠ coord d (f i)).card):ℤ) ≤
      |coord d (f R)| + 2*((feet46 A d R).card:ℤ) -
        2*(((feet46 A d R).image (coord d)).card:ℤ) := by
  obtain ⟨l,h,sub,bound⟩ := travel_range46 d o steps
  obtain ⟨U,inside,size,link⟩ := travel_labels46 d source fresh steps le_rfl
  have cap : U.image (coord d) ⊆ Icc l h := by
    intro z hz
    obtain ⟨b,m,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,u,_⟩ := link _ m
    rw [u.1]
    exact mem_Icc.mpr (sub j hj)
  have count := card_le_card cap
  rw [Int.card_Icc] at count
  have tot := card_sdiff_add_card_eq_card inside
  have cover : (feet46 A d R).image (coord d) ⊆
      U.image (coord d) ∪ ((feet46 A d R) \ U).image (coord d) := by
    intro z hz
    obtain ⟨b,m,rfl⟩ := mem_image.mp hz
    by_cases u : b ∈ U
    · exact mem_union_left _ (mem_image_of_mem _ u)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨m,u⟩))
  have total := (card_le_card cover).trans (card_union_le _ _)
  have lower := sub 0 (Nat.zero_le R)
  have extra : (((feet46 A d R) \ U).image (coord d)).card ≤ ((feet46 A d R) \ U).card :=
    card_image_le
  unfold changes46 at size bound
  omega

#print axioms travel46
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom

```

## Quick47.lean

```lean
import Far47
import Speed46
import Travel46

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Front
variable {s : Strategy} {K W U t R : ℕ} {x : V}

theorem path_room46 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (cap : credit s K univ ≤ (W:ℤ)) (tk : t ≤ K) (cut : t=R+(2*W+1)+1)
    (f : ℕ → V) (o : f 0 = origin)
    (fresh : ∀ i ≤ R, Arrives41 (burn s t) i (f i))
    (steps : ∀ i < R, f (i+1) ∈ nbrs (f i)) :
    (count46 f R:ℤ) ≤ |height 0 (f R)| + 25*W + 21 := by
  classical
  have source := origin_burn s t
  have a := travel46 0 source o fresh steps
  have b := travel46 1 source o fresh steps
  have mark (d : Axis) (b : V) : b ∈ feet46 (burn s t) d R ↔ Mark41 (burn s t) d R b :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩
  have h := component_cost46 width cap tk cut _ _ (mark 0) (mark 1)
  have hit : f R ∈ burn s K := burn_mono s tk (inner source _ (fresh R le_rfl).1)
  have d := compare_axes46 width hit
  unfold count46 countD46
  omega

theorem local_arrives46 (tk : t ≤ K) (a : Arrives41 (burn s K) t x) :
    Arrives41 (burn s t) t x := by
  refine reaches42 ?_ ?_
  · rw [←inside_game s tk]
    exact a.1
  intro j h
  rw [←inside_game s (h.le.trans tk)]
  exact a.2 j h

/-- A geodesic cannot spend too long weaving through a strip. The
estimate applies to every fresh point, at every sufficiently late date. -/
theorem path_speed47 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (wu : W ≤ U) (cap : credit s K univ ≤ (U:ℤ)) : away47 s K W U := by
  intro t l tk x a
  let R := t-(2*U+2)
  have rt : R ≤ t := by unfold R;omega
  have cut : t=R+(2*U+1)+1 := by unfold R;omega
  obtain ⟨y,g,dist⟩ := ancestor46 (local_arrives46 tk a) rt
  obtain ⟨f,o,e,arrives,step,ne⟩ := path46 g
  have wide : M s K 2 + M s K 5 ≤ (U:ℤ) := by omega
  have room := path_room46 wide cap tk cut f o arrives step
  rw [e] at room
  have band (i : ℕ) (u : i ≤ R) (j : ℕ) (v : j ≤ R) :
      Z (f i) ≤ Z (f j) + (W:ℤ) :=
    earlier_band44 width tk _ (inner (origin_burn s t) _ (arrives i u).1) _
      (inner (origin_burn s t) _ (arrives j v).1)
  have low := variation_lower46 band step ne
  have y' : ((W:ℤ)+1)*R ≤ (2*(W:ℤ)+1)*count46 f R + 2*W := by exact_mod_cast low
  have bound : (count46 f R:ℤ) ≤ |height 0 x| + 27*U + 23 := by omega
  have z := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(W:ℤ)+1 by omega)
  have h : (t:ℤ) = R + 2*(U:ℤ)+2 := by omega
  rw [h]
  nlinarith only [y',z,show (0:ℤ) ≤ W by omega,show (0:ℤ) ≤ U by omega,show (0:ℤ) ≤ W*U from mul_nonneg (by omega) (by omega),show (W:ℤ) ≤ U by omega]

#print axioms path_speed47
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## StripAdd.lean

```lean
import SplitProof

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

lemma slope (a : clock o R j u) (b : bounds o w R u) (e : v ∈ nbrs u) :
    clock o R (j+1) v ∧ weak o w R v := by
  rcases types o u with h|h <;> rw [h] at a b e
  · rcases atA e with rfl|rfl|rfl <;>
      simp only [clock,bounds,weak,exA,syA,bitA,exB,syB,bitB] at a b ⊢ <;> omega
  · rcases atB e with rfl|rfl|rfl <;>
      simp only [clock,bounds,weak,exA,syA,bitA,exB,syB,bitB] at a b ⊢ <;> omega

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

def corner (s : Strategy) (t : ℕ) (o : O) (w R : ℤ) : Prop :=
  ∀ v, fresh s t v →
    ∃ x y : ℤ, v = A o x y ∧ -R ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ x + (w-2)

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

def Screen (o : O) (pool : Finset V) (a b : V) : Prop :=
  ∃ C : V → ℤ,
    (∀ q, (∀ v ∈ pool, level o q = level o v → ex o v ≤ ex o q) → C q = 0) ∧
    (∀ p q, climb o p q → p ∉ pool → q ∉ pool →
      C q - C p = mark o q a - mark o q b)

lemma Screen.zero (o : O) (pool : Finset V) (a : V) : Screen o pool a a :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ _ _ _ _ => by simp⟩

lemma Screen.flip (h : Screen o pool a b) : Screen o pool b a := by
  obtain ⟨C,Z,D⟩ := h
  exact ⟨fun v => -C v, fun v nv => by simp [Z v nv],
    fun p q e f g => by dsimp only; have m := D p q e f g; omega⟩

lemma Screen.add (h : Screen o pool a b) (g : Screen o pool b c) : Screen o pool a c := by
  obtain ⟨C,Z,D⟩ := h
  obtain ⟨C',Z',D'⟩ := g
  exact ⟨fun v => C v + C' v, fun v nv => by simp [Z v nv,Z' v nv],
    fun p q e f g => by dsimp only; have m := D p q e f g; have l := D' p q e f g; omega⟩

lemma Screen.edge (o : O) (ha : a ∈ pool) (hb : b ∈ pool) (e : b ∈ nbrs a) :
    Screen o pool a b := by
  have up : ∀ i k, i ∈ pool → k ∈ pool → climb o i k → Screen o pool i k := by
    intro i k hi hk ik
    refine ⟨fun q => mark o q i,?_,?_⟩
    · intro q h
      dsimp only [mark]
      split
      · next he => exact False.elim ((h i hi he.1).not_gt he.2)
      rfl
    · intro p q pq np nq
      have pp : p ≠ i := fun h => np (h.symm ▸ hi)
      have qq : q ≠ k := fun h => nq (h.symm ▸ hk)
      dsimp only
      rw [parallel pq ik pp qq]
  rcases uphill o e with u|u
  · exact up a b ha hb u
  · exact (up b a hb ha u).flip

lemma Screen.root (o : O) (s : Strategy) (t : ℕ) (sub : burn s t ⊆ pool)
    (ha : a ∈ burn s t) : Screen o pool a origin := by
  induction t generalizing a with
  | zero =>
    have eq : a = origin := mem_singleton.mp ha
    subst a
    exact Screen.zero .. 
  | succ t ih =>
    have sub' := (burn_mono s (Nat.le_succ t)).trans sub
    rw [burn_step] at ha
    rcases mem_union.mp ha with old|new
    · exact ih sub' old
    obtain ⟨v,hv,e⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
    have inc : a ∈ burn s (t+1) := by rw [burn_step]; exact mem_union_right _ new
    exact (edge o (sub inc) (sub' hv) (reverse_nbr e)).add (ih sub' hv)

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

lemma Wind.win (h : Wind o w R pool c C) (g : room o w R v) (cv : C v = above o w v) :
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

lemma Wind.advance (h : Wind o w R pool c C) (gu : room o w R u) (gv : room o w R v)
    (e : v ∈ nbrs u) (nu : u ∉ pool) (nv : v ∉ pool) (cu : C u = above o w u) :
    C v = above o w v := by
  rcases uphill o e with k|k
  · have z := h.edge u v k nu nv
    have b := above_jump k gv (fun he => nu (he.symm ▸ h.first))
    have l := finish_mark h.far gv
    omega
  · have z := h.edge v u k nv nu
    have b := above_jump k gu (fun he => nv (he.symm ▸ h.first))
    have l := finish_mark h.far gu
    omega
variable {s : Strategy} {t n : ℕ}

def stakes (o : O) (w : ℤ) (s : Strategy) (t : ℕ) :=
  insert (top o w) (insert (peakA o w) (burn s t))

lemma connected (tip : fresh s t (peakA o w)) (far : c ∈ burn s t) :
    Screen o (stakes o w s t) (top o w) c := by
  have sub : burn s t ⊆ stakes o w s t := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have ai : top o w ∈ stakes o w s t := mem_insert_self ..
  have bi : peakA o w ∈ stakes o w s t := mem_insert_of_mem (mem_insert_self ..)
  have ab : peakA o w ∈ nbrs (top o w) := by
    simp [nbrs,peakA,top,A,B]
    omega
  have e1 := Screen.edge o ai bi ab
  obtain ⟨h,n⟩ := tip
  rw [burn_step] at h
  obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp h).resolve_left n)).1
  have e2 := Screen.edge o bi (sub hp) (reverse_nbr e)
  exact ((e1.add e2).add (Screen.root o s t sub hp)).add (Screen.root o s t sub far).flip

def rowWave (s : Strategy) (t : ℕ) (o : O) (w R : ℤ) :=
  ∀ v, fresh s t v →
    ∃ x y, v = A o x y ∧ -R ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ w-2 ∧
    (y = w-2 → x = 0) ∧
    ∀ z, A o z y ∈ burn s t → z ≤ x

lemma WaveStart (_hw : 2 ≤ w) (hr : 0 ≤ R) (h : Wind o w R (stakes o w s t) c C)
    (f : rowWave s t o w R) (hv : fresh s t v) :
    cage o w R v ∧ clock o R 0 v ∧ C v = above o w v := by
  obtain ⟨i,k,e,d,g,a,b,r,m⟩ := f _ hv
  subst v
  refine ⟨by simp [cage,lo]; omega, by simp [clock]; omega,?_⟩
  have eq : C (A o i k) = 0 := by
    apply h.clear
    intro p hp he
    simp only [stakes,mem_insert] at hp
    rcases hp with rfl|rfl|hp
    · simp [level,top] at he
      omega
    · simp [level,peakA] at he
      simp [peakA]
      omega
    · rcases types o p with jp|jp
      · have e : p = A o (ex o p) k := by
          apply same (o:=o)
          · simpa [level] using he.symm
          · simp
        have rr := m (ex o p) (by rw [←e]; exact hp)
        simpa using rr
      · rw [jp] at he
        simp [level] at he
        omega
  rw [eq]
  simp only [above,level,exA,syA,bitA]
  split <;> omega

lemma Wind.tip_jump (h : Wind o w R pool c C) (e : v ∈ nbrs (peakA o w)) :
    C v = above o w v := by
  unfold peakA at e
  rcases atA e with rfl|rfl|rfl <;>
    rw [h.east (by simp)] <;> simp only [above,level,exB,syB,bitB] <;>
    split <;> omega
lemma frame {n : ℕ} (rows : rowWave s t o w R) (h : fresh (turn s t o w R) (t+n) v)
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
lemma wave_held (hw : 2 ≤ w) (hr : 0 ≤ R) (h : Wind o w R (stakes o w s t) c C)
    (tip : fresh s t (peakA o w)) (f : rowWave s t o w R)
    (hv : fresh (turn s t o w R) (t+n) v) :
    cage o w R v ∧ clock o R n v ∧ C v = above o w v := by
  induction n generalizing v with
  | zero =>
    have c0 := copy s o w R (show t ≤ t+1 by omega)
    have c1 := copy s o w R (show t+1 ≤ t+1 by omega)
    simp only [Nat.add_zero,fresh,burn,c0,c1] at hv
    exact WaveStart hw hr h f hv
  | succ n ih =>
    obtain ⟨p,live,e⟩ := prior hv
    obtain ⟨u,k,i⟩ := ih live
    have av := prior_avoid hv
    simp only [Nat.cast_succ] at av ⊢
    obtain ⟨roomv,cv⟩ := brace hw hr u k e av
    have eq : C v = above o w v := by
      by_cases special : p = peakA o w
      · subst p
        exact h.tip_jump e
      exact h.advance ⟨u.1, fun c => (u.2 c.le).1⟩ roomv e
        (frame f live tip (Or.inr special)) (frame f hv tip (Or.inl (by omega))) i
    exact ⟨h.win roomv eq,cv,eq⟩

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

lemma areaBound (hw : 2 ≤ w) (hr : 0 ≤ R) (h : Wind o w R pool c C)
    (K : ℤ) (large : w ≤ K) (high : ∀ v ∈ pool, sy o v ≤ K)
    (a : cage o w R v) (b : C v = above o w v) :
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

theorem cap_rows (hw : 2 ≤ w) (hr : 0 ≤ R) (rows : rowWave s t o w R)
    (tip : fresh s t (peakA o w)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (deep : ex o c + sy o c - bit c ≤ -8*w-3*R) :
    ∃ n, Contained (play (turn s t o w R) n) := by
  obtain ⟨C,zero,edge⟩ := connected tip anchor
  have h : Wind o w R (stakes o w s t) c C := by
    refine ⟨deep,?_,mem_insert_self ..,edge,zero⟩
    intro p m
    simp only [stakes,mem_insert] at m
    rcases m with rfl|rfl|a
    · simp [top]
    · simp [peakA]
    exact back _ a
  obtain ⟨K,b0,b1⟩ := labelBound o (stakes o w s t) w
  apply stop_by_bound _ (burn s t ∪ region o K R) t
  intro n
  induction n with
  | zero =>
    simp only [Nat.add_zero,burn,copy s o w R (show t ≤ t+1 by omega)]
    exact subset_union_left
  | succ k ih =>
    intro v hv
    by_cases g : v ∈ burn (turn s t o w R) (t+k)
    · exact ih g
    have f : fresh (turn s t o w R) (t+k) v := ⟨hv,g⟩
    obtain ⟨a,_,e⟩ := wave_held hw hr h tip rows f
    exact mem_union_right _ (areaBound hw hr h K b0 b1 a e)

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

def impossible := ∀ r : Strategy, ∀ k : ℕ, ¬ Contained (play r k)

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

## StripCredit.lean

```lean
import StripAdd
import Capital45

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {x y z d W H N m P D : ℤ} {u v : V}
variable {s : Strategy} {n t Q K : ℕ}

lemma recordCrossNeg47 (left : 2*d < uClock o origin)
    (goal : v ∈ burn s n) (right : uClock o v ≤ 2*d) :
    ∃ (z : ℤ) (m : ℕ), A o z (z-d) ∈ burn s m ∧ m ≤ n ∧
      (m:ℤ) + 2*d - uClock o v ≤ n := by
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
        · simp [uClock]; omega
      · simp [uClock] at eq
        omega
    rw [burn_step] at goal
    rcases mem_union.mp goal with old|new
    · obtain ⟨z,m,g,a,b⟩ := ih old right
      exact ⟨z,m,g,by omega,by omega⟩
    obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
    obtain ⟨i,j,k⟩ := recordStep o (reverse_nbr e)
    obtain ⟨z,m,g,a,b⟩ := ih hp (by omega)
    exact ⟨z,m,g,by omega,by omega⟩


noncomputable def positiveDebt47 (s : Strategy) (Q K : ℕ) (o : O) :=
  (debt s Q K o).filter fun d => 0 < d

lemma countPositive47 (neg : impossible) (source : ex o origin = 0)
    (width : span s K o W) (hw : 0 ≤ W) (splitAt : (Q:ℤ)+2*W+2 = K)
    (goal : v ∈ burn s K) (high : 2*N ≤ xClock o v)
    (pc : 15*W+16 ≤ P)
    (right : ∀ t : ℕ, 2*P ≤ (t:ℤ)+1 → t+1 ≤ K → ∀ x y, fresh s t (A o x y) → 0 < x-y)
    (rate : ∀ t : ℕ, ∀ p ∈ burn s t, xClock o p ≤ t) :
    (N-W-P).toNat ≤ (positiveDebt47 s Q K o).card * (W+1).toNat := by
  classical
  let J := Icc P (N-W-1)
  let Vals := positiveDebt47 s Q K o ×ˢ Icc (0:ℤ) W
  have all : ∀ m ∈ J, ∃ p ∈ Vals, pays s o m p := by
    intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    obtain ⟨k,d,dt⟩ := atDate source (show 0 < m by omega) goal (by omega)
    obtain ⟨z,a,y,b,f⟩ := debtAt neg source width hw (by omega) d (show k+1 ≤ Q by omega) (by omega)
    obtain ⟨u,fu⟩ := d.2.2
    have l := rate _ _ fu.1
    simp only [xClock,exA,bitA] at l
    have pos := right k (by omega) (by omega) _ _ f
    exact ⟨(z,y),mem_product.mpr ⟨mem_filter.mpr ⟨a,by omega⟩,b⟩,k,d,f⟩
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
  rw [show N-W-1+1-P=N-W-P by omega,sub_zero] at card
  exact card

lemma costsHeld47 (width : span s K o W) (time : (Q:ℤ)+2*W+2 ≤ K) (hw : 0 ≤ W)
    {I : Finset ℤ} (regular : ∀ d ∈ I, active s Q o d) :
    2 * I.card + (positiveDebt47 s Q K o).card ≤ (walls s K).card := by
  classical
  let D := positiveDebt47 s Q K o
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
      have h' : i ∈ debt s Q K o ∧ 0 < i := mem_filter.mp h
      have g : active s Q o i ∧ (i ≤ 0 ∨ ¬ intact s Q K o i) := (mem_filter.mp h'.1).2
      by_cases a : i ∈ I
      · rw [if_pos a]
        exact interiorCost width time hw (g.2.resolve_left (not_le.mpr h'.2))
      · rw [if_neg a]
        have g1 := outsideCost width time hw g.1
        omega
    · rw [if_neg h]
      by_cases a : i ∈ I
      · rw [if_pos a]
        exact outsideCost width time hw (regular i a)
      · simp [a]
  have ii : S ∩ I = I := inter_eq_right.mpr subset_union_left
  have dd : S ∩ D = D := inter_eq_right.mpr subset_union_right
  rw [sum_add_distrib, ← card_biUnion dis, ← sum_filter, ← sum_filter, filter_mem_eq_inter,
      filter_mem_eq_inter, ii, dd] at estimate
  have lim := estimate.trans (card_le_card sub)
  simpa [D,mul_comm] using lim

lemma debtBudget47 {U : ℤ} (wu : W ≤ U) (width : span s K o W) (hw : 0 ≤ W) (splitAt : (Q:ℤ)+2*W+2 = K)
    (right : v ∈ burn s K) (hi : 2*N-2*W ≤ uClock o v)
    (left : u ∈ burn s K) (lo : uClock o u ≤ -2*D+2)
    (orig : -2*W < uClock o origin ∧ uClock o origin ≤ 0)
    (bound : ((walls s K).card:ℤ) ≤ 2*N+2*D+3*U+1) :
    (positiveDebt47 s Q K o).card ≤ (11*U+5).toNat := by
  let Ip := Icc (1:ℤ) (N-2*W-1)
  let Im := Icc (-D+W+2) (-W)
  have dis : Disjoint Ip Im := by
    apply disjoint_left.mpr
    intro d hp hm
    have a := mem_Icc.mp hp
    have b := mem_Icc.mp hm
    omega
  have regular : ∀ d ∈ Ip ∪ Im, active s Q o d := by
    intro d hd
    rcases mem_union.mp hd with a|b
    · have coord := mem_Icc.mp a
      obtain ⟨z,n,hz,_,_,r,_⟩ := recordCross (d:=d)
        (show uClock o origin < 2*d by omega) right (by omega)
      exact ⟨z,burn_mono s (by omega) hz⟩
    · have coord := mem_Icc.mp b
      obtain ⟨z,n,hz,_,r⟩ := recordCrossNeg47 (d:=d)
        (show 2*d < uClock o origin by omega) left (by omega)
      exact ⟨z,burn_mono s (by omega) hz⟩
  have cost := costsHeld47 width splitAt.le hw regular
  rw [card_union_of_disjoint dis] at cost
  simp only [Ip,Im,Int.card_Icc] at cost
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front

theorem held_limit47 {s : Strategy} {K W U m₀ : ℕ} (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (wu : W ≤ U)
    (bounds : ((walls s K).card:ℤ) ≤ H s K 0 + H s K 3 + 3*(U:ℤ)+2)
    (rise : ∀ t, m₀ ≤ t → t ≤ K → ∀ x ∈ burn s t,
      (∀ j < t, x ∉ burn s j) → 2*(W:ℤ)+2 ≤ height 0 x) :
    H s K 0 ≤ (m₀:ℤ) + (22*(U:ℤ)+65)*((W:ℤ)+2) := by
  by_cases small : (K:ℤ) < 2*((W:ℤ)+1)+2
  · linarith only [height_rate s K 0,small,show (0:ℤ) ≤ W by omega,
      show (0:ℤ) ≤ m₀ by omega,show (0:ℤ) ≤ U by omega,
      show (0:ℤ) ≤ (U:ℤ)*W by exact mul_nonneg (by omega) (by omega)]
  let N : ℤ := H s K 0 / 2
  let D : ℤ := H s K 3 / 2
  let P : ℤ := 15*((W:ℤ)+1)+16+((m₀:ℤ)+1)/2
  let Q := ((K:ℤ)-2*((W:ℤ)+1)-2).toNat
  have splitAt : (Q:ℤ)+2*((W:ℤ)+1)+2 = K := by unfold Q; omega
  have nlo : 2*N ≤ H s K 0 := by unfold N; omega
  have dlo : 2*D ≤ H s K 3 := by unfold D; omega
  have nup : H s K 0 ≤ 2*N+1 := by unfold N; omega
  have dup : H s K 3 ≤ 2*D+1 := by unfold D; omega
  have pl : (m₀:ℤ) ≤ 2*P := by unfold P; omega
  have pu : 2*P ≤ 30*(W:ℤ)+63+(m₀:ℤ) := by unfold P; omega
  let o : Curl.O := (0,M s K 2)
  have orig : Curl.ex o origin = 0 := rfl
  have syBound : ∀ v ∈ burn s K, 0 ≤ Curl.sy o v ∧ Curl.sy o v ≤ (W:ℤ)+bit v := by
    intro v hv
    have za : Z v ≤ M s K 2 := peak_lb (value 2) hv
    have zb : -Z v ≤ M s K 5 := peak_lb (value 5) hv
    have zbit := (side 2 v).2
    have h : Curl.sy o v = M s K 2 - Z v + bit v := by
      simp [Curl.sy,Curl.ex,o,X,Y,Z]
      omega
    rw [h]
    omega
  have band : Curl.span s K o ((W:ℤ)+1) := by
    intro v hv
    have h := syBound v hv
    have zbit := (side 2 v).2
    omega
  have clock : ∀ x, Curl.xClock o x = height 0 x := by
    intro x
    simp [Curl.xClock,o,Curl.ex,height,sgn,value,X]
  have rate : ∀ t : ℕ, ∀ p ∈ burn s t, Curl.xClock o p ≤ t := by
    intro t p h
    rw [clock]
    exact (peak_lb (height 0) h).trans (height_rate s t 0)
  obtain ⟨p,hp,ep⟩ := peak_witness (height 0) s K
  obtain ⟨q,hq,eq⟩ := peak_witness (height 3) s K
  have high : 2*N ≤ Curl.xClock o p := by rw [clock,ep]; exact nlo
  have hi : 2*N - 2*((W:ℤ)+1) ≤ Curl.uClock o p := by
    have a := band _ hp
    have b := (side 2 p).2
    unfold Curl.xClock at high
    unfold Curl.uClock
    omega
  have lo : Curl.uClock o q ≤ -2*D+2 := by
    have h : 2*D ≤ height 3 q := by rw [eq]; exact dlo
    have a := band _ hq
    have b := (side 2 q).2
    have m : height 3 q = -2*Curl.ex o q + bit q := by
      simp [o,Curl.ex,height,sgn,value,X]
    unfold Curl.uClock
    omega
  have src : -2*((W:ℤ)+1) < Curl.uClock o origin ∧ Curl.uClock o origin ≤ 0 := by
    have a := syBound _ (origin_burn s K)
    have b : bit origin = 0 := rfl
    unfold Curl.uClock
    omega
  have right : ∀ t : ℕ, 2*P ≤ (t:ℤ)+1 → t+1 ≤ K →
      ∀ x y, Curl.fresh s t (Curl.A o x y) → 0 < x-y := by
    intro t hl hu x y f
    have a := rise (t+1) (by omega) hu _ f.1
      (fun j hj h => f.2 (burn_mono s (show j ≤ t by omega) h))
    rw [← clock] at a
    have b := syBound _ (burn_mono s hu f.1)
    simp only [Curl.xClock,Curl.exA,Curl.bitA,Curl.syA] at a b
    omega
  have count := Curl.countPositive47 neg orig band (by omega) splitAt hp high
    (show 15*((W:ℤ)+1)+16 ≤ P by unfold P; omega) right rate
  have budget := Curl.debtBudget47 (show (W:ℤ)+1 ≤ (U:ℤ)+1 by omega) band (by omega) splitAt hp hi hq lo src (by omega)
  have zz := Int.ofNat_le.mpr (count.trans (Nat.mul_le_mul_right _ budget))
  simp only [Int.natCast_mul] at zz
  rw [show ((11*((U:ℤ)+1)+5).toNat:ℤ)=11*U+16 by omega,
      show (((W:ℤ)+1+1).toNat:ℤ)=(W:ℤ)+2 by omega] at zz
  have nle : N-((W:ℤ)+1)-P ≤ (11*(U:ℤ)+16)*((W:ℤ)+2) := by omega
  linarith only [nle,nup,pu,show (0:ℤ) ≤ W by omega]

open Finset

/-- Keep only requests that are adjacent to the fire by the cutoff. -/
def trim47 (s : Strategy) (K : ℕ) : Strategy := fun t _ _ =>
  let y := s t (burn s t) (walls s t)
  if y ∈ seen s K then y else origin

theorem trim_preserves47 (s : Strategy) (K t : ℕ) (h : t ≤ K) :
    burn (trim47 s K) t = burn s t ∧ walls (trim47 s K) t = walls s t ∩ seen s K := by
  induction t with
  | zero =>
    exact ⟨rfl,(empty_inter _).symm⟩
  | succ t ih =>
    obtain ⟨e,u⟩ := ih (by omega)
    have w : walls (trim47 s K) (t+1) = walls s (t+1) ∩ seen s K := by
      rw [wall_step,wall_step,e,u]
      by_cases a : s t (burn s t) (walls s t) ∈ seen s K <;>
        by_cases b : s t (burn s t) (walls s t) ∈ burn s t <;>
        ext x <;> by_cases c : x = s t (burn s t) (walls s t)
      all_goals first | (subst x; simp [trim47,origin_burn,a,b]) |
        (simp [trim47,origin_burn,a,b,c])
    refine ⟨?_,w⟩
    rw [burn_step,burn_step,w,e]
    congr 1
    ext x
    simp only [mem_sdiff,mem_inter]
    refine ⟨fun g => ⟨g.1,fun hx => g.2 ⟨hx,?_⟩⟩,
      fun g => ⟨g.1,fun hx => g.2 hx.1⟩⟩
    obtain ⟨y,m,p⟩ := mem_biUnion.mp g.1
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨y,burn_mono s (by omega) m,p⟩,
      walls_mono s (by omega) hx⟩

theorem seen_price47 {s : Strategy} {K W U : ℕ} (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (wu : W ≤ U)
    (creditCap : credit s K univ ≤ (U:ℤ)) :
    ((seen s K).card:ℤ) ≤ H s K 0 + H s K 3 + 3*(U:ℤ)+2 := by
  have m := mass_upper45 s K
  have g := Geom.transverse42 (earlier_band44 width le_rfl)
  have ⟨a,b,c,d⟩ := shape43 s K
  unfold credit at creditCap
  unfold high at m
  rw [six] at m
  omega

theorem stop_limit47 {s : Strategy} {K W U m₀ : ℕ} (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (wu : W ≤ U)
    (creditCap : credit s K univ ≤ (U:ℤ))
    (rise : ∀ t, m₀ ≤ t → t ≤ K → ∀ x ∈ burn s t,
      (∀ j < t, x ∉ burn s j) → 2*(W:ℤ)+2 ≤ height 0 x) :
    H s K 0 ≤ (m₀:ℤ) + (22*(U:ℤ)+65)*((W:ℤ)+2) := by
  obtain ⟨e,w⟩ := trim_preserves47 s K K le_rfl
  have peak' (f : V → ℤ) : peak f (trim47 s K) K = peak f s K := by
    apply le_antisymm <;> apply peak_le
    · intro v h
      rw [e] at h
      exact peak_lb f h
    intro v h
    rw [← e] at h
    exact peak_lb f h
  have h0 : H (trim47 s K) K 0 = H s K 0 := peak' (height 0)
  have h3 : H (trim47 s K) K 3 = H s K 3 := peak' (height 3)
  have m2 : M (trim47 s K) K 2 = M s K 2 := peak' (value 2)
  have m5 : M (trim47 s K) K 5 = M s K 5 := peak' (value 5)
  rw [← h0]
  apply held_limit47 (W:=W) neg (by rw [m2,m5]; exact width) wu
  · rw [w,h0,h3]
    have a := seen_price47 width wu creditCap
    have b := card_le_card (show walls s K ∩ seen s K ⊆ seen s K from inter_subset_right)
    omega
  intro t l r v h a
  rw [(trim_preserves47 s K t r).1] at h
  exact rise t l r _ h (fun j hj => by rw [← (trim_preserves47 s K j (by omega)).1]; exact a _ hj)

#print axioms stop_limit47
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Horizon47.lean

```lean
import Quick47
import StripCredit

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Geom Deadlines
variable {s : Strategy} {K W U D' : ℕ}

theorem mirror47 (s : Strategy) (t : ℕ) :
    H (reflected41 s) t 0 = H s t 1 ∧ H (reflected41 s) t 3 = H s t 4 ∧
    M (reflected41 s) t 2 = M s t 2 ∧ M (reflected41 s) t 5 = M s t 5 := by
  refine ⟨refl_peak41 _ _ _ _ (fun _ => rfl),refl_peak41 _ _ _ _ (fun _ => rfl),
    refl_peak41 _ _ _ _ ?_,refl_peak41 _ _ _ _ ?_⟩ <;>
    intro v <;> simp [value,Z,X,Y,bit,reflect41,add_comm]

theorem mirror_fresh47 {t : ℕ} {x : V}
    (fresh : x ∈ burn (reflected41 s) t) (first : ∀ j < t, x ∉ burn (reflected41 s) j) :
    reflect41 x ∈ burn s t ∧ ∀ j < t, reflect41 x ∉ burn s j := by
  have iff' (j : ℕ) : x ∈ burn (reflected41 s) j ↔ reflect41 x ∈ burn s j := by
    rw [(refl_play41 s j).1]
    exact refl_mem41 (reflect41 x) _
  exact ⟨(iff' t).mp fresh,fun j h e => first j h ((iff' j).mpr e)⟩


theorem global47 {t : ℕ} {x : V} (tk : t ≤ K) (fresh : x ∈ burn s t)
    (first : ∀ j < t, x ∉ burn s j) : Arrives41 (burn s K) t x :=
  ⟨by rw [inside_game s tk];exact fresh,by
    intro j h
    rw [inside_game s (h.le.trans tk)]
    exact first j h⟩

theorem latest47 (s : Strategy) (neg : Curl.impossible) (k : 0 < K) :
    ∃ x, Arrives41 (burn s K) K x := by
  cases K with
  | zero => omega
  | succ j =>
    have g := strict_growth (neg s (j+1))
    have found : ∃ x ∈ burn s (j+1), x ∉ burn s j := by
      by_contra! none
      have u := card_le_card (show burn s (j+1) ⊆ burn s j from fun x h => none x h)
      omega
    obtain ⟨x,h,n⟩ := found
    exact ⟨x,global47 le_rfl h (fun r l a => n (burn_mono s (by omega : r ≤ j) a))⟩

theorem speed_bound47 (neg : Curl.impossible) (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (wu : W ≤ U) (cap : credit s K univ ≤ (U:ℤ)) (fast : away47 s K W U)
    (late : cutoff47 W U ≤ K) {x : V} (a : Arrives41 (burn s K) K x) :
    |height 0 x| ≤ (cutoff47 W U:ℤ)+(22*(U:ℤ)+65)*((W:ℤ)+2)+2*U := by
  have wide : M s K 2 + M s K 5 ≤ (U:ℤ) := by omega
  have h : x ∈ burn s K := by have := a.1;rwa [inside_game s le_rfl] at this
  rcases one_way47 wide fast late with left|right
  · have lead := stop_limit47 (m₀:=cutoff47 W U) neg width wu cap (by
      intro t lo hi v hit fresh
      have := left t lo hi v (global47 hi hit fresh)
      omega)
    have pos := left K late le_rfl x a
    have lo : height 0 x ≤ H s K 0 := peak_lb _ h
    rw [abs_of_nonneg (show 0≤height 0 x by omega)]
    omega
  obtain ⟨h₀,_,m₂,m₅⟩ := mirror47 s K
  have axis : ∀ y ∈ burn s K, -height 0 y ≤ height 1 y + 2*W := by
    intro y hy
    have zz : Z y ≤ M s K 2 := peak_lb (value 2) hy
    have p := nonneg s K 5
    simp [height,value,sgn,Z] at zz ⊢
    omega
  have lead := stop_limit47 (m₀:=cutoff47 W U) (s:=reflected41 s) (K:=K) (W:=W) (U:=U) neg 
      (by rw [m₂,m₅];exact width) wu (by rw [refl_credit45];exact cap) (by
        intro t lo hi v hit fresh
        obtain ⟨u,f⟩ := mirror_fresh47 hit fresh
        have lower := right t lo hi _ (global47 hi u f)
        have z := axis _ (burn_mono s hi u)
        change 2*(W:ℤ)+2 ≤ height 1 (reflect41 v)
        omega)
  rw [h₀] at lead
  have negx := right K late le_rfl x a
  have lo : height 1 x ≤ H s K 1 := peak_lb _ h
  have g := axis x h
  rw [abs_of_nonpos (show height 0 x ≤ 0 by omega)]
  omega

/-- Finite width and finite global credit bound elapsed time bilinearly. -/
theorem credit_strip47 (neg : Curl.impossible) (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (wu : W ≤ U) (cap : credit s K univ ≤ (U:ℤ)) :
    K ≤ 316*W*U+402*W+288*U+456 := by
  by_cases late : cutoff47 W U ≤ K
  · have first := (cutoff_late47 W U).trans late
    obtain ⟨x,a⟩ := latest47 s neg (by omega : 0<K)
    have fast := path_speed47 width wu cap
    have limit := speed_bound47 neg width wu cap fast late a
    have key := fast K first le_rfl x a
    let B : ℤ := (cutoff47 W U:ℤ)+(22*(U:ℤ)+65)*((W:ℤ)+2)+32*U+30
    have l : |height 0 x| + 30*U + 30 ≤ B := by unfold B;omega
    have z := key.trans (mul_le_mul_of_nonneg_left l (show 0≤2*(W:ℤ)+1 by omega))
    have short : (K:ℤ) ≤ 2*B := by
      apply le_of_mul_le_mul_left _ (show 0 < (W:ℤ)+1 by omega)
      nlinarith only [z,show 0≤B by have :=abs_nonneg (height 0 x);omega]
    have eq : 2*B=316*(W:ℤ)*U + 402*W + 288*U + 456 := by
      unfold B cutoff47
      push_cast
      ring
    rw [eq] at short
    exact_mod_cast short
  unfold cutoff47 at late
  nlinarith [Nat.zero_le (W*U)]

/- Terminal height alone suffices. No restrictions on the intervening
moving sets are needed. A fixed-width strip loses height linearly. -/
set_option maxRecDepth 6000 in
theorem horizon_strip47 (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (height' : 2*(K:ℤ) ≤ high s K + D') :
    K ≤ 3160*W^2+6444*W+3338+(316*W+288)*D' := by
  by_cases late : 2*W+2 ≤ K
  · obtain ⟨T,tk,g,_,cap,_,_⟩ := tail45 width height' late
    have v := credit_strip47 neg (earlier_width44 width tk)
      (show W≤budget45 W D' by unfold budget45;omega) cap
    have e : 316*W*budget45 W D'+402*W+288*budget45 W D'+456+2*W+2 =
        3160*W^2+6444*W+3338+(316*W+288)*D' := by
      unfold budget45
      ring
    omega
  omega

theorem finite_strip47 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (height' : 2*(K:ℤ) ≤ high s K + D')
    (long : 3160*W^2+6444*W+3338+(316*W+288)*D' < K) :
    ∃ q : Strategy, ∃ t, Contained (play q t) := by
  by_contra! neg
  exact (not_le_of_gt long) (horizon_strip47 neg width height')

#print axioms credit_strip47
#print axioms horizon_strip47
#print axioms finite_strip47
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Orbit47.lean

```lean
import SplitProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

/-- A third-turn rotation of the lattice about the origin. -/
def spin47 (x : V) : V := (Y x,-Z x,x.2.2)

theorem cycle47 (v : V) : spin47 (spin47 (spin47 v)) = v := by
  rcases v with ⟨i,j,e⟩
  simp [spin47,Z,X,Y,bit]
  omega

theorem spin_inj47 : Function.Injective spin47 := by
  intro u v e
  rw [← cycle47 u,← cycle47 v,e]

theorem spin_mem47 (v : V) (A : Finset V) :
    spin47 v ∈ A.image spin47 ↔ v ∈ A := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨x,m,e⟩ := mem_image.mp h
  exact spin_inj47 e ▸ m

theorem spin_image47 (A : Finset V) :
    (A.image spin47).image (spin47 ∘ spin47) = A := by
  rw [image_image]
  have eq : (spin47 ∘ spin47) ∘ spin47 = id := funext cycle47
  rw [eq,image_id]

theorem spin_nbr47 (x : V) : (nbrs x).image spin47 = nbrs (spin47 x) := by
  rcases x with ⟨i,j,b⟩
  fin_cases b <;> simp [nbrs,spin47,Z,X,Y,bit] <;>
    ext v <;> simp only [mem_insert,mem_singleton] <;>
    rcases v with ⟨p,q,c⟩ <;> simp only [Prod.mk.injEq] <;> omega

def rotated47 (s : Strategy) : Strategy :=
  fun n b p => spin47 (s n (b.image (spin47 ∘ spin47)) (p.image (spin47 ∘ spin47)))

theorem spin_play47 (s : Strategy) (t : ℕ) :
    burn (rotated47 s) t = (burn s t).image spin47 ∧
    walls (rotated47 s) t = (walls s t).image spin47 := by
  induction t with
  | zero => simp [burn,walls,play,spin47,Z,X,Y,bit]
  | succ t ih =>
    have w : walls (rotated47 s) (t+1) = (walls s (t+1)).image spin47 := by
      rw [wall_step,wall_step,ih.1,ih.2]
      simp only [rotated47,spin_image47,spin_mem47]
      split <;> simp
    refine ⟨?_,w⟩
    rw [burn_step,burn_step,w,ih.1]
    ext v
    let x := spin47 (spin47 v)
    have eq : spin47 x = v := cycle47 _
    rw [← eq,spin_mem47,mem_union,mem_union,mem_sdiff,mem_sdiff,spin_mem47,spin_mem47]
    simp only [mem_biUnion,mem_image]
    constructor
    · rintro (h|⟨⟨y,⟨u,m,rfl⟩,e⟩,out⟩)
      · exact Or.inl h
      · rw [← spin_nbr47,spin_mem47] at e
        exact Or.inr ⟨⟨u,m,e⟩,out⟩
    · rintro (h|⟨⟨u,m,e⟩,out⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨spin47 u,⟨u,m,rfl⟩,by rw [← spin_nbr47,spin_mem47];exact e⟩,out⟩

theorem spin_peak47 (s : Strategy) (t : ℕ) (f g : V → ℤ)
    (rel : ∀ v, f (spin47 v) = g v) :
    peak f (rotated47 s) t = peak g s t := by
  apply le_antisymm
  · apply peak_le
    intro v m
    rw [(spin_play47 s t).1] at m
    obtain ⟨u,p,rfl⟩ := mem_image.mp m
    rw [rel]
    exact peak_lb _ p
  · apply peak_le
    intro v m
    rw [← rel]
    apply peak_lb
    rw [(spin_play47 s t).1]
    exact mem_image_of_mem _ m

def axis47 (d : D) : D :=
  if d=0 then 1 else if d=1 then 2 else if d=2 then 0 else
  if d=3 then 4 else if d=4 then 5 else 3

theorem spin_value47 (d : D) (x : V) : value d (spin47 x) = value (axis47 d) x := by
  fin_cases d <;> simp [axis47,value,spin47,Z,X,Y,bit] <;> omega

theorem spin_M47 (s : Strategy) (t : ℕ) (d : D) :
    M (rotated47 s) t d = M s t (axis47 d) := spin_peak47 s t _ _ (spin_value47 d)

theorem spin_height47 (d : D) (v : V) :
    height d (spin47 v) = height (axis47 d) v := by
  have h : sgn d = sgn (axis47 d) := by fin_cases d <;> decide
  unfold height
  rw [spin_value47,h]
  rfl

theorem spin_past47 (A : Finset V) (v : V) (d : D) :
    past (A.image spin47) d (spin47 v) ↔ past A (axis47 d) v := by
  constructor
  · intro h y m
    have p := h _ (mem_image_of_mem spin47 m)
    rwa [spin_height47,spin_height47] at p
  · intro h x m
    obtain ⟨y,g,rfl⟩ := mem_image.mp m
    rw [spin_height47,spin_height47]
    exact h _ g

theorem spin_front47 (s : Strategy) (t : ℕ) :
    front (rotated47 s) t univ = (front s t univ).image spin47 := by
  unfold front
  rw [(spin_play47 s (t+1)).1,(spin_play47 s t).1]
  ext v
  let x := spin47 (spin47 v)
  have eq : spin47 x = v := cycle47 _
  rw [←eq,spin_mem47,mem_filter,mem_filter,spin_mem47]
  constructor
  · rintro ⟨m,d,_,p⟩
    exact ⟨m,axis47 d,mem_univ _,(spin_past47 _ _ _).mp p⟩
  · rintro ⟨m,d,_,p⟩
    have e : axis47 (axis47 (axis47 d)) = d := by fin_cases d <;> decide
    exact ⟨m,axis47 (axis47 d),mem_univ _,(spin_past47 _ _ _).mpr (by rw [e];exact p)⟩

theorem spin_seen47 (s : Strategy) (t : ℕ) :
    seen (rotated47 s) t = (seen s t).image spin47 := by
  unfold seen
  rw [(spin_play47 s t).1,(spin_play47 s (t+1)).2]
  ext v
  let x := spin47 (spin47 v)
  have eq : spin47 x = v := cycle47 _
  rw [←eq,spin_mem47,mem_inter,mem_inter,spin_mem47]
  simp only [mem_biUnion,mem_image]
  constructor
  · rintro ⟨⟨y,⟨u,m,rfl⟩,h⟩,g⟩
    rw [← spin_nbr47,spin_mem47] at h
    exact ⟨⟨u,m,h⟩,g⟩
  · rintro ⟨⟨u,m,h⟩,g⟩
    exact ⟨⟨spin47 u,⟨u,m,rfl⟩,by rw [← spin_nbr47,spin_mem47];exact h⟩,g⟩

theorem spin_credit47 (s : Strategy) (t : ℕ) :
    credit (rotated47 s) t univ = credit s t univ := by
  have m : mass (rotated47 s) t univ = mass s t univ := by
    unfold mass
    rw [six,six]
    simp only [spin_M47]
    change M s t 1 + M s t 2 + M s t 0 + M s t 4 + M s t 5 + M s t 3 = _
    ring
  unfold credit
  rw [m,spin_front47,spin_seen47,card_image_of_injective _ spin_inj47,
    card_image_of_injective _ spin_inj47]

theorem spin_H47 (s : Strategy) (t : ℕ) (d : D) :
    H (rotated47 s) t d = H s t (axis47 d) := spin_peak47 s t _ _ (spin_height47 d)

theorem spin_high47 (s : Strategy) (t : ℕ) :
    high (rotated47 s) t = high s t := by
  unfold high
  rw [six,six]
  simp only [spin_H47]
  change H s t 1 + H s t 2 + H s t 0 + H s t 4 + H s t 5 + H s t 3 = _
  ring

/-- Put any chosen axis in the transverse position, preserving all
total heights, global credit and the number of movers at every date. -/
theorem change_axis47 (s : Strategy) (d : D) :
    ∃ q : Strategy, (∀ t, high q t = high s t) ∧
      (∀ t, credit q t univ = credit s t univ) ∧
      (∀ t, (moves q t).card = (moves s t).card) ∧
      (∀ t, M q t 2 + M q t 5 = M s t d + M s t (opp d)) := by
  suffices h : ∃ q : Strategy, (∀ t, high q t = high s t) ∧
      (∀ t, credit q t univ = credit s t univ) ∧
      (∀ t, M q t 2 + M q t 5 = M s t d + M s t (opp d)) by
    obtain ⟨q,p,c,e⟩ := h
    refine ⟨q,p,c,?_,e⟩
    intro t
    have x := high_step q t
    have y := high_step s t
    rw [p,p] at x
    omega
  fin_cases d
  · refine ⟨rotated47 s,spin_high47 s,spin_credit47 s,fun t => ?_⟩
    rw [spin_M47,spin_M47]
    rfl
  · refine ⟨rotated47 (rotated47 s),fun t => by rw [spin_high47,spin_high47],
      fun t => by rw [spin_credit47,spin_credit47],fun t => ?_⟩
    simp only [spin_M47]
    rfl
  · exact ⟨s,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · refine ⟨rotated47 s,spin_high47 s,spin_credit47 s,fun t => ?_⟩
    rw [spin_M47,spin_M47,add_comm]
    rfl
  · refine ⟨rotated47 (rotated47 s),fun t => by rw [spin_high47,spin_high47],
      fun t => by rw [spin_credit47,spin_credit47],fun t => ?_⟩
    simp only [spin_M47]
    rw [add_comm]
    rfl
  · exact ⟨s,fun _ => rfl,fun _ => rfl,fun t => add_comm _ _⟩


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Axes47.lean

```lean
import Horizon47
import Orbit47

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {K W U D' : ℕ} {d : D}

theorem all_credit47 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (wu : W ≤ U) (cap : credit s K univ ≤ (U:ℤ)) :
    K ≤ 316*W*U+402*W+288*U+456 := by
  obtain ⟨q,_,e,_,m⟩ := change_axis47 s d
  exact credit_strip47 (s:=q) neg (by rw [m];exact width) wu (by rw [e];exact cap)

theorem all_axis47 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (height' : 2*(K:ℤ) ≤ high s K + D') :
    K ≤ 3160*W^2+6444*W+3338+(316*W+288)*D' := by
  obtain ⟨q,h,_,_,m⟩ := change_axis47 s d
  exact horizon_strip47 (s:=q) neg (by rw [m];exact width) (by rw [h];exact height')

theorem all_witness47 (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (height' : 2*(K:ℤ) ≤ high s K + D')
    (long : 3160*W^2+6444*W+3338+(316*W+288)*D' < K) :
    ∃ q : Strategy, ∃ t, Contained (play q t) := by
  by_contra! neg
  exact not_le.mpr long (all_axis47 neg width height')

/-- Integer division floors the negative correction. This form
requires only the width cap at the terminal date. -/
theorem deficit47 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (late : 3160*W^2+6444*W+3338 < K) :
    high s K ≤ 2*(K:ℤ) +
      (3160*(W:ℤ)^2+6444*W+3338 - K) / (316*(W:ℤ)+288) := by
  have low : high s K < 2*(K:ℤ) := by
    by_contra! h
    have z := all_axis47 (D':=0) neg width (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at z
    exact not_le.mpr late z
  let r := (2*(K:ℤ) - high s K).toNat
  have exact' : (r:ℤ) = 2*(K:ℤ) - high s K := by unfold r;omega
  have v := Int.ofNat_le.mpr (all_axis47 (D':=r) neg width (by omega))
  push_cast at v
  rw [exact'] at v
  rw [← sub_le_iff_le_add',Int.le_ediv_iff_mul_le (by omega)]
  linarith only [v]

#print axioms all_axis47
#print axioms all_credit47
#print axioms all_witness47
#print axioms deficit47

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Interval47.lean

```lean
import Horizon47

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {W i K : ℕ}

set_option maxRecDepth 6000

noncomputable def loss47 (s : Strategy) (i K : ℕ) : ℕ :=
  ∑ j ∈ range (K-i), (2 - (moves s (i+j)).card)

noncomputable def low47 (s : Strategy) (i K : ℕ) : ℕ :=
  ((range (K-i)).filter fun j => (moves s (i+j)).card ≤ 1).card

theorem low_cost47 (s : Strategy) (i K : ℕ) : loss47 s i K ≤ 2*low47 s i K := by
  unfold loss47 low47
  rw [card_eq_sum_ones,sum_filter,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  split <;> omega

theorem loss_bound47 (s : Strategy) (ik : i ≤ K) :
    2*(K:ℤ)+high s i ≤ high s K + 2*i + loss47 s i K := by
  induction K,ik using Nat.le_induction with
  | base => omega
  | succ n h ih =>
    have step : loss47 s i (n+1) = loss47 s i n + (2 - (moves s n).card) := by
      unfold loss47
      rw [show n+1-i=n-i+1 by omega,sum_range_succ,Nat.add_sub_of_le h]
    have := high_step s n
    omega

theorem weighted_interval47 (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (ik : i ≤ K) :
    K ≤ 3160*W^2+6444*W+3338+
      (316*W+288)*(2*(i:ℤ)-high s i+loss47 s i K).toNat := by
  apply horizon_strip47 neg width
  have := loss_bound47 s ik
  omega

theorem many_interval47 (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (ik : i ≤ K)
    (many : ∀ r, i ≤ r → r < K → 2 ≤ (moves s r).card) :
    K ≤ 3160*W^2+6444*W+3338+(316*W+288)*(2*(i:ℤ)-high s i).toNat := by
  apply horizon_strip47 neg width
  have b := over_span ik 2 many
  omega

/-- A fixed-width strip needs a linear number of dates with at most
one mover, after accounting for any initial height deficit. -/
theorem low_density47 (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (ik : i ≤ K) :
    K ≤ 3160*W^2+6444*W+3338+
      (316*W+288)*((2*(i:ℤ)-high s i).toNat + 2*low47 s i K) := by
  apply horizon_strip47 neg width
  have h := loss_bound47 s ik
  have g := low_cost47 s i K
  omega

/-- With enough initial height and credit, a first turn of zero movers
cannot precede the first singleton. -/
theorem protected47 (ik : i ≤ K) (fund : 2*(i:ℤ)+6 ≤ high s i+2*credit s i univ)
    (none : ∀ r, i ≤ r → r < K → (moves s r).card ≠ 1) :
    2*(K:ℤ)+high s i ≤ high s K + 2*i := by
  induction K,ik using Nat.le_induction with
  | base => omega
  | succ n h ih =>
    have u := ih (fun r a b => none r a (by omega))
    have z := high_step s n
    have e := none n h (by omega)
    suffices 0 < (moves s n).card by omega
    have c : credit s i univ ≤ credit s n univ := credit_mono s _ h
    have seen' := seen_le s n
    have hi := total_bound s n
    unfold credit at c fund
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (front s n univ).card by omega)
    obtain ⟨d,_,a⟩ := nonzero x hx
    exact card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,a⟩⟩

theorem interval47 (neg : Curl.impossible) (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (ik : i ≤ K) (fund : 2*(i:ℤ)+6 ≤ high s i+2*credit s i univ)
    (none : ∀ r, i ≤ r → r < K → (moves s r).card ≠ 1) :
    K ≤ 3160*W^2+6444*W+3338+(316*W+288)*(2*(i:ℤ)-high s i).toNat := by
  apply horizon_strip47 neg width
  have := protected47 ik fund none
  omega

theorem first_singleton47 (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (late : 3160*W^2+6444*W+3338 < K) :
    ∃ r < K, (moves s r).card = 1 := by
  have z : high s 0 = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).2
  have start : 2*(0:ℤ)+6 ≤ high s 0+2*credit s 0 univ := by
    have c := global_bound s 0
    unfold credit
    omega
  by_contra! no
  have h := interval47 neg width (Nat.zero_le K) start (fun r _ hr => no r hr)
  simp [z] at h
  omega

#print axioms weighted_interval47
#print axioms many_interval47
#print axioms low_density47
#print axioms interval47
#print axioms first_singleton47
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Last48.lean

```lean
import Axes47

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {K W r : ℕ}

/-- At the last date with both transverse directions stationary, the
time still to come is bounded by the unused part of the strip width. -/
theorem last_idle48 (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (late : 2*W+2 ≤ K) :
    ∃ r w : ℕ, r < K ∧ w ≤ W ∧ K+2*w ≤ r+2*W+3 ∧
      M s r 2 + M s r 5 = (w:ℤ) ∧ ¬active s r 2 ∧ ¬active s r 5 := by
  classical
  let F := (range K).filter fun n => ¬active s n 2 ∧ ¬active s n 5
  have nonempty : F.Nonempty := by
    obtain ⟨n,_,nk,h⟩ := late_idle44 width (n:=0) (by omega)
    exact ⟨n,mem_filter.mpr ⟨mem_range.mpr nk,h⟩⟩
  let r := F.max' nonempty
  obtain ⟨g,a,b⟩ := mem_filter.mp (show r ∈ F from max'_mem _ _)
  have rk := mem_range.mp g
  have inc (n : ℕ) (rn : r+1 ≤ n) (nk : n ≤ K) :
      (n:ℤ) + span s r 2 ≤ span s n 2 + r + 1 := by
    induction n,rn using Nat.le_induction with
    | base =>
      have h : span s r 2 ≤ span s (r+1) 2 := span_mono s 2 (Nat.le_succ _)
      omega
    | succ n rn ih =>
      have old := ih (by omega)
      have x : H s n 2 ≤ H s (n+1) 2 := peak_mono _ _ (Nat.le_succ _)
      have y : H s n 5 ≤ H s (n+1) 5 := peak_mono _ _ (Nat.le_succ _)
      have live : active s n 2 ∨ active s n 5 := by
        by_contra! bad
        have v : n ≤ r := le_max' F _ (mem_filter.mpr ⟨mem_range.mpr nk,bad⟩)
        omega
      unfold active at live
      change (n:ℤ) + span s r 2 ≤ H s n 2 + H s n 5 + r + 1 at old
      change ((n+1:ℕ):ℤ) + span s r 2 ≤ H s (n+1) 2 + H s (n+1) 5 + r + 1
      omega
  let w := (M s r 2 + M s r 5).toNat
  have eq : M s r 2 + M s r 5 = (w:ℤ) := by
    have := nonneg s r 2
    have := nonneg s r 5
    unfold w;omega
  have start := earlier_width44 width rk.le
  have end' := span_before44 width (le_refl K)
  have lower : 2*(w:ℤ)-1 ≤ span s r 2 := by
    have h : 2*M s r 2 - bonus 2 ≤ H s r 2 := short_step s r 2
    have k : 2*M s r 5 - bonus 5 ≤ H s r 5 := short_step s r 5
    simp [bonus] at h k
    change _ ≤ H s r 2 + H s r 5
    omega
  have up := inc K rk le_rfl
  exact ⟨r,w,rk,by omega,by omega,eq,a,b⟩

theorem late_lag48 {w : ℕ} (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (rk : r ≤ K) (eq : M s r 2 + M s r 5 = (w:ℤ)) :
    high s K + 4*r + 2*w ≤ high s r + 4*K + 2*W + 2 := by
  have a := Geom.pace42 s 0 rk
  have b := Geom.pace42 s 1 rk
  have c := Geom.pace42 s 3 rk
  have d := Geom.pace42 s 4 rk
  have e := span_before44 width (le_refl K)
  change H s K 2 + H s K 5 ≤ _ at e
  have h : 2*M s r 2 - bonus 2 ≤ H s r 2 := short_step s r 2
  have k : 2*M s r 5 - bonus 5 ≤ H s r 5 := short_step s r 5
  simp [bonus] at h k
  unfold high
  rw [six,six]
  omega

theorem tail_credit48 {w D' : ℕ} (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (height' : 2*(K:ℤ) ≤ high s K + D') (rk : r ≤ K)
    (age : K+2*w ≤ r+2*W+3) (eq : M s r 2 + M s r 5 = (w:ℤ))
    (a : ¬active s r 2) (b : ¬active s r 5) :
    2*credit s r univ + 2*w ≤ 6*(W:ℤ)+D'+17 := by
  have cap := local_budget43 (W:=w) (by rw [stationary a,stationary b,eq]) a b
  have drift := late_lag48 width rk eq
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Close48.lean

```lean
import Last48

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Geom Deadlines
variable {s : Strategy} {K W w U n t r : ℕ} {x : V} {d : D}

theorem ancestor48 {A : Finset V} (a : Arrives41 A t x) (rt : r ≤ t) :
    ∃ y, Arrives41 A r y ∧ height 0 x + r ≤ height 0 y + t ∧
      height 0 y + r ≤ height 0 x + t := by
  induction t,rt using Nat.le_induction generalizing x with
  | base => exact ⟨x,a,le_refl _,le_refl _⟩
  | succ t _ ih =>
    obtain ⟨y,b,e⟩ := arrive_prev42 a
    obtain ⟨z,c,h,g⟩ := ih b
    have u := (local_step 0 e).1
    have v := (local_step 0 (reverse_nbr e)).1
    exact ⟨z,c,by omega,by omega⟩

theorem witness48 (live : active s n d) (rn : r ≤ n) (nk : n < K) :
    ∃ x y, x ∈ burn s K ∧ 0 < height d x ∧ Arrives41 (burn s r) r y ∧
      height 0 x + r ≤ height 0 y + (n+1:ℕ) ∧
      height 0 y + r ≤ height 0 x + (n+1:ℕ) := by
  obtain ⟨x,h,p⟩ := active_iff.mp live
  have z := p origin (origin_burn s n)
  rw [(origin_val d).2] at z
  have first (j : ℕ) (b : j < n+1) (old : x ∈ burn s j) : False :=
    (lt_irrefl _) (p _ (burn_mono s (by omega : j ≤ n) old))
  obtain ⟨y,u,l,g⟩ := ancestor48 (global47 nk h first) (show r ≤ n+1 by omega)
  exact ⟨x,y,burn_mono s nk h,z,local_arrives46 (rn.trans nk.le) u,l,g⟩

/-- The one-sided arrival statement at r leaves sufficient distance
to keep the same end silent through the short remaining interval. -/
theorem closure48 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (rk : r ≤ K) (age : K+2*w ≤ r+2*W+3) (wu : W ≤ U)
    (eq : M s r 2 + M s r 5 = (w:ℤ))
    (cap : credit s r univ ≤ (U:ℤ)) (late : cutoff47 w U ≤ r) :
    (∀ n, r ≤ n → n < K → ¬active s n 1 ∧ ¬active s n 3) ∨
    (∀ n, r ≤ n → n < K → ¬active s n 0 ∧ ¬active s n 4) := by
  have upper := earlier_width44 width rk
  have p := path_speed47 eq.le (show w ≤ U by omega) cap
  have e := one_way47 (show M s r 2 + M s r 5 ≤ (U:ℤ) by omega) p late
  have x2 := nonneg s K 2
  have x5 := nonneg s K 5
  rcases e with h|h
  · left
    intro n rn nk
    have off (d : D) (which : d=1 ∨ d=3) (live : active s n d) : False := by
      obtain ⟨x,y,m,z,u,_,g⟩ := witness48 live rn nk
      have f := h r late le_rfl y u
      have l : -Z x ≤ M s K 5 := peak_lb (value 5) m
      rcases which with rfl|rfl <;> simp [height,value,sgn,Z] at z g l f <;> omega
    exact ⟨off 1 (Or.inl rfl),off 3 (Or.inr rfl)⟩
  · right
    intro n rn nk
    have off (d : D) (which : d=0 ∨ d=4) (live : active s n d) : False := by
      obtain ⟨x,y,m,z,u,g,_⟩ := witness48 live rn nk
      have f := h r late le_rfl y u
      have l : Z x ≤ M s K 2 := peak_lb (value 2) m
      rcases which with rfl|rfl <;> simp [height,value,sgn,Z] at z g l f <;> omega
    exact ⟨off 0 (Or.inl rfl),off 4 (Or.inr rfl)⟩


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Boost48.lean

```lean
import Close48

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Geom
variable {s : Strategy} {K W w U r D' : ℕ}

theorem silent48 {d : D} (rk : r ≤ K)
    (h : ∀ n, r ≤ n → n < K → ¬active s n d) : H s K d ≤ H s r d := by
  induction K,rk using Nat.le_induction with
  | base => exact le_rfl
  | succ t rt ih =>
    exact (not_lt.mp (h t rt (by omega))).trans (ih fun n l g => h n l (by omega))

/-- At the last transverse pause only a single end contributes.
The full remaining height loss charges the unused transverse width. -/
theorem boost_credit48 (width : M s K 2 + M s K 5 ≤ (W:ℤ))
    (height' : 2*(K:ℤ) ≤ high s K + D') (rk : r < K)
    (eq : M s r 2 + M s r 5 = (w:ℤ))
    (a : ¬active s r 2) (b : ¬active s r 5)
    (quiet : (∀ n, r ≤ n → n < K → ¬active s n 1 ∧ ¬active s n 3) ∨
      (∀ n, r ≤ n → n < K → ¬active s n 0 ∧ ¬active s n 4)) :
    2*credit s r univ ≤ 2*(W:ℤ)+D'+9 := by
  have front' : ((front s r univ).card : ℤ) ≤ w+1 := by
    rcases quiet with h|h
    · have z := h r (le_refl _) rk
      have cap := proj_card s r (show sides 0 4 5 by unfold sides;decide)
      have sub : front s r {0,4} = front s r univ := by
        apply restricted (subset_univ _)
        intro i _ g
        fin_cases i
        · decide
        · exact (z.1 g).elim
        · exact (a g).elim
        · exact (z.2 g).elim
        · decide
        · exact (b g).elim
      rw [sub,show opp 5=2 by decide,stationary a,stationary b] at cap
      omega
    · have z := h r (le_refl _) rk
      have cap := proj_card s r (show sides 3 1 2 by unfold sides;decide)
      have sub : front s r {3,1} = front s r univ := by
        apply restricted (subset_univ _)
        intro i _ g
        fin_cases i
        · exact (z.1 g).elim
        · decide
        · exact (a g).elim
        · decide
        · exact (z.2 g).elim
        · exact (b g).elim
      rw [sub,show opp 2=5 by decide,stationary a,stationary b] at cap
      omega
  have pressure : high s K + 2*r + 2*w ≤ high s r + 2*K + 2*W + 2 := by
    have p := pace42 s 0 rk.le
    have q := pace42 s 1 rk.le
    have u := pace42 s 3 rk.le
    have v := pace42 s 4 rk.le
    have x : 2*M s r 2 - bonus 2 ≤ H s r 2 := short_step s r 2
    have y : 2*M s r 5 - bonus 5 ≤ H s r 5 := short_step s r 5
    simp [bonus] at x y
    have e := span_before44 width (le_refl K)
    change H s K 2 + H s K 5 ≤ _ at e
    unfold high
    rw [six,six]
    rcases quiet with h|h
    · have j := silent48 rk.le (d:=1) (fun n l g => (h n l g).1)
      have k := silent48 rk.le (d:=3) (fun n l g => (h n l g).2)
      omega
    · have j := silent48 rk.le (d:=0) (fun n l g => (h n l g).1)
      have k := silent48 rk.le (d:=4) (fun n l g => (h n l g).2)
      omega
  have cost := seen_le s r
  have cap := total_bound s r
  unfold credit
  omega

theorem short_tail48 (hw : w ≤ W) (age : K+2*w ≤ r+2*W+3)
    (cap : 2*U+2*w ≤ 6*W+D'+17) (early : r < cutoff47 w U) :
    K ≤ 316*W^2 + 2114*W + 1755 + (158*W+144)*D' := by
  have ha := Nat.mul_le_mul_left (34*(2*w+1)) cap
  have hb := Nat.mul_le_mul_left D' hw
  have hc := Nat.mul_le_mul_left W hw
  have hd : 2*w*W ≤ W^2+w^2 := by
    apply Int.ofNat_le.mp
    push_cast
    nlinarith only [sq_nonneg ((W:ℤ)-w)]
  unfold cutoff47 at early
  nlinarith only [age,ha,hb,hc,hd,hw,early,Nat.zero_le W,Nat.zero_le D',
    Nat.zero_le (W*D'),Nat.zero_le (W^2),Nat.zero_le (w*D')]


end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Horizon48.lean

```lean
import Boost48

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Geom
variable {s : Strategy} {K W U r D' : ℕ} {d : D}

theorem long_tail48 (gap : K ≤ r+2*W+3)
    (cap : 2*U ≤ 2*W+D'+9) (short : r ≤ 316*W*U+402*W+288*U+456) :
    K ≤ 316*W^2 + 2114*W + 1755 + (158*W+144)*D' := by
  have h := Nat.mul_le_mul_left (158*W+144) cap
  linarith only [h,gap,short]

/-- Use the actual transverse width at the final idle date.
If this date is late, one-sided arrival halves the projection bill. -/
theorem horizon_strip48 (neg : Curl.impossible)
    (width : M s K 2 + M s K 5 ≤ (W:ℤ)) (height' : 2*(K:ℤ) ≤ high s K + D') :
    K ≤ 316*W^2 + 2114*W + 1755 + (158*W+144)*D' := by
  by_cases late : 2*W+2 ≤ K
  · obtain ⟨r,w,rk,hw,age,eq,a,b⟩ := last_idle48 width late
    let U := max W (credit s r univ).toNat
    have wu : W ≤ U := le_max_left _ _
    have cap : credit s r univ ≤ (U:ℤ) := by unfold U; omega
    by_cases early : r < cutoff47 w U
    · have bound := tail_credit48 width height' rk.le age eq a b
      exact short_tail48 hw age (by unfold U; omega) early
    have e := closure48 width rk.le age wu eq cap (not_lt.mp early)
    have improved := boost_credit48 width height' rk eq a b e
    have bound := credit_strip47 neg (earlier_width44 width rk.le) wu cap
    exact long_tail48 (by omega) (by unfold U;omega) bound
  omega

/-- A terminal estimate on any one of the three axes.
No intervening lower bound on moving directions is required. -/
theorem all_axis48 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (height' : 2*(K:ℤ) ≤ high s K + D') :
    K ≤ 316*W^2 + 2114*W + 1755 + (158*W+144)*D' := by
  obtain ⟨q,h,_,_,m⟩ := change_axis47 s d
  exact horizon_strip48 (s:=q) neg (by rw [m];exact width) (by rw [h];exact height')

theorem all_witness48 (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (height' : 2*(K:ℤ) ≤ high s K + D')
    (long : 316*W^2 + 2114*W + 1755 + (158*W+144)*D' < K) :
    ∃ q : Strategy, ∃ t, Contained (play q t) := by
  by_contra! neg
  exact not_le.mpr long (all_axis48 neg width height')

/-- The integer division floors the correction toward negative infinity. -/
theorem deficit48 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (late : 316*W^2 + 2114*W + 1755 < K) :
    high s K ≤ 2*(K:ℤ) +
      (316*(W:ℤ)^2 + 2114*W + 1755 - K) / (158*(W:ℤ)+144) := by
  have low : high s K < 2*(K:ℤ) := by
    by_contra! h
    have z := all_axis48 (D':=0) neg width (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at z
    exact not_le.mpr late z
  let r := (2*(K:ℤ) - high s K).toNat
  have exact' : (r:ℤ) = 2*(K:ℤ) - high s K := by unfold r;omega
  have v := Int.ofNat_le.mpr (all_axis48 (D':=r) neg width (by omega))
  push_cast at v
  rw [exact'] at v
  rw [← sub_le_iff_le_add',Int.le_ediv_iff_mul_le (by omega)]
  linarith only [v]

#print axioms all_axis48
#print axioms all_witness48
#print axioms deficit48

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Span48.lean

```lean
import Interval47
import Horizon48

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {W i K : ℕ} {d : D}

set_option maxRecDepth 6000

theorem weighted_interval48 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ)) (ik : i ≤ K) :
    K ≤ 316*W^2+2114*W+1755+
      (158*W+144)*(2*(i:ℤ)-high s i+loss47 s i K).toNat := by
  apply all_axis48 neg width
  have := loss_bound47 s ik
  omega

theorem many_interval48 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ)) (ik : i ≤ K)
    (many : ∀ r, i ≤ r → r < K → 2 ≤ (moves s r).card) :
    K ≤ 316*W^2+2114*W+1755+(158*W+144)*(2*(i:ℤ)-high s i).toNat := by
  apply all_axis48 neg width
  have b := over_span ik 2 many
  omega

/-- A fixed-width strip needs a linear number of dates with at most
one mover, after accounting for any initial height deficit. -/
theorem low_density48 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ)) (ik : i ≤ K) :
    K ≤ 316*W^2+2114*W+1755+
      (158*W+144)*((2*(i:ℤ)-high s i).toNat + 2*low47 s i K) := by
  apply all_axis48 neg width
  have h := loss_bound47 s ik
  have g := low_cost47 s i K
  omega

theorem interval48 (neg : Curl.impossible) (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (ik : i ≤ K) (fund : 2*(i:ℤ)+6 ≤ high s i+2*credit s i univ)
    (none : ∀ r, i ≤ r → r < K → (moves s r).card ≠ 1) :
    K ≤ 316*W^2+2114*W+1755+(158*W+144)*(2*(i:ℤ)-high s i).toNat := by
  apply all_axis48 neg width
  have := protected47 ik fund none
  omega

theorem first_singleton48 (neg : Curl.impossible)
    (width : M s K d + M s K (opp d) ≤ (W:ℤ))
    (late : 316*W^2+2114*W+1755 < K) :
    ∃ r < K, (moves s r).card = 1 := by
  have z : high s 0 = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).2
  have start : 2*(0:ℤ)+6 ≤ high s 0+2*credit s 0 univ := by
    have c := global_bound s 0
    unfold credit
    omega
  by_contra! no
  have h := interval48 neg width (Nat.zero_le K) start (fun r _ hr => no r hr)
  simp [z] at h
  omega

#print axioms weighted_interval48
#print axioms many_interval48
#print axioms low_density48
#print axioms interval48
#print axioms first_singleton48
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Adjoin.lean

```lean
import DualProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {w W h R : ℤ} {u v p q c z : V}
variable {s : Strategy} {t n : ℕ} {C D : V → ℤ}

/-- If the first guard has nothing to do, spend it anywhere else. -/
def allowed48 (s : Strategy) (t : ℕ) (a z : V) :=
  z = a ∨ ¬ openSite s t a

def moved48 (s : Strategy) (t : ℕ) (o : O) (w R : ℤ) (z : V) : Strategy :=
  fun k a b => if k ≤ t then s k a b else if k = t+1 then z else site o w R (k - (t:ℤ))

lemma same48 (s : Strategy) (o : O) (w R : ℤ) (z : V) (tn : n ≤ t+1) :
    play (moved48 s t o w R z) n = play s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,play,ih (by omega)]
    simp only [step,moved48,if_pos (show n ≤ t by omega)]

lemma skip48 (a : fresh (moved48 s t o w R z) (t+n) v) (l : 1 ≤ n) :
    openSite s t v ∧ v ≠ z := by
  have miss := prior_miss a (show t+1 ≤ t+n by omega)
  simp only [moved48, if_neg (show ¬ t+1 ≤ t by omega)] at miss
  have free : v ∉ walls (moved48 s t o w R z) (t+1) := by
    intro hw
    exact disjoint_left.mp (burn_free _ _) a.1 (walls_mono _ (by omega) hw)
  have late : v ∉ burn (moved48 s t o w R z) (t+1) :=
    fun m => a.2 (burn_mono _ (by omega) m)
  unfold burn at late
  unfold walls at free
  rw [same48 s o w R z (show t+1 ≤ t+1 by omega)] at free late
  exact ⟨⟨late,free⟩,miss⟩

lemma avoid48 (ok : allowed48 s t (top o w) z)
    (a : fresh (moved48 s t o w R z) (t+n) v) : avoid o w R n v := by
  intro r hr lr
  by_cases one : r = 1
  · obtain ⟨u,diff⟩ := skip48 a (by omega)
    have bad : v ≠ top o w := by
      intro eq
      exact diff (eq.trans (ok.resolve_right (fun f => f (eq ▸ u))).symm)
    subst r
    simpa [site,top] using bad
  have h := prior_miss a (show t + r.toNat ≤ t+n by omega)
  simp only [moved48, if_neg (show ¬ t + r.toNat ≤ t by omega),
    if_neg (show t + r.toNat ≠ t+1 by omega)] at h
  rw [show ((t + r.toNat : ℕ) : ℤ) - (t:ℤ) = r by omega] at h
  exact h

def survives48 (s : Strategy) (t : ℕ) (z q : V) :=
  ∃ v ∈ nbrs q, openSite s t v ∧ v ≠ z

lemma frame48 {n : ℕ} (ok : allowed48 s t (top o w) z) (rows : thin s t o R) (h : fresh (moved48 s t o w R z) (t+n) v)
    (tip : fresh s t (peakA o w)) (live : n ≠ 0 ∨ v ≠ peakA o w) :
    v ∉ stakes o w s t := by
  have first : v ≠ top o w := by
    by_cases z : n=0
    · subst n
      by_contra e
      subst v
      have eq : top o w ∈ burn s (t+1) := by
        have h' := h.1
        simpa only [Nat.add_zero,burn,same48 s o w R z (show t+1 ≤ t+1 by omega)] using h'
      have nt : top o w ∉ burn s t := by
        simpa only [Nat.add_zero,burn,same48 s o w R z (show t ≤ t+1 by omega)] using h.2
      obtain ⟨i,k,e,_⟩ := rows _ ⟨eq,nt⟩
      have z := congrArg bit e
      simp [top] at z
    · have ne := avoid48 ok h 1 le_rfl (by omega)
      simpa [site,top] using ne
  intro hv
  simp only [stakes,mem_insert] at hv
  rcases hv with e|e|e
  · exact first e
  · subst v
    have ne := live.resolve_right (not_not_intro rfl)
    have sub : peakA o w ∈ burn (moved48 s t o w R z) (t+1) := by
      unfold burn
      rw [same48 s o w R z (show t+1 ≤ t+1 by omega)]
      exact tip.1
    exact h.2 (burn_mono _ (show t+1 ≤ t+n by omega) sub)
  · have sub : v ∈ burn (moved48 s t o w R z) t := by
      unfold burn
      rw [same48 s o w R z (show t ≤ t+1 by omega)]
      exact e
    exact h.2 (burn_mono _ (show t ≤ t+n by omega) sub)
lemma wave48 (ok : allowed48 s t (top o w) z) (hw : 2 ≤ w) (hr : 0 ≤ R) (h : Wind o w R (stakes o w s t) c C)
    (tip : fresh s t (peakA o w)) (f : thin s t o R)
    (init : ∀ v, fresh s t v → survives48 s t z v → C v % 2 = above o w v % 2)
    (hv : fresh (moved48 s t o w R z) (t+n) v) (liveNow : n ≠ 0 ∨ survives48 s t z v) :
    cage o w R v ∧ clock o R n v ∧ C v % 2 = above o w v % 2 := by
  induction n generalizing v with
  | zero =>
    have c0 := same48 s o w R z (show t ≤ t+1 by omega)
    have c1 := same48 s o w R z (show t+1 ≤ t+1 by omega)
    simp only [Nat.add_zero,fresh,burn,c0,c1] at hv
    have eq := init _ hv (liveNow.resolve_left (by simp))
    obtain ⟨i,k,rfl,lo1,hi1,lo2⟩ := f _ hv
    refine ⟨h.winMod ?_ eq,by simp [clock]; omega,eq⟩
    simp [room,lo]
    omega
  | succ n ih =>
    obtain ⟨p,live,e⟩ := prior hv
    have prev : n ≠ 0 ∨ survives48 s t z p := by
      by_cases eq : n = 0
      · subst n
        exact Or.inr ⟨v,e,skip48 (n:=1) hv le_rfl⟩
      · exact Or.inl eq
    obtain ⟨u,k,i⟩ := ih live prev
    have av := avoid48 ok hv
    simp only [Nat.cast_succ] at av ⊢
    obtain ⟨roomv,cv⟩ := brace hw hr u k e av
    have eq : C v % 2 = above o w v % 2 := by
      by_cases special : p = peakA o w
      · subst p
        rw [h.tip_jump e]
      exact h.advanceMod ⟨u.1, fun c => (u.2 c.le).1⟩ roomv e
        (frame48 ok f live tip (Or.inr special)) (frame48 ok f hv tip (Or.inl (by omega))) i
    exact ⟨h.winMod roomv eq,cv,eq⟩

theorem cap48 (ok : allowed48 s t (top o w) z) (hw : 2 ≤ w) (hr : 0 ≤ R) (rows : thin s t o R)
    (tip : fresh s t (peakA o w)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (pass : Passage o (insert (peakA o w) (burn s t)) (peakA o w) c C)
    (deep : ex o c + sy o c - bit c ≤ -8*w-3*R)
    (matchSide : ∀ q, fresh s t q → q ≠ peakA o w → survives48 s t z q → distSide o w C q % 2 = 0) :
    ∃ n, Contained (play (moved48 s t o w R z) n) := by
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
  have g : ∀ v, fresh s t v → survives48 s t z v → D v % 2 = above o w v % 2 := by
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
    simp only [Nat.add_zero,burn,same48 s o w R z (show t+1 ≤ t+1 by omega)]
    exact subset_union_left
  | succ k ih =>
    intro v hv
    by_cases old : v ∈ burn (moved48 s t o w R z) (t+1+k)
    · exact ih old
    have f : fresh (moved48 s t o w R z) (t+(k+1)) v := by
      rw [show t+(k+1)=t+1+k by omega]
      exact ⟨hv,old⟩
    obtain ⟨a,_,e⟩ := wave48 ok hw hr h tip rows g f (Or.inl (by omega))
    exact mem_union_right _ (areaMod hw hr h K b0 b1 a e)

lemma failure48 (ok : allowed48 s t (top o w) z) (neg : impossible) (hw : 2 ≤ w) (hr : 0 ≤ R)
    (rows : thin s t o R) (tip : fresh s t (peakA o w))
    (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (pass : Passage o (insert (peakA o w) (burn s t)) (peakA o w) c C)
    (deep : ex o c + sy o c - bit c ≤ -8*w-3*R) :
    ∃ q, fresh s t q ∧ q ≠ peakA o w ∧ survives48 s t z q ∧ distSide o w C q % 2 = 1 := by
  by_contra! no
  obtain ⟨n,held⟩ := cap48 ok hw hr rows tip back pass deep
    (fun q f g d => by have z := no q f g d; omega)
  exact neg _ n held

theorem both48 (neg : impossible)
    (rows : ribbon s t o W R) (tip : fresh s t (A o 0 h))
    (back : ∀ v ∈ burn s t, ex o v ≤ 0) (anchor : c ∈ burn s t)
    (far : ex o c < -R)
    (depth1 : ex o c + sy o c - bit c ≤ -8*(h+2)-3*R)
    (depth2 : 2*ex o c - sy o c + (W+R) ≤ -8*(W+R-h+2)-3*R) :
    ∃ C, Passage o (insert (A o 0 h) (burn s t)) (A o 0 h) c C ∧
      (∀ z, allowed48 s t (B o 0 (h+1)) z → ∃ p, fresh s t p ∧ p ≠ A o 0 h ∧ survives48 s t z p ∧ distSide o (h+2) C p % 2 = 1) ∧
      (∀ z, allowed48 s t (B o 0 h) z → ∃ q, fresh s t q ∧ q ≠ A o 0 h ∧
        survives48 s t z q ∧ distSide o (h+2) C q % 2 = 0) := by
  have limits : 0 ≤ h ∧ h ≤ W ∧ 0 ≤ R := by
    obtain ⟨x,y,e,a,b,d,g⟩ := rows _ tip
    have e1 := congrArg (ex o) e
    have e2 := congrArg (sy o) e
    simp only [exA,syA] at e1 e2
    omega
  obtain ⟨C,D,cnt,cnt',joint⟩ := Sides.path o (W+R) tip anchor
  refine ⟨C,cnt,?_,?_⟩
  · intro z ok
    have a0 : allowed48 s t (top o (h+2)) z := by rw [top,show h+2-1=h+1 by omega]; exact ok
    have p : peakA o (h+2) = A o 0 h := by simp [peakA]
    have a := failure48 (C:=C) a0 neg (show 2 ≤ h+2 by omega) (by omega) rows.isThin
      (by rw [p]; exact tip) back (by rw [p]; exact cnt) depth1
    rwa [p] at a
  · intro u₀ ok
    have a0 : allowed48 (reflected s) t (top (other o (W+R)) (W+R-h+2)) (mirror u₀) := by
      have eq : top (other o (W+R)) (W+R-h+2) = mirror (B o 0 h) := by
        rw [mirrorB o (W+R),top,show W+R-h+2-1=0-h+1+(W+R) by omega]
      rw [eq]
      rcases ok with rfl|e
      · exact Or.inl rfl
      exact Or.inr (by rw [openMirror]; exact e)
    have pp : peakA (other o (W+R)) (W+R-h+2) = mirror (A o 0 h) := by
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
    obtain ⟨u,f,ne,drive,g⟩ := failure48 a0 neg (by omega) (by omega) rows.otherThin
      (by rw [pp]; exact (reflected_fresh _ _ _).mpr tip) b (otherPassage _ cnt') deep
    obtain ⟨q,rfl⟩ : ∃ q, u = mirror q := ⟨_,(mirrorTwice u).symm⟩
    rw [pp] at ne
    have diff : q ≠ A o 0 h := fun e => ne (congrArg mirror e)
    have live := (reflected_fresh _ _ _).mp f
    have contact : survives48 s t u₀ q := by
      obtain ⟨z,e,j,notTop⟩ := drive
      refine ⟨mirror z,by simpa only [mirrorTwice] using reflected_adj e,?_,?_⟩
      · rw [← openMirror,mirrorTwice]
        exact j
      · intro bad
        apply notTop
        have d := congrArg mirror bad
        rwa [mirrorTwice] at d
    refine ⟨q,live,diff,contact,?_⟩
    obtain ⟨i,j,rfl,lo,hi,_,_⟩ := rows _ live
    have c1 : i = 0 → j ≠ h := by
      intro eq e
      exact diff (by rw [eq,e])
    have notIn : A o i j ∉ insert (A o 0 h) (burn s t) :=
      fun he => live.2 ((mem_insert.mp he).resolve_left diff)
    have cross := sidePair (W+R) hi c1 (show ex o c < i by omega) (joint _ notIn rfl)
    omega

/-- A shared unburnt successor cannot have parents on opposite sides. -/
lemma shared48 (rows : ribbon s t o W R) (far : ex o c < -R)
    (pass : Passage o (insert (A o 0 h) (burn s t)) (A o 0 h) c C)
    (fp : fresh s t p) (np : p ≠ A o 0 h) (ep : v ∈ nbrs p)
    (fq : fresh s t q) (nq : q ≠ A o 0 h) (eq : v ∈ nbrs q)
    (free : openSite s t v) : distSide o (h+2) C p = distSide o (h+2) C q := by
  have inGap (x : V) (f : fresh s t x) (ne : x ≠ A o 0 h) : gap s t o h c x := by
    refine ⟨fun m => f.2 ((mem_insert.mp m).resolve_left ne),?_⟩
    obtain ⟨i,j,rfl,l,u,_,_⟩ := rows _ f
    rw [exA]
    omega
  have ga := inGap p fp np
  have gb := inGap q fq nq
  by_cases west : ex o v ≤ 0
  · have gv : gap s t o h c v := by
      refine ⟨?_,?_,west⟩
      · intro g
        rcases mem_insert.mp g with rfl|a
        · obtain ⟨i,j,rfl,_,_,_,_⟩ := rows _ fp
          rcases atA ep with e|e|e <;> have z := congrArg bit e <;> simp at z
        exact free.1 (burn_mono s (Nat.le_succ _) a)
      obtain ⟨i,j,rfl,l,_,_,_⟩ := rows _ fp
      rcases atA ep with rfl|rfl|rfl <;> rw [exB] <;> omega
    have join : Joined s t o h c p q := ((Joined.base ga).extend ep gv).extend (reverse_nbr eq) gb
    rw [rows.index fp np, rows.index fq nq]
    exact (join.index pass).2
  have unique (x : V) (f : fresh s t x) (e : v ∈ nbrs x) :
      x = A o (ex o v - 1) (sy o v - 1) := by
    obtain ⟨i,j,rfl,_,u,_,_⟩ := rows _ f
    rcases atA e with e|e|e <;> rw [e,exB] at west
    · omega
    · omega
    rw [e,exB,syB]
    simp
  rw [unique p fp ep,unique q fq eq]

def outlet48 (s : Strategy) (t : ℕ) (o : O) (h : ℤ) (v : V) :=
  ∃ p, fresh s t p ∧ p ≠ A o 0 h ∧ v ∈ nbrs p ∧ openSite s t v

/-- Three distinct available successors are necessary away from a deep leading tip. -/
theorem three_outlets48 (neg : impossible) (rows : ribbon s t o W R)
    (tip : fresh s t (A o 0 h)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2)) :
    ∃ a b u, outlet48 s t o h a ∧ outlet48 s t o h b ∧ outlet48 s t o h u ∧
      a ≠ b ∧ a ≠ u ∧ b ≠ u := by
  obtain ⟨x,y,e,l,r,g,k⟩ := rows _ tip
  have e1 := congrArg (ex o) e
  have e2 := congrArg (sy o) e
  simp only [exA,syA] at e1 e2
  have col : 0 ≤ bit c := by unfold bit; omega
  have far : ex o c < -R := by omega
  obtain ⟨C,walk,left,right⟩ := both48 neg rows tip back anchor far (by omega) (by omega)
  obtain ⟨p,fp,np,⟨a,ea,fa,_⟩,ip⟩ := left _ (Or.inl rfl)
  obtain ⟨q,fq,nq,⟨b,eb,fb,_⟩,iq⟩ := right _ (Or.inl rfl)
  have ab : a ≠ b := by
    intro eq
    rw [←eq] at eb
    have := shared48 rows far walk fp np ea fq nq eb fa
    omega
  have prev : B o 0 h ∈ burn s t ∨ B o 0 (h+1) ∈ burn s t := by
    have hit := tip.1
    rw [burn_step] at hit
    obtain ⟨u,m,f⟩ := mem_biUnion.mp (mem_sdiff.mp ((mem_union.mp hit).resolve_left tip.2)).1
    rcases atA (reverse_nbr f) with rfl|rfl|rfl
    · exact Or.inl m
    · exact Or.inr m
    have := back _ m
    rw [exB] at this
    omega
  rcases prev with m|m
  · obtain ⟨w,fw,nw,⟨u,eu,fu,d⟩,iw⟩ := right b (Or.inr fun h => h.1 (burn_mono s (Nat.le_succ _) m))
    refine ⟨a,b,u,⟨p,fp,np,ea,fa⟩,⟨q,fq,nq,eb,fb⟩,⟨w,fw,nw,eu,fu⟩,ab,?_,Ne.symm d⟩
    intro eq
    rw [←eq] at eu
    have := shared48 rows far walk fp np ea fw nw eu fa
    omega
  obtain ⟨w,fw,nw,⟨u,eu,fu,d⟩,iw⟩ := left a (Or.inr fun h => h.1 (burn_mono s (Nat.le_succ _) m))
  refine ⟨a,b,u,⟨p,fp,np,ea,fa⟩,⟨q,fq,nq,eb,fb⟩,⟨w,fw,nw,eu,fu⟩,ab,Ne.symm d,?_⟩
  intro eq
  rw [←eq] at eu
  have := shared48 rows far walk fq nq eb fw nw eu fb
  omega

#print axioms three_outlets48

end Bio.hexagonal_grid_firefighter_one_per_turn.Curl

```

## Outlets48.lean

```lean
import Adjoin

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Curl
open Finset
variable {o : O} {W h R : ℤ} {v c : V} {s : Strategy} {t : ℕ}

/-- Given the burnt sets before and after the observed spread, the current
    guards, and one chosen tip, return the open neighbors of all other new sites. -/
def outlets48 (old now guards : Finset V) (tip : V) : Finset V :=
  ((now \ insert tip old).biUnion nbrs) \ (now ∪ guards)

lemma mem_outlets48 :
    v ∈ outlets48 (burn s t) (burn s (t+1)) (walls s (t+1)) (A o 0 h) ↔
      outlet48 s t o h v := by
  unfold outlets48
  constructor
  · intro m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    obtain ⟨p,f,e⟩ := mem_biUnion.mp i
    have g := mem_sdiff.mp f
    exact ⟨p,⟨g.1,fun a => g.2 (mem_insert_of_mem a)⟩,
      fun a => g.2 (mem_insert.mpr (Or.inl a)),e,
      fun a => j (mem_union_left _ a),fun a => j (mem_union_right _ a)⟩
  rintro ⟨p,f,n,e,a,b⟩
  apply mem_sdiff.mpr
  exact ⟨mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨f.1,fun g => f.2 ((mem_insert.mp g).resolve_left n)⟩,e⟩,
    fun g => (mem_union.mp g).elim a b⟩

theorem count_outlets48 (neg : impossible) (rows : ribbon s t o W R)
    (tip : fresh s t (A o 0 h)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2)) :
    3 ≤ (outlets48 (burn s t) (burn s (t+1)) (walls s (t+1)) (A o 0 h)).card := by
  obtain ⟨a,b,u,ea,eb,eu,ab,au,bu⟩ := three_outlets48 neg rows tip back anchor band deep
  have sub : ({a,b,u}:Finset V) ⊆
      outlets48 (burn s t) (burn s (t+1)) (walls s (t+1)) (A o 0 h) := by
    intro x hx
    rw [mem_outlets48]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  simpa [ab,au,bu] using card_le_card sub

theorem cap_outlets48 (rows : ribbon s t o W R)
    (tip : fresh s t (A o 0 h)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2))
    (few : (outlets48 (burn s t) (burn s (t+1)) (walls s (t+1)) (A o 0 h)).card ≤ 2) :
    ∃ r : Strategy, ∃ n, Contained (play r n) := by
  by_contra! neg
  have := count_outlets48 neg rows tip back anchor band deep
  omega

/-- Independently of the next requested guard, at least two sites other
    than the forward neighbor of the tip must ignite on the next date. -/
theorem two_next48 (neg : impossible) (rows : ribbon s t o W R)
    (tip : fresh s t (A o 0 h)) (back : ∀ v ∈ burn s t, ex o v ≤ 0)
    (anchor : c ∈ burn s t) (band : 0 ≤ sy o c ∧ sy o c ≤ W)
    (deep : ex o c ≤ -10*(W+R+2)) :
    2 ≤ (burn s (t+2) \ insert (B o 1 (h+1)) (burn s (t+1))).card := by
  let z := s (t+1) (burn s (t+1)) (walls s (t+1))
  let U := burn s (t+2) \ insert (B o 1 (h+1)) (burn s (t+1))
  have sub : outlets48 (burn s t) (burn s (t+1)) (walls s (t+1)) (A o 0 h) ⊆ insert z U := by
    intro v m
    obtain ⟨p,f,n,e,a,b⟩ := mem_outlets48.mp m
    apply mem_insert.mpr
    rcases spread f.1 e with lit|guarded
    · right
      apply mem_sdiff.mpr
      refine ⟨lit,fun g => ?_⟩
      have eq := (mem_insert.mp g).resolve_right a
      obtain ⟨i,j,rfl,_,w,_,_⟩ := rows _ f
      rw [eq] at e
      rcases atA e with e|e|e <;> have x := congrArg (ex o) e <;> rw [exB,exB] at x
      · omega
      · omega
      have y := congrArg (sy o) e
      rw [syB,syB] at y
      exact n (by rw [show i = 0 by omega,show j = h by omega])
    left
    rw [wall_step] at guarded
    split at guarded
    · exact (b guarded).elim
    exact (mem_insert.mp guarded).resolve_right b
  have bound := (count_outlets48 neg rows tip back anchor band deep).trans (card_le_card sub)
  have top := card_insert_le z U
  change 2 ≤ U.card
  omega

#print axioms cap_outlets48
#print axioms two_next48
end Bio.hexagonal_grid_firefighter_one_per_turn.Curl

```
