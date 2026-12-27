# A change of singleton parity forces a triple

For the model use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). One origin burns at date zero. Each turn protects at most one site before the simultaneous spread. Wasted requests and advance placements are allowed. Date $t$ precedes turn $t+1$.

Count how many ordinary coordinate maxima increase on each step. Write $J(k)$ for this number on the step from $k$ to $k+1$. A singleton, pair or triple means one, two or three such gains. The main statements apply to a prefix on which the sum of all six ordinary maxima is at least $2k$ at each date $k$ before the endpoint. The last step may produce a first deficit.

* `parity63` proves that all singleton steps in a segment with no triples have the same parity.
* More precisely, suppose that steps $p,p+1$ give $1,2$ and later steps $t,t+1$ give $2,1$ with $p,t$ of the same parity. Then `internal63` forces a consecutive $3,1,3$ strictly between the two pairs of steps. The singleton in the middle marks the last crossing below the benchmark for its sign through date $t+1$.
* In the short pattern $1,2,1$, both singleton gains are in the same direction. The middle pair are its two neighbours.

The two signs of the coordinates have alternating opportunities to gain. For the second claim, the first pair leaves its own sign at or below its target immediately before it gains. Thus at date $p+1$ the sign of the first singleton still meets its own target, since together the targets sum to twice the date. But at date $t+1$ the same sign lies strictly below target by the centered bound. Locate its last downward crossing. Both adjacent steps must be triples, as shown below. Neither can coincide with a specified pair. This locates all three steps strictly inside the gap.

## The other ordering also requires three consecutive directions

The new theorem `reverse_center62` handles **one ordinary gain followed
by two**, under the same hypothesis as `only_center60` for the opposite
ordering. The total of the six ordinary maxima at every earlier date,
up to and including the middle date, must be at least twice the date.
If `a` is the singleton and `b,c` the next two directions, then `b,c`
are the neighbours of `a` in cyclic order.

Use $n=t+1$ for the middle date and $d$ for the third direction
of the sign of $b,c$. The theorem `reverse_low62` further gives

$$
  M_b(n)+M_c(n)+M_d(n)+\beta_a\le n.
$$

As $a$ is eligible at index $t$, $n-\beta_a$ equals twice
the number of opportunities for the sign of $b,c$ before
index $t+1$. Consequently a singleton gain when the other sign
already exceeds that benchmark cannot be followed by a double gain
as long as the middle date is still above or at its full benchmark.

### Proof

Every edge strictly increases exactly one of the six ordinary
coordinates. Thus a fresh vertex beyond a previous coordinate
maximum is still below or at every other previous maximum. Use this
to assign any such vertex to the strip for the coordinate it breaks.
Other front vertices can be assigned to any incident strip. This
prevents double use of the two new coordinate maxima in the segment
length estimates. The resulting sum gives `reverse_cap62`

$$
  M_b+M_c+B_a+C_t+\beta_a\le n+3+M_{\bar d}.
$$

Here $B_a=M_a+M_{\bar a}$, $C_t\ge3$ is the full credit at the
first transition, and all maxima are taken at the middle date.

Suppose an opposite pair occurs, say $c=\bar a$. The complementary
directions then include both $d$ and $\bar d$. Neither survives
the two transitions. Their presence in the complement lets `history`
charge all three last idle prices against that complement. Applying
`through60` to the complement and using the empty surviving front
gives `group_price62`. The projection for the adjacent pair $a,b$
uses axis $d$, and both bounds on that axis are unchanged on
the second transition. This yields `split_pair62`.

The resulting inequalities are exactly those used in `BundleOrder60`.
They force the restart order $r_b<r_c<r_a$ and hence violate
`width_floor60` on axis $a$ at date $r_c$. With the split cases
excluded, $d=\bar a$, so cancelling $M_a$ in the displayed
capacity bound gives `reverse_low62`.

## A historical budget for disjoint sets of directions

`Blocks60` imports `GrowthProof`. `Peak60` adds `JointCost`. Neither needs a lower bound on growth or a normalized strategy.

For a set of directions A write D(A,k) = mass(A,k) − |front(A,k)|. This signed quantity may be negative. At one date, the union bound on fronts gives credit(A∪B,k) + D(A,k) ≤ credit(B,k) for disjoint A,B.

`disjoint_history60` allows an arbitrary finite family of pairwise disjoint sets Aᵢ disjoint from a retained set S, each observed at its own date kᵢ between r and t. It proves

    credit(S∪⋃Aᵢ,r) + Σ D(Aᵢ,kᵢ) ≤ credit(S,t).

Choose a latest observation, carry its block along with S in the induction for the other observations, and remove that block at its own date. Monotonicity of credit completes the induction. Ties require no separation in time.

For singleton directions, `peakDebt_bound60` maximizes each signed quantity independently across all dates 0 through t. The six maxima sum to at most |seen(t)| − 3 ≤ t − 2. For every k ≤ t, the maximum for direction i is at least Mᵢ(k) whenever i is inactive at k. Even during motion it is at least

    2Mᵢ(k) − M_left(i)(k+1) − M_right(i)(k+1) − bonus(i).

The second bound follows from the one-face capacity in `JointCost`. The maxima must be taken with their signs. Clipping every negative summand to zero would require an additional argument.

## The sign that falls below its target

`Color61`, `Cross61`, `Triple61`, `Wing61`, `Space61`, `Central61` and `Adjacent63` form a separate chain. It uses `BundleWidth60`, `BundleCenter60` and `ReverseOrder62`. All steps are indexed by the date *before* a move. All counts of one, two or three gains refer to ordinary coordinate increases.

Write m(k) for total ordinary mass and C(k) for global credit. Suppose m(k) ≥ 2k for k < t+2, but m(t+2) < 2(t+2). By `dip_center60`, step t gains on the neighbors b,c of direction a, and step t+1 gains only on a. Write n=t+1, d=−a, and X={b,c,d}. The set X consists of exactly the three directions eligible for ordinary gains on dates of the same parity as t. Its complementary sign Y is eligible on the remaining dates.

Let X(k) be the total ordinary extent on X and let T(k)=2⌊(k+1−(t mod 2))/2⌋. This is the total X would achieve with two gains per eligible step before date k. In particular T(t)=t−(t mod 2), T(n)=T(t)+2.

* `centered_color61` cancels the central coordinate in the three-face bound. It gives X(n)+C(t) ≤ T(n)+2. As C(t) ≥ 3, X(n) < T(n).
* `cross_exists61` takes the latest date p ≤ n with X(p) ≥ T(p). A zero ordinary gain is impossible under the mass hypothesis. It follows that p < t has the parity of t, X(p)=T(p), step p is a singleton, and m(p) ≥ 2p+1. Every date from p+1 through n is strictly below the X target.
* `crossing_sandwich63` proves that both neighboring steps p−1 and p+1 gain in all three Y directions. The forward and reverse two-step bounds separately rule out a neighboring pair. Either would force the Y extent too low for the assumed total mass. The same argument applies to a singleton anywhere on a sign at or below its own target, with the corresponding prefix hypotheses.

## Movement continuing into a first deficit

Write Wᵢ=Mᵢ(n)+M₋ᵢ(n), Dᵢ=n−Wᵢ. Let Lᵢ be the start of the last uninterrupted run of height moves through step t+1, and Pᵢ=Mᵢ(Lᵢ).

* `ages_fork61` gives Lᵢ+2Dᵢ ≤ t for i=b,c by combining the two projected wing prices with height-speed limits. Since m(n)=2n, D_b+D_c=W_a. Therefore `held61` fixes one wing active for every step from t−W_a through t+1, at least ⌊n/2⌋+2 steps by the width floor.
* Missing a wing at an earlier eligible step k forces Dᵢ ≥ 1 and k+2+2Dᵢ ≤ t. Thus any earlier singleton of sign X satisfies k+4 ≤ t. If the singleton was d, both wings missed and 2k+4 ≤ t.
* `central_bill61` gives L_a+4+2 bonus(a)+2(M_d(n)+P_b+P_c) ≤ n. At the crossing p at least one wing missed. Substituting the missed wing’s earlier extent and the speed limit on the other yields L_a+p+4+bonus(a) ≤ n in `central_gap61`. `paid_spacing61` records the version retaining the other wing’s price and sign excess.

The first-deficit statements are necessary conditions. They leave open whether any admissible history reaches a first deficit.

## Dependencies

First replay [note 20 on the two then one ordering](https://github.com/jamesl34j/left-to-solve-biology/blob/8b6ffab248290ecad1bddf232dc5dda90309a5aa/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-20.md) and its linked sources. This uses the same model, ordinary coordinates and credit accounting. The new files below include the reverse ordering, the independent historical budget, and the crossing and parity proofs.

## Checking the proof

Use Lean and Mathlib 4.33.1. Extract the Lean blocks below under their headings in order. Keep the current directory and the compiled dependencies on LEAN_PATH. For each module X check the exit status and axiom reports from

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Only propext, Classical.choice and Quot.sound occur in the reported axiom lists.

## ReverseStrips62.lean

```lean
import BundleCenter60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

structure Reverse62 (s : Strategy) (t : ℕ) (a b c d : D) : Prop where
  first : plus s t univ = {a}
  second : plus s (t+1) univ = {b,c}
  side : sides (opp b) c d

lemma reverse_color62 (h : Reverse62 s t a b c d) :
    bonus a + bonus b = 1 ∧ bonus b = (t:ℤ)%2 := by
  have x : a ∈ plus s t univ := by rw [h.first]; simp
  have y : b ∈ plus s (t+1) univ := by rw [h.second]; simp
  have z := bonus_pair50 x y
  have u := (range_step49.mp x).2
  have v : bonus a = 0 ∨ bonus a = 1 := by unfold bonus; split <;> simp
  omega

lemma reverse_distinct62 (h : Reverse62 s t a b c d) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have u := (reverse_color62 h).1
  have v := (labels60 h.side).2.2.2.1
  refine ⟨?_,?_,(labels60 h.side).1⟩
  · intro e
    rw [e] at u
    omega
  intro e
  rw [e] at u
  omega

theorem reverse_exists62 (one : (plus s t univ).card = 1)
    (two : (plus s (t+1) univ).card = 2) :
    ∃ a b c d, Reverse62 s t a b c d := by
  obtain ⟨b,c,ne,e⟩ := card_eq_two.mp two
  obtain ⟨a,g⟩ := card_eq_one.mp one
  have p : b ∈ plus s (t+1) univ := by rw [e]; simp
  have q : c ∈ plus s (t+1) univ := by rw [e]; simp
  have r : a ∈ plus s t univ := by rw [g]; simp
  have u := bonus_pair50 r p
  have v := bonus_pair50 r q
  obtain ⟨d,h⟩ := label_complete60 ne (by omega)
  exact ⟨a,b,c,d,g,e,h⟩

theorem reverse_live62 (h : Reverse62 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) :
    persistent50 s t (t+1) = ({a,b,c} : Finset D) := by
  have lower := shared_three50 (t:=t) (s:=s) (Or.inr large)
  have sub := common_gains50 s t
  rw [h.first,h.second,singleton_union] at sub
  have x := card_insert_le a ({b,c} : Finset D)
  have y := card_insert_le b ({c} : Finset D)
  rw [card_singleton] at y
  exact eq_of_subset_of_card_le sub (by omega)

set_option maxHeartbeats 4000000 in
lemma only_step62 {p q : V} (e : p ∈ nbrs q) :
    ∃ i : D, ∀ j : D, value j q < value j p → j = i := by
  rcases q with ⟨x,y,u⟩
  fin_cases u <;> simp [nbrs] at e <;> rcases e with rfl|rfl|rfl
  · refine ⟨2,?_⟩
    intro j
    fin_cases j <;> simp [value,X,Y,Z,bit]
  · refine ⟨0,?_⟩
    intro j
    fin_cases j <;> simp [value,X,Y,Z,bit]
    omega
  · refine ⟨1,?_⟩
    intro j
    fin_cases j <;> simp [value,X,Y,Z,bit]
    omega
  · refine ⟨5,?_⟩
    intro j
    fin_cases j <;> simp [value,X,Y,Z,bit]
  · refine ⟨3,?_⟩
    intro j
    fin_cases j <;> simp [value,X,Y,Z,bit] <;> omega
  · refine ⟨4,?_⟩
    intro j
    fin_cases j <;> simp [value,X,Y,Z,bit] <;> omega

set_option maxHeartbeats 2000000 in
/-- A point witnessing a new ordinary maximum can be assigned to that
    direction. Its other ordinary coordinates cannot be new maxima. -/
lemma unique_gain62 {p : V} (hit : p ∈ burn s (n+1)) (out : M s n i < value i p)
    (ne : d ≠ i) : value d p ≤ M s n d := by
  rw [burn_step] at hit
  rcases mem_union.mp hit with old|fresh
  · exact peak_lb _ old
  obtain ⟨q,h,e⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
  have z : value i q < value i p := lt_of_le_of_lt (peak_lb _ h) out
  suffices value d p ≤ value d q from this.trans (peak_lb _ h)
  obtain ⟨_,u⟩ := only_step62 e
  exact le_of_not_gt (fun m => ne ((u d m).trans (u i z).symm))

open scoped Classical in
noncomputable def strip62 (s : Strategy) (n : ℕ) (i : D) :=
  (front s n {i}).filter (fun p => ∀ d, d ≠ i → value d p ≤ M s n d)

lemma strip_size62 (s : Strategy) (n : ℕ) (i : D) :
    ((strip62 s n i).card:ℤ) + M s n i ≤ M s n (left i) + M s n (right i) + bonus i := by
  apply segment_cap50 (filter_subset _ _)
  exact fun _ m => (mem_filter.mp m).2

lemma strip_cover62 {S : Finset D} (gains : plus s n univ ⊆ S) :
    front s n S ⊆ S.biUnion (strip62 s n) := by
  intro p m
  obtain ⟨h,i,u,v⟩ := mem_filter.mp m
  by_cases ok : ∀ d, value d p ≤ M s n d
  · exact mem_biUnion.mpr ⟨i,u,mem_filter.mpr ⟨mem_filter.mpr
      ⟨h,i,mem_singleton_self _,v⟩,fun d _ => ok d⟩⟩
  push Not at ok
  obtain ⟨d,q⟩ := ok
  have z := gain_at50 h q
  exact mem_biUnion.mpr ⟨d,gains z.1,mem_filter.mpr ⟨z.2,fun _ ne => unique_gain62 h q ne⟩⟩

/-- Sum the lengths of the three strips using only the middle-date
    coordinate bounds, even though two directions gain next. -/
theorem strips62 (h : Reverse62 s t a b c d) :
    ((front s (t+1) {a,b,c}).card:ℤ) + M s (t+1) a + M s (t+1) b + M s (t+1) c ≤
      M s (t+1) (left a) + M s (t+1) (right a) + M s (t+1) (left b) +
      M s (t+1) (right b) + M s (t+1) (left c) + M s (t+1) (right c) +
      bonus a + bonus b + bonus c := by
  have g : plus s (t+1) univ ⊆ {a,b,c} := by rw [h.second]; exact subset_insert _ _
  have x := (card_le_card (strip_cover62 g)).trans (card_biUnion_le)
  obtain ⟨ab,ac,bc⟩ := reverse_distinct62 h
  simp [ab,ac,bc] at x
  have p := strip_size62 s (t+1) a
  have q := strip_size62 s (t+1) b
  have r := strip_size62 s (t+1) c
  omega

theorem reverse_cap62 (h : Reverse62 s t a b c d) :
    M s (t+1) b + M s (t+1) c + breadth50 s (t+1) a +
      credit s t univ + bonus a ≤ (t:ℤ)+4 + M s (t+1) (opp d) := by
  have g := two_turn_front50 s t
  have x := plus_mass s t univ
  rw [h.first,h.second,singleton_union] at g
  rw [h.first] at x
  have avail := seen_le s (t+1)
  have cap := strips62 h
  have c₁ := (reverse_color62 h).1
  have eq := signs50 (M s (t+1)) c₁
  change _ = mass s (t+1) univ at eq
  obtain ⟨_,_,_,e,_,_,y⟩ := labels60 h.side
  have side : M s (t+1) (left c) + M s (t+1) (right c) =
      M s (t+1) (opp b) + M s (t+1) (opp d) := by
    rcases y with ⟨y,z⟩|⟨y,z⟩
    · rw [y,z]
    rw [y,z]
    omega
  unfold breadth50
  omega

#print axioms strip_cover62
#print axioms reverse_cap62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## ReversePrice62.lean

```lean
import ReverseStrips62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

theorem reserve_cap62 (h : Reverse62 s t a b c d) :
    M s (t+1) b + M s (t+1) c + M s (t+1) a + M s (t+1) (opp a) +
      bonus a ≤ (t:ℤ)+1 + M s (t+1) (opp d) := by
  have x := reverse_cap62 h
  have y : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le t))
  unfold breadth50 at x
  omega

lemma split_side62 (h : Reverse62 s t a b c d) (split : opp a = c) : sides a b d := by
  have g := h.side
  rw [show a = opp c by rw [←split,(opp_facts a).2]]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide

lemma away62 (h : Reverse62 s t a b c d) (split : opp a = c) :
    d ∉ ({a,b,c}:Finset D) ∧ opp d ∉ ({a,b,c}:Finset D) := by
  have side := split_side62 h split
  rw [←split]
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide

theorem group_price62 (h : Reverse62 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (split : opp a=c) :
    mass s (t+1) univ + 1 + charge60 s (t+2) a b c ≤
      (t:ℤ) + M s (t+1) b + M s (t+1) c + M s (t+1) a := by
  let G := ({a,b,c}:Finset D)
  let S := univ \ G
  have keep := reverse_live62 h large
  obtain ⟨df,ef⟩ := away62 h split
  have delay (i:D) (m:i∈G) : pause s (t+2) i ≤ t := by
    have on:i∈persistent50 s t (t+1) := by rw [keep]; exact m
    rcases pause_cases s (t+2) i with q|⟨l,g⟩
    · omega
    by_contra! late
    exact g (mem_filter.mp ((mem_filter.mp on).2 _ (by omega) (by omega))).2
  have hist := history (c:=d) (n:=t) s (t+2) G S
    (fun i m x => (mem_sdiff.mp x).2 m) (mem_sdiff.mpr ⟨mem_univ _,df⟩)
    (mem_sdiff.mpr ⟨mem_univ _,ef⟩) delay
  have total := through60 s t S
  have stop : front s (t+1) (S ∩ persistent50 s t (t+1)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p m
    obtain ⟨_,i,mi,_⟩ := mem_filter.mp m
    rw [keep] at mi
    exact (mem_sdiff.mp (mem_inter.mp mi).1).2 (mem_inter.mp mi).2
  rw [stop,card_empty] at total
  have z : mass s (t+1) S + mass s (t+1) G = mass s (t+1) univ := sum_sdiff (subset_univ _)
  obtain ⟨ab,ac,bc⟩ := reverse_distinct62 h
  have p : ∑ i ∈ G, paid s (t+2) i = charge60 s (t+2) a b c := by
    simp [G,ab,ac,bc,charge60,add_assoc]
  have m : mass s (t+1) G = M s (t+1) a + M s (t+1) b + M s (t+1) c := by
    simp [G,ab,ac,bc,mass,add_assoc]
  have wall := seen_le s (t+1)
  omega

theorem separation62 (h : Reverse62 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (split : opp a=c) :
    M s (t+1) (opp a) + 2 + bonus a + charge60 s (t+2) a b c ≤
      M s (t+1) (opp d) := by
  have u := group_price62 h large split
  have v := reserve_cap62 h
  omega

theorem pair_front62 (h : Reverse62 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) :
    mass s (t+1) univ + 1 + paid s (t+2) c ≤
      (t:ℤ) + M s (t+1) c + (front s (t+1) {a,b}).card := by
  have keep := reverse_live62 h large
  have charge := last_charge60 s t c (by rw [keep]; simp)
  have x := through60 s t (univ.erase c)
  have z := seen_le s (t+1)
  have e : (univ.erase c) ∩ persistent50 s t (t+1) = ({a,b} : Finset D) := by
    obtain ⟨_,ac,bc⟩ := reverse_distinct62 h
    rw [keep]
    ext v
    simp only [mem_inter,mem_erase,mem_univ,and_true,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ne,m⟩
      exact m.imp_right (fun e => e.resolve_right ne)
    rintro (rfl|rfl)
    · exact ⟨ac,Or.inl rfl⟩
    exact ⟨bc,Or.inr (Or.inl rfl)⟩
  rw [e,show mass s (t+1) (univ.erase c) = mass s (t+1) univ - M s (t+1) c by
    unfold mass; rw [sum_erase_eq_sub (mem_univ c)]] at x
  omega

theorem split_pair62 (h : Reverse62 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (split : opp a=c) :
    M s (t+1) a + M s (t+1) b + M s (t+1) (opp b) + paid s (t+2) c ≤ t := by
  have side := split_side62 h split
  have f := pair_front62 h large
  have w := proj_card s (t+1) side
  have fix (j : D) (ne : j ∉ ({a,b,c}:Finset D)) : M s (t+1+1) j = M s (t+1) j := by
    apply le_antisymm _ (peak_mono _ _ (Nat.le_succ _))
    apply le_of_not_gt
    intro out
    have g : j ∈ plus s (t+1) univ := mem_filter.mpr ⟨mem_univ _,gain_iff.mpr out⟩
    rw [h.second] at g
    exact ne (mem_insert_of_mem g)
  obtain ⟨u,v⟩ := away62 h split
  rw [fix d u,fix _ v] at w
  have eq := side_mass s (t+1) side
  rw [split] at eq
  omega

#print axioms group_price62
#print axioms split_pair62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## ReverseOrder62.lean

```lean
import ReversePrice62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

theorem split_order62 (h : Reverse62 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (split : opp a=c) :
    lastIdle s (t+2) b < lastIdle s (t+2) c := by
  let r := lastIdle s (t+2) c
  have n : r ≤ t := ongoing60 (by rw [reverse_live62 h large]; simp)
  obtain ⟨_,_,_,same,_,_,adj⟩ := labels60 h.side
  have close : opp d = left c ∨ opp d = right c := by
    rcases adj with ⟨_,u⟩|⟨_,u⟩
    · exact Or.inr u
    exact Or.inl u
  have edge (v : V) : height (opp d) v = height c v + 2*value b v := by
    rcases adj with ⟨u,z⟩|⟨u,z⟩
    · rw [z,(adjacent_rel c v).2,← u,flip]
      omega
    rw [z,(adjacent_rel c v).1,← u,flip]
    omega
  have step := transverse (s:=s) (i:=c) (j:=b) (show r ≤ t+1 by omega)
    (fun k l g => (idle_bounds s (t+2) c).2.2 k l (by omega)) close edge
  have u := separation62 h large split
  rw [split] at u
  have z := (reverse_color62 h).1
  have pos := price_pos60 s (t+2) a b c
  unfold charge60 at u
  by_contra! late
  have v : M s r b ≤ paid s (t+2) b := by
    rw [← (idle_bounds s (t+2) b).2.1]
    exact peak_mono _ _ late
  omega

theorem swap_order62 (h : Reverse62 s t a b c d) (high : before60 s (t+2))
    (split : opp a=c) :
    lastIdle s (t+2) c < lastIdle s (t+2) a := by
  have large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ := by
    have := high (t+1) (by omega)
    omega
  let r := lastIdle s (t+2) c
  have n : r ≤ t := ongoing60 (by rw [reverse_live62 h large]; simp)
  have earlier : lastIdle s (t+2) b < r := split_order62 h large split
  by_contra! late
  have len := tandem60 (t:=t) s a b (reverse_color62 h).1 late earlier.le (by omega)
  have clock := split_pair62 h large split
  have side : sides a b d := by
    have g := h.side
    rw [show a = opp c by rw [←split,(opp_facts a).2]]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide
  have size := high r (by omega)
  rw [side_mass s r side,split] at size
  have p : M s r c = paid s (t+2) c := (idle_bounds s (t+2) c).2.1
  have gap := range_limit60 s r d
  have old : M s r (opp b) ≤ M s (t+1) (opp b) := peak_mono _ _ (by omega)
  change M s (t+1) a + M s (t+1) b + r = M s r a + M s r b + (t:ℤ)+1 at len
  omega

/-- Split triples are impossible before a first deficit. The narrow
    axis through a and c at the latter's restart violates width_floor60. -/
theorem no_split_reverse62 (h : Reverse62 s t a b c d) (prior : before60 s (t+2))
    (split : opp a=c) : False := by
  have large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ := by
    have := prior (t+1) (by omega)
    omega
  let r := lastIdle s (t+2) c
  have n : r ≤ t := ongoing60 (by rw [reverse_live62 h large]; simp)
  have order : r < lastIdle s (t+2) a := swap_order62 h prior split
  have size := width_floor60 (s:=s) (n:=r) (fun k hk => prior k (by omega)) a
  unfold breadth50 at size
  rw [split] at size
  have old : M s r a ≤ paid s (t+2) a := by
    rw [← (idle_bounds s (t+2) a).2.1]
    exact peak_mono _ _ order.le
  have p : M s r c = paid s (t+2) c := (idle_bounds s (t+2) c).2.1
  have run := height_run (s:=s) (d:=c) (show r ≤ t+1 by omega)
    (fun k l u => (idle_bounds s (t+2) c).2.2 k l (by omega))
  have bound := bonus_upper s (t+1) c
  have low := short_step s r c
  change 2*M s r c - bonus c ≤ H s r c at low
  have sep := separation62 h large split
  rw [split] at sep
  unfold charge60 at sep
  have speed := travel_cap60 s (t+1) (opp d)
  have f := (reverse_color62 h).1
  have g := (labels60 h.side).2.2.2.2.2.1
  have a₀ : 0 ≤ bonus a := by unfold bonus;split <;> simp
  have pos := price_pos60 s (t+2) a b c
  omega

lemma orient62 (h : Reverse62 s t a b c d) :
    opp a = b ∨ opp a = c ∨ opp a = d := by
  have q : ∀ a b c d : D, sides (opp b) c d → bonus a + bonus b = 1 →
      opp a = b ∨ opp a = c ∨ opp a = d := by
    intro a b c d w
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> fin_cases a <;> decide
  exact q a b c d h.side (reverse_color62 h).1

theorem exchange62 (h : Reverse62 s t a b c d) : Reverse62 s t a c b d := by
  refine ⟨h.first,?_,?_⟩
  · rw [h.second,pair_comm]
  have p := h.side
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide

/-- A 1,2 step pattern before any earlier deficit cannot contain
    opposite directions. Equivalently, the singleton has to be the
    central direction flanked by the last two gains. -/
theorem reverse_center62 (h : Reverse62 s t a b c d) (prior : before60 s (t+2)) :
    opp a = d ∧ sides a b c := by
  have eq : opp a = d := by
    rcases orient62 h with p|p|p
    · exact (no_split_reverse62 (exchange62 h) prior p).elim
    · exact (no_split_reverse62 h prior p).elim
    exact p
  refine ⟨eq,?_⟩
  have w := h.side
  rw [show a = opp d by rw [←eq,(opp_facts a).2]]
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide

theorem reverse_low62 (h : Reverse62 s t a b c d) (prior : before60 s (t+2)) :
    M s (t+1) b + M s (t+1) c + M s (t+1) d + bonus a ≤ (t:ℤ)+1 := by
  have z := reserve_cap62 h
  have eq := (reverse_center62 h prior).1
  have e : opp d = a := by rw [←eq,(opp_facts a).2]
  rw [eq,e] at z
  omega

#print axioms no_split_reverse62
#print axioms reverse_center62
#print axioms reverse_low62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Blocks60.lean

```lean
import GrowthProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}


/-- Width already accumulated by a set of directions, less the size
of the current front on that set. This quantity can be negative. -/
noncomputable def debt60 (s : Strategy) (n : ℕ) (S : Finset D) : ℤ :=
  mass s n S - (front s n S).card

theorem discharge60 (s : Strategy) (n : ℕ) (A B : Finset D) (apart : Disjoint A B) :
    credit s n (A ∪ B) + debt60 s n A ≤ credit s n B := by
  have sub : front s n (A ∪ B) ⊆ front s n A ∪ front s n B := by
    intro p m
    obtain ⟨hit,i,hi,g⟩ := mem_filter.mp m
    rcases mem_union.mp hi with a|b
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,i,a,g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hit,i,b,g⟩)
  have p := (card_le_card sub).trans (card_union_le _ _)
  unfold credit debt60 mass
  rw [sum_union apart]
  omega

/-- Every disjoint block can use its own observation date. The right
side keeps the full credit of the directions outside the blocks. -/
theorem disjoint_history60 {ι : Type} (s : Strategy) (A : Finset ι) (S : Finset D)
    (F : ι → Finset D) (f : ι → ℕ) (rt : r ≤ t)
    (apart : ∀ i ∈ A, Disjoint (F i) S)
    (separate : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (F i) (F j))
    (dates : ∀ i ∈ A, r ≤ f i ∧ f i ≤ t) :
    credit s r (A.biUnion F ∪ S) + (∑ i ∈ A, debt60 s (f i) (F i)) ≤ credit s t S := by
  classical
  induction A using Finset.strongInductionOn generalizing S t with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with e|h
    · simp only [e,biUnion_empty,empty_union,sum_empty,add_zero]
      exact credit_mono s S rt
    obtain ⟨i,mi,big⟩ := exists_max_image A f h
    have h₁ (j : ι) (e : j ∈ A.erase i) := (mem_erase.mp e).2
    have p := ih (A.erase i) (erase_ssubset mi) (S:=F i ∪ S) (dates i mi).1
      (fun j e => disjoint_union_right.mpr
        ⟨separate j (h₁ j e) i mi (mem_erase.mp e).1, apart j (h₁ j e)⟩)
      (fun j e k g => separate j (h₁ j e) k (h₁ k g))
      (fun j e => ⟨(dates j (h₁ j e)).1,big j (h₁ j e)⟩)
    have same : (A.erase i).biUnion F ∪ (F i ∪ S) = A.biUnion F ∪ S := by
      rw [← union_assoc,union_comm _ (F i),← biUnion_insert,insert_erase mi]
    rw [same] at p
    have u := discharge60 s (f i) (F i) S (apart i mi)
    have y : credit s (f i) S ≤ credit s t S := credit_mono s S (dates i mi).2
    rw [←add_sum_erase A _ mi]
    omega

#print axioms disjoint_history60

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Peak60.lean

```lean
import Blocks60
import JointCost

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}


theorem trajectory60 (s : Strategy) (t : ℕ) (g : D → ℤ)
    (witness : ∀ i, ∃ k ≤ t, g i ≤ debt60 s k {i}) :
    3 + (∑ i : D, g i) ≤ (seen s t).card := by
  choose f h using witness
  have z := disjoint_history60 s univ ∅ (fun i : D => {i}) f (Nat.zero_le t) (by simp)
    (by intro i _ j _ ne;simpa using ne) (fun i _ => ⟨Nat.zero_le _,(h i).1⟩)
  have b : (univ:Finset D).biUnion (fun i => {i}) = univ := by ext; simp
  have c : credit s t ∅ = (seen s t).card := by simp [credit,mass,front]
  rw [b,union_empty,c] at z
  exact le_trans (add_le_add (first_credit s) (sum_le_sum (fun i _ => (h i).2))) z

noncomputable def peakDebt60 (s : Strategy) (t : ℕ) (i : D) : ℤ :=
  (range (t+1)).sup' (by simp) (fun k => debt60 s k {i})

theorem peakDebt_bound60 (s : Strategy) (t : ℕ) :
    3 + (∑ i : D, peakDebt60 s t i) ≤ (seen s t).card := by
  apply trajectory60
  intro i
  obtain ⟨k,m,h⟩ := exists_max_image (range (t+1)) (fun r => debt60 s r {i}) (by simp)
  refine ⟨k,Nat.le_of_lt_succ (mem_range.mp m),?_⟩
  unfold peakDebt60
  apply sup'_le
  exact fun j a => h j a

theorem debt_peak60 (s : Strategy) (i : D) (nt : n ≤ t) :
    debt60 s n {i} ≤ peakDebt60 s t i :=
  le_sup' (fun k => debt60 s k {i}) (mem_range.mpr (Nat.lt_succ_of_le nt))

/-- Every positive excursion of this second difference consumes
part of the same guard budget, even at unrelated observation dates. -/
theorem second_diff60 (s : Strategy) (i : D) (nt : n ≤ t) :
    2*M s n i - M s (n+1) (left i) - M s (n+1) (right i) - bonus i ≤ peakDebt60 s t i := by
  apply le_trans _ (debt_peak60 s i nt)
  have a : sides i (left i) (right i) := Or.inl ⟨rfl,rfl⟩
  have b := any_capacity s n a
  unfold debt60 mass
  rw [sum_singleton]
  omega

theorem pause_bound60 (off : ¬active s n d) (nt : n ≤ t) :
    M s n d ≤ peakDebt60 s t d := by
  have h := debt_peak60 s d nt
  simpa [debt60,mass,empty_side off] using h

#print axioms peakDebt_bound60
#print axioms second_diff60
#print axioms pause_bound60

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Color61.lean

```lean
import BundleWidth60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


def gainSet61 (t : ℕ) : Finset D := univ.filter (fun i => bonus i ≠ (t:ℤ)%2)

def target61 (t k : ℕ) : ℤ := 2*(((k:ℤ)+1-((t:ℤ)%2))/2)

theorem color_step61 (s : Strategy) (t k : ℕ) :
    mass s (k+1) (gainSet61 t) = mass s k (gainSet61 t) +
      if (k:ℤ)%2 = (t:ℤ)%2 then ((plus s k univ).card:ℤ) else 0 := by
  rw [plus_mass]
  split
  · rename_i same
    have eq : plus s k (gainSet61 t) = plus s k univ := by
      refine Subset.antisymm ?_ ?_
      · exact fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      intro i m
      have p := (range_step49.mp m).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,(mem_filter.mp m).2⟩
    rw [eq]
  rename_i diff
  have empty : plus s k (gainSet61 t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i m
    have p : bonus i ≠ (t:ℤ)%2 := (mem_filter.mp (mem_filter.mp m).1).2
    have q := (range_step49.mp (show i ∈ plus s k univ from
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)).2
    rcases (show bonus i = 0 ∨ bonus i = 1 by unfold bonus;split <;> simp) with h|h <;> omega
  simp [empty]

theorem fork_set61 (h : Fork60 s t a b c d) : gainSet61 t = {b,c,d} := by
  have f : ∀ b c d : D, sides (opp b) c d →
      ∀ i : D, (bonus i=bonus b ↔ i ∈ ({b,c,d} : Finset D)) := by
    unfold sides
    decide
  ext i
  simp only [gainSet61,mem_filter,mem_univ,true_and]
  rw [←f b c d h.side i]
  have u := (colors_fork60 h).2.1
  have v : bonus i = 0 ∨ bonus i = 1 := by unfold bonus;split <;> simp
  omega

/-- A centered 2,1 crossing leaves the color of the initial pair
strictly below two gains per eligible step. -/
theorem centered_color61 (h : Fork60 s t a b c d) (center : opp a = d) :
    mass s (t+1) (gainSet61 t) + credit s t univ ≤ target61 t (t+1) + 2 := by
  have x := bundle60 h
  have p := (colors_fork60 h).2.2
  obtain ⟨bc,bd,cd,_⟩ := labels60 h.side
  unfold breadth50 at x
  rw [←center,(opp_facts a).2] at x
  rw [center] at x
  rw [fork_set61 h]
  simp only [mass,sum_insert (show b ∉ ({c,d} : Finset D) by simp [bc,bd]),
    sum_insert (show c ∉ ({d} : Finset D) by simp [cd]),sum_singleton]
  unfold target61
  omega

#print axioms centered_color61

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Cross61.lean

```lean
import Color61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


/-- The last date on which the color that will gain twice is at
or above its target. All comparisons use ordinary coordinate widths. -/
structure Cross61 (s : Strategy) (t p : ℕ) : Prop where
  early : p < t
  parity : (p:ℤ)%2 = (t:ℤ)%2
  one : (plus s p univ).card = 1
  high : 2*(p:ℤ)+1 ≤ mass s p univ
  eq : mass s p (gainSet61 t) = (p:ℤ) - (p:ℤ)%2
  later : ∀ k, p < k → k ≤ t+1 → mass s k (gainSet61 t) < target61 t k

theorem cross_exists61 (h : Fork60 s t a b c d) (center : opp a = d)
    (prior : before60 s (t+2)) : ∃ p, Cross61 s t p := by
  have x := centered_color61 h center
  have z : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le _))
  let A := (range (t+2)).filter (fun k => target61 t k ≤ mass s k (gainSet61 t))
  have m : 0 ∈ A := by
    have e : mass s 0 (gainSet61 t) = 0 :=
      sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold target61;omega⟩
  obtain ⟨p,e,top⟩ := exists_max_image A id ⟨0,m⟩
  have low := (mem_filter.mp e).2
  have bound := mem_range.mp (mem_filter.mp e).1
  have pt : p ≤ t := by
    by_contra! gt
    rw [show p=t+1 by omega] at low
    omega
  have after (k : ℕ) (pk : p < k) (kt : k ≤ t+1) :
      mass s k (gainSet61 t) < target61 t k := by
    by_contra! high
    have g : k ≤ p := top k (mem_filter.mpr ⟨mem_range.mpr (by omega),high⟩)
    omega
  have q := after (p+1) (by omega) (by omega)
  have step := color_step61 s t p
  have large := prior p (by omega)
  have next := prior (p+1) (by omega)
  have gain : 1 ≤ (plus s p univ).card := by
    by_contra! off
    have g := (width_ceiling49 (s:=s) (t:=p) (by omega)).1
    omega
  unfold target61 at q low
  split at step
  · rename_i par
    have one : (plus s p univ).card = 1 := by omega
    have lt : p < t := by
      by_contra! bad
      rw [show p=t by omega,h.first,card_pair (labels60 h.side).1] at one
      omega
    have inc := plus_mass s p univ
    exact ⟨p,lt,par,one,by omega,by omega,after⟩
  omega

#print axioms cross_exists61

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Triple61.lean

```lean
import Cross61
import BundleCenter60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


theorem group_total61 (s : Strategy) (t p n : ℕ) (op : (p:ℤ)%2 ≠ (t:ℤ)%2) :
    mass s n (gainSet61 p) + mass s n (gainSet61 t) = mass s n univ := by
  have e : univ \ gainSet61 t = gainSet61 p := by
    ext i
    simp only [mem_sdiff,gainSet61,mem_filter,mem_univ,true_and,not_not]
    have a : bonus i=0 ∨ bonus i=1 := by unfold bonus;split <;> simp
    omega
  unfold mass
  rw [←e]
  exact sum_sdiff (subset_univ _)

theorem gains_three61 (s : Strategy) (t : ℕ) : (plus s t univ).card ≤ 3 := by
  have sub : plus s t univ ⊆ gainSet61 t := fun i h =>
    mem_filter.mpr ⟨mem_univ _,(range_step49.mp h).2⟩
  apply le_trans (card_le_card sub)
  unfold gainSet61
  rcases show (t:ℤ)%2=0 ∨ (t:ℤ)%2=1 by omega with e|e <;> rw [e] <;> decide

/-- Up to and including the first deficit, a singleton on a color
which has not exceeded its target must follow a triple. -/
theorem force_three61 (one : (plus s (q+1) univ).card = 1) (prior : before60 s (q+2))
    (small : mass s (q+1) (gainSet61 t) ≤ target61 t (q+1))
    (par : ((q:ℤ)+1)%2 = (t:ℤ)%2) :
    (plus s q univ).card = 3 := by
  have start := prior q (by omega)
  have mid := prior (q+1) (by omega)
  have pos : 2 ≤ (plus s q univ).card := by
    by_contra! few
    rcases show (plus s q univ).card=0 ∨ (plus s q univ).card=1 by omega with e|e
    · have x := (width_ceiling49 e).1
      omega
    have x := adjacent_singles50 e one
    omega
  have top := gains_three61 s q
  by_contra! ne
  obtain ⟨i,j,k,l,f⟩ := fork_exists60 (s:=s) (t:=q) (by omega) one
  have x := centered_color61 f (only_center60 f prior).1
  have z : 3 ≤ credit s q univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le _))
  have y := group_total61 s t q (q+1) (by omega)
  unfold target61 at x small
  omega

theorem cross_triple61 (witness : Cross61 s t p) (prior : before60 s (t+2)) :
    ∃ q, p=q+1 ∧ (plus s q univ).card=3 := by
  cases p with
  | zero =>
    have m : mass s 0 univ = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).1
    have h := witness.high
    omega
  | succ q =>
    have u := witness.early
    have x := witness.eq
    have d := witness.parity
    exact ⟨q,rfl,force_three61 witness.one (t:=t)
      (fun k l => prior k (by omega)) (by unfold target61;omega) (by omega)⟩

#print axioms force_three61
#print axioms cross_triple61

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Wing61.lean

```lean
import Triple61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


noncomputable def loss61 (s : Strategy) (n : ℕ) (i : D) : ℤ :=
  (n:ℤ) - breadth50 s n i

theorem wing_age61 (active' : active s (t+1) i)
    (price : (t:ℤ)+2 + paid s (t+2) i ≤ 2*M s (t+1) i + M s (t+1) (opp i)) :
    (lastIdle s (t+2) i:ℤ) + 2*loss61 s (t+1) i ≤ t := by
  have lt : lastIdle s (t+2) i ≤ t+1 := by
    by_contra! gt
    have u := (idle_bounds s (t+2) i).1
    obtain ⟨k,e,off⟩ := last_idle_step39 s (t+2) i (by omega)
    exact off (by rw [show k=t+1 by omega]; exact active')
  have h := height_walk50 s (t+1) i lt
  have x := bonus_upper s (lastIdle s (t+2) i) i
  rw [(idle_bounds s (t+2) i).2.1] at x
  have y : 2*M s (t+1) i - bonus i ≤ H s (t+1) i := short_step s _ _
  unfold loss61 breadth50
  omega

theorem ages_fork61 (h : Fork60 s t a b c d) (prior : before60 s (t+2)) :
    (lastIdle s (t+2) b:ℤ) + 2*loss61 s (t+1) b ≤ t ∧
    (lastIdle s (t+2) c:ℤ) + 2*loss61 s (t+1) c ≤ t := by
  have keep := latest_three60 h (by have := prior (t+1) (by omega);omega)
  have move (j : D) (m : j ∈ ({a,b,c} : Finset D)) : active s (t+1) j := by
    rw [←keep] at m
    exact (mem_filter.mp ((mem_filter.mp m).2 (t+1) (by omega) le_rfl)).2
  obtain ⟨u,v⟩ := both_wings60 h prior
  exact ⟨wing_age61 (move b (by simp)) u,wing_age61 (move c (by simp)) v⟩

theorem losses61 (h : Fork60 s t a b c d)
    (prior : before60 s (t+2)) (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    loss61 s (t+1) b + loss61 s (t+1) c = breadth50 s (t+1) a := by
  have m := (first_dip50 (prior t (by omega)) (by have := prior (t+1) (by omega);omega)
    dip).2.1
  rw [side_mass _ _ (only_center60 h prior).2] at m
  unfold loss61 breadth50
  omega

/-- In the last part of a first crossing, one of the two flanks
has been moving continuously for at least the central width plus two steps. -/
theorem held61 (h : Fork60 s t a b c d)
    (prior : before60 s (t+2)) (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    ∃ i, (i=b ∨ i=c) ∧ (∀ k, k ≤ t+1 → (t:ℤ) ≤ k + breadth50 s (t+1) a → active s k i) := by
  obtain ⟨u,v⟩ := ages_fork61 h prior
  have w := losses61 h prior dip
  by_cases le : loss61 s (t+1) c ≤ loss61 s (t+1) b
  · exact ⟨b,Or.inl rfl,fun k p q => (idle_bounds s (t+2) b).2.2 k (by omega) (by omega)⟩
  exact ⟨c,Or.inr rfl,fun k p q => (idle_bounds s (t+2) c).2.2 k (by omega) (by omega)⟩

#print axioms held61

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Space61.lean

```lean
import Wing61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


lemma miss61 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (wing : i=b ∨ i=c) (lt : p < t) (par : (p:ℤ)%2 = (t:ℤ)%2)
    (off : i ∉ plus s p univ) :
    1 ≤ loss61 s (t+1) i ∧ (p:ℤ)+2+2*loss61 s (t+1) i ≤ t := by
  have co : bonus i = ((t:ℤ)+1)%2 := by
    have u := (colors_fork60 h).2.1
    have v := (labels60 h.side).2.2.2.1
    rcases wing with rfl|rfl <;> omega
  have no : ¬active s p i := fun g =>
    off (range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,g⟩,by omega⟩)
  have l : p < lastIdle s (t+2) i := by
    by_contra! le
    exact no ((idle_bounds s (t+2) i).2.2 p le (by omega))
  have age : (lastIdle s (t+2) i:ℤ)+2*loss61 s (t+1) i ≤ t := by
    rcases wing with rfl|rfl
    · exact (ages_fork61 h prior).1
    exact (ages_fork61 h prior).2
  refine ⟨?_,by omega⟩
  unfold active at no
  have rate := height_rate s p i
  have run := height_walk50 s (t+1) i (show p+1 ≤ t+1 by omega)
  have x : 2*M s (t+1) i - bonus i ≤ H s (t+1) i := short_step s _ _
  have y := travel_cap60 s (t+1) (opp i)
  have sum : bonus i + bonus (opp i) = 1 := by fin_cases i <;> decide
  unfold loss61 breadth50
  omega

theorem gap61 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (lt : p < t) (par : (p:ℤ)%2 = (t:ℤ)%2) (one : (plus s p univ).card=1) :
    p+4 ≤ t := by
  have alt : b ∉ plus s p univ ∨ c ∉ plus s p univ := by
    obtain ⟨i,e⟩ := card_eq_one.mp one
    rw [e,mem_singleton,mem_singleton]
    by_contra! bad
    exact (labels60 h.side).1 (bad.1.trans bad.2.symm)
  rcases alt with e|e
  · obtain ⟨u,v⟩ := miss61 h prior (Or.inl rfl) lt par e
    omega
  obtain ⟨u,v⟩ := miss61 h prior (Or.inr rfl) lt par e
  omega

theorem wide_gap61 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2))
    (lt : p < t) (par : (p:ℤ)%2 = (t:ℤ)%2) (rear : plus s p univ = {d}) :
    (p:ℤ)+2+breadth50 s (t+1) a ≤ t ∧ 2*p+4 ≤ t := by
  have u := miss61 h prior (Or.inl rfl) lt par
    (by rw [rear,mem_singleton]; exact (labels60 h.side).2.1)
  have v := miss61 h prior (Or.inr rfl) lt par
    (by rw [rear,mem_singleton]; exact (labels60 h.side).2.2.1)
  have w := losses61 h prior dip
  have z := width_floor60 (s:=s) (n:=t+1) (fun k r => prior k (by omega)) a
  omega

#print axioms gap61
#print axioms wide_gap61

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Central61.lean

```lean
import Space61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


/-- Time paid to reach the last run of the central direction. -/
theorem central_bill61 (h : Fork60 s t a b c d) (prior : before60 s (t+2)) :
    (lastIdle s (t+2) a:ℤ) + 4 + 2*bonus a +
      2*(M s (t+1) d + paid s (t+2) b + paid s (t+2) c) ≤ (t:ℤ)+1 := by
  have act : active s (t+1) a :=
    (mem_filter.mp (range_step49.mp (show a ∈ plus s (t+1) univ by rw [h.second];simp)).1).2
  have lt : lastIdle s (t+2) a ≤ t+1 := by
    by_contra! gt
    have u := (idle_bounds s (t+2) a).1
    obtain ⟨k,e,off⟩ := last_idle_step39 s (t+2) a (by omega)
    exact off (by rw [show k=t+1 by omega]; exact act)
  have rate := height_walk50 s (t+1) a lt
  have cap := bonus_upper s (lastIdle s (t+2) a) a
  rw [(idle_bounds s (t+2) a).2.1] at cap
  have step := active_mass act
  have z := (colors_fork60 h).2.2
  have cost := center_gap60 h prior
  unfold charge60 at cost
  rcases (show bonus a = 0 ∨ bonus a = 1 by unfold bonus; split <;> simp) with e|e <;>
    rw [e] at step <;> omega

theorem wing_payment61 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (lt : p < t) (par : (p:ℤ)%2 = (t:ℤ)%2) (off : c ∉ plus s p univ) :
    (lastIdle s (t+2) a:ℤ) + 4 + 2*bonus a +
      2*(mass s p (gainSet61 t) - M s p b + paid s (t+2) b) ≤ (t:ℤ)+1 := by
  have x := central_bill61 h prior
  have co := (colors_fork60 h).2.1
  obtain ⟨bc,bd,cd,same,_⟩ := labels60 h.side
  have l : p ≤ lastIdle s (t+2) c := by
    by_contra! late
    have mv := (idle_bounds s (t+2) c).2.2 p (by omega) (by omega)
    exact off (range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,mv⟩,by omega⟩)
  have y : M s p c ≤ paid s (t+2) c := by
    rw [←(idle_bounds s (t+2) c).2.1]
    exact peak_mono _ _ l
  have z : M s p d ≤ M s (t+1) d := peak_mono _ _ (show p ≤ t+1 by omega)
  rw [fork_set61 h]
  simp only [mass,sum_insert (show b ∉ ({c,d} : Finset D) by simp [bc,bd]),
    sum_insert (show c ∉ ({d} : Finset D) by simp [cd]),sum_singleton]
  omega

theorem paid_spacing61 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (lt : p < t) (par : (p:ℤ)%2 = (t:ℤ)%2) (off : c ∉ plus s p univ) :
    (lastIdle s (t+2) a:ℤ) + p + 4 + bonus a + 2*paid s (t+2) b +
      2*(mass s p (gainSet61 t) - target61 t p) ≤ (t:ℤ)+1 := by
  have x := wing_payment61 h prior lt par off
  have y := travel_cap60 s p b
  have z := colors_fork60 h
  unfold target61
  omega

theorem central_gap61 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (w : Cross61 s t p) :
    (lastIdle s (t+2) a:ℤ) + p + 4 + bonus a ≤ (t:ℤ)+1 := by
  have alt : b ∉ plus s p univ ∨ c ∉ plus s p univ := by
    obtain ⟨i,e⟩ := card_eq_one.mp w.one
    rw [e,mem_singleton,mem_singleton]
    by_contra! bad
    exact (labels60 h.side).1 (bad.1.trans bad.2.symm)
  have m := w.eq
  have k := w.parity
  rcases alt with e|e
  · have z := paid_spacing61 (exchange60 h) prior w.early k e
    have u := bill_nonneg s (t+2) c
    unfold target61 at z
    omega
  have z := paid_spacing61 h prior w.early k e
  have u := bill_nonneg s (t+2) b
  unfold target61 at z
  omega

#print axioms central_gap61

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Adjacent63.lean

```lean
import Central61
import ReverseOrder62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


lemma reverse_set63 (h : Reverse62 s t a b c d) : gainSet61 (t+1) = {b,c,d} := by
  have f : ∀ b c d : D, sides (opp b) c d →
      ∀ i : D, (bonus i=bonus b ↔ i ∈ ({b,c,d} : Finset D)) := by
    unfold sides
    decide
  ext i
  simp only [gainSet61,mem_filter,mem_univ,true_and]
  rw [←f b c d h.side i]
  have u := (reverse_color62 h).2
  have v : bonus i = 0 ∨ bonus i = 1 := by unfold bonus;split <;> simp
  omega

/-- Below its own target, a singleton requires the opposite sign
to gain on all three of its directions on the next turn. -/
theorem after_three63 (one : (plus s p univ).card = 1) (prior : before60 s (p+2))
    (small : mass s p (gainSet61 t) ≤ target61 t p)
    (par : (p:ℤ)%2 = (t:ℤ)%2) :
    (plus s (p+1) univ).card = 3 := by
  have start := prior p (by omega)
  have mid := prior (p+1) (by omega)
  have pos : 2 ≤ (plus s (p+1) univ).card := by
    by_contra! few
    rcases show (plus s (p+1) univ).card=0 ∨ (plus s (p+1) univ).card=1 by omega with e|e
    · have x := (width_ceiling49 e).1
      omega
    have x := adjacent_singles50 one e
    omega
  have top := gains_three61 s (p+1)
  by_contra! ne
  obtain ⟨a,b,c,d,h⟩ := reverse_exists62 one (show (plus s (p+1) univ).card=2 by omega)
  have up := reverse_low62 h prior
  have co := reverse_color62 h
  have total := group_total61 s t (p+1) (p+1) (by omega)
  rw [reverse_set63 h] at total
  obtain ⟨bc,bd,cd,_⟩ := labels60 h.side
  have eq : mass s (p+1) {b,c,d} = M s (p+1) b + M s (p+1) c + M s (p+1) d := by
    simp only [mass,sum_insert (show b ∉ ({c,d} : Finset D) by simp [bc,bd]),
      sum_insert (show c ∉ ({d} : Finset D) by simp [cd]),sum_singleton]
    omega
  rw [eq] at total
  have step := color_step61 s t p
  rw [if_pos par,one] at step
  unfold target61 at small
  omega

theorem crossing_sandwich63 (w : Cross61 s t p) (prior : before60 s (t+2)) :
    (∃ q, p=q+1 ∧ (plus s q univ).card=3) ∧ (plus s (p+1) univ).card=3 := by
  have e := w.eq
  have k := w.parity
  have u := w.early
  exact ⟨cross_triple61 w prior,after_three63 w.one (t:=t)
    (fun i lt => prior i (by omega)) (by unfold target61;omega) k⟩

#print axioms crossing_sandwich63

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Switch63.lean

```lean
import ReverseOrder62
import Triple61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t p k n : ℕ} {a b c d : D}

theorem afterOne63 (f : Reverse62 s p a b c d) (prior : before60 s (p+2)) :
    mass s (p+1) (gainSet61 (p+1)) ≤ target61 (p+1) (p+1) := by
  have z := reverse_low62 f prior
  have color := (reverse_color62 f).2
  have angle := (reverse_color62 f).1
  obtain ⟨bc,bd,cd,_⟩ := labels60 f.side
  have e : gainSet61 (p+1) = {b,c,d} := by
    have all : ∀ b c d : D, sides (opp b) c d →
        ∀ i : D, (bonus i=bonus b ↔ i ∈ ({b,c,d} : Finset D)) := by
      unfold sides
      decide
    ext i
    simp only [gainSet61,mem_filter,mem_univ,true_and]
    rw [←all b c d f.side i]
    have v : bonus i = 0 ∨ bonus i = 1 := by unfold bonus;split <;> simp
    omega
  rw [e]
  simp only [mass,sum_insert (show b ∉ ({c,d} : Finset D) by simp [bc,bd]),
    sum_insert (show c ∉ ({d} : Finset D) by simp [cd]),sum_singleton]
  unfold target61
  omega

noncomputable def times63 (s : Strategy) (r u n : ℕ) : ℤ :=
  ((range n).filter (fun k : ℕ => (k:ℤ)%2=(r:ℤ)%2 ∧ (plus s k univ).card=u)).card

theorem tick63 (s : Strategy) (r u k : ℕ) :
    times63 s r u (k+1) = times63 s r u k +
      if (k:ℤ)%2=(r:ℤ)%2 ∧ (plus s k univ).card=u then 1 else 0 := by
  unfold times63
  rw [range_add_one,filter_insert]
  split <;> simp

theorem count63 (s : Strategy) (r : ℕ) (prior : before60 s n) :
    mass s n (gainSet61 r) = target61 r n + times63 s r 3 n - times63 s r 1 n := by
  induction n with
  | zero =>
    have x : mass s 0 (gainSet61 r)=0 :=
      sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).1
    rw [x]
    simp [times63,target61]
    omega
  | succ k ih =>
    have old := ih (fun j h => prior j (by omega))
    have cap := gains_three61 s k
    have pos : (plus s k univ).card ≠ 0 := by
      intro h
      have hi := (width_ceiling49 h).1
      have start := prior k (by omega)
      omega
    rw [color_step61,old,tick63,tick63]
    unfold target61
    split_ifs <;> omega

theorem pairBalance63 (fore : before60 s (t+2)) (lt : p < t)
    (par : (p:ℤ)%2=(t:ℤ)%2) (one : (plus s p univ).card=1)
    (pair : (plus s (p+1) univ).card=2) (two : (plus s t univ).card=2)
    (last : (plus s (t+1) univ).card=1) :
    let surplus (k : ℕ) := mass s k univ - 2*(k:ℤ)
    let net (r : ℕ) := (times63 s r 3 (t+1) - times63 s r 3 (p+1)) -
      (times63 s r 1 (t+1) - times63 s r 1 (p+1))
    surplus (p+1) + credit s t univ - 2 ≤ -net t ∧
    surplus (t+1) + credit s t univ - 2 ≤ net (p+1) := by
  obtain ⟨a,b,c,d,f⟩ := reverse_exists62 one pair
  obtain ⟨i,j,l,m,g⟩ := fork_exists60 two last
  have x := afterOne63 f (fun k l => fore k (by omega))
  have y := centered_color61 g (only_center60 g fore).1
  have op : ((p:ℤ)+1)%2 ≠ (t:ℤ)%2 := by omega
  have u := group_total61 s t (p+1) (p+1) (by omega)
  have v := group_total61 s t (p+1) (t+1) (by omega)
  have r := count63 s t (n:=p+1) (fun k h => fore k (by omega))
  have w := count63 s t (n:=t+1) (fun k h => fore k (by omega))
  have r' := count63 s (p+1) (n:=p+1) (fun k h => fore k (by omega))
  have w' := count63 s (p+1) (n:=t+1) (fun k h => fore k (by omega))
  unfold target61 at *
  dsimp only
  omega

#print axioms afterOne63
#print axioms count63
#print axioms pairBalance63
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Switching63.lean

```lean
import Switch63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t p k r u : ℕ}

theorem record63 (s : Strategy) (r u : ℕ) (pt : p ≤ t) :
    times63 s r u p ≤ times63 s r u t := by
  induction t,pt using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => rw [tick63];split <;> omega

theorem show63 (pt : p ≤ t) (lt : times63 s r u p < times63 s r u t) :
    ∃ k, p ≤ k ∧ k < t ∧ (k:ℤ)%2=(r:ℤ)%2 ∧ (plus s k univ).card=u := by
  induction t,pt using Nat.le_induction with
  | base => omega
  | succ k h ih =>
    rw [tick63] at lt
    split at lt
    · rename_i ok
      exact ⟨k,h,Nat.lt_succ_self _,ok⟩
    obtain ⟨j,l,g,w⟩ := ih (by omega)
    exact ⟨j,l,by omega,w⟩

/-- In a word 1,2,...,2,1 with the singletons on opposite parities,
both a further singleton and a triple are necessary in the interior. -/
theorem witnesses63 (fore : before60 s (t+2)) (lt : p < t)
    (par : (p:ℤ)%2=(t:ℤ)%2) (one : (plus s p univ).card=1)
    (pair : (plus s (p+1) univ).card=2) (two : (plus s t univ).card=2)
    (last : (plus s (t+1) univ).card=1) :
    (∃ k, p+1 < k ∧ k < t ∧ (k:ℤ)%2=(p:ℤ)%2 ∧ (plus s k univ).card=1) ∧
    (∃ k, p+1 < k ∧ k < t ∧ (k:ℤ)%2≠(p:ℤ)%2 ∧ (plus s k univ).card=3) := by
  have start := fore (p+1) (by omega)
  have finish := fore (t+1) (by omega)
  have credit' : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le _))
  obtain ⟨u,v⟩ := pairBalance63 fore lt par one pair two last
  dsimp only at u v
  have a := record63 s t 3 (show p+1 ≤ t+1 by omega)
  have b := record63 s (p+1) 1 (show p+1 ≤ t+1 by omega)
  obtain ⟨i,l,h,e,g⟩ := show63 (s:=s) (r:=t) (u:=1) (show p+1 ≤ t+1 by omega) (by omega)
  obtain ⟨j,m,n,f,w⟩ := show63 (s:=s) (r:=p+1) (u:=3) (show p+1 ≤ t+1 by omega) (by omega)
  have it : i ≠ t := by intro eq; subst i; omega
  have jp : j ≠ p+1 := by intro eq; subst j; omega
  exact ⟨⟨i,by omega,by omega,by omega,g⟩,⟨j,by omega,by omega,by omega,w⟩⟩

theorem switch63 (fore : before60 s (t+2)) (lt : p < t)
    (par : (p:ℤ)%2=(t:ℤ)%2) (one : (plus s p univ).card=1)
    (last : (plus s (t+1) univ).card=1)
    (next : ∀ k, p < k → k ≤ t → (plus s k univ).card ≠ 1) :
    (plus s (p+1) univ).card=3 ∨ (plus s t univ).card=3 := by
  by_contra! bad
  have pair (k : ℕ) (l : p < k) (h : k ≤ t) (ne : (plus s k univ).card ≠ 3) :
      (plus s k univ).card = 2 := by
    have a := gains_three61 s k
    have b := next k l h
    by_contra! f
    have z := (width_ceiling49 (s:=s) (show (plus s k univ).card=0 by omega)).1
    have := fore k (by omega)
    omega
  obtain ⟨k,l,h,_,z⟩ := (witnesses63 fore lt par one (pair _ (by omega) lt bad.1)
    (pair _ lt le_rfl bad.2) last).1
  exact next _ (by omega) h.le z

theorem repeat63 (fore : before60 s (p+3))
    (one : (plus s p univ).card=1) (pair : (plus s (p+1) univ).card=2)
    (last : (plus s (p+2) univ).card=1) :
    ∃ a, plus s p univ = {a} ∧ plus s (p+1) univ = {left a,right a} ∧
      plus s (p+2) univ = {a} := by
  obtain ⟨a,b,c,d,f⟩ := reverse_exists62 one pair
  obtain ⟨e,h⟩ := card_eq_one.mp last
  have g : Fork60 s (p+1) e b c d := ⟨f.second,h,f.side⟩
  obtain ⟨ea,side⟩ := reverse_center62 f (fun k l => fore k (by omega))
  have ee := (only_center60 g fore).1
  have same : e = a := by
    have u := congrArg opp (ee.trans ea.symm)
    rwa [(opp_facts e).2,(opp_facts a).2] at u
  subst e
  refine ⟨a,f.first,?_,h⟩
  rw [f.second]
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact pair_comm _ _

#print axioms witnesses63
#print axioms switch63
#print axioms repeat63
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Parity63.lean

```lean
import Switching63
import Adjacent63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t p : ℕ}

/-- If there is a singleton followed by a pair and, later, a pair
followed by a singleton of the opposite parity, a 3,1,3 subword
is forced strictly between the pairs. -/
theorem internal63 (fore : before60 s (t+2)) (lt : p < t)
    (par : (p:ℤ)%2=(t:ℤ)%2) (one : (plus s p univ).card=1)
    (pair : (plus s (p+1) univ).card=2) (two : (plus s t univ).card=2)
    (last : (plus s (t+1) univ).card=1) :
    ∃ k, p+1 < k ∧ k+2 < t ∧
      (plus s k univ).card=3 ∧ (plus s (k+1) univ).card=1 ∧
      (plus s (k+2) univ).card=3 ∧ Cross61 s t (k+1) := by
  obtain ⟨a,b,c,d,f⟩ := reverse_exists62 one pair
  obtain ⟨i,j,l,m,g⟩ := fork_exists60 two last
  obtain ⟨x,w⟩ := cross_exists61 g (only_center60 g fore).1 fore
  have after : p+1 ≤ x := by
    by_contra! small
    have first := afterOne63 f (fun k l => fore k (by omega))
    have l := fore (p+1) (by omega)
    have poor := w.later _ small (by omega)
    have exactSum := group_total61 s t (p+1) (p+1) (by omega)
    unfold target61 at first poor
    omega
  obtain ⟨⟨k,h,e⟩,z⟩ := crossing_sandwich63 w fore
  have l := w.early
  have par' := w.parity
  subst x
  have pk : p+1 ≠ k := by intro eq;rw [eq] at pair;omega
  have kt : k+2 ≠ t := by intro eq;rw [←eq] at two;omega
  exact ⟨k,by omega,by omega,e,w.one,z,w⟩

/-- All singletons on a stretch with no triples occur on one parity,
including a possible first deficit at the very last step. -/
theorem parity63 (fore : before60 s (t+2)) (lt : p < t+1)
    (one : (plus s p univ).card=1) (last : (plus s (t+1) univ).card=1)
    (quiet : ∀ k, p < k → k ≤ t → (plus s k univ).card≠3) :
    (p:ℤ)%2=((t:ℤ)+1)%2 := by
  have start := fore p (by omega)
  have pt : p < t := by
    by_contra! high
    have eq : p=t := by omega
    subst p
    have := adjacent_singles50 one last
    omega
  by_contra bad
  have pair : (plus s (p+1) univ).card = 2 := by
    have hi := quiet (p+1) (by omega) (by omega)
    have a := gains_three61 s (p+1)
    by_contra! low
    rcases show (plus s (p+1) univ).card=0 ∨ (plus s (p+1) univ).card=1 by omega with e|e
    · have := (width_ceiling49 e).1
      have := fore (p+1) (by omega)
      omega
    have := adjacent_singles50 one e
    omega
  have two : (plus s t univ).card = 2 := by
    have hi := quiet _ pt le_rfl
    have a := gains_three61 s t
    have b := fore t (by omega)
    by_contra! low
    rcases show (plus s t univ).card=0 ∨ (plus s t univ).card=1 by omega with e|e
    · have := (width_ceiling49 e).1
      omega
    have := adjacent_singles50 e last
    omega
  obtain ⟨k,l,h,e,_⟩ := internal63 fore pt (by omega) one pair two last
  exact quiet k (by omega) (by omega) e

#print axioms internal63
#print axioms parity63
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```
