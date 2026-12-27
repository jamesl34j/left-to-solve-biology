# A first ordinary deficit requires three consecutive directions

Partial Lean proof by jamesl34j with Codex GPT-6 for [one firefighter on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

For the model use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). One origin burns at date zero. Each turn protects at most one site before the simultaneous spread. Wasted requests and advance placements are allowed. Date $t$ precedes turn $t+1$.

The first possible drop below twice the date is now restricted to **one configuration up to rotation**. The proof also gives a lower bound on each of the three axis widths individually, through and including a first drop. Neither a drop nor containment is asserted.

Write $X(k)$ for the sum of the six ordinary coordinate maxima and
$B_i(k)=M_i(k)+M_{\bar i}(k)$ for each axis span, without the row-count
offsets. Transition index $k$ denotes the move from date $k$ to
$k+1$. A signed mover increases its height maximum on a transition.
An ordinary gain increases its ordinary maximum.

The main theorem `Front.dip_center60` says that if date $t+2$ is
the first date at which $X(k)<2k$, the preceding two transitions
must have the following form for some signed direction $a$.

* At index $t$, exactly the two neighbours of $a$ in the cyclic
  order of the six directions gain.
* At index $t+1$, exactly $a$ gains.

The sequence of gain counts $2,1$ follows from `first_dip50`.
The new restriction rules out **every orientation containing an opposite
pair**. In fact `only_center60` gives the orientation for any $2,1$
pattern with no deficit through the middle date, regardless of the
resulting mass. The central orientation is still a possibility.

## Each individual axis stays wide

Theorem `width_floor60` states that if $X(k)\ge 2k$ for every
$k<n$, then **every** span $B_i(n)$ is at least
$\lfloor n/2\rfloor$. It applies even on the first date of a deficit.

For the proof, observe two transitions ending at date $k+2$.
The signed front accounting of `through60` charges the mass at the
middle date plus the initial credit to the exposed guards and the
front surviving in directions active on both transitions. If one of
these common movers is on the chosen axis, that span increases by at
least one over the pair. Otherwise the surviving directions lie in
two adjacent pairs, each projecting injectively to that axis. Thus

$$
  2(k+1)+3 \le X(k+1)+C_k
       \le 2(B_i(k+2)+1)+k+2,
$$

where $C_k\ge3$ denotes the full credit. In either case induction
in steps of two proves the claim.

## Why an opposite pair is impossible

Use $n=t+1$ for the middle date. Write $b,c$ for the first
two gains and $a$ for the singleton. The missing direction of
the first sign is $d$. All unindexed maxima below are taken at
date $n$, and $\beta_a$ is 1 for a positive direction and 0
otherwise. Put $r_i=\operatorname{lastIdle}(n+1,i)$, the last
date through $n+1$ when height $i$ did not increase, using
zero if none. Let $p_i=M_i(r_i)$ and $P=p_a+p_b+p_c$.

1. Count the three surviving front segments, assigning points of
   the singleton front to it first. This allows the neighbouring
   coordinate bounds at the middle date to be used for the other
   two segments. The resulting inequality `bundle60` is
   $$
   M_b+M_c+B_a+C_t+\beta_a\le n+3+M_{\bar d}.
   $$
   In particular $b,c$ cannot both be at full grid speed.
2. At most two directions can therefore have remained continuously
   active since the start. Apply `global_paid55` with initial
   credit at least three. On the directions outside $a,b,c$
   the last charged maximum equals the middle-date maximum. Using
   $X(n)\ge2n$ gives $M_a+M_b+M_c\ge n+2+P$.
   Combining this with the previous bound yields `separation60`,
   $$
     M_{\bar d}\ge M_{\bar a}+2+\beta_a+P.
   $$
3. Suppose after relabelling that $c=\bar a$. For the adjacent
   pair $a,b$, omit direction $c$ while retaining its earlier
   charge. Project onto axis $d$. The resulting `split_pair60` gives
   $$
     M_a+M_b+M_{\bar b}+p_c\le n-1.
   $$
4. The height comparison during the final continuous run of $c$
   gives $M_{\bar d}+\beta_c\le M_c+M_b(r_c)+1$.
   Hence $M_b(r_c)>p_b$, so $r_b<r_c$.
   If $r_a\le r_c$, the opposite-sign directions $a,b$
   together gain once per transition from $r_c$ to $n$.
   The preceding projected inequality and $B_d(r_c)\le r_c$
   would imply $X(r_c)<2r_c$. Thus $r_b<r_c<r_a$.
5. At $r_c$ the span of axis $a$ is at most $p_a+p_c$.
   But the continuous run of $c$ gives
   $2M_c+1\ge 2p_c+n-r_c$, and the separation inequality
   together with $2M_{\bar d}\le n+\beta_a$ forces
   $r_c\ge3+2p_c+2P+\beta_a$.
   This contradicts the individual span bound at date $r_c$.

In the surviving case $d=\bar a$, the same arguments yield
$M_a\ge M_d+2+\beta_a+P$ and
$2M_i+M_{\bar i}\ge n+1+p_i$ for both neighbours $i=b,c$.
See `center_gap60` and `both_wings60`.

## Replay

Use the existing `BendTriple50` and `Age55` dependencies. The new
modules in order are `BundleCap60`, `BundleAge60`, `BundleFront60`,
`BundleWidth60`, `BundleOrder60`, `BundleCenter60`. All names are
in the game namespace under `Front`.

Start with [desk 21912](https://github.com/jamesl34j/left-to-solve-biology/blob/a79716b01278b21efdacf8994c3e7d8fff2b73fd/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-17.md) through BendTriple50 and [desk 21913](https://github.com/jamesl34j/left-to-solve-biology/blob/374f9f238cd4de8dd7abbb73f7bdfea22dbd3660/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-16.md) through Age55 with their linked earlier dependencies. We use the credit and projection arguments, including the occupied segment and deadline contributions credited there, with no new search certificate.

## Checking the proof

Use Lean and Mathlib 4.33.1. Extract the Lean blocks below under their headings in order. Keep the current directory and the compiled dependencies on LEAN_PATH. For each module X check the exit status and axiom reports from

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Only propext, Classical.choice and Quot.sound occur in the reported axiom lists.

## BundleCap60.lean

```lean
import BendTriple50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

/-- The two ordinary gains at index t, followed by the sole gain at
    index t+1. The missing third direction of the first sign is d. -/
structure Fork60 (s : Strategy) (t : ℕ) (a b c d : D) : Prop where
  first : plus s t univ = {b,c}
  second : plus s (t+1) univ = {a}
  side : sides (opp b) c d

lemma labels60 (h : sides (opp b) c d) :
    b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ bonus b = bonus c ∧ bonus b = bonus d ∧
    bonus b + bonus (opp d) = 1 ∧ sides c (opp b) (opp d) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide

lemma label_complete60 (ne : b ≠ c) (same : bonus b = bonus c) :
    ∃ d, sides (opp b) c d := by
  have x : ∀ b c : D, b ≠ c → bonus b = bonus c → ∃ d, sides (opp b) c d := by
    unfold sides
    decide
  exact x b c ne same

theorem fork_exists60
    (two : (plus s t univ).card = 2) (one : (plus s (t+1) univ).card = 1) :
    ∃ a b c d, Fork60 s t a b c d := by
  obtain ⟨b,c,ne,e⟩ := card_eq_two.mp two
  obtain ⟨a,g⟩ := card_eq_one.mp one
  have p : b ∈ plus s t univ := by rw [e]; simp
  have q : c ∈ plus s t univ := by rw [e]; simp
  have r : a ∈ plus s (t+1) univ := by rw [g]; simp
  have u := bonus_pair50 p r
  have v := bonus_pair50 q r
  obtain ⟨d,h⟩ := label_complete60 ne (by omega)
  exact ⟨a,b,c,d,e,g,h⟩

theorem colors_fork60 (h : Fork60 s t a b c d) :
    bonus a + bonus b = 1 ∧ bonus b = ((t:ℤ)+1)%2 ∧ bonus a = (t:ℤ)%2 := by
  have x : b ∈ plus s t univ := by rw [h.first]; simp
  have y : a ∈ plus s (t+1) univ := by rw [h.second]; simp
  have z := bonus_pair50 x y
  have u := (range_step49.mp x).2
  have v : bonus b = 0 ∨ bonus b = 1 := by unfold bonus; split <;> simp
  omega

lemma orient60 (h : Fork60 s t a b c d) :
    opp a = b ∨ opp a = c ∨ opp a = d := by
  have q : ∀ a b c d : D, sides (opp b) c d → bonus a + bonus b = 1 →
      opp a = b ∨ opp a = c ∨ opp a = d := by
    intro a b c d w
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> fin_cases a <;> decide
  exact q a b c d h.side (colors_fork60 h).1

/-- Charge the singleton and one earlier direction first. For the
    third direction count only vertices outside the singleton front. -/
lemma third_face60 (second : plus s n univ = {a}) (b c : D) :
    ((front s n ({b,c} ∪ {a})).card:ℤ) + M s n a + M s n b + M s n c ≤
      M s n (left a) + M s n (right a) + M s n (left b) + M s n (right b) +
      M s n (left c) + M s n (right c) + bonus a + bonus b + bonus c := by
  let A := front s n {c} \ front s n {a}
  have cap : (A.card:ℤ) + M s n c ≤ M s n (left c) + M s n (right c) + bonus c := by
    apply segment_cap50 sdiff_subset
    intro p m k _
    obtain ⟨h,b⟩ := mem_sdiff.mp m
    by_contra! out
    obtain ⟨q,z⟩ := gain_at50 (mem_filter.mp h).1 out
    rw [second,mem_singleton] at q
    rw [q] at z
    exact b z
  have sub : front s n ({b,c} ∪ {a}) ⊆ front s n {b,a} ∪ A := by
    intro p m
    obtain ⟨hp,u,mu,f⟩ := mem_filter.mp m
    by_cases e : p ∈ front s n {a}
    · obtain ⟨_,i,q,g⟩ := mem_filter.mp e
      exact mem_union_left _ (mem_filter.mpr ⟨hp,i,mem_insert_of_mem q,g⟩)
    rcases mem_union.mp mu with x|x
    · rcases mem_insert.mp x with y|y
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,u,mem_insert.mpr (Or.inl y),f⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,u,y,f⟩,e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,u,mem_insert_of_mem x,f⟩)
  have z := (card_le_card sub).trans (card_union_le _ _)
  have y := double_cap50 second b
  omega

/-- A geometric restriction at the middle date of any 2,1 pattern. -/
theorem bundle60 (h : Fork60 s t a b c d) :
    M s (t+1) b + M s (t+1) c + breadth50 s (t+1) a +
      credit s t univ + bonus a ≤ (t:ℤ)+4 + M s (t+1) (opp d) := by
  have g := two_turn_front50 s t
  have x := plus_mass s t univ
  rw [h.first,h.second] at g
  rw [h.first] at x
  have avail := seen_le s (t+1)
  have cap := third_face60 h.second b c
  have c₁ := (colors_fork60 h).1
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

theorem travel_cap60 (s : Strategy) (n : ℕ) (i : D) :
    2*M s n i ≤ (n:ℤ) + bonus i := by
  have x := short_step s n i
  change 2*M s n i - bonus i ≤ H s n i at x
  have y := height_rate s n i
  omega

theorem reserve_cap60 (h : Fork60 s t a b c d) :
    M s (t+1) b + M s (t+1) c + M s (t+1) a + M s (t+1) (opp a) +
      bonus a ≤ (t:ℤ)+1 + M s (t+1) (opp d) := by
  have x := bundle60 h
  have y : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le t))
  unfold breadth50 at x
  omega

/-- The two first directions cannot both attain their grid-speed
    maximum. This does not require the mass to be large. -/
theorem delayed_pair60 (h : Fork60 s t a b c d) :
    M s (t+1) b + M s (t+1) c + 1 ≤ (t:ℤ)+1 + bonus b := by
  have cap := reserve_cap60 h
  have z := (colors_fork60 h).1
  obtain ⟨_,_,_,eq,_,e,_⟩ := labels60 h.side
  have x := travel_cap60 s (t+1) b
  have y := travel_cap60 s (t+1) c
  have low := nonneg s (t+1) a
  have lim := travel_cap60 s (t+1) (opp d)
  have pos : 0 ≤ bonus b := by unfold bonus; split <;> simp
  have each := orient60 h
  rcases each with w|w|w
  · rw [w] at cap
    omega
  · rw [w] at cap
    omega
  have e : a = opp d := by rw [← w,(opp_facts a).2]
  have bd := nonneg s (t+1) d
  rw [w,e] at cap
  omega

#print axioms bundle60
#print axioms delayed_pair60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## BundleAge60.lean

```lean
import BundleCap60
import Age55

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

lemma high_full60 (unpaid : i ∉ retired55 s (t+2)) : H s (t+1) i = (t:ℤ)+1 := by
  have z : lastIdle s (t+2) i = 0 := Nat.eq_zero_of_not_pos
    (fun h => unpaid (mem_filter.mpr ⟨mem_univ _,h⟩))
  have r := (idle_bounds s (t+2) i).2.2
  have run := height_run (s:=s) (d:=i) (Nat.zero_le (t+1))
    (fun k _ hk => r k (by omega) (by omega))
  have init : H s 0 i = 0 := (peak_zero _ s).trans (origin_val i).2
  omega

lemma off_one60 (h : Fork60 s t a b c d) (miss : i ∉ ({a,b,c} : Finset D)) :
    ¬active s t i ∨ ¬active s (t+1) i := by
  by_contra! no
  have in_first : i ∈ persistent50 s t (t+1) := by
    refine mem_filter.mpr ⟨mem_univ _,fun k l r => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rcases show k=t ∨ k=t+1 by omega with e|e <;> rw [e]
    · exact no.1
    exact no.2
  have m := common_gains50 s t in_first
  rw [h.first,h.second] at m
  exact miss (by simpa [or_comm,or_assoc,or_left_comm] using m)

lemma latest60 (h : Fork60 s t a b c d) (miss : i ∉ ({a,b,c} : Finset D)) :
    t+1 ≤ lastIdle s (t+2) i := by
  by_contra! low
  have f := (idle_bounds s (t+2) i).2.2
  rcases off_one60 h miss with q|q
  · exact q (f t (by omega) (by omega))
  exact q (f (t+1) (by omega) (by omega))

lemma fixed_price60 (h : Fork60 s t a b c d) (miss : i ∉ ({a,b,c} : Finset D)) :
    paid s (t+2) i = M s (t+1) i := by
  have same : M s (t+2) i = M s (t+1) i := by
    have no : i ∉ plus s (t+1) univ := by
      rw [h.second]
      exact fun m => miss (mem_insert.mpr (Or.inl (mem_singleton.mp m)))
    apply le_antisymm _ (peak_mono _ _ (Nat.le_succ (t+1)))
    exact le_of_not_gt (fun m => no (mem_filter.mpr ⟨mem_univ _,gain_iff.mpr m⟩))
  have l := latest60 h miss
  obtain ⟨u,val,_⟩ := idle_bounds s (t+2) i
  rw [← val]
  rcases show lastIdle s (t+2) i = t+1 ∨ lastIdle s (t+2) i = t+2 by omega with e|e
  · rw [e]
  rw [e,same]

theorem small_free60 (h : Fork60 s t a b c d) :
    (univ \ retired55 s (t+2)).card ≤ 2 := by
  have occur : b ∈ retired55 s (t+2) ∨ c ∈ retired55 s (t+2) := by
    by_contra! no
    have x := high_full60 no.1
    have y := high_full60 no.2
    have l := bonus_upper s (t+1) b
    have r := bonus_upper s (t+1) c
    have p := (colors_fork60 h).2.1
    have q := (labels60 h.side).2.2.2.1
    have z := delayed_pair60 h
    omega
  have sub : univ \ retired55 s (t+2) ⊆ {a,b,c} := by
    intro i m
    by_contra e
    have k := latest60 h e
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have pair (i j : D) : ({i,j} : Finset D).card ≤ 2 := by
    have v := card_insert_le i ({j} : Finset D)
    rw [card_singleton] at v
    exact v
  rcases occur with x|x
  · apply le_trans _ (pair a c)
    apply card_le_card
    intro i m
    have g := sub m
    have ne : i ≠ b := fun e => (mem_sdiff.mp m).2 (e.symm ▸ x)
    simpa [ne] using g
  apply le_trans _ (pair a b)
  apply card_le_card
  intro i m
  have g := sub m
  have ne : i ≠ c := fun e => (mem_sdiff.mp m).2 (e.symm ▸ x)
  simpa [ne] using g

lemma isolates60 (h : Fork60 s t a b c d) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have u := (colors_fork60 h).1
  have v := (labels60 h.side).2.2.2.1
  refine ⟨?_,?_,(labels60 h.side).1⟩
  · intro e
    rw [e] at u
    omega
  intro e
  rw [e] at u
  omega

noncomputable def charge60 (s : Strategy) (n : ℕ) (a b c : D) :=
  paid s n a + paid s n b + paid s n c

theorem group_price60 (h : Fork60 s t a b c d) :
    mass s (t+1) univ + 1 + charge60 s (t+2) a b c ≤
      (t:ℤ) + M s (t+1) b + M s (t+1) c + M s (t+1) a := by
  let P := ({a,b,c} : Finset D)
  have g := global_paid55 s (t+2) (by omega)
  have c₀ := initial_credit s (small_free60 h)
  have x : ∑ i ∈ univ \ P, paid s (t+2) i = mass s (t+1) (univ \ P) := by
    refine sum_congr rfl fun i m => fixed_price60 h (mem_sdiff.mp m).2
  have y : (∑ i ∈ univ \ P, paid s (t+2) i) + (∑ i ∈ P, paid s (t+2) i) =
      ∑ i : D, paid s (t+2) i := sum_sdiff (subset_univ _)
  have z : mass s (t+1) (univ \ P) + mass s (t+1) P = mass s (t+1) univ :=
    sum_sdiff (subset_univ _)
  obtain ⟨ab,ac,bc⟩ := isolates60 h
  have p : ∑ i ∈ P, paid s (t+2) i = charge60 s (t+2) a b c := by
    simp [P,ab,ac,bc,charge60,add_assoc]
  have m : mass s (t+1) P = M s (t+1) a + M s (t+1) b + M s (t+1) c := by
    simp [P,ab,ac,bc,mass,add_assoc]
  omega

/-- At a dip the reverse of the direction that failed to gain first
    must strictly lead the reverse of the singleton direction. -/
theorem separation60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) :
    M s (t+1) (opp a) + 2 + bonus a + charge60 s (t+2) a b c ≤
      M s (t+1) (opp d) := by
  have u := group_price60 h
  have v := reserve_cap60 h
  omega

#print axioms group_price60
#print axioms separation60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## BundleFront60.lean

```lean
import BundleAge60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

lemma latest_three60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) :
    persistent50 s t (t+1) = ({a,b,c} : Finset D) := by
  have lower := shared_three50 (t:=t) (s:=s) (Or.inr large)
  have sub := common_gains50 s t
  rw [h.first,h.second,union_comm,singleton_union] at sub
  have x := card_insert_le a ({b,c} : Finset D)
  have y := card_insert_le b ({c} : Finset D)
  rw [card_singleton] at y
  exact eq_of_subset_of_card_le sub (by omega)

/-- Observe any set of directions u through the two transitions.
    Only those active on both can survive into the resulting front. -/
theorem through60 (s : Strategy) (t : ℕ) (u : Finset D) :
    mass s (t+1) u + credit s t u ≤
      ((front s (t+1) (u ∩ persistent50 s t (t+1))).card:ℤ) + (seen s (t+1)).card := by
  have early : front s t u ⊆ front s t (u ∩ moves s t) := by
    intro p hp
    obtain ⟨m,i,f,g⟩ := mem_filter.mp hp
    have w : active s t i := active_iff.mpr ⟨p,m,g⟩
    exact mem_filter.mpr ⟨m,i,mem_inter.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,w⟩⟩,g⟩
  have pay : plus s t u ⊆ plus s t (u ∩ moves s t) := by
    intro i h
    obtain ⟨m,g⟩ := mem_filter.mp h
    have r : i ∈ plus s t univ := mem_filter.mpr ⟨mem_univ _,g⟩
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨m,(range_step49.mp r).1⟩,g⟩
  have late : front s (t+1) (u ∩ moves s t) ⊆
      front s (t+1) (u ∩ persistent50 s t (t+1)) := by
    intro p hp
    obtain ⟨m,i,f,g⟩ := mem_filter.mp hp
    obtain ⟨iu,act⟩ := mem_inter.mp f
    refine mem_filter.mpr ⟨m,i,mem_inter.mpr ⟨iu,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,g⟩
    intro k l r
    rcases show k=t ∨ k=t+1 by omega with e|e <;> rw [e]
    · exact act
    exact mem_filter.mpr ⟨mem_univ _,active_iff.mpr ⟨p,m,g⟩⟩
  have z := advance s t (u ∩ moves s t)
  have m := card_le_card early
  have p := card_le_card pay
  have q := card_le_card late
  rw [plus_mass]
  unfold credit
  omega

lemma last_charge60 (s : Strategy) (t : ℕ) (i : D)
    (on : i ∈ persistent50 s t (t+1)) :
    3 + paid s (t+2) i ≤ credit s t (univ.erase i) := by
  have f := (mem_filter.mp on).2
  have delay : pause s (t+2) i ≤ t := by
    rcases pause_cases s (t+2) i with q|⟨l,m⟩
    · omega
    by_contra! late
    exact m (mem_filter.mp (f _ (by omega) (by omega))).2
  have away : left i ≠ i ∧ opp (left i) ≠ i := by fin_cases i <;> decide
  have h := history (c:=left i) (n:=t) s (t+2) {i} (univ.erase i)
    (fun d m x => (mem_erase.mp x).1 (mem_singleton.mp m))
    (mem_erase.mpr ⟨away.1,mem_univ _⟩) (mem_erase.mpr ⟨away.2,mem_univ _⟩)
    (fun d m => by rw [mem_singleton.mp m]; exact delay)
  rwa [sum_singleton] at h

theorem pair_front60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) :
    mass s (t+1) univ + 1 + paid s (t+2) c ≤
      (t:ℤ) + M s (t+1) c + (front s (t+1) {a,b}).card := by
  have keep := latest_three60 h large
  have charge := last_charge60 s t c (by rw [keep]; simp)
  have x := through60 s t (univ.erase c)
  have z := seen_le s (t+1)
  have e : (univ.erase c) ∩ persistent50 s t (t+1) = ({a,b} : Finset D) := by
    obtain ⟨_,ac,bc⟩ := isolates60 h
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

theorem pair_width60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (side : sides a b i) :
    mass s (t+1) univ + paid s (t+2) c ≤
      (t:ℤ) + M s (t+1) c + breadth50 s (t+1) i := by
  have f := pair_front60 h large
  have w := proj_card s (t+1) side
  have fix (j : D) (ne : j ≠ a) : M s (t+1+1) j = M s (t+1) j := by
    apply le_antisymm _ (peak_mono _ _ (Nat.le_succ _))
    apply le_of_not_gt
    intro out
    have g : j ∈ plus s (t+1) univ := mem_filter.mpr ⟨mem_univ _,gain_iff.mpr out⟩
    rw [h.second] at g
    exact ne (mem_singleton.mp g)
  have u : i ≠ a ∧ opp i ≠ a := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  rw [fix i u.1,fix _ u.2] at w
  unfold breadth50
  omega

theorem centered60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (center : opp a=d) :
    (t:ℤ)+2 + paid s (t+2) c ≤ 2*M s (t+1) c + M s (t+1) (opp c) := by
  have side : sides a b c := by
    have g := h.side
    rw [show a = opp d by rw [←center,(opp_facts a).2]]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide
  have y := pair_width60 h large side
  unfold breadth50 at y
  omega

theorem split_pair60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (split : opp a=c) :
    M s (t+1) a + M s (t+1) b + M s (t+1) (opp b) + paid s (t+2) c ≤ t := by
  have side : sides a b d := by
    have g := h.side
    rw [show a = opp c by rw [←split,(opp_facts a).2]]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide
  have y := pair_width60 h large side
  have eq := side_mass s (t+1) side
  rw [split] at eq
  unfold breadth50 at y
  omega

theorem split_gap60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (split : opp a=c) :
    M s (t+1) (opp b) + 3 + paid s (t+2) c + charge60 s (t+2) a b c ≤ M s (t+1) c := by
  have x := group_price60 h
  have y := split_pair60 h large split
  omega

#print axioms through60
#print axioms centered60
#print axioms split_gap60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## BundleWidth60.lean

```lean
import BundleFront60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

/-- The mass lower bound up to but not including the given date. -/
def before60 (s : Strategy) (n : ℕ) :=
  ∀ k < n, 2*(k:ℤ) ≤ mass s k univ

lemma two_pairs60 (s : Strategy) (t : ℕ) (i : D) {S : Finset D}
    (off : i ∉ S) (other : opp i ∉ S) :
    ((front s t S).card:ℤ) ≤ 2*breadth50 s (t+1) i + 2 := by
  let A : Finset D := {left i,opp (right i)}
  let B : Finset D := {right i,opp (left i)}
  have geom : sides (left i) (opp (right i)) i ∧ sides (right i) (opp (left i)) i ∧
      ({i,opp i} : Finset D) ∪ (A ∪ B) = univ := by
    unfold A B sides
    fin_cases i <;> decide
  have sub : front s t S ⊆ front s t A ∪ front s t B := by
    intro p m
    obtain ⟨h,d,ds,g⟩ := mem_filter.mp m
    have x : d ∈ ({i,opp i} : Finset D) ∪ (A ∪ B) := by rw [geom.2.2]; exact mem_univ _
    rcases mem_union.mp x with z|z
    · rcases mem_insert.mp z with a|a
      · rw [a] at ds; exact (off ds).elim
      rw [mem_singleton.mp a] at ds
      exact (other ds).elim
    rcases mem_union.mp z with a|b
    · exact mem_union_left _ (mem_filter.mpr ⟨h,d,a,g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,d,b,g⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  have u := proj_card s t geom.1
  have v := proj_card s t geom.2.1
  unfold A B at l
  unfold breadth50
  omega

lemma axis_rise60 (s : Strategy) (t : ℕ) (i : D)
    (a : i ∈ persistent50 s t (t+1) ∨ opp i ∈ persistent50 s t (t+1)) :
    breadth50 s t i + 1 ≤ breadth50 s (t+2) i := by
  have x (d : D) (on : d ∈ persistent50 s t (t+1)) :
      M s t d + 1 ≤ M s (t+2) d := by
    have f : M s t d ≤ M s (t+1) d := peak_mono _ _ (Nat.le_succ _)
    have g : M s (t+1) d ≤ M s (t+2) d := peak_mono _ _ (Nat.le_succ (t+1))
    rcases mem_union.mp (common_gains50 _ _ on) with h|h
    · have := gain_iff.mp (mem_filter.mp h).2
      omega
    have y := gain_iff.mp (mem_filter.mp h).2
    change M s (t+1) d < M s (t+2) d at y
    omega
  have y (d : D) : M s t d ≤ M s (t+2) d := peak_mono _ _ (by omega)
  unfold breadth50
  rcases a with h|h
  · have := x i h
    have := y (opp i)
    omega
  have := x (opp i) h
  have := y i
  omega

/-- Either an axis grows in the two transitions, or the entire
    surviving front projects onto two copies of its span. -/
theorem axis_step60 (s : Strategy) (t : ℕ) (i : D) :
    breadth50 s t i + 1 ≤ breadth50 s (t+2) i ∨
    mass s (t+1) univ + credit s t univ ≤ 2*breadth50 s (t+2) i + t + 4 := by
  by_cases a : i ∈ persistent50 s t (t+1) ∨ opp i ∈ persistent50 s t (t+1)
  · exact Or.inl (axis_rise60 s t i a)
  right
  have f := through60 s t univ
  rw [univ_inter] at f
  have p := two_pairs60 s (t+1) i (not_or.mp a).1 (not_or.mp a).2
  change _ ≤ 2*breadth50 s (t+2) i + 2 at p
  have z := seen_le s (t+1)
  omega

/-- Before any first deficit each of the three axes separately
    spans at least half the elapsed turns, rounded down. -/
theorem width_floor60 {s : Strategy} {n : ℕ} (h : before60 s n) (i : D) :
    (n:ℤ)/2 ≤ breadth50 s n i := by
  match n with
  | 0 | 1 =>
    unfold breadth50
    apply le_trans (b:=0) (by norm_num)
    exact add_nonneg (nonneg _ _ _) (nonneg _ _ _)
  | k+2 =>
    have ih := width_floor60 (s:=s) (n:=k) (fun j lt => h j (by omega)) i
    have size := h (k+1) (by omega)
    have c : 3 ≤ credit s k univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le k))
    rcases axis_step60 s k i with f|g <;> omega

#print axioms axis_step60
#print axioms width_floor60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## BundleOrder60.lean

```lean
import BundleWidth60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

lemma ongoing60 (on : i ∈ persistent50 s t (t+1)) :
    lastIdle s (t+2) i ≤ t := by
  by_contra! z
  have hi := (idle_bounds s (t+2) i).1
  obtain ⟨k,e,w⟩ := last_idle_step39 s (t+2) i (by omega)
  exact w (mem_filter.mp ((mem_filter.mp on).2 k (by omega) (by omega))).2

lemma price_pos60 (s : Strategy) (t : ℕ) (a b c : D) :
    0 ≤ paid s t a ∧ 0 ≤ paid s t b ∧ 0 ≤ paid s t c :=
  ⟨bill_nonneg _ _ _,bill_nonneg _ _ _,bill_nonneg _ _ _⟩

/-- In a split triple the opposite of the singleton resumed after
    the other member of the first pair. -/
theorem split_order60 (h : Fork60 s t a b c d)
    (large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ) (split : opp a=c) :
    lastIdle s (t+2) b < lastIdle s (t+2) c := by
  let r := lastIdle s (t+2) c
  have n : r ≤ t := ongoing60 (by rw [latest_three60 h large]; simp)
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
  have u := separation60 h large
  rw [split] at u
  have z := (colors_fork60 h).1
  have pos := price_pos60 s (t+2) a b c
  unfold charge60 at u
  by_contra! late
  have v : M s r b ≤ paid s (t+2) b := by
    rw [← (idle_bounds s (t+2) b).2.1]
    exact peak_mono _ _ late
  omega

lemma tandem60 (s : Strategy) (a b : D) (z : bonus a + bonus b = 1)
    (start : lastIdle s (t+2) a ≤ r) (start' : lastIdle s (t+2) b ≤ r)
    (time : r ≤ t+1) :
    M s (t+1) a + M s (t+1) b + r = M s r a + M s r b + (t:ℤ)+1 := by
  have pair (k : ℕ) (l : r ≤ k) (u : k ≤ t+1) :
      2*(M s k a + M s k b) = H s k a + H s k b := by
    have x := active_mass ((idle_bounds s (t+2) a).2.2 k (by omega) (by omega))
    have y := active_mass ((idle_bounds s (t+2) b).2.2 k (by omega) (by omega))
    have ea : bonus a = 0 ∨ bonus a = 1 := by unfold bonus; split <;> simp
    have eb : bonus b = 0 ∨ bonus b = 1 := by unfold bonus; split <;> simp
    rcases ea with ma|ma <;> rcases eb with mb|mb <;> rw [ma] at x <;> rw [mb] at y <;> omega
  have x := height_run (s:=s) (d:=a) time
    (fun k l u => (idle_bounds s (t+2) a).2.2 k (by omega) (by omega))
  have y := height_run (s:=s) (d:=b) time
    (fun k l u => (idle_bounds s (t+2) b).2.2 k (by omega) (by omega))
  have f := pair r le_rfl time
  have g := pair (t+1) time le_rfl
  omega

lemma range_limit60 (s : Strategy) (n : ℕ) (i : D) :
    M s n i + M s n (opp i) ≤ n := by
  have x := travel_cap60 s n i
  have y := travel_cap60 s n (opp i)
  have e : bonus i + bonus (opp i) = 1 := by fin_cases i <;> decide
  omega

theorem swap_order60 (h : Fork60 s t a b c d) (high : before60 s (t+2))
    (split : opp a=c) :
    lastIdle s (t+2) c < lastIdle s (t+2) a := by
  have large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ := by
    have := high (t+1) (by omega)
    omega
  let r := lastIdle s (t+2) c
  have n : r ≤ t := ongoing60 (by rw [latest_three60 h large]; simp)
  have earlier : lastIdle s (t+2) b < r := split_order60 h large split
  by_contra! late
  have len := tandem60 (t:=t) s a b (colors_fork60 h).1 late earlier.le (by omega)
  have clock := split_pair60 h large split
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
theorem no_split_fork60 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (split : opp a=c) : False := by
  have large : 2*((t:ℤ)+1) ≤ mass s (t+1) univ := by
    have := prior (t+1) (by omega)
    omega
  let r := lastIdle s (t+2) c
  have n : r ≤ t := ongoing60 (by rw [latest_three60 h large]; simp)
  have order : r < lastIdle s (t+2) a := swap_order60 h prior split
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
  have sep := separation60 h large
  rw [split] at sep
  unfold charge60 at sep
  have speed := travel_cap60 s (t+1) (opp d)
  have f := (colors_fork60 h).1
  have g := (labels60 h.side).2.2.2.2.2.1
  have a₀ : 0 ≤ bonus a := by unfold bonus;split <;> simp
  have pos := price_pos60 s (t+2) a b c
  omega

#print axioms split_order60
#print axioms swap_order60
#print axioms no_split_fork60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## BundleCenter60.lean

```lean
import BundleOrder60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}

theorem exchange60 (h : Fork60 s t a b c d) : Fork60 s t a c b d := by
  refine ⟨?_,h.second,?_⟩
  · rw [h.first,pair_comm]
  have p := h.side
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide

/-- A 2,1 step pattern before any earlier deficit cannot contain
    opposite directions. Equivalently, the singleton has to be the
    central direction flanked by the first two gains. -/
theorem only_center60 (h : Fork60 s t a b c d) (prior : before60 s (t+2)) :
    opp a = d ∧ sides a b c := by
  have eq : opp a = d := by
    rcases orient60 h with p|p|p
    · exact (no_split_fork60 (exchange60 h) prior p).elim
    · exact (no_split_fork60 h prior p).elim
    exact p
  refine ⟨eq,?_⟩
  have w := h.side
  rw [show a = opp d by rw [←eq,(opp_facts a).2]]
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases b <;> unfold sides <;> decide

/-- The first deficit must arise in three specified neighbouring
    directions. The signs and first pair are determined by the singleton. -/
theorem dip_center60 (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    ∃ a : D, Fork60 s t a (left a) (right a) (opp a) := by
  have mid : 2*((t:ℤ)+1) ≤ mass s (t+1) univ := by
    have := prior (t+1) (by omega)
    omega
  obtain ⟨_,_,two,one,_⟩ := first_dip50 (prior t (by omega)) mid dip
  obtain ⟨a,b,c,d,f⟩ := fork_exists60 two one
  have h := only_center60 f prior
  refine ⟨a,?_⟩
  rw [h.1]
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  exact exchange60 f

theorem center_gap60 (h : Fork60 s t a b c d) (prior : before60 s (t+2)) :
    M s (t+1) d + 2 + bonus a + charge60 s (t+2) a b c ≤ M s (t+1) a := by
  have mid : 2*((t:ℤ)+1) ≤ mass s (t+1) univ := by
    have := prior (t+1) (by omega)
    omega
  have z := separation60 h mid
  have eq := (only_center60 h prior).1
  have e : opp d = a := by rw [←eq,(opp_facts a).2]
  rwa [eq,e] at z

theorem both_wings60 (h : Fork60 s t a b c d) (prior : before60 s (t+2)) :
    ((t:ℤ)+2 + paid s (t+2) b ≤ 2*M s (t+1) b + M s (t+1) (opp b)) ∧
    ((t:ℤ)+2 + paid s (t+2) c ≤ 2*M s (t+1) c + M s (t+1) (opp c)) := by
  have mid : 2*((t:ℤ)+1) ≤ mass s (t+1) univ := by
    have := prior (t+1) (by omega)
    omega
  have eq := (only_center60 h prior).1
  exact ⟨centered60 (exchange60 h) mid eq,centered60 h mid eq⟩

#print axioms only_center60
#print axioms dip_center60
#print axioms center_gap60
#print axioms both_wings60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```
