# What a first width deficit would require on the honeycomb

Partial Lean results by jamesl34j with Codex GPT-6 for [one firefighter per turn](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

[Desk 21910](https://github.com/jamesl34j/left-to-solve-biology/blob/90121c9c1890e2ac14d645b882aba3a8bf1bab40/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-15.md) shows how to get as many single advances as desired if each follows a triple advance. **Two successive singles are much more restrictive.** The total ordinary width must already have fallen at least two units below its reference value before those turns. A first fall below that value would require a different sequence of moves. The results below neither exhibit such a fall nor decide containment.

The conventions are those of [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). The origin burns at date zero. A turn protects at most one unburned site, and spread follows immediately. All statements refer to arbitrary strategies, including advance placements and ineffective turns. All Lean names are relative to Bio.hexagonal_grid_firefighter_one_per_turn.

## Adjacent one-unit advances require an earlier deficit

`BendTwins50.lean` imports `Range49`. All results are in `Front`.
Write $X(t)=\sum_d M_t(d)$ for ordinary mass and $J(t)$ for the
number of ordinary maxima increasing from date $t$ to $t+1$.
Adding three to $X$ gives the sum of occupied row counts.

If $J(t)=J(t+1)=1$, then already **before** these two turns,

$$
 X(t)+2\le 2t.
$$

This is `adjacent_singles50`. Two consecutive single advances cannot
create the first deficit below $2t$. The example in `BendRuns50`
realizes arbitrarily many single advances separated by one other turn.

## Sharper bounds

Let $i,j$ be the respective increasing directions, $\bar d$ denote
the opposite of $d$, and $B_t(d)=M_t(d)+M_t(\bar d)$.
The hypotheses force

$$
\begin{aligned}
 B_t(i)+B_t(j)+1 &\le t,\\
 X(t)+ M_t(\bar i)+M_t(\bar j)+2 &\le 2t.
\end{aligned}
$$

If $j=\bar i$, then $2X(t)+4\le3t$.
See `width_pair50`, `deficit50` and `opposed50`.

The history estimates have additional force. Let $r_d$ be the last
index $k\le t$ at which the signed height in direction $d$ did not
advance from $k$ to $k+1$, using zero if none occurred. Write
$P_d=M_{r_d}(d)$, and let $C_t$ be the total credit at date $t$
from `SplitProof`, always at least three. Theorems `receipts_pair50`
and `pause_pair50` give

$$
\begin{aligned}
 X(t)+ M_t(\bar i)+M_t(\bar j)+P_i+P_j+C_t &\le 2t+1,\\
 2X(t)+1+r_i+r_j &\le 4t.
\end{aligned}
$$

## Argument

* For any set of ordinary directions quiet on both turns, its signed
  front after the first turn can contain only directions of the other
  parity. Those directions cannot move on the second turn. The front
  counting inequality therefore charges the entire set to the same
  cumulative guard budget through date $t+2$ (`quiet_pair50`).
  Applied to the four quiet directions, the earlier history bound gives
  $X(t)+1+P_i+P_j\le t+M_t(i)+M_t(j)$.
* For the full front, restrict the first turn to the signed directions
  actually moving then. Any of those directions also moving on the
  second turn must gain an ordinary maximum on one of the two turns.
  Thus the surviving signed front needed to balance the two-turn
  inequality lies in the union of the ordinary gain directions
  (`two_turn_front50`).
* In the singleton case, cover this surviving front by two intervals.
  Count the $j$-front in full, then only those $i$-front points
  outside it. Any point exceeding a neighbouring ordinary maximum
  from the middle date would already be on the $j$-front. Thus for
  both intervals one can use the middle date's bounds on the two
  neighbouring coordinates. The two directions have opposite parity,
  so these interval lengths sum to at most
  $X(t+1)-B_{t+1}(i)-B_{t+1}(j)+1$.
  Combining the inequalities yields the displayed bounds.

These are necessary conditions. The existence of a pair of adjacent
single advances in a general play is not established here.

## Persistent motion and the first drop below twice the date

`BendRelay50.lean` imports `Uniform49` and `BendTwins50`.
All declarations are in `Front`. Write $X(t)$ for ordinary mass
and $J(t)$ for the number of ordinary maxima increasing from $t$
to $t+1$. Call a signed direction persistent on $[r,t]$
when its signed **height** maximum increases on every transition
indexed $r,r+1,\ldots,t$, including the transition out of date
$t$. The set of persistent directions is $R(r,t)$.

## A large mass forces continuous motion

Suppose $X(r)\ge 2r$. A single measurement at $r$ guarantees

* At least one fixed direction advances on every transition from
  index $r$ through $2r+1$.
* At least two fixed directions advance on every transition from
  index $r$ through $\lfloor 3r/2\rfloor+1$.
* At least three fixed directions advance at both indices $r,r+1$.
  For this last claim the alternative hypothesis $X(r+1)\ge2(r+1)$
  also suffices.

These are `long_motion50` and `shared_three50`. The hypothesis only
uses ordinary mass. It places no restriction on subsequent guards.

## At the first deficit

If $X(t)\ge 2t$, $X(t+1)\ge2(t+1)$, and
$X(t+2)<2(t+2)$, then both of the initial inequalities are
equalities, $J(t)=2$, and $J(t+1)=1$. The three ordinary
directions gaining on those turns are exactly the three persistent
signed directions on $[t,t+1]$. The next turn must have at least
two ordinary gains. See `first_dip50` and `recovery_after50`.

## Proof

For an arbitrary set $A$ in which each member misses some signed
step on $[r,t]$, with $r<t$, `delayed50` proves

$$
  \operatorname{mass}(r+1,A)+\operatorname{credit}(r,A)
     \le |\operatorname{seen}(t)|.
$$

At each transition remove the directions that do not move. Their
removal preserves the current signed front and ordinary gains. Apply
the front counting inequality to the surviving directions, repeating
until all have been removed. The first transition's gains are retained
in the estimate.

Take $A$ to be the complement of $R(r,t)$. If there are at most
two persistent directions, the initial credit of $A$ is at least
three. Thus, for $k=r,r+1$,

$$
 X(k)+2\le t+\sum_{d\in R(r,t)} M_k(d)
        \le t+|R(r,t)|\lceil k/2\rceil.
$$

This gives the longer interval bounds. For two turns, parity and the
known necessary condition for a stationary step rule out the remaining
boundary case. Every direction active on both turns gains an ordinary
maximum on one of them. Thus the two turns contain at least three
ordinary gains in total, with equality forcing the schedule stated
above when the mass first drops below twice the date.

These conclusions constrain a hypothetical first drop. They do not
establish that such a drop is possible.

## Three transitions at a first drop

The companion file `BendTriple50.lean` imports `BendRelay50`.
Under the same first-drop conditions at dates $t,t+1,t+2$ with
$t\ge 1$, the three ordinary gain directions are exactly the signed
directions persistent over **all three** transitions with indices
$t-1,t,t+1$. See `three_dip50`, indexed there from $t-1$.

To see why, let $R=R(t-1,t+1)$. It is a subset of the three gain
directions from `first_dip50`. If it had at most two members, then the
interval estimate at date $t$ would give
$2t+2\le t+1+\sum_{d\in R}M_t(d)$.
Every direction gaining on the first of the final two turns has
$M_t(d)\le\lfloor t/2\rfloor$, by the travel bound one date later.
Only the second turn's sole gain could require rounding upward instead.
Thus two members can contribute at most $t$ in total, a contradiction.

## A lower bound from an observed front

The last file gives a separate way to reject a proposed guard budget using only the play through date $n+1$. Choose any subset $S$ of the six signed directions. Write $f$ for the number of new sites setting a height record in at least one of these directions on turn $n+1$. Count each site once. Let $g$ count the exposed guards through this turn. For each direction $i$ let $M_i$ and $h_i$ be its ordinary and height maxima at date $n$. In the convention of SplitProof the bonus $\beta_i$ equals one on indices 0, 1, 2 and zero on the other three. Define
$$
D=2(f+g)-n-1-\sum_{i\in S}(2M_i+1-\beta_i-h_i).
$$

* Any eventual containment requires at least $D$ distinct protections, even when some protections were prepaid (due57).
* If $D\ge n+2r+1$, at least $r(r+1)$ additional sites burn in the next $2r$ steps counted from date $n$ (projection57).
* Take $S$ to be all moving height directions. Then $D\ge 2(f+g)+J(n)-|S|-n-1$ (active57). In this version only the counts of moving directions and ordinary gains enter the correction.

The score is twice the existing monotone credit plus the sum of $h_i+\beta_i-1$ over $S$, less $n+1$. As long as its front is nonempty, the sum of heights increases by at least one, so the score cannot decrease. At the first empty front the score is bounded by the exposed guards. For the growth estimate, a score at least $n+2r$ forces the current front to contain at least $r$ new sites. Apply that observation twice at each rate from $r$ down to one.

## Reproduction

Use Lean and Mathlib 4.33.1. Follow [Desk 21904](https://github.com/jamesl34j/left-to-solve-biology/blob/8bf71d22e5f1303c40c765324d3274874a3d8b27/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-13.md) for the pinned SplitProof, GrowthProof and Transfer dependencies, then compile its blocks from Example49 through Uniform49. No opening tables are needed here. Save the blocks below under the indicated names. Compile in order with the dependencies and the current directory on LEAN_PATH.

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Check each exit status. The axiom reports use only propext, Classical.choice and Quot.sound. Sensor57 can also be checked directly after Uniform49.

## BendTwins50.lean

```lean
import Range49

/-!
# Necessary conditions for adjacent one-unit advances

Here t is the date *before* the two turns and mass counts ordinary
spans without the three additive row offsets. The two-turn estimates
quiet_pair50 and two_turn_front50 apply to arbitrary strategies.
The main conditional bounds are deficit50, opposed50, receipts_pair50
and pause_pair50. No optimality or noncontainment hypothesis is used.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {p : V} {s : Strategy} {t : ℕ} {S : Finset D} {d i j : D}

/-- Any collection of ordinary directions that stay fixed across two
successive turns must pay its mass and accumulated credit by the second
turn. This charges the two turns to one common budget. -/
theorem quiet_pair50
    (first : ∀ d ∈ S, d ∉ plus s t univ)
    (second : ∀ d ∈ S, d ∉ plus s (t+1) univ) :
    mass s t S + credit s t S ≤ (seen s (t+1)).card := by
  let T := S.filter (fun d => bonus d = (t:ℤ)%2)
  have shrink : front s t S ⊆ front s t T := by
    intro p hp
    obtain ⟨h,d,m,g⟩ := mem_filter.mp hp
    have a : active s t d := active_iff.mpr ⟨p,h,g⟩
    have par : bonus d = (t:ℤ)%2 := by
      by_contra ne
      exact first d m (range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,ne⟩)
    exact mem_filter.mpr ⟨h,d,mem_filter.mpr ⟨m,par⟩,g⟩
  have stop : front s (t+1) T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨d,m,a⟩ := nonzero p hp
    obtain ⟨ds,par⟩ := mem_filter.mp m
    exact second d ds (range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,by omega⟩)
  have step := advance s t T
  rw [stop,card_empty] at step
  have h := card_le_card shrink
  unfold credit
  omega

lemma bonus_pair50 (a : i ∈ plus s t univ) (b : j ∈ plus s (t+1) univ) :
    bonus i + bonus j = 1 := by
  have p := (range_step49.mp a).2
  have q := (range_step49.mp b).2
  have h (d : D) : bonus d = 0 ∨ bonus d = 1 := by unfold bonus; split <;> simp
  have x := h i
  have y := h j
  omega

/-- Charge all faces to exactly those ordinary directions that increase
    on at least one of two successive turns. -/
theorem two_turn_front50 (s : Strategy) (t : ℕ) :
    mass s t univ + credit s t univ + (plus s t univ).card ≤
      ((front s (t+1) (plus s t univ ∪ plus s (t+1) univ)).card:ℤ) +
        (seen s (t+1)).card := by
  have early : front s t univ ⊆ front s t (moves s t) := by
    intro p hp
    obtain ⟨h,d,m,g⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,d,mem_filter.mpr ⟨m,active_iff.mpr ⟨p,h,g⟩⟩,g⟩
  have pay : plus s t univ ⊆ plus s t (moves s t) := by
    intro d h
    exact mem_filter.mpr ⟨(range_step49.mp h).1,(mem_filter.mp h).2⟩
  have late : front s (t+1) (moves s t) ⊆
      front s (t+1) (plus s t univ ∪ plus s (t+1) univ) := by
    intro p hp
    obtain ⟨h,d,m,g⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨h,d,mem_union.mpr ?_,g⟩
    by_cases parity : bonus d = (t:ℤ)%2
    · right
      exact range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,active_iff.mpr ⟨p,h,g⟩⟩,by omega⟩
    exact Or.inl (range_step49.mpr ⟨m,parity⟩)
  have e := card_le_card early
  have p := card_le_card pay
  have l := card_le_card late
  have v := advance s t (moves s t)
  unfold credit
  omega

/-- A subset of one signed front, after removing points witnessing
    ordinary gains in other directions. -/
lemma segment_cap50 {A : Finset V} (sub : A ⊆ front s t {d})
    (inside : ∀ p ∈ A, ∀ k, k ≠ d → value k p ≤ M s t k) :
    (A.card:ℤ) + M s t d ≤ M s t (left d) + M s t (right d) + bonus d := by
  let u := M s t d + 1 - bonus d - M s t (right d)
  let v := M s t (left d)
  have pos : 0 ≤ v + 1 - u := by
    obtain ⟨p,h,e⟩ := peak_witness (value d) s t
    change value d p = M s t d at e
    have a : value (left d) p ≤ M s t (left d) := peak_lb _ h
    have b : value (right d) p ≤ M s t (right d) := peak_lb _ h
    have c := relation d p
    have f : sgn d * bit p ≤ bonus d := by
      unfold bonus sgn bit
      split <;> simp
      omega
    unfold u v
    omega
  have inRange (p : V) (mp : p ∈ A) : value (left d) p ∈ Icc u v := by
    have l := inside p mp _ (different d).1
    have r := inside p mp _ (different d).2.1
    have sum := lower_sum (sub mp)
    apply mem_Icc.mpr
    unfold u v
    omega
  have cnt : A.card ≤ (Icc u v).card := by
    refine card_le_card_of_injOn (value (left d)) inRange ?_
    intro p mp q mq e
    obtain ⟨a,b⟩ := past_active p (sub mp)
    obtain ⟨c,g⟩ := past_active q (sub mq)
    exact by_point d (le_antisymm (past_max _ _ c g _ a) (past_max _ _ a b _ c)) e
  rw [Int.card_Icc] at cnt
  unfold u v at *
  omega

lemma gain_at50 (h : p ∈ burn s (t+1)) (out : M s t d < value d p) :
    d ∈ plus s t univ ∧ p ∈ front s t {d} := by
  have g : gained (burn s t) d p := fun x m => lt_of_le_of_lt (peak_lb _ m) out
  exact ⟨mem_filter.mpr ⟨mem_univ _,p,mem_filter.mpr ⟨h,g⟩⟩,
    mem_filter.mpr ⟨h,d,mem_singleton_self _,(gain_facts _ _ h g).1⟩⟩

lemma double_cap50 (second : plus s t univ = {j}) (i : D) :
    ((front s t {i,j}).card:ℤ) + M s t i + M s t j ≤
      M s t (left i) + M s t (right i) + M s t (left j) + M s t (right j) +
      bonus i + bonus j := by
  let A := front s t {i} \ front s t {j}
  have a : (A.card:ℤ) + M s t i ≤ M s t (left i) + M s t (right i) + bonus i := by
    apply segment_cap50 sdiff_subset
    intro p m k _
    obtain ⟨h,b⟩ := mem_sdiff.mp m
    by_contra! out
    obtain ⟨q,z⟩ := gain_at50 (mem_filter.mp h).1 out
    rw [second,mem_singleton] at q
    rw [q] at z
    exact b z
  have b := segment_cap50 (t:=t) (s:=s) (d:=j) (A:=front s t {j}) (by exact fun _ h => h)
    (by
      intro p m k ne
      by_contra! out
      have q := (gain_at50 (mem_filter.mp m).1 out).1
      rw [second,mem_singleton] at q
      exact ne q)
  have sub : front s t {i,j} ⊆ A ∪ front s t {j} := by
    intro p m
    by_cases h : p ∈ front s t {j}
    · exact mem_union_right _ h
    obtain ⟨w,d,q,f⟩ := mem_filter.mp m
    simp only [mem_insert,mem_singleton] at q
    rcases q with e|e <;> subst d
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨w,i,mem_singleton_self _,f⟩,h⟩)
    exact (h (mem_filter.mpr ⟨w,j,mem_singleton_self _,f⟩)).elim
  have z := (card_le_card sub).trans (card_union_le _ _)
  omega

lemma signs50 (f : D → ℤ) (a : bonus i + bonus j = 1) :
    f (left i) + f (right i) + f (left j) + f (right j) +
      f (opp i) + f (opp j) = ∑ d, f d := by
  have triple (d : D) : f (left d) + f (right d) + f (opp d) =
      if bonus d = 1 then f 3 + f 4 + f 5 else f 0 + f 1 + f 2 := by
    fin_cases d <;> simp [bonus,left,right,opp] <;> ring
  have u := triple i
  have v := triple j
  have b (d : D) : bonus d = 0 ∨ bonus d = 1 := by unfold bonus; split <;> simp
  have h := b i
  have k := b j
  rw [six]
  split_ifs at u v <;> omega

noncomputable def breadth50 (s : Strategy) (t : ℕ) (d : D) := M s t d + M s t (opp d)

/-- At the middle date, the sum of the two axis spans is at most the
    start date. When the axes coincide, count that one span twice. -/
theorem middle_twins50 (first : plus s t univ = {i}) (second : plus s (t+1) univ = {j}) :
    breadth50 s (t+1) i + breadth50 s (t+1) j + credit s t univ ≤ (t:ℤ)+3 := by
  have a : i ∈ plus s t univ := by rw [first]; exact mem_singleton_self _
  have b : j ∈ plus s (t+1) univ := by rw [second]; exact mem_singleton_self _
  have h := bonus_pair50 a b
  have step := two_turn_front50 s t
  rw [first,second,card_singleton,singleton_union] at step
  have pay := seen_le s (t+1)
  have cap := double_cap50 second i
  have eq := signs50 (M s (t+1)) h
  change _ = mass s (t+1) univ at eq
  have inc := plus_mass s t univ
  rw [first,card_singleton] at inc
  unfold breadth50
  omega

lemma one_growth50 (first : plus s t univ = {i}) :
    M s (t+1) i = M s t i + 1 := by
  have a : i ∈ plus s t univ := by rw [first]; exact mem_singleton_self _
  have u := gain_iff.mp (mem_filter.mp a).2
  have z := extent_change s t i
  omega

theorem width_pair50 (first : plus s t univ = {i}) (second : plus s (t+1) univ = {j}) :
    breadth50 s t i + breadth50 s t j + 1 ≤ (t:ℤ) := by
  have mid := middle_twins50 first second
  have cost : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le t))
  have h := one_growth50 first
  have z (d : D) : M s t d ≤ M s (t+1) d := peak_mono _ _ (Nat.le_succ _)
  have k := z (opp i)
  have l := z (opp j)
  have y := z j
  unfold breadth50 at *
  omega

lemma avoid_two50 (i j : D) :
    ∃ d ∈ ((univ.erase i).erase j), opp d ∈ ((univ.erase i).erase j) := by
  have f : ∀ i j : D, ∃ d ∈ ((univ.erase i).erase j),
      opp d ∈ ((univ.erase i).erase j) := by decide
  exact f i j

lemma history_mass50 (e : plus s t univ = {i}) (f : plus s (t+1) univ = {j}) :
    mass s t univ + 1 + paid s (t+1) i + paid s (t+1) j ≤ (t:ℤ) + M s t i + M s t j := by
  have a : i ∈ plus s t univ := by rw [e]; exact mem_singleton_self _
  have b : j ∈ plus s (t+1) univ := by rw [f]; exact mem_singleton_self _
  have ne : j ≠ i := by
    intro eq
    have h := bonus_pair50 a b
    rw [eq] at h
    omega
  let S := (univ.erase i).erase j
  have axes : ∃ d ∈ S, opp d ∈ S := by
    unfold S
    exact avoid_two50 i j
  obtain ⟨d,hx,hy⟩ := axes
  have apart : ∀ x ∈ ({i,j} : Finset D), x ∉ S := by
    intro x m h
    rw [mem_insert,mem_singleton] at m
    obtain ⟨a,b⟩ := mem_erase.mp h
    exact m.elim (mem_erase.mp b).1 a
  have delay : ∀ x ∈ ({i,j} : Finset D), pause s (t+1) x ≤ t := by
    intro x _
    have := pause_cases s (t+1) x
    omega
  have h := history s (t+1) {i,j} S apart hx hy delay
  rw [sum_insert (by simpa using ne.symm : i ∉ ({j} : Finset D)),sum_singleton] at h
  have quiet := quiet_pair50 (s:=s) (t:=t) (S:=S)
    (fun d m => by rw [e]; exact fun y => (mem_erase.mp (mem_erase.mp m).2).1 (mem_singleton.mp y))
    (fun d m => by rw [f]; exact fun y => (mem_erase.mp m).1 (mem_singleton.mp y))
  have md : j ∈ (univ.erase i) := mem_erase.mpr ⟨ne,mem_univ _⟩
  have eq : mass s t S = mass s t univ - M s t i - M s t j := by
    unfold S mass
    rw [sum_erase_eq_sub md,sum_erase_eq_sub (mem_univ i)]
  have total := seen_le s (t+1)
  omega

theorem receipts_pair50 (first : plus s t univ = {i}) (second : plus s (t+1) univ = {j}) :
    mass s t univ + M s t (opp i) + M s t (opp j) +
      paid s (t+1) i + paid s (t+1) j + credit s t univ ≤ 2*(t:ℤ)+1 := by
  have pay := history_mass50 first second
  have mid := middle_twins50 first second
  have h := one_growth50 first
  have z (d : D) : M s t d ≤ M s (t+1) d := peak_mono _ _ (Nat.le_succ _)
  have k := z (opp i)
  have l := z (opp j)
  have y := z j
  unfold breadth50 at mid
  omega

lemma height_walk50 (s : Strategy) (t : ℕ) (i : D) {r : ℕ} (h : r ≤ t) :
    H s t i + r ≤ H s r i + t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih =>
    have z := height_change s t i
    omega

lemma charge_age50 (s : Strategy) (t : ℕ) (i : D) :
    2*(M s t i - paid s (t+1) i) + pause s (t+1) i ≤ (t:ℤ)+bonus i := by
  have low := short_step s t i
  change 2*M s t i - bonus i ≤ H s t i at low
  have cap := bonus_upper s (pause s (t+1) i) i
  have pos : 0 ≤ bonus i := by unfold bonus; split <;> simp
  unfold paid
  rcases pause_cases s (t+1) i with e|⟨h,off⟩
  · rw [e,show M s 0 i = 0 from (peak_zero _ s).trans (origin_val i).1]
    have := height_rate s t i
    omega
  rcases (show pause s (t+1) i ≤ t by omega).eq_or_lt with e|lt
  · rw [e]
    omega
  have z := height_walk50 s t i (r:=pause s (t+1) i+1) (by omega)
  unfold active at off
  push Not at off
  omega

theorem pause_pair50 (first : plus s t univ = {i}) (second : plus s (t+1) univ = {j}) :
    2*mass s t univ + 1 + pause s (t+1) i + pause s (t+1) j ≤ 4*(t:ℤ) := by
  have pay := history_mass50 first second
  have a := charge_age50 s t i
  have b := charge_age50 s t j
  have h := bonus_pair50 (s:=s) (t:=t) (i:=i) (j:=j)
    (by rw [first]; exact mem_singleton_self _)
    (by rw [second]; exact mem_singleton_self _)
  omega

theorem deficit50 (first : plus s t univ = {i}) (second : plus s (t+1) univ = {j}) :
    mass s t univ + M s t (opp i) + M s t (opp j) + 2 ≤ 2*(t:ℤ) := by
  have pay := history_mass50 first second
  have pi := bill_nonneg s (t+1) i
  have pj := bill_nonneg s (t+1) j
  have pair := width_pair50 first second
  unfold breadth50 at pair
  omega

theorem opposed50 (first : plus s t univ = {i}) (second : plus s (t+1) univ = {opp i}) :
    2*mass s t univ + 4 ≤ 3*(t:ℤ) := by
  have pay := history_mass50 first second
  have pi := bill_nonneg s (t+1) i
  have pj := bill_nonneg s (t+1) (opp i)
  have mid := middle_twins50 first second
  have cost : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le t))
  have h := one_growth50 first
  have k : M s t (opp i) ≤ M s (t+1) (opp i) := peak_mono _ _ (Nat.le_succ _)
  unfold breadth50 at mid
  rw [(opp_facts i).2] at mid
  omega

/-- In particular, two consecutive ordinary increases by one require
    a deficit of at least two even before those increases. -/
theorem adjacent_singles50
    (first : (plus s t univ).card = 1)
    (second : (plus s (t+1) univ).card = 1) :
    mass s t univ + 2 ≤ 2*(t:ℤ) := by
  obtain ⟨i,e⟩ := card_eq_one.mp first
  obtain ⟨j,f⟩ := card_eq_one.mp second
  have z := deficit50 e f
  have a := nonneg s t (opp i)
  have b := nonneg s t (opp j)
  omega

#print axioms two_turn_front50
#print axioms width_pair50
#print axioms deficit50
#print axioms opposed50
#print axioms receipts_pair50
#print axioms pause_pair50
#print axioms adjacent_singles50
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## BendRelay50.lean

```lean
import Uniform49
import BendTwins50

/-!
# Persistent signed directions over intervals

The relay estimate delayed50 tracks directions until their first
missed step. It gives long_motion50 for arbitrary intervals and
shared_three50 for two turns. See first_dip50 for the forced schedule
at any first crossing of the ordinary mass threshold.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r t : ℕ} {A : Finset D} {d : D}

open scoped Classical in
/-- Signed directions active on every transition with index r through t,
    including both endpoints. -/
noncomputable def persistent50 (s : Strategy) (r t : ℕ) : Finset D :=
  univ.filter (fun d => ∀ k, r ≤ k → k ≤ t → d ∈ moves s k)

def missing50 (s : Strategy) (r t : ℕ) (A : Finset D) : Prop :=
  ∀ d ∈ A, ∃ k, r ≤ k ∧ k ≤ t ∧ ¬active s k d

lemma relay50 (h : missing50 s r t A) :
    missing50 s (r+1) t (A ∩ moves s r) ∧
    front s r A ⊆ front s r (A ∩ moves s r) ∧
    plus s r A ⊆ plus s r (A ∩ moves s r) := by
  refine ⟨?_,?_,?_⟩
  · intro d m
    obtain ⟨da,ma⟩ := mem_inter.mp m
    obtain ⟨k,a,b,c⟩ := h d da
    have ne : r ≠ k := by
      intro e
      subst k
      exact c (mem_filter.mp ma).2
    exact ⟨k,by omega,b,c⟩
  · intro p hp
    obtain ⟨m,d,da,g⟩ := mem_filter.mp hp
    have a : active s r d := active_iff.mpr ⟨p,m,g⟩
    exact mem_filter.mpr ⟨m,d,mem_inter.mpr ⟨da,mem_filter.mpr ⟨mem_univ _,a⟩⟩,g⟩
  intro d hd
  obtain ⟨da,ha⟩ := mem_filter.mp hd
  have b := (range_step49.mp (show d ∈ plus s r univ from mem_filter.mpr ⟨mem_univ _,ha⟩)).1
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨da,b⟩,ha⟩

lemma clear50 {s : Strategy} {r t : ℕ} {A : Finset D} (age : r ≤ t) (off : missing50 s r t A) :
    (front s r A).card + (seen s r).card ≤ (seen s t).card := by
  rcases age.eq_or_lt with eq|lt
  · subst t
    have stop : front s r A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨d,m,a⟩ := nonzero p hp
      obtain ⟨k,l,g,f⟩ := off d m
      have := le_antisymm g l
      subst k
      exact f a
    simp [stop]
  obtain ⟨h,u,_⟩ := relay50 off
  have c := clear50 (r:=r+1) lt h
  have g := advance s r (A ∩ moves s r)
  have z := card_le_card u
  omega
termination_by t-r

theorem delayed50 (age : r < t) (off : missing50 s r t A) :
    mass s (r+1) A + credit s r A ≤ (seen s t).card := by
  obtain ⟨h,u,v⟩ := relay50 off
  have c := clear50 (r:=r+1) age h
  have g := advance s r (A ∩ moves s r)
  have a := card_le_card u
  have b := card_le_card v
  rw [plus_mass]
  unfold credit
  omega

theorem sparse50 (age : r < t) (few : (persistent50 s r t).card ≤ 2) :
    mass s (r+1) univ + 2 ≤ (t:ℤ) + mass s (r+1) (persistent50 s r t) ∧
    mass s r univ + 2 ≤ (t:ℤ) + mass s r (persistent50 s r t) := by
  let D' := persistent50 s r t
  let A := univ \ D'
  have small : (univ \ A).card ≤ 2 := by
    apply le_trans _ few
    apply card_le_card
    intro d h
    simpa [A,D'] using h
  have off : missing50 s r t A := by
    intro d m
    have gap : d ∉ persistent50 s r t := (mem_sdiff.mp m).2
    by_contra! h
    exact gap (mem_filter.mpr ⟨mem_univ _,fun k l g => mem_filter.mpr
      ⟨mem_univ _,h k l g⟩⟩)
  have c : 3 ≤ credit s r A := (initial_credit s small).trans (credit_mono s A (Nat.zero_le r))
  have x := delayed50 age off
  have m := seen_le s t
  have a := plus_mass s r A
  have eq (k : ℕ) : mass s k A + mass s k (persistent50 s r t) =
      mass s k univ := sum_sdiff (subset_univ _)
  have y := eq r
  have z := eq (r+1)
  omega

theorem top_bound50 (s : Strategy) (t : ℕ) (A : Finset D) :
    mass s t A ≤ ((t:ℤ)+1)/2 * A.card := by
  have x (d : D) : M s t d ≤ ((t:ℤ)+1)/2 := by
    have b := short_step s t d
    change 2*M s t d - bonus d ≤ H s t d at b
    have q := height_rate s t d
    have h : bonus d ≤ 1 := by unfold bonus; split <;> simp
    omega
  calc
    mass s t A ≤ ∑ _d ∈ A, ((t:ℤ)+1)/2 := sum_le_sum (fun d _ => x d)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- A single large mass measurement forces long stretches on which
    the same one or two signed directions advance without interruption. -/
theorem long_motion50 (size : 2*(r:ℤ) ≤ mass s r univ) (age : r < t) :
    (t ≤ 2*r+1 → 1 ≤ (persistent50 s r t).card) ∧
    (2*t ≤ 3*r+2 → 2 ≤ (persistent50 s r t).card) := by
  by_cases many : 2 ≤ (persistent50 s r t).card
  · exact ⟨fun _ => by omega,fun _ => many⟩
  have a := (sparse50 age (s:=s) (by omega)).2
  have b := top_bound50 s r (persistent50 s r t)
  constructor
  · intro tlim
    by_contra! low
    rw [show (persistent50 s r t).card = 0 by omega,Nat.cast_zero,mul_zero] at b
    omega
  intro tlim
  have x := mul_le_mul_of_nonneg_left
    (show ((persistent50 s r t).card:ℤ) ≤ 1 by omega)
    (show 0 ≤ ((r:ℤ)+1)/2 by omega)
  rw [mul_one] at x
  omega

lemma cap_two50 (s : Strategy) (t : ℕ) (A : Finset D) (few : A.card ≤ 2) :
    mass s t A ≤ ((t:ℤ)+1)/2 * 2 :=
  (top_bound50 _ _ _).trans (mul_le_mul_of_nonneg_left (by omega) (by omega))

/-- Either endpoint with mass at least twice its date suffices here.
    The endpoints are the start date t and the intermediate date t+1. -/
theorem shared_three50 (size : 2*(t:ℤ) ≤ mass s t univ ∨
    2*((t:ℤ)+1) ≤ mass s (t+1) univ) :
    3 ≤ (persistent50 s t (t+1)).card := by
  by_contra! low
  have f : (persistent50 s t (t+1)).card ≤ 2 := by omega
  obtain ⟨a,b⟩ := sparse50 (t:=t+1) (Nat.lt_succ_self t) f
  have x := cap_two50 s (t+1) _ f
  have y := cap_two50 s t _ f
  rcases size with z|z
  · have inc := plus_mass s t univ
    have pos : 0 < (plus s t univ).card := by
      by_contra! no
      have h := (width_ceiling49 (s:=s) (t:=t) (by omega)).1
      omega
    omega
  omega

theorem common_gains50 (s : Strategy) (t : ℕ) :
    persistent50 s t (t+1) ⊆ plus s t univ ∪ plus s (t+1) univ := by
  intro d m
  have a := (mem_filter.mp m).2
  by_cases eq : bonus d = (t:ℤ)%2
  · exact mem_union_right _ (range_step49.mpr ⟨a _ (Nat.le_succ _) le_rfl,by omega⟩)
  exact mem_union_left _ (range_step49.mpr ⟨a _ le_rfl (Nat.le_succ _),eq⟩)

/-- Local form of a first drop below twice the date. -/
theorem first_dip50
    (start : 2*(t:ℤ) ≤ mass s t univ)
    (mid : 2*((t:ℤ)+1) ≤ mass s (t+1) univ)
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    mass s t univ = 2*(t:ℤ) ∧ mass s (t+1) univ = 2*((t:ℤ)+1) ∧
    (plus s t univ).card = 2 ∧ (plus s (t+1) univ).card = 1 ∧
    (persistent50 s t (t+1)).card = 3 ∧
    persistent50 s t (t+1) = plus s t univ ∪ plus s (t+1) univ := by
  have a := plus_mass s t univ
  have b := plus_mass s (t+1) univ
  change mass s (t+2) univ = _ at b
  have lower := shared_three50 (Or.inl start)
  have sub := common_gains50 s t
  have num := card_le_card sub
  have upper := card_union_le (plus s t univ) (plus s (t+1) univ)
  have pos : 0 < (plus s (t+1) univ).card := by
    by_contra! no
    have h := (width_ceiling49 (s:=s) (t:=t+1) (by omega)).1
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  exact eq_of_subset_of_card_le sub (by omega)

/-- A single step starting with at most one unit of deficit forces
    at least two ordinary increases on the immediately following turn. -/
theorem recovery_after50 (size : 2*(t:ℤ) ≤ mass s t univ + 1)
    (small : (plus s t univ).card = 1) :
    2 ≤ (plus s (t+1) univ).card := by
  by_contra! low
  by_cases z : (plus s (t+1) univ).card = 0
  · have h := (width_ceiling49 z).1
    have w := plus_mass s t univ
    omega
  have q := adjacent_singles50 small (by omega)
  omega

#print axioms recovery_after50
#print axioms delayed50
#print axioms long_motion50
#print axioms shared_three50
#print axioms first_dip50
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## BendTriple50.lean

```lean
import BendRelay50

/-!
# Three transitions before a first deficit

The directions giving the two final ordinary gains and the singleton
after them all had to be moving in signed height one transition earlier.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t : ℕ} {A : Finset D}

/-- Any subset of at most two advancing directions has combined
    ordinary maximum at most t. Only the second turn's sole gain can require
    rounding the half-date upward. -/
lemma terminal_pair50 (few : A.card ≤ 2)
    (sub : A ⊆ plus s t univ ∪ plus s (t+1) univ)
    (one : (plus s (t+1) univ).card = 1) :
    mass s t A ≤ t := by
  let p := fun d : D => d ∈ plus s (t+1) univ
  have g : (A.filter p).card ≤ 1 := by
    apply le_trans _ one.le
    exact card_le_card (fun _ h => (mem_filter.mp h).2)
  have local_bound (d : D) (a : d ∈ A) :
      M s t d ≤ (t:ℤ)/2 + if p d then (t:ℤ)%2 else 0 := by
    have cap (k : ℕ) : M s k d ≤ ((k:ℤ)+1)/2 := by
      have b := short_step s k d
      change 2*M s k d - bonus d ≤ H s k d at b
      have h : bonus d ≤ 1 := by unfold bonus; split <;> simp
      have r := height_rate s k d
      omega
    split
    · have := cap t
      omega
    rename_i miss
    have hit := (mem_union.mp (sub a)).resolve_right miss
    have rise := gain_iff.mp (mem_filter.mp hit).2
    have := cap (t+1)
    omega
  have f := sum_le_sum local_bound
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at f
  change (∑ d ∈ A, M s t d) ≤ (A.card:ℤ) * ((t:ℤ)/2) +
    ((A.filter p).card:ℤ) * ((t:ℤ)%2) at f
  have u := mul_le_mul_of_nonneg_right (show (A.card:ℤ) ≤ 2 by omega)
    (show 0 ≤ (t:ℤ)/2 by omega)
  have v := mul_le_mul_of_nonneg_right (show ((A.filter p).card:ℤ) ≤ 1 by omega)
    (show 0 ≤ (t:ℤ)%2 by omega)
  rw [one_mul] at v
  unfold mass
  omega

/-- The three gains across the last two turns of the first dip give
    exactly the signed directions persistent across all three turns. -/
theorem three_dip50
    (start : 2*((t:ℤ)+1) ≤ mass s (t+1) univ)
    (mid : 2*((t:ℤ)+2) ≤ mass s (t+2) univ)
    (dip : mass s (t+3) univ < 2*((t:ℤ)+3)) :
    (persistent50 s t (t+2)).card = 3 ∧
    persistent50 s t (t+2) = plus s (t+1) univ ∪ plus s (t+2) univ := by
  obtain ⟨_,_,_,one,cnt,eq⟩ := first_dip50 (s:=s) (t:=t+1) (by omega)
    (by change _ ≤ mass s (t+2) univ; omega) (by change mass s (t+3) univ < _; omega)
  change (plus s (t+2) univ).card = 1 at one
  change (persistent50 s (t+1) (t+2)).card = 3 at cnt
  change persistent50 s (t+1) (t+2) = plus s (t+1) univ ∪ plus s (t+2) univ at eq
  have sub : persistent50 s t (t+2) ⊆ persistent50 s (t+1) (t+2) := by
    intro d h
    have f := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,fun k a b => f k (by omega) b⟩
  have same : persistent50 s t (t+2) = persistent50 s (t+1) (t+2) := by
    apply eq_of_subset_of_card_le sub
    by_contra! low
    have few : (persistent50 s t (t+2)).card ≤ 2 := by omega
    have bound := terminal_pair50 (s:=s) (t:=t+1) few (eq ▸ sub) one
    have charge := (sparse50 (r:=t) (t:=t+2) (by omega) few).1
    omega
  rw [same]
  exact ⟨cnt,eq⟩

#print axioms terminal_pair50
#print axioms three_dip50
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Sensor57.lean

```lean
import Uniform49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r m : ℕ} {S : Finset D}

/-- A score for a chosen set of directions, evaluated after turn n+1. -/
noncomputable def score57 (s : Strategy) (n : ℕ) (S : Finset D) : ℤ :=
  2 * credit s n S + (∑ i ∈ S, (H s n i + bonus i - 1)) - n - 1

theorem cap57 (s : Strategy) (n : ℕ) (S : Finset D) :
    score57 s n S + n + 1 ≤ 2*((front s n S).card : ℤ) + 2*(seen s n).card := by
  have h (i : D) (_ : i ∈ S) :
      H s n i + bonus i - 1 ≤ 2*M s n i := by
    have := bonus_upper s n i
    omega
  have x := sum_le_sum h
  rw [← mul_sum] at x
  unfold score57 credit mass
  omega

theorem rise57 (live : (front s n S).Nonempty) :
    score57 s n S ≤ score57 s (n+1) S := by
  obtain ⟨p,hp⟩ := live
  obtain ⟨i,hi,g⟩ := nonzero p hp
  have sum : (∑ j ∈ S, (H s n j + bonus j - 1)) <
      ∑ j ∈ S, (H s (n+1) j + bonus j - 1) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,hi,?_⟩
    · have := height_mono s j (show n ≤ n+1 by omega)
      omega
    · unfold active at g
      omega
  have h : credit s n S ≤ credit s (n+1) S := credit_mono s S (Nat.le_succ n)
  unfold score57
  omega

theorem due57 (stop : Contained (play s m)) (n : ℕ) (S : Finset D) :
    score57 s n S ≤ (rim (burn s m)).card := by
  classical
  have ex : ∃ l, n ≤ l ∧ front s l S = ∅ := by
    refine ⟨m+n,by omega,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro p hp
    obtain ⟨d,_,act⟩ := nonzero p hp
    exact quiet stop (by omega) d act
  let l := Nat.find ex
  obtain ⟨nl,off⟩ : n ≤ l ∧ front s l S = ∅ := Nat.find_spec ex
  have advance (k : ℕ) (nk : n ≤ k) (kl : k ≤ l) :
      score57 s n S ≤ score57 s k S := by
    induction k,nk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (ih (by omega)).trans (rise57 (nonempty_iff_ne_empty.mpr
        (fun bad => Nat.find_min ex kl ⟨hj,bad⟩)))
  have upper := cap57 s l S
  rw [off,card_empty] at upper
  have a := advance l nl le_rfl
  have b := final_guards stop l
  have c := seen_le s l
  omega

theorem active57 (s : Strategy) (n : ℕ) :
    2*((front s n univ).card : ℤ) + 2*(seen s n).card + (plus s n univ).card -
      (moves s n).card - n - 1 ≤ score57 s n (moves s n) := by
  classical
  have h (i : D) (hi : i ∈ moves s n) :
      2*M s n i ≤ H s n i + bonus i - 1 +
        (if i ∈ quietColor49 n then (1:ℤ) else 0) := by
    have t : 2*M s n i - bonus i ≤ H s n i := short_step s n i
    split
    · omega
    rename_i bad
    have off : bonus i ≠ (n:ℤ)%2 := fun e => bad (mem_filter.mpr ⟨mem_univ _,e⟩)
    have x := gain_iff.mp (mem_filter.mp (range_step49.mpr ⟨hi,off⟩)).2
    have y : 2*M s (n+1) i - bonus i ≤ H s (n+1) i := short_step s (n+1) i
    have g := height_change s n i
    omega
  have x := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← sum_filter] at x
  have sub : (moves s n).filter (fun i => i ∈ quietColor49 n) = moves s n ∩ quietColor49 n := by
    ext i
    simp
  rw [sub,sum_const,nsmul_eq_mul,mul_one] at x
  have t := split_count49 s n
  have f : front s n (moves s n) = front s n univ :=
    restricted (subset_univ _) (fun i hi a => mem_filter.mpr ⟨hi,a⟩)
  unfold score57 credit mass
  rw [f]
  omega

theorem step57 (h : (n:ℤ)+2*r ≤ score57 s n S) (pos : 1 ≤ r) :
    (burn s n).card + r ≤ (burn s (n+1)).card ∧ score57 s n S ≤ score57 s (n+1) S := by
  have c := cap57 s n S
  have k := seen_le s n
  have a : r ≤ (front s n S).card := by omega
  have dis : Disjoint (burn s n) (front s n S) := by
    refine disjoint_left.mpr ?_
    intro p m h
    obtain ⟨_,i,_,g⟩ := mem_filter.mp h
    exact (lt_irrefl _) (g p m)
  have sub : burn s n ∪ front s n S ⊆ burn s (n+1) :=
    union_subset (burn_mono s (Nat.le_succ n)) (filter_subset _ _)
  have w := card_le_card sub
  rw [card_union_of_disjoint dis] at w
  exact ⟨by omega,rise57 (card_pos.mp (by omega))⟩

theorem projection57 (r : ℕ) (h : (n:ℤ)+2*r+1 ≤ score57 s n S) :
    (burn s n).card + r*(r+1) ≤ (burn s (n+2*r)).card := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    have a := step57 (s:=s) (S:=S) (n:=n) (r:=r+1) (by omega) (by omega)
    have b := step57 (s:=s) (S:=S) (n:=n+1) (r:=r+1) (by omega) (by omega)
    change (burn s (n+1)).card + (r+1) ≤ (burn s (n+2)).card ∧
      score57 s (n+1) S ≤ score57 s (n+2) S at b
    have tail := ih (n:=n+2) (by omega)
    rw [show n+2*(r+1)=n+2+2*r by omega,show (r+1)*(r+1+1) = r*(r+1)+2*(r+1) by ring]
    omega

#print axioms due57
#print axioms active57
#print axioms projection57
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```
