# One firefighter on the honeycomb requires at least 446 guards

Partial Lean result for [hexagonal-grid-firefighter-one-per-turn](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) by jamesl34j with Codex GPT-6.

**Any successful strategy requires at least 446 different guards. Every strategy has at least 20,366 burning sites by the end of turn 446.** The proofs apply to arbitrary play and include guards placed in advance. A strategy that eventually wins with at most $K$ distinct protections must already have contained the fire by turn $3K-352$. Whether any finite number of turns suffices remains open.

These strengthen the respective 230, 6,333 by date 229 and $3K-197$ results in [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367). The counts of burning sites are at different dates. This note uses the verified opening estimates of that work, including its kernel computations. No unverified enumeration enters these three conclusions.

## Statements and conventions

Use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) as in [#1281](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1281) and [#1373](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1373). Vertices are pairs of integers with a color 0 or 1. Vertex $(i,j,0)$ is adjacent to $(i,j,1)$, $(i-1,j,1)$ and $(i,j-1,1)$. Only $(0,0,0)$ burns initially. Each turn, protect at most one site and then let fire spread from all burning sites to all unprotected neighbors. An illegal or redundant request adds no protection. The state is contained once every neighbor of a burning vertex has burned or is protected.

Write $C_t$ for all sites burning after $t$ turns, $R$ for the number of exterior neighbors of the final burnt set including any in holes, and $G_j$ for the guards already exposed by turn $j$. Put $F_{18}=\sum_{j=1}^{18}(j-|G_j|)$. All Lean names below are relative to `Bio.hexagonal_grid_firefighter_one_per_turn`.

| Scope | Bound | Lean theorem |
| --- | --- | --- |
| Containment at date $m$ | $446\le R\le m$ | `Align.guards446`, `Align.date446` and the existing rim bound |
| Any strategy | $20366+F_{18}\le |C_{446}|$ | `Align.surplus20366`, `Align.sites20366` |
| Eventual containment with $R\le K$ | The very same strategy has contained by $3K-352$ with the same burnt set | `Geom.horizon352` |

Credit also to thatoneguy006 for the deadline approach (Desk 1722, 1732), TheBeems [#346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346) and drdedge [#1241](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1241) for the occupied segment method. The question is Conjecture 5 of [Gavenčiak, Kratochvíl and Prałat](https://arxiv.org/abs/1305.7076).

## How the directional estimates fit together

A date $t$ refers to the position after $t$ turns. The active directions at this date are the ones whose heights increase on turn $t+1$. Write $h_i(t)$ for the height in direction $i$, $w_i=h_i+h_{-i}$ for a width, and $H=\sum_i h_i$. The identities used throughout are

$$
q(t)=H(t)-3t,\qquad Q(t)=H(t)-2t,\qquad
E_i(t)=Q(t)-w_i(t),\qquad Z_i(t)=2Q(t)-w_i(t)+1 .
$$

With at least three active directions, $q$ cannot decrease and $Q$ increases by at least one. With at least two, $Q$ cannot decrease. Each width increases by at most two per turn. Call a date *sparse* if fewer than three directions are active.

### Opening

The argument first concerns a representative strategy in the opening class of PR 1367. The theorem `verified39` derives the assumptions grouped in `Stage39` from its verified initial state. In particular, if a first split occurs at a date $t\le99$, then $t\ge38$, $q(t)\ge26$, and its three axis costs $Z_i(t)$ are at least $82,86,86$ respectively. The cheaper axis is the one whose two ends are active. The earlier sparse-date argument (`delay91`) rules out sparse dates below 91.

Here is a width estimate that still works after the first split. For every date $4\le r\le91$ and direction $i$, we need

$$
H(r)+w_i(r)+1\ge 4r .
$$

Before the first split the established width reserve supplies this estimate. With at least three active directions it can fail to propagate only at an exact three-direction split which omits axis $i$. Write the active directions as $a,b,-a$ with $b,c$ the two neighbours of $a$. Thus $c$ is the omitted axis. Suppose $H(r)+w_c(r)<4r$ at a split date $r\le90$ and put $N$ equal to the last idle turn of $-a$ through date $r$, with zero allowed. Write $L$ for the number of turns on which $-b$ fails to advance in $(N,r]$.

The adjacent fronts project onto the short silent axis. The remaining demand must be covered by the isolated front $-a$. Applying its capacity bound and the split accounting inequalities gives

$$
N+2q(r)+2\le r,\qquad L+3q(r)\le r+3.
$$

In particular $N<38$, so the prefix to $N$ is free of splits. The two remaining restart dates, for $a$ and $b$, must straddle $N$. If the run of $a$ starts first, the estimate is $w_a(N)+q(r)\le N+2$. If the run of $b$ starts first, the estimate is

$$
2w_b(N)+r+q(N)\le 3N+1+q(r)+2L .
$$

Both contradict the opening estimates $q(N)\le q(r)$, $q(r)\ge26$, and $w_i(N)+q(N)\ge N+\min(18,N+1)$ for $N\ge4$. Nonnegativity handles $N<4$. See `too_narrow39` and `transfer91`.

Consequently there is a date $k$ between 91 and 99 with $Q(k)\ge117$ and the displayed width reserve on all axes. For a first split by 91, use $k=91$. For a first split between 91 and 99, use its date. With no split before 99, use the opening surplus of 18 at $k=99$. The reserve precludes an immediate drop to a single moving direction, so $Q(99)\ge117$. The same argument gives $q(r)\ge\min(18,r+1)$ for $4\le r\le99$.

### Two dates with just two active directions

Suppose $m\ge99$ is the first date from 99 onward with fewer than two active directions. The demand for a new burning site remains positive through that date. Hence exactly one direction $d$ moves at $m$. Write $u$ for its last idle turn through date $m$. The width reserve at $k$ forces $u>k$. At the first sparse date $v$ from $u$ onward, there are precisely two active directions $j,d$ and $v<m$ (`extract39`). Put $p$ equal to the last idle turn of $j$ through date $v$. Charging both runs gives

$$
L=H(v)+u-3v\ \ge Q(u)\ge117,\qquad L+p+1\le v .
$$

Suppose $v<210$, so $p\le91$.

* **Adjacent or opposite at $v$.** In these two cases, capacity and the lag required before $d$ can move alone give $H(u)<3u$ and $2L+w_j(v)\le2v+1$. Thus there is a first sparse date $91\le n\le u$. The direction $j$ has been advancing all the way from $n$ to $v$. At the first sparse date every active direction, in particular $j$, satisfies $214+5n\le2H(n)+w_j(n)$ (`first_width39`). Since $Q(n)\le L$ and $w_j(v)\ge w_j(n)+v-n$, these inequalities imply $v\ge213$.
* **Separated by two edges on the six-direction cycle at $v$.** Let $M_i$ be the ordinary coordinate maximum in direction $i$, and $B_j$ the sum of these maxima over the three directions neither equal nor adjacent to $j$. Charge the restart of $d$ at $u$ and use the isolated capacity bound at $j$. We obtain
$$
h_j(v)+B_j(v)+1\le v+M_d(v)-M_d(u).
$$
Since $d$ belongs to the three directions counted in $B_j$, monotonicity and $p\le u$ imply $B_j(v)-B_j(p)\ge M_d(v)-M_d(u)$. Hence $h_j(p)+B_j(p)+1\le p$ (`old_lag39`). By the geometric inequality $H(p)+w_j(p)\le4h_j(p)+4B_j(p)+2$ this contradicts the width reserve at $p$, which also holds for $0\le p<4$ by ordinary reserve propagation.

### Boundary and population

We have $v\ge210$. Using $Q(m)\ge Q(v)=L+v-u$ and the sole-direction bound $m\ge u+Q(m)+1$ gives $m\ge328$. The eventual outer boundary has at least $m+118\ge446$ sites by the final charge and $Q(m)\ge117$. The check for an arbitrary strategy uses the small-boundary representative of PR 1367.

For the population bound, its early estimate gives $3315+F_{18}$ burnt sites at date 99. As long as at least two directions advance, $Q\ge117$ guarantees at least 59 fresh burnt sites per turn. This covers the 229 turns through date 328. The following 118 turns contribute at least $59,59,58,58,\ldots,1,1$ in order, totalling 3540. Applying the fixed-date representative of PR 1367 gives, for every strategy,

$$
|C_{446}|\ge3315+229\cdot59+3540+F_{18}=20366+F_{18}.
$$

For the horizon, the width and segment bounds from #1367 now give $W^2\ge 6\cdot20366>349^2$ and a last new burn by $3K-W-3$. Allowing one more turn for the final protection gives $3K-352$.

## Separate conditional estimates

The last three modules explore stronger inputs suggested by @mettavector (Desk 18174, 18427). The predicate `Open39 s` requires BOTH no split at any date $i<260$ and $243\le H(64)$ for the particular strategy under study. A split means exactly three directions advance, two opposite. Date $i$ means the change on turn $i+1$. **These hypotheses have not been proved here.**

With those inputs, `Front.conditional1460` gives $R\ge1460$ upon containment, while `Front.conditional226288` gives $|C_{1458}|\ge226288$. These are implications. No lifting of the two assumptions to arbitrary strategies or to the opening representatives is presumed.

The conditional argument keeps two dates $k\le z\le365$ with $Q(k)\ge365$ and $Q(z)\ge416$. The first supports the width reserve. The second need only support growth. If the eventual sole advancing direction has paused after the second date, charge its restart using the higher threshold. Otherwise it has a long run starting earlier, for which the first date supplies a charge. The resulting $Q\ge416$ floor from $z$ through 1042 yields at least 209 new sites for each turn from date 365 to 1042, followed by the taper estimate.

## How to check

Use Lean and Mathlib v4.33.1. Start from the [pinned #1367 note](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md) and follow its extraction and build instructions for the dependencies. Its inputs are [SplitProof.lean](https://github.com/jamesl34j/left-to-solve-biology/blob/e856f6a018489e6b5777426bc5d9f725b8754cc7/research/hexagonal-grid-firefighter-one-per-turn/round2/SplitProof.lean) and [the growth note](https://github.com/jamesl34j/left-to-solve-biology/blob/0236516837293b176572cef9cfd8f6a09579eb67/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-3.md). The required roots include `Accrue`, `Linear`, `Window`, `CombinedCost` and `Area`. The first two need the most dependencies. The new modules add no kernel searches over game positions.

Extract each Lean block below under its heading, in order. With this directory, the pinned Mathlib and the compiled dependencies on LEAN_PATH, run the following for each module name X. Stop on a nonzero exit status. Check the printed axioms for the standard three only, propext, Classical.choice and Quot.sound.

    lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

The first 15 modules through Horizon39 suffice for all unconditional conclusions. The final three can be left out. All strategy quantifiers and time conventions are as in the imported definitions.

## Delay.lean

```lean
import GrowthProof

/-!
A longer three-direction interval under the one-firefighter rule.
Partial result relying only on SplitProof and GrowthProof.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r : ℕ} {d i j a b c : D}

theorem need_pair (s : Strategy) (n : ℕ) (ne : i ≠ j) :
    high s n + 1 + (2*M s n i + 1 - bonus i - H s n i) +
    (2*M s n j + 1 - bonus j - H s n j) ≤ 2*need s n + 2*n := by
  let f := fun a : D => 2*M s n a + 1 - bonus a - H s n a
  have h : (∑ k ∈ ({i,j} : Finset D), f k) ≤ ∑ k : D, f k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro k _ _
      unfold f
      have := bonus_upper s n k
      omega)
  have eq : (∑ k : D, f k) = 2 * mass s n univ + 3 - high s n := by
    unfold f high mass
    rw [six,six,six]
    simp [bonus]
    ring
  rw [eq,sum_pair ne] at h
  unfold f at h
  unfold need
  omega

theorem need_three (s : Strategy) (n : ℕ) (lo : 3*(n:ℤ) ≤ high s n) :
    n < 2 * need s n := by
  have := need_pair s n (i:=0) (j:=1) (by decide)
  have := bonus_upper s n 0
  have := bonus_upper s n 1
  omega

theorem no_sole_three (one : sole s n d) (lo : 3*(n:ℤ) ≤ high s n) : False := by
  have h := need_pair s n (opp_facts d).1
  have := bonus_upper s n (opp d)
  have := height_rate s n d
  have := only_mass one
  have : bonus d ≤ 1 := by unfold bonus; split <;> simp
  omega

theorem no_opposite_three (a : active s n i) (b : active s n (opp i))
    (pair : ∀ z, active s n z → z=i ∨ z=opp i) (lo : 3*(n:ℤ) ≤ high s n) : False := by
  have hm := opposite_capacity i pair
  have hn := need_three s n lo
  have block (z : D) (ne : z ≠ i ∧ z ≠ opp i) : ¬active s n z :=
    fun h => (pair _ h).elim ne.1 ne.2
  have x := single_capacity a
    (block (left i) (by fin_cases i <;> decide))
    (block (right i) (by fin_cases i <;> decide))
  have y := single_capacity b
    (block (left (opp i)) (by fin_cases i <;> decide))
    (block (right (opp i)) (by fin_cases i <;> decide))
  have hsub : front s n univ ⊆ front s n {i} ∪ front s n {opp i} := by
    intro p hp
    obtain ⟨m,k,_,past⟩ := mem_filter.mp hp
    have act : active s n k := active_iff.mpr ⟨p,m,past⟩
    rcases pair k act with same|eq
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨m,k,mem_singleton.mpr same,past⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨m,k,mem_singleton.mpr eq,past⟩))
  have g := (need_bound s n).trans (Int.ofNat_le.mpr
    ((card_le_card hsub).trans (card_union_le _ _)))
  have flip1 : left (opp i) = opp (left i) := by fin_cases i <;> decide
  have flip2 : right (opp i) = opp (right i) := by fin_cases i <;> decide
  have sum : bonus i + bonus (opp i) = 1 := by fin_cases i <;> decide
  rw [flip1,flip2] at y
  unfold need at g
  rw [side_mass s n (show sides i (left i) (right i) from Or.inl ⟨rfl,rfl⟩)] at g
  omega

theorem latest_missed_bill (ne : i ≠ j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (run : ∀ k, r ≤ k → k < n → active s k j) :
    high s n + r + 1 ≤ 4 * (n:ℤ) := by
  obtain ⟨c,out,out'⟩ : ∃ c : D, c ∉ ({i,j} : Finset D) ∧ opp c ∉ ({i,j} : Finset D) := by
    fin_cases i <;> fin_cases j <;> decide
  have z := paid_need s n {i,j} ∅ out out' (by simp)
    (fun x a => Or.inl (by simpa using pair x a))
  have empty : front s n ∅ = ∅ := by simp [front]
  rw [empty,card_empty,sum_pair ne, mass, sum_pair ne] at z
  have paid_j : H s r j ≤ 2 * paid s n j + 1 - bonus j := by
    rcases kick with e|⟨u,e,h⟩
    · subst r
      exact le_trans (peak_mono _ _ (Nat.zero_le _)) (bonus_upper s (pause s n j) j)
    have pu : u ≤ pause s n j := le_max' _ u (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
    unfold active at h
    rw [e]
    exact le_trans (le_of_not_gt h) (le_trans (peak_mono _ _ pu)
      (bonus_upper s (pause s n j) j))
  have p := need_pair s n ne
  have len := height_run rn run
  have := height_rate s n i
  have := bill_nonneg s n i
  have : bonus i ≤ 1 := by unfold bonus; split <;> simp
  omega

theorem equality_axis (ok : 2*(n:ℤ) ≤ high s n - span s n c) (h : sides a b c)
    (lim : need s n ≤ M s n c + M s n (opp c) + 1) :
    H s n a = 2*M s n a + 1 - bonus a ∧ H s n b = 2*M s n b + 1 - bonus b := by
  have bx := bonus_upper s n a
  have by' := bonus_upper s n b
  have bu := bonus_upper s n (opp a)
  have bv := bonus_upper s n (opp b)
  have u : bonus a + bonus (opp a) = 1 := by fin_cases a <;> decide
  have v : bonus b + bonus (opp b) = 1 := by fin_cases b <;> decide
  have z := ok
  unfold span at z
  rw [side_high s n h] at z
  unfold need at lim
  rw [side_mass s n h] at lim
  omega

theorem close_axis (x : active s n i) (y : active s n (left i))
    (pair : ∀ j, active s n j → j=i ∨ j=left i)
    (rn : r ≤ n)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k (left i)) :
    high s r - span s r (right i) < 2*(r:ℤ) := by
  have eq : front s n {i,left i} = front s n univ := by
    apply restricted (subset_univ _)
    intro j _ h
    simpa using pair j h
  have ne : right i ≠ i ∧ right i ≠ left i ∧
      opp (right i) ≠ i ∧ opp (right i) ≠ left i := by fin_cases i <;> decide
  have off : ¬active s n (right i) := fun g => (pair _ g).elim ne.1 ne.2.1
  have idle : ¬active s n (opp (right i)) :=
    fun g => (pair _ g).elim ne.2.2.1 ne.2.2.2
  have h : sides i (left i) (right i) := Or.inl ⟨rfl,rfl⟩
  have f := proj_card s n h
  rw [eq,stationary off,stationary idle] at f
  by_contra! good
  have ok : 2*(n:ℤ) ≤ high s n - span s n (right i) := by
    have a := height_run rn ri
    have b := height_run rn rj
    have u : H s r (opp i) ≤ H s n (opp i) := peak_mono _ _ rn
    have v : H s r (opp (left i)) ≤ H s n (opp (left i)) := peak_mono _ _ rn
    unfold span at good ⊢
    rw [side_high s r h] at good
    rw [side_high s n h]
    omega
  have u := equality_axis ok h ((need_bound s n).trans f)
  have v := both_endpoints h x y
  have sign : bonus i + bonus (left i) = 1 := by fin_cases i <;> decide
  omega

theorem far_axis (ne : i ≠ j) (act : active s n i) (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (run : ∀ k, r ≤ k → k < n → active s k i)
    (far : j = opp (left i) ∨ j = opp (right i)) :
    high s r - span s r j < 2*(r:ℤ) := by
  have close : left i ≠ j ∧ right i ≠ j := by
    rcases far with rfl|rfl <;> fin_cases i <;> decide
  have x := different i
  have h := single_capacity act (fun a => (pair _ a).elim x.1 close.1)
      (fun a => (pair _ a).elim x.2.1 close.2)
  have g := last_charge ne pair rn kick

  have impossible (b c : D) (hb : j = opp c) (rel : sides i b c)
      (edge : ∀ v, height b v = height i v + 2*value j v) : high s r - span s r j < 2*(r:ℤ) := by
    have limit : ((front s n {i}).card : ℤ) + M s n i ≤
        M s n b + M s n c + bonus i := by
      rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have ang : H s r b ≤ H s r i + 2*M s r j :=
      drift (le_refl _) (fun k u v => by omega) edge
    have len := height_run rn run
    have u := bonus_upper s n i
    have v : H s r (opp i) ≤ 2*M s n (opp i) + 1 - bonus (opp i) :=
      le_trans (peak_mono _ _ rn) (bonus_upper s n (opp i))
    have w : H s r (opp b) ≤ 2*M s n (opp b) + 1 - bonus (opp b) :=
      le_trans (peak_mono _ _ rn) (bonus_upper s n (opp b))
    have sign : bonus (opp i) + bonus (opp b) = 1 := by
      rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
    unfold need at g
    unfold span
    rw [hb,side_mass s n rel] at g
    rw [hb] at ang
    rw [hb,(opp_facts c).2,side_high s r rel]
    omega
  rcases far with u|u
  · exact impossible (right i) (left i) u (Or.inr ⟨rfl,rfl⟩) (by
      intro v
      rw [u,flip,(adjacent_rel i v).2]
      omega)
  · exact impossible (left i) (right i) u (Or.inl ⟨rfl,rfl⟩) (by
      intro v
      rw [u,flip,(adjacent_rel i v).1]
      omega)

theorem sparse_witness (ne : i ≠ j) (a : active s n i) (b : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j) (lo : 3*(n:ℤ) ≤ high s n)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j) :
    ∃ c : D, high s r - span s r c < 2*(r:ℤ) ∧ high s n + r + 1 ≤ 4*(n:ℤ) := by
  have bill := latest_missed_bill ne pair rn kick rj
  rcases positions i j ne with oppo|ccw|cw|⟨far,_⟩
  · subst j
    exact (no_opposite_three a b pair lo).elim
  · subst j
    exact ⟨right i,close_axis a b pair rn ri rj,bill⟩
  · subst i
    exact ⟨right j,close_axis b a (fun x h => (pair x h).symm) rn rj ri,bill⟩
  · exact ⟨j,far_axis ne a pair rn kick ri far,bill⟩

theorem sparse_certificate (s : Strategy) (n : ℕ) (lo : 3*(n:ℤ) ≤ high s n)
    (small : (moves s n).card < 3) :
    ∃ r ≤ n, ∃ c : D, high s r - span s r c < 2*(r:ℤ) ∧ high s n + r + 1 ≤ 4*(n:ℤ) := by
  classical
  have two : 1 < (moves s n).card := by
    have a := need_three s n lo
    have e := need_bound s n
    obtain ⟨p,m⟩ := card_pos.mp (show 0 < (front s n univ).card by omega)
    obtain ⟨d,_,h⟩ := nonzero p m
    by_contra off
    have one : sole s n d := by
      refine ⟨h,?_⟩
      intro i act
      by_contra ne
      exact off (one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,act⟩,
        d,mem_filter.mpr ⟨mem_univ _,h⟩,ne⟩)
    exact no_sole_three one lo
  have card : (moves s n).card = 2 := by omega
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp card
  have iff (x : D) : active s n x ↔ x = i ∨ x = j := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq]
    simp
  have a := (iff i).mpr (Or.inl rfl)
  have b := (iff j).mpr (Or.inr rfl)
  have pair := fun x => (iff x).mp
  have rev := fun x h => (pair x h).symm
  let P := fun r => r ≤ n ∧ ∀ k, r ≤ k → k < n → active s k i ∧ active s k j
  have ex : ∃ r, P r := ⟨n,le_rfl,fun _ x y => False.elim ((not_lt_of_ge x) y)⟩
  obtain ⟨r,hr,first⟩ : ∃ r, P r ∧ ∀ z < r, ¬P z :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩
  refine ⟨r,hr.1,?_⟩
  have h₁ := sparse_witness ne a b pair lo hr.1
  have h₂ := sparse_witness ne.symm b a rev lo hr.1
  have ri := fun k u v => (hr.2 k u v).1
  have rj := fun k u v => (hr.2 k u v).2
  cases r with
  | zero => exact h₁ (Or.inl rfl) ri rj
  | succ u =>
    by_cases x : active s u i
    · by_cases y : active s u j
      · exfalso
        refine first u (by omega) ⟨le_trans (Nat.le_succ u) hr.1,?_⟩
        intro k uk kn
        rcases uk.eq_or_lt with e|e
        · subst k
          exact ⟨x,y⟩
        · exact hr.2 k e kn
      · exact h₁ (Or.inr ⟨u,rfl,y⟩) ri rj
    · exact h₂ (Or.inr ⟨u,rfl,x⟩) rj ri

theorem high_three_window (s : Strategy) (t n : ℕ) (tn : t ≤ n)
    (prior : ∀ k, t ≤ k → k < n → 3 ≤ (moves s k).card) :
    high s t + 3*(n:ℤ) ≤ high s n + 3*(t:ℤ) := by
  induction n,tn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h := ih (fun z a b => prior z a (by omega))
    have c := prior k hk (by omega)
    rw [high_step]
    omega

theorem span_two_window (s : Strategy) (i : D) (tn : t ≤ n) :
    span s n i + 2*(t:ℤ) ≤ span s t i + 2*(n:ℤ) := by
  induction n,tn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h := height_change s k i
    have h' := height_change s k (opp i)
    unfold span at *
    omega

theorem sparse_delay (s : Strategy) (t n : ℕ) (tn : t ≤ n)
    (qpos : 3*(t:ℤ) ≤ high s t)
    (early : ∀ k < t, ¬splitAt s k)
    (prior : ∀ k, t ≤ k → k < n → 3 ≤ (moves s k).card)
    (sparse : (moves s n).card < 3) :
    ∃ i : D, 2*high s t - span s t i + 2 ≤ (n:ℤ) + 4*(t:ℤ) := by
  have e := high_three_window s t n tn prior
  obtain ⟨r,rn,c,short,bill⟩ := sparse_certificate s n (by omega) sparse
  have rt : t ≤ r := by
    by_contra! small
    have pos : 0 < r := by
      by_contra! zero
      have h := height_rate s r c
      have g := height_rate s r (opp c)
      have u : 0 ≤ high s r := sum_nonneg (fun d _ => h_lo s r d)
      unfold span at short
      omega
    have := prior_surplus s r pos (fun k x => early k (by omega)) c
    omega
  have u := high_three_window s t r rt (fun k a b => prior k a (by omega))
  have v := span_two_window s c rt
  exact ⟨c,by omega⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Gain.lean

```lean
import Delay
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r : ℕ} {d i j a b c : D}

theorem speed_bill (ne : i ≠ j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (run : ∀ k, r ≤ k → k < n → active s k j) :
    high s n + r + 2 + n - H s n i ≤ 4 * (n:ℤ) + bonus i := by
  obtain ⟨c,out,out'⟩ : ∃ c : D, c ∉ ({i,j} : Finset D) ∧ opp c ∉ ({i,j} : Finset D) := by
    fin_cases i <;> fin_cases j <;> decide
  have z := paid_need s n {i,j} ∅ out out' (by simp)
    (fun x a => Or.inl (by simpa using pair x a))
  have empty : front s n ∅ = ∅ := by simp [front]
  rw [empty,card_empty,sum_pair ne, mass, sum_pair ne] at z
  have paid_j : H s r j ≤ 2 * paid s n j + 1 - bonus j := by
    rcases kick with e|⟨u,e,h⟩
    · subst r
      exact le_trans (peak_mono _ _ (Nat.zero_le _)) (bonus_upper s (pause s n j) j)
    have pu : u ≤ pause s n j := le_max' _ u (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
    unfold active at h
    rw [e]
    exact le_trans (le_of_not_gt h) (le_trans (peak_mono _ _ pu)
      (bonus_upper s (pause s n j) j))
  have p := need_pair s n ne
  have len := height_run rn run
  have := bill_nonneg s n i
  omega

theorem sparse_corner (ne : i ≠ j) (a : active s n i) (b : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j)
    (h : sides i j c)
    (short : high s r - span s r c < 2*(r:ℤ)) :
    H s r (opp i) + H s r (opp j) + (n:ℤ) - H s n c + 3 ≤
      3*(4*(n:ℤ) - high s n - r) := by
  have ne' : c ≠ i ∧ c ≠ j := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
  have ps := last_charge ne pair rn kick
  have off : ¬active s n c := fun z => (pair _ z).elim ne'.1 ne'.2
  have cap := open_side h a b off
  have bh := speed_bill ne pair rn kick rj
  have upper_j := bonus_upper s r j
  have smj : 2*M s n j - bonus j ≤ H s n j := short_step s n j
  have y : H s n (opp i) ≤ 2*M s n (opp i) + 1 - bonus (opp i) := bonus_upper s n _
  have z : H s n (opp j) ≤ 2*M s n (opp j) + 1 - bonus (opp j) := bonus_upper s n _
  have w : H s n (opp c) ≤ 2*M s n (opp c) + 1 - bonus (opp c) := bonus_upper s n _
  have sign : bonus j = 1 - bonus i ∧ bonus (opp i) = 1 - bonus i ∧
      bonus (opp j) = bonus i ∧ bonus (opp c) = bonus i ∧ bonus i ≤ 1 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
  have ki := height_run rn ri
  have kj := height_run rn rj
  have hn := side_high s n h
  have v : H s r (opp i) ≤ H s n (opp i) := peak_mono _ _ rn
  have v' : H s r (opp j) ≤ H s n (opp j) := peak_mono _ _ rn
  unfold need at ps
  rw [side_mass s n h] at ps
  unfold span at short
  rw [side_high s r h] at short
  omega

theorem sparse_apart (ne : i ≠ j) (act : active s n i)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j)
    (far : j = opp (left i) ∨ j = opp (right i))
    (short : high s r - span s r j < 2*(r:ℤ)) :
    high s r - 3*(r:ℤ) + 3 ≤ 2*(4*(n:ℤ) - high s n - r) := by
  have close : left i ≠ j ∧ right i ≠ j := by
    rcases far with rfl|rfl <;> fin_cases i <;> decide
  have x := different i
  have h := single_capacity act (fun a => (pair _ a).elim x.1 close.1)
      (fun a => (pair _ a).elim x.2.1 close.2)
  have g := last_charge ne pair rn kick
  have pay := speed_bill ne pair rn kick rj
  have len := height_run rn ri
  have enough : 2*(r:ℤ)-2*H s r i ≥ H s r j := by
    have step (b c : D) (hb : j = opp c) (rel : sides i b c) :
        2*(r:ℤ)-2*H s r i ≥ H s r j := by
      have l := bonus_upper s n i
      have y := bonus_upper s r j
      have hn := h_lo s n (opp i)
      have hn' := h_lo s n (opp b)
      have z := bonus_upper s n (opp i)
      have z' := bonus_upper s n (opp b)
      have sum : bonus (opp i) + bonus (opp b) = 1 := by
        rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
      have sign : 0 ≤ bonus j := by unfold bonus; split <;> simp
      have limit : ((front s n {i}).card : ℤ) + M s n i ≤
          M s n b + M s n c + bonus i := by
        rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
      unfold need at g
      rw [side_mass s n rel,←hb] at g
      omega
    rcases far with u|u
    · exact step (right i) (left i) u (Or.inr ⟨rfl,rfl⟩)
    · exact step (left i) (right i) u (Or.inl ⟨rfl,rfl⟩)
  have rate := height_rate s r (opp j)
  have : bonus i ≤ 1 := by unfold bonus; split <;> simp
  unfold span at short
  omega

noncomputable def horizonCost (s : Strategy) (t : ℕ) (c : D) : ℤ :=
  2*high s t - span s t c - 4*(t:ℤ) + 1

def priced (s : Strategy) (t : ℕ) (K : ℤ) :=
  (∀ c, K*2-1 ≤ 2*horizonCost s t c + high s t - 3*(t:ℤ) + 3) ∧
  (∀ i j c, sides i j c →
    K*3-2 ≤ 3*horizonCost s t c + H s t (opp i) + H s t (opp j) + t - H s t c + 3)

theorem cost_window (tn : t ≤ n) (early : ∀ k < t, ¬splitAt s k)
    (prior : ∀ k, t ≤ k → k < n → 3 ≤ (moves s k).card) (rn : r ≤ n)
    (short : high s r - span s r c < 2*(r:ℤ)) :
    t ≤ r ∧ high s t + 3*(r:ℤ) ≤ high s r + 3*(t:ℤ) ∧
      horizonCost s t c + (4*(n:ℤ) - high s n - r) ≤ n := by
  have e := high_three_window s t n tn prior
  have rt : t ≤ r := by
    by_contra! small
    have pos : 0 < r := by
      by_contra! zero
      have h := height_rate s r c
      have g := height_rate s r (opp c)
      have u : 0 ≤ high s r := sum_nonneg (fun d _ => h_lo s r d)
      unfold span at short
      omega
    have := prior_surplus s r pos (fun k x => early k (by omega)) c
    omega
  have u := high_three_window s t r rt (fun k a b => prior k a (by omega))
  have v := span_two_window s c rt
  unfold horizonCost
  exact ⟨rt,u,by omega⟩

theorem height_from (s : Strategy) (c : D) (tn : t ≤ n) :
    H s n c + t ≤ H s t c + n := by
  induction n,tn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have := height_change s k c
    omega

variable {K : ℤ}

theorem paid_sparse (ne : i ≠ j) (a : active s n i) (b : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j) (lo : 3*(n:ℤ) ≤ high s n)
    (tn : t ≤ n) (early : ∀ k < t, ¬splitAt s k)
    (prior : ∀ k, t ≤ k → k < n → 3 ≤ (moves s k).card)
    (price : priced s t K)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j) : K ≤ n := by
  have adjacent (c : D) (h : sides i j c)
      (short : high s r - span s r c < 2*(r:ℤ)) : K ≤ n := by
    have small := sparse_corner ne a b pair rn kick ri rj h short
    obtain ⟨tr,_,cost⟩ := cost_window tn early prior rn short
    have v : H s t (opp i) ≤ H s r (opp i) := peak_mono _ _ tr
    have w : H s t (opp j) ≤ H s r (opp j) := peak_mono _ _ tr
    have u := height_from s c tn
    have fit := price.2 i j c h
    omega
  rcases positions i j ne with oppo|ccw|cw|⟨far,_⟩
  · subst j
    exact (no_opposite_three a b pair lo).elim
  · subst j
    exact adjacent (right i) (Or.inl ⟨rfl,rfl⟩) (close_axis a b pair rn ri rj)
  · subst i
    have sh : sides (left j) j (opp (right j)) := by fin_cases j <;> unfold sides <;> decide
    apply adjacent (opp (right j)) sh
    have short := close_axis b a (fun x h => (pair x h).symm) rn rj ri
    unfold span at short ⊢
    rw [(opp_facts (right j)).2]
    omega
  · have short := far_axis ne a pair rn kick ri far
    have g := sparse_apart ne a pair rn kick ri rj far short
    obtain ⟨_,gain,cost⟩ := cost_window tn early prior rn short
    have fit := price.1 j
    omega

theorem priced_delay (s : Strategy) (t n : ℕ) (tn : t ≤ n)
    (qpos : 3*(t:ℤ) ≤ high s t)
    (early : ∀ k < t, ¬splitAt s k)
    (prior : ∀ k, t ≤ k → k < n → 3 ≤ (moves s k).card) (price : priced s t K)
    (small : (moves s n).card < 3) :
    K ≤ n := by
  have le := high_three_window s t n tn prior
  have lo : 3*(n:ℤ) ≤ high s n := by omega
  classical
  have two : 1 < (moves s n).card := by
    have a := need_three s n lo
    have e := need_bound s n
    obtain ⟨p,m⟩ := card_pos.mp (show 0 < (front s n univ).card by omega)
    obtain ⟨d,_,h⟩ := nonzero p m
    by_contra off
    have one : sole s n d := by
      refine ⟨h,?_⟩
      intro i act
      by_contra ne
      exact off (one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,act⟩,
        d,mem_filter.mpr ⟨mem_univ _,h⟩,ne⟩)
    exact no_sole_three one lo
  have card : (moves s n).card = 2 := by omega
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp card
  have iff (x : D) : active s n x ↔ x = i ∨ x = j := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq]
    simp
  have a := (iff i).mpr (Or.inl rfl)
  have b := (iff j).mpr (Or.inr rfl)
  have pair := fun x => (iff x).mp
  have rev := fun x h => (pair x h).symm
  let P := fun r => r ≤ n ∧ ∀ k, r ≤ k → k < n → active s k i ∧ active s k j
  have ex : ∃ r, P r := ⟨n,le_rfl,fun _ x y => False.elim ((not_lt_of_ge x) y)⟩
  obtain ⟨r,hr,first⟩ : ∃ r, P r ∧ ∀ z < r, ¬P z :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩
  have h₁ := paid_sparse ne a b pair lo tn early prior price hr.1
  have h₂ := paid_sparse ne.symm b a rev lo tn early prior price hr.1
  have ri := fun k u v => (hr.2 k u v).1
  have rj := fun k u v => (hr.2 k u v).2
  cases r with
  | zero => exact h₁ (Or.inl rfl) ri rj
  | succ u =>
    by_cases x : active s u i
    · by_cases y : active s u j
      · exfalso
        refine first u (by omega) ⟨le_trans (Nat.le_succ u) hr.1,?_⟩
        intro k uk kn
        rcases uk.eq_or_lt with e|e
        · subst k
          exact ⟨x,y⟩
        · exact hr.2 k e kn
      · exact h₁ (Or.inr ⟨u,rfl,y⟩) ri rj
    · exact h₂ (Or.inr ⟨u,rfl,x⟩) rj ri

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Costs.lean

```lean
import Gain
import Window
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
variable {s : Strategy} {n t r : ℕ} {d i j a b c : D}

def firstCosts (s : Strategy) (t : ℕ) (a b c : D) :=
  268 ≤ 3*horizonCost s t a + H s t b + H s t (opp c) + t - H s t a ∧
  268 ≤ 3*horizonCost s t a + H s t b + H s t (opp c) + t - H s t (opp a) ∧
  268 ≤ 3*horizonCost s t a + H s t (opp b) + H s t c + t - H s t a ∧
  268 ≤ 3*horizonCost s t a + H s t (opp b) + H s t c + t - H s t (opp a) ∧
  10 ≤ H s t a + H s t b ∧ 10 ≤ H s t a + H s t c ∧
  10 ≤ H s t (opp a) + H s t (opp c) ∧ 10 ≤ H s t (opp a) + H s t (opp b)

def firstPremises (s : Strategy) (t : ℕ) (a b c : D) :=
  38 ≤ (t:ℤ) ∧ 19 ≤ (lastIdle s t a:ℤ) ∧ (lastIdle s t a:ℤ)+8 ≤ t ∧
  82 ≤ horizonCost s t a ∧ 86 ≤ horizonCost s t b ∧ 86 ≤ horizonCost s t c ∧
  18 ≤ surplusH s 17 ∧ 18 ≤ surplusH s (lastIdle s t a) ∧
  18 + (lastIdle s t a:ℤ) ≤ surplusH s (lastIdle s t a) + span s (lastIdle s t a) a ∧
  18 + (lastIdle s t a:ℤ) ≤ surplusH s (lastIdle s t a) + span s (lastIdle s t a) b ∧
  min 18 ((lastIdle s t (opp a):ℤ)+1) ≤ surplusH s (lastIdle s t (opp a))

set_option maxHeartbeats 5000000 in
theorem force_costs (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (initial : firstPremises s t a b c) : firstCosts s t a b c := by
  obtain ⟨t38,u19,ut8,scales,_,_,q17,qu,Wa,Wb,qmin⟩ := initial
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cn : ∀ k < lastIdle s t a, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have ru : 17 ≤ lastIdle s t a := by omega
  have ord := run_order p prior
  have nu := ord.2.le
  have a_ut := idle_run s t a
  have d_nt := idle_run s t (opp a)
  have b_nt := uninterrupted ord.1.le nt
  have d_ut := uninterrupted nu ut
  have b_ut := uninterrupted (ord.1.trans ord.2).le ut
  have A := (three_bills p).1
  have middle := middle_budget p
  have eh := (height_bills p).2
  have off : offsetH t a ≤ 1 := le_trans (offset_cap a t) (by unfold bonus; split <;> decide)
  have E := le_trans eh (add_le_add_right off _)
  have z := corner s (lastIdle s t (opp a)) p.1
  have ca : bonus c ≤ 1 := by unfold bonus; split <;> decide
  have angle := le_trans z (add_le_add_right ca _)
  have ub := through_b p prior
  have cb : bonus b ≤ 1 := by unfold bonus; split <;> decide
  have through := le_trans ub (add_le_add_right cb _)
  have horizon := (split_horizon p prior rfl).2
  have la := idle_loss p.2.1 (by omega)
  have ld := idle_loss p.2.2.2.1 (middle_positive p)
  have lossA : H s t a + 2 ≤ t := by omega
  have lossD : H s t (opp a) + 2 ≤ t := by omega
  have qt : surplusH s (lastIdle s t a) + t ≤ surplusH s t + lastIdle s t a := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at a_ut
    omega
  have z6 := h_lo s (lastIdle s t (opp a)) (opp a)
  have nSum := side_high s (lastIdle s t (opp a)) p.1
  have uSum := side_high s (lastIdle s t a) p.1
  have tSum := side_high s t p.1
  have Nrate0 := height_rate s (lastIdle s t (opp a)) a
  have Nrate2 := height_rate s (lastIdle s t (opp a)) (opp c)
  have Nrate4 := height_rate s (lastIdle s t (opp a)) (opp b)
  have Urate2 := height_rate s (lastIdle s t a) (opp c)
  have Trate2 := height_rate s t (opp c)
  have UTmono4 := height_mono s (opp b) ut
  have UTmono5 := height_mono s c ut
  have UTrate2 := rate_from s (opp c) ut
  simp only [firstCosts,horizonCost,span,surplusH,baseH] at scales qu Wa Wb qmin q17 qt a_ut d_nt A middle E through horizon ⊢
  rcases le_total (lastIdle s t (opp a)) 17 with ne|nl
  · have np : (lastIdle s t (opp a):ℤ) ≤ 17 := by omega
    have qp := q17
    have qn : (lastIdle s t (opp a):ℤ)+1 ≤ high s (lastIdle s t (opp a))-3*(lastIdle s t (opp a):ℤ) := by omega
    have b_pt := uninterrupted (ord.1.le.trans ne) (ru.trans ut)
    have d_pt := uninterrupted ne (ru.trans ut)
    have Prate0 := height_rate s 17 a
    have Prate1 := height_rate s 17 b
    have Prate2 := height_rate s 17 (opp c)
    have Prate4 := height_rate s 17 (opp b)
    have PUmono0 := height_mono s a ru
    have PUmono4 := height_mono s (opp b) ru
    have PUmono5 := height_mono s c ru
    have PUotherA := other_axes s a ru cn
    have NPmono5 := height_mono s c ne
    have pSum := side_high s 17 p.1
    norm_num at b_pt d_pt Prate0 Prate1 Prate2 Prate4 PUotherA qp
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith only [t38, qp, qu, qt, qn, b_nt, d_nt, d_pt, d_ut, a_ut, A, middle, E, angle, horizon, Prate0, Nrate0, Nrate2, PUmono5, PUotherA, NPmono5, UTmono5, z6, tSum, nSum, uSum, pSum]
    · linarith only [t38, scales, qp, qt, qn, b_nt, b_ut, d_nt, d_pt, d_ut, a_ut, middle, E, angle, through, horizon, Nrate0, Nrate2, PUmono0, PUmono5, PUotherA, NPmono5, UTmono4, UTmono5, tSum, nSum, uSum, pSum]
    · linarith only [t38, qp, qu, qt, qn, b_nt, b_pt, b_ut, d_nt, d_pt, d_ut, a_ut, middle, E, angle, Prate0, Prate1, Prate2, Nrate0, Nrate2, PUmono4, PUmono5, NPmono5, UTrate2, UTmono5, tSum, nSum, uSum, pSum]
    · linarith only [t38, scales, qp, qu, qt, qn, b_nt, b_pt, b_ut, d_nt, d_pt, d_ut, a_ut, middle, E, angle, Prate0, Prate1, Prate2, Nrate0, Nrate2, PUmono0, PUmono4, PUmono5, NPmono5, UTrate2, UTmono5, tSum, nSum, uSum, pSum]
    · linarith only [t38, qp, qu, b_pt, b_ut, d_nt, d_pt, d_ut, middle, E, through, Prate2, Prate4, PUmono0, PUmono5, UTmono4, UTmono5, tSum, nSum, uSum, pSum]
    · linarith only [qu, qt, qn, b_nt, a_ut, E, lossD, Trate2, Nrate0, Nrate2, Nrate4, PUmono5, NPmono5, UTmono5, tSum, nSum, uSum, pSum]
    · linarith only [t38, qp, Wa, qt, b_ut, d_nt, d_pt, a_ut, A, middle, E, through, Prate0, PUotherA, UTrate2, z6, tSum, nSum, uSum, pSum]
    · linarith only [t38, np, qp, Wa, b_pt, b_ut, d_nt, d_pt, d_ut, middle, Urate2, Prate0, Prate1, PUotherA, UTmono4, UTmono5, z6, tSum, nSum, uSum, pSum]
  · have qp : 18 ≤ high s (lastIdle s t (opp a))-3*(lastIdle s t (opp a):ℤ) := by omega
    have PUmono0 := height_mono s a nu
    have PUmono4 := height_mono s (opp b) nu
    have PUmono5 := height_mono s c nu
    have PUotherA := other_axes s a nu cn
    have PUrate2 := rate_from s (opp c) nu
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith only [ut8, qp, qu, Wb, qt, b_nt, b_ut, d_nt, a_ut, A, middle, E, through, horizon, Nrate0, PUotherA, UTmono4, UTmono5, tSum, nSum, uSum]
    · linarith only [ut8, scales, qp, qu, qt, b_nt, b_ut, d_nt, d_ut, a_ut, A, middle, angle, through, horizon, Nrate0, Nrate2, PUmono5, UTmono4, UTmono5, tSum, nSum, uSum]
    · linarith only [scales, qp, qu, Wb, qt, b_nt, b_ut, d_nt, d_ut, a_ut, A, middle, E, horizon, Nrate0, Nrate2, PUmono4, PUmono5, UTrate2, UTmono4, tSum, nSum, uSum]
    · linarith only [ut8, scales, qp, qu, qt, b_nt, d_nt, d_ut, a_ut, A, middle, E, angle, Trate2, Nrate0, Nrate2, PUmono5, PUotherA, UTmono5, tSum, nSum, uSum]
    · linarith only [qp, qu, b_nt, b_ut, d_nt, d_ut, A, middle, E, through, Nrate2, Nrate4, PUmono0, PUrate2, PUmono5, UTmono4, UTmono5, tSum, nSum, uSum]
    · linarith only [qp, qu, b_nt, b_ut, d_nt, d_ut, middle, E, angle, Nrate2, PUmono0, PUrate2, PUmono5, UTmono4, UTmono5, tSum, nSum, uSum]
    · linarith only [qp, qu, Wa, qt, b_ut, d_nt, a_ut, A, middle, E, through, lossA, Nrate0, PUotherA, UTrate2, tSum, nSum, uSum]
    · linarith only [Wb, qt, b_ut, a_ut, E, lossA, Trate2, UTmono4, z6, tSum, nSum, uSum]

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Close91.lean

```lean
import Costs
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
variable {s : Strategy} {n t r : ℕ} {d i j a b c : D}
set_option maxHeartbeats 2000000 in

theorem enumerate_axes (h : sides a b c) (g : sides i j d) :
    ((d = a ∨ d = opp a) ∧
      (({opp i,opp j} : Finset D) = {b,opp c} ∨
       ({opp i,opp j} : Finset D) = {opp b,c})) ∨
    ((d = b ∨ d = opp b ∨ d = c ∨ d = opp c) ∧
      (({opp i,opp j} : Finset D) = {a,b} ∨
       ({opp i,opp j} : Finset D) = {a,c} ∨
       ({opp i,opp j} : Finset D) = {opp a,opp c} ∨
       ({opp i,opp j} : Finset D) = {opp a,opp b})) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> fin_cases a <;> decide

theorem pair_height {x y z w : D} (s : Strategy) (t : ℕ)
    (eq : ({x,y} : Finset D) = {z,w}) :
    H s t x + H s t y = H s t z + H s t w := by
  have a : x = z ∨ x = w := by simpa using (show x ∈ ({z,w} : Finset D) by rw [←eq];simp)
  have b : y = z ∨ y = w := by simpa using (show y ∈ ({z,w} : Finset D) by rw [←eq];simp)
  have c : z = x ∨ z = y := by simpa using (show z ∈ ({x,y} : Finset D) by rw [eq];simp)
  have d : w = x ∨ w = y := by simpa using (show w ∈ ({x,y} : Finset D) by rw [eq];simp)
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all
  omega

theorem flip_cost (s : Strategy) (t : ℕ) (d : D) :
    horizonCost s t (opp d) = horizonCost s t d := by
  unfold horizonCost span
  rw [(opp_facts d).2]
  omega

theorem priced91 (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (initial : firstPremises s t a b c) : priced s t 91 := by
  obtain ⟨l₁,l₂,l₃,l₄,w₁,w₂,w₃,w₄⟩ := force_costs p prior initial
  obtain ⟨t38,_,_,lowA,lowB,lowC,_,qU,_⟩ := initial
  have ut := (idle_bounds s t a).1
  have pre := high_three_window s (lastIdle s t a) t ut
    (fun k _ hk => before_split s k (fun u e => prior u (e.trans hk)))
  unfold surplusH at qU
  constructor
  · intro d
    have h : d=a ∨ d=opp a ∨ d=b ∨ d=opp b ∨ d=c ∨ d=opp c := by
      have := p.1
      rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases d <;> decide
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> try rw [flip_cost]
    all_goals omega
  intro i j d shape
  rcases enumerate_axes p.1 shape with ⟨e,k⟩|⟨e,k⟩
  · rcases k with f|f <;> have := pair_height s t f <;>
      rcases e with rfl|rfl <;> try rw [flip_cost]
    all_goals omega
  · have height : 10 ≤ H s t (opp i) + H s t (opp j) := by
      rcases k with f|f|f|f <;> rw [pair_height s t f] <;> assumption
    have hh := height_rate s t d
    rcases e with rfl|rfl|rfl|rfl <;> try rw [flip_cost]
    all_goals omega

theorem delay91 (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (initial : firstPremises s t a b c) (tn : t ≤ n)
    (many : ∀ k, t ≤ k → k < n → 3 ≤ (moves s k).card)
    (sparse : (moves s n).card < 3) : 91 ≤ n := by
  have h := high_three_window s 0 t (Nat.zero_le _)
    (fun k _ hk => before_split s k (fun u e => prior u (e.trans hk)))
  have z : 0 ≤ high s 0 := Finset.sum_nonneg (fun i _ => h_lo s 0 i)
  have := priced_delay s t n tn (by omega) prior many (priced91 p prior initial) sparse
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Overlap39.lean

```lean
import Window
import Delay

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t u v k : ℕ} {a b c d : D}

/-- Number of dates at which a direction did not advance on an interval. -/
noncomputable def lost39 (s : Strategy) (i : D) (n t : ℕ) : ℤ :=
  (t:ℤ) - n + H s n i - H s t i

/-- At a split, the isolated front must cover any deficit left by the
adjacent fronts, whose union projects injectively on the silent axis. -/
theorem isolated39 (p : pattern s t a b c)
    (bad : high s t + span s t c < 4*(t:ℤ)) :
    2*surplusH s t ≤ H s t (opp b) + H s t (opp c) - H s t (opp a) + 3 := by
  obtain ⟨i,j,h⟩ := pat_quiet p
  have all : front s t univ ⊆ front s t {a,b} ∪ front s t {opp a} := by
    intro x m
    obtain ⟨f,d,_,g⟩ := mem_filter.mp m
    have act := active_iff.mpr (show ∃ y ∈ burn s (t+1), past (burn s t) d y from ⟨x,f,g⟩)
    rcases p.2.2.2.2 d act with rfl|rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨f,_,by simp,g⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨f,_,by simp,g⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨f,_,by simp,g⟩)
  have sz := (card_le_card all).trans (card_union_le _ _)
  have strip := tight_strip p.1 i j
  have bound := need_bound s t
  have mass' := total_bound s t
  have rel : sides (opp a) (opp b) (opp c) := by
    have e := p.1
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have cap : ((front s t {opp a}).card : ℤ) + M s t (opp a) ≤
      M s t (opp b) + M s t (opp c) + bonus (opp a) := by
    rcases rel with ⟨u,v⟩|⟨u,v⟩
    · rw [u] at h ⊢
      rw [v] at j ⊢
      exact single_capacity p.2.2.2.1 h j
    · rw [u] at h ⊢
      rw [v] at j ⊢
      have := single_capacity p.2.2.2.1 j h
      omega
  have low (d : D) : 2*M s t d - bonus d ≤ H s t d := short_step _ _ _
  have e := low (opp b)
  have f := low (opp c)
  have g := bonus_upper s t (opp a)
  have z := sign_pattern p.1
  unfold need at bound
  unfold surplusH
  omega

/-- A short silent axis implies a long uninterrupted run on the isolated front. -/
theorem isolated_run39 (p : pattern s t a b c)
    (bad : high s t + span s t c < 4*(t:ℤ)) :
    (lastIdle s t (opp a):ℤ) + 2*surplusH s t + 2 ≤ t := by
  have e := (three_bills p).1
  have g := idle_run s t (opp a)
  have h := side_high s t p.1
  unfold span at bad
  unfold surplusH
  omega

theorem opposite_idle39 (p : pattern s t a b c)
    (bad : high s t + span s t c < 4*(t:ℤ))
    (en : n = lastIdle s t (opp a)) :
    lost39 s (opp b) n t + 3*surplusH s t ≤ (t:ℤ)+3 := by
  subst n
  have x := idle_run s t (opp a)
  have y := isolated39 p bad
  have z := corner s (lastIdle s t (opp a)) p.1
  have a' := height_mono s c (idle_bounds s t (opp a)).1
  have e := sign_pattern p.1
  unfold baseH at x
  unfold lost39 surplusH span at *
  omega

theorem no_late_double39 (p : pattern s t a b c)
    (early : ∀ i < lastIdle s t (opp a), ¬splitAt s i)
    (x : lastIdle s t (opp a) ≤ lastIdle s t a)
    (y : lastIdle s t (opp a) ≤ lastIdle s t b) : False := by
  let d := lastIdle s t (opp a)
  have le : d ≤ t := (idle_bounds s t (opp a)).1
  have e := (four_before s c (t:=d) early).2 (middle_positive p)
  rw [side_high s d p.1] at e
  have q := (combined_bills p).1
  have h := height_mono s c le
  have l : H s d a ≤ baseH s t a := height_mono _ _ x
  have r : H s d b ≤ baseH s t b := height_mono _ _ y
  have z := corner s d p.1
  have f : H s t (opp a) + d = H s d (opp a) + t := idle_run _ _ _
  linarith only [e,q,h,l,r,z,f]

theorem no_early_double39 (p : pattern s t a b c)
    (early : ∀ i < lastIdle s t (opp a), ¬splitAt s i)
    (x : lastIdle s t a ≤ lastIdle s t (opp a))
    (y : lastIdle s t b ≤ lastIdle s t (opp a)) : False := by
  let d := lastIdle s t (opp a)
  have le : d ≤ t := (idle_bounds s t (opp a)).1
  have e := (four_before s c (t:=d) early).1
  rw [side_high s d p.1] at e
  have q := (three_bills p).1
  have h := height_mono s (opp b) le
  have l := uninterrupted x le
  have r := uninterrupted y le
  change H s t a + H s t b + H s t (opp b) + H s d (opp a) + 1 ≤ 2*(t:ℤ) at q
  linarith only [e,q,h,l,r]

theorem bad_axis39 (p : pattern s t a b c)
    (bad : high s t + span s t c < 4*(t:ℤ))
    (x : lastIdle s t a ≤ lastIdle s t (opp a))
    (y : lastIdle s t (opp a) ≤ lastIdle s t b)
    (en : n = lastIdle s t (opp a)) :
    span s n a + surplusH s t ≤ (n:ℤ)+2 := by
  subst n
  have nt := (idle_bounds s t (opp a)).1
  have z := (three_bills p).2.2
  have a' := uninterrupted x nt
  have b' := idle_run s t b
  have d' := idle_run s t (opp a)
  have g := isolated39 p bad
  have off : -1 ≤ (2*bonus a-1)*((t:ℤ)%2) := by
    rcases (sign_pattern p.1).2.2.2.2.2 with h|h <;> rw [h] <;> omega
  unfold baseH at d' z b'
  unfold span
  omega

theorem bad_cross39 (p : pattern s t a b c)
    (x : lastIdle s t b ≤ lastIdle s t (opp a))
    (y : lastIdle s t (opp a) ≤ lastIdle s t a)
    (en : n = lastIdle s t (opp a)) :
    2*span s n b + t + surplusH s n ≤
      3*(n:ℤ) + 1 + surplusH s t + 2*lost39 s (opp b) n t := by
  subst n
  let n := lastIdle s t (opp a)
  have nt : n ≤ t := (idle_bounds s t (opp a)).1
  have B := uninterrupted x nt
  have D : H s t (opp a) + n = H s n (opp a) + t := idle_run _ _ _
  have D' : baseH s t (opp a) = H s n (opp a) := rfl
  have A : H s n a ≤ baseH s t a := height_mono s a y
  have C := height_mono s c nt
  have X := height_mono s (opp c) nt
  have e := (height_bills p).2
  have first := side_high s n p.1
  have last := side_high s t p.1
  have h := corner s n p.1
  have off := offset_cap a t
  have sign := (sign_pattern p.1).2.1
  unfold span surplusH lost39
  linarith only [B,D,D',A,C,X,e,first,last,h,off,sign]

theorem too_narrow39 (p : pattern s t a b c)
    (bad : high s t + span s t c < 4*(t:ℤ))
    (time : t ≤ 90) (q : 26 ≤ surplusH s t)
    (opening : ∀ r < 38, ¬splitAt s r)
    (many : ∀ r < t, 3 ≤ (moves s r).card)
    (coupled : ∀ r : ℕ, 4 ≤ r → r < 38 → ∀ i,
      (r:ℤ) + min 18 ((r:ℤ)+1) ≤ surplusH s r + span s r i) : False := by
  let n := lastIdle s t (opp a)
  have nt : n ≤ t := (idle_bounds s t (opp a)).1
  have delay : (n:ℤ) + 2*surplusH s t + 2 ≤ t := isolated_run39 p bad
  have ne : n < 38 := by omega
  have early : ∀ i < n, ¬splitAt s i := fun i h => opening i (by omega)
  have high0 : 0 ≤ high s 0 := sum_nonneg (fun i _ => h_lo s 0 i)
  have range : 0 ≤ surplusH s n ∧ surplusH s n ≤ surplusH s t := by
    have x := high_three_window s 0 n (Nat.zero_le _) (fun i _ h => many i (by omega))
    have y := high_three_window s n t nt (fun i _ h => many i h)
    unfold surplusH
    omega
  have zero (i : D) : 0 ≤ span s n i := add_nonneg (h_lo s n i) (h_lo s n (opp i))
  rcases le_total (lastIdle s t a) n with x|x
  · have y : n ≤ lastIdle s t b := le_of_not_ge (no_early_double39 p early x)
    have cut := bad_axis39 p bad x y (show n = _ from rfl)
    have w := zero a
    by_cases large : 4 ≤ n
    · have := coupled n large ne a
      omega
    omega
  have y : lastIdle s t b ≤ n := le_of_not_ge (no_late_double39 p early x)
  have loss := opposite_idle39 p bad (show n = _ from rfl)
  have bill := bad_cross39 p y x (show n = _ from rfl)
  have w := zero b
  by_cases large : 4 ≤ n
  · have := coupled n large ne b
    omega
  omega

/-- A split which lowers a width reserve must omit that very axis. -/
theorem step39 (ready : 4*(t:ℤ) ≤ high s t + span s t d + 1)
    (many : 3 ≤ (moves s t).card)
    (large : ∀ a b c, pattern s t a b c → 4*(t:ℤ) ≤ high s t + span s t c) :
    4*((t+1:ℕ):ℤ) ≤ high s (t+1) + span s (t+1) d + 1 := by
  have mh := high_step s t
  have v : span s t d ≤ span s (t+1) d := span_mono s d (Nat.le_succ t)
  by_cases eq : (moves s t).card = 3
  · have x : H s t d ≤ H s (t+1) d := height_mono _ _ (Nat.le_succ _)
    have y : H s t (opp d) ≤ H s (t+1) (opp d) := height_mono _ _ (Nat.le_succ _)
    by_cases act : active s t d ∨ active s t (opp d)
    · unfold active at act
      unfold span at *
      omega
    have sp : splitAt s t := of_not_not (fun neg => act (axis_present eq neg d))
    obtain ⟨a,b,c,p⟩ := orient sp
    have w := large a b c p
    have alt : d = c ∨ d = opp c := by
      have all : d=a ∨ d=opp a ∨ d=b ∨ d=opp b ∨ d=c ∨ d=opp c := by
        have e := p.1
        rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases d <;> decide
      rcases all with rfl|rfl|rfl|rfl|g
      · exact False.elim (act (Or.inl p.2.1))
      · exact False.elim (act (Or.inl p.2.2.2.1))
      · exact False.elim (act (Or.inl p.2.2.1))
      · rw [(opp_facts b).2] at act
        exact False.elim (act (Or.inr p.2.2.1))
      exact g
    have same : span s t d = span s t c := by
      rcases alt with rfl|rfl
      · rfl
      unfold span
      rw [(opp_facts c).2,add_comm]
    omega
  omega

theorem transfer91 (ht : t ≤ n) (late : n ≤ 91) (q : 26 ≤ surplusH s t)
    (fund : 4*(t:ℤ) ≤ high s t + span s t d + 1)
    (opening : ∀ r < 38, ¬splitAt s r)
    (many : ∀ r < n, 3 ≤ (moves s r).card)
    (coupled : ∀ r : ℕ, 4 ≤ r → r < 38 → ∀ i,
      (r:ℤ) + min 18 ((r:ℤ)+1) ≤ surplusH s r + span s r i) :
    4*(n:ℤ) ≤ high s n + span s n d + 1 := by
  induction n,ht using Nat.le_induction with
  | base => exact fund
  | succ j tj ih =>
    have prev : ∀ r < j, 3 ≤ (moves s r).card := fun r h => many r (by omega)
    refine step39 (ih (by omega) prev) (many j (by omega)) ?_
    intro a b c p
    have h := high_three_window s t j tj (fun i _ x => prev i x)
    have big : 26 ≤ surplusH s j := by unfold surplusH at *; omega
    exact le_of_not_gt (fun bad => too_narrow39 p bad (by omega) big opening prev coupled)

#print axioms too_narrow39
#print axioms transfer91
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Strong39.lean

```lean
import Overlap39
import Close91

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {m n t u v j k : ℕ}

theorem delayed_bank {q : ℕ} (pos : 0 < q) (ut : u ≤ t)
    (start : 2*(t:ℤ)+2*(q:ℤ)-1 ≤ high s t)
    (fund : ∀ i, 4*(u:ℤ) ≤ high s u + span s u i + 1)
    (a : t ≤ j) (b : j ≤ u+2*q+1) :
    2*(j:ℤ)+2*(q:ℤ)-1 ≤ high s j ∧
      (burn s t).card + (j-t)*q ≤ (burn s j).card := by
  induction j,a using Nat.le_induction with
  | base => exact ⟨start,by simp⟩
  | succ l tl ih =>
    obtain ⟨lo,sz⟩ := ih (by omega)
    have two : 2 ≤ (moves s l).card := by
      have total := total_bound s l
      have f := need_bound s l
      unfold need at f
      obtain ⟨p,g⟩ := card_pos.mp (show 0 < (front s l univ).card by omega)
      obtain ⟨i,_,act⟩ := nonzero p g
      by_contra! tiny
      have one : sole s l i := by
        refine ⟨act,?_⟩
        intro i' h
        by_contra ne
        have more : 1 < (moves s l).card := one_lt_card.mpr
          ⟨i',mem_filter.mpr ⟨mem_univ _,h⟩,i,mem_filter.mpr ⟨mem_univ _,act⟩,ne⟩
        omega
      have := restart_delay (q:=q) one (ut.trans tl) lo (fund i)
      omega
    have z := (advance_quota (s:=s) (n:=l) (q:=q) (by omega) pos).1
    have := high_step s l
    rw [show l+1-t=l-t+1 by omega,add_mul,one_mul]
    exact ⟨by omega,by omega⟩

def Stage39 (s : Strategy) : Prop :=
  (∀ t : ℕ, t ≤ 99 → (∀ k < t, ¬splitAt s k) →
    (4 ≤ t → min 18 ((t:ℤ)+1) ≤ high s t - 3*t) ∧
    (∀ a b c, pattern s t a b c → firstPremises s t a b c ∧ 26 ≤ surplusH s t)) ∧
  (∀ r : ℕ, 4 ≤ r → r < 38 → (∀ i < r, ¬splitAt s i) → ∀ i,
    (r:ℤ) + min 18 ((r:ℤ)+1) ≤ surplusH s r + span s r i)

theorem price_run91 {a b c : D} (p : pattern s t a b c)
    (prior : ∀ i < t, ¬splitAt s i) (initial : firstPremises s t a b c) :
    ∀ j < 91, 3 ≤ (moves s j).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro small
    rcases lt_or_ge j t with jt|tj
    · exact before_split s j (fun k x => prior k (by omega))
    by_contra! few
    have := delay91 p prior initial tj (fun r _ h => ih r h (by omega)) few
    omega

theorem reach91 (op : Stage39 s) :
    ∃ k : ℕ, 91 ≤ k ∧ k ≤ 99 ∧ 2*(k:ℤ) + 117 ≤ high s k ∧
      (∀ i, 4*(91:ℤ) ≤ high s 91 + span s 91 i + 1) ∧
      (∀ j : ℕ, j ≤ k → 4 ≤ j → min 18 ((j:ℤ)+1) ≤ high s j - 3*j) := by
  classical
  by_cases ex : ∃ t, t < 99 ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨small,sp⟩ : t < 99 ∧ splitAt s t := Nat.find_spec ex
    have early : ∀ i < t, ¬splitAt s i :=
      fun i h e => Nat.find_min ex h ⟨by omega,e⟩
    obtain ⟨a,b,c,p⟩ := orient sp
    obtain ⟨initial,q⟩ := (op.1 t small.le early).2 a b c p
    have large := initial.1
    have pre : ∀ r < 38, ¬splitAt s r := fun r e => early r (by omega)
    have turn := price_run91 p early initial
    let k := max 91 t
    have many : ∀ j < k, 3 ≤ (moves s j).card := by
      rcases le_total t 91 with l|l
      · rw [show k = 91 from max_eq_left l]
        exact turn
      rw [show k = t from max_eq_right l]
      exact fun j h => before_split s j (fun i e => early i (by omega))
    have height (j : ℕ) (x : t ≤ j) (y : j ≤ k) : 3*(j:ℤ)+26 ≤ high s j := by
      have := high_three_window s t j x (fun r _ h => many r (by omega))
      unfold surplusH at q
      omega
    have kk : t ≤ k := le_max_right _ _
    have kl : 91 ≤ k := le_max_left _ _
    refine ⟨k,kl,max_le (by decide) small.le,by have := height k kk le_rfl; omega,?_,?_⟩
    · intro i
      rcases le_total 91 t with h|h
      · have := reserve_five s i (show 4 ≤ 91 by decide) (fun j e => early j (by omega))
        omega
      have f := reserve_five s i (show 4 ≤ t by omega) early
      exact transfer91 (s:=s) (n:=91) (t:=t) (d:=i) h le_rfl q (by omega) pre turn
        (fun r hr lo => op.2 r hr lo (fun j e => pre j (by omega)))
    · intro j hj hj'
      rcases le_total j t with jt|tj
      · exact (op.1 j (by omega) (fun i h => early i (by omega))).1 hj'
      have := height j tj hj
      omega
  have early : ∀ i < 99, ¬splitAt s i := fun i e g => ex ⟨i,e,g⟩
  refine ⟨99,by decide,le_rfl,?_,?_,?_⟩
  · have := (op.1 99 le_rfl early).1 (by decide)
    omega
  · intro i
    have := reserve_five s i (show 4 ≤ 91 by decide) (fun j e => early j (by omega))
    omega
  · exact fun j l => (op.1 j l (fun i h => early i (by omega))).1

theorem bridge91 (op : Stage39 s) :
    315 ≤ high s 99 ∧
    (∀ i, 364 ≤ high s 91 + span s 91 i + 1) ∧
    (∀ j : ℕ, j ≤ 99 → 4 ≤ j → min 18 ((j:ℤ)+1) ≤ high s j - 3*j) := by
  obtain ⟨k,kl,kh,high',fund,pg⟩ := reach91 op
  have beyond (j : ℕ) (a : k ≤ j) (b : j ≤ 99) : 2*(j:ℤ)+117 ≤ high s j := by
    have := (delayed_bank (q:=59) (by decide) (show 91 ≤ k by omega)
      (by omega) fund a (by omega)).1
    omega
  refine ⟨by have := beyond 99 kh le_rfl; omega,fund,?_⟩
  intro j hj lo
  rcases le_total j k with l|l
  · exact pg j l lo
  have := beyond j l hj
  omega

#print axioms bridge91
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Sole39.lean

```lean
import Strong39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n m r t u v : ℕ} {d : D}

/-- A date with a triple-direction bound already large enough for the next restart. -/
theorem funded117 (op : Stage39 s) :
    ∃ k : ℕ, 91 ≤ k ∧ k ≤ 99 ∧ 2*(k:ℤ)+117 ≤ high s k ∧
      ∀ i, 4*(k:ℤ) ≤ high s k + span s k i + 1 := by
  classical
  by_cases ex : ∃ t, t < 99 ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨small,sp⟩ : t < 99 ∧ splitAt s t := Nat.find_spec ex
    have early : ∀ i < t, ¬splitAt s i :=
      fun i h e => Nat.find_min ex h ⟨by omega,e⟩
    obtain ⟨a,b,c,p⟩ := orient sp
    obtain ⟨initial,q⟩ := (op.1 t small.le early).2 a b c p
    rcases le_total t 91 with low|high'
    · have h := high_three_window s t 91 low (fun j _ hj => price_run91 p early initial j hj)
      unfold surplusH at q
      exact ⟨91,le_rfl,by decide,by omega,(bridge91 op).2.1⟩
    · unfold surplusH at q
      refine ⟨t,high',small.le,by omega,fun i => ?_⟩
      have := reserve_five s i (show 4 ≤ t by omega) early
      omega
  have early : ∀ i < 99, ¬splitAt s i := fun i e g => ex ⟨i,e,g⟩
  refine ⟨99,by decide,le_rfl,(bridge91 op).1,fun i => ?_⟩
  have := reserve_five s i (show 4 ≤ 99 by decide) early
  omega

theorem latest_miss39 (km : k ≤ m) (one : sole s m d)
    (fund : 4*(k:ℤ) ≤ high s k + span s k d + 1) :
    ∃ u, k < u ∧ u ≤ m ∧ (∃ r, u=r+1 ∧ ¬active s r d) ∧
      ∀ j, u ≤ j → j < m → active s j d := by
  classical
  have ex : ∃ v, k ≤ v ∧ v < m ∧ ¬active s v d := by
    by_contra! all
    have h := height_run km all
    have l := lag one
    have g := axis_upper s d km
    unfold span at fund
    omega
  let F := (range m).filter fun j => k ≤ j ∧ ¬active s j d
  have nonempty : F.Nonempty := by
    obtain ⟨v,l,h,g⟩ := ex
    exact ⟨v,mem_filter.mpr ⟨mem_range.mpr h,l,g⟩⟩
  let r := F.max' nonempty
  obtain ⟨h,kr,off⟩ := mem_filter.mp (show r ∈ F from max'_mem _ _)
  have h' := mem_range.mp h
  refine ⟨r+1,by omega,h',⟨r,rfl,off⟩,?_⟩
  intro j uj jm
  by_contra bad
  have g : j ≤ r := le_max' F j (mem_filter.mpr
    ⟨mem_range.mpr jm,by omega,bad⟩)
  omega

/-- On a sparse turn the continuous run from u+1 must already be long
enough to contribute to the bill, even when the other survivor is newer. -/
theorem run_price39 (uv : u ≤ v) (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ j, u ≤ j → j < v → active s j d) (act : active s v d)
    (small : (moves s v).card < 3) :
    high s v + u + 1 ≤ 4*(v:ℤ) := by
  have pair : ∃ i, i ≠ d ∧ ∀ j, active s v j → j=i ∨ j=d := by
    by_cases two : (moves s v).card = 2
    · obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp two
      have iff (x : D) : active s v x ↔ x = i ∨ x = j := by
        have h : x ∈ moves s v ↔ active s v x := by simp [moves]
        rw [←h,eq]
        simp
      rcases (iff d).mp act with rfl|rfl
      · exact ⟨j,ne.symm,fun x h => ((iff x).mp h).symm⟩
      · exact ⟨i,ne,fun x h => (iff x).mp h⟩
    refine ⟨opp d,(opp_facts d).1,?_⟩
    intro j h
    right
    by_contra ne
    have larger : 1 < (moves s v).card := one_lt_card.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,d,mem_filter.mpr ⟨mem_univ _,act⟩,ne⟩
    omega
  obtain ⟨i,ne,p⟩ := pair
  exact latest_missed_bill ne p uv (Or.inr kick) run

theorem run_end39 (um : u ≤ m) (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ j, u ≤ j → j < m → active s j d) (one : sole s m d) :
    high s m + u + 1 ≤ 3*(m:ℤ) := by
  obtain ⟨r,e,h⟩ := kick
  have grow := height_run um run
  have miss := missing_charge (by omega : r ≤ m) h one
  have lag : M s u d = M s r d := e ▸ stationary h
  have low := need_pair s m (opp_facts d).1
  have x := bonus_upper s m (opp d)
  have y := bonus_upper s u d
  omega

theorem first_single39 (op : Stage39 s) (stop : Contained (play s m)) :
    ∃ n, 99 ≤ n ∧ (∀ k, 99 ≤ k → k < n → 2 ≤ (moves s k).card) ∧
      ∃ d, sole s n d := by
  classical
  have ex : ∃ n, 99 ≤ n ∧ (moves s n).card < 2 := by
    have e : moves s (m+99) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i mi
      exact quiet stop (by omega) i (mem_filter.mp mi).2
    exact ⟨m+99,by omega,by rw [e]; decide⟩
  let n := Nat.find ex
  obtain ⟨tn,small⟩ : 99 ≤ n ∧ (moves s n).card < 2 := Nat.find_spec ex
  have many : ∀ k, 99 ≤ k → k < n → 2 ≤ (moves s k).card :=
    fun i hi h' => le_of_not_gt fun e => Nat.find_min ex h' ⟨hi,e⟩
  have g := over_span (s:=s) tn 2 many
  have h := (bridge91 op).1
  have bound := total_bound s n
  have a := need_bound s n
  unfold need at a
  have pos : 0 < (front s n univ).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨d,_,hd⟩ := nonzero p hp
  refine ⟨n,tn,many,d,hd,?_⟩
  intro i act
  by_contra ne
  have two : 1 < (moves s n).card := one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,act⟩,d,mem_filter.mpr ⟨mem_univ _,hd⟩,ne⟩
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Near39.lean

```lean
import Sole39
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n m r t u v : ℕ} {d i j b c : D}

theorem extract39 (op : Stage39 s) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card) (one : sole s m d) :
    ∃ u v j, 91 < u ∧ u ≤ v ∧ v ≤ m ∧ (∃ r, u=r+1 ∧ ¬active s r d) ∧
      (∀ r, u ≤ r → r < m → active s r d) ∧ j ≠ d ∧ active s v j ∧ active s v d ∧
      (∀ i, active s v i → i=j ∨ i=d) ∧ 117 + 3*(v:ℤ) ≤ high s v + u ∧
      (∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card) ∧
      (∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card) := by
  classical
  obtain ⟨k,kl,kh,h,f⟩ := funded117 op
  obtain ⟨u,ku,um,kick,run⟩ := latest_miss39 (kh.trans late) one (f d)
  have priced : 2*(u:ℤ)+117 ≤ high s u := by
    rcases le_total u 99 with low|high'
    · have a := delayed_bank (s:=s) (q:=59) (t:=k) (by decide) le_rfl
        (by omega) f ku.le (by omega)
      omega
    have x := (bridge91 op).1
    have y := over_span (s:=s) high' 2 (fun j l hj => many j l (by omega))
    omega
  have ex : ∃ v, u ≤ v ∧ (moves s v).card < 3 := by
    refine ⟨m,um,?_⟩
    have sub : moves s m ⊆ {d} := by
      intro i h
      exact mem_singleton.mpr (one.2 i (mem_filter.mp h).2)
    have e := card_le_card sub
    rw [card_singleton] at e
    omega
  let v := Nat.find ex
  obtain ⟨uv,sp⟩ : u ≤ v ∧ (moves s v).card < 3 := Nat.find_spec ex
  have vm : v ≤ m := by
    by_contra! lt
    have too : (moves s m).card < 3 := by
      have sub : moves s m ⊆ {d} := fun i h => mem_singleton.mpr (one.2 i (mem_filter.mp h).2)
      have e := card_le_card sub
      rw [card_singleton] at e
      omega
    exact Nat.find_min ex lt ⟨um,too⟩
  have active' : active s v d := vm.eq_or_lt.elim (fun e => e ▸ one.1) (run v uv)
  have grows := high_three_window s u v uv
    (fun j uj jv => le_of_not_gt fun e => Nat.find_min ex jv ⟨uj,e⟩)
  have bill := run_price39 uv kick (fun j l hj => run j l (by omega)) active' sp
  have vl : 118 ≤ v := by omega

  have lt : v < m := by
    by_contra! ve
    have len := run_end39 um kick run one
    rw [show v=m by omega] at grows
    omega
  have card : (moves s v).card = 2 := by have := many v (by omega) lt; omega
  have dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card :=
    fun r a b => le_of_not_gt fun z => Nat.find_min ex b ⟨a,z⟩
  have prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card := by
    intro r l h
    by_cases yes : 99 ≤ r
    · exact many r yes (by omega)
    have q := (bridge91 op).2.2 r (by omega) (by omega)
    have b := need_three s r (by omega)
    have f := need_bound s r
    obtain ⟨p,g⟩ := card_pos.mp (show 0 < (front s r univ).card by omega)
    obtain ⟨i,_,a⟩ := nonzero p g
    by_contra! tiny
    have oo : sole s r i := by
      refine ⟨a,?_⟩
      intro i' h'
      by_contra ne
      have more : 1 < (moves s r).card := one_lt_card.mpr
        ⟨i',mem_filter.mpr ⟨mem_univ _,h'⟩,i,mem_filter.mpr ⟨mem_univ _,a⟩,ne⟩
      omega
    exact no_sole_three oo (by omega)
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp card
  have iff (x : D) : active s v x ↔ x = i ∨ x = j := by
    have h : x ∈ moves s v ↔ active s v x := by simp [moves]
    rw [←h,eq]
    simp
  rcases (iff d).mp active' with rfl|rfl
  · exact ⟨u,v,j,by omega,uv,vm,kick,run,ne.symm,(iff _).mpr (Or.inr rfl),active',
      fun x h => ((iff x).mp h).symm,by omega,dense,prior⟩
  · exact ⟨u,v,i,by omega,uv,vm,kick,run,ne,(iff _).mpr (Or.inl rfl),active',
      fun x h => (iff x).mp h,by omega,dense,prior⟩

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Far39.lean

```lean
import Sole39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n m t r u v : ℕ} {a b c d i j : D}

/-- Charge the later restart at u, preserving the angular obstruction back to
the beginning r of the *other* run. Extends far_axis in Delay. -/
theorem far_axis_old39 (ne : i ≠ j) (act : active s n i) (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (ru : r ≤ u) (un : u ≤ n) (kick : ∃ k, u=k+1 ∧ ¬active s k j)
    (run : ∀ k, r ≤ k → k < n → active s k i)
    (far : j = opp (left i) ∨ j = opp (right i)) :
    high s r - span s r j < 2*(r:ℤ) := by
  have close : left i ≠ j ∧ right i ≠ j := by
    rcases far with rfl|rfl <;> fin_cases i <;> decide
  have x := different i
  have h := single_capacity act (fun a => (pair _ a).elim x.1 close.1)
      (fun a => (pair _ a).elim x.2.1 close.2)
  have g := last_charge ne pair un (Or.inr kick)
  have bill : M s r j ≤ M s u j := peak_mono _ _ ru

  have impossible (b c : D) (hb : j = opp c) (rel : sides i b c)
      (edge : ∀ v, height b v = height i v + 2*value j v) : high s r - span s r j < 2*(r:ℤ) := by
    have limit : ((front s n {i}).card : ℤ) + M s n i ≤
        M s n b + M s n c + bonus i := by
      rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have ang : H s r b ≤ H s r i + 2*M s r j :=
      drift (le_refl _) (fun k u v => by omega) edge
    have len := height_run rn run
    have u := bonus_upper s n i
    have v : H s r (opp i) ≤ 2*M s n (opp i) + 1 - bonus (opp i) :=
      le_trans (peak_mono _ _ rn) (bonus_upper s n (opp i))
    have w : H s r (opp b) ≤ 2*M s n (opp b) + 1 - bonus (opp b) :=
      le_trans (peak_mono _ _ rn) (bonus_upper s n (opp b))
    have sign : bonus (opp i) + bonus (opp b) = 1 := by
      rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
    unfold need at g
    unfold span
    rw [hb,side_mass s n rel] at g
    rw [hb] at ang bill
    rw [hb,(opp_facts c).2,side_high s r rel]
    omega
  rcases far with u|u
  · exact impossible (right i) (left i) u (Or.inr ⟨rfl,rfl⟩) (by
      intro v
      rw [u,flip,(adjacent_rel i v).2]
      omega)
  · exact impossible (left i) (right i) u (Or.inl ⟨rfl,rfl⟩) (by
      intro v
      rw [u,flip,(adjacent_rel i v).1]
      omega)

theorem both_runs39 (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < m → active s r d) (ne : j ≠ d)
    (pair : ∀ i, active s v i → i=j ∨ i=d) :
    high s v + u + lastIdle s v j + 1 ≤ 4*(v:ℤ) := by
  obtain ⟨c,out,out'⟩ : ∃ c : D, c ∉ ({j,d} : Finset D) ∧ opp c ∉ ({j,d} : Finset D) := by
    fin_cases j <;> fin_cases d <;> decide
  have z := paid_need s v {j,d} ∅ out out' (by simp)
    (fun x a => Or.inl (by simpa using pair x a))
  have empty : front s v ∅ = ∅ := by simp [front]
  rw [empty,card_empty,sum_pair ne, mass, sum_pair ne] at z
  have paid_d : H s u d ≤ 2*paid s v d + 1 - bonus d := by
    obtain ⟨r,e,g⟩ := kick
    have h : r ≤ pause s v d := le_max' _ r (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩))
    unfold active at g
    rw [e]
    exact le_trans (le_of_not_gt g) (le_trans (peak_mono _ _ h)
      (bonus_upper s (pause s v d) d))
  have p := need_pair s v ne
  have len := height_run (s:=s) (d:=d) uv (fun k l hi => run k l (hi.trans_le vm))
  have len' := idle_run s v j
  have price := lower_bill s v j
  omega

theorem price_any39 (p : pattern s t a b c) (h : firstPremises s t a b c) (d : D) :
    82 ≤ horizonCost s t d := by
  have eq : d=a ∨ d=opp a ∨ d=b ∨ d=opp b ∨ d=c ∨ d=opp c := by
    have e := p.1
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases d <;> decide
  unfold firstPremises at h
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl <;> try rw [flip_cost]
  all_goals omega

#print axioms both_runs39
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## FarPlus39.lean

```lean
import Far39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r n m t u v : ℕ} {a b c d i j : D}

theorem last_idle_step39 (s : Strategy) (n : ℕ) (i : D)
    (pos : 0 < lastIdle s n i) :
    ∃ k, lastIdle s n i = k + 1 ∧ ¬active s k i := by
  classical
  unfold lastIdle at pos ⊢
  split
  next h => rw [if_pos h] at pos; omega
  next h =>
    push Not at h
    obtain ⟨k,e,g⟩ := h
    refine ⟨pause s n i,rfl,?_⟩
    rcases pause_cases s n i with h|h
    · have w : k ≤ pause s n i :=
        le_max' _ k (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr e,g⟩))
      rw [show pause s n i = k by omega]
      exact g
    exact h.2

/-- A two-direction turn has an actual companion for every active direction. -/
theorem companion39 (lo : 3*(n:ℤ) ≤ high s n)
    (small : (moves s n).card < 3) (act : active s n j) :
    ∃ i, i ≠ j ∧ active s n i ∧ ∀ x, active s n x → x=i ∨ x=j := by
  have other : ∃ i, i ≠ j ∧ active s n i := by
    by_contra! none
    exact no_sole_three ⟨act,fun i e => of_not_not (fun ne => none i ne e)⟩ lo
  obtain ⟨i,ne,g⟩ := other
  refine ⟨i,ne,g,?_⟩
  have sub : ({i,j} : Finset D) ⊆ moves s n := by
    intro k h
    rcases mem_insert.mp h with rfl|z
    · exact mem_filter.mpr ⟨mem_univ _,g⟩
    rw [mem_singleton.mp z]
    exact mem_filter.mpr ⟨mem_univ _,act⟩
  have eq := eq_of_subset_of_card_le sub (by simp [ne]; omega)
  intro x h
  have m : x ∈ moves s n := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [←eq] at m
  simpa using m

theorem many91 (op : Stage39 s) : ∀ j < 91, 3 ≤ (moves s j).card := by
  classical
  by_cases ex : ∃ t, t < 91 ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨small,sp⟩ : t < 91 ∧ splitAt s t := Nat.find_spec ex
    have early : ∀ i < t, ¬splitAt s i :=
      fun i h e => Nat.find_min ex h ⟨by omega,e⟩
    obtain ⟨a,b,c,p⟩ := orient sp
    exact price_run91 p early ((op.1 t (by omega) early).2 a b c p).1
  exact fun j g => before_split s j (fun i l h => ex ⟨i,l.trans g,h⟩)

theorem first_sparse39 (op : Stage39 s) (lt : 91 ≤ u) (low : high s u < 3*(u:ℤ)) :
    ∃ n, 91 ≤ n ∧ n ≤ u ∧ (∀ r < n, 3 ≤ (moves s r).card) ∧
      (moves s n).card < 3 := by
  classical
  have ex : ∃ n, n < u ∧ (moves s n).card < 3 := by
    by_contra! all
    have := high_three_window s 0 u (Nat.zero_le _) (fun i _ h => all i h)
    have high0 : 0 ≤ high s 0 := sum_nonneg (fun i _ => h_lo s 0 i)
    omega
  obtain ⟨nu,small⟩ := Nat.find_spec ex
  have late : 91 ≤ Nat.find ex := by
    rcases lt.eq_or_lt with e|e
    · exact False.elim (not_le_of_gt small (many91 op _ (by omega)))
    exact le_of_not_gt (fun h => not_le_of_gt small (many91 op _ h))
  refine ⟨_,late,nu.le,?_,small⟩
  intro i h
  exact le_of_not_gt (fun m => Nat.find_min ex h ⟨by omega,m⟩)

#print axioms first_sparse39
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Large39.lean

```lean
import FarPlus39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

variable {s : Strategy} {n t r u v p m : ℕ} {i j d : D}

def separated39 (i j : D) : Prop :=
  j = opp i ∨ j = opp (left i) ∨ j = opp (right i)

theorem back_sum39 (s : Strategy) (n : ℕ) (i : D) :
    back s n i = M s n (opp i) + M s n (opp (left i)) + M s n (opp (right i)) := by
  unfold back
  rw [side_mass s n (a:=i) (b:=left i) (c:=right i) (Or.inl ⟨rfl,rfl⟩)]
  ring

theorem back_charge39 (rn : r ≤ n) (sep : separated39 i j) :
    back s r i + M s n j ≤ back s n i + M s r j := by
  rw [back_sum39,back_sum39]
  have x : M s r (opp i) ≤ M s n (opp i) := peak_mono _ _ rn
  have y : M s r (opp (left i)) ≤ M s n (opp (left i)) := peak_mono _ _ rn
  have z : M s r (opp (right i)) ≤ M s n (opp (right i)) := peak_mono _ _ rn
  rcases sep with rfl|rfl|rfl <;> omega

theorem old_lag39 (ne : i ≠ j) (ai : active s n i)
    (pair : ∀ x, active s n x → x=i ∨ x=j) (sep : separated39 i j)
    (rn : r ≤ n) (rp : r ≤ p) (pn : p ≤ n)
    (run : ∀ t, r ≤ t → t < n → active s t i)
    (pause : p=0 ∨ ∃ u, p=u+1 ∧ ¬active s u j) :
    H s r i + back s r i + 1 ≤ (r:ℤ) := by
  have close : left i ≠ j ∧ right i ≠ j := by
    rcases sep with rfl|rfl|rfl <;> fin_cases i <;> decide
  have x := different i
  have b := single_capacity ai (fun a => (pair _ a).elim x.1 close.1)
    (fun a => (pair _ a).elim x.2.1 close.2)
  have c := last_charge ne pair pn pause
  have ac := back_charge39 (s:=s) rn sep
  have grow := height_run rn run
  have g := bonus_upper s n i
  have z : M s r j ≤ M s p j := peak_mono _ _ rp
  unfold need at c
  unfold back at ac ⊢
  omega

theorem fund_all39 (op : Stage39 s) (late : r ≤ 91) (i : D) :
    4*(r:ℤ) ≤ high s r + span s r i + 1 := by
  classical
  by_cases ex : ∃ t, t < r ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨tr,sp⟩ : t < r ∧ splitAt s t := Nat.find_spec ex
    have clean : ∀ j < t, ¬splitAt s j :=
      fun j h z => Nat.find_min ex h ⟨by omega,z⟩
    obtain ⟨a,b,c,p⟩ := orient sp
    obtain ⟨start,q⟩ := (op.1 t (by omega) clean).2 a b c p
    have ht : 38 ≤ t := by have := start.1; omega
    have reserve := reserve_five s i (show 4 ≤ t by omega) clean
    refine transfer91 tr.le late q (by omega) (fun k h => clean k (by omega)) ?_ ?_
    · exact fun _ h => many91 op _ (by omega)
    exact fun k h l => op.2 k h l (fun j e => clean j (by omega))
  have prior : ∀ j < r, ¬splitAt s j := fun j h g => ex ⟨j,h,g⟩
  have z := reserve_span s i (Nat.zero_le r) prior
  have zeroH : 0 ≤ high s 0 := sum_nonneg (fun i _ => h_lo s 0 i)
  have hi := h_lo s 0 i
  have ho := h_lo s 0 (opp i)
  unfold span at z ⊢
  omega

theorem far210 (op : Stage39 s) (ku : 91 < u) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (pair : ∀ i, active s v i → i=j ∨ i=d)
    (big : 117 + 3*(v:ℤ) ≤ high s v + u) (sep : separated39 j d) : 210 ≤ v := by
  by_contra! small
  let r := lastIdle s v j
  have bill : high s v + u + r + 1 ≤ 4*(v:ℤ) := both_runs39 uv vm kick run ne pair
  have hi : r ≤ 91 := by omega
  have h := old_lag39 (r:=r) ne aj pair sep (idle_bounds s v j).1 (by omega : r ≤ u)
    uv (idle_bounds s v j).2.2 (Or.inr kick)
  have y := axis_upper s j (le_refl r)
  have z := fund_all39 op hi j
  unfold span at z
  omega

#print axioms old_lag39
#print axioms far210
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Seed39.lean

```lean
import Far39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k L Y m r t u v : ℕ} {d i j b c : D}

def Launch39 (s : Strategy) (k L Y : ℕ) : Prop :=
  0 < L ∧ 2*(k:ℤ)+L ≤ high s k ∧ (∀ d, 4*(k:ℤ) ≤ high s k + span s k d + 1) ∧
  Y ≤ k+L+1 ∧ 2*Y ≤ 3*L+2 ∧
  (∀ p < k, ∀ d, high s p - span s p d < 2*(p:ℤ) → (Y:ℤ) + 2*k ≤ high s k + p + 1)

theorem witness_restart39 (ex : ∃ r, k ≤ r ∧ r < m ∧ ¬active s r d) :
    ∃ u, k < u ∧ u ≤ m ∧ (∃ r, u=r+1 ∧ ¬active s r d) ∧
      ∀ j, u ≤ j → j < m → active s j d := by
  classical
  let F := (range m).filter fun j => k ≤ j ∧ ¬active s j d
  have nonempty : F.Nonempty := by
    obtain ⟨v,l,h,g⟩ := ex
    exact ⟨v,mem_filter.mpr ⟨mem_range.mpr h,l,g⟩⟩
  let r := F.max' nonempty
  obtain ⟨h,kr,off⟩ := mem_filter.mp (show r ∈ F from max'_mem _ _)
  have h' := mem_range.mp h
  refine ⟨r+1,by omega,h',⟨r,rfl,off⟩,?_⟩
  intro j uj jm
  by_contra bad
  have g : j ≤ r := le_max' F j (mem_filter.mpr
    ⟨mem_range.mpr jm,by omega,bad⟩)
  omega

theorem seed_extract39 (h : 2*(k:ℤ) ≤ high s k)
    (miss : ∃ r, k ≤ r ∧ r < m ∧ ¬active s r d)
    (many : ∀ r, k ≤ r → r < m → 2 ≤ (moves s r).card) (one : sole s m d) :
    ∃ u v j, k < u ∧ u ≤ v ∧ v ≤ m ∧ (∃ r, u=r+1 ∧ ¬active s r d) ∧
      (∀ r, u ≤ r → r < m → active s r d) ∧ j ≠ d ∧ active s v j ∧ active s v d ∧
      (∀ i, active s v i → i=j ∨ i=d) ∧
      high s k + 3*(v:ℤ) ≤ high s v + u + 2*k := by
  classical
  obtain ⟨u,ku,um,kick,run⟩ := witness_restart39 miss
  have low := over_span (s:=s) ku.le 2 (fun i l hi => many i l (by omega))
  have ex : ∃ v, u ≤ v ∧ (moves s v).card < 3 := by
    refine ⟨m,um,?_⟩
    have sub : moves s m ⊆ {d} := by
      intro i h
      exact mem_singleton.mpr (one.2 i (mem_filter.mp h).2)
    have e := card_le_card sub
    rw [card_singleton] at e
    omega
  let v := Nat.find ex
  obtain ⟨uv,sp⟩ : u ≤ v ∧ (moves s v).card < 3 := Nat.find_spec ex
  have vm : v ≤ m := by
    by_contra! lt
    have too : (moves s m).card < 3 := by
      have sub : moves s m ⊆ {d} := fun i h => mem_singleton.mpr (one.2 i (mem_filter.mp h).2)
      have e := card_le_card sub
      rw [card_singleton] at e
      omega
    exact Nat.find_min ex lt ⟨um,too⟩
  have active' : active s v d := vm.eq_or_lt.elim (fun e => e ▸ one.1) (run v uv)
  have grows := high_three_window s u v uv
    (fun j uj jv => le_of_not_gt fun e => Nat.find_min ex jv ⟨uj,e⟩)

  have lt : v < m := by
    by_contra! ve
    have len := run_end39 um kick run one
    rw [show v=m by omega] at grows
    omega
  have card : (moves s v).card = 2 := by have := many v (by omega) lt; omega

  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp card
  have iff (x : D) : active s v x ↔ x = i ∨ x = j := by
    have h : x ∈ moves s v ↔ active s v x := by simp [moves]
    rw [←h,eq]
    simp
  rcases (iff d).mp active' with rfl|rfl
  · exact ⟨u,v,j,by omega,uv,vm,kick,run,ne.symm,(iff _).mpr (Or.inr rfl),active',
      fun x h => ((iff x).mp h).symm,by omega⟩
  · exact ⟨u,v,i,by omega,uv,vm,kick,run,ne,(iff _).mpr (Or.inl rfl),active',
      fun x h => (iff x).mp h,by omega⟩

theorem seed_older39 (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < m → active s r d) (ne : j ≠ d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (big : (L:ℤ) + 3*(v:ℤ) ≤ high s v + u) : (L:ℤ)+2 ≤ H s v j + bonus j := by
  have h := speed_bill ne pair uv (Or.inr kick) (fun r x y => run r x (y.trans_le vm))
  omega

theorem seed_adjacent39 (one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < m → active s r d) (ne : j ≠ d)
    (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (big : (L:ℤ) + 3*(v:ℤ) ≤ high s v + u) (h : sides j d c) :
    3*L+1 ≤ 2*v ∧ 2*(L:ℤ) + span s v j ≤ 2*(v:ℤ)+1 ∧
    high s u - span s u j ≤ 2*(u:ℤ)+1 := by
  have rel : sides d j (opp c) ∧ sides (opp j) (opp c) (opp d) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  have sign := sign_pattern h
  have demand := seed_older39 uv vm kick run ne pair big
  have capacity : (L:ℤ)-1 + H s v j + bonus j ≤ H s v d + H s v c := by
    have q : c ≠ j ∧ c ≠ d := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
    have side := open_side h aj ad (fun aa => (pair _ aa).elim q.1 q.2)
    have hcost := last_charge ne pair uv (Or.inr kick)
    have len := height_run uv (fun r x y => run r x (y.trans_le vm))
    have v1 := bonus_upper s v (opp j)
    have v2 := bonus_upper s v (opp d)
    have v3 := bonus_upper s v (opp c)
    have v4 : 2*M s v d - bonus d ≤ H s v d := short_step s v d
    have v5 := bonus_upper s u d
    unfold need at hcost
    rw [side_mass s v h] at hcost
    rw [side_high s v h] at big
    omega
  have angle := corner s v rel.2
  rw [(opp_facts c).2,(opp_facts j).2] at angle
  have delay := lag one
  have eq : back s m d = M s m (opp d) + M s m (opp j) + M s m c := by
    unfold back
    rw [side_mass s m h]
    rcases rel.1 with ⟨e,f⟩|⟨e,f⟩ <;> rw [←e,←f] <;> ring
  rw [eq] at delay
  have len := height_run vm (fun r x y => run r (uv.trans x) y)
  have cap (i : D) : H s v i ≤ 2*M s m i + 1 - bonus i :=
    (height_mono s i vm).trans (bonus_upper s m i)
  have v1 := cap (opp d)
  have v2 := cap (opp j)
  have v3 := cap c
  have total : 2*(L:ℤ) + H s v j + H s v (opp j) ≤ 2*(v:ℤ)+1 := by omega
  have l : bonus j ≤ H s v (opp j) := by
    by_cases hpos : bonus j = 1
    · have n : opp j ∉ ({0,1,2} : Finset D) := by fin_cases j <;> simp [opp,bonus] at hpos ⊢
      have pos : 1 ≤ v := by obtain ⟨r,e,_⟩ := kick; omega
      rw [hpos]
      exact (minus_one s (opp j) n).trans (height_mono _ _ pos)
    have l := h_lo s v (opp j)
    omega
  unfold span
  refine ⟨by omega,by omega,?_⟩
  have v4 := height_mono s (opp j) uv
  have urel : sides (opp d) c (opp j) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  have ang := corner s u urel
  rw [(opp_facts d).2] at ang
  have h1 := side_high s u h
  have h2 := height_run (s:=s) (d:=d) uv (fun r x y => run r x (y.trans_le vm))
  have h3 := height_mono s (opp d) uv
  have h4 := height_mono s c uv
  omega

theorem seed_opposite39 (one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < m → active s r d) (ne : j ≠ d)
    (aj : active s v j) (pair : ∀ i, active s v i → i=j ∨ i=d)
    (big : (L:ℤ) + 3*(v:ℤ) ≤ high s v + u) (op : d = opp j) :
    3*L+1 ≤ 2*u ∧ 2*(L:ℤ) + span s v j ≤ 2*(v:ℤ)+1 := by
  subst d
  have guard := seed_older39 uv vm kick run ne pair big
  have leftq : left j ≠ j ∧ left j ≠ opp j := by fin_cases j <;> decide
  have rightq : right j ≠ j ∧ right j ≠ opp j := by fin_cases j <;> decide
  have cap := single_capacity aj
    (fun g => (pair _ g).elim leftq.1 leftq.2)
    (fun g => (pair _ g).elim rightq.1 rightq.2)
  have len := height_run uv (fun r x y => run r x (y.trans_le vm))
  have side : sides j (left j) (right j) := Or.inl ⟨rfl,rfl⟩
  have sign := sign_pattern side
  have strong : (L:ℤ) + H s v j - 1 ≤ H s v (left j) + H s v (right j) := by
    have hcost := last_charge ne pair uv (Or.inr kick)
    have v1 := bonus_upper s v j
    have v2 := bonus_upper s v (opp (left j))
    have v3 := bonus_upper s v (opp (right j))
    have v4 := bonus_upper s u (opp j)
    unfold need at hcost
    rw [side_mass s v side] at hcost
    rw [side_high s v side] at big
    omega
  have delay := lag one
  have eq : back s m (opp j) = M s m j + M s m (left j) + M s m (right j) := by
    have l : left (opp j) = opp (left j) := by fin_cases j <;> decide
    have r : right (opp j) = opp (right j) := by fin_cases j <;> decide
    unfold back
    rw [side_mass s m side,l,r]
    ring
  rw [eq] at delay
  have run' := height_run vm (fun r x y => run r (uv.trans x) y)
  have bound (i : D) : H s v i ≤ 2*M s m i + 1 - bonus i :=
    (height_mono s i vm).trans (bonus_upper s m i)
  have v1 := bound (left j)
  have v2 := bound (right j)
  have v3 := bound j
  have l := h_lo s u (opp j)
  unfold span
  constructor <;> omega

theorem seed_pair39 (lo : 2*(k:ℤ)+L ≤ high s k)
    (cap : Y ≤ k+L+1) (lim : 2*Y ≤ 3*L+2)
    (far : ∀ p < k, ∀ i, high s p - span s p i < 2*(p:ℤ) →
       (Y:ℤ) + 2*k ≤ high s k + p + 1)
    (one : sole s m d) (ku : k < u) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (total : high s k + 3*(v:ℤ) ≤ high s v + u + 2*k) : Y ≤ v := by
  have big : (L:ℤ) + 3*(v:ℤ) ≤ high s v + u := by omega
  have high : Y ≤ v := by
    rcases positions j d ne with oppo|ccw|cw|⟨ff,_⟩
    · have := seed_opposite39 one uv vm kick run ne aj pair big oppo
      omega
    · have h : sides j d (right j) := Or.inl ⟨ccw,rfl⟩
      have := seed_adjacent39 one uv vm kick run ne aj ad pair big h
      omega
    · have h : sides j d (left j) := Or.inr ⟨by rw [cw]; fin_cases d <;> decide,rfl⟩
      have := seed_adjacent39 one uv vm kick run ne aj ad pair big h
      omega
    · have bill := both_runs39 uv vm kick run ne pair
      by_cases early : lastIdle s v j < k
      · have e := far_axis_old39 ne aj pair (idle_bounds s v j).1 (by omega) uv kick
          (idle_bounds s v j).2.2 ff
        have := far _ early d e
        omega
      omega
  exact high

theorem seed_miss39 (lo : 2*(k:ℤ)+L ≤ high s k)
    (cap : Y ≤ k+L+1) (lim : 2*Y ≤ 3*L+2)
    (far : ∀ p < k, ∀ i, high s p - span s p i < 2*(p:ℤ) →
       (Y:ℤ) + 2*k ≤ high s k + p + 1)
    (many : ∀ r, k ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) (miss : ∃ r, k ≤ r ∧ r < m ∧ ¬active s r d) :
    Y+L+1 ≤ m := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,total⟩ :=
    seed_extract39 (by omega : 2*(k:ℤ) ≤ high s k) miss many one
  have wait' := seed_pair39 lo cap lim far one ku uv vm kick run ne aj ad pair total
  have big : (L:ℤ) + 3*(v:ℤ) ≤ high s v + u := by omega
  have y := over_span (s:=s) vm 2 (fun r l hr => many r (by omega) hr)
  have e := run_end39 (uv.trans vm) kick run one
  omega

theorem seed_sole39 (start : Launch39 s k L Y) (late : k ≤ m)
    (many : ∀ r, k ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) : Y+L+1 ≤ m := by
  obtain ⟨_,lo,f,cap,lim,far⟩ := start
  obtain ⟨u,ku,um,⟨r,e,no⟩,_⟩ := latest_miss39 late one (f d)
  exact seed_miss39 lo cap lim far many one ⟨r,by omega,by omega,no⟩

theorem seed_single39 (start : Launch39 s k L Y) {n : ℕ} (kn : k ≤ n)
    (small : (moves s n).card < 2) :
    ∃ m, k ≤ m ∧ m ≤ n ∧ (∀ r, k ≤ r → r < m → 2 ≤ (moves s r).card) ∧
      ∃ d, sole s m d := by
  classical
  have ex : ∃ m, k ≤ m ∧ (moves s m).card < 2 := ⟨n,kn,small⟩
  let m := Nat.find ex
  obtain ⟨km,few⟩ : k ≤ m ∧ (moves s m).card < 2 := Nat.find_spec ex
  have mn : m ≤ n := Nat.find_min' ex ⟨kn,small⟩
  have many : ∀ r, k ≤ r → r < m → 2 ≤ (moves s r).card :=
    fun j l h => le_of_not_gt fun e => Nat.find_min ex h ⟨l,e⟩
  have g := over_span (s:=s) km 2 many
  have h := start.2.1
  have t := total_bound s m
  have a := need_bound s m
  unfold need at a
  have pos : 0 < (front s m univ).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨d,_,hd⟩ := nonzero p hp
  refine ⟨m,km,mn,many,d,hd,?_⟩
  intro i act
  by_contra ne
  have two : 1 < (moves s m).card := one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,act⟩,d,mem_filter.mpr ⟨mem_univ _,hd⟩,ne⟩
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## NearPlus39.lean

```lean
import FarPlus39
import Near39
import Seed39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {L k n m t r p u v : ℕ} {a b c d i j : D}

theorem prior_near39 (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (miss : ∃ l, r=l+1 ∧ ¬active s l j)
    (run : ∀ k, r ≤ k → k < n → active s k j)
    (side : sides i j c) :
    (n:ℤ) ≤ H s n j + 2*(4*(n:ℤ)-high s n-r)+2 := by
  have ne' : c ≠ i ∧ c ≠ j := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
  have ps := last_charge ne pair rn (Or.inr miss)
  have off : ¬active s n c := fun z => (pair _ z).elim ne'.1 ne'.2
  have cap := open_side side ai aj off
  have bh := speed_bill ne pair rn (Or.inr miss) run
  have upper_j := bonus_upper s r j
  have smj : 2*M s n j - bonus j ≤ H s n j := short_step s n j
  have smc : 2*M s n c - bonus c ≤ H s n c := short_step s n c
  have hj := height_run rn run
  have pos := both_endpoints side ai aj
  have boundH := total_bound s n
  have limit := height_rate s n c
  have sign := sign_pattern side
  unfold need at ps
  omega

theorem sparse_width39 (lo : 3*(n:ℤ) ≤ high s n)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (miss : r=0 ∨ ∃ l, r=l+1 ∧ ¬active s l j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j)
    (tn : t ≤ n) (early : ∀ k < t, ¬splitAt s k)
    (prior : ∀ k, t ≤ k → k < n → 3 ≤ (moves s k).card)
    (base : ∀ c, 108 ≤ horizonCost s t c + (high s t - 3*(t:ℤ))) :
    214 + 5*(n:ℤ) ≤ 2*high s n + span s n i ∧
    214 + 5*(n:ℤ) ≤ 2*high s n + span s n j := by
  obtain ⟨x,e,bill⟩ := sparse_witness ne ai aj pair lo rn miss ri rj
  obtain ⟨tr,low,high'⟩ := cost_window tn early prior rn e
  have q := high_three_window s t n tn prior
  have z := base x
  constructor
  · have h := speed_bill ne pair rn miss rj
    have : bonus i ≤ 1 := by unfold bonus; split <;> simp
    have g := h_lo s n (opp i)
    unfold span
    omega
  have m : ∃ l, r=l+1 ∧ ¬active s l j := by
    rcases miss with rfl|h
    · have e1 := height_rate s 0 x
      have e2 := height_rate s 0 (opp x)
      have e3 : 0 ≤ high s 0 := sum_nonneg (fun i _ => h_lo s 0 i)
      unfold span at e
      omega
    exact h
  have side (c : D) (h : sides i j c) : 214 + 5*(n:ℤ) ≤ 2*high s n + span s n j := by
    have g := prior_near39 ne ai aj pair rn m rj h
    have f := h_lo s n (opp j)
    unfold span
    omega
  rcases positions i j ne with oppo|ccw|cw|⟨far,_⟩
  · subst j
    exact (no_opposite_three ai aj pair lo).elim
  · exact side (right i) (Or.inl ⟨ccw,rfl⟩)
  · exact side (left i) (Or.inr ⟨by rw [cw]; fin_cases j <;> decide,rfl⟩)
  have gap := far_axis ne ai pair rn miss ri far
  have run := height_run rn rj
  have mh := height_mono s (opp j) rn
  unfold span at gap ⊢
  omega

theorem first_width39 (op : Stage39 s) (kn : 91 ≤ n)
    (dense : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3)
    (act : active s n j) :
    214 + 5*(n:ℤ) ≤ 2*high s n + span s n j := by
  classical
  have ex : ∃ t, t ≤ n ∧ (∀ k < t, ¬splitAt s k) ∧
      (∀ c, 108 ≤ horizonCost s t c + (high s t - 3*(t:ℤ))) := by
    by_cases h : ∃ t, t < 91 ∧ splitAt s t
    · let t := Nat.find h
      obtain ⟨ht,sp⟩ : t < 91 ∧ splitAt s t := Nat.find_spec h
      have clean : ∀ i < t, ¬splitAt s i :=
        fun i g a => Nat.find_min h g ⟨by omega,a⟩
      obtain ⟨a,b,c,p⟩ := orient sp
      obtain ⟨initial,q⟩ := (op.1 t (by omega) clean).2 a b c p
      refine ⟨t,by omega,clean,fun d => ?_⟩
      have w := price_any39 p initial d
      unfold surplusH at q
      omega
    have early : ∀ i < 91, ¬splitAt s i := fun i k e => h ⟨i,k,e⟩
    refine ⟨91,kn,early,fun c => ?_⟩
    have z := (op.1 91 (by decide) early).1 (by decide)
    have e := prior_surplus s 91 (by decide) early c
    unfold horizonCost
    omega
  obtain ⟨t,tn,early,base⟩ := ex
  have run := fun k (_ : t ≤ k) (g : k < n) => dense k g
  have lo : 3*(n:ℤ) ≤ high s n := by
    have e := high_three_window s 0 n (Nat.zero_le _) (fun k _ g => dense k g)
    have h : 0 ≤ high s 0 := sum_nonneg (fun i _ => h_lo s 0 i)
    omega
  obtain ⟨i,ne,ai,pair⟩ := companion39 lo small act
  have a := idle_bounds s n i
  have b := idle_bounds s n j
  have kick (d : D) : lastIdle s n d = 0 ∨ ∃ r, lastIdle s n d = r+1 ∧ ¬active s r d := by
    rcases Nat.eq_zero_or_pos (lastIdle s n d) with z|z
    · exact Or.inl z
    exact Or.inr (last_idle_step39 s n d z)
  rcases le_total (lastIdle s n i) (lastIdle s n j) with lt|lt
  · exact (sparse_width39 lo ne ai act pair (by omega) (kick j)
      (fun k l g => a.2.2 k (lt.trans l) g) b.2.2 tn early run base).2
  exact (sparse_width39 lo ne.symm act ai (fun k h => (pair k h).symm)
    (by omega) (kick i) (fun k l g => b.2.2 k (lt.trans l) g) a.2.2 tn early run base).1

theorem near210 (op : Stage39 s) (one : sole s m d)
    (ku : 91 < u) (uv : u ≤ v) (vm : v ≤ m) (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (big : 117 + 3*(v:ℤ) ≤ high s v + u)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (near : ¬ (d = opp (left j) ∨ d = opp (right j))) : 210 ≤ v := by
  by_contra! small
  let L := (high s v + u - 3*(v:ℤ)).toNat
  have hL : 117 ≤ L := by unfold L; omega
  have g : (L:ℤ) + 3*(v:ℤ) ≤ high s v + u := by unfold L; omega
  have price : high s u ≤ 2*(u:ℤ) + L := by
    have h := high_three_window s u v uv dense
    unfold L
    omega
  have debt : 2*(L:ℤ) + span s v j ≤ 2*(v:ℤ)+1 ∧ high s u < 3*(u:ℤ) := by
    have side (c : D) (h : sides j d c) :
        2*(L:ℤ) + span s v j ≤ 2*(v:ℤ)+1 ∧ high s u < 3*(u:ℤ) := by
      obtain ⟨_,w,f⟩ := seed_adjacent39 one uv vm kick run ne aj ad pair g h
      have bill := both_runs39 uv vm kick run ne pair
      have cont := height_run (s:=s) (d:=j) uv
        (fun k x y => (idle_bounds s v j).2.2 k (by omega) y)
      have v4 := height_mono s (opp j) uv
      refine ⟨w,?_⟩
      unfold span at w f
      omega
    rcases positions j d ne with oppo|ccw|cw|⟨far,_⟩
    · obtain ⟨ul,w⟩ := seed_opposite39 one uv vm kick run ne aj pair g oppo
      exact ⟨w,by omega⟩
    · exact side (right j) (Or.inl ⟨ccw,rfl⟩)
    · exact side (left j) (Or.inr ⟨by rw [cw]; fin_cases d <;> decide,rfl⟩)
    exact (near far).elim
  obtain ⟨n,kn,nu,all',few⟩ := first_sparse39 op ku.le debt.2
  have bill := both_runs39 uv vm kick run ne pair
  have runj : ∀ k, n ≤ k → k < v → active s k j := fun k l h =>
    (idle_bounds s v j).2.2 k (by omega) h
  have nv := nu.trans uv
  have act : active s n j := nv.eq_or_lt.elim (fun e => e.symm ▸ aj) (runj n le_rfl)
  have cost := first_width39 op kn all' few act
  have q := over_span (s:=s) nu 2 (fun i l h => prior i (kn.trans l) h)
  have grow := height_run nv runj
  have old := height_mono s (opp j) nv
  unfold span at cost debt
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## FinalBounds39.lean

```lean
import Accrue
import NearPlus39
import Large39
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {m n v u : ℕ} {j d : D}

theorem pair210 (op : Stage39 s) (one : sole s m d)
    (ku : 91 < u) (uv : u ≤ v) (vm : v ≤ m) (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (big : 117 + 3*(v:ℤ) ≤ high s v + u)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card) : 210 ≤ v := by
  by_cases far : d = opp (left j) ∨ d = opp (right j)
  · exact far210 op ku uv vm kick run ne aj pair big (Or.inr far)
  exact near210 op one ku uv vm kick run ne aj ad pair big dense prior far

theorem sole328 (op : Stage39 s) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) : 328 ≤ m := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ :=
    extract39 op late many one
  have wait' := pair210 op one ku uv vm kick run ne aj ad pair big dense prior
  have y := over_span (s:=s) vm 2 (fun j l hj => many j (by omega) hj)
  have e := run_end39 (uv.trans vm) kick run one
  omega

theorem boundary446 (op : Stage39 s) (stop : Contained (play s m)) :
    446 ≤ (rim (burn s m)).card := by
  obtain ⟨n,late,many,d,one⟩ := first_single39 op stop
  have e := sole328 op late many one
  have q := over_span (s:=s) late 2 many
  have seed := (bridge91 op).1
  have f := final_cost stop one
  have x := total_bound s n
  unfold need at f
  omega

variable {k : ℕ}

/-- Sustained two-direction growth until the first single direction,
followed by a two-turn taper.  All dates are counted immediately before each move. -/
theorem window_sites39 (start : 315 ≤ high s 99) (late : 99 ≤ k)
    (cost : ∀ m, 99 ≤ m →
      (∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card) →
      ∀ d, sole s m d → k ≤ m) :
    (burn s 99).card + (k-99)*59 + 3540 ≤ (burn s (k+118)).card := by
  have plateau' (j : ℕ) (lo : 99 ≤ j) (hi : j ≤ k) :
      2*(j:ℤ)+117 ≤ high s j ∧ (burn s 99).card + (j-99)*59 ≤ (burn s j).card ∧
        ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card := by
    induction j,lo using Nat.le_induction with
    | base => exact ⟨by omega,by simp,fun i l h => by omega⟩
    | succ j late' ih =>
      obtain ⟨hcount,size,many⟩ := ih (by omega)
      have two : 2 ≤ (moves s j).card := by
        have total := total_bound s j
        have f := need_bound s j
        unfold need at f
        obtain ⟨p,g⟩ := card_pos.mp (show 0 < (front s j univ).card by omega)
        obtain ⟨i,_,act⟩ := nonzero p g
        by_contra! tiny
        have one : sole s j i := by
          refine ⟨act,?_⟩
          intro i' h
          by_contra ne
          have more : 1 < (moves s j).card := one_lt_card.mpr
            ⟨i',mem_filter.mpr ⟨mem_univ _,h⟩,i,mem_filter.mpr ⟨mem_univ _,act⟩,ne⟩
          omega
        have := cost j late' many i one
        omega
      have z := (advance_quota (s:=s) (n:=j) (q:=59) (by omega) (by decide)).1
      have := high_step s j
      refine ⟨by omega,by omega,?_⟩
      intro i l g
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ g) with f|e
      · exact many i l f
      exact e.symm ▸ two
  obtain ⟨hcount,size,_⟩ := plateau' k late le_rfl
  have tail := taper (s:=s) (n:=k) 59 (by omega)
  change (burn s k).card + 3540 ≤ (burn s (k+118)).card at tail
  omega

theorem gain17051 (op : Stage39 s) :
    (burn s 99).card + 17051 ≤ (burn s 446).card :=
  window_sites39 (bridge91 op).1 (show 99 ≤ 328 by decide)
    (fun _ h prior _ g => sole328 op h prior g)

#print axioms window_sites39
#print axioms gain17051
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem verified39 (initial : Reached s 0) : Stage39 s := by
  constructor
  · intro t _ prior
    constructor
    · intro late
      exact fast_growth initial prior (by omega)
    intro a b c p
    obtain ⟨u,late,run⟩ := first initial p prior
    have ut := (idle_bounds s t a).1
    have nt := (idle_bounds s t (opp a)).1
    have low17 := (q17 initial (t:=17) (fun i e => prior i (by omega)) le_rfl).1
    obtain ⟨highU,spanU⟩ := q17 initial (t:=lastIdle s t a)
      (fun i e => prior i (e.trans_le ut)) (by omega)
    obtain ⟨A,B,C,_⟩ := scales initial p prior
    have loss := idle_loss p.2.2.2.1 (middle_positive p)
    have m0 : 0 ≤ baseH s t (opp a) := h_lo _ _ _
    have mid := fast_growth initial (t:=lastIdle s t (opp a))
      (fun i e => prior i (e.trans_le nt)) (by omega)
    have push := four_during p prior le_rfl ut
    constructor
    · have wa := spanU a
      have wb := spanU b
      refine ⟨by omega,by omega,by omega,?_,?_,?_,low17,highU,?_,?_,mid⟩
      · unfold horizonCost span
        unfold price extra at A
        omega
      · unfold horizonCost span
        unfold price extra at B
        omega
      · unfold horizonCost span
        unfold price extra at C
        omega
      · unfold bonus_width at wa
        unfold surplusH
        omega
      · unfold bonus_width at wb
        unfold surplusH
        omega
    unfold surplusH at highU ⊢
    omega
  intro r late _ prior i
  have h := (sustain initial prior late).2 i
  unfold bonus_width at h
  unfold surplusH
  omega

theorem guards446 (stop : Contained (play s m)) : 446 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (boundary446 (verified39 reached) h).trans g

theorem date446 (stop : Contained (play s m)) : 446 ≤ m :=
  (guards446 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem rise20366 (initial : Reached s 0) :
    20366 + freed s 18 ≤ (burn s 446).card := by
  have o := verified39 initial
  have h : strong s 99 := (bridge91 o).2.2
  have z := early_size h (le_refl _)
  have a := freed_mono s (show 18 ≤ 99 by decide)
  have b := gain17051 o
  have c : earlySize 99 = 3315 := by decide
  omega

theorem surplus20366 (s : Strategy) : 20366 + freed s 18 ≤ (burn s 446).card := by
  obtain ⟨A,p,o,fits,nf,pos,plays,cost⟩ := fixed_date s 446 (by decide)
  have initial : Reached p 0 := low ⟨o,fun t e => fits t (by omega)⟩ nf pos
    (fun _ h => plays _ (by omega))
  have z := rise20366 initial
  omega

theorem sites20366 (s : Strategy) : 20366 ≤ (burn s 446).card := by
  have := surplus20366 s
  omega

#print axioms verified39
#print axioms guards446
#print axioms date446
#print axioms surplus20366
#print axioms sites20366
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Horizon39.lean

```lean
import Linear
import FinalBounds39
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Align Front
variable {s : Strategy} {K m : ℕ}

theorem horizon352 (stop : Contained (play s m)) (bound : (rim (burn s m)).card ≤ K) :
    Contained (play s (3*K-352)) ∧ burn s (3*K-352) = burn s m := by
  have big := (sites20366 s).trans (card_le_card (upper stop 446))
  have large : 350 ≤ widths (burn s m) := by
    by_contra! h
    have w := (squared s m).trans (Nat.pow_le_pow_left (show widths (burn s m) ≤ 349 from by omega) 2)
    omega
  have guard := (guards446 stop).trans bound
  rw [show 3*K-352=3*K-350-3+1 from by omega]
  exact line_upper stop bound large

#print axioms horizon352
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## LaunchPair39.lean

```lean
import CombinedCost
import Delay

/-!
Conditional transfer. The two hypotheses concern this strategy. They
are not claimed to have been checked by these modules.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t k r m z n : ℕ}

def Open39 (s : Strategy) : Prop :=
  (∀ i < 260, ¬splitAt s i) ∧ 243 ≤ high s 64

theorem runway39 (start : Open39 s) (sp : splitAt s t)
    (prior : ∀ i < t, ¬splitAt s i) (i : D) :
    260 ≤ t ∧ 3*(t:ℤ)+68 ≤ high s t ∧
    5*(t:ℤ)+86 ≤ 2*high s t - span s t i := by
  have late : 260 ≤ t := le_of_not_gt fun e => start.1 t e sp
  have q := later_height sp prior start.2 (by omega)
  obtain ⟨a,b,c,p⟩ := orient sp
  refine ⟨late,q,?_⟩
  rcases le_total 64 (lastIdle s t a) with h|h
  · have fw := reserve64 start.2 le_rfl (fun j e => prior j (by omega)) b
    have init := start.2
    have sum := (coupled p prior h i b 35 (by unfold bonus_width;omega)
      (by unfold surplusH;omega)).1
    unfold surplusH extra at sum
    first | omega | (unfold span at *; omega)
  have rise := four_during p prior h (by omega)
  have ee := prior_surplus s t (by omega) prior i
  have init := start.2
  omega

theorem runway_moves39 (start : Open39 s) (sp : splitAt s t)
    (prior : ∀ i < t, ¬splitAt s i) :
    ∀ n < t+88, 3 ≤ (moves s n).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro small
    rcases le_or_gt t n with tn|nt
    · by_contra! bad
      have q := (runway39 start sp prior (0:D)).2.1
      obtain ⟨i,cost⟩ := sparse_delay s t n tn (by omega) prior
        (fun j _ hj => ih j hj (by omega)) bad
      have := (runway39 start sp prior i).2.2
      omega
    exact before_split s n (fun i h => prior i (by omega))

structure LaunchPair39 (s : Strategy) (k z : ℕ) : Prop where
  lo : 297 ≤ k
  ord : k ≤ z
  hi : z ≤ 365
  base : 2*(k:ℤ)+365 ≤ high s k
  later : 2*(z:ℤ)+416 ≤ high s z
  fund : ∀ i, 4*(k:ℤ) ≤ high s k + span s k i + 1
  moves3 : ∀ j < z, 3 ≤ (moves s j).card

theorem launch_pair39 (start : Open39 s) : ∃ k z, LaunchPair39 s k z := by
  classical
  by_cases ex : ∃ t, t < 365 ∧ splitAt s t
  · let t := Nat.find ex
    obtain ⟨under,sp⟩ : t < 365 ∧ splitAt s t := Nat.find_spec ex
    have prior : ∀ i < t, ¬splitAt s i :=
      fun i h e => Nat.find_min ex h ⟨by omega,e⟩
    have moves3 := runway_moves39 start sp prior
    obtain ⟨late,q,_⟩ := runway39 start sp prior (0:D)
    have climb : ∀ j, t ≤ j → j ≤ t+88 → 3*(j:ℤ)+68 ≤ high s j := by
      intro j low up
      have := high_three_window s t j low (fun i _ h => moves3 i (by omega))
      omega
    let k := min (t+37) 365
    let z := min (t+88) 365
    have tk : t ≤ k := by unfold k;omega
    have h := climb k tk (by unfold k;omega)
    have g := climb z (by unfold z;omega) (by unfold z;omega)
    refine ⟨k,z,by unfold k;omega,by unfold k z;omega,by unfold z;omega,
      by unfold k at *;omega,by unfold z at *;omega,?_,fun i e => moves3 i (by unfold z at e;omega)⟩
    intro i
    have f := reserve64 start.2 (by omega : 64 ≤ t) prior i
    have x := height_mono s i tk
    have y := height_mono s (opp i) tk
    have d := high_three_window s t k tk (fun j _ e => moves3 j (by unfold k at e;omega))
    have dist : k ≤ t+37 := min_le_left _ _
    unfold span at *
    omega
  have prior : ∀ j < 365, ¬splitAt s j := fun j h e => ex ⟨j,h,e⟩
  have g := surplus_before prior (by decide : 64 ≤ 365)
  have init := start.2
  unfold surplusH at g
  refine ⟨365,365,by decide,by decide,by decide,by omega,by omega,?_,
    fun j h => before_split s j (fun i l => prior i (by omega))⟩
  intro i
  have := reserve64 init (by decide : 64 ≤ 365) prior i
  omega

#print axioms launch_pair39
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Dual39.lean

```lean
import LaunchPair39
import Seed39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t k r m z n : ℕ} {d : D}

theorem far_guard39 (start : Open39 s) (i : D)
    (low : high s r - span s r i < 2*(r:ℤ)) : 260 < r := by
  by_contra! small
  by_cases pos : 0 < r
  · have := prior_surplus s r pos (fun j h => start.1 j (by omega)) i
    omega
  have x := height_rate s r i
  have y := height_rate s r (opp i)
  have nn : 0 ≤ high s r := sum_nonneg fun i _ => h_lo s r i
  unfold span at low
  omega

theorem launch365 (start : Open39 s) (a : LaunchPair39 s k z) :
    Launch39 s k 365 548 := by
  have := a.lo
  refine ⟨by decide,a.base,a.fund,by omega,by decide,?_⟩
  intro p _ i short
  have := far_guard39 start i short
  have h := a.base
  omega

/-- Separate two dates. The restart may precede the higher reserve,
    but then there is a long interval with three movers after it. -/
theorem dual_cost39 (start : Open39 s) (a : LaunchPair39 s k z)
    (km : k ≤ m) (many : ∀ j, k ≤ j → j < m → 2 ≤ (moves s j).card)
    (one : sole s m d) :
    2*(m:ℤ)+416 ≤ high s m ∧ 1458 ≤ high s m - (m:ℤ) ∧
    (m = 1042 ∨ 1459 ≤ high s m - (m:ℤ)) := by
  have first := launch365 start a
  have lower := seed_sole39 first km many one
  have lo := a.lo
  have hi := a.hi
  have kz := a.ord
  have later := a.later
  have chain := over_span (s:=s) (show z ≤ m by omega) 2
    (fun i e w => many i (by omega) w)
  refine ⟨by omega,?_⟩
  by_cases miss : ∃ j, z ≤ j ∧ j < m ∧ ¬active s j d
  · have bound : 625+416+1 ≤ m := by
      refine seed_miss39 (k:=z) (Y:=625) (L:=416) later (by omega) (by decide)
        ?_ (fun i q e => many i (by omega) e) one miss
      intro p _ i short
      have := far_guard39 start i short
      omega
    omega
  obtain ⟨u0,ku0,u0m,⟨w,eq,off⟩,_⟩ := latest_miss39 km one (a.fund d)
  have lost : ∃ r, k ≤ r ∧ r < m ∧ ¬active s r d := ⟨w,by omega,by omega,off⟩
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,cost⟩ :=
    seed_extract39 (by have := a.base; omega : 2*(k:ℤ) ≤ high s k) lost many one
  obtain ⟨_,l,_,cap,lim,far⟩ := first
  have price := seed_pair39 l cap lim far one ku uv vm kick run ne aj ad pair cost
  have rise := over_span (s:=s) vm 2 (fun r h e => many r (by omega) e)
  have fin := run_end39 (uv.trans vm) kick run one
  obtain ⟨r,eq',h⟩ := kick
  have small : r < z := lt_of_not_ge (fun ge => miss ⟨r,ge,by omega,h⟩)
  omega

theorem conditional1460 (start : Open39 s) (stop : Contained (play s m)) :
    1460 ≤ (rim (burn s m)).card := by
  obtain ⟨k,z,a⟩ := launch_pair39 start
  have e : moves s (m+k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i mi
    exact quiet stop (by omega) i (mem_filter.mp mi).2
  obtain ⟨n,kn,_,many,d,one⟩ := seed_single39 (launch365 start a)
    (by omega : k ≤ m+k) (by rw [e];decide)
  have q := dual_cost39 start a kn many one
  have f := final_cost stop one
  have x := total_bound s n
  unfold need at f
  omega

#print axioms dual_cost39
#print axioms conditional1460
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Harvest39.lean

```lean
import Dual39
import Area
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k z n m : ℕ}

theorem after39 (h : 1458 ≤ high s m - (m:ℤ)) (mn : m ≤ n) (cap : n ≤ 1042) :
    1458 ≤ high s n - (n:ℤ) := by
  induction n,mn using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    have lo := ih (by omega)
    have g := (advance_quota (s:=s) (n:=j) (q:=1) (by omega) (by decide)).2
    omega

theorem floor416 (start : Open39 s) (a : LaunchPair39 s k z) (lo : z ≤ n) (cap : n ≤ 1042) :
    2*(n:ℤ)+416 ≤ high s n := by
  have kz := a.ord
  by_cases someFew : ∃ j, k ≤ j ∧ j < n ∧ (moves s j).card < 2
  · obtain ⟨j,kj,jn,f⟩ := someFew
    obtain ⟨m,km,mj,many,d,one⟩ := seed_single39 (launch365 start a) kj f
    have h := (dual_cost39 start a km many one).2.1
    have := after39 h (by omega : m ≤ n) cap
    omega
  have h := a.later
  have := over_span (s:=s) lo 2 (fun j l u => le_of_not_gt (fun f => someFew ⟨j,by omega,u,f⟩))
  omega

def rise39 (j : ℕ) := if j < 263 then 0 else (j+53)/2

theorem mid39 (start : Open39 s) (a : LaunchPair39 s k z)
    (lo : 263 ≤ n) (cap : n ≤ 365) :
    22657 + ∑ j ∈ range n, rise39 j ≤ (burn s n).card := by
  induction n,lo using Nat.le_induction with
  | base =>
    rw [show ∑ j ∈ range 263, rise39 j = 0 from sum_eq_zero (fun j h => if_pos (mem_range.mp h)), Nat.add_zero]
    exact early263 start.1 start.2
  | succ j hj ih =>
    have lo := ih (by omega)
    have hh : 3*(j:ℤ)+51 ≤ high s j := by
      by_cases e : z ≤ j
      · have := floor416 start a e (by omega)
        omega
      have h := high_three_window s 64 j (by omega) (fun i _ h => a.moves3 i (by omega))
      have := start.2
      omega
    have h := (advance_quota (s:=s) (n:=j) (q:=(j+53)/2) (by omega) (by omega)).1
    rw [sum_range_succ, show rise39 j = (j+53)/2 by unfold rise39;rw [if_neg (by omega)]]
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem plateau39 (start : Open39 s) (a : LaunchPair39 s k z)
    (lo : 365 ≤ n) (cap : n ≤ 1042) :
    41323 + 209*(n-365) ≤ (burn s n).card := by
  induction n,lo using Nat.le_induction with
  | base =>
    have r := mid39 start a (by decide : 263 ≤ 365) le_rfl
    have t : 22657 + ∑ j ∈ range 365, rise39 j = 41323 := by decide
    omega
  | succ j hj ih =>
    have lo := ih (by omega)
    have hh := floor416 start a (by have := a.hi;omega : z ≤ j) (by omega)
    have h := (advance_quota (s:=s) (n:=j) (q:=209) (by omega) (by decide)).1
    omega

theorem conditional226288 (start : Open39 s) : 226288 ≤ (burn s 1458).card := by
  obtain ⟨k,z,a⟩ := launch_pair39 start
  have h := plateau39 start a (by decide : 365 ≤ 1042) le_rfl
  have hh := floor416 start a (by have := a.hi;omega : z ≤ 1042) le_rfl
  have tail := taper (s:=s) (n:=1042) 208 (by omega)
  rw [show 1042+2*208 = 1458 by decide] at tail
  omega

#print axioms conditional226288
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```
