# A short first-deficit window for bounded containment on the honeycomb

Partial Lean proof by jamesl34j with Codex GPT-6 for [one firefighter per turn](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

For the model use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). One origin burns at date zero. Each turn protects at most one site before the simultaneous spread. Wasted requests and advance placements are allowed. Date $t$ precedes turn $t+1$.

Suppose the fire is contained with outer boundary size $R$ at most $K$. Let $X(j)$ be the sum of the six maxima of the ordinary signed coordinates at date $j$. There is a first date $y$ with $X(y)<2y$. The main conclusion for the actual strategy is

$$
  14\le y\le\left\lfloor\frac{2K+49}{23}\right\rfloor.
$$

With the smallest boundary size not excluded by [desk 21937](https://github.com/jamesl34j/left-to-solve-biology/blob/be9b41f81f13e2a0430eeae38a20a0d31bc5e015/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-21.md), namely 766, this gives **14 through 68**. Even at the latest such date, the first index with fewer than three adjusted height advances is confined to **133, 134 or 135**, and the movers there are adjacent. The two clocks differ. Ordinary coordinate gains occur on alternating signs while adjusted heights can rise on either parity.

These tests can reject a prefix before exploring the full play. They are necessary conditions only. There is no assertion that a prefix passes the tests or extends to containment.

## More details of the test

Take $y=t+2$. Use $C$ for global credit at $t$ and $B$ for the count of intervening 3,1 blocks after the last surplus loss as in [desk 21953](https://github.com/jamesl34j/left-to-solve-biology/blob/533735c4cdc70c2f338586961ef4bbf00eb9ba63/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-23.md). The theorem `search68` gives the crossing, final drop, terminal pair run, centered geometry and

$$
  184B + 138C \le 2K + 141 .
$$

For $K=766$ we have $C\ge3$ and hence $B\le6$. The theorem `last68` handles the endpoint $y=68$. For the longer horizon, `window67` shows the final burned set has already been reached by $3K-580$. It includes an intermediate deadline strengthened by `early67`. For an observed dense prefix with at least three adjusted height advances per step up to but excluding $k$, where $t+3\le k\le3t-5$, `length67` improves the test to

$$
  7k+9t\le2R+10 .
$$

## From ordinary gains to a long interval with three adjusted movers

Let $H$ be the sum of the six adjusted heights and $W_i$ the sum for an opposite pair. At the first deficit the preceding steps have two ordinary gains followed by one. At $t+1$, the elementary lower bound on each adjusted height gets an extra unit for each ordinary gainer. Thus $H(t+1)\ge4t+2$. At least three directions persist on steps $t+1,t+2$, so $H(t+3)\ge4t+8$. In fact $W_i(t+3)\ge t+1$ for every axis. Use the width floor at $t+1$ and $t+2$, observing that the three centered directions advance on all three axes at step $t+1$.

The key step is `paid67`. If the only movers at date $n$ are an adjacent pair that has advanced continuously since date $k$, then $X(k)<2k$. Indeed, project the whole front along the third axis. Its size is at most the ordinary width of this axis plus one. The credit lower bound of three and at most $n+1$ exposed guards imply that the other two ordinary widths sum to at most $n-1$. They have grown by at least $n-k$ because the two movers have opposite signs. The third width was at most $k$ at date $k$.

At a first step with fewer than three adjusted movers the pair must be adjacent by `first_adjacent39`. Up to step $2t$, `continuous_free39` forces both to have advanced since $t+1$, since $H(t+1)-2(t+1)\ge2t$. This contradicts `paid67`. The still earlier steps are covered by `shared_three50`. Therefore at least three adjusted movers occur on **every step through $2t$ inclusive**.

On a dense prefix as above we have $H(k)\ge3k+t-1$ and $2W_i(k)\ge k+t-5$. For the second inequality either the axis grows, or the two projected strips on that idle axis must accommodate the whole front. In the latter case use `double_strip` and $H\le2X+3$ at the preceding date.

## Converting height surplus to a final boundary

Here is the reason for the factor four in `save66`. Write $A=H(k)-2k$. Assume $A\ge1$, $H(k)+W_i(k)+1\ge4k$, the no-lag inequality in that theorem on every direction, and $W_i(k)\ge k-2+w$ for some integer $w\le5$. We prove $R\ge4A+w$.

Take the first later singleton adjusted mover $d$ at $m$, and the start $u>k$ of its final uninterrupted run. Let $v$ be the first step of the run with only two adjusted movers, with companion $j$. Write $S=H(v)-2v$, $L=S+u-v$. Then $S\ge L\ge A$. The run price and final credit bound imply $R\ge P+3$ where $P=2S+u=v+S+L$.

Suppose $P<4A+w-3$. If the run of $j$ started at $p>k$, take the first step $z\ge p$ through $v$ with fewer than three movers. Then $z>A$ by continuity, while $z-p\le S-A$ and $p+1\le v-L$. These imply $P\ge4A+2$, a contradiction. Thus $j$ has advanced continuously from $k$. A separated pair violates the no-lag inequality. For an adjacent pair the late constraints give $2L+W_j(v)\le2v+1$. But $W_j(v)\ge v-2+w$, forcing $P\ge4A+w-3$.

Apply this with $w=\lfloor(t-k-1)/2\rfloor$. The no-lag condition comes from the dense prefix, and $k\le3t-5$ gives the other hypotheses. This proves `length67`. Substituting $k=2t+1$ gives $23y\le2R+49$. Small indices are covered by the independent bound $R\ge766$.

## Dependencies

Start with the two linked notes and their dependencies, including the earlier projection, credit, opening and run arguments credited there. The proof uses the same model and no additional enumeration. All new names are in the Front namespace.

## Checking the proof

Use Lean and Mathlib 4.33.1. Extract the Lean blocks below under their headings in order. Keep the current directory and the compiled dependencies on LEAN_PATH. For each module X check the exit status and axiom reports from

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Only propext, Classical.choice and Quot.sound occur in the reported axiom lists.

## Later65.lean

```lean
import Receipt61
import BundleWidth60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n u v m : ℕ} {i j d : D}

theorem singleAfter65 (stop : Contained (play s m)) (bank : 1 ≤ excess39 s k) :
    ∃ n, k ≤ n ∧ (∀ a, k ≤ a → a < n → 2 ≤ (moves s a).card) ∧
      ∃ d, sole s n d := by
  classical
  have ex : ∃ n, k ≤ n ∧ (moves s n).card < 2 := by
    have e : moves s (m+k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i mi
      exact quiet stop (by omega) i (mem_filter.mp mi).2
    exact ⟨m+k,by omega,by rw [e]; decide⟩
  let n := Nat.find ex
  obtain ⟨tn,small⟩ : k ≤ n ∧ (moves s n).card < 2 := Nat.find_spec ex
  have many : ∀ a, k ≤ a → a < n → 2 ≤ (moves s a).card :=
    fun i hi h' => le_of_not_gt fun e => Nat.find_min ex h' ⟨hi,e⟩
  have g := over_span (s:=s) tn 2 many
  unfold excess39 at bank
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


theorem pairAfter65 (kn : k ≤ m) (bank : 1 ≤ excess39 s k)
    (fund : 4*(k:ℤ) ≤ high s k + span s k d + 1)
    (many : ∀ a, k ≤ a → a < m → 2 ≤ (moves s a).card) (one : sole s m d) :
    ∃ u v j, k < u ∧ u ≤ v ∧ v ≤ m ∧ (∃ r, u=r+1 ∧ ¬active s r d) ∧
      (∀ r, u ≤ r → r < m → active s r d) ∧ j ≠ d ∧ active s v j ∧ active s v d ∧
      (∀ i, active s v i → i=j ∨ i=d) ∧ excess39 s k + 3*(v:ℤ) ≤ high s v + u ∧
      (∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card) := by
  classical
  obtain ⟨u,ku,um,kick,run⟩ := latest_miss39 kn one fund
  have priced := over_span (s:=s) ku.le 2 (fun a l h => many a l (h.trans_le um))
  unfold excess39 at bank ⊢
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


  have lt : v < m := by
    by_contra! ve
    have len := run_end39 um kick run one
    rw [show v=m by omega] at grows
    omega
  have card : (moves s v).card = 2 := by have := many v (by omega) lt; omega
  have dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card :=
    fun r a b => le_of_not_gt fun z => Nat.find_min ex b ⟨a,z⟩
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp card
  have iff (x : D) : active s v x ↔ x = i ∨ x = j := by
    have h : x ∈ moves s v ↔ active s v x := by simp [moves]
    rw [←h,eq]
    simp
  rcases (iff d).mp active' with rfl|rfl
  · exact ⟨u,v,j,by omega,uv,vm,kick,run,ne.symm,(iff _).mpr (Or.inr rfl),active',
      fun x h => ((iff x).mp h).symm,by omega,dense⟩
  · exact ⟨u,v,i,by omega,uv,vm,kick,run,ne,(iff _).mpr (Or.inl rfl),active',
      fun x h => (iff x).mp h,by omega,dense⟩

#print axioms singleAfter65
#print axioms pairAfter65
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rim66.lean

```lean
import Later65

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n u v k m : ℕ} {j d : D}

theorem stays66
    (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (act : active s v j)
    (bound : (lastIdle s v j:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u)
    (low : excess39 s n + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < 4*excess39 s n+2) :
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
  have far : excess39 s n < (y:ℤ) := by
    by_contra! early
    have js := continuous_free39 (n:=n) (v:=y)
      (fun i l e => two i l (by omega)) early small jy
    obtain ⟨k,e,bad⟩ := last_idle_step39 s v j (by omega)
    exact bad (js k (by omega) (by unfold p at py; omega))
  change (p:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u at bound
  unfold excess39 at low budget far
  omega

set_option maxHeartbeats 1200000 in
theorem save66 (stop : Contained (play s n)) {w : ℤ} (cut : w ≤ 5)
    (bank : 1 ≤ excess39 s k)
    (full : ∀ i, 4*(k:ℤ) ≤ high s k + span s k i + 1)
    (free : ∀ i, (k:ℤ) < H s k i + back s k i + 1)
    (wide : ∀ i, (k:ℤ)-2+w ≤ span s k i) :
    4*excess39 s k + w ≤ (rim (burn s n)).card := by
  obtain ⟨m,km,many,d,one⟩ := singleAfter65 stop bank
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,_⟩ :=
    pairAfter65 km bank (full d) many one
  have out := receipt54 stop m
  have gain := over_span (s:=s) vm 2 (fun i l e => many i (by omega) e)
  have last := run_end39 (uv.trans vm) kick run one
  suffices 4*excess39 s k + w - 3 ≤ 2*(high s v - 2*(v:ℤ)) + u by omega
  by_contra! budget
  have lt : v < m := by
    by_contra! bad
    have e : v=m := by omega
    subst v
    omega
  have eq : (moves s v).card = 2 := by
    have e : moves s v = {j,d} := by
      ext x
      simp only [moves,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      exact ⟨pair x,fun h => h.elim (fun e => e.symm ▸ aj) (fun e => e.symm ▸ ad)⟩
    rw [e,card_pair ne]
  have bill := both_runs39 uv vm kick run ne pair
  have bound := stays66 (u:=u) (n:=k)
    (fun i l e => many i l (by omega)) (by omega) aj (by omega) big (by omega)
  have jr : ∀ t, k ≤ t → t < v → active s t j :=
    fun t l e => (idle_bounds s v j).2.2 t (bound.trans l) e
  have wg := wide j
  have sep : ¬separated39 j d := by
    intro bad
    have b := old_lag39 (r:=k) ne aj pair bad (ku.le.trans uv) ku.le uv jr (Or.inr kick)
    exact (not_le_of_gt (free j)) b
  obtain ⟨c,side⟩ : ∃ c, sides j d c := by
    rcases positions j d ne with e|e|e|⟨e,_⟩
    · exact (sep (Or.inl e)).elim
    · exact ⟨right j,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨left j,Or.inr ⟨by rw [e];fin_cases d <;> decide,rfl⟩⟩
    exact (sep (Or.inr e)).elim
  let L := (high s v + u - 3*(v:ℤ)).toNat
  have leq : (L:ℤ)=high s v + u - 3*(v:ℤ) := by unfold L;omega
  obtain ⟨a,_,_⟩ := late_constraints39 (L:=L) one uv vm kick run ne aj ad pair (by omega) side
  have h := height_run (ku.le.trans uv) jr
  have j' := height_mono s (opp j) (ku.le.trans uv)
  unfold span at wg a
  omega

theorem guard66 (stop : Contained (play s n)) {w : ℤ} (cut : w ≤ 5)
    (bank : 1 ≤ excess39 s k)
    (full : ∀ i, 4*(k:ℤ) + 3 ≤ high s k + span s k i)
    (wide : ∀ i, (k:ℤ)-2+w ≤ span s k i) :
    4*excess39 s k + w ≤ (rim (burn s n)).card := by
  apply save66 stop cut bank (fun i => by have := full i; omega) _ wide
  intro j
  have fj := full j
  have f := strip_fund39 s k j
  have h := tension_lag39 s k j
  have z : 0 ≤ bonus j := by unfold bonus;split <;> simp
  omega

#print axioms save66
#print axioms stays66
#print axioms guard66
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Arrival65.lean

```lean
import Receipt65
import Package62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t k : ℕ}

/-- Each gaining coordinate pays an extra unit over its elementary
height floor. -/
theorem gainFloor65 (s : Strategy) (t : ℕ) :
    2*mass s t univ + (plus s t univ).card ≤ high s t + 3 := by
  classical
  have a (i : D) : 2*M s t i + (if i ∈ plus s t univ then (1:ℤ) else 0)
      ≤ H s t i + bonus i := by
    split
    · next h =>
        obtain ⟨m,d⟩ := range_step49.mp h
        have z := active_mass (mem_filter.mp m).2
        have b : bonus i=0 ∨ bonus i=1 := by unfold bonus;split <;> simp
        rcases b with e|e <;> rw [e] at d z ⊢ <;> omega
    have e : 2*M s t i - bonus i ≤ H s t i := short_step s t i
    omega
  have u := sum_le_sum (s:=(univ:Finset D)) (fun i _ => a i)
  rw [sum_add_distrib,←mul_sum,sum_add_distrib] at u
  have e : ∑ i : D, bonus i = 3 := by decide
  have r : (∑ i : D, if i ∈ plus s t univ then (1:ℤ) else 0) = (plus s t univ).card := by
    rw [←sum_filter]
    simp
  rw [r,e] at u
  exact u

theorem spanFloor65 (prior : before60 s k) (i : D) : (k:ℤ)-2 ≤ span s k i := by
  have a := width_floor60 prior i
  have b : 2*M s k i - bonus i ≤ H s k i := short_step s k i
  have c : 2*M s k (opp i) - bonus (opp i) ≤ H s k (opp i) := short_step s k (opp i)
  have e : bonus i + bonus (opp i) = 1 := by fin_cases i <;> decide
  unfold span
  unfold breadth50 at a
  omega

theorem arrival65 (prior : before60 s (t+2)) (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    4*((t:ℤ)+2)-3 ≤ high s (t+2) ∧ 4*((t:ℤ)+2) ≤ high s (t+3) := by
  have mid := prior (t+1) (by omega)
  obtain ⟨_,_,_,one,_⟩ := first_dip50 (prior t (by omega)) (by omega) dip
  have z := gainFloor65 s (t+1)
  have x := shared_three50 (t:=t+1) (s:=s) (Or.inl mid)
  have l : persistent50 s (t+1) (t+2) ⊆ moves s (t+1) :=
    fun _ h => (mem_filter.mp h).2 _ le_rfl (by omega)
  have r : persistent50 s (t+1) (t+2) ⊆ moves s (t+2) :=
    fun _ h => (mem_filter.mp h).2 _ (by omega) le_rfl
  have w := card_le_card l
  have u := card_le_card r
  change 3 ≤ (persistent50 s (t+1) (t+2)).card at x
  have v : high s (t+2) = high s (t+1) + (moves s (t+1)).card := high_step s (t+1)
  have a : high s (t+3) = high s (t+2) + (moves s (t+2)).card := high_step s (t+2)
  omega

#print axioms gainFloor65
#print axioms spanFloor65
#print axioms arrival65
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Deadline66.lean

```lean
import Rim66
import Arrival65

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t k : ℕ}

theorem spanExact66 (prior : before60 s k) (i : D) :
    2*((k:ℤ)/2)-1 ≤ span s k i := by
  have a := width_floor60 prior i
  have b : 2*M s k i - bonus i ≤ H s k i := short_step s k i
  have c : 2*M s k (opp i) - bonus (opp i) ≤ H s k (opp i) := short_step s k (opp i)
  have e : bonus i + bonus (opp i) = 1 := by fin_cases i <;> decide
  unfold span
  unfold breadth50 at a
  omega

theorem axes66 (prior : before60 s (t+2)) (dip : mass s (t+2) univ < 2*((t:ℤ)+2))
    (i : D) : (t:ℤ)+1 ≤ span s (t+3) i := by
  obtain ⟨a,h⟩ := dip_center60 prior dip
  have set := latest_three60 h (by have := prior (t+1) (by omega);omega)
  have on (j : D) (m : j ∈ ({a,left a,right a} : Finset D)) :
      H s (t+1) j < H s (t+2) j := by
    rw [←set] at m
    exact (mem_filter.mp ((mem_filter.mp m).2 (t+1) (by omega) le_rfl)).2
  have axis : i ∈ ({a,left a,right a} : Finset D) ∨
      opp i ∈ ({a,left a,right a} : Finset D) := by fin_cases a <;> fin_cases i <;> decide
  have grew : span s (t+1) i < span s (t+2) i := by
    have b := height_mono s i (show t+1 ≤ t+2 by omega)
    have c := height_mono s (opp i) (show t+1 ≤ t+2 by omega)
    unfold span
    rcases axis with w|w
    · have := on _ w; omega
    · have := on _ w; omega
  have f := spanExact66 (s:=s) (k:=t+1) (fun k l => prior k (by omega)) i
  have g := spanExact66 prior i
  have z := span_mono s i (show t+2 ≤ t+3 by omega)
  omega

/-- In any containing play the date of the first ordinary deficit
has a linear upper bound in terms of the final outer boundary. -/
theorem deadline66 (stop : Contained (play s n)) (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    8*(t+2) ≤ (rim (burn s n)).card + 8 := by
  have tall := (arrival65 prior dip).2
  have lo := Align.guards766 stop
  by_cases early : t < 6
  · omega
  have wide := axes66 prior dip
  have z := guard66 (k:=t+3) (w:=0) stop (by decide)
    (by unfold excess39;omega)
    (fun i => by have := wide i;omega)
    (fun i => by have := wide i;omega)
  unfold excess39 at z
  omega

#print axioms spanExact66
#print axioms axes66
#print axioms deadline66
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Straight67.lean

```lean
import Deadline66

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t k : ℕ} {i : D}

theorem straight67 {j : D} (ai : active s n i) (aj : active s n j)
    (same : bonus i + bonus j = 1) (kn : k ≤ n)
    (ri : ∀ u, k ≤ u → u < n → active s u i)
    (rj : ∀ u, k ≤ u → u < n → active s u j) :
    M s k i + M s k j + (n:ℤ) = M s n i + M s n j + (k:ℤ) := by
  have mi := active_mass ai
  have mj := active_mass aj
  rcases kn.eq_or_lt with e|e
  · subst k; rfl
  have ui := active_mass (ri k le_rfl e)
  have uj := active_mass (rj k le_rfl e)
  have f := height_run kn ri
  have g := height_run kn rj
  have z : bonus i=0 ∨ bonus i=1 := by unfold bonus;split <;> simp
  rcases z with h|h
  · have hy : bonus j=1 := by omega
    rw [h] at mi ui
    rw [hy] at mj uj
    omega
  have hy : bonus j=0 := by omega
  rw [h] at mi ui
  rw [hy] at mj uj
  omega

/-- A pair that has advanced together ever since date k cannot be
the whole moving front if ordinary mass met its target at k. -/
theorem paid67 (pair : moves s n = {i,left i}) (kn : k ≤ n)
    (ri : ∀ u, k ≤ u → u < n → active s u i)
    (rj : ∀ u, k ≤ u → u < n → active s u (left i)) :
    mass s k univ < 2*(k:ℤ) := by
  have f (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,pair];simp
  have eq : front s n {i,left i} = front s n univ := by
    apply restricted (subset_univ _)
    intro j _ h
    simpa using (f j).mp h
  have ne : right i ≠ i ∧ right i ≠ left i ∧
      opp (right i) ≠ i ∧ opp (right i) ≠ left i := by fin_cases i <;> decide
  have off : ¬active s n (right i) := fun g => ((f _).mp g).elim ne.1 ne.2.1
  have idle : ¬active s n (opp (right i)) :=
    fun g => ((f _).mp g).elim ne.2.2.1 ne.2.2.2
  have h : sides i (left i) (right i) := Or.inl ⟨rfl,rfl⟩
  have cap := proj_card s n h
  rw [eq,stationary off,stationary idle] at cap
  have m := straight67 ((f i).mpr (Or.inl rfl)) ((f _).mpr (Or.inr rfl))
    (by fin_cases i <;> decide) kn ri rj
  have a : M s k (opp i) ≤ M s n (opp i) := peak_mono _ _ kn
  have b : M s k (opp (left i)) ≤ M s n (opp (left i)) := peak_mono _ _ kn
  have c := travel_cap60 s k (right i)
  have d := travel_cap60 s k (opp (right i))
  have sign : bonus (right i) + bonus (opp (right i)) = 1 := by fin_cases i <;> decide
  have cre : 3 ≤ credit s n univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le _))
  have used := seen_le s n
  unfold credit at cre
  rw [side_mass s n h] at cre
  rw [side_mass s k h]
  omega

#print axioms straight67
#print axioms paid67
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Dense67.lean

```lean
import Straight67

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t k : ℕ}

theorem dense67 (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    ∀ k ≤ 2*t, 3 ≤ (moves s k).card := by
  have mid := prior (t+1) (by omega)
  have z := gainFloor65 s (t+1)
  obtain ⟨_,_,_,one,_⟩ := first_dip50 (prior t (by omega)) (by omega) dip
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ub
    have many : ∀ r < k, 3 ≤ (moves s r).card := fun r l => ih r l (by omega)
    by_contra! small
    have tk : t+1 ≤ k := by
      by_contra! lt
      have h := shared_three50 (s:=s) (t:=k) (Or.inl (prior k (by omega)))
      have sub : persistent50 s k (k+1) ⊆ moves s k :=
        fun _ m => (mem_filter.mp m).2 _ le_rfl (by omega)
      have := card_le_card sub
      omega
    obtain ⟨i,eq⟩ := first_adjacent39 s k many small
    have run (j : D) (m : j ∈ ({i,left i} : Finset D)) :
        ∀ r, t+1 ≤ r → r < k → active s r j := by
      rw [←eq] at m
      exact continuous_free39 (n:=t+1) (v:=k)
        (fun r _ l => le_trans (by decide) (many r l))
        (by unfold excess39;omega) small (mem_filter.mp m).2
    exact (not_lt_of_ge mid) (paid67 eq tk (run i (by simp)) (run _ (by simp)))

#print axioms dense67
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Window66.lean

```lean
import Dense67
import StaleHistory65
import Volume62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r p K : ℕ}

/-- The first deficit at date y=t+2 forces a final boundary
of at least 11y-20, even without normalizing the strategy. -/
theorem deadline67 (stop : Contained (play s n)) (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    11*t+2 ≤ (rim (burn s n)).card := by
  have lo := Align.guards766 stop
  by_cases early : t < 2
  · omega
  have dense := dense67 prior dip
  have many : ∀ k < 2*t+1, 3 ≤ (moves s k).card := fun k l => dense k (by omega)
  have a := (arrival65 prior dip).2
  have inc := high_three_window s (t+3) (2*t+1) (by omega) (fun i _ e => many i e)
  have wide (i : D) : (t:ℤ)+1 ≤ span s (2*t+1) i :=
    (axes66 prior dip i).trans (span_mono s i (by omega))
  have z := save66 (k:=2*t+1) (w:=2-(t:ℤ)) stop (by omega)
    (by unfold excess39;omega)
    (fun i => by have := wide i;omega)
    (fun i => dense_no_lag39 s i many)
    (fun i => by have := wide i;omega)
  unfold excess39 at z
  omega

/-- Count exceptional pairs, credit, and newly burned old-line points
in the same actual play. -/
theorem costs67 (stop : Contained (play s n)) (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) (u : FinalDrop64 s t p r) :
    88*((bursts64 s t r (t+1)).card:ℤ)+66*credit s t univ-64 ≤
        (rim (burn s n)).card ∧
    ∀ U : ℕ → Finset V, stale_sets65 s t U →
      88*((bursts64 s t r (t+1)).card:ℤ)+66*(∑ j ∈ range t, ((U j).card : ℤ))+134 ≤
        (rim (burn s n)).card := by
  obtain ⟨a,h⟩ := dip_center60 prior dip
  have y := deadline67 stop prior dip
  have b := (total_time65 h prior u).1
  refine ⟨by omega,?_⟩
  intro U g
  have f := stale_history65 U g
  omega

/-- Necessary tests on two different time intervals. The short interval
concerns the first deficit. The longer interval reaches containment. -/
theorem window67 (stop : Contained (play s n)) (budget : (rim (burn s n)).card ≤ K) :
    Contained (play s (3*K-580)) ∧ burn s (3*K-580) = burn s n ∧
    ∃ t p r q a, t+2 ≤ n ∧ t+2 ≤ (K+20)/11 ∧
      before60 s (t+2) ∧ mass s (t+2) univ < 2*((t:ℤ)+2) ∧
      Fork60 s t a (left a) (right a) (opp a) ∧
      Cross61 s t p ∧ FinalDrop64 s t p r ∧ Tail63 s t p q ∧
      (∀ k ≤ 2*t, 3 ≤ (moves s k).card) ∧
      88*((bursts64 s t r (t+1)).card:ℤ)+66*credit s t univ-64 ≤ K := by
  obtain ⟨c,e⟩ := Align.horizon580 stop budget
  obtain ⟨t,p,r,q,tn,prior,dip,w,u,z,_⟩ := containment_trace65 stop
  obtain ⟨a,h⟩ := dip_center60 prior dip
  have d := deadline67 stop prior dip
  have y := (costs67 stop prior dip u).1
  exact ⟨c,e,t,p,r,q,a,tn,by omega,prior,dip,h,w,u,z,dense67 prior dip,by omega⟩

theorem cap766 (stop : Contained (play s n)) (budget : (rim (burn s n)).card ≤ 766) :
    ∃ t p r, 14 ≤ t+2 ∧ t+2 ≤ 71 ∧
      before60 s (t+2) ∧ mass s (t+2) univ < 2*((t:ℤ)+2) ∧
      FinalDrop64 s t p r ∧ (bursts64 s t r (t+1)).card ≤ 7 ∧
      credit s t univ ≤ 12 ∧
      ∀ U : ℕ → Finset V, stale_sets65 s t U →
        (∑ j ∈ range t, ((U j).card : ℤ)) ≤ 9 := by
  obtain ⟨t,p,r,q,_,prior,dip,_,u,_,l,_⟩ := containment_trace65 stop
  have c : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le _))
  have d := deadline67 stop prior dip
  obtain ⟨a,b⟩ := costs67 stop prior dip u
  refine ⟨t,p,r,by omega,by omega,prior,dip,u,by omega,by omega,?_⟩
  intro U g
  have := b U g
  omega

#print axioms deadline67
#print axioms costs67
#print axioms window67
#print axioms cap766
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Strips67.lean

```lean
import Window66

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t k : ℕ}

/-- In a dense height interval, an idle axis must accommodate both
projected strips. On any other step its span increases. -/
theorem strips67 (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2))
    (start : t+3 ≤ k) (dense : ∀ r < k, 3 ≤ (moves s r).card)
    (i : D) : (k:ℤ)+t-5 ≤ 2*span s k i := by
  induction k,start using Nat.le_induction with
  | base => have := axes66 prior dip i; omega
  | succ j hj ih =>
    have prev := ih (fun r l => dense r (by omega))
    have a := height_mono s i (show j ≤ j+1 by omega)
    have b := height_mono s (opp i) (show j ≤ j+1 by omega)
    by_cases f : active s j i
    · unfold active at f
      unfold span at prev ⊢
      omega
    by_cases g : active s j (opp i)
    · unfold active at g
      unfold span at prev ⊢
      omega
    have low := (arrival65 prior dip).2
    have h := high_three_window s (t+3) j hj (fun r _ e => dense r (by omega))
    have cap := (double_strip f g).2
    have mass' := total_bound s j
    have step := span_mono s i (show j ≤ j+1 by omega)
    omega

/-- Any continuation with at least three height moves per step
through k-1 increases the lower bound further, up to k=3t-5. -/
theorem length67 (stop : Contained (play s n)) (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2))
    (start : t+3 ≤ k) (last : k+5 ≤ 3*t)
    (dense : ∀ r < k, 3 ≤ (moves s r).card) :
    7*k+9*t ≤ 2*(rim (burn s n)).card+10 := by
  have low := (arrival65 prior dip).2
  have inc := high_three_window s (t+3) k start (fun r _ e => dense r e)
  have wd := strips67 prior dip start dense
  have z := save66 (k:=k) (w:=((t:ℤ)-k-1)/2) stop (by omega)
    (by unfold excess39;omega)
    (fun i => by have := wd i;omega)
    (fun i => dense_no_lag39 s i dense)
    (fun i => by have := wd i;omega)
  unfold excess39 at z
  omega

theorem early67 (stop : Contained (play s n)) (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    23*(t+2) ≤ 2*(rim (burn s n)).card+49 := by
  by_cases small : t < 6
  · have := Align.guards766 stop;omega
  have z := length67 (k:=2*t+1) stop prior dip (by omega) (by omega)
    (fun r h => dense67 prior dip r (by omega))
  omega

#print axioms strips67
#print axioms length67
#print axioms early67
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Search68.lean

```lean
import Strips67

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n K : ℕ}

/-- At the last possible first-deficit date for budget 766, the
first step with fewer than three height moves has just three options. -/
theorem last68 (stop : Contained (play s n)) (budget : (rim (burn s n)).card ≤ 766)
    (prior : before60 s 68) (dip : mass s 68 univ < 136) :
    ∃ j i, 133 ≤ j ∧ j ≤ 135 ∧ (∀ k < j, 3 ≤ (moves s k).card) ∧
      moves s j = {i,left i} := by
  classical
  have ex : ∃ j, j < 136 ∧ (moves s j).card < 3 := by
    by_contra! all'
    have z := length67 (t:=66) (k:=136) stop prior (by change mass s 68 univ < 136; exact dip)
      (by decide) (by decide) all'
    omega
  let j := Nat.find ex
  obtain ⟨h,e⟩ : j < 136 ∧ (moves s j).card < 3 := Nat.find_spec ex
  have dense : ∀ k < j, 3 ≤ (moves s k).card :=
    fun k l => le_of_not_gt fun f => Nat.find_min ex l ⟨by omega,f⟩
  have lo : 133 ≤ j := by
    by_contra! early
    have := dense67 (t:=66) prior (by change mass s 68 univ < 136; exact dip) j (by omega)
    omega
  obtain ⟨i,m⟩ := first_adjacent39 s j dense e
  exact ⟨j,i,lo,by omega,dense,m⟩

theorem search68 (stop : Contained (play s n)) (budget : (rim (burn s n)).card ≤ K) :
    ∃ t p r q a, 14 ≤ t+2 ∧ t+2 ≤ (2*K+49)/23 ∧ t+2 ≤ n ∧
      before60 s (t+2) ∧ mass s (t+2) univ < 2*((t:ℤ)+2) ∧
      Fork60 s t a (left a) (right a) (opp a) ∧
      Cross61 s t p ∧ FinalDrop64 s t p r ∧ Tail63 s t p q ∧
      (∀ k ≤ 2*t, 3 ≤ (moves s k).card) ∧
      184*((bursts64 s t r (t+1)).card:ℤ)+138*credit s t univ ≤ 2*K+141 := by
  obtain ⟨_,_,t,p,r,q,a,tn,_,prior,dip,h,w,u,z,d,_⟩ := window67 stop budget
  have x := early67 stop prior dip
  have b := (total_time65 h prior u).1
  have c : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le _))
  exact ⟨t,p,r,q,a,by omega,by omega,tn,prior,dip,h,w,u,z,d,by omega⟩

#print axioms last68
#print axioms search68
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```
