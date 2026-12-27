# Any containment on the honeycomb needs at least 737 protections

Partial Lean proof by jamesl34j with Codex GPT-6 for [one firefighter per turn](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The existence question remains open.

For the model use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). One origin burns at date zero. Each turn protects at most one site before the simultaneous spread. Wasted requests and advance placements are allowed. Date $t$ precedes turn $t+1$.

If a strategy succeeds on date $m$, the final burned set has **at least 737 exterior neighbors**, each necessarily protected, and $m\ge737$. This improves the [681 bound, desk 21911](https://github.com/jamesl34j/left-to-solve-biology/blob/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md). The direct statements are Align.guards737 and Align.date737, with names relative to Bio.hexagonal_grid_firefighter_one_per_turn.

The new step is to count how much a missing direction can advance before the first return to a pair. This gives a price for a restart on an arbitrary interval. A separate early estimate then makes it strong enough to rule out a cheap first singleton.

## Improving the first pair bound to 170

The notation is as in Calendar52. The first split is at date $t$, with $a,b,-a$ advancing and cyclic order $a,b,-c,-a,-b,c$. The last runs of $-a,a$ started at dates $N<U$ respectively. Write $h_i$ for directional heights, $H=\sum_i h_i$, $w_i=h_i+h_{-i}$, $q=H-3t$, $Q=H-2t$, $Z_i=2Q-w_i+1$, and $g=q(U)-q(N)$. As before use an aligned representative reaching the prefix certificate.

### Sharper estimates between the restarts

In Middle60, take the first date $x\in[N,U)$ with just three advances. If none exists then $U-N\le g$. Otherwise $x-N\le g$.

* For the alternating triple $b,c,-a$, charge each isolated side separately. With $S=\{a,-b,-c,b\}$, $-a$'s missed turn at $N-1$ gives $\sum_{i\in S}M_i(x)+M_{-a}(N)+2\le |F_b(x)|+x$. The isolated capacity $|F_b|+M_b\le M_a+M_{-c}+\beta_b$ cancels two terms. Doubling and using the active parity of $b$ gives
  $$
    2h_b(x)+h_{-b}(x)+h_{-a}(N)+1\le 2x.
  $$
  The same holds for $c$ in place of $b$. Transport to date $N$ using uninterrupted growth of $b$, monotonicity of the other heights and the speed limit for $-c$ up to $t$.
* For the consecutive triple $b,-c,-a$, keep both forms of the row estimate, $Q(N)\le w_a(N)+g+1$ and $Q(N)\le h_a(U)+h_{-a}(N)+1$. Write $P_a=M_a(U)$, $P_{-a}=M_{-a}(N)$, and $\alpha=\beta_a$. The latter estimate and $q(N)+w_b(N)-N\ge18$ imply
  $$
    h_b(N)+2M_{-b}(t)+2P_{-a}+2P_a+2\ge 2N+18+\alpha.
  $$
  Without parity the right hand side could be smaller by one. Attaining that weaker equality would force the two height ceilings for $a$ at $U$ and $-b$ at $N$ to be tight, hence of equal parity. But tightness of the two input estimates and $h_b(N)\equiv h_{-a}(N)\equiv N\pmod 2$ force opposite parities. Combining this bill with the single $b$ capacity at the first split yields $q(t)\ge q(N)+18$.
* On the final stationary turn of $a$, bound the pair $b,-c$ and retain the entire available segment for $c$. Keeping the two pair offsets together reduces the previous allowance of seven to $3+2\alpha$, giving
  $$
  h_b(U)+2h_c(U)+h_{-c}(U)\le 3U-N+h_a(U)+h_{-b}(U)+3+2\alpha.
  $$

### Returning splits and arithmetic

Let $n$ be the first date with fewer than three advances. Its two moving directions are adjacent, $i,j$, with $i$ having the older run. Put $d$ for the other neighbour of $i$ and $r$ for the restart date of $j$. As before $R=r+q(n)\ge Z_d(t)$, and at some $v\in[t,r)$ the fire splits on the $d$ axis with $Q(v)=w_d(v)$.

The tight case of Reserve60 has $d=\pm a$, $b$ advancing continuously from $t$ to the split at $v$, and $-c$ moving at $r$. Then
$$
  h_a(v)+h_b(v)+2h_{-a}(v)+1\le v+r+h_{-c}(v).
$$
For $r\ge v+2$ the previous joint estimate suffices. When $r=v+1$, direction $-c$ is idle at $v$ and its heights and lattice maxima are unchanged at $v+1$. Its active offset at $v+1$ removes the remaining unit of slack in the joint bill at $v$. Consequently
$$
  R\ge 3q(t)+t-h_a(t)-2(t-h_b(t))+h_{-b}(t)+h_c(t)+1.
$$

The linear combinations in Prices60 include $2Z_a+2q\ge302$ and $2Z_a+4q\ge376$ at $t$. Their sum gives $2Z_a+3q\ge339$, with equality only at $q=37,\ Z_a=114$. This is impossible since $w_a(t)$ is even and $Z_a$ is odd. Calendar60 thus gets $2Z_i+3q\ge340$ on every axis, and the return estimates give
$$
  3R+h_{-i}(t)+h_{-j}(t)+t-h_d(t)+3q(t)\ge505.
$$
The sparse corner inequality gives $3(n+q(t))\ge505+3$, hence $n+q(t)\ge170$. In particular $Q(n)\ge170$. This supplies the opening with parameter 170, enough for 682 guards and 682 turns by the existing general boundary argument.

These inequalities were selected using small linear programs. Lean proves them by arithmetic from the geometric bounds and the existing prefix certificate. No optimization solver or new exhaustive prefix computation is needed for verification.

## When a direction returns to a pair

Fix $n$ with exactly two height advances, and suppose every date from $n$ through $v$ has at least two. Set $R=Q(n)$. If a direction advances on a two-mover date $v$ after missing at least once in $[n,v)$, then

$$v+Q(v)\ \ge\ 3R-n. \tag{1}$$

This assertion (Front.restart60) does not require the first-split estimates. Take the earliest such return $y$, in any direction $j$. Its run starts at $p>n$. Every intervening date from $p$ through $y-1$ has at least three advances, so $L'=Q(y)-(y-p)\ge R$. For any $x$ idle at $n$,

$$h_x(y)\le n+Q(y)-R.$$

Indeed each advance by $x$ before $y$ needs a date with at least three movers and is paid by the increase of $Q$. Let $i$ be the other mover at $y$. The last missed step of $j$ and the capacity of the front of $i$ give
$$h_i(y)\ge L'+1,\qquad h_{\ell(i)}(y)+h_{r(i)}(y)\ge 2L'.$$
At least one of these three directions was idle at $n$. Bounding that direction as above and all others by $y$ gives (1), since $Q$ never decreases here.

Two refinements are useful.

1. If the dates $u,\ldots,v-1$ are dense (at least three movers) and $L=Q(v)-(v-u)$, then $Q(k)\le L$ through date $u$. By (1), every advance of a direction idle at $n$ before $3R-n-L$ must come on a dense date. Its total height gain is at most $Q(v)-R+\max(0,v-3R+n+L)$ (Missing60).
2. If $n$ is the **first** pair on the aligned play and $B=170$, a return at $v$ satisfies
$$v+2Q(v)\ge 3B+54.\tag{2}$$
To see this, suppose the price is smaller. On the earliest return $y$, the two-run charge says $h_i$'s run starts no later than $y-L'-1$, hence before $n$. One neighbor of $i$ was idle at $n$. Keeping that side's rounding slack in the front charge gives $L'+h_i(y)-1\le h_{\ell(i)}(y)+h_{r(i)}(y)$ (Slope61). If $i$ has the older run at $n$, then $2h_i(n)+3q(n)\ge2B+2$. Use $h_i(y)=h_i(n)+y-n$ and the missing-neighbor bound. These imply $Q(y)\ge B+q(n)/2$. With (1) and $q(n)\ge36$ this proves (2). If $i$ has the younger run, its start $r$ satisfies $r+q(n)\ge109$ by the split reserve $3q(t)+1$. Combine $y\ge B+r+1$ with (1). This is Price61.

## Following the first singleton back to a pair

Use the first single moving direction $d$ at date $m$ of the normalized play. Let its run start at $u$, and let $v$ be the first two-mover date of this run, with companion $j$. As in the 681 proof, $n\le u\le v$ and $L=Q(v)-(v-u)\ge R$. We prove

$$2Q(v)+u=v+Q(v)+L\ge 4B+54=734.$$

Suppose otherwise. If $j$ had restarted at $p>n$, take the first two-mover date $y$ from $p$ on. For $v<2B$ this case was already excluded by gather40. Otherwise $p+1\le v-L$ by the two-run charge. Since $y-p\le Q(v)-R$, the assumed budget gives $y\le u$. Now $Q(y)\le L$ and $y\le p+L-R\le v-R-1$. Applying (2) gives the contradiction. Thus $j$ ran continuously from $n$. The old lag obstruction forces $d,j$ adjacent.

Write $c$ for the other neighbor of $j$. At $n$ the companion $i$ of $j$ was $d$ or $c$. Late61 treats both possibilities in each of two run orders. Here are the inequalities that distinguish the cases.

* If $j$ was older, put $x$ for its other neighbor at $n$. Transport the 505 estimate to $n$ using $r+q(n)+1\le h_j(n)$, monotonicity of heights, and the unit speed limit. This gives
$$508\le 3h_j(n)+h_{-j}(n)+h_{-i}(n)+n-h_x(n)+3q(n).$$
* If $j$ was younger, use $w_j(n)+r\ge n+48$ for its restart $r$, together with the two weighted age bounds from Charge40.
* For $i=d$, apply Missing60 to $c$. For $i=c$, use the transverse span and the growth limits on $c,d$. Combine these with late_constraints39 at $v$. The four linear contradictions are explicit in lateCost61.

The run from $v$ to $m$ now yields $H(m)-m\ge735$. The terminal bound receipt54 charges at least $H(m)-m+2$ exterior neighbors. The normalization from [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367) cannot increase the boundary, so the count holds for the original strategy.

## Checking the proof

Use Lean and Mathlib 4.33.1. Extract the Lean blocks below under their headings in order. Keep the current directory and the compiled dependencies on LEAN_PATH. For each module X check the exit status and axiom reports from

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Only propext, Classical.choice and Quot.sound occur in the reported axiom lists.

Start from the modules through Tally56 in [desk 21911](https://github.com/jamesl34j/left-to-solve-biology/blob/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md), including its pinned prerequisites, in particular the original Part and Rise tables and the occupied segment and deadline bounds credited there. No new finite search is assumed.

## Middle60.lean

```lean
import Timing56

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {a b c : D}

theorem flank60 (side : sides a b c) (off : ¬active s r a) :
    2*((front s r {c}).card:ℤ) - 2*M s r c + 2*H s (r+1) c ≤
      H s (r+1) a + H s (r+1) (opp b) + 4 + 2*bonus a := by
  obtain ⟨_,bc,_,be,_,sg⟩ := sign_pattern side
  have h4 := bonus_upper s r c
  rw [bc] at h4
  by_cases act : active s r c
  · have shape : sides c a (opp b) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
    have cap : ((front s r {c}).card:ℤ) + M s r c ≤
        M s (r+1) a + M s (r+1) (opp b) + bonus c := by
      rcases shape with ⟨x,y⟩|⟨x,y⟩
      · rw [x,y]
        exact fresh_capacity act
      rw [x,y,add_comm (M s (r+1) (right c))]
      exact fresh_capacity act
    rw [stationary off,bc] at cap
    have h1 : 2*M s r a - bonus a ≤ H s r a := short_step _ _ _
    have h2 : 2*M s (r+1) (opp b) - bonus (opp b) ≤ H s (r+1) (opp b) := short_step _ _ _
    have h3 := height_change s r c
    have h5 := height_mono s a (show r ≤ r+1 by omega)
    rw [be] at h2
    omega
  have zero : front s r {c} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨d,md,ad⟩ := nonzero _ hx
    exact act ((mem_singleton.mp md) ▸ ad)
  have h := corner s (r+1) (show sides (opp a) (opp c) (opp b) by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts c).2,be] at h
  rw [zero,card_empty]
  unfold active at act
  omega

theorem counter60 (side : sides a b c) (ab : active s r b) :
    H s (r+1) b + H s (r+1) (opp c) ≤ 2*M s r b + 2*M s r (opp c) + 2 := by
  obtain ⟨bb,_,_,_,bg,sg⟩ := sign_pattern side
  have m1 := active_mass ab
  rw [bb] at m1
  have x := height_change s r b
  have y := height_change s r (opp c)
  by_cases ag : active s r (opp c)
  · have m2 := active_mass ag
    rw [bg] at m2
    rcases sg with v|v <;> rw [v] at m1 m2 <;> omega
  have m2 := bonus_upper s r (opp c)
  rw [bg] at m2
  unfold active at ag
  rcases sg with v|v <;> rw [v] at m1 m2 <;> omega

set_option maxHeartbeats 1300000 in
/-- Charge the last stationary turn of a itself. Keep the projected pair b,−c
and also keep c at the price of its whole available segment. -/
theorem last60 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    H s u b + 2*H s u c + H s u (opp c) ≤
      2*(u:ℤ) + u - n + H s u a + H s u (opp b) + 3 + 2*bonus a := by
  intro n u
  obtain ⟨r,nr,re,off⟩ := prev_idle (run_order p early).2
  change r+1=u at re
  change n ≤ r at nr
  obtain ⟨k,_,ke,ko⟩ := prev_idle (middle_positive p)
  have kick : ∃ k, k+1=n ∧ ¬active s k (opp a) := ⟨k,ke,ko⟩
  have e : sides b (opp c) a ∧ opp a ∉ ({a,b,c,opp c} : Finset D) ∧
      a ∉ ({b,c,opp c} : Finset D) ∧ b ∉ ({c,opp c} : Finset D) ∧ c ≠ opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have cost := saving50 nr kick {a,b,c,opp c} (by simp) e.2.1
  have eq : front s r ({b,opp c} ∪ {c}) = front s r {a,b,c,opp c} := by
    apply restricted
    · intro d h
      simp only [mem_union,mem_insert,mem_singleton] at h ⊢
      rcases h with (x|x)|x <;> simp [x]
    intro d h ad
    simp only [mem_union,mem_insert,mem_singleton] at h ⊢
    rcases h with x|x|x|x
    · exact (off (x ▸ ad)).elim
    · exact Or.inl (Or.inl x)
    · exact Or.inr x
    exact Or.inl (Or.inr x)
  rw [mass,sum_insert e.2.2.1,sum_insert e.2.2.2.1,sum_insert (by simp [e.2.2.2.2]),
    sum_singleton] at cost
  have joint := joint_bound39 s r {b,opp c} {c}
  rw [eq] at joint
  have cap := proj_card s r e.1
  rw [stationary off,re] at cap
  have flank := flank60 p.1 off
  have vb : lastIdle s t b < n := (run_order p early).1
  have ut : u ≤ t := (idle_bounds s t a).1
  have hit := (idle_bounds s t b).2.2 r (by omega) (by omega)
  have pair := counter60 p.1 hit
  rw [re] at flank pair
  have bd := bonus_upper s n (opp a)
  have d1 : 2*M s u (opp a) - bonus (opp a) ≤ H s u (opp a) := short_step _ _ _
  have d2 := rate_from s (opp a) (run_order p early).2.le
  change H s u (opp a) + n ≤ H s n (opp a) + u at d2
  omega

/-- On an alternating triple, the rear direction that restarted at n
continues to consume resources for each isolated side separately. -/
theorem isolated60 (side : sides a b c) (nr : n ≤ r)
    (kick : ∃ k, k+1=n ∧ ¬active s k (opp a))
    (ab : active s r b) (oa : ¬active s r a)
    (oe : ¬active s r (opp b)) (og : ¬active s r (opp c)) :
    2*H s r b + H s r (opp b) + H s n (opp a) + 1 ≤ 2*(r:ℤ) := by
  have e : sides b a (opp c) ∧ opp a ∉ ({a,opp b,opp c,b} : Finset D) ∧
      a ∉ ({opp b,opp c,b} : Finset D) ∧ opp b ∉ ({opp c,b} : Finset D) ∧ opp c ≠ b := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have eq : front s r {b} = front s r {a,opp b,opp c,b} := by
    apply restricted (by simp)
    intro d h act
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases h with v|v|v|v
    · exact (oa (v ▸ act)).elim
    · exact (oe (v ▸ act)).elim
    · exact (og (v ▸ act)).elim
    exact v
  have bill := saving50 nr kick {a,opp b,opp c,b} (by simp) e.2.1
  rw [←eq,mass,sum_insert e.2.2.1,sum_insert e.2.2.2.1,sum_insert (by simp [e.2.2.2.2]),
    sum_singleton] at bill
  have cap := single50 e.1 ab oa og
  have d := bonus_upper s n (opp a)
  have h := bonus_upper s r (opp b)
  have z := active_mass ab
  obtain ⟨bb,_,bd,be,_,sg⟩ := sign_pattern side
  rw [bb] at cap z
  rw [bd] at d
  rw [be] at h
  rcases sg with w|w <;> rw [w] at cap z d h <;> omega

set_option maxHeartbeats 3500000 in
/-- Let N and U be the restart dates of the isolated direction and
the direction opposite it. At the first turn with three advances
between these dates, b and −a both advance. The third advance is
either c or −c. The intervening four-advance turns finance its delay. -/
theorem middle60 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i)
    (gap : lastIdle s t a < t) (base : 18 ≤ surplusH s 17) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    let gain := surplusH s u - surplusH s n
    (u:ℤ) - n ≤ gain ∨
    (high s n - 2*(n:ℤ) ≤ span s n a + gain + 1 ∧
      high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 ∧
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
    have z := reverse52 p early base nr only
    change lastIdle s t (opp a) ≤ r at nr
    unfold n at *
    omega
  left
  have tall := over_span (s:=s) nu.le 4 (by
    intro i ni iu
    have z := dense i (by omega)
    have q : (moves s i).card ≠ 3 := fun e => ex ⟨i,ni,iu,e⟩
    omega)
  unfold gain surplusH
  omega

#print axioms middle60
#print axioms last60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Prices60.lean

```lean
import Middle60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t : ℕ} {a b c : D}

/-- Linear prices at the first split. The three cases are classified by
the first triple between the two last stationary turns, if any. -/
def Prices60 (s : Strategy) (t : ℕ) (a b c : D) : Prop :=
  302 ≤ 2*horizonCost s t a + 2*surplusH s t ∧
  376 ≤ 2*horizonCost s t a + 4*surplusH s t ∧
  340 ≤ 2*horizonCost s t c + 3*surplusH s t ∧
  505 ≤ 3*horizonCost s t a + H s t b + H s t (opp c) + 3*surplusH s t ∧
  169 ≤ horizonCost s t b + surplusH s t ∧
  167 ≤ 3*surplusH s t + span s t a ∧ 167 ≤ 3*surplusH s t + span s t b ∧
  36 ≤ surplusH s t ∧ 88 ≤ high s t - 2*(t:ℤ) ∧ 47 ≤ (t:ℤ) ∧
  (∀ R : ℤ, horizonCost s t a ≤ R →
    3*surplusH s t + t - H s t a - 2*((t:ℤ)-H s t b) + H s t (opp b) + H s t c + 1 ≤ R →
      505 ≤ 3*R + H s t (opp b) + H s t c + t - H s t a + 3*surplusH s t ∧
      505 ≤ 3*R + H s t (opp b) + H s t c + t - H s t (opp a) + 3*surplusH s t)

set_option maxHeartbeats 65000000 in
theorem prices60 (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) : Prices60 s t a b c := by
  let n := lastIdle s t (opp a)
  let u := lastIdle s t a
  have v := (run_order p prior).1
  have step : (lastIdle s t (opp a):ℤ)+1 ≤ lastIdle s t a := by exact_mod_cast (run_order p prior).2
  have nu := (run_order p prior).2.le
  have ut := (idle_bounds s t a).1
  have nt := (idle_bounds s t (opp a)).1
  have cu : ∀ k < u, ¬splitAt s k := fun k e => prior k (e.trans_le ut)
  have nSum := side_high s n p.1
  have uSum := side_high s u p.1
  have tSum := side_high s t p.1
  have ud := uninterrupted nu ut
  have td := idle_run s t (opp a)
  have ub := uninterrupted (v.le.trans nu) ut
  have tb := uninterrupted v.le nt
  have ta := idle_run s t a
  have ug := rate_from s (opp c) nu
  have tg := rate_from s (opp c) ut
  have te := height_mono s (opp b) ut
  have tc := height_mono s c ut
  have uc := height_mono s c nu
  have ue := height_mono s (opp b) nu
  have ua := height_mono s a nu
  have na := height_rate s n a
  have ng := height_rate s n (opp c)
  have gc := height_rate s t (opp c)
  have ea := other_axes s a nu cu
  have wa := reserve_span s a nu cu
  have wb := reserve_span s b nu cu
  have wc := reserve_span s c nu cu
  have qt : surplusH s u + t ≤ surplusH s t + u := by
    have z0 := other_axes s a ut prior
    unfold surplusH
    unfold baseH at ta
    unfold u
    omega
  have ma := active_mass p.2.1
  have mb := active_mass p.2.2.1
  have md := active_mass p.2.2.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  have mg' : 2*M s t (opp c)-bonus (opp c) ≤ H s t (opp c) := short_step s t _
  have mg := bonus_upper s t (opp c)
  have pb := bill_nonneg s t b
  obtain ⟨fA,fD,f0,_,fb⟩ := split_accounts p
  obtain ⟨fAB,fBD,_⟩ := joint_accounts39 p
  have angleG := sharp_corner39 s n
    (show sides (opp b) c (opp a) from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)

  have angleA := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angleA
  rw [(opp_facts b).2,(idle_bounds s t (opp a)).2.1] at angleG
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt
  have loss := idle_loss p.2.1 ((middle_positive p).trans (run_order p prior).2)
  have off := offset_cap a t
  have pos : 0 ≤ bonus a := by unfold bonus; split <;> decide
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  obtain ⟨bb,bc,bd,be,bg,_⟩ := sign_pattern p.1
  rw [bb] at mb
  rw [bc] at mc
  rw [bd] at md pd fD fAB fBD
  rw [be] at me
  rw [bg] at mg mg'
  have qu := high_three_window s n u nu
    (fun i _ g => before_split s i (fun j l => prior j (l.trans (g.trans_le ut))))
  have zeroE := nonneg s t (opp b)
  have zeroD := bill_nonneg s t (opp a)
  have zeroA := bill_nonneg s t a
  have zeroC := nonneg s t c
  have zeroH := h_lo s t (opp b)
  have zeroN := h_lo s (lastIdle s t (opp a)) (opp a)
  have lossD := idle_loss p.2.2.2.1 (middle_positive p)
  unfold baseH at lossD
  have ug' := height_rate s (lastIdle s t a) (opp c)
  have nb := height_rate s (lastIdle s t (opp a)) b
  have eu := other_axes s b nu cu
  have ec := other_axes s c nu cu
  obtain ⟨late,_,gap⟩ := Align.first initial p prior
  have u18 := (q17 initial cu (by unfold u;omega)).1
  have mid := middle_time39 p prior
  have n17 : 17 ≤ n := by unfold u at u18;unfold n;omega
  obtain ⟨qn,fn⟩ := q17 initial (fun i h => prior i (h.trans_le nt)) n17
  have fnA := fn a
  have fnB := fn b
  have base := (q17 initial (t:=17) (fun i h => prior i (by omega)) le_rfl).1
  have tr := middle60 p prior (by omega) base
  have cap := last60 p prior
  have rt : high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 →
      surplusH s n + 18 ≤ surplusH s t := by
    intro row
    have lt : n < t := lt_of_lt_of_le (run_order p prior).2 ut
    have dphase := move_parity ((idle_bounds s t (opp a)).2.2 n le_rfl lt)
    have bphase := move_parity ((idle_bounds s t b).2.2 n v.le lt)
    have ee : H s n (opp b) ≤ H s t (opp b) := height_mono _ _ nt
    have bill : H s n b + 2*M s t (opp b) + 2*paid s t (opp a) + 2*paid s t a +
        2 ≥ 2*(n:ℤ) + 18 + bonus a := by
      change H s u a ≤ 2*paid s t a + 1 - bonus a at pa
      change H s n (opp a) ≤ 2*paid s t (opp a)+1-(1-bonus a) at pd
      unfold bonus_width span at fnB
      clear tr
      simp only [n,u] at dphase bphase ee fnB row pa pd ⊢
      omega
    simp only [offsetH,surplusH,baseH,n,u] at ud td tb ta ea qt angleA mm off bill ⊢
    linarith only [ud,td,tb,ta,ea,qt,angleA,mm,off,bill,fb,ma]
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt
  unfold Prices60 horizonCost surplusH span
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | intro R rx ry;constructor
    | have rx := qn;have ry := qn
  all_goals
    rcases tr with aux|⟨aux,row,extra⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    all_goals first
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,rx,ry,aux,extra,cap',iso1,iso2,iso3]
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,rx,ry,aux,cap]
      | have plus := rt row
        rcases extra with h|h|h|h
        all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,rx,ry,aux,h,row,plus]

#print axioms prices60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Reserve60.lean

```lean
import Quiet52
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r n t v : ℕ} {a b c d i x y z : D}

/-- A returning split whose third direction was already advancing at
the first split must still pay the old height deficits. -/
theorem repeat60 (p : pattern s v a b c) (tv : t ≤ v)
    (eq : high s v - span s v a = 2*(v:ℤ)) (old : lastIdle s v b ≤ t)
    (vr : v < r) (g : active s r (opp c)) :
    2*surplusH s v + t - H s t a - 2*((t:ℤ)-H s t b) + H s t (opp b) + H s t c ≤
      (r:ℤ)-1 := by
  have j : H s v a + H s v b + 2*H s v (opp a) + 1 ≤ v+(r:ℤ)+H s v (opp c) := by
    have raw := (joint_heights39 p).1
    obtain ⟨bb,_,bd,_,bg,sg⟩ := sign_pattern p.1
    rcases sg with z|z
    · rw [z] at raw;omega
    by_cases tight : r = v+1
    · rw [tight] at g
      have drop := (joint_accounts39 p).1
      have ma := active_mass p.2.1
      have mb := active_mass p.2.2.1
      have md := active_mass p.2.2.2.1
      have mg := active_mass g
      have off := (pat_quiet p).2.1
      rw [stationary off,bg,z] at mg
      rw [z] at ma
      rw [bb,z] at mb
      rw [bd,z] at md drop
      unfold active at off
      omega
    rw [z] at raw;omega
  have run := uninterrupted old tv
  have ra := rate_from s a tv
  have e := height_mono s (opp b) tv
  have f := height_mono s c tv
  have sum := side_high s v p.1
  unfold span at eq
  unfold surplusH
  omega

theorem reserve60 (p : pattern s t a b c) (pre : ∀ k < t, ¬splitAt s k)
    (rn : r ≤ n) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (g : active s r (opp c)) (short : high s r - span s r d < 2*(r:ℤ)) :
    let R := (r:ℤ) + surplusH s n
    (d=a ∨ d=opp a) →
      3*surplusH s t + t ≤ R ∨
      3*surplusH s t + t - H s t a - 2*((t:ℤ)-H s t b) + H s t (opp b) + H s t c + 1 ≤ R := by
  intro R
  have tr : t < r := by
    by_contra! bad
    have := (four_before s d (fun k h => pre k (h.trans_le bad))).1
    unfold span at short;omega
  obtain ⟨v,x,y,z,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => dense k (h.trans_le rn)) short
  have charge := age50 pat eq
  have q : surplusH s t ≤ surplusH s v := by
    have z := high_three_window s t v tv (fun k _ h => dense k (by omega))
    unfold surplusH;omega
  have w : surplusH s v ≤ surplusH s n := by
    have z := high_three_window s v n (by omega) (fun k _ h => dense k h)
    unfold surplusH;omega
  intro rel
  by_cases young : t ≤ lastIdle s v y
  · left;unfold R;omega
  have old := (idle_bounds s v y).2.2 t (by omega)
  have hit : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h];exact pat.2.2.1
    exact old h
  have match' : x=a ∨ x=opp a := by
    rcases rel with h|h
    · rwa [h] at ax
    rw [h,(opp_facts a).2] at ax
    exact ax.symm
  obtain ⟨rfl,rfl,rfl⟩ := same_axis50 p pat.1 match' hit
  have h := repeat60 pat tv eq (by omega) vr g
  right;unfold R;omega

theorem transverse60 (p : pattern s t a b c) (pre : ∀ k < t, ¬splitAt s k)
    (rn : r ≤ n) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (short : high s r - span s r d < 2*(r:ℤ))
    (which : d=c ∨ d=opp c)
    (ta : 167 ≤ 3*surplusH s t + span s t a)
    (tb : 167 ≤ 3*surplusH s t + span s t b)
    (q : 36 ≤ surplusH s t) (late : 47 ≤ (t:ℤ)) :
    169 ≤ (r:ℤ)+surplusH s n+surplusH s t := by
  have tr := (reserve50 p pre rn dense short).1
  obtain ⟨v,x,y,z,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => dense k (h.trans_le rn)) short
  have charge := age50 pat eq
  have u : surplusH s t ≤ surplusH s v := by
    have z := high_three_window s t v tv (fun k _ h => dense k (by omega))
    unfold surplusH;omega
  have w : surplusH s v ≤ surplusH s n := by
    have z := high_three_window s v n (by omega) (fun k _ h => dense k h)
    unfold surplusH;omega
  by_cases young : t ≤ lastIdle s v y
  · omega
  have hit : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 t (by omega) h
  have off : ¬active s t (opp x) := by
    obtain ⟨oc,og,_⟩ := pat_quiet p
    rcases ax with e|e
    · rw [e]
      rcases which with h|h
      · rw [h];exact og
      rw [h,(opp_facts c).2];exact oc
    rw [e,(opp_facts d).2]
    rcases which with h|h
    · rw [h];exact oc
    rw [h];exact og
  have cur := cross52 pat tv eq (by omega) off
  rcases p.2.2.2.2 y hit with h|h|h
  · rw [h] at cur;omega
  · rw [h] at cur;omega
  rw [h] at cur
  unfold span at cur ta
  rw [(opp_facts a).2] at cur
  omega

#print axioms transverse60
#print axioms reserve60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Calendar60.lean

```lean
import Prices60
import Reserve60
import Results40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n r : ℕ} {a b c d i j : D}

theorem tariff60 (p : pattern s t a b c) (z : Prices60 s t a b c) :
    ∀ i, 340 ≤ 2*horizonCost s t i + 3*surplusH s t := by
  obtain ⟨z1,z2,zc,_,wb,_,_,q,_,_,_⟩ := z
  have za : 340 ≤ 2*horizonCost s t a + 3*surplusH s t := by
    have a0 := move_parity p.2.1
    have d0 := move_parity p.2.2.2.1
    unfold horizonCost span at z1 z2 ⊢
    omega
  intro i
  have e : i=a ∨ i=opp a ∨ i=b ∨ i=opp b ∨ i=c ∨ i=opp c := by
    have := p.1
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> try rw [flip_cost]
  all_goals omega

set_option maxHeartbeats 2300000 in
theorem route60 (p : pattern s t a b c) (z : Prices60 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (rn : r ≤ n)
    (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (side : sides i j d) (ai : active s r i) (aj : active s r j)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    505 ≤ 3*((r:ℤ) + surplusH s n) + H s t (opp i) + H s t (opp j) +
      t - H s t d + 3*surplusH s t := by
  obtain ⟨_,base,_,_,_⟩ := reserve50 p pre rn dense short
  obtain ⟨_,_,_,far,wb,ta,tb,q,_,late,ends⟩ := z
  have upper := height_rate s t d
  have lo := h_lo s t (opp i)
  have hi := h_lo s t (opp j)
  rcases enumerate_axes p.1 side with ⟨e,k⟩|⟨e,k⟩
  · have za : horizonCost s t a ≤ (r:ℤ)+surplusH s n := by
      rcases e with u|u
      · rwa [u] at base
      rwa [u,flip_cost] at base
    rcases k with h|h
    · have := pair_height s t h
      omega
    have act : active s r (opp c) := by
      have v : c ∈ ({opp i,opp j} : Finset D) := by rw [h];simp
      simp only [mem_insert,mem_singleton] at v
      rcases v with v|v
      · rwa [v,(opp_facts i).2]
      rwa [v,(opp_facts j).2]
    rcases reserve60 p pre rn dense act short e with old|old
    · omega
    obtain ⟨fa,fd⟩ := ends _ za old
    have := pair_height s t h
    rcases e with rfl|rfl <;> omega
  rcases e with e|e|e
  · rw [e] at base;omega
  · rw [e,flip_cost] at base;omega
  have ful := transverse60 p pre rn dense short e ta tb q late
  omega

theorem charged60 (p : pattern s t a b c) (z : Prices60 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (side : sides i j d) (rn : r ≤ n)
    (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    170 ≤ (n:ℤ)+surplusH s t := by
  have ir : active s r i := by
    rcases rn.eq_or_lt with eq|lt
    · rwa [eq]
    exact ri _ le_rfl lt
  have jr : active s r j := by
    rcases rn.eq_or_lt with eq|lt
    · rwa [eq]
    exact rj _ le_rfl lt
  have cost := route60 p z pre rn dense side ir jr short
  have corner' := sparse_corner ne ai aj pair rn kick ri rj side short
  have tr : t < r := (reserve50 p pre rn dense short).1
  have h1 := height_mono s (opp i) tr.le
  have h2 := height_mono s (opp j) tr.le
  have h3 := rate_from s d (tr.le.trans rn)
  unfold surplusH at cost ⊢
  omega

theorem haul60 (p : pattern s t a b c) (z : Prices60 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    170 ≤ (n:ℤ)+surplusH s t := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  have kick (d : D) : lastIdle s n d = 0 ∨ ∃ k, lastIdle s n d = k+1 ∧ ¬active s k d :=
    (Nat.eq_zero_or_pos _).imp_right (last_idle_step39 s n d)
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · have rn := (idle_bounds s n (left i)).1
    have ri := fun k (h : lastIdle s n (left i) ≤ k) => (idle_bounds s n i).2.2 k (e.trans h)
    have rj := (idle_bounds s n (left i)).2.2
    exact charged60 p z pre many ne ai aj pair (Or.inl ⟨rfl,rfl⟩) rn (kick _) ri rj
      (close_axis ai aj pair rn ri rj)
  have rn := (idle_bounds s n i).1
  have rj := fun k (h : lastIdle s n i ≤ k) => (idle_bounds s n (left i)).2.2 k (e.trans h)
  have ri := (idle_bounds s n i).2.2
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  have short := close_axis ai aj pair rn ri rj
  apply charged60 p z pre many ne.symm aj ai (fun x h => (pair x h).symm) side rn (kick _) rj ri
  unfold span at short ⊢
  rw [(opp_facts (right i)).2]
  omega

#print axioms haul60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem opening170 (initial : Reached s 0) : Opening40 s 170 := by
  classical
  refine ⟨by decide,?_⟩
  intro n many two
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt two) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨surplus,cost,early⟩ := boost39 initial clean sp
  have late : 100 ≤ n := le_of_not_gt (fun h => (not_le_of_gt two) (early n h))
  have growth := high_three_window s t n tn.le (fun k _ h => many k h)
  obtain ⟨a,b,c,p⟩ := orient sp
  have z := prices60 initial p clean
  have launch := haul60 p z clean many two
  have tariff := tariff60 p z
  unfold surplusH at launch surplus
  refine ⟨by omega,by unfold excess39;omega,t,tn.le,clean,?_⟩
  intro i
  have := cost i
  have y := tariff i
  unfold surplusH at y ⊢
  omega

theorem guards682 (stop : Contained (play s m)) : 682 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (boundary40 (verified39 reached) (opening170 reached) h).trans g

theorem date682 (stop : Contained (play s m)) : 682 ≤ m :=
  (guards682 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

#print axioms opening170
#print axioms guards682
#print axioms date682
end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Bills60.lean

```lean
import Receipt54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u B : ℕ} {i j d : D}

/-- At most two directions move and one of them has just restarted.
The front of its companion needs room in three neighboring directions. -/
theorem twoBills60 (ne : i ≠ j) (ai : active s y i) (_aj : active s y j)
    (pair : ∀ x, active s y x → x=i ∨ x=j) (py : p ≤ y)
    (kick : ∃ k, p=k+1 ∧ ¬active s k j) (run : ∀ k, p ≤ k → k < y → active s k j) :
    high s y - 3*(y:ℤ) + p + 1 ≤ H s y i ∧
    2*(high s y - 3*(y:ℤ) + p) ≤ H s y (left i) + H s y (right i) := by
  have a := speed_bill ne pair py (Or.inr kick) run
  have b := last_charge ne pair py (Or.inr kick)
  have c := total_bound s y
  have g := height_run py run
  have x := bonus_upper s p j
  have z : 2*M s y j - bonus j ≤ H s y j := short_step s y j
  have li : 2*M s y (left i) - bonus (left i) ≤ H s y (left i) := short_step s y (left i)
  have ri : 2*M s y (right i) - bonus (right i) ≤ H s y (right i) := short_step s y (right i)
  have mi : 2*M s y i - bonus i ≤ H s y i := short_step s y i
  have xi := bonus_upper s y i
  have side : sides i (left i) (right i) := Or.inl ⟨rfl,rfl⟩
  have sign := sign_pattern side
  obtain ⟨l,r,h⟩ := different i
  have np := need_pair s y ne
  have f1 := active_mass _aj
  have f2 := active_mass ai
  have fc := offset_cap j y
  have si : 0 ≤ bonus i ∧ bonus i ≤ 1 := by fin_cases i <;> decide
  unfold need at b np
  by_cases al : active s y (left i)
  · have off : ¬active s y (right i) := fun ar =>
      h (((pair _ al).resolve_left l).trans ((pair _ ar).resolve_left r).symm)
    have f := open_side side ai al off
    omega
  by_cases ar : active s y (right i)
  · have f := open_side (Or.inr ⟨rfl,rfl⟩ : sides i (right i) (left i)) ai ar al
    omega
  have f := single_capacity ai al ar
  omega

#print axioms twoBills60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Restart60.lean

```lean
import Bills60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v : ℕ} {j : D}

/-- Before the first return of a missed direction on a two-mover date,
a direction already absent at n can gain only on dense dates. -/
theorem absent60 (nv : n ≤ v)
    (two : ∀ k, n ≤ k → k < v → 2 ≤ (moves s k).card)
    (prior : ∀ k, n ≤ k → k < v → (moves s k).card < 3 →
      ∀ i, active s k i → active s n i) (miss : ¬active s n j) :
    H s v j ≤ n + excess39 s v - excess39 s n := by
  induction v,nv using Nat.le_induction with
  | base =>
    have s1 := height_rate s n j
    omega
  | succ k nk ih =>
    have old := ih (fun t l h => two t l (by omega)) (fun t l h => prior t l (by omega))
    have inc := high_step s k
    have cap := height_change s k j
    have bound := two k nk (by omega)
    unfold excess39 at *
    by_cases on : active s k j
    · have dense : 3 ≤ (moves s k).card :=
        le_of_not_gt fun f => miss (prior k nk (by omega) f j on)
      omega
    unfold active at on
    omega

theorem restart60 (first : (moves s n).card < 3)
    (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (on : active s v j)
    (later : n < lastIdle s v j) :
    3*excess39 s n - n ≤ high s v - (v:ℤ) := by
  classical
  have ex : ∃ y, y ≤ v ∧ (moves s y).card < 3 ∧
      ∃ d, active s y d ∧ n < lastIdle s y d := ⟨v,le_rfl,few,j,on,later⟩
  let y := Nat.find ex
  obtain ⟨yv,small,j,jy,np⟩ : y ≤ v ∧ (moves s y).card < 3 ∧
      ∃ d, active s y d ∧ n < lastIdle s y d := Nat.find_spec ex
  let p := lastIdle s y j
  have py : p ≤ y := (idle_bounds s y j).1
  have no (k : ℕ) (ky : k < y) (f : (moves s k).card < 3)
      (d : D) (a : active s k d) : lastIdle s k d ≤ n :=
    le_of_not_gt fun e => Nat.find_min ex ky ⟨ky.le.trans yv,f,d,a,e⟩
  have dense (k : ℕ) (pk : p ≤ k) (ky : k < y) : 3 ≤ (moves s k).card := by
    by_contra! f
    have h := no k ky f j ((idle_bounds s y j).2.2 k pk ky)
    obtain ⟨z,e,g⟩ := last_idle_step39 s y j (show 0 < lastIdle s y j by omega)
    exact g ((idle_bounds s k j).2.2 z (by omega) (by unfold p at pk; omega))
  have cheap (d : D) (miss : ¬active s n d) :
      H s y d ≤ n + excess39 s y - excess39 s n := by
    apply absent60 (by unfold p at py;omega) (fun k l h => two k l (h.le.trans yv)) _ miss
    intro k nk ky f i ai
    rcases nk.eq_or_lt with e|e
    · exact e.symm ▸ ai
    exact (idle_bounds s k i).2.2 n (no k ky f i ai) e
  have ny := np.le.trans py
  have eq : (moves s y).card = 2 := le_antisymm (by omega) (two y (by omega) yv)
  obtain ⟨a,b,ab,r⟩ := card_eq_two.mp eq
  have activePair (i : D) : active s y i ↔ i = a ∨ i = b := by
    have z : i ∈ moves s y ↔ active s y i := by simp [moves]
    rw [←z,r]
    simp
  obtain ⟨i,ne,ai,pair⟩ : ∃ i, i ≠ j ∧ active s y i ∧ ∀ x, active s y x → x=i ∨ x=j := by
    rcases (activePair j).mp jy with ea|eb
    · exact ⟨b,by rw [ea];exact ab.symm,(activePair _).mpr (Or.inr rfl),
        fun x a' => ((activePair x).mp a').symm.imp_right (fun e => e.trans ea.symm)⟩
    exact ⟨a,by rw [eb];exact ab,(activePair _).mpr (Or.inl rfl),
      fun x a' => ((activePair x).mp a').imp_right (fun e => e.trans eb.symm)⟩
  obtain ⟨big,both⟩ := twoBills60 ne ai jy pair py
    (last_idle_step39 s y j (by omega)) (idle_bounds s y j).2.2
  have g := over_span (s:=s) np.le 2 (fun k l h => two k l (by omega))
  have h := high_three_window s p y py dense
  unfold p at h
  have w := over_span (s:=s) yv 2 (fun k l e => two k (by omega) e.le)
  have late := height_rate s y i
  have must : ¬active s n i ∨ ¬active s n (left i) ∨ ¬active s n (right i) := by
    by_contra! m
    obtain ⟨l,t,z⟩ := different i
    have sub : ({i,left i,right i} : Finset D) ⊆ moves s n := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      exact mem_filter.mpr ⟨mem_univ _,hx.elim (fun e => e.symm ▸ m.1)
        (fun r => r.elim (fun e => e.symm ▸ m.2.1) (fun e => e.symm ▸ m.2.2))⟩
    have size := card_le_card sub
    simp [Ne.symm l,Ne.symm t,z] at size
    omega
  have leftH := height_rate s y (left i)
  have rightH := height_rate s y (right i)
  rcases must with x|x|x
  · have := cheap _ x
    unfold excess39 at this ⊢
    omega
  · have := cheap _ x
    unfold excess39 at this ⊢
    omega
  have := cheap _ x
  unfold excess39 at this ⊢
  omega

#print axioms absent60
#print axioms restart60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## First60.lean

```lean
import Restart60
import Timing56

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n : ℕ} {i j d : D}

def FirstBill60 (s : Strategy) (n : ℕ) (X : ℕ) : Prop :=
  3*(n:ℤ)+36 ≤ high s n ∧
  ∀ i j d, i ≠ j → active s n i → active s n j → (∀ x, active s n x → x=i ∨ x=j) →
    lastIdle s n i ≤ lastIdle s n j → sides i j d →
    (X:ℤ) + 3 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) +
      n - H s n d + 3*(high s n - 3*(n:ℤ))

theorem short60 {r : ℕ} (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j) (side : sides i j d) :
    high s r - span s r d < 2*(r:ℤ) := by
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact close_axis ai aj pair rn ri rj
  have e : left (right i) = i := by fin_cases i <;> decide
  have h := close_axis aj (show active s n (left (right i)) by rw [e]; exact ai)
    (fun x g => (pair x g).symm.imp_right (fun a => a.trans e.symm)) rn rj
    (fun k l z => by rw [e];exact ri k l z)
  have f : right (right i) = opp (left i) := by fin_cases i <;> decide
  rw [f] at h
  unfold span at *
  rw [(opp_facts (left i)).2] at h
  omega

theorem firstBill490 (init : Reached s 0) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (few : (moves s n).card < 3) : FirstBill60 s n 490 := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have z := prices52 init p clean
  have t47 := z.2.2.2.2.2.2.2.2.1
  have q := timing56 init clean sp le_rfl (by omega)
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  unfold surplusH at q
  refine ⟨by omega,?_⟩
  intro i j d ne ai aj pair old side
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have price := route52 p z clean rn many side short
  obtain ⟨_,_,bound,_⟩ := weighted_age40 (opening165 init) few many ne ai aj pair old side
  have hi := height_mono s (opp i) tn.le
  have hj := height_mono s (opp j) tn.le
  have hd := rate_from s d tn.le
  unfold surplusH at price bound
  unfold r at price
  omega

#print axioms firstBill490
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Missing60.lean

```lean
import Restart60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n u v : ℕ} {c : D}

/-- Measure the available slack before the last dense interval. The
dense interval itself already pays for all its missing-direction gains. -/
theorem missing60 (nu : n ≤ u) (uv : u ≤ v) (first : (moves s n).card < 3)
    (many : ∀ r, n ≤ r → r < v → 2 ≤ (moves s r).card)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (miss : ¬active s n c) :
    H s v c - H s n c ≤ excess39 s v - excess39 s n +
      max 0 ((v:ℤ) - 3*excess39 s n + n + (high s v + u - 3*(v:ℤ))) := by
  let cut := 3*excess39 s n - n - (high s v + u - 3*(v:ℤ))
  have last := high_three_window s u v uv dense
  have rate (j : ℕ) (nj : n ≤ j) (jv : j ≤ v) :
      H s j c - H s n c ≤ excess39 s j - excess39 s n +
        max 0 ((j:ℤ) - cut) := by
    induction j,nj using Nat.le_induction with
    | base => omega
    | succ j nj ih =>
      have a := ih (by omega)
      have x := many j nj (by omega)
      have b := height_change s j c
      have g := high_step s j
      by_cases sp : (moves s j).card < 3
      · have ju : j < u := lt_of_not_ge fun l => not_lt_of_ge (dense j l jv) sp
        by_cases early : (j:ℤ) < cut
        · have off : ¬active s j c := by
            intro act
            rcases nj.eq_or_lt with rfl|lt
            · exact miss act
            have later : n < lastIdle s j c :=
              lt_of_not_ge fun e => miss ((idle_bounds s j c).2.2 _ e lt)
            have bill := restart60 first (fun k l h => many k l (by omega)) sp act later
            have low := over_span (s:=s) ju.le 2 (fun k l h => many k (by omega) (by omega))
            unfold cut at early
            omega
          unfold active at off
          unfold excess39 at *
          omega
        unfold excess39 at *
        omega
      unfold excess39 at *
      omega
  have f := rate v (nu.trans uv) le_rfl
  unfold cut at f
  omega

#print axioms missing60
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Seniority61.lean

```lean
import First60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v B : ℕ} {i j d : D}

theorem age61 (uv : u ≤ v)
    (kick : ∃ r, u=r+1 ∧ ¬active s r d)
    (run : ∀ r, u ≤ r → r < v → active s r d) (ne : j ≠ d)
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
  have len := height_run (s:=s) (d:=d) uv run
  have len' := idle_run s v j
  have price := lower_bill s v j
  omega


theorem senior61 (init : Reached s 0) (op : Opening40 s B)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (few : (moves s n).card < 3)
    (ai : active s n i) :
    109 ≤ (lastIdle s n i:ℤ)+surplusH s n ∨
    2*(B:ℤ)+2 ≤ 2*H s n i+3*surplusH s n := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have z := prices52 init p clean
  have t47 := z.2.2.2.2.2.2.2.2.1
  have q := timing56 init clean sp le_rfl (by omega)
  have grow := high_three_window s t n tn.le (fun k _ h => many k h)
  have lo : 3*(n:ℤ) ≤ high s n := by unfold surplusH at q; omega
  obtain ⟨j,ne,aj,pair⟩ := companion39 lo few ai
  have kick (x : D) : lastIdle s n x=0 ∨ ∃ k, lastIdle s n x=k+1 ∧ ¬active s k x :=
    (Nat.eq_zero_or_pos _).imp_right (last_idle_step39 s n x)
  rcases le_total (lastIdle s n j) (lastIdle s n i) with lt|lt
  · have rn := (idle_bounds s n i).1
    have ri := (idle_bounds s n i).2.2
    have rj := fun k (h : lastIdle s n i ≤ k) => (idle_bounds s n j).2.2 k (lt.trans h)
    obtain ⟨x,short,_⟩ := sparse_witness ne aj ai pair lo rn (kick _) rj ri
    have floor := (reserve50 p clean rn many short).2.2.1
    exact Or.inl (by omega)
  have rn := (idle_bounds s n j).1
  have rj := (idle_bounds s n j).2.2
  have ri := fun k (h : lastIdle s n j ≤ k) => (idle_bounds s n i).2.2 k (lt.trans h)
  have both := fun x h => (pair x h).symm
  obtain ⟨x,short,_⟩ := sparse_witness ne.symm ai aj both lo rn (kick _) ri rj
  obtain ⟨_,_,a,an,pre,price⟩ := op.2 n many few
  have pay := cost_window an pre (fun k _ h => many k h) rn short
  have lower := (price x).2
  have speed := speed_bill ne.symm both rn (kick _) rj
  have b : bonus i ≤ 1 := by fin_cases i <;> decide
  right
  unfold surplusH at lower ⊢
  omega

#print axioms senior61
#print axioms age61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Slope61.lean

```lean
import Receipt54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u B : ℕ} {i j d : D}

theorem needThird61 (s : Strategy) (n : ℕ) {k : D} (ne : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    high s n + 1 + (2*M s n i + 1 - bonus i - H s n i) +
    (2*M s n j + 1 - bonus j - H s n j) +
    (2*M s n k + 1 - bonus k - H s n k) ≤ 2*need s n + 2*n := by
  let f := fun a : D => 2*M s n a + 1 - bonus a - H s n a
  have h : (∑ x ∈ ({i,j,k} : Finset D), f x) ≤ ∑ x : D, f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro x _ _
      unfold f
      have := bonus_upper s n x
      omega)
  have eq : (∑ x : D, f x) = 2 * mass s n univ + 3 - high s n := by
    unfold f high mass
    rw [six,six,six]
    simp [bonus]
    ring
  rw [eq,sum_insert (by simp [ne,ik]),sum_pair jk] at h
  unfold f at h
  unfold need
  omega

/-- At most two directions move and one of them has just restarted.
The front of its companion needs room in three neighboring directions. -/
theorem slope61 (ne : i ≠ j) (ai : active s y i) (_aj : active s y j)
    (pair : ∀ x, active s y x → x=i ∨ x=j) (py : p ≤ y)
    (kick : ∃ k, p=k+1 ∧ ¬active s k j) (run : ∀ k, p ≤ k → k < y → active s k j) :
    high s y - 3*(y:ℤ) + p + 1 ≤ H s y i ∧
    (high s y - 3*(y:ℤ) + p) + H s y i - 1 ≤ H s y (left i) + H s y (right i) := by
  have a := speed_bill ne pair py (Or.inr kick) run
  have b := last_charge ne pair py (Or.inr kick)
  have c := total_bound s y
  have g := height_run py run
  have x := bonus_upper s p j
  have z : 2*M s y j - bonus j ≤ H s y j := short_step s y j
  have li : 2*M s y (left i) - bonus (left i) ≤ H s y (left i) := short_step s y (left i)
  have ri : 2*M s y (right i) - bonus (right i) ≤ H s y (right i) := short_step s y (right i)
  have mi : 2*M s y i - bonus i ≤ H s y i := short_step s y i
  have xi := bonus_upper s y i
  have side : sides i (left i) (right i) := Or.inl ⟨rfl,rfl⟩
  have sign := sign_pattern side
  obtain ⟨l,r,h⟩ := different i
  have np := need_pair s y ne
  have f1 := active_mass _aj
  have f2 := active_mass ai
  have fc := offset_cap j y
  have si : 0 ≤ bonus i ∧ bonus i ≤ 1 := by fin_cases i <;> decide
  have offBill (k : D) (ki : k ≠ i) (off : ¬active s y k) :=
    needThird61 s y ne ki.symm (show j ≠ k from fun e => off (e ▸ _aj))
  unfold need at b np
  by_cases al : active s y (left i)
  · have off : ¬active s y (right i) := fun ar =>
      h (((pair _ al).resolve_left l).trans ((pair _ ar).resolve_left r).symm)
    have pay := offBill _ r off
    unfold need at pay
    have f := open_side side ai al off
    omega
  by_cases ar : active s y (right i)
  · have pay := offBill _ l al
    unfold need at pay
    have f := open_side (Or.inr ⟨rfl,rfl⟩ : sides i (right i) (left i)) ai ar al
    omega
  have pay := offBill _ l al
  unfold need at pay
  have f := single_capacity ai al ar
  omega

#print axioms slope61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price61.lean

```lean
import Seniority61
import Slope61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v : ℕ} {j : D}

set_option maxHeartbeats 1400000 in
theorem price61 {B : ℕ} (init : Align.Reached s 0) (op : Opening40 s B)
    (early : ∀ k < n, 3 ≤ (moves s k).card)
    (first : (moves s n).card < 3)
    (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (on : active s v j)
    (later : n < lastIdle s v j) :
    3*(B:ℤ)+54 ≤ (v:ℤ) + 2*excess39 s v := by
  by_contra! bad
  classical
  have ex : ∃ y, y ≤ v ∧ (moves s y).card < 3 ∧
      ∃ d, active s y d ∧ n < lastIdle s y d := ⟨v,le_rfl,few,j,on,later⟩
  let y := Nat.find ex
  obtain ⟨yv,small,j,jy,np⟩ : y ≤ v ∧ (moves s y).card < 3 ∧
      ∃ d, active s y d ∧ n < lastIdle s y d := Nat.find_spec ex
  let p := lastIdle s y j
  have py : p ≤ y := (idle_bounds s y j).1
  have no (k : ℕ) (ky : k < y) (f : (moves s k).card < 3)
      (d : D) (a : active s k d) : lastIdle s k d ≤ n :=
    le_of_not_gt fun e => Nat.find_min ex ky ⟨ky.le.trans yv,f,d,a,e⟩
  have dense (k : ℕ) (pk : p ≤ k) (ky : k < y) : 3 ≤ (moves s k).card := by
    by_contra! f
    have h := no k ky f j ((idle_bounds s y j).2.2 k pk ky)
    obtain ⟨z,e,g⟩ := last_idle_step39 s y j (show 0 < lastIdle s y j by omega)
    exact g ((idle_bounds s k j).2.2 z (by omega) (by unfold p at pk; omega))
  have cheap (d : D) (miss : ¬active s n d) :
      H s y d ≤ n + excess39 s y - excess39 s n := by
    apply absent60 (by unfold p at py;omega) (fun k l h => two k l (h.le.trans yv)) _ miss
    intro k nk ky f i ai
    rcases nk.eq_or_lt with e|e
    · exact e.symm ▸ ai
    exact (idle_bounds s k i).2.2 n (no k ky f i ai) e
  have ny := np.le.trans py
  have q := (firstBill490 init early first).1
  obtain ⟨late,bank,_⟩ := op.2 n early first
  have bill := restart60 first (fun k l h => two k l (h.trans yv)) small jy np
  unfold excess39 at bill bank bad
  have eq : (moves s y).card = 2 := le_antisymm (by omega) (two y (by omega) yv)
  obtain ⟨a,b,ab,r⟩ := card_eq_two.mp eq
  have activePair (i : D) : active s y i ↔ i = a ∨ i = b := by
    have z : i ∈ moves s y ↔ active s y i := by simp [moves]
    rw [←z,r]
    simp
  obtain ⟨i,ne,ai,pair⟩ : ∃ i, i ≠ j ∧ active s y i ∧ ∀ x, active s y x → x=i ∨ x=j := by
    rcases (activePair j).mp jy with ea|eb
    · exact ⟨b,by rw [ea];exact ab.symm,(activePair _).mpr (Or.inr rfl),
        fun x a' => ((activePair x).mp a').symm.imp_right (fun e => e.trans ea.symm)⟩
    exact ⟨a,by rw [eb];exact ab,(activePair _).mpr (Or.inl rfl),
      fun x a' => ((activePair x).mp a').imp_right (fun e => e.trans eb.symm)⟩
  obtain ⟨big,both⟩ := twoBills60 ne ai jy pair py
    (last_idle_step39 s y j (by omega)) (idle_bounds s y j).2.2
  have g := over_span (s:=s) np.le 2 (fun k l h => two k l (by omega))
  have h := high_three_window s p y py dense
  unfold p at h
  have w := over_span (s:=s) yv 2 (fun k l e => two k (by omega) e.le)
  have kick := last_idle_step39 s y j (show 0 < lastIdle s y j by omega)
  have age := age61 py kick (idle_bounds s y j).2.2 ne pair
  have hi := (idle_bounds s y i).2.2
  have step : lastIdle s y i ≤ n := by omega
  have ni : n < y := np.trans_le py
  have main := hi n step ni
  have le : lastIdle s n i ≤ lastIdle s y i := by
    by_contra! e
    obtain ⟨k,eqk,off⟩ := last_idle_step39 s n i (by omega)
    have h1 := (idle_bounds s n i).1
    exact off (hi k (by omega) (by omega))
  have old := senior61 init op early first main
  unfold surplusH at old
  have slope := (slope61 ne ai jy pair py kick (idle_bounds s y j).2.2).2
  have full := height_run ny (fun k l h => hi k (step.trans l) h)
  have must : ¬active s n i ∨ ¬active s n (left i) ∨ ¬active s n (right i) := by
    by_contra! m
    obtain ⟨l,t,z⟩ := different i
    have sub : ({i,left i,right i} : Finset D) ⊆ moves s n := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      exact mem_filter.mpr ⟨mem_univ _,hx.elim (fun e => e.symm ▸ m.1)
        (fun r => r.elim (fun e => e.symm ▸ m.2.1) (fun e => e.symm ▸ m.2.2))⟩
    have size := card_le_card sub
    simp [Ne.symm l,Ne.symm t,z] at size
    omega
  have leftH := height_rate s y (left i)
  have rightH := height_rate s y (right i)
  rcases must.resolve_left (fun e => e main) with x|x
  · have := cheap _ x
    unfold excess39 at this
    omega
  have := cheap _ x
  unfold excess39 at this
  omega

#print axioms price61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Support61.lean

```lean
import Price61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u m B : ℕ} {i j d : D}

theorem no_restart61 (init : Align.Reached s 0) (op : Opening40 s B) (large : 165 ≤ B) (first : (moves s n).card < 3) (uv : u ≤ v) (early0 : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+B ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (act : active s v j)
    (bound : (lastIdle s v j:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u)
    (early : 2*(B:ℤ) ≤ v)
    (denseEnd : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card) (low : (B:ℤ) + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < 4*(B:ℤ)+55) :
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
  have still : n < lastIdle s y j := by
    obtain ⟨k,e,bad⟩ := last_idle_step39 s v j (show 0 < lastIdle s v j by omega)
    by_contra! z
    exact bad ((idle_bounds s y j).2.2 k (by omega) (by unfold p at py; omega))
  have z := price61 init op early0 first (fun k a b => two k a (b.trans yv)) small jy still
  unfold excess39 at z
  change (p:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u at bound
  have yu : y ≤ u := by omega
  have extra := over_span (s:=s) yu 2 (fun k l e => two k (by omega) (by omega))
  have finalRun := high_three_window s u v uv denseEnd
  omega

theorem support61 {B : ℕ} (init : Align.Reached s 0) (op : Opening40 s B) (large : 165 ≤ B) (first : (moves s n).card < 3) (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+B ≤ high s n)
    (far : 2*B ≤ v) (low : (B:ℤ) + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < 4*(B:ℤ)+55) :
    (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
  have eq : (moves s v).card = 2 := by
    have e : moves s v = {j,d} := by
      ext x
      simp only [moves,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      exact ⟨pair x,fun h => h.elim (fun e => e.symm ▸ aj) (fun e => e.symm ▸ ad)⟩
    rw [e,card_pair ne]
  have many (r : ℕ) (nr : n ≤ r) (rv : r ≤ v) : 2 ≤ (moves s r).card := by
    rcases rv.eq_or_lt with e|e
    · exact e.symm ▸ eq.ge
    rcases lt_or_ge r u with h|h
    · exact prior r (by omega) h
    exact le_trans (by decide) (dense r h e)
  have bill := both_runs39 uv vm kick run ne pair
  have bound := no_restart61 (u:=u) init op large first uv early bank many (by omega) aj
    (by omega) (by omega) dense (by omega) (by omega)
  have sep : ¬separated39 j d := by
    intro bad
    have b := old_lag39 (r:=lastIdle s v j) ne aj pair bad (idle_bounds s v j).1
      (bound.trans nu) uv (idle_bounds s v j).2.2 (Or.inr kick)
    exact (not_le_of_gt (dense_no_lag39 s j (fun k h => early k (h.trans_le bound)))) b
  refine ⟨?_,bound⟩
  rcases positions j d ne with e|e|e|⟨e,_⟩
  · exact (sep (Or.inl e)).elim
  · exact ⟨right j,Or.inl ⟨e,rfl⟩⟩
  · exact ⟨left j,Or.inr ⟨by rw [e];fin_cases d <;> decide,rfl⟩⟩
  exact (sep (Or.inr e)).elim

#print axioms no_restart61
#print axioms support61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tariff61.lean

```lean
import Calendar60
import First60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n : ℕ}

theorem firstBill505 (init : Reached s 0) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (few : (moves s n).card < 3) : FirstBill60 s n 505 := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have z := prices60 init p clean
  have start := (firstBill490 init many few).1
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  refine ⟨by omega,?_⟩
  intro i j d ne ai aj pair old side
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have ir : active s r i := by
    rcases rn.eq_or_lt with eq|lt
    · rwa [eq]
    exact ri _ le_rfl lt
  have jr : active s r j := by
    rcases rn.eq_or_lt with eq|lt
    · rwa [eq]
    exact rj _ le_rfl lt
  have price := route60 p z clean rn many side ir jr short
  obtain ⟨_,_,bound,_⟩ := weighted_age40 (opening170 init) few many ne ai aj pair old side
  have hi := height_mono s (opp i) tn.le
  have hj := height_mono s (opp j) tn.le
  have hd := rate_from s d tn.le
  unfold surplusH at price bound
  unfold r at price
  omega

#print axioms firstBill505
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late61.lean

```lean
import Support61
import Missing60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {u v m n : ℕ} {j d c : D}

set_option maxHeartbeats 5300000 in
theorem lateCost61 {B X : ℕ} (init : Reached s 0) (op : Opening40 s B)
    (large : 165 ≤ B) (cap : B ≤ 182) (cost : 3*B ≤ X+5)
    (price : ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → FirstBill60 s r X)
    (one : sole s m d)
    (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card) :
    4*(B:ℤ)+54 ≤ (v:ℤ) + excess39 s v + (high s v + u - 3*(v:ℤ)) := by
  classical
  obtain ⟨big,n,kn,nu,early,two,support⟩ :=
    gather40 op one uv vm kick run ne aj pair dense prior
  obtain ⟨start,young⟩ := price n early two
  obtain ⟨_,width⟩ := firstPair54 init early two
  by_contra! refute
  unfold excess39 at refute
  have low : 2*(high s v-2*(v:ℤ))+u ≤ 4*(B:ℤ)+53 := by omega
  obtain ⟨⟨c,side⟩,pn⟩ : (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
    by_cases far : 2*B ≤ v
    · have e := (op.2 n early two).2.1
      unfold excess39 at e
      exact support61 init op large two one uv vm kick run ne aj ad pair dense prior kn nu early
        (by omega) far (by omega) (by omega)
    exact support (by omega)
  let L := (high s v + u - 3*(v:ℤ)).toNat
  have eq : (L:ℤ) = high s v + u - 3*(v:ℤ) := by unfold L;omega
  obtain ⟨a1,a2,a3⟩ := late_constraints39 (L:=L) one uv vm kick run ne aj ad pair
    (by omega) side
  have nv := nu.trans uv
  have ne_run : ∀ k, n ≤ k → k < v → active s k j :=
    fun k l h => (idle_bounds s v j).2.2 k (pn.trans l) h
  have jn : active s n j := nv.eq_or_lt.elim (fun e => e.symm ▸ aj) (ne_run n le_rfl)
  have lo : 3*(n:ℤ) ≤ high s n := by
    have h := (positive39 s n (by omega) early).1
    unfold surplusH at h
    omega
  have sign_j : 0 ≤ bonus j := by unfold bonus;split <;> simp
  have grow := height_run nv ne_run
  have old := height_mono s (opp j) nv
  have b := over_span (s:=s) nu 2 (fun k l h => prior k (by omega) h)
  have g := high_three_window s u v uv dense
  have bank := (op.2 n early two).2.1
  unfold excess39 at bank
  change (B:ℤ) ≤ high s n - 2*n at bank
  have many : ∀ r, n ≤ r → r < v → 2 ≤ (moves s r).card := by
    intro r l h
    rcases lt_or_ge r u with y|y
    · exact prior r (by omega) y
    exact le_trans (by decide) (dense r y h)
  have tmono := tension_stays39 nv ne_run
  have tight : high s n + H s n j - H s n d - H s n c - 2*n ≤ (v:ℤ) - u + 1 := by
    unfold tension39 at tmono
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨i,ni,ai,both⟩ := companion39 lo two jn
  have orient : i=d ∨ i=c := by
    obtain ⟨a,e⟩ := first_adjacent39 s n early two
    have x : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,ai⟩
    have y : j ∈ moves s n := mem_filter.mpr ⟨mem_univ _,jn⟩
    rw [e] at x y
    have h : ∀ a i : D, i ∈ ({a,left a} : Finset D) → j ∈ ({a,left a} : Finset D) →
        i ≠ j → i=d ∨ i=c := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
    exact h a i x y ni
  have jd := height_rate s n d
  have jc := height_rate s n c
  have qj := h_lo s n (opp j)
  have highL : high s n - 2*(n:ℤ) ≤ (L:ℤ) := by omega
  have oldd := height_mono s (opp d) nv
  have oldc := height_mono s (opp c) nv
  have sums := side_high s n side
  have sumv := side_high s v side
  have sv : (v:ℤ) > excess39 s n := by
    have := both_runs39 uv vm kick run ne pair
    unfold excess39
    omega
  have flip : sides j c d := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold sides <;> simp
  unfold span at a1 a2
  unfold excess39 at sv
  rcases le_total (lastIdle s n j) (lastIdle s n i) with ord|ord
  · have older {a : D} (side' : sides j i a) :=
      young j i a ni.symm jn ai (fun k h => (both k h).symm) ord side'
    rcases orient with e|e
    · subst i
      have e := older side
      have rel : sides (opp j) (opp c) (opp d) := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
      have angle := corner s n rel
      rw [(opp_facts c).2,(opp_facts j).2] at angle
      have sign : bonus (opp d) = bonus j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      have miss := missing60 nu uv two many dense (c:=c) (by
        intro act
        have z : c ≠ d ∧ c ≠ j := by
          rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
        exact (both c act).elim z.1 z.2)
      unfold excess39 at miss
      have coeff : 3*(B:ℤ) ≤ (X:ℤ)+5 := by omega
      have vold := height_mono s c nv
      have cmp := height_rate s n c
      have maxD := height_rate s v d
      have cv := height_rate s v c
      cases max_choice (0:ℤ) ((v:ℤ) - 3*(high s n - 2*(n:ℤ)) + n + (high s v + u - 3*(v:ℤ))) with
      | inl h =>
        rw [h] at miss
        linarith only [highL,bank,start,e,angle,sign,grow,oldd,a1,a2,a3,miss,eq,low,old,qj,
          coeff,jd,jc,cv,maxD,oldc,sums,sumv,sign_j]
      | inr h =>
        rw [h] at miss
        linarith only [highL,bank,start,e,angle,sign,grow,oldd,a1,a2,a3,miss,eq,low,old,qj,
          coeff,jd,jc,cv,maxD,oldc,sums,sumv,sign_j]
    subst i
    have e := older flip
    have opp := thirdSpan54 flip both
    unfold span at opp
    have cv := height_rate s v c
    have coeff : 3*(B:ℤ) ≤ (X:ℤ)+5 := by omega
    have lq : (L:ℤ) ≤ high s v - 2*(v:ℤ) := by omega
    have maxD := height_rate s v d
    have rateC := rate_from s c nv
    have kz := h_lo s v (Front.opp j)
    linarith only [tight,kz,rateC,coeff,lq,maxD,highL,bank,start,e,jd,jc,cv,grow,old,oldd,oldc,a1,a2,a3,opp,sign_j,
      sums,sumv,eq,low,qj]
  have w := width i j ni ai jn both ord
  unfold span at w
  have lower (x : D) (hx : sides i j x) := weighted_age40 op two early ni ai jn both ord hx
  have od := h_lo s n (opp d)
  have oc := h_lo s n (opp c)
  rcases orient with e|e
  · subst i
    have rel : sides d j (opp c) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
    obtain ⟨zz,zy,_,z⟩ := lower _ rel
    unfold surplusH at z zz zy
    have angle := corner s n flip
    have sg : bonus d = 1 - bonus j := (sign_pattern side).1
    have miss := missing60 nu uv two many dense (c:=c) (by
      intro act
      have z1 : c ≠ d ∧ c ≠ j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      exact (both c act).elim z1.1 z1.2)
    unfold excess39 at miss
    cases max_choice (0:ℤ) ((v:ℤ) - 3*(high s n - 2*(n:ℤ)) + n + (high s v + u - 3*(v:ℤ))) with
    | inl h =>
      rw [h] at miss
      linarith only [a1,a2,a3,tight,highL,bank,start,sums,sumv,od,grow,old,oldd,z,w,eq,low,
        zz,zy,angle,sg,sign_j,miss,sv,jd,jc,qj,oc]
    | inr h =>
      rw [h] at miss
      linarith only [a1,a2,a3,tight,highL,bank,start,sums,sumv,od,grow,old,oldd,z,w,eq,low,
        zz,zy,angle,sg,sign_j,miss,jd,jc,qj,oc]
  subst i
  have rel : sides c j (opp d) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  obtain ⟨zz,zy,_,z⟩ := lower _ rel
  unfold surplusH at z zz zy
  have runD := height_run uv (fun k l h => run k l (h.trans_le vm))
  have oldD := height_mono s d nu
  linarith only [a1,a2,tight,highL,bank,start,sums,oc,grow,old,oldd,z,w,eq,low,zz,zy,
    runD,oldD,jc,qj]

#print axioms lateCost61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Receipt61.lean

```lean
import Late61
import Tariff61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {m : ℕ}

theorem sole_floor61 {d : D} (raw : Stage39 s) (init : Align.Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) : 735 ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ := extract39 raw late many one
  have z := lateCost61 (X:=505) init (Align.opening170 init) (by decide) (by decide) (by decide)
    (fun _ => firstBill505 init) one uv vm kick run ne aj ad pair dense prior
  have floor : 99 ≤ v := by
    have := both_runs39 uv vm kick run ne pair
    omega
  have g := over_span (s:=s) vm 2 (fun i l h => many i (by omega) h)
  have y := run_end39 (uv.trans vm) kick run one
  unfold excess39 at z
  omega

theorem sharp_boundary61 (raw : Stage39 s) (init : Align.Reached s 0)
    (stop : Contained (play s m)) :
    737 ≤ (rim (burn s m)).card := by
  obtain ⟨n,late,many,d,one⟩ := first_single39 raw stop
  have z := sole_floor61 raw init late many one
  have f := receipt54 stop n
  omega

#print axioms sole_floor61
#print axioms sharp_boundary61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem guards737 (stop : Contained (play s m)) : 737 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (sharp_boundary61 (verified39 reached) reached h).trans g

theorem date737 (stop : Contained (play s m)) : 737 ≤ m :=
  (guards737 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

#print axioms guards737
#print axioms date737
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```
