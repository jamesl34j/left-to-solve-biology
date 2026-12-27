# Containment requires 681 guards or more. At least 44,753 vertices burn by turn 680.

Partial Lean proof by jamesl34j with Codex GPT-6 for [one firefighter on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

**Every containing strategy needs at least 681 distinct protections.** For every strategy at least 44,753 vertices burn by turn 680. At the earlier checkpoint of 542 turns, the bound rises from 29,090 to 29,154. The existence of a winning strategy remains open.

Use the conventions of [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). At date zero only the origin burns. A turn protects at most one unburned vertex before the simultaneous spread. The model allows advance protection and wasted requests. Let $C_t$ be the set burning by date $t$ and $R$ the number of exterior neighbors of the final burned set, counting holes. Let $G_j$ be the guards exposed by the spread through turn $j$. Write $F_t=\sum_{j=1}^t (j-|G_j|)$. Each summand is nonnegative.

| Lean theorem | Conclusion |
| --- | --- |
| Align.guards681 and Align.date681 | If contained on date $m$, then $681\le R\le m$ |
| Align.sites44753 | $44753+F_{680}\le \lvert C_{680}\rvert$ |
| Align.sites29154 | $29154+F_{542}\le \lvert C_{542}\rvert$ |
| Align.horizon528 | If a play ever wins with $R\le K$, it already wins with the same burned set by date $3K-528$ |
| Align.progress30 and Align.triangle50 | Every play has a new ordinary coordinate record on each of the first 30 steps and $\lvert C_t\rvert\ge (t+1)(t+2)/2+F_t$ up to date 18 |

All names are relative to Bio.hexagonal_grid_firefighter_one_per_turn. The modules through Receipt54 suffice for the guard lower bound.

## The guard count

Let $H$ sum the six height maxima, $M$ sum the ordinary coordinate maxima, and $Q(t)=H(t)-3t$. A direction moves if its height maximum increases. We use the opening reduction from [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367) and the first split analysis of [Desk 21768, PR 1396](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1396). The opening estimates below are made on the reduced representative. The final numerical conclusions above are unconditional.

## Delaying the first pair

I use the earlier convention that a date $t$ precedes turn $t+1$. Let $h_i$ be the directional height, $M_i$ the lattice maximum, $H=\sum_i h_i$, $w_i=h_i+h_{-i}$, $q(t)=H(t)-3t$, $Q(t)=H(t)-2t$, and $Z_i(t)=2Q(t)-w_i(t)+1$. Until the first date $n$ with fewer than three advances, $q$ is nondecreasing. The prefix estimates below concern the aligned representatives as in the previous 542-guard argument.

Write $t$ for the first split, with advancing directions $a,b,-a$ in circular order $(a,b,-c,-a,-b,c)$. Write $N<U$ for the most recent missed turns through $t$ for $-a,a$, respectively. The earlier timing argument gives $17\le N$, $U<t$, and the last run of $b$ starts before $N$. Put $g=q(U)-q(N)$.

### Between the two restarts

At date $N-1$, $-a$ did not advance. For any direction set $S$ containing $a$ but excluding $-a$, adjoining $-a$ at that date has no effect on the front. The enlarged credit is at least three because the set contains an opposite pair. Removing $-a$ increases credit by $M_{-a}(N)$, and this credit persists at every later date. In particular, for $r\ge N$,

$$
 \sum_{i\in S}M_i(r)+M_{-a}(N)+2\le |F_S(r)|+r .
$$

Take the first date $r$ in $[N,U)$ with just three advances. Every previous date back to $N$ has at least four, so $r-N\le g$. If there is no such date then $U-N\le g$. At $r$, both $b$ and $-a$ advance. No split has yet occurred, so the third direction is $-c$ or $c$.

* For $b,-c,-a$, retain the $b,-c$ pair and project onto the $a$ axis. The opposing signs of $b,-c$ cancel their parity terms. This gives
  $$
     Q(N)\le w_a(N)+g+1.
  $$
  There is a second restriction. If $N>17$ and $q(N)=18$, turn $N$ itself had exactly three advances. If $-c$ advanced, the consecutive triple $a,b,-c$ satisfies
  $$
     h_a(N)+h_{-c}(N)+h_{-b}(N)+\beta_a\le 2N+3.
  $$
  This uses the old one-sided capacity with its allowance chosen as $\lfloor(h_a(N)+\beta_a)/2\rfloor$. If $-c$ also missed turn $N$, take all directions except $b$ at $N-1$, then remove $-a,-c$. The reduced front vanishes at $r$. Monotonicity of credit and mass gives $\sum_{i\ne b}M_i(N-1)+2\le r$. The surplus at $N-1$ is at least 18, hence $r\ge N+8$ and $g\ge8$.
* For $b,c,-a$, the complementary triple $a,-b,-c$ has an empty front at $r$. Apply the restriction above to this set and separately retain $b,c$ with their isolated capacities. The resulting bounds are
  $$
    Q(N)\le h_b(N)+h_c(N)+g-1,\qquad
    2h_b(N)+2h_c(N)+h_{-a}(N)\le h_a(N)+2N+g+2.
  $$
  The missed advance of $-c$ also gives $h_{-c}(t)\le t-2$.

At date $U-1$, $a$ is idle. Retain $b,-c,c$. Project the first two and bound the third by the whole available segment. In all cases this gives
$$
   h_b(U)+2h_c(U)+h_{-c}(U)
   \le 3U-N+h_a(U)+h_{-b}(U)+7 .
$$

### A later split on the transverse axis

At $n$ the first sparse turn is an adjacent pair $i,j$. Let $r$ now denote the later of their two restart dates and let $d$ be the other neighbour of the older direction $i$. The previous pair argument gives $Q(r)<w_d(r)$. Put $R=r+q(n)$. The usual cost window gives $R\ge Z_d(t)$.

Consider the first transition to $Q<w_d$ after date $t$. Immediately before it, at date $v$, equality holds and exactly three directions advance, including both directions on the $d$ axis. In particular $t\le v<r$. Write its split as $x,y,-x$, with $x=\pm d$, and $y$ adjacent to $x$. Let $L$ be the last missed turn of $y$ through $v$. The joint split charge gives $2w_x(v)+h_y(L)\le2v+h_y(v)$. Consequently
$$
                L+2q(v)\le v.
$$
If $L\ge t$ this gives $R\ge3q(t)+t+1$. Otherwise $y$ was already active at $t$.

* If $d=\pm a$, the continuing direction has to be $b$, with $x=a$. Use the joint split inequality $h_a+h_b+2h_{-a}\le2v+h_{-c}+1$ at $v$, together with $h_b(v)=h_b(t)+v-t$ and $H(v)-w_a(v)=2v$. This gives
  $$
     R\ge3q(t)+t-h_a(t)-2(t-h_b(t))+h_{-b}(t)+h_c(t).
  $$
* If $d=\pm c$, both ends were idle at $t$. The previously paid height of $-x$ at the new split is therefore at least $h_{-x}(t)$. The first split bill $h_x(v)+w_y(v)+\operatorname{base}_{-x}(v)+1\le2v$ gives $v\ge q(v)+w_y(t)+1$. Thus $R+q(t)\ge3q(t)+w_y(t)+2$, where $y\in\{a,b,-a\}$.

### Constants

The linear combinations in Prices52 use the split bills, the earlier corner inequalities and the restart restrictions above. They give $t\ge47$, $q(t)\ge35$, $Q(t)\ge88$, $2Z_d(t)+3q(t)\ge330$ for every axis and
$$
 3R+h_{-i}(t)+h_{-j}(t)+t-h_d(t)+3q(t)\ge490 .
$$
The last bound combines the prices with the later split alternatives. The sparse corner bound from the previous argument gives $3(n+q(t))\ge490+3$. Since $n+q(t)$ is integral, it is at least 165. This supplies the opening with parameter 165, giving at least $4\cdot165+2=662$ guards, and hence at least 662 turns, for any containment by the same normal-representative argument as before.

Small linear programs helped choose the inequalities. The Lean proofs use arithmetic deductions without importing optimization results or running any new exhaustive prefix computation.

### A parity saving at the split

One can raise $q(t)\ge35$ to $q(t)\ge36$. The other two restart cases already give 36 by the same inequalities. In the consecutive case, keep the actual value $h_a(U)$ in the projection. In the notation of the first-split argument,
$$
 N+q(N)=Q(N)\le h_a(U)+h_{-a}(N)+1.
$$
Indeed at the first three-advance date $r$ the projection gives $Q(r)\le w_a(r)+r-N+1$, while $Q(r)\ge Q(N)+2(r-N)$ and $h_{-a}(r)=h_{-a}(N)+r-N$.

Write $A=h_a(U)$, $D=h_{-a}(N)$, $B=h_b(N)$, $E=h_{-b}(N)$, $P_i$ for the paid coordinate at the split, and $\alpha=\beta_a$. Let $M=M_{-b}(t)$. The reserve on the $b$-axis gives $q(N)+B+E\ge N+18$. Add this to the projection above and use the lower bounds on the three lattice coordinates. The resulting inequality, after parity, is
$$
 B+2M+2P_{-a}+2P_a+2+q(N)\ge 2N+36+\alpha .
$$
To check the one-unit saving, equality in the weaker bound with 35 would require $q(N)=18$, $E=N-B$, $A+D=N+17$, $D=2P_{-a}+\alpha$, $A=2P_a+1-\alpha$, and $E=2M+1-\alpha$. Both $B,D$ have the parity of $N$ since both advance at that date. The equation for $E$ then forces $\alpha=1$, so $D,N$ are odd and $A$ is even. This contradicts $A+D=N+17$.

Finally use the split bill for $b$, the corner bound $h_a(N)\le B+2M_c(t)$, and the growth of the off-axis reserve from $N$ through $U$. They bound the same left side from above by $2N+q(t)+\alpha$, proving the claim.

### Earlier dates

The same argument controls every date $r$ from 17 to the first split. Retain the increase in $h_a$ from $N$ to $U$ in the preceding calculation. The linear combinations in the two other cases give the same bound and a lower bound on $t-N$, so
$$
  t-N\ge18,\qquad
  q(N)+h_a(U)-h_a(N)+t-U\ge36 .
$$
For $N\le r\le U$, the off-axis reserve is nondecreasing and $-a$ advances on every turn. Hence $q(r)-q(N)\ge h_a(r)-h_a(N)$. Also $h_a(U)-h_a(r)\le U-r$. For $r\ge U$, each turn through date $t$ advances at least four directions because $a,b,-a$ all advance and the first split occurs on turn $t+1$. For $17\le r\le N$ use $q(r)\ge18$. In all three intervals,
$$
                    q(r)+t-r\ge36 .
$$
In particular $t\le131$ implies $H(r)\ge4r-95$ at every such earlier date.

## From a pair to a single direction

The new price comes from following the first single moving height direction $d$ back to its last restart $u$. As in extract39, let $v$ be the first two-mover date of this run. Write $j$ for its companion. The first sparse date $n$ of the play satisfies $n\le u\le v$, $Q(n)\ge165$ and $q(n)\ge35$. Put $L=Q(v)-(v-u)$. Since there are at least three movers between $u$ and $v$, we have $L\ge Q(n)$. The old price was $2Q(v)+u\ge660$.

**New price.** In lateCost54 we prove $2Q(v)+u\ge678$. Assume the price is at most 677. For $v<330$ the existing gather40 already supplies the needed geometry. For $v\ge330$ we prove the same geometry under this new budget.

* Write $p$ for the last restart of $j$ at $v$. Suppose $p>n$. Let $y$ be the first sparse date from $p$ onward. If $i$ is the companion of $j$ on date $y$, let $L'=Q(y)-(y-p)$. Last-charge and the capacity of the two neighboring rows give a total of at least $3L'-2$ for $i$ and its two neighbors. The other three heights sum to at least 35, inherited from date $n$ since no single height there exceeds $n$.
* We have $L'\ge165$, and the two-run price gives $p+1\le v-L$. The assumed budget forces $y\le u$, so $Q(y)\le L$ and $y-p\le L-165$. Thus $y\le v-166$. But $2y+Q(y)\ge 3L'+33$ and $v+Q(v)+L\le677$ are now incompatible. This is no_restart54.
* Therefore $p\le n$. The lag obstruction for a separated pair contradicts density up to $p$. The directions must be adjacent and $j$ has run continuously since $n$.

In both ranges we now know that the first pair at $n$ includes $j$. Its other member is either $d$ or the other neighbor of $j$. If $j$ restarted later, the short-axis witness and cost_window put its restart on or after the first split. Every axial span at that split is at least 48 by span_floor52. Hence $w_j(n)+r\ge n+48$ for that restart date $r$. If $j$ restarted earlier, weighted_age40 gives $2h_j(n)+3q(n)\ge332$. In one orientation apply the corner and missed-direction inequalities, in the other the transverse width estimate. The four linear contradictions are in lateCost54.

By the earlier run-end argument the first single mover date $m$ now has $H(m)-m\ge679$ (sole_floor54).

**Terminal accounting.** For any date $n$ of any successful strategy, $R\ge H(n)-n+2$ (receipt54). Follow the play to the first date $l\ge n$ whose height front is empty. Until then $H$ increases by at least one per step. At $l$ we have $M(l)+3\le |G_{l+1}|\le l+1$, and $H(l)\le2M(l)+3$. Thus $H(n)-n+2\le |G_{l+1}|\le R$. Applying this to the normalized representative with no larger boundary gives $R\ge681$ in the original play.

## A comparison at every date

Comparing final boundary sizes alone does not transfer a time series. Enclosure50 gives a different invariant. Suppose a first-exposed guard would set a new ordinary coordinate record at the turn it could be added. It must have two forward neighbors. Both lie beyond next-step reach and neither was already due. The ordinary record therefore prevents the exchange that requires at most one spare neighbor.

Normalize by the existing exchange descent, preserving all six coordinate bounds at each prefix. Apply the opening rotation once. For any fixed horizon at least 17, rotate_bound50 gives one representative through this horizon whose ordinary maxima are bounded by those of the original play up to one permutation preserving opposite pairs. The comparison holds simultaneously at every earlier date. The height inequality loses at most one unit per direction. No infinite-horizon coupling is assumed.

## Counting sites

For consecutive dates, $H(j+1)\le M(j)+M(j+1)+3$. This follows one direction at a time from the height speed limit and the two ordinary bounds (joint50). The increment of $|C_j|-F_j$ is at least $M(j)+2-j$. Substitute the representative's smaller $M$ at each step while retaining the original play's entire $F$.

The strengthened single-mover bound keeps $Q$ at least 165 through date 514 once the first sparse date is reached. We count two cases.

* If the first split is by date 131, timing56 gives $q(r)\ge36-(t-r)$ for all dates from 17 through that split. At least 4,318 sites net of $F$ have burned through date 114. The eight pairs through 130 contribute 137, 141, 145, 149, 153, 157, 161 and 165. Step 131 adds at least 83. The next 383 steps contribute 84 each, for a total of 37,781 by 514.
* Otherwise at least 6,885 have burned net of $F$ by 148. The next two steps give 84 each. The 362 steps from date 150 to 512 give 85 each and the next two give 84 each. This totals 37,991. In this case the first sparse date is strictly later than 132.

From 514, two steps at each rate from 83 down to 1 add 6,972. This gives $44753+F_{680}\le |C_{680}|$. The earlier parameter $B=135$ separately gives 29,154 at 542. The horizon conclusion applies the previous time and area inequality to the actual play.

## Reproduction and credit

Use Lean and Mathlib 4.33.1. This builds on [Desk 21764](https://github.com/jamesl34j/left-to-solve-biology/blob/6ab1bf4344a6ed02cea091737e3f75afeb2db6e5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-6.md) through FinalBounds39, including the pinned Part and Rise tables of [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md), and [Desk 21768](https://github.com/jamesl34j/left-to-solve-biology/blob/4faa77a15227f71b03d5ee05c51f067a25124b19/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-8.md) through Scope40. Keep those exact filenames. Credit to thatoneguy006 for the deadline approach, TheBeems and drdedge for the occupied segment method, and sturdy4days for independent checks of earlier notes.

For the site counts and horizons, also extract Example49 through Uniform49 from [Desk 21904](https://github.com/jamesl34j/left-to-solve-biology/blob/8bf71d22e5f1303c40c765324d3274874a3d8b27/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-13.md) and the two modules Inside43 and Checkpoint43 from [Desk 21901](https://github.com/jamesl34j/left-to-solve-biology/blob/c39344777c7f1f1787d93b00069cad3852d443a0/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-10.md). For each Lean block below save the file under its heading and compile in order with the dependencies and current directory on LEAN_PATH. For every module X run

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Check each exit status and the axiom reports. Only propext, Classical.choice and Quot.sound are used. No additional computational search results are assumed.

## Station50.lean

```lean
import Rotation40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n r t : ℕ} {a b c : D}

/-- A previous missed turn in the opposite direction finances every
restriction containing the original direction, even a set with no full axis. -/
theorem saving50 (nr : n ≤ r) (kick : ∃ k, k+1=n ∧ ¬active s k (opp a))
    (S : Finset D) (ha : a ∈ S) (hd : opp a ∉ S) :
    mass s r S + M s n (opp a) + 2 ≤ ((front s r S).card:ℤ) + r := by
  obtain ⟨k,e,off⟩ := kick
  have x := away_credit s a (S:=insert (opp a) S) (mem_insert_of_mem ha) (mem_insert_self _ _)
  have y : 3 ≤ credit s k (insert (opp a) S) := x.trans (credit_mono s _ (Nat.zero_le k))
  have same : front s k S = front s k (insert (opp a) S) := by
    apply restricted (subset_insert _ _)
    intro d md act
    exact (mem_insert.mp md).resolve_left (fun h => off (h ▸ act))
  have z : credit s k S ≤ credit s r S := credit_mono s _ (by omega)
  have w : M s n (opp a) = M s k (opp a) := e ▸ stationary off
  have cap := seen_le s r
  unfold credit at y z
  rw [←same,show mass s k (insert (opp a) S) = M s k (opp a) + mass s k S by
    unfold mass;rw [sum_insert hd]] at y
  omega

theorem keep_pair50 (nr : n ≤ r) (kick : ∃ k, k+1=n ∧ ¬active s k (opp a))
    (pair : Finset D) (out : opp a ∉ pair)
    (all' : ∀ d, active s r d → d=opp a ∨ d ∈ pair) :
    need s r + M s n (opp a) ≤ ((front s r pair).card:ℤ) + M s r (opp a) := by
  have h := saving50 nr kick (univ \ {opp a}) (by simp [(opp_facts a).1.symm]) (by simp)
  have f : front s r pair = front s r (univ \ {opp a}) := by
    apply restricted
    · intro d md
      exact mem_sdiff.mpr ⟨mem_univ _,fun he => out ((mem_singleton.mp he) ▸ md)⟩
    intro d md act
    exact (all' _ act).resolve_left (fun e => (mem_sdiff.mp md).2 (mem_singleton.mpr e))
  have w : mass s r (univ \ {opp a}) + mass s r {opp a} = mass s r univ :=
    sum_sdiff (subset_univ _)
  rw [show mass s r {opp a} = M s r (opp a) by unfold mass;rw [sum_singleton]] at w
  rw [←f] at h
  unfold need
  omega

/-- Consecutive triple b,−c,−a. Project b,−c, leaving the restart charge
for −a in full. The opposite signs of b and −c remove the parity loss. -/
theorem row50 (side : sides a b c) (nr : n ≤ r) (kick : ∃ k, k+1=n ∧ ¬active s k (opp a))
    (ab : active s r b) (ag : active s r (opp c)) (off : ¬active s r a)
    (all' : ∀ d, active s r d → d=opp a ∨ d=b ∨ d=opp c) :
    high s r - 2*(r:ℤ) ≤ span s r a + r - n + 1 := by
  have e : sides b (opp c) a ∧ opp a ∉ ({b,opp c} : Finset D) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have pay := keep_pair50 nr kick {b,opp c} e.2 (by intro d h;simpa using all' d h)
  have cap := proj_card s r e.1
  rw [stationary off] at cap
  unfold need at pay
  rw [side_mass s r side] at pay
  have b1 := active_mass ab
  have g1 := active_mass ag
  have c1 := bonus_upper s r c
  have e1 := bonus_upper s r (opp b)
  have d1 := bonus_upper s n (opp a)
  have d2 : 2*M s (r+1) (opp a) - bonus (opp a) ≤ H s (r+1) (opp a) := short_step _ _ _
  have dr := rate_from s (opp a) (show n ≤ r+1 by omega)
  obtain ⟨bb,bc,_,be,bg,sg⟩ := sign_pattern side
  rw [bb] at b1
  rw [bg] at g1
  rw [bc] at c1
  rw [be] at e1
  rw [side_high s r side]
  unfold span
  rcases sg with v|v <;> rw [v] at b1 g1 <;> omega

theorem single50 (side : sides a b c) (act : active s r a)
    (ob : ¬active s r b) (oc : ¬active s r c) :
    ((front s r {a}).card : ℤ) + M s r a ≤ M s r b + M s r c + bonus a := by
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact single_capacity act ob oc
  · rw [add_comm (M s r (right a))]
    exact single_capacity act oc ob

/-- Alternating triple b,c,−a. The complementary triple has no moving
front. Separately charge b,c using their two isolated front capacities. -/
theorem alternate50 (side : sides a b c) (nr : n ≤ r)
    (kick : ∃ k, k+1=n ∧ ¬active s k (opp a))
    (ab : active s r b) (ac : active s r c)
    (oa : ¬active s r a) (oe : ¬active s r (opp b)) (og : ¬active s r (opp c))
    (all' : ∀ d, active s r d → d=opp a ∨ d=b ∨ d=c) :
    high s r - 2*(r:ℤ) ≤ H s r b + H s r c + r - n - 1 ∧
    2*H s r b + 2*H s r c + H s n (opp a) ≤ H s r a + 2*(r:ℤ) + 2 := by
  have e : sides b a (opp c) ∧ sides c a (opp b) ∧
      opp a ∉ ({a,opp b,opp c} : Finset D) ∧ opp a ∉ ({b,c} : Finset D) ∧
      a ∉ ({opp b,opp c} : Finset D) ∧ opp b ≠ opp c := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have none : front s r {a,opp b,opp c} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨d,md,act⟩ := nonzero _ hx
    simp only [mem_insert,mem_singleton] at md
    rcases md with rfl|h|h
    · exact oa act
    · exact oe (h ▸ act)
    · exact og (h ▸ act)
  have pay := saving50 nr kick {a,opp b,opp c} (by simp) e.2.2.1
  rw [none,card_empty,mass,sum_insert e.2.2.2.2.1,sum_insert (by simp [e.2.2.2.2.2]),
    sum_singleton] at pay
  have a1 := bonus_upper s r a
  have g1 := bonus_upper s r (opp c)
  have e1 := bonus_upper s r (opp b)
  have d1 := bonus_upper s n (opp a)
  have dr := rate_from s (opp a) nr
  obtain ⟨bb,bc,bd,be,bg,sg⟩ := sign_pattern side
  rw [bg] at g1
  rw [be] at e1
  rw [bd] at d1
  constructor
  · rw [side_high s r side]
    omega
  have keep := keep_pair50 nr kick {b,c} e.2.2.2.1 (by intro d h;simpa using all' d h)
  unfold need at keep
  rw [side_mass s r side] at keep
  have joint := joint_bound39 s r {b} {c}
  rw [singleton_union] at joint
  have p := single50 e.1 ab oa og
  have q := single50 e.2.1 ac oa oe
  have v : 2*M s r a - bonus a ≤ H s r a := short_step _ _ _
  have u := active_mass ab
  have w := active_mass ac
  rw [bb] at p u
  rw [bc] at q w
  rcases sg with h|h <;> rw [h] at u w p q v d1 <;> omega

set_option maxHeartbeats 3500000 in
/-- Let N and U be the restart dates of the isolated direction and
the direction opposite it. At the first turn with three advances
between these dates, b and −a both advance. The third advance is
either c or −c. The intervening four-advance turns finance its delay. -/
theorem middle50 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i)
    (gap : lastIdle s t a < t) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    let gain := surplusH s u - surplusH s n
    (u:ℤ) - n ≤ gain ∨
    high s n - 2*(n:ℤ) ≤ span s n a + gain + 1 ∨
    (high s n - 2*(n:ℤ) ≤ H s n b + H s n c + gain - 1 ∧
      2*H s n b + 2*H s n c + H s n (opp a) ≤ H s n a + 2*(n:ℤ) + gain + 2 ∧
      H s t (opp c) + 2 ≤ t) := by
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
      exact Or.inr ⟨by omega,by omega,slow⟩
    have oc : ¬active s r c := fun h => early r rt ⟨three,c,h,ag⟩
    have only (d : D) (h : active s r d) : d=opp a ∨ d=b ∨ d=opp c := by
      rcases cover d h with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact (oc (e ▸ h)).elim
      exact Or.inr (Or.inr e)
    have x := row50 p.1 nr kick ab ag oa only
    left
    unfold span at x ⊢
    omega
  left
  have tall := over_span (s:=s) nu.le 4 (by
    intro i ni iu
    have z := dense i (by omega)
    have q : (moves s i).card ≠ 3 := fun e => ex ⟨i,ni,iu,e⟩
    omega)
  unfold gain surplusH
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Flank50.lean

```lean
import Station50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n r t : ℕ} {a b c : D}

theorem flank50 (side : sides a b c) (off : ¬active s r a) :
    2*((front s r {c}).card:ℤ) + H s r c ≤ H s r a + H s r (opp b) + 4 := by
  obtain ⟨_,bc,_,be,_,sg⟩ := sign_pattern side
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
    have h3 := height_change s r (opp b)
    have h4 := bonus_upper s r c
    rw [bc] at h4
    rw [be] at h2
    omega
  have zero : front s r {c} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨d,md,ad⟩ := nonzero _ hx
    exact act ((mem_singleton.mp md) ▸ ad)
  have h := corner s r (show sides (opp a) (opp c) (opp b) by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts c).2,be] at h
  rw [zero,card_empty]
  omega

set_option maxHeartbeats 1300000 in
/-- Charge the last stationary turn of a itself. Keep the projected pair b,−c
and also keep c at the price of its whole available segment. -/
theorem last50 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    H s u b + 2*H s u c + H s u (opp c) ≤
      2*(u:ℤ) + u - n + H s u a + H s u (opp b) + 7 := by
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
  have flank := flank50 p.1 off
  obtain ⟨bb,bc,_,_,bg,sg⟩ := sign_pattern p.1
  have bd := bonus_upper s n (opp a)
  have g := bonus_upper s r (opp c)
  have b1 := bonus_upper s r b
  have c1 := bonus_upper s r c
  rw [bb] at b1
  rw [bc] at c1
  rw [bg] at g
  have d1 : 2*M s u (opp a) - bonus (opp a) ≤ H s u (opp a) := short_step _ _ _
  have d2 := rate_from s (opp a) (run_order p early).2.le
  have ru : r ≤ u := by omega
  have v := height_mono s a ru
  have w := height_mono s (opp b) ru
  have x := rate_from s b ru
  have y := rate_from s c ru
  have z := rate_from s (opp c) ru
  change H s u (opp a) + n ≤ H s n (opp a) + u at d2
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Recover52.lean

```lean
import Flank50
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {k n r t : ℕ} {a b c : D}

/-- If −a and −c both missed a turn before b,−c,−a advance alone,
credit on all directions except b at that earlier date is limited by
the later budget, with only the b coordinate deducted. -/
theorem double52 (kr : k < r) (off : ¬active s k (opp a))
    (idle : ¬active s k (opp c)) (diff : b ≠ a ∧ b ≠ opp a)
    (only : ∀ d, active s r d → d=opp a ∨ d=b ∨ d=opp c)
    (high' : 18 ≤ surplusH s k) : k+1+8 ≤ r := by
  let U : Finset D := univ \ {b}
  let S : Finset D := U \ {opp a,opp c}
  have paid0 := away_credit s a (S:=U) (by simp [U,diff.1.symm]) (by simp [U,diff.2.symm])
  have pay : 3 ≤ credit s k U := paid0.trans (credit_mono s U (Nat.zero_le _))
  have eq : front s k S = front s k U := by
    apply restricted (sdiff_subset)
    intro i h a'
    apply mem_sdiff.mpr
    refine ⟨h,?_⟩
    intro m
    simp only [mem_insert,mem_singleton] at m
    exact m.elim (fun e => off (e ▸ a')) (fun e => idle (e ▸ a'))
  have none : front s r S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨d,md,ad⟩ := nonzero _ hx
    rcases only d ad with h|h|h <;> simp [S,U,h] at md
  have z : credit s k S ≤ credit s r S := credit_mono s S kr.le
  have mm : mass s k S ≤ mass s r S := sum_le_sum (fun i _ => peak_mono _ _ kr.le)
  have add : mass s k U + mass s k {b} = mass s k univ := sum_sdiff (subset_univ _)
  rw [show mass s k {b} = M s k b by unfold mass;rw [sum_singleton]] at add
  have y := seen_le s r
  have w := total_bound s k
  have u : 2*M s k b - bonus b ≤ H s k b := short_step _ _ _
  have v := height_rate s k b
  have one : bonus b ≤ 1 := by unfold bonus;split <;> decide
  unfold credit at pay z
  rw [←eq] at pay
  rw [none,card_empty] at z
  unfold surplusH at high'
  omega

theorem reverse52 (p : pattern s t a b c) (prior : ∀ i < t, ¬splitAt s i)
    (base : 18 ≤ surplusH s 17)
    (nr : lastIdle s t (opp a) ≤ r)
    (only : ∀ d, active s r d → d=opp a ∨ d=b ∨ d=opp c) :
    let n := lastIdle s t (opp a)
    n ≤ 17 ∨ 19 ≤ surplusH s n ∨ n+8 ≤ r ∨
      H s n a + H s n (opp c) + H s n (opp b) + bonus a ≤ 2*(n:ℤ)+3 := by
  intro n
  by_cases low : n ≤ 17
  · exact Or.inl low
  by_cases high' : 19 ≤ surplusH s n
  · exact Or.inr (Or.inl high')
  obtain ⟨k,_,eq,off⟩ := prev_idle (middle_positive p)
  change k+1=n at eq
  change n ≤ r at nr
  have nt : n < t := lt_of_lt_of_le (run_order p prior).2 (idle_bounds s t a).1
  have many := fun i (ih : i < t) => before_split s i (fun j jh => prior j (jh.trans ih))
  have upper := high_three_window s 17 k (by omega) (fun i _ l => many i (by omega))
  have cap : 18 ≤ surplusH s k := by unfold surplusH at base ⊢;omega
  by_cases ag : active s k (opp c)
  · have card : (moves s k).card = 3 := by
      have h := many k (by omega)
      unfold surplusH at cap high'
      rw [←eq,high_step] at high'
      omega
    have early := prior k (by omega)
    have low' : lastIdle s t b < n := (run_order p prior).1
    have ab := (idle_bounds s t b).2.2 k (by omega) (by omega)
    have act (i : D) (h : active s k i) : i = a ∨ i = b ∨ i = opp c := by
      have z : i=a ∨ i=b ∨ i=opp c ∨ i=opp a ∨ i=opp b ∨ i=c := by
        have e := p.1
        rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
      rcases z with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (off h).elim
      · exact (early ⟨card,b,ab,h⟩).elim
      exact (early ⟨card,i,h,ag⟩).elim
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [←eq]
    have z := rotate_cap41 p.1 (P:=(H s (k+1) a + bonus a)/2) (by omega) act ab ag
    omega
  have diff : b ≠ a ∧ b ≠ opp a := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have z := double52 (by omega) off ag diff only cap
  exact Or.inr (Or.inr (Or.inl (by omega)))

set_option maxHeartbeats 3500000 in
/-- Let N and U be the restart dates of the isolated direction and
the direction opposite it. At the first turn with three advances
between these dates, b and −a both advance. The third advance is
either c or −c. The intervening four-advance turns finance its delay. -/
theorem middle52 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i)
    (gap : lastIdle s t a < t) (base : 18 ≤ surplusH s 17) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    let gain := surplusH s u - surplusH s n
    (u:ℤ) - n ≤ gain ∨
    (high s n - 2*(n:ℤ) ≤ span s n a + gain + 1 ∧
      (n ≤ 17 ∨ 19 ≤ surplusH s n ∨ 8 ≤ gain ∨
        H s n a + H s n (opp c) + H s n (opp b) + bonus a ≤ 2*(n:ℤ)+3)) ∨
    (high s n - 2*(n:ℤ) ≤ H s n b + H s n c + gain - 1 ∧
      2*H s n b + 2*H s n c + H s n (opp a) ≤ H s n a + 2*(n:ℤ) + gain + 2 ∧
      H s t (opp c) + 2 ≤ t) := by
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
      exact Or.inr ⟨by omega,by omega,slow⟩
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

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Critical50.lean

```lean
import Gain
import Joint39
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {r n t v : ℕ} {a b c d i x y z : D}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem orient50 (card : (moves s t).card = 3) (ai : active s t i) (oi : active s t (opp i)) :
    ∃ a b c, (a=i ∨ a=opp i) ∧ pattern s t a b c := by
  have sub : {i,opp i} ⊆ moves s t := by
    intro v h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [moves] <;> assumption
  have size := card_sdiff_add_card_eq_card sub
  have pair : ({i,opp i} : Finset D).card = 2 := by
    simp [(opp_facts i).1.symm]
  obtain ⟨w,ew⟩ := card_eq_one.mp (show (moves s t \ {i,opp i}).card = 1 by omega)
  have mw := mem_sdiff.mp (show w ∈ moves s t \ {i,opp i} by simp [ew])
  have eq : moves s t = {w,i,opp i} := by
    have e := sdiff_union_of_subset sub
    rw [ew] at e
    rw [←e]
    ext z
    simp only [mem_union,mem_singleton,mem_insert]
  have covered (v : D) (h : active s t v) : v=w ∨ v=i ∨ v=opp i := by
    have m : v ∈ moves s t := mem_filter.mpr ⟨mem_univ _,h⟩
    simpa [eq] using m
  have side' : ∀ i w : D, w ∉ ({i,opp i} : Finset D) →
      (∃ c, sides i w c) ∨ (∃ c, sides (opp i) w c) := by unfold sides; decide
  have aw := (mem_filter.mp mw.1).2
  rcases side' i w mw.2 with ⟨c,h⟩|⟨c,h⟩
  · refine ⟨i,w,c,Or.inl rfl,h,ai,aw,oi,fun j e => ?_⟩
    rcases covered j e with x|x|x <;> simp [x]
  · refine ⟨opp i,w,c,Or.inr rfl,h,oi,aw,?_,fun j e => ?_⟩
    · rwa [(opp_facts i).2]
    · rw [(opp_facts i).2]
      rcases covered j e with x|x|x <;> simp [x]


/-- The first fall below zero on an axis occurs immediately after a
split about that very axis, with equality on the preceding date. -/
theorem critical50 (tr : t ≤ r) (pre : ∀ k < t, ¬splitAt s k)
    (dense : ∀ k < r, 3 ≤ (moves s k).card)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    ∃ v x y z, t ≤ v ∧ v < r ∧ (x=d ∨ x=opp d) ∧
      pattern s v x y z ∧ high s v - span s v x = 2*(v:ℤ) := by
  classical
  have ex : ∃ k, t ≤ k ∧ high s k - span s k d < 2*(k:ℤ) := ⟨r,tr,short⟩
  have found := Nat.find_spec ex
  have min' := fun k (h : k < Nat.find ex) => Nat.find_min ex h
  have le := Nat.find_min' ex (show t ≤ r ∧ high s r - span s r d < 2*(r:ℤ) from ⟨tr,short⟩)
  have launch : 2*(t:ℤ) ≤ high s t - span s t d := by
    have := (four_before s d pre).1
    unfold span;omega
  obtain ⟨v,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    by_contra bad
    have h := found
    rw [bad] at h
    rw [show t=0 by omega] at launch
    omega)
  change Nat.find ex=v+1 at eq
  rw [eq] at found le min'
  have tv : t ≤ v := by
    by_contra! bad
    rw [show t=v+1 by omega] at launch
    omega
  have ok : 2*(v:ℤ) ≤ high s v - span s v d :=
    le_of_not_gt (fun h => min' v (by omega) ⟨tv,h⟩)
  have b := found.2
  rw [high_step] at b
  have many := dense v (by omega)
  have f := height_change s v d
  have g := height_change s v (opp d)
  unfold span at ok b
  obtain ⟨x,y,z,xv,pat⟩ := orient50 (s:=s) (t:=v) (i:=d) (by omega)
    (by unfold active;omega) (by unfold active;omega)
  refine ⟨v,x,y,z,tv,by omega,xv,pat,?_⟩
  unfold span
  rcases xv with h|h
  · rw [h];omega
  rw [h,(opp_facts d).2];omega

theorem same_axis50 (p : pattern s t a b c) (side : sides x y z)
    (ax : x=a ∨ x=opp a) (old : active s t y) : x=a ∧ y=b ∧ z=c := by
  have pos : y=a ∨ y=b ∨ y=opp a := p.2.2.2.2 _ old
  have spec : ∀ a b c x y z : D, sides a b c → sides x y z →
      (x=a ∨ x=opp a) → (y=a ∨ y=b ∨ y=opp a) → x=a ∧ y=b ∧ z=c := by
    intro a b c x y z l q h e
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h with rfl|rfl <;>
      rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      revert e <;> first | (fin_cases a <;> decide) | (fin_cases x <;> decide)
  exact spec a b c x y z p.1 side ax pos

/-- A returning split whose third direction was already advancing at
the first split must still pay the old height deficits. -/
theorem repeat50 (p : pattern s v a b c) (tv : t ≤ v)
    (eq : high s v - span s v a = 2*(v:ℤ)) (old : lastIdle s v b ≤ t) :
    2*surplusH s v + t - H s t a - 2*((t:ℤ)-H s t b) + H s t (opp b) + H s t c ≤
      (v:ℤ)+1 := by
  have j := (joint_heights39 p).1
  have run := uninterrupted old tv
  have ra := rate_from s a tv
  have e := height_mono s (opp b) tv
  have f := height_mono s c tv
  have sign : bonus a ≤ 1 := by unfold bonus;split <;> decide
  have sum := side_high s v p.1
  unfold span at eq
  unfold surplusH
  omega

/-- The last idle date of the third direction precedes the critical
split by at least twice the surplus. -/
theorem age50 (p : pattern s v x y z) (eq : high s v - span s v x = 2*(v:ℤ)) :
    (lastIdle s v y:ℤ) + 2*surplusH s v ≤ v := by
  have h := (joint_heights39 p).2.2
  have run := idle_run s v y
  unfold span at eq
  unfold surplusH
  omega

theorem reserve50 (p : pattern s t a b c) (pre : ∀ k < t, ¬splitAt s k)
    (rn : r ≤ n) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    let R := (r:ℤ) + surplusH s n
    t < r ∧ horizonCost s t d ≤ R ∧ 3*surplusH s t + 1 ≤ R ∧
      ((d=a ∨ d=opp a) →
        3*surplusH s t + t ≤ R ∨
        3*surplusH s t + t - H s t a - 2*((t:ℤ)-H s t b) + H s t (opp b) + H s t c ≤ R) ∧
      (¬active s t d → ¬active s t (opp d) → horizonCost s t d + 2 ≤ R) := by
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
  have base := (cost_window (tr.le.trans rn) pre (fun k _ h => dense k h) rn short).2.2
  refine ⟨tr,by unfold R surplusH;omega,by unfold R;omega,?_,?_⟩
  · intro rel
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
    have h := repeat50 pat tv eq (by omega)
    right;unfold R;omega
  intro off off'
  have rise := high_three_window s t r tr.le (fun k _ h => dense k (by omega))
  have step := span_two_window s d (show t+1 ≤ r by omega)
  have a0 := height_mono s d (Nat.le_succ t)
  have d0 := height_mono s (opp d) (Nat.le_succ t)
  unfold active at off off'
  unfold span at short step
  unfold horizonCost span R surplusH
  have full := high_three_window s r n rn (fun k _ h => dense k h)
  omega

#print axioms reserve50
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Quiet52.lean

```lean
import Critical50
import Recover52
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t r n v : ℕ} {a b c d x y z : D}

/-- When both ends of an axis are idle at the initial split, the
subsequent split that first exhausts the reserve on that axis has
the previous height of its isolated direction charged in full. -/
theorem cross52 (p : pattern s v x y z) (tv : t ≤ v)
    (eq : high s v - span s v x = 2*(v:ℤ))
    (old : lastIdle s v y < t) (off : ¬active s t (opp x)) :
    surplusH s v + span s t y + 1 ≤ v := by
  have rev : t ≤ lastIdle s v (opp x) := by
    by_contra! e
    rcases tv.eq_or_lt with u|u
    · rw [u] at off
      exact off p.2.2.2.1
    exact off ((idle_bounds s v (opp x)).2.2 _ e.le u)
  have bill := (three_bills p).1
  have full := height_mono s (opp x) rev
  have far := height_mono s (opp y) tv
  have low := rate_from s (opp x) tv
  have run := uninterrupted old.le tv
  unfold baseH at bill
  unfold span at eq
  unfold surplusH span
  omega

theorem transverse52 (p : pattern s t a b c) (pre : ∀ k < t, ¬splitAt s k)
    (rn : r ≤ n) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (short : high s r - span s r d < 2*(r:ℤ))
    (which : d=c ∨ d=opp c)
    (ta : 162 ≤ 3*surplusH s t + span s t a)
    (tb : 162 ≤ 3*surplusH s t + span s t b)
    (q : 35 ≤ surplusH s t) (late : 47 ≤ (t:ℤ)) :
    164 ≤ (r:ℤ)+surplusH s n+surplusH s t := by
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

#print axioms transverse52
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Prices52.lean

```lean
import Recover52
import Boost40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t : ℕ} {a b c : D}

/-- Linear prices at the first split. The three cases are classified by
the first triple between the two last stationary turns, if any. -/
def Prices52 (s : Strategy) (t : ℕ) (a b c : D) : Prop :=
  330 ≤ 2*horizonCost s t a + 3*surplusH s t ∧
  330 ≤ 2*horizonCost s t c + 3*surplusH s t ∧
  490 ≤ 3*horizonCost s t a + H s t b + H s t (opp c) + 3*surplusH s t ∧
  164 ≤ horizonCost s t b + surplusH s t ∧
  162 ≤ 3*surplusH s t + span s t a ∧ 162 ≤ 3*surplusH s t + span s t b ∧
  35 ≤ surplusH s t ∧ 88 ≤ high s t - 2*(t:ℤ) ∧ 47 ≤ (t:ℤ) ∧
  (∀ R : ℤ, horizonCost s t a ≤ R →
    3*surplusH s t + t - H s t a - 2*((t:ℤ)-H s t b) + H s t (opp b) + H s t c ≤ R →
      490 ≤ 3*R + H s t (opp b) + H s t c + t - H s t a + 3*surplusH s t ∧
      490 ≤ 3*R + H s t (opp b) + H s t c + t - H s t (opp a) + 3*surplusH s t)

set_option maxHeartbeats 35000000 in
theorem prices52 (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) : Prices52 s t a b c := by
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
  have tr := middle52 p prior (by omega) base
  have cap := last50 p prior
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap
  unfold Prices52 horizonCost surplusH span
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | intro R rx ry;constructor
    | have rx := qn;have ry := qn
  all_goals
    rcases tr with aux|⟨aux,extra⟩|⟨aux,extra,cap'⟩
    all_goals first
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,rx,ry,aux,extra,cap']
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,rx,ry,aux,cap]
      | rcases extra with h|h|h|h
        all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,rx,ry,aux,h]

#print axioms prices52
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Calendar52.lean

```lean
import Prices52
import Quiet52
import Results40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n r : ℕ} {a b c d i j : D}

theorem tariff52 (p : pattern s t a b c) (z : Prices52 s t a b c) :
    ∀ i, 330 ≤ 2*horizonCost s t i + 3*surplusH s t := by
  obtain ⟨za,zc,_,wb,_,_,q,_,_,_⟩ := z
  intro i
  have e : i=a ∨ i=opp a ∨ i=b ∨ i=opp b ∨ i=c ∨ i=opp c := by
    have := p.1
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> try rw [flip_cost]
  all_goals omega

set_option maxHeartbeats 2300000 in
theorem route52 (p : pattern s t a b c) (z : Prices52 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (rn : r ≤ n)
    (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (side : sides i j d)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    490 ≤ 3*((r:ℤ) + surplusH s n) + H s t (opp i) + H s t (opp j) +
      t - H s t d + 3*surplusH s t := by
  obtain ⟨_,base,_,repeat',_⟩ := reserve50 p pre rn dense short
  obtain ⟨_,_,far,wb,ta,tb,q,_,late,ends⟩ := z
  have upper := height_rate s t d
  have lo := h_lo s t (opp i)
  have hi := h_lo s t (opp j)
  rcases enumerate_axes p.1 side with ⟨e,k⟩|⟨e,k⟩
  · have za : horizonCost s t a ≤ (r:ℤ)+surplusH s n := by
      rcases e with u|u
      · rwa [u] at base
      rwa [u,flip_cost] at base
    rcases repeat' e with old|old
    · omega
    obtain ⟨fa,fd⟩ := ends _ za old
    rcases k with h|h <;> have := pair_height s t h <;>
      rcases e with rfl|rfl <;> omega
  rcases e with e|e|e
  · rw [e] at base;omega
  · rw [e,flip_cost] at base;omega
  have ful := transverse52 p pre rn dense short e ta tb q late
  omega

theorem charged52 (p : pattern s t a b c) (z : Prices52 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (side : sides i j d) (rn : r ≤ n)
    (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    165 ≤ (n:ℤ)+surplusH s t := by
  have cost := route52 p z pre rn dense side short
  have corner' := sparse_corner ne ai aj pair rn kick ri rj side short
  have tr : t < r := (reserve50 p pre rn dense short).1
  have h1 := height_mono s (opp i) tr.le
  have h2 := height_mono s (opp j) tr.le
  have h3 := rate_from s d (tr.le.trans rn)
  unfold surplusH at cost ⊢
  omega

theorem haul52 (p : pattern s t a b c) (z : Prices52 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    165 ≤ (n:ℤ)+surplusH s t := by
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
    exact charged52 p z pre many ne ai aj pair (Or.inl ⟨rfl,rfl⟩) rn (kick _) ri rj
      (close_axis ai aj pair rn ri rj)
  have rn := (idle_bounds s n i).1
  have rj := fun k (h : lastIdle s n i ≤ k) => (idle_bounds s n (left i)).2.2 k (e.trans h)
  have ri := (idle_bounds s n i).2.2
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  have short := close_axis ai aj pair rn ri rj
  apply charged52 p z pre many ne.symm aj ai (fun x h => (pair x h).symm) side rn (kick _) rj ri
  unfold span at short ⊢
  rw [(opp_facts (right i)).2]
  omega

#print axioms haul52
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem opening165 (initial : Reached s 0) : Opening40 s 165 := by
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
  have z := prices52 initial p clean
  have launch := haul52 p z clean many two
  have tariff := tariff52 p z
  unfold surplusH at launch surplus
  refine ⟨by omega,by unfold excess39;omega,t,tn.le,clean,?_⟩
  intro i
  have := cost i
  have y := tariff i
  unfold surplusH at y ⊢
  omega

theorem guards662 (stop : Contained (play s m)) : 662 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (boundary40 (verified39 reached) (opening165 reached) h).trans g

theorem date662 (stop : Contained (play s m)) : 662 ≤ m :=
  (guards662 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

#print axioms opening165
#print axioms guards662
#print axioms date662
end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Span52.lean

```lean
import Prices52
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t : ℕ} {a b c : D}

set_option maxHeartbeats 12000000 in
theorem span_axes52 (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    69 ≤ span s t a ∧ 48 ≤ span s t b ∧ 64 ≤ span s t c := by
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
  have tr := middle50 p prior (by omega)
  have cap := last50 p prior
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap
  unfold span
  refine ⟨?_,?_,?_⟩
  all_goals
    rcases tr with aux|aux|⟨aux,iso,slow⟩
    all_goals first
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,aux,iso,slow]
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,aux,cap]

#print axioms span_axes52
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Front
variable {s : Strategy} {t : ℕ}

theorem span_floor52 (initial : Reached s 0) (early : ∀ i < t, ¬splitAt s i)
    (sp : splitAt s t) (j : D) : 48 ≤ span s t j := by
  obtain ⟨a,b,c,p⟩ := orient sp
  obtain ⟨wa,wb,wc⟩ := span_axes52 initial p early
  have axes : j=a ∨ j=opp a ∨ j=b ∨ j=opp b ∨ j=c ∨ j=opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases j <;> decide
  unfold span at *
  rcases axes with h|h|h|h|h|h <;> rw [h] <;> try rw [(opp_facts _).2]
  all_goals omega

theorem span_split52 (initial : Reached s 0) (early : ∀ i < t, ¬splitAt s i)
    (sp : splitAt s t) (j : D) : 41 ≤ span s t j :=
  le_trans (by decide : (41:ℤ) ≤ 48) (span_floor52 initial early sp j)

#print axioms span_split52
end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Reentry54.lean

```lean
import Results40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u B : ℕ} {i j d : D}

/-- At most two directions move and one of them has just restarted.
The front of its companion needs room in three neighboring directions. -/
theorem companion_room54 (ne : i ≠ j) (ai : active s y i) (_aj : active s y j)
    (pair : ∀ x, active s y x → x=i ∨ x=j) (py : p ≤ y)
    (kick : ∃ k, p=k+1 ∧ ¬active s k j) (run : ∀ k, p ≤ k → k < y → active s k j) :
    3*(high s y - 3*(y:ℤ) + p) - 2 ≤
      H s y i + H s y (left i) + H s y (right i) := by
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
  unfold need at b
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

theorem triple_left54 (ny : n ≤ y) (start : 3*(n:ℤ)+35 ≤ high s n) (i : D) :
    H s y i + H s y (left i) + H s y (right i) + 35 ≤ high s y := by
  have side : sides i (left i) (right i) := Or.inl ⟨rfl,rfl⟩
  rw [side_high s n side] at start
  rw [side_high s y side]
  have a := height_rate s n i
  have b := height_rate s n (left i)
  have c := height_rate s n (right i)
  have x := height_mono s (opp i) ny
  have w := height_mono s (opp (left i)) ny
  have z := height_mono s (opp (right i)) ny
  omega

/-- The old pair must still contain its long-running direction if there has
not been time for the companion to grow another full front. -/
theorem no_restart54 (uv : u ≤ v) (start : 3*(n:ℤ)+35 ≤ high s n)
    (bank : 2*(n:ℤ)+B ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (act : active s v j)
    (bound : (lastIdle s v j:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u)
    (early : 2*(B:ℤ) ≤ v)
    (denseEnd : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card) (low : (B:ℤ) + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < 4*(B:ℤ)+18) :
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
  have z := companion_room54 ne ai jy pair py (last_idle_step39 s v j (by omega))
    (fun k l e => (idle_bounds s v j).2.2 k l (e.trans_le yv))
  have bnd := triple_left54 (np.le.trans py) start i
  change (p:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u at bound
  have yu : y ≤ u := by omega
  have extra := over_span (s:=s) yu 2 (fun k l e => two k (by omega) (by omega))
  have finalRun := high_three_window s u v uv denseEnd
  omega

#print axioms companion_room54
#print axioms no_restart54
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lift54.lean

```lean
import Reentry54
import Span52
import Calendar52

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n u v m : ℕ} {i j d : D}

theorem firstPair54 (init : Reached s 0) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (few : (moves s n).card < 3) :
    3*(n:ℤ)+35 ≤ high s n ∧
    ∀ i j, i ≠ j → active s n i → active s n j → (∀ x, active s n x → x=i ∨ x=j) →
    lastIdle s n i ≤ lastIdle s n j → 48+(n:ℤ) ≤ span s n j + lastIdle s n j := by
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  obtain ⟨_,_,_,_,_,_,q,_⟩ := prices52 init p clean
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  unfold surplusH at q
  refine ⟨by omega,?_⟩
  intro i j ne ai aj pair old
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have kick : r=0 ∨ ∃ k, r=k+1 ∧ ¬active s k j :=
    (Nat.eq_zero_or_pos _).imp_right (last_idle_step39 s n j)
  obtain ⟨z,short,_⟩ := sparse_witness ne ai aj pair (by omega) rn kick ri rj
  have tr := (cost_window tn.le clean (fun k _ h => many k h) rn short).1
  have w := span_floor52 init clean sp j
  have h := span_mono s j tr
  have x := height_mono s (opp j) rn
  have y := height_run rn rj
  change 48+(n:ℤ) ≤ span s n j + (r:ℤ)
  unfold span at *
  omega

theorem support54 (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (start : 3*(n:ℤ)+35 ≤ high s n) (bank : 2*(n:ℤ)+165 ≤ high s n)
    (far : 330 ≤ v) (low : 165 + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < 678) :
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
  have bound := no_restart54 (u:=u) (B:=165) uv start bank many (by omega) aj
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

#print axioms firstPair54
#print axioms support54
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late54.lean

```lean
import Lift54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {u v m n : ℕ} {j d c : D}

theorem thirdSpan54 (side : sides j c d) (both : ∀ x, active s n x → x=c ∨ x=j) :
    high s n ≤ span s n d + 2*n + 1 := by
  have all (x : D) (h : active s n x) : x ∈ ({j,c} : Finset D) := by
    rw [mem_insert,mem_singleton]
    exact (both x h).symm
  have ne : d ∉ ({j,c} : Finset D) ∧ opp d ∉ ({j,c} : Finset D) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
  have f := tight_strip (s:=s) side (fun h => ne.1 (all _ h)) (fun h => ne.2 (all _ h))
  rw [restricted (subset_univ _) (fun i _ h => all i h)] at f
  have g := need_bound s n
  have x := total_bound s n
  unfold need at g
  omega

set_option maxHeartbeats 2800000 in
theorem lateCost54 (init : Reached s 0) (op : Opening40 s 165) (one : sole s m d)
    (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card) :
    678 ≤ (v:ℤ) + excess39 s v + (high s v + u - 3*(v:ℤ)) := by
  classical
  obtain ⟨big,n,kn,nu,early,two,support⟩ :=
    gather40 op one uv vm kick run ne aj pair dense prior
  obtain ⟨start,width⟩ := firstPair54 init early two
  by_contra! refute
  unfold excess39 at refute
  have low : 2*(high s v-2*(v:ℤ))+u ≤ 677 := by omega
  obtain ⟨⟨c,side⟩,pn⟩ : (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
    by_cases far : 330 ≤ v
    · have e := (op.2 n early two).2.1
      unfold excess39 at e
      exact support54 one uv vm kick run ne aj ad pair dense prior kn nu early start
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
  change (165:ℤ) ≤ high s n - 2*n at bank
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
  rcases le_total (lastIdle s n j) (lastIdle s n i) with ord|ord
  · have older {a : D} (side' : sides j i a) : 332 ≤ 2*H s n j + 3*(high s n - 3*(n:ℤ)) := by
      obtain ⟨_,y,z,_⟩ := weighted_age40 op two early ni.symm jn ai
        (fun k h => (both k h).symm) ord side'
      unfold surplusH at y z
      omega
    rcases orient with e|e
    · subst i
      have e := older side
      have rel : sides (opp j) (opp c) (opp d) := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
      have angle := corner s n rel
      rw [(opp_facts c).2,(opp_facts j).2] at angle
      have sign : bonus (opp d) = bonus j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      have mn : ¬active s n c := by
        intro act
        have z : c ≠ d ∧ c ≠ j := by
          rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
        exact (both c act).elim z.1 z.2
      have miss := missing_rate39 nv many sv mn
      unfold excess39 at miss
      linarith only [highL,bank,start,e,angle,sign,grow,oldd,a2,a3,miss,eq,low,old,qj]
    subst i
    have e := older flip
    have opp := thirdSpan54 flip both
    unfold span at opp
    have cv := height_rate s v c
    linarith only [highL,bank,start,e,jd,jc,cv,grow,old,oldd,oldc,a2,a3,opp,sign_j,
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
    obtain ⟨_,_,_,z⟩ := lower _ rel
    unfold surplusH at z
    linarith only [a1,tight,highL,bank,start,sums,od,grow,old,z,w,eq,low]
  subst i
  have rel : sides c j (opp d) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  obtain ⟨_,_,_,z⟩ := lower _ rel
  unfold surplusH at z
  linarith only [a1,tight,highL,bank,start,sums,oc,grow,old,z,w,eq,low]

#print axioms lateCost54
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Receipt54.lean

```lean
import Late54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n m : ℕ}

/-- An empty front bounds the current height surplus by the exposed guard count. -/
theorem empty54 (h : front s n univ = ∅) :
    high s n - (n:ℤ) + 2 ≤ (seen s n).card := by
  have a := global_bound s n
  rw [h,card_empty] at a
  have b := seen_le s n
  have c := total_bound s n
  omega

/-- A lower bound from any observed date of the actual strategy.
If the front is nonempty the height surplus cannot decrease. -/
theorem receipt54 (stop : Contained (play s m)) (n : ℕ) :
    high s n - (n:ℤ) + 2 ≤ (rim (burn s m)).card := by
  classical
  have ex : ∃ l, n ≤ l ∧ front s l univ = ∅ := by
    refine ⟨m+n,by omega,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro p hp
    obtain ⟨d,_,act⟩ := nonzero p hp
    exact quiet stop (by omega) d act
  let l := Nat.find ex
  obtain ⟨nl,off⟩ : n ≤ l ∧ front s l univ = ∅ := Nat.find_spec ex
  have advance (k : ℕ) (nk : n ≤ k) (kl : k ≤ l) :
      high s n - (n:ℤ) ≤ high s k - (k:ℤ) := by
    induction k,nk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have earlier := ih (by omega)
      have present : (front s j univ).Nonempty :=
        nonempty_iff_ne_empty.mpr (fun bad => Nat.find_min ex kl ⟨hj,bad⟩)
      obtain ⟨p,hp⟩ := present
      obtain ⟨d,hd,act⟩ := nonzero p hp
      have pos : 0 < (moves s j).card := card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,act⟩⟩
      have inc := high_step s j
      omega
  have upper := empty54 off
  have a := advance l nl le_rfl
  have b := final_guards stop l
  omega

theorem sole_floor54 {d : D} (raw : Stage39 s) (init : Align.Reached s 0) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) : 679 ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ := extract39 raw late many one
  have z := lateCost54 init (Align.opening165 init) one uv vm kick run ne aj ad pair dense prior
  have floor : 99 ≤ v := by
    have := both_runs39 uv vm kick run ne pair
    omega
  have g := over_span (s:=s) vm 2 (fun i l h => many i (by omega) h)
  have y := run_end39 (uv.trans vm) kick run one
  unfold excess39 at z
  omega

theorem sharp_boundary54 (raw : Stage39 s) (init : Align.Reached s 0)
    (stop : Contained (play s m)) :
    681 ≤ (rim (burn s m)).card := by
  obtain ⟨n,late,many,d,one⟩ := first_single39 raw stop
  have z := sole_floor54 raw init late many one
  have f := receipt54 stop n
  omega

#print axioms receipt54
#print axioms sharp_boundary54
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem guards681 (stop : Contained (play s m)) : 681 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (sharp_boundary54 (verified39 reached) reached h).trans g

theorem date681 (stop : Contained (play s m)) : 681 ≤ m :=
  (guards681 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

#print axioms guards681
#print axioms date681
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Enclosure50.lean

```lean
import Aligned

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines
open Finset Front
variable {A : Finset V} {d n t L : ℕ} {w : V} {i : D}

theorem low_branch50 {u : V} (e : w ∈ nbrs u) (p : value i u < value i w) :
    branches w i := by
  have h := (local_step i e).1
  obtain ⟨si,bi⟩ := side i w
  have bu := (side i u).2
  unfold height at h
  unfold branches
  rcases si with k|k <;> rw [k] at h ⊢ <;> omega

/-- If a guard would set a new ordinary coordinate record, it has
two children which are neither already due nor reachable on the next step. -/
theorem record_spare50 (hit : First A w d) (new : gained (ball A (d+1)) i w) :
    2 ≤ (spare A d w).card := by
  obtain ⟨u,m,e⟩ := mem_biUnion.mp (mem_sdiff.mp hit.1).1
  have b := low_branch50 e (new u (balls A (Nat.le_succ d) m))
  have small (q : V) (hq : q ∈ ball A (d+1)) : height i q < height i w := by
    have diff := new q hq
    have bits := (side i q).2
    unfold height
    unfold branches at b
    rcases b with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> omega
  apply le_trans (pair_gives_two b)
  apply card_le_card
  intro y hy
  obtain ⟨adj,up⟩ := mem_filter.mp hy
  have away (q : V) (hq : q ∈ ball A (d+1)) (e' : y ∈ nbrs q) : False := by
    have r := small q hq
    have s := (local_step i e').1
    omega
  refine mem_sdiff.mpr ⟨adj,?_⟩
  intro inside
  rcases mem_union.mp inside with past'|guard
  · rw [ball] at past'
    rcases mem_union.mp past' with old|fresh
    · exact (small y old).asymm up
    obtain ⟨q,hq,ne⟩ := mem_biUnion.mp (mem_inter.mp fresh).1
    exact away q hq ne
  obtain ⟨q,hq,ne⟩ := mem_biUnion.mp (mem_sdiff.mp guard).1
  exact away q (balls A (Nat.le_succ d) hq) ne

def Within50 (A B : Finset V) (n : ℕ) : Prop :=
  ∀ t ≤ n, ∀ i : D, ∀ x ∈ ball A t, ∃ y ∈ ball B t, value i x ≤ value i y

theorem swap_within50 {B : Finset V} (hit : First A w d) (small : (spare A d w).card ≤ 1)
    (inside : Within50 A B n) : Within50 (swapIn A d w) B n := by
  intro t ht i x m
  rcases exchanged_ball hit t m with old|⟨rfl,h⟩
  · exact inside t ht i x old
  have z : ¬gained (ball A (d+1)) i x := fun r => by
    have := record_spare50 hit r
    omega
  unfold gained at z
  push Not at z
  obtain ⟨v,hv,iv⟩ := z
  obtain ⟨y,hy,le⟩ := inside t ht i v (balls A h hv)
  exact ⟨y,hy,iv.trans le⟩

theorem normalize50 (o : origin ∈ A) (fits : Fits A n) (L : ℕ) :
    ∃ B, origin ∈ B ∧ Fits B n ∧ Normal B L ∧ Within50 B A n ∧
      B.card + weight B L ≤ A.card + weight A L := by
  classical
  have ex : ∃ j, ∃ B, origin ∈ B ∧ Fits B n ∧ Within50 B A n ∧
      B.card + weight B L ≤ A.card + weight A L ∧ weight B L = j :=
    ⟨_,A,o,fits,fun _ _ _ x h => ⟨x,h,le_rfl⟩,le_rfl,rfl⟩
  obtain ⟨B,h,cap,inside,sum,eq⟩ := Nat.find_spec ex
  refine ⟨B,h,cap,?_,inside,sum⟩
  intro d lt w first
  by_contra! bad
  have small : (spare B d w).card ≤ 1 := by omega
  have save := cheaper h first small lt
  have sz : (swapIn B d w).card ≤ B.card + 1 := by
    unfold swapIn
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card sdiff_subset) _)
  exact Nat.find_min ex (save.trans_eq eq) ⟨swapIn B d w,
    already h (balls B (Nat.zero_le (d+2)) (mem_singleton_self _)),
    fun k l => (swap_load h first small k).trans (cap k l),swap_within50 first small inside,by omega,rfl⟩

#print axioms record_spare50
#print axioms normalize50
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines

```

## Fitted50.lean

```lean
import Enclosure50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {A : Finset V} {n L : ℕ} {s : Strategy}

/-- Match all six coordinate bounds with one common rotation across all dates. -/
def Fitted50 (s : Strategy) (n : ℕ) (A : Finset V) : Prop :=
  ∃ σ : D ≃ D, (∀ i, σ (opp i) = opp (σ i)) ∧
    (∀ i, bonus (σ i) = bonus i) ∧
    ∀ j ≤ n, ∀ v ∈ ball A j, ∀ i, value i v ≤ M s j (σ i)

def shift50 (d : D) : D :=
  if d=0 then 1 else if d=1 then 2 else if d=2 then 0 else
  if d=3 then 4 else if d=4 then 5 else 3

def cycle50 : D ≃ D where
  toFun := shift50
  invFun := shift50 ∘ shift50
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem rotate_fit50 (h : Fitted50 s n A) : Fitted50 s n (rot A) := by
  obtain ⟨σ,op,bo,le⟩ := h
  refine ⟨cycle50.trans σ,?_,?_,?_⟩
  · intro i
    change σ (shift50 (opp i)) = opp (σ (shift50 i))
    rw [← op]
    fin_cases i <;> rfl
  · intro i
    change bonus (σ (shift50 i)) = bonus i
    rw [bo]
    fin_cases i <;> rfl
  intro j hj v hv i
  rw [rotate_ball] at hv
  obtain ⟨x,m,rfl⟩ := mem_image.mp hv
  have even : value i (turn x) = value (shift50 i) x := by
    fin_cases i <;> simp [value,shift50,turn,X,Y,Z,bit] <;> omega
  rw [even]
  exact le j hj x m (shift50 i)

theorem align50 (boxed : Fitted50 s n A) (o : origin ∈ A) (paid : (due A 1).card ≤ 1) (nf : Normal A L) :
    ∃ B, origin ∈ B ∧ (∀ j, (due B j).card = (due A j).card) ∧ B.card = A.card ∧
      Normal B L ∧ Fitted50 s n B ∧ Positioned B := by
  have outside1 (v : V) (x : v ∈ nbrs origin) (miss : v ∉ A) :
      v ∈ due A 1 := due_next (mem_singleton_self origin : origin ∈ ball A 0) x miss
  have next (v w : V) (x : v ∈ nbrs origin) (y : w ∈ nbrs origin)
      (diff : v ≠ w) (miss : v ∉ A) : w ∈ A := by
    by_contra h
    have both : 1 < (due A 1).card :=
      one_lt_card.mpr ⟨v,outside1 _ x miss,w,outside1 _ y h,diff⟩
    omega
  by_cases left : west ∈ A
  · by_cases right : east ∈ A
    · exact ⟨A,o,fun _ => rfl,rfl,nf,boxed,left,right⟩
    have top := next east north (by decide) (by decide) (by decide) right
    exact ⟨rot (rot A),rotate_mem (rotate_mem o),fun j => (rotate_count _ j).trans
      (rotate_count _ j),(rotate_card _).trans (rotate_card _),rotate_nf (rotate_nf nf),rotate_fit50 (rotate_fit50 boxed),
      rotate_mem (rotate_mem top),rotate_mem (rotate_mem left)⟩
  have right := next west east (by decide) (by decide) (by decide) left
  have top := next west north (by decide) (by decide) (by decide) left
  exact ⟨rot A,rotate_mem o,rotate_count A,rotate_card A,rotate_nf nf,rotate_fit50 boxed,rotate_mem right,rotate_mem top⟩

theorem representative50 (s : Strategy) (n : ℕ) (late : 17 ≤ n) :
    ∃ (B : Finset V) (z : Strategy), origin ∈ B ∧ Fits B n ∧ Normal B 18 ∧ Positioned B ∧
      (∀ j ≤ n, burn z j = ball B j) ∧ Fitted50 s n B := by
  have source : Fits (burn s n) n := fun _ h => necessary s h
  obtain ⟨A,o,fits,nf,within,_⟩ := normalize50 (origin_burn s n) source 18
  have r : Fitted50 s n A := by
    refine ⟨Equiv.refl D,fun _ => rfl,fun _ => rfl,?_⟩
    intro j hj v m i
    obtain ⟨x,hx,q⟩ := within j hj i v m
    rw [inside_game s hj] at hx
    exact q.trans (peak_lb _ hx)
  obtain ⟨B,p,c,_,norm,boxed,pos⟩ := align50 r o (fits 1 (by omega)) nf
  have cap : Fits B n := fun j hj => (c j).le.trans (fits j hj)
  obtain ⟨z,play⟩ := realize p cap
  exact ⟨B,z,p,cap,norm,pos,play,boxed⟩

#print axioms representative50
end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Carry50.lean

```lean
import Fitted50
import Early

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n j : ℕ}

theorem rotate_bound50 (s : Strategy) (n : ℕ) (late : 17 ≤ n) :
    ∃ (z : Strategy) (σ : D ≃ D), Reached z 0 ∧
      (∀ i, σ (opp i) = opp (σ i)) ∧
      ∀ j ≤ n, ∀ i, M z j i ≤ M s j (σ i) ∧ H z j i ≤ H s j (σ i) + 1 := by
  obtain ⟨B,p,o,fits,nf,pos,play,σ,op,bo,le⟩ := representative50 s n late
  have init : Reached p 0 := low ⟨o,fun k h => fits k (by omega)⟩ nf pos
    (fun k h => play k (by omega))
  refine ⟨p,σ,init,op,?_⟩
  intro j hj i
  have b : M p j i ≤ M s j (σ i) := by
    apply peak_le
    intro v m
    rw [play j hj] at m
    exact le j hj v m i
  have x := bonus_upper p j i
  have y := short_step s j (σ i)
  change 2*M s j (σ i) - bonus (σ i) ≤ H s j (σ i) at y
  rw [bo] at y
  exact ⟨b,by omega⟩

theorem transfer50 (s : Strategy) (n : ℕ) (late : 17 ≤ n) :
    ∃ z : Strategy, Reached z 0 ∧ ∀ j ≤ n,
      mass z j univ ≤ mass s j univ ∧ high z j ≤ high s j + 6 ∧
      ∀ d : D, ∃ e : D, span z j e ≤ span s j d + 2 := by
  obtain ⟨z,σ,init,op,le⟩ := rotate_bound50 s n late
  refine ⟨z,init,?_⟩
  intro j hj
  have u := le j hj
  refine ⟨?_,?_,?_⟩
  · unfold mass
    rw [← Equiv.sum_comp σ (M s j)]
    exact sum_le_sum (fun i _ => (u i).1)
  · unfold high
    rw [← Equiv.sum_comp σ (H s j)]
    have h := sum_le_sum (s:=univ) (fun i _ => (u i).2)
    rw [sum_add_distrib] at h
    have cnt : (∑ _i : D, (1:ℤ)) = 6 := by decide
    rwa [cnt] at h
  intro d
  obtain ⟨e,rfl⟩ := σ.surjective d
  have h := (u e).2
  have g := (u (opp e)).2
  rw [op] at g
  refine ⟨e,?_⟩
  unfold span
  omega

#print axioms rotate_bound50
#print axioms transfer50
end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Reach50.lean

```lean
import Carry50
import Results40
import Uniform49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

/-- Count the coordinate support at both ends of one step. -/
theorem joint50 (s : Strategy) (j : ℕ) :
    high s (j+1) ≤ mass s j univ + mass s (j+1) univ + 3 := by
  have localBound (i : D) (_ : i ∈ (univ : Finset D)) :
      H s (j+1) i ≤ M s j i + M s (j+1) i + (if i.val < 3 then 0 else 1) := by
    have a := upper s j i
    have b := upper s (j+1) i
    have c := height_change s j i
    omega
  have z := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib] at z
  have cnt : ∑ i : D, (if i.val < 3 then (0:ℤ) else 1) = 3 := by decide
  rw [cnt] at z
  exact z

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {j t B : ℕ}

theorem progress30 (s : Strategy) (t : ℕ) (lt : t < 30) :
    1 ≤ (plus s t univ).card := by
  by_cases early : t < 17
  · exact progress17 s t early
  by_contra! none
  have h := width_ceiling49 (s:=s) (t:=t) (by omega)
  obtain ⟨z,init,cmp⟩ := transfer50 s (t+1) (by omega)
  have u := (cmp (t+1) le_rfl).1
  have a := (bridge91 (verified39 init)).2.2 (t+1) (by omega) (by omega)
  have c := total_bound z (t+1)
  have y := plus_mass s t univ
  omega

/-- Reachability can be used afresh at any fixed time, including after the opening. -/
theorem first50 (s : Strategy) (j : ℕ) (early : j ≤ 17) :
    (j:ℤ) + 2 ≤ need s j := by
  by_cases sm : j < 4
  · have h := start_quota s j (by omega) (by intro r;omega)
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> exact h
  obtain ⟨z,init,cmp⟩ := transfer50 s 17 le_rfl
  have v := (cmp j early).1
  have w := (bridge91 (verified39 init)).2.2 j (by omega) (by omega)
  obtain _|t := j
  · omega
  have a := joint50 z t
  have b := progress17 z t (by omega)
  have c := plus_mass z t univ
  unfold need
  omega

theorem triangle50 (s : Strategy) (t : ℕ) (early : t ≤ 18) :
    (t+1)*(t+2)/2 + freed s t ≤ (burn s t).card := by
  induction t with
  | zero =>
    simp only [freed,range_zero,sum_empty,add_zero]
    exact card_pos.mpr ⟨_,origin_burn s 0⟩
  | succ j ih =>
    have a := ih (by omega)
    have b := first50 s j (by omega)
    have c := Load.step s j
    have g : freed s (j+1) = freed s j + (j+1-(seen s j).card) :=
      sum_range_succ _ _
    rw [show (j+1+1)*(j+1+2) = (j+1)*(j+2)+2*(j+2) by ring]
    omega

#print axioms joint50
#print axioms progress30
#print axioms first50
#print axioms triangle50
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Curve50.lean

```lean
import Reach50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s z : Strategy} {B k j q m n : ℕ}

/-- Subtract every unit of unused cumulative exposure capacity, including late dates. -/
noncomputable def net50 (s : Strategy) (n : ℕ) : ℤ := (burn s n).card - (freed s n : ℤ)

theorem earn50 (cmp : mass z j univ ≤ mass s j univ) :
    net50 s j + need z j ≤ net50 s (j+1) := by
  have a := Load.step s j
  have g : freed s (j+1) = freed s j + (j+1-(seen s j).card) :=
    sum_range_succ _ _
  unfold need at *
  unfold net50
  omega

theorem pair50 (raw : Stage39 z) (op : Opening40 z B)
    (lo : 17 ≤ j) (hi : j+18 ≤ B) :
    (j:ℤ)+20 ≤ need z (j-1) + need z j := by
  have a : 3*(j:ℤ)+18 ≤ high z j := by
    by_cases small : j ≤ 99
    · have := (bridge91 raw).2.2 j small (by omega)
      omega
    have h := steady40 raw op (show 99 ≤ j by omega) (by omega)
    unfold excess39 at h
    omega
  have w := joint50 z (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at w
  unfold need
  omega

theorem curve50 (raw : Stage39 z) (op : Opening40 z B)
    (cmp : ∀ i < 18+2*k, mass z i univ ≤ mass s i univ)
    (bound : 35+2*k ≤ B) :
    190+(k:ℤ)*(k+38) ≤ net50 s (18+2*k) := by
  induction k with
  | zero =>
    have a := triangle50 s 18 le_rfl
    change (190 : ℤ) ≤ net50 s 18
    unfold net50
    omega
  | succ k ih =>
    have a := ih (fun i l => cmp i (by omega)) (by omega)
    have b := earn50 (cmp (18+2*k) (by omega))
    have c := earn50 (cmp (18+2*k+1) (by omega))
    have y := pair50 raw op (j:=18+2*k+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at y
    rw [show 18+2*(k+1)=18+2*k+1+1 by omega,Nat.cast_succ,
        show ((k:ℤ)+1)*(k+1+38) = (k:ℤ)*(k+38)+2*k+39 by ring]
    omega

theorem tail50 (q : ℕ) (hi : 2*(n:ℤ)+2*(q:ℤ)-1 ≤ high z n)
    (cmp : ∀ i < n+2*q, mass z i univ ≤ mass s i univ) :
    net50 s n + (q:ℤ)*(q+1) ≤ net50 s (n+2*q) := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    have first := (advance_quota (s:=z) (q:=q+1) (n:=n) (by omega) (by omega)).2
    have second := (advance_quota (s:=z) (q:=q+1) (n:=n+1) (by omega) (by omega)).2
    change high z (n+1)+1 ≤ high z (n+2) at second
    have x := total_bound z n
    have y := total_bound z (n+1)
    have a := earn50 (cmp n (by omega))
    have b := earn50 (cmp (n+1) (by omega))
    have later := ih (n:=n+2) (by omega) (fun i l => cmp i (by omega))
    change net50 s (n+1) + need z (n+1) ≤ net50 s (n+2) at b
    unfold need at a b
    rw [show n+2*(q+1)=n+2+2*q by omega,Nat.cast_succ,
        show ((q:ℤ)+1)*(q+1+1) = (q:ℤ)*(q+1)+2*(q+1) by ring]
    omega

#print axioms earn50
#print axioms pair50
#print axioms curve50
#print axioms tail50
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Volume50.lean

```lean
import Curve50
import Checkpoint43

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s z : Strategy} {B k j q m n a b : ℕ}

theorem level50 (raw : Stage39 z) (op : Opening40 z B)
    (par : 2*q-1 ≤ B) (lowB : 118 ≤ B) (lo : B ≤ j+18)
    (hi : j ≤ 3*B+1) (left : 2*q ≤ j+18) (right : j+2*q < 4*B+2) :
    (q:ℤ)+1 ≤ need z j := by
  by_cases odd : B+1 = 2*q
  · have h := high_count40 raw op (j:=j) (by omega) (by omega) (by omega)
    omega
  have h := steady40 raw op (n:=j) (by omega) hi
  have c := total_bound z j
  unfold excess39 at h
  unfold need
  omega

theorem plateau50 (raw : Stage39 z) (op : Opening40 z B)
    (par : B ≤ 2*q) (adj : 2*q ≤ B+1) (lowB : 118 ≤ B)
    (ia : a+18 = 2*q) (ib : b+2*q = 4*B+2)
    (cmp : ∀ i < b, mass z i univ ≤ mass s i univ) :
    net50 s a + (b-a : ℕ)*(q+1:ℤ) ≤ net50 s b := by
  have gain (r : ℕ) (ar : a ≤ r) (rb : r ≤ b) :
      net50 s a + (r-a : ℕ)*(q+1:ℤ) ≤ net50 s r := by
    induction r,ar using Nat.le_induction with
    | base => simp
    | succ j lo ih =>
      have h := ih (by omega)
      have v := level50 raw op (j:=j) (q:=q) (by omega) lowB (by omega) (by omega)
        (by omega) (by omega)
      have w := earn50 (cmp j (by omega))
      rw [show j+1-a=j-a+1 by omega,Nat.cast_succ,add_mul,one_mul]
      omega
  exact gain b (by omega) le_rfl

set_option maxHeartbeats 600000 in
theorem volume50 (s : Strategy) (rule : ∀ {z : Strategy}, Reached z 0 → Opening40 z B)
    (par : B ≤ 2*q) (adj : 2*q ≤ B+1) (lowB : 118 ≤ B)
    (ia : a+18 = 2*q) (ik : 18+2*k = a) (ib : b+2*q = 4*B+2) :
    190+(k:ℤ)*(k+38)+(b-a : ℕ)*(q+1:ℤ)+(q:ℤ)*(q+1) ≤ net50 s (4*B+2) := by
  obtain ⟨z,init,cmp⟩ := transfer50 s (4*B+2) (by omega)
  have raw := verified39 init
  have op := rule init
  have c := curve50 raw op (k:=k) (fun i h => (cmp i (by omega)).1) (by omega)
  rw [ik] at c
  have p := plateau50 raw op par adj lowB ia ib (fun i h => (cmp i (by omega)).1)
  have start : 2*(b:ℤ)+2*(q:ℤ)-1 ≤ high z b := by
    have h := steady40 raw op (show 99 ≤ 3*B+1 by omega) le_rfl
    unfold excess39 at h
    by_cases odd : B+1 = 2*q
    · rw [show b=3*B+1 by omega]
      omega
    have y := (advance_quota (s:=z) (n:=3*B+1) (q:=1) (by omega) le_rfl).2
    rw [show b=3*B+1+1 by omega]
    omega
  have t := tail50 q start (fun i h => (cmp i (by omega)).1)
  rw [ib] at t
  omega

theorem sites29154 (s : Strategy) : 29154 + freed s 542 ≤ (burn s 542).card := by
  have h := volume50 (B:=135) (k:=50) (q:=68) (a:=118) (b:=406)
    s opening135 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (29154:ℤ) ≤ net50 s 542 at h
  unfold net50 at h
  omega

theorem horizon428 {K : ℕ} (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ K) :
    Contained (play s (3*K-428)) ∧ burn s (3*K-428) = burn s m := by
  have := (guards542 stop).trans budget
  have a := sites29154 s
  exact Geom.horizon_volume (u:=542) stop budget (by omega) (by omega) (by omega)

#print axioms volume50
#print axioms sites29154
#print axioms horizon428
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Bank54.lean

```lean
import Receipt54
import Volume50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {j n : ℕ}

theorem persistent54 (init : Align.Reached s 0) (raw : Stage39 s) (op : Opening40 s 165) (late : 99 ≤ n)
    (early : n ≤ 514) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((165:ℤ) ≤ excess39 s n ∧
      (679 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 op)
  | succ j h ih =>
    have step := high_step s j
    have paid : (165:ℤ) ≤ excess39 s j ∧
        (679 ≤ high s j - (j:ℤ) ∨ ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card) ∨
        (∀ r < j+1, 3 ≤ (moves s r).card) := by
      rcases ih (by omega) with prev|prev
      · by_cases dense : 3 ≤ (moves s j).card
        · refine Or.inr ?_
          intro r hr
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with l|l
          · exact prev r l
          exact l.symm ▸ dense
        exact Or.inl ⟨(op.2 _ prev (lt_of_not_ge dense)).2.1,Or.inr
          (fun r _ l => le_trans (by decide) (prev r l))⟩
      exact Or.inl prev
    rcases paid with ⟨g,z⟩|all'
    · right
      have amt := op.1
      unfold excess39 at *
      by_cases high : 679 ≤ high s j - (j:ℤ)
      · have c := (advance_quota (s:=s) (n:=j) (q:=1) (by omega) (by decide)).2
        exact ⟨by omega,Or.inl (by omega)⟩
      have prior := z.resolve_left high
      have two : 2 ≤ (moves s j).card := by
        by_contra! tiny
        have f := need_bound s j
        have x := total_bound s j
        unfold need at f
        obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (front s j univ).card by omega)
        obtain ⟨d,_,act⟩ := nonzero p hp
        apply high
        apply sole_floor54 raw init h prior (d:=d)
        refine ⟨act,?_⟩
        intro i a
        by_contra ne
        have large : 1 < (moves s j).card := one_lt_card.mpr
          ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩,d,mem_filter.mpr ⟨mem_univ _,act⟩,ne⟩
        omega
      refine ⟨by omega,Or.inr ?_⟩
      intro i hi hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|l
      · exact prior i hi l
      exact l.symm ▸ two
    exact Or.inl all'

theorem steady54 (init : Align.Reached s 0) (raw : Stage39 s) (op : Opening40 s 165) (late : 99 ≤ n)
    (early : n ≤ 514) : min (n+18:ℤ) 165 ≤ excess39 s n := by
  rcases persistent54 init raw op late early with dense|price
  · have h := (bridge91 raw).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1

theorem high_count54 (init : Align.Reached s 0) (raw : Stage39 s) (op : Opening40 s 165)
    (late : 99 ≤ j) (started : 165 ≤ j+17) (cap : j ≤ 513) :
    (165:ℤ) + 2 ≤ 2*need s j := by
  classical
  have base := (bridge91 raw).1
  have typical : high s j ≤ 2*need s j + 2*j - 1 := by
    have := total_bound s j
    unfold need
    omega
  by_cases high : (165:ℤ) < excess39 s j
  · unfold excess39 at high
    omega
  have ex : ∃ n, n < j ∧ (moves s n).card < 3 := by
    by_contra! dense
    have z := high_three_window s 99 j late (fun r _ h => dense r h)
    unfold excess39 at high
    omega
  let n := Nat.find ex
  obtain ⟨nj,small⟩ : n < j ∧ (moves s n).card < 3 := Nat.find_spec ex
  have prior : ∀ k < n, 3 ≤ (moves s k).card :=
    fun k h => le_of_not_gt fun e => Nat.find_min ex h ⟨h.trans nj,e⟩
  obtain ⟨n99,start,_⟩ := op.2 n prior small
  have result := persistent54 init raw op late (by omega)
  have keep := result.resolve_left (fun dense => (not_le_of_gt small) (dense n nj))
  have many : ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card :=
    keep.2.resolve_left (by unfold excess39 at high;omega)
  obtain ⟨t,et⟩ : ∃ t, j=t+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  subst j
  have two (k : ℕ) (nk : n ≤ k) (kt : k ≤ t) : (moves s k).card = 2 := by
    have x := over_span (s:=s) nk 2 (fun r l h => many r (by omega) (by omega))
    have y := over_span (s:=s) (show k+1 ≤ t+1 by omega) 2 (fun r l h => many r (by omega) h)
    have z := high_step s k
    have w := many k (by omega) (by omega)
    unfold excess39 at high start
    omega
  obtain ⟨a,pair⟩ := fixed_interval40 prior (show n ≤ t by omega) two
  have := advance_pair40 (pair t (by omega) le_rfl)
  omega

#print axioms steady54
#print axioms high_count54
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Surplus54.lean

```lean
import Calendar52
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t : ℕ} {a b c : D}

set_option maxHeartbeats 3500000 in
/-- Let N and U be the restart dates of the isolated direction and
the direction opposite it. At the first turn with three advances
between these dates, b and −a both advance. The third advance is
either c or −c. The intervening four-advance turns finance its delay. -/
theorem row54 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i)
    (gap : lastIdle s t a < t) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    let gain := surplusH s u - surplusH s n
    (u:ℤ) - n ≤ gain ∨
    high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 ∨
    (high s n - 2*(n:ℤ) ≤ H s n b + H s n c + gain - 1 ∧
      2*H s n b + 2*H s n c + H s n (opp a) ≤ H s n a + 2*(n:ℤ) + gain + 2 ∧
      H s t (opp c) + 2 ≤ t) := by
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
      exact Or.inr ⟨by omega,by omega,slow⟩
    have oc : ¬active s r c := fun h => early r rt ⟨three,c,h,ag⟩
    have only (d : D) (h : active s r d) : d=opp a ∨ d=b ∨ d=opp c := by
      rcases cover d h with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact (oc (e ▸ h)).elim
      exact Or.inr (Or.inr e)
    have x := row50 p.1 nr kick ab ag oa only
    left
    have h := height_mono s a ru.le
    unfold span at x
    omega
  left
  have tall := over_span (s:=s) nu.le 4 (by
    intro i ni iu
    have z := dense i (by omega)
    have q : (moves s i).card ≠ 3 := fun e => ex ⟨i,ni,iu,e⟩
    omega)
  unfold gain surplusH
  omega

set_option maxHeartbeats 6500000 in
theorem surplus54 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 36 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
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
  have tr := row54 p prior (by omega)
  have branch : high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 ∨
      36 ≤ surplusH s t := by
    have choice := tr
    rcases choice with x|x|x
    · exact Or.inr (by
        have cap := last50 p prior
        simp only [offsetH,surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB x cap ⊢
        linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,x,cap])
    · exact Or.inl x
    right
    obtain ⟨x,iso,slow⟩ := x
    simp only [offsetH,surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB x iso ⊢
    linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
      ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
      angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
      lossD,ug',nb,eu,ec,fnA,fnB,step,x,iso,slow]
  rcases branch with row|win
  · have lt : n < t := lt_of_lt_of_le (run_order p prior).2 ut
    have dphase := move_parity ((idle_bounds s t (opp a)).2.2 n le_rfl lt)
    have bphase := move_parity ((idle_bounds s t b).2.2 n v.le lt)
    have ee : H s n (opp b) ≤ H s t (opp b) := height_mono _ _ nt
    have bill : H s n b + 2*M s t (opp b) + 2*paid s t (opp a) + 2*paid s t a +
        2 + surplusH s n ≥ 2*(n:ℤ) + 36 + bonus a := by
      change H s u a ≤ 2*paid s t a + 1 - bonus a at pa
      change H s n (opp a) ≤ 2*paid s t (opp a)+1-(1-bonus a) at pd
      unfold bonus_width span at fnB
      unfold surplusH at qn ⊢
      clear tr
      simp only [n,u] at dphase bphase ee fnB qn row pa pd ⊢
      omega
    simp only [offsetH,surplusH,baseH,n,u] at ud td tb ta ea qt angleA mm off bill ⊢
    linarith only [ud,td,tb,ta,ea,qt,angleA,mm,off,bill,fb,ma]
  exact win

#print axioms surplus54
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Timing55.lean

```lean
import Surplus54
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t r : ℕ} {a b c : D}
set_option maxHeartbeats 6500000 in
theorem floor55 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (p : pattern s t a b c) :
    36 ≤ surplusH s (lastIdle s t a) + t - lastIdle s t a := by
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
  have tr := row54 p prior (by omega)
  have branch : high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 ∨
      36 ≤ surplusH s (lastIdle s t a) + t - lastIdle s t a := by
    have choice := tr
    rcases choice with x|x|x
    · exact Or.inr (by
        have cap := last50 p prior
        simp only [offsetH,surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB x cap ⊢
        linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,x,cap])
    · exact Or.inl x
    right
    obtain ⟨x,iso,slow⟩ := x
    simp only [offsetH,surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB x iso ⊢
    linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
      ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
      angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
      lossD,ug',nb,eu,ec,fnA,fnB,step,x,iso,slow]
  rcases branch with row|win
  · have lt : n < t := lt_of_lt_of_le (run_order p prior).2 ut
    have dphase := move_parity ((idle_bounds s t (opp a)).2.2 n le_rfl lt)
    have bphase := move_parity ((idle_bounds s t b).2.2 n v.le lt)
    have ee : H s n (opp b) ≤ H s t (opp b) := height_mono _ _ nt
    have bill : H s n b + 2*M s t (opp b) + 2*paid s t (opp a) + 2*paid s t a +
        2 + surplusH s n ≥ 2*(n:ℤ) + 36 + bonus a := by
      change H s u a ≤ 2*paid s t a + 1 - bonus a at pa
      change H s n (opp a) ≤ 2*paid s t (opp a)+1-(1-bonus a) at pd
      unfold bonus_width span at fnB
      unfold surplusH at qn ⊢
      clear tr
      simp only [n,u] at dphase bphase ee fnB qn row pa pd ⊢
      omega
    simp only [offsetH,surplusH,baseH,n,u] at ud td tb ta ea qt angleA mm off bill ⊢
    linarith only [ud,td,tb,ta,ea,qt,angleA,mm,off,bill,fb,ma]
  exact win


/-- The surplus at every intermediate date in the last run is high
enough even if only four directions advance thereafter. -/
theorem run55 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (p : pattern s t a b c) (lo : lastIdle s t a ≤ r) (rt : r ≤ t) :
    36 ≤ surplusH s r + t - r ∧ surplusH s r + t - r ≤ surplusH s t := by
  have floor := floor55 initial prior p
  have u := (idle_bounds s t a).1
  have ur := other_axes s a lo (fun i e => prior i (e.trans_le rt))
  have end' := other_axes s a rt prior
  have a1 := uninterrupted lo rt
  have a2 := idle_run s t a
  have d1 := uninterrupted ((run_order p prior).2.le.trans lo) rt
  have d2 := uninterrupted (run_order p prior).2.le u
  unfold baseH at a2
  unfold surplusH at floor ⊢
  omega

theorem timing55 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) (rt : r ≤ t) (close : t ≤ r+8) :
    36 ≤ surplusH s r + t - r ∧ surplusH s r + t - r ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  have early := (Align.first initial p prior).2.2
  exact run55 initial prior p (by omega) rt

theorem four55 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) (low : surplusH s t ≤ 36) (rt : r < t) (close : t ≤ r+8) :
    (moves s r).card = 4 := by
  have x := timing55 initial prior sp rt.le close
  have y := timing55 initial prior sp (show r+1 ≤ t by omega) (by omega)
  unfold surplusH at x y low
  rw [high_step] at y
  omega

#print axioms floor55
#print axioms timing55
#print axioms four55
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Timing56.lean

```lean
import Timing55
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t r : ℕ} {a b c : D}
set_option maxHeartbeats 6500000 in
theorem floor56 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (p : pattern s t a b c) :
    18 ≤ (t:ℤ)-lastIdle s t (opp a) ∧
    36 ≤ surplusH s (lastIdle s t (opp a)) + H s (lastIdle s t a) a -
      H s (lastIdle s t (opp a)) a + t - lastIdle s t a := by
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
  have tr := row54 p prior (by omega)
  constructor
  · have cap := last50 p prior
    simp only [offsetH,surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap
    rcases tr with aux|aux|⟨aux,iso,slow⟩
    all_goals first
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,aux,iso,slow]
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,aux,cap]
  have branch : high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 ∨
      36 ≤ surplusH s (lastIdle s t (opp a)) + H s (lastIdle s t a) a -
      H s (lastIdle s t (opp a)) a + t - lastIdle s t a := by
    have choice := tr
    rcases choice with x|x|x
    · exact Or.inr (by
        have cap := last50 p prior
        simp only [offsetH,surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB x cap ⊢
        linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,x,cap])
    · exact Or.inl x
    right
    obtain ⟨x,iso,slow⟩ := x
    simp only [offsetH,surplusH,span,bonus_width,baseH,n,u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB x iso ⊢
    linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
      ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
      angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
      lossD,ug',nb,eu,ec,fnA,fnB,step,x,iso,slow]
  rcases branch with row|win
  · have lt : n < t := lt_of_lt_of_le (run_order p prior).2 ut
    have dphase := move_parity ((idle_bounds s t (opp a)).2.2 n le_rfl lt)
    have bphase := move_parity ((idle_bounds s t b).2.2 n v.le lt)
    have ee : H s n (opp b) ≤ H s t (opp b) := height_mono _ _ nt
    have bill : H s n b + 2*M s t (opp b) + 2*paid s t (opp a) + 2*paid s t a +
        2 + surplusH s n ≥ 2*(n:ℤ) + 36 + bonus a := by
      change H s u a ≤ 2*paid s t a + 1 - bonus a at pa
      change H s n (opp a) ≤ 2*paid s t (opp a)+1-(1-bonus a) at pd
      unfold bonus_width span at fnB
      unfold surplusH at qn ⊢
      clear tr
      simp only [n,u] at dphase bphase ee fnB qn row pa pd ⊢
      omega
    simp only [offsetH,surplusH,baseH,n,u] at ud td tb ta ea qt angleA mm off bill ⊢
    linarith only [ud,td,tb,ta,ea,qt,angleA,mm,off,bill,fb,ma]
  exact win



/-- The lower bound extrapolated at a rate of four per turn remains
valid even on dates preceding both restarts, from date 17 onward. -/
theorem timing56 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) (rt : r ≤ t) (late : 17 ≤ r) :
    36 ≤ surplusH s r + t - r := by
  obtain ⟨a,b,c,p⟩ := orient sp
  obtain ⟨time,floor⟩ := floor56 initial prior p
  by_cases old : r ≤ lastIdle s t (opp a)
  · have q := (q17 initial (fun k h => prior k (h.trans_le rt)) late).1
    omega
  rcases le_total (lastIdle s t a) r with h|h
  · exact (run55 initial prior p h rt).1
  have price := other_axes s a (show lastIdle s t (opp a) ≤ r by omega)
    (fun k e => prior k (e.trans_le rt))
  have full := uninterrupted (show lastIdle s t (opp a) ≤ r by omega) rt
  have end' := idle_run s t (opp a)
  have cost := rate_from s a h
  unfold baseH at end'
  unfold surplusH at floor ⊢
  omega

#print axioms floor56
#print axioms timing56
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Raise56.lean

```lean
import Bank54
import Timing56

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {j t : ℕ}

theorem rate56 (init : Align.Reached s 0) (raw : Stage39 s) (op : Opening40 s 165)
    (late : 99 ≤ j) (started : (∀ k < j, 3 ≤ (moves s k).card) → 165 < excess39 s j) (cap : j ≤ 513) :
    (165:ℤ) + 2 ≤ 2*need s j := by
  classical
  have typical : high s j ≤ 2*need s j + 2*j - 1 := by
    have := total_bound s j
    unfold need
    omega
  by_cases high : (165:ℤ) < excess39 s j
  · unfold excess39 at high
    omega
  have ex : ∃ n, n < j ∧ (moves s n).card < 3 := by
    by_contra! dense
    exact high (started dense)
  let n := Nat.find ex
  obtain ⟨nj,small⟩ : n < j ∧ (moves s n).card < 3 := Nat.find_spec ex
  have prior : ∀ k < n, 3 ≤ (moves s k).card :=
    fun k h => le_of_not_gt fun e => Nat.find_min ex h ⟨h.trans nj,e⟩
  obtain ⟨n99,start,_⟩ := op.2 n prior small
  have result := persistent54 init raw op late (by omega)
  have keep := result.resolve_left (fun dense => (not_le_of_gt small) (dense n nj))
  have many : ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card :=
    keep.2.resolve_left (by unfold excess39 at high;omega)
  obtain ⟨t,et⟩ : ∃ t, j=t+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  subst j
  have two (k : ℕ) (nk : n ≤ k) (kt : k ≤ t) : (moves s k).card = 2 := by
    have x := over_span (s:=s) nk 2 (fun r l h => many r (by omega) (by omega))
    have y := over_span (s:=s) (show k+1 ≤ t+1 by omega) 2 (fun r l h => many r (by omega) h)
    have z := high_step s k
    have w := many k (by omega) (by omega)
    unfold excess39 at high start
    omega
  obtain ⟨a,pair⟩ := fixed_interval40 prior (show n ≤ t by omega) two
  have := advance_pair40 (pair t (by omega) le_rfl)
  omega


theorem lift56 (init : Reached s 0) (prior : ∀ i < t, ¬splitAt s i)
    (sp : splitAt s t) (time : t ≤ 131) (lo : 115 ≤ j) (hi : j ≤ 130) :
    4*(j:ℤ)-95 ≤ high s j := by
  rcases persistent54 init (verified39 init) (opening165 init) (show 99 ≤ j by omega)
    (by omega) with dense|paid
  · rcases le_total j t with a|a
    · have h := timing56 init prior sp a (by omega)
      unfold surplusH at h
      omega
    have h := surplus54 init prior sp
    have y := high_three_window s t j a (fun i _ e => dense i e)
    unfold surplusH at h
    omega
  have h := paid.1
  unfold excess39 at h
  omega

theorem rich56 (init : Reached s 0) (prior : ∀ i < t, ¬splitAt s i)
    (sp : splitAt s t) (time : t ≤ 131) (lo : 131 ≤ j) (hi : j ≤ 513) :
    84 ≤ need s j := by
  have h := rate56 init (verified39 init) (opening165 init) (j:=j) (by omega) (by
    intro dense
    have w := high_three_window s t j (by omega) (fun k _ e => dense k e)
    have x := surplus54 init prior sp
    unfold surplusH at x
    unfold excess39
    omega) hi
  omega

theorem late56 (init : Reached s 0) (late : ∀ i < 132, ¬splitAt s i)
    (lo : 150 ≤ j) (hi : j ≤ 511) : 85 ≤ need s j := by
  classical
  have big : 2*(j:ℤ)+168 ≤ high s j := by
    by_cases ex : ∃ n, n < j ∧ (moves s n).card < 3
    · let n := Nat.find ex
      obtain ⟨nj,small⟩ : n < j ∧ (moves s n).card < 3 := Nat.find_spec ex
      have prior : ∀ k < n, 3 ≤ (moves s k).card :=
        fun k h => le_of_not_gt fun e => Nat.find_min ex h ⟨h.trans nj,e⟩
      have past : 132 < n := by
        by_contra! bad
        exact (not_le_of_gt small) (before_split s n (fun k h => late k (by omega)))
      have w := (firstPair54 init prior small).1
      have z := persistent54 init (verified39 init) (opening165 init) (show 99 ≤ j by omega)
        (by omega)
      rcases (z.resolve_left (fun dense => (not_le_of_gt small) (dense n nj))).2 with h|h
      · omega
      have b := over_span (s:=s) nj.le 2 (fun k l e => h k (by omega) e)
      omega
    have many : ∀ k < j, 3 ≤ (moves s k).card :=
      fun k h => le_of_not_gt fun e => ex ⟨k,h,e⟩
    have base := (bridge91 (verified39 init)).1
    have w := high_three_window s 99 j (by omega) (fun k _ e => many k e)
    omega
  have h := total_bound s j
  unfold need
  omega

#print axioms lift56
#print axioms rich56
#print axioms late56
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tally56.lean

```lean
import Raise56

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {a b t : ℕ}

theorem segment56 (ab : a ≤ b) (p : ℤ) (floor : ∀ i, a ≤ i → i < b → p ≤ need z i)
    (cmp : ∀ i ≤ 680, mass z i univ ≤ mass s i univ) (cap : b ≤ 680) :
    net50 s a + (b-a:ℕ)*p ≤ net50 s b := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ k l ih =>
    have y := ih (fun i h e => floor i h (by omega)) (by omega)
    have w := floor k l (by omega)
    have f := earn50 (cmp k (by omega))
    rw [show k+1-a=k-a+1 by omega,Nat.cast_succ,add_mul,one_mul]
    omega

set_option maxHeartbeats 800000 in
theorem firstBudget56 (init : Reached z 0) (prior : ∀ k < t, ¬splitAt z k)
    (sp : splitAt z t) (time : t ≤ 131)
    (cmp : ∀ i ≤ 680, mass z i univ ≤ mass s i univ) :
    37781 ≤ net50 s 514 := by
  have e := curve50 (verified39 init) (opening165 init) (k:=48)
    (fun i h => cmp i (by omega)) (by decide)
  change (4318:ℤ) ≤ net50 s 114 at e
  have add (j : ℕ) (lo : 114 ≤ j) (hi : j ≤ 128) :
      net50 s j + (2*(j:ℤ) - 91) ≤ net50 s (j+2) := by
    have w := lift56 init prior sp time (j:=j+1) (by omega) (by omega)
    have a := joint50 z j
    have x := earn50 (cmp j (by omega))
    have y := earn50 (cmp (j+1) (by omega))
    change net50 s (j+1) + need z (j+1) ≤ net50 s (j+2) at y
    unfold need at x y
    omega
  have e₁ := add 114 (by decide) (by decide)
  have e₂ := add 116 (by decide) (by decide)
  have e₃ := add 118 (by decide) (by decide)
  have e₄ := add 120 (by decide) (by decide)
  have x₁ := add 122 (by decide) (by decide)
  have x₂ := add 124 (by decide) (by decide)
  have x₃ := add 126 (by decide) (by decide)
  have x₄ := add 128 (by decide) (by decide)
  have w := lift56 init prior sp time (j:=130) (by decide) (by decide)
  have x := total_bound z 130
  have a := earn50 (cmp 130 (by decide))
  unfold need at a
  have y := segment56 (show 131 ≤ 514 by decide) 84
    (fun i l h => rich56 init prior sp time l (by omega)) cmp (by decide)
  change net50 s 131 + 32172 ≤ net50 s 514 at y
  change net50 s 114 + 137 ≤ net50 s 116 at e₁
  change net50 s 116 + 141 ≤ net50 s 118 at e₂
  change net50 s 118 + 145 ≤ net50 s 120 at e₃
  change net50 s 120 + 149 ≤ net50 s 122 at e₄
  change net50 s 122 + 153 ≤ net50 s 124 at x₁
  change net50 s 124 + 157 ≤ net50 s 126 at x₂
  change net50 s 126 + 161 ≤ net50 s 128 at x₃
  change net50 s 128 + 165 ≤ net50 s 130 at x₄
  change net50 s 130 + (mass z 130 univ + 2 - 130) ≤ net50 s 131 at a
  omega

theorem lateBudget56 (init : Reached z 0) (late : ∀ i < 132, ¬splitAt z i)
    (cmp : ∀ i ≤ 680, mass z i univ ≤ mass s i univ) :
    37991 ≤ net50 s 514 := by
  have a := curve50 (verified39 init) (opening165 init) (k:=65)
    (fun i h => cmp i (by omega)) (by decide)
  change (6885:ℤ) ≤ net50 s 148 at a
  have rate (i : ℕ) (lo : 148 ≤ i) (hi : i < 514) : 84 ≤ need z i := by
    have := high_count54 init (verified39 init) (opening165 init) (j:=i)
      (by omega) (by omega) (by omega)
    omega
  have x := segment56 (show 148 ≤ 150 by decide) 84
    (fun i l h => rate i l (by omega)) cmp (by decide)
  have y := segment56 (show 150 ≤ 512 by decide) 85
    (fun i l h => late56 init late l (by omega)) cmp (by decide)
  have w := segment56 (show 512 ≤ 514 by decide) 84
    (fun i l h => rate i (by omega) h) cmp (by decide)
  omega

theorem sites44753 (s : Strategy) : 44753 + freed s 680 ≤ (burn s 680).card := by
  classical
  obtain ⟨z,init,le⟩ := transfer50 s 680 (by decide)
  have cmp (j : ℕ) (h : j ≤ 680) := (le j h).1
  have floor : 37781 ≤ net50 s 514 := by
    by_cases ex : ∃ t, t < 132 ∧ splitAt z t
    · let t := Nat.find ex
      obtain ⟨l,sp⟩ : t < 132 ∧ splitAt z t := Nat.find_spec ex
      have prior : ∀ k < t, ¬splitAt z k := fun k h e =>
        Nat.find_min ex h ⟨h.trans l,e⟩
      exact firstBudget56 init prior sp (by omega) cmp
    exact le_trans (by decide : (37781:ℤ) ≤ 37991)
      (lateBudget56 init (fun i h r => ex ⟨i,h,r⟩) cmp)
  have h := steady54 init (verified39 init) (opening165 init)
    (n:=514) (by decide) le_rfl
  unfold excess39 at h
  have tail := tail50 (z:=z) (n:=514) 83 (by omega) (fun i l => cmp i (by omega))
  change net50 s 514 + 6972 ≤ net50 s 680 at tail
  unfold net50 at *
  omega

theorem horizon528 {m K : ℕ} (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ K) :
    Contained (play s (3*K-528)) ∧ burn s (3*K-528) = burn s m := by
  have := (guards681 stop).trans budget
  have a := sites44753 s
  exact Geom.horizon_volume (u:=680) stop budget (by omega) (by omega) (by omega)

#print axioms firstBudget56
#print axioms lateBudget56
#print axioms sites44753
#print axioms horizon528
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```
