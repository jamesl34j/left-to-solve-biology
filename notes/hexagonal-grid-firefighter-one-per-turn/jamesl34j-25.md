# One firefighter on the honeycomb requires at least 849 guards

Partial Lean result by jamesl34j with Codex GPT-6. The [open problem](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) asks whether one firefighter per turn can ever contain a single initial fire. We use the one-origin game of [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). The turn number counts one protection followed by one spread. The proofs allow early protection and wasted turns.

| Lean theorem in Align | What holds for every strategy |
| --- | --- |
| guards849, date849 | The exterior boundary of any final burned set has at least 849 sites. Containment requires at least 849 turns |
| sites59061 | At least 59,061 sites burn by turn 680, up from 52,245 |
| sites64437 | At least 64,437 sites burn by turn 765, up from 54,094 |
| sites66201 | At least 66,201 sites burn by turn 848 |
| lateCurve70 | A bound for every date from 652 to 849 |
| horizon640 | A win with final boundary at most $K$ reaches containment with the same burned set by $3K-640$ |

The old guard bound was 766 in [desk 21937](https://github.com/jamesl34j/left-to-solve-biology/blob/be9b41f81f13e2a0430eeae38a20a0d31bc5e015/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-21.md). The results below start from that note. The first sparse pair is more costly than the old estimate allowed. We also track whether a direction that stopped advancing at that pair later returned to a different pair. For the count of burned sites we charge adjacent turns together. The bounds are lower limits. Neither an infinite exclusion nor a winning strategy is claimed.

## Crossing the first sparse turn

Let $h_i(k)$ denote the six heights, $H(k)=\sum_i h_i(k)$, $q(k)=H(k)-3k$. In the normalized opening assumed by Align.Reached, let $n$ be the first turn with at most two advances. Let $t$ be the first split. Then
$$
 n+q(n)\ge n+q(t)\ge195,\qquad q(n)\ge37.
$$
The sparse turn advances exactly two adjacent directions $i,j$ with $i$'s run the older of the two. Write $d$ for the neighbor of $i$ on the other side, $f=n-h_i(n)$, $L=h_{-i}(n)+h_{-j}(n)+n-h_d(n)$ and $W=3(n+q(n))$. The same argument gives
$$
 W+L-3f\ge590,\qquad
 W+L-3f\ge591\quad\text{or}\quad W+2L-6f\ge595.
$$
These are Front.haul70O and Front.package70O. They replace 176, 520 and 529/528 in the corresponding opening estimates. The FirstBill60 parameter is 587 because the definition adds three.

### How the older direction constrains the interval

Let $r$ be the restart date of $j$. By short60 and critical50 there is a critical split at $t\le v<r\le n$. Use *local* names $a,b,g,-a,-b,c$ around that split, where $g=-c$, the moving directions are $a,b,-a$, $a=\pm d$, and
$$
 h_a(v)+h_{-a}(v)=v+q(v),\qquad h_b(v)+h_g(v)+h_{-b}(v)+h_c(v)=2v.
$$
First suppose $i$ runs from $v$ through $n$. Then $i=b,j=g,d=a$ by orientation70O. Abbreviate $A=h_a,B=h_b,G=h_g,D=h_{-a},E=h_{-b},C=h_c$, and $F=D(v)+B(v)-G(v)$. The deficit $f=v-B(v)$ stays constant. Set $\delta=q(n)-q(v)\ge0$.

* At $n$ charge $g$'s run and apply the one-direction capacity bound to $b$, keeping the height of the idle neighbor $a$. In twoCharge70O this gives $H(n)+B(n)+G(r)\le 2n+A(n)+2G(n)+\beta_a$, where $\beta_a\in\{0,1\}$. Substituting the two run lengths and $G(r)-G(v)\le r-v-1$ yields
  $$
  A(n)-A(v)\ \ge\ F+\delta+r-v.
  $$
* Take the first date $z$ in $[r,n)$ with $a$ active and every mover among $a,b,g$. At $z$, charge $g$ and project the remaining pair onto the $c$ axis. In threeCharge70O this gives $A(z)+B(z)+D(z)+E(z)+G(r)\le 2z+G(z)+1$. Monotonicity of $D,E$ now gives
  $$
  2(z-v)\ \ge\ q(v)+E(v)-f+r-v-1+A(z)-A(v).
  $$
* Before $z$ in this interval every advance of $a$ requires at least four movers. Thus $A(z)-A(v)\le r-v+\delta$. Combine the last two displays with $A(n)-A(z)\le n-z$. If there is no such $z$, the same argument up to $n$ implies $F\le0$, and speed_bill suffices.

In either case slide70O proves
$$
 2n\ \ge\ 2r+q(n)+E(v)-f+2F-1.
$$

### Transport to the first split

Suppose the run of $b$ through $v$ goes back to $t$. Write $L(k)=E(k)+C(k)+k-A(k)$, which is nondecreasing. The critical equalities imply $F=q(v)+L(v)-2f$. Also repeat60 gives $r-1\ge2q(v)+L(t)-2f$. Hence
$$
 2(n+q(t))\ \ge\ 1+T,\qquad
 T=9q(t)+4L(t)+E(t)-9f.
$$
This is return70O. For the opening prices, orbit70O enumerates six possible orientations at the critical split relative to the first split. The older direction $b$ must already be active at $t$. Using the same first-split accounting as prices61, plus other_axes on the first split's own axis between the latest restart and $t$, prices70O proves $T\ge389$ in every orientation. When the orientations agree, it also proves $3T+2(L(t)-3f)\ge1177$ and $3T+4(L(t)-3f)\ge1187$. For the other orientations either $3T+2(L(t)-3f)\ge1296$ or $T\ge485$. In the latter case $B(n)+q(n)\ge f+150$ by the critical age bound and speed_bill, giving $B(n)+q(n)\ge197$. These inequalities imply the stated height prices.

Two remaining cases admit direct bounds.

* If $b$ runs through $v$ to $n$ but its restart at $v$ or earlier is at least $t$, age50 gives $v\ge t+2q(v)$. Using $t\ge47$ and speed_bill yields $B(n)+q(n)\ge197$.
* If both sparse directions have missed since $v$, both_runs39 gives $n\ge r+\operatorname{lastIdle}_i(n)+q(n)+1$. In particular $n+q(t)\ge225$. At $v$, ageFloor70O gives $B(v)\ge2q(v)$ and $v+G(v)+1\ge4q(v)$. The transverse pair satisfies $3h_i(v)+h_{-i}(v)+h_{-j}(v)\ge B(v)+G(v)$. Transporting this through the two runs gives $W+L-3f\ge597$ by late70O.

## Controlling a later switch

Use $Q(k)=H(k)-2k$. As in the earlier derivation, let $m$ be the first date with just one moving direction $d$, and $u$ the start of its final continuous run up to that date. At the first two-mover date $v$ of that run let $j$ be the other mover. The earlier first pair occurs at $n\le u$. Set $A=Q(n)$, $S=Q(v)$ and $L=S-(v-u)$.

We prove $2S+u\ge846$. Suppose it were at most 845. Support70 removes the old upper cap on the opening parameter in Support62. For a hypothetical restart of $j$ after $n$, let $p$ start its last run and $y$ be the first pair from $p$ through $v$. If $y>u$, the two windows from $p$ to $y$ and $y$ to $v$ would both be dense. Their combined cost and the age bound give a contradiction. If $y\le u$, Price62 applies and gives $y+2Q(y)\ge3\cdot195+69$. Accounting for the intervening windows again contradicts the assumed price. Thus $j$ runs continuously from $n$, and its companion at $v$ is adjacent.

Write $c$ for the other neighbor of $j$. If $c$ did not move at $n$, Switching70 gives at least one of
$$
 h_c(v)-h_c(n)\le S-A,\qquad
 A+h_j(n)-h_d(n)-h_c(n)\le L-A+1 .
$$
Indeed, if all advances of $c$ between $n$ and $v$ occur on dates with at least three moving directions, each costs at least one increase of $Q$. Otherwise take its earliest two-mover date $y$ in this interval. It precedes $u$. Denote the start of the current run of $c$ by $p$. The dates from $p$ to $y-1$ are dense by minimality. The slope bound at $y$ gives $Q(y)+h_j(y)-h_d(y)-h_c(y)\le y-p+1$. The left side is nondecreasing while $j$ moves, and $y-p\le L-A$. This proves the alternative. Late70 combines these two inequalities with the senior and junior charges at $n$, treating the four orientations separately. All the linear combinations are checked in Lean.

Now the previous run-end bound gives $H(m)-m\ge847$. Receipt54 adds two, and normalizing a feasible final set as in the earlier notes transfers the resulting bound of 849 to arbitrary strategies.

## Counting sites two turns at a time

As in the previous count, $V(j)$ is the cumulative number burned by $j$ minus the sum of unused exposure allowances through $j$. Each term of that allowance is the turn number minus the number of guards ever exposed by then. We use a single normalized comparison play through date 848. For this play Joint50 implies
$$
 V(j+2)-V(j)\ge Q(j+1)+2 .
$$
Summing this inequality on disjoint pairs captures the extra unit when the lower bound on $Q$ is odd.

* If the first split is by 157, $Q(j)\ge\min(2j-121,195)$ from 140 through 652. Starting with $V(140)\ge6229$, nine pairs add at least 1611 and another 247 pairs add at least 48,659.
* Otherwise $Q(j)\ge196$ on dates 178 through 651. Starting at $V(152)\ge7225$, thirteen pairs add at least 2405 and another 237 add at least 46,926.

Thus $V(652)\ge56,499$ in both cases. From date 652 through 848 the height sum stays at least $j+847$. For $0\le q\le98$ the resulting bounds are
$$
 V(652+2q)\ge56499+q(197-q),\qquad
 V(653+2q)\ge56597+q(196-q).
$$
The earlier volume horizon in Checkpoint43, using the area estimates from [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), now applies with date 848 and saving 640.

## Lean replay

Use Lean 4.33.1, the pinned Mathlib and the dependencies of desk 21937 through Volume62. Prior work on the model, queue, normalization, projections, prefix certificates, area and volume bounds is credited in that chain. Extract the following modules under their headings in order, leaving each compiled dependency on LEAN_PATH. The namespace prefix is Bio.hexagonal_grid_firefighter_one_per_turn. Check the exit status and axiom reports for each module X.

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Only propext, Classical.choice and Quot.sound occur in the reported dependencies. This partial result also needs independent review.

## Charge70O.lean

```lean
import Calendar61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- Inequality paid by the turn at which only the two adjacent movers remain.
The older direction is b and the later one is opp c. -/
theorem twoCharge70O (h : sides a b c) (rn : r ≤ n)
    (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c) :
    high s n + H s n b + H s r (opp c) ≤
      2*(n:ℤ) + H s n a + 2*H s n (opp c) + bonus a := by
  have rev : sides b (opp c) a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have ne : b ≠ opp c := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have off : ¬active s n a := by
    intro act
    have p := two _ act
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert p <;> fin_cases a <;> decide
  have mon := open_side rev ab ag off
  obtain ⟨k,e,miss⟩ := kick
  have paid := last_charge ne two rn (.inr ⟨k,e.symm,miss⟩)
  unfold need at paid
  rw [side_mass s n h] at paid
  rw [side_high s n h]
  obtain ⟨_,bc,bd,be,bg,_⟩ := sign_pattern h
  have d := bonus_upper s n (opp a)
  have f := bonus_upper s n (opp b)
  have l := bonus_upper s n c
  have g := bonus_upper s r (opp c)
  have gn : 2*M s n (opp c) - bonus (opp c) ≤ H s n (opp c) := short_step _ _ _
  omega

/-- At a triple a,b,opp c we can still remove the later mover and project
the remaining two onto the c axis. -/
theorem threeCharge70O (h : sides a b c) (rz : r ≤ z)
    (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (aa : active s z a) (ab : active s z b)
    (tri : ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c) :
    H s z a + H s z b + H s z (opp a) + H s z (opp b) + H s r (opp c) ≤
      2*(z:ℤ) + H s z (opp c) + 1 := by
  have out : opp c ∉ ({a,b} : Finset D) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have off : ¬active s z c := by
    intro act
    have p := tri _ act
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert p <;> fin_cases a <;> decide
  have charge := keep_pair50 rz kick {a,b} out (by
    intro i act
    rcases tri _ act with rfl|rfl|rfl <;> simp)
  have proj := proj_card s z h
  rw [stationary off] at proj
  unfold need at charge
  rw [side_mass s z h] at charge
  obtain ⟨_,_,bd,be,bg,_⟩ := sign_pattern h
  have ab2 := both_endpoints h aa ab
  have d := bonus_upper s z (opp a)
  have e := bonus_upper s z (opp b)
  have g := bonus_upper s r (opp c)
  have gn : 2*M s (z+1) (opp c) - bonus (opp c) ≤ H s (z+1) (opp c) := short_step _ _ _
  have up := height_change s z (opp c)
  omega

/-- The required growth in a before the first two-mover turn. -/
theorem catch70O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c)) :
    H s n a - H s v a ≥ H s v (opp a) + H s v b - H s v (opp c) +
      (surplusH s n - surplusH s v) + ((r:ℤ)-v) := by
  have cost := twoCharge70O p.1 rn kick ab ag two
  have hb := height_run (vr.le.trans rn) rb
  have hg := height_run rn rg
  have g := rate_from s (opp c) (show v+1 ≤ r by omega)
  have missed := (pat_quiet p).2.1
  unfold active at missed
  have one : bonus a ≤ 1 := by unfold bonus; split <;> decide
  unfold span at eq
  unfold surplusH
  omega

#print axioms twoCharge70O
#print axioms threeCharge70O
#print axioms catch70O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Window70O.lean

```lean
import Charge70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- Prior to a triple of a,b,opp c, every a advancement costs
at least one extra mover once b and opp c both run continuously. -/
theorem wait70O (h : sides a b c) (rz : r ≤ z)
    (many : ∀ k < z, 3 ≤ (moves s k).card)
    (rb : ∀ k, r ≤ k → k < z → active s k b)
    (rg : ∀ k, r ≤ k → k < z → active s k (opp c))
    (prior : ∀ k, r ≤ k → k < z → active s k a →
      ¬∀ i, active s k i → i=a ∨ i=b ∨ i=opp c) :
    H s z a - H s r a ≤ surplusH s z - surplusH s r := by
  induction z,rz using Nat.le_induction with
  | base => simp
  | succ k rk ih =>
    have prev := ih (fun i f => many i (by omega)) (fun i l f => rb i l (by omega))
      (fun i l f => rg i l (by omega)) (fun i l f => prior i l (by omega))
    unfold surplusH at prev ⊢
    rw [high_step]
    by_cases aa : active s k a
    · have ex := prior k rk (by omega) aa
      push Not at ex
      obtain ⟨i,act,ia,ib,ig⟩ := ex
      have sub : {i,a,b,opp c} ⊆ moves s k := by
        have b' := rb k rk (by omega)
        have g' := rg k rk (by omega)
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl|rfl <;> simp [moves] <;> assumption
      have size : ({i,a,b,opp c} : Finset D).card = 4 := by
        have ne : a ≠ b ∧ a ≠ opp c ∧ b ≠ opp c := by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
        simp [ia,ib,ig,ne.1,ne.2.1,ne.2.2]
      have large := card_le_card sub
      have up := height_change s k a
      omega
    have large := many k (by omega)
    unfold active at aa
    omega

/- Cost of preserving the older direction across a critical split up
to the first sparse turn. The last two summands measure delay between
the critical split and restart and additional surplus. -/
set_option maxHeartbeats 1600000 in
theorem slide70O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, k+1=r ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 0 ≤ surplusH s v)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c)) :
    2*(n:ℤ) ≥ 2*(r:ℤ) + surplusH s n + H s v (opp b) - ((v:ℤ)-H s v b) +
      2*(H s v (opp a)+H s v b-H s v (opp c)) - 1 := by
  classical
  have due := catch70O p eq vr rn kick ab ag two rb rg
  have a0 := rate_from s a vr.le
  have q0 := high_three_window s v r vr.le (fun k _ h => many k (h.trans_le rn))
  have q1 := high_three_window s r n rn (fun k _ h => many k h)
  let ok := fun z => r ≤ z ∧ z < n ∧ active s z a ∧
    ∀ i, active s z i → i=a ∨ i=b ∨ i=opp c
  have loss (z : ℕ) (rz : r ≤ z) (zn : z ≤ n) (prior : ∀ k < z, ¬ok k) :
      H s z a - H s r a ≤ surplusH s z - surplusH s r :=
    wait70O p.1 rz (fun k h => many _ (h.trans_le zn))
      (fun k l f => rb _ (vr.le.trans l) (f.trans_le zn))
      (fun k l f => rg _ l (f.trans_le zn))
      (fun k l f act e => prior _ f ⟨l,f.trans_le zn,act,e⟩)
  by_cases ex : ∃ z, ok z
  · obtain ⟨rz,zn,aa,tri⟩ := Nat.find_spec ex
    have prev := loss _ rz zn.le (fun _ h => Nat.find_min ex h)
    have vz := vr.le.trans rz
    have cost := threeCharge70O p.1 rz kick aa (rb _ vz zn) tri
    have hb := height_run (s:=s) (d:=b) vz (fun k l f => rb _ l (f.trans zn))
    have hg := height_run (s:=s) (d:=opp c) rz (fun k l f => rg _ l (f.trans zn))
    have md := height_mono s (opp a) vz
    have me := height_mono s (opp b) vz
    have az := rate_from s a zn.le
    have q2 := high_three_window s _ n zn.le (fun k _ h => many k h)
    unfold span at eq
    unfold surplusH at due prev ⊢
    omega
  have prev := loss _ rn le_rfl (fun k _ h => ex ⟨k,h⟩)
  obtain ⟨k,e,m⟩ := kick
  have ne : b ≠ opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have speed := speed_bill ne two rn (.inr ⟨_,e.symm,m⟩) rg
  have sum := side_high s v p.1
  have hb := height_run (vr.le.trans rn) rb
  have hd := h_lo s v (opp a)
  have hc := h_lo s v c
  have rate := height_rate s v b
  have one : bonus b ≤ 1 := by unfold bonus; split <;> decide
  unfold span at eq
  unfold surplusH at q prev due ⊢
  omega

#print axioms wait70O
#print axioms slide70O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Cases70O.lean

```lean
import Window70O
import First60
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/- When the older sparse direction runs through the critical split,
the transverse pair has a unique orientation. -/
set_option maxHeartbeats 2000000 in
theorem orientation70O (p : pattern s v a b c) (side : sides i j d)
    (ax : a=d ∨ a=opp d) (ai : active s v i) : i=b ∧ j=opp c ∧ d=a := by
  have h := p.2.2.2.2 _ ai
  have sa : i ≠ a ∧ i ≠ opp a := by
    rcases ax with u|u <;> rw [u] <;> rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      fin_cases i <;> decide
  have e : i=b := h.resolve_left sa.1 |>.resolve_right sa.2
  subst i
  rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    revert ax <;> fin_cases a <;> decide

theorem ageFloor70O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ)) :
    2*surplusH s v ≤ H s v b ∧ 4*surplusH s v ≤ v + H s v (opp c) + 1 := by
  have j := (joint_heights39 p).1
  have age := age50 p eq
  have on := idle_run s v b
  unfold baseH at on
  have pos := h_lo s (lastIdle s v b) b
  have rate := height_rate s v a
  have one : bonus a ≤ 1 := by unfold bonus;split <;> decide
  unfold span at eq
  unfold surplusH at age ⊢
  omega

/-- Either the opposite pair already provides the whole sum b + opp c,
or i and j give that sum and the three other heights suffice. -/
theorem transverseFloor70O (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ))
    (side : sides i j d) (ax : a=d ∨ a=opp d) :
    H s v b + H s v (opp c) ≤ 3*H s v i + H s v (opp i) + H s v (opp j) := by
  have split : ({opp i,opp j} : Finset D) = {b,opp c} ∨
      ({i,j} : Finset D) = {b,opp c} := by
    rcases enumerate_axes p.1 side with ⟨_,h|h⟩|⟨u,_⟩
    · exact Or.inl h
    · right
      have img := congrArg (Finset.image opp) h
      simpa only [image_insert,image_singleton,(opp_facts i).2,(opp_facts j).2,
        (opp_facts b).2] using img
    exfalso
    rcases ax with h|h
    · rw [←h] at u
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert u <;> fin_cases a <;> decide
    rw [show d = opp a by rw [h,(opp_facts d).2]] at u
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert u <;> fin_cases a <;> decide
  have pos := h_lo s v i
  rcases split with l|l
  · have := pair_height s v l
    omega
  have e := pair_height s v l
  have rate := height_rate s v j
  have sum := side_high s v side
  unfold span at eq
  rcases ax with h|h
  · rw [h] at eq;omega
  rw [h,(opp_facts d).2] at eq
  omega

/-- If both sparse directions have missed since the critical split,
the ordinary sum and the height price are both large. -/
theorem late70O (p : pattern s v a b c)
    (eq : high s v - span s v a = 2*(v:ℤ)) (side : sides i j d) (ax : a=d ∨ a=opp d)
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k j)
    (rg : ∀ k, r ≤ k → k < n → active s k j) (ne : i ≠ j)
    (two : ∀ i', active s n i' → i'=i ∨ i'=j)
    (late : v < lastIdle s n i) (q : 37 ≤ surplusH s t)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n) :
    225 ≤ (n:ℤ) + surplusH s t ∧
    597 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n := by
  have pay := both_runs39 rn le_rfl kick rg ne two
  obtain ⟨l,m⟩ := ageFloor70O p eq
  have b := height_rate s v b
  have u := transverseFloor70O p eq side ax
  have e := idle_run s n i
  unfold baseH at e
  have h := height_mono s i late.le
  have w := height_mono s (opp i) (vr.le.trans rn)
  have z' := height_mono s (opp j) (vr.le.trans rn)
  have y := height_rate s n d
  unfold surplusH at q q1 q2 l m ⊢
  omega

#print axioms orientation70O
#print axioms ageFloor70O
#print axioms transverseFloor70O
#print axioms late70O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Prices70O.lean

```lean
import Prices61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

/-- Cost of preserving y when x, y, opp x form a critical split. -/
noncomputable def toll70O (s : Strategy) (t : ℕ) (x y w : D) : ℤ :=
  9*surplusH s t + 4*(H s t (opp y) + H s t w + t - H s t x) +
    H s t (opp y) - 9*((t:ℤ)-H s t y)

noncomputable def lever70O (s : Strategy) (t : ℕ) (x y w : D) : ℤ :=
  H s t (opp y) + H s t w + t - H s t x - 3*((t:ℤ)-H s t y)

set_option maxHeartbeats 75000000 in
theorem prices70O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) :
    389 ≤ toll70O s t a b c ∧
    584 ≤ toll70O s t b a (opp c) ∧
    555 ≤ toll70O s t (opp b) (opp a) c ∧
    548 ≤ toll70O s t c a (opp b) ∧
    419 ≤ toll70O s t (opp c) b (opp a) ∧
    485 ≤ toll70O s t (opp c) (opp a) b ∧
    1177 ≤ 3*toll70O s t a b c + 2*lever70O s t a b c ∧
    1187 ≤ 3*toll70O s t a b c + 4*lever70O s t a b c ∧
    1296 ≤ 3*toll70O s t (opp c) b (opp a) + 2*lever70O s t (opp c) b (opp a) := by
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
  have tr := middle61 p prior (by omega) base
  have cap := last60 p prior
  have rt := spread61 p prior (by omega) fnB
  have big : (lastIdle s t a:ℤ)+8 ≤ t := by exact_mod_cast gap
  have ry := (prices61 initial p prior).2.2.2.2.2.2.1
  have sa := other_axes s a ut prior
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt ry sa
  unfold toll70O lever70O surplusH
  rw [(opp_facts a).2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rcases tr with aux|⟨aux,row,sharp,extra⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
  all_goals first
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,aux,extra,cap',iso1,iso2,iso3]
    | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,aux,cap]
    | have plus := rt row sharp
      rcases extra with h|h|h|h
      all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
        ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
        angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
        lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,sa,aux,h,row,sharp,plus]


#print axioms prices70O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Return70O.lean

```lean
import Prices70O
import Cases70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

set_option maxHeartbeats 6500000 in
theorem orbit70O (h : sides a b c) (g : sides x y w)
    (e : y=a ∨ y=b ∨ y=opp a) :
    (x=a ∧ y=b ∧ w=c) ∨
    (x=b ∧ y=a ∧ w=opp c) ∨
    (x=opp b ∧ y=opp a ∧ w=c) ∨
    (x=c ∧ y=a ∧ w=opp b) ∨
    (x=opp c ∧ y=b ∧ w=opp a) ∨
    (x=opp c ∧ y=opp a ∧ w=b) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    revert e <;> fin_cases a <;> fin_cases x <;> decide

theorem select70O (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) (g : sides x y w) (hit : active s t y) :
    389 ≤ toll70O s t x y w ∧
    (485 ≤ toll70O s t x y w ∨
      1296 ≤ 3*toll70O s t x y w + 2*lever70O s t x y w ∨
      (1177 ≤ 3*toll70O s t x y w + 2*lever70O s t x y w ∧
       1187 ≤ 3*toll70O s t x y w + 4*lever70O s t x y w)) := by
  obtain ⟨m1,m2,m3,m4,m5,m6,k1,k2,k3⟩ := prices70O initial p prior
  rcases orbit70O p.1 g (p.2.2.2.2 _ hit) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    omega

/-- Transfer the weighted first-split toll via the critical split.
No date before t is used in this step. -/
theorem return70O (p : pattern s v a b c) (eq : high s v - span s v a = 2*(v:ℤ))
    (tv : t ≤ v) (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp c))
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 37 ≤ surplusH s t)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (ab : active s n b) (ag : active s n (opp c))
    (two : ∀ i, active s n i → i=b ∨ i=opp c)
    (rb : ∀ k, v ≤ k → k < n → active s k b)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp c))
    (old : lastIdle s v b ≤ t) :
    toll70O s t a b c + 1 ≤ 2*((n:ℤ) + surplusH s t) ∧
    lever70O s t a b c ≤ lever70O s n a b c ∧
    ((n:ℤ)-H s n b)+150 ≤ H s n b + surplusH s n := by
  have gr : active s r (opp c) := by
    rcases rn.eq_or_lt with h|h
    · rwa [h]
    exact rg _ le_rfl h
  obtain ⟨k,f,off⟩ := kick
  have rep := repeat60 p tv eq old vr gr
  have adv := slide70O p eq vr rn ⟨k,f.symm,off⟩ many (by omega) ab ag two rb rg
  have hb := uninterrupted old tv
  have hn := height_run (vr.le.trans rn) rb
  have da := rate_from s a tv
  have mc := height_mono s c tv
  have me := height_mono s (opp b) tv
  have sum := side_high s v p.1
  have tn := tv.trans (vr.le.trans rn)
  have dn := rate_from s a tn
  have nc := height_mono s c tn
  have ne := height_mono s (opp b) tn
  have bd := (ageFloor70O p eq).1
  have bg : b ≠ opp c := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have speed := speed_bill bg two rn (.inr ⟨_,f,off⟩) rg
  have one : bonus b ≤ 1 := by unfold bonus;split <;> decide
  unfold toll70O lever70O
  unfold span at eq
  unfold surplusH at q q1 q2 adv rep bd ⊢
  omega

#print axioms orbit70O
#print axioms select70O
#print axioms return70O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Pair70O.lean

```lean
import Return70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Pair70O (s : Strategy) (n t : ℕ) (i j d : D) : Prop :=
  195 ≤ (n:ℤ) + surplusH s t ∧
  590 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n ∧
  (591 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) + n - H s n d + 3*surplusH s n ∨
   595 ≤ 3*H s n i + 2*(H s n (opp i) + H s n (opp j) + n - H s n d)
      - 3*((n:ℤ)-H s n i) + 3*surplusH s n)

theorem common70O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (pat : pattern s v x y w)
    (eq : high s v - span s v x = 2*(v:ℤ)) (tv : t ≤ v)
    (vr : v < r) (rn : r ≤ n) (kick : ∃ k, r=k+1 ∧ ¬active s k (opp w))
    (many : ∀ k < n, 3 ≤ (moves s k).card) (q : 37 ≤ surplusH s t)
    (q1 : surplusH s t ≤ surplusH s v) (q2 : surplusH s v ≤ surplusH s n)
    (ab : active s n y) (ag : active s n (opp w))
    (two : ∀ i, active s n i → i=y ∨ i=opp w)
    (rb : ∀ k, v ≤ k → k < n → active s k y)
    (rg : ∀ k, r ≤ k → k < n → active s k (opp w)) :
    Pair70O s n t y (opp w) x := by
  have ne : y ≠ opp w := by
    rcases pat.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases x <;> decide
  have ha := height_rate s n x
  have hb := height_rate s n y
  have hc := h_lo s n w
  have he := h_lo s n (opp y)
  unfold Pair70O
  rw [(opp_facts w).2]
  by_cases young : t ≤ lastIdle s v y
  · have cost := speed_bill ne two rn (.inr kick) rg
    have one : bonus y ≤ 1 := by unfold bonus;split <;> decide
    have later := age50 pat eq
    have late := (prices61 initial p pre).2.2.2.2.2.2.2.1
    unfold surplusH at q q1 q2 later ⊢
    omega
  have old := (lt_of_not_ge young).le
  have hit : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h]; exact pat.2.2.1
    exact (idle_bounds s v y).2.2 _ old h
  obtain ⟨floor,adj⟩ := select70O initial p pre pat.1 hit
  obtain ⟨u,l,m⟩ := return70O pat eq tv vr rn kick many q q1 q2 ab ag two rb rg old
  unfold lever70O at l adj
  rcases adj with h|h|⟨h,k⟩ <;> omega

theorem pair70O (initial : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (old : lastIdle s n i ≤ lastIdle s n j) (side : sides i j d) :
    Pair70O s n t i j d := by
  let r := lastIdle s n j
  have rn : r ≤ n := (idle_bounds s n j).1
  have ri : ∀ k, r ≤ k → k < n → active s k i :=
    fun k l h => (idle_bounds s n i).2.2 k (old.trans l) h
  have rj : ∀ k, r ≤ k → k < n → active s k j := (idle_bounds s n j).2.2
  have short := short60 ai aj pair rn ri rj side
  have tr := (reserve50 p pre rn many short).1
  obtain ⟨v,x,y,w,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => many k (h.trans_le rn)) short
  have q := (prices61 initial p pre).2.2.2.2.2.2.1
  have q1 : surplusH s t ≤ surplusH s v := by
    have := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH; omega
  have q2 : surplusH s v ≤ surplusH s n := by
    have := high_three_window s v n (by omega) (fun k _ h => many k h)
    unfold surplusH; omega
  have kick := last_idle_step39 s n j (show 0 < r by omega)
  by_cases late : v < lastIdle s n i
  · have z := late70O pat eq side ax vr rn kick rj ne pair late q q1 q2
    unfold Pair70O
    omega
  have run : ∀ k, v ≤ k → k < n → active s k i :=
    fun k h => (idle_bounds s n i).2.2 k ((le_of_not_gt late).trans h)
  obtain ⟨e1,e2,e3⟩ := orientation70O pat side ax (run v le_rfl (vr.trans_le rn))
  subst i j d
  exact common70O initial p pre pat eq tv vr rn kick many q q1 q2 ai aj pair run rj

#print axioms common70O
#print axioms pair70O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Package70O.lean

```lean
import Pair70O
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t u n v r z : ℕ} {a b c d i j x y w : D}

def Strong70O (s : Strategy) (n : ℕ) : Prop :=
  (195:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+37 ≤ high s n ∧ FirstBill60 s n 587 ∧
  ∀ i j d, i ≠ j → active s n i → active s n j → (∀ x, active s n x → x=i ∨ x=j) →
    lastIdle s n i ≤ lastIdle s n j → sides i j d →
    591 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) +
      n - H s n d + 3*(high s n - 3*(n:ℤ)) ∨
    595 ≤ 3*H s n i + 2*(H s n (opp i) + H s n (opp j) + n - H s n d) -
      3*((n:ℤ)-H s n i) + 3*(high s n - 3*(n:ℤ))

def Package70O (s : Strategy) : Prop :=
  ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong70O s r

theorem haul70O (init : Reached s 0) (p : pattern s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    195 ≤ (n:ℤ)+surplusH s t := by
  obtain ⟨i,eq⟩ := first_adjacent39 s n many small
  have act (x : D) : active s n x ↔ x=i ∨ x=left i := by
    have h : x ∈ moves s n ↔ active s n x := by simp [moves]
    rw [←h,eq];simp
  have ai := (act i).mpr (Or.inl rfl)
  have aj := (act _).mpr (Or.inr rfl)
  have pair := fun x => (act x).mp
  have ne : i ≠ left i := by fin_cases i <;> decide
  rcases le_total (lastIdle s n i) (lastIdle s n (left i)) with e|e
  · exact (pair70O (d:=right i) init p pre many ne ai aj pair e (.inl ⟨rfl,rfl⟩)).1
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  exact (pair70O init p pre many ne.symm aj ai (fun x h => (pair x h).symm) e side).1

theorem package70O (init : Reached s 0) : Package70O s := by
  intro n many few
  classical
  have ex : ∃ t, t < n ∧ splitAt s t := by
    by_contra bad
    exact (not_le_of_gt few) (before_split s n (fun k h g => bad ⟨k,h,g⟩))
  let t := Nat.find ex
  obtain ⟨tn,sp⟩ : t < n ∧ splitAt s t := Nat.find_spec ex
  have clean : ∀ k < t, ¬splitAt s k :=
    fun k h g => Nat.find_min ex h ⟨h.trans tn,g⟩
  obtain ⟨a,b,c,p⟩ := orient sp
  have count := haul70O init p clean many few
  have q := (prices61 init p clean).2.2.2.2.2.2.1
  unfold surplusH at count q
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  refine ⟨by unfold excess39;omega,by omega,⟨by omega,?_⟩,?_⟩
  · intro i j d ne ai aj pair old side
    exact (pair70O init p clean many ne ai aj pair old side).2.1
  intro i j d ne ai aj pair old side
  exact (pair70O init p clean many ne ai aj pair old side).2.2

#print axioms haul70O
#print axioms package70O

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Switching70.lean

```lean
import Price62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n u v : ℕ} {j c : D}

/-- If j keeps moving, either c pays for every advance from the excess
or some pair before u caps the tension of j at n. -/
theorem switching70 (nu : n ≤ u) (uv : u ≤ v)
    (many : ∀ r, n ≤ r → r < v → 2 ≤ (moves s r).card)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (run : ∀ r, n ≤ r → r < v → active s r j)
    (miss : ¬active s n c) :
    H s v c - H s n c ≤ excess39 s v - excess39 s n ∨
    tension39 s n j ≤ high s v + u - 3*(v:ℤ) - excess39 s n + 1 := by
  classical
  by_cases ex : ∃ y, n ≤ y ∧ y < v ∧ (moves s y).card < 3 ∧ active s y c
  · right
    let y := Nat.find ex
    obtain ⟨ny,yv,few,cy⟩ : n ≤ y ∧ y < v ∧ (moves s y).card < 3 ∧ active s y c :=
      Nat.find_spec ex
    have yu : y < u := lt_of_not_ge (fun a => (not_le_of_gt few) (dense y a yv))
    have nlt : n < y := lt_of_le_of_ne ny (fun e => miss (e.symm ▸ cy))
    have ne : j ≠ c := fun e => miss (e ▸ run n le_rfl (ny.trans_lt yv))
    have jy := run y ny yv
    have pair : ∀ x, active s y x → x=j ∨ x=c := by
      have inc : ({j,c} : Finset D) ⊆ moves s y := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        exact mem_filter.mpr ⟨mem_univ _,hx.elim (fun e => e.symm ▸ jy) (fun e => e.symm ▸ cy)⟩
      have eq := eq_of_subset_of_card_le inc (by rw [card_pair ne];omega)
      intro x act
      have hx : x ∈ moves s y := mem_filter.mpr ⟨mem_univ _,act⟩
      simpa [←eq] using hx
    let p := lastIdle s y c
    have np : n < p := lt_of_not_ge (fun h => miss ((idle_bounds s y c).2.2 n h nlt))
    have py : p ≤ y := (idle_bounds s y c).1
    have three : ∀ k, p ≤ k → k < y → 3 ≤ (moves s k).card := by
      intro k l h
      exact le_of_not_gt (fun a => Nat.find_min ex h
        ⟨by omega,by omega,a,(idle_bounds s y c).2.2 k l h⟩)
    have slope := (slope61 ne jy cy pair py
      (last_idle_step39 s y c (show 0 < p by omega)) (idle_bounds s y c).2.2).2
    have a := over_span (s:=s) np.le 2 (fun k l h => many k l (by omega))
    have b := high_three_window s p y py three
    have d := over_span (s:=s) yu.le 2 (fun k l h => many k (by omega) (by omega))
    have e := high_three_window s u v uv dense
    have f := tension_stays39 ny (fun t l h => run t l (h.trans yv))
    unfold tension39 at f ⊢
    unfold excess39
    omega
  left
  suffices main : ∀ t, n ≤ t → t ≤ v →
      H s t c - H s n c ≤ excess39 s t - excess39 s n from
    main v (nu.trans uv) le_rfl
  intro t nt
  induction t,nt using Nat.le_induction with
  | base => intro; omega
  | succ t nt ih =>
    intro tv
    have hyp := ih (by omega)
    have a := high_step s t
    have b := height_change s t c
    have g := many t nt tv
    unfold excess39 at *
    by_cases on : active s t c
    · have dense' : 3 ≤ (moves s t).card := le_of_not_gt (fun e => ex ⟨t,nt,tv,e,on⟩)
      omega
    unfold active at on
    omega

#print axioms switching70
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Support70.lean

```lean
import Price62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u m B : ℕ} {i j d : D}

theorem no_restart70 {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (good : 3*B ≤ X+5) (floorN : 99 ≤ n)
    (first : (moves s n).card < 3) (uv : u ≤ v) (early0 : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+B ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (act : active s v j)
    (bound : (lastIdle s v j:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u)
    (denseEnd : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card) (low : (B:ℤ) + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < 4*(B:ℤ)+70) :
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
  have z := price62 (B:=B) init (by unfold excess39;omega) price good early0 first (fun k a b => two k a (b.trans yv)) small jy still
  unfold excess39 at z
  change (p:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u at bound
  have head : (n:ℤ)+1 ≤ (p:ℤ) := by omega
  have yu : y ≤ u := by
    by_contra! fail
    have tail := high_three_window s y v yv (fun r l h => denseEnd r (fail.le.trans l) h)
    omega
  have extra := over_span (s:=s) yu 2 (fun k l e => two k (by omega) (by omega))
  have finalRun := high_three_window s u v uv denseEnd
  omega

theorem support70 {B : ℕ} {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (good : 3*B ≤ X+5)
    (first : (moves s n).card < 3) (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+B ≤ high s n)
    (low : (B:ℤ) + 3*(v:ℤ) ≤ high s v + u)
    (budget : 2*(high s v - 2*(v:ℤ)) + u < 4*(B:ℤ)+70) :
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
  have bound := no_restart70 (u:=u) init price good kn first uv early bank many (by omega) aj
    (by omega) dense (by omega) (by omega)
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

#print axioms no_restart70
#print axioms support70
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late70.lean

```lean
import Support70
import Switching70
import Package70O

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {u v m n : ℕ} {j d c : D}

set_option maxHeartbeats 7300000 in
theorem lateCost70 (init : Reached s 0)
    (price : ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong70O s r)
    (one : sole s m d)
    (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card) :
    846 ≤ (v:ℤ) + excess39 s v + (high s v + u - 3*(v:ℤ)) := by
  classical
  have op := opening170 init
  obtain ⟨_,n,kn,nu,early,two,_⟩ :=
    gather40 op one uv vm kick run ne aj pair dense prior
  obtain ⟨bank,start,small,young⟩ := price n early two
  unfold excess39 at bank
  have b := over_span (s:=s) nu 2 (fun k l h => prior k (by omega) h)
  have g := high_three_window s u v uv dense
  obtain ⟨_,width⟩ := firstPair54 init early two
  by_contra! refute
  unfold excess39 at refute
  have low : 2*(high s v-2*(v:ℤ))+u ≤ 845 := by omega
  obtain ⟨⟨c,side⟩,pn⟩ : (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
    exact support70 (B:=195) init small (by decide) two one uv vm kick run ne aj ad pair dense prior kn nu early
        (by omega) (by omega) (by omega)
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
      have miss := switching70 nu uv many dense ne_run (c:=c) (by
        intro act
        have z : c ≠ d ∧ c ≠ j := by
          rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
        exact (both c act).elim z.1 z.2)
      unfold excess39 at miss
      have vold := height_mono s c nv
      have cmp := height_rate s n c
      have maxD := height_rate s v d
      have cv := height_rate s v c
      rcases miss with miss|miss
      ·
        rcases e with e|e <;> linarith only [highL,bank,start,e,angle,sign,grow,oldd,a1,a2,a3,miss,eq,low,old,qj,
          jd,jc,cv,maxD,oldc,sums,sumv,sign_j]
      have bound : high s n + H s n j - H s n d - H s n c - 2*n ≤
          high s v + u - 3*(v:ℤ) - (high s n - 2*(n:ℤ)) + 1 := by
        unfold tension39 at miss
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
      have opp := thirdSpan54 side both
      unfold span at opp
      have lq : (L:ℤ) ≤ high s v - 2*(v:ℤ) := by omega
      have rateC := rate_from s c nv
      have runD := height_run uv (fun k l h => run k l (h.trans_le vm))
      have oldD := height_mono s d nu
      have kz := h_lo s v (Front.opp j)
      rcases e with e|e <;> linarith only [opp,lq,rateC,runD,oldD,kz,tight,highL,bank,start,e,angle,sign,grow,oldd,a1,a2,a3,bound,eq,low,old,qj,
        jd,jc,cv,maxD,oldc,sums,sumv,sign_j]
    subst i
    have e := older flip
    have opp := thirdSpan54 flip both
    unfold span at opp
    have cv := height_rate s v c
    have lq : (L:ℤ) ≤ high s v - 2*(v:ℤ) := by omega
    have runD := height_run uv (fun k l h => run k l (h.trans_le vm))
    have oldD := height_mono s d nu
    have maxD := height_rate s v d
    have rateC := rate_from s c nv
    have kz := h_lo s v (Front.opp j)
    rcases e with e|e <;> linarith only [runD,oldD,tight,kz,rateC,lq,maxD,highL,bank,start,e,jd,jc,cv,grow,old,oldd,oldc,a1,a2,a3,opp,sign_j,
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
    norm_num only [Nat.cast_ofNat] at zz zy
    have rotated := young d j (opp c) ni ai jn both ord rel
    have angle := corner s n flip
    have sg : bonus d = 1 - bonus j := (sign_pattern side).1
    have miss := switching70 nu uv many dense ne_run (c:=c) (by
      intro act
      have z1 : c ≠ d ∧ c ≠ j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      exact (both c act).elim z1.1 z1.2)
    unfold excess39 at miss
    rcases miss with miss|miss
    ·
      rcases rotated with rotated|rotated <;> linarith only [a1,a2,a3,tight,highL,bank,start,sums,sumv,od,grow,old,oldd,z,w,eq,low,
        zz,zy,rotated,angle,sg,sign_j,miss,sv,jd,jc,qj,oc]
    have bound : high s n + H s n j - H s n d - H s n c - 2*n ≤
        high s v + u - 3*(v:ℤ) - (high s n - 2*(n:ℤ)) + 1 := by
      unfold tension39 at miss
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    rcases rotated with rotated|rotated <;> linarith only [a1,a2,a3,tight,highL,bank,start,sums,sumv,od,grow,old,oldd,z,w,eq,low,
      zz,zy,rotated,angle,sg,sign_j,bound,sv,jd,jc,qj,oc]
  subst i
  have rel : sides c j (opp d) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  obtain ⟨zz,zy,_,z⟩ := lower _ rel
  unfold surplusH at z zz zy
  norm_num only [Nat.cast_ofNat] at zz zy
  have runD := height_run uv (fun k l h => run k l (h.trans_le vm))
  have oldD := height_mono s d nu
  have cv := height_rate s v c
  have rotated := young c j (opp d) ni ai jn both ord rel
  rcases rotated with rotated|rotated <;> linarith only [rotated,a1,a2,a3,sign_j,cv,sumv,tight,highL,bank,start,sums,oc,grow,old,oldd,z,w,eq,low,zz,zy,
    runD,oldD,jc,qj,od,oldc]

#print axioms lateCost70
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bank70.lean

```lean
import Late70

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {m n j : ℕ}

theorem sole_floor70 {d : D} (raw : Stage39 s) (init : Align.Reached s 0) (bill : Package70O s) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) : 847 ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ := extract39 raw late many one
  have z := lateCost70 init bill one uv vm kick run ne aj ad pair dense prior
  have floor : 99 ≤ v := by
    have := both_runs39 uv vm kick run ne pair
    omega
  have g := over_span (s:=s) vm 2 (fun i l h => many i (by omega) h)
  have y := run_end39 (uv.trans vm) kick run one
  unfold excess39 at z
  omega

theorem sharp_boundary70 (raw : Stage39 s) (init : Align.Reached s 0) (bill : Package70O s)
    (stop : Contained (play s m)) :
    849 ≤ (rim (burn s m)).card := by
  obtain ⟨n,late,many,d,one⟩ := first_single39 raw stop
  have z := sole_floor70 raw init bill late many one
  have f := receipt54 stop n
  omega

theorem persistent70 (init : Align.Reached s 0) (raw : Stage39 s) (bill : Package70O s) (late : 99 ≤ n)
    (early : n ≤ 652) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((195:ℤ) ≤ excess39 s n ∧
      (847 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 (Align.opening170 init))
  | succ j h ih =>
    have step := high_step s j
    have paid : (195:ℤ) ≤ excess39 s j ∧
        (847 ≤ high s j - (j:ℤ) ∨ ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card) ∨
        (∀ r < j+1, 3 ≤ (moves s r).card) := by
      rcases ih (by omega) with prev|prev
      · by_cases dense : 3 ≤ (moves s j).card
        · refine Or.inr ?_
          intro r hr
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with l|l
          · exact prev r l
          exact l.symm ▸ dense
        exact Or.inl ⟨(bill _ prev (lt_of_not_ge dense)).1,Or.inr
          (fun r _ l => le_trans (by decide) (prev r l))⟩
      exact Or.inl prev
    rcases paid with ⟨g,z⟩|all'
    · right
      unfold excess39 at *
      by_cases high : 847 ≤ high s j - (j:ℤ)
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
        apply sole_floor70 raw init bill h prior (d:=d)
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

theorem steady70 (init : Align.Reached s 0) (raw : Stage39 s) (bill : Package70O s) (late : 99 ≤ n)
    (early : n ≤ 652) : min (n+18:ℤ) 195 ≤ excess39 s n := by
  rcases persistent70 init raw bill late early with dense|price
  · have h := (bridge91 raw).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1

#print axioms sole_floor70
#print axioms sharp_boundary70
#print axioms steady70
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem guards849 (stop : Contained (play s m)) : 849 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (sharp_boundary70 (verified39 reached) reached (package70O reached) h).trans g

theorem date849 (stop : Contained (play s m)) : 849 ≤ m :=
  (guards849 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

#print axioms guards849
#print axioms date849
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Ramp70.lean

```lean
import Bank70

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {j t : ℕ}

/-- Two bounds at odd dates to apply joint50 across disjoint pairs.
The split can occur before 158 or be absent up to that point. -/
theorem ramp70 (init : Align.Reached s 0) (bill : Package70O s)
    (prior : ∀ i < t, ¬splitAt s i) (sp : splitAt s t) (time : t ≤ 157)
    (lo : 140 ≤ j) (hi : j ≤ 652) :
    min (2*(j:ℤ)-121) 195 ≤ excess39 s j := by
  rcases persistent70 init (Align.verified39 init) bill (show 99 ≤ j by omega) hi with dense|paid
  · rcases le_total j t with short|long
    · have q := timing56 init prior sp short (by omega)
      unfold surplusH at q
      unfold excess39
      omega
    obtain ⟨a,b,c,p⟩ := orient sp
    have q := (prices61 init p prior).2.2.2.2.2.2.1
    have g := high_three_window s t j long (fun k _ e => dense k e)
    unfold surplusH at q
    unfold excess39
    omega
  exact (min_le_right _ _).trans paid.1

theorem wide70 (init : Align.Reached s 0) (bill : Package70O s)
    (late : ∀ i < 158, ¬splitAt s i)
    (lo : 178 ≤ j) (hi : j ≤ 651) : 196 ≤ excess39 s j := by
  classical
  unfold excess39
  by_cases ex : ∃ n, n < j ∧ (moves s n).card < 3
  · let n := Nat.find ex
    obtain ⟨nj,small⟩ : n < j ∧ (moves s n).card < 3 := Nat.find_spec ex
    have prior : ∀ k < n, 3 ≤ (moves s k).card :=
      fun k h => le_of_not_gt fun e => Nat.find_min ex h ⟨h.trans nj,e⟩
    have past : 158 < n := by
      by_contra! bad
      exact (not_le_of_gt small) (before_split s n (fun k h => late k (by omega)))
    have w := (bill _ prior small).2.1
    have z := persistent70 init (Align.verified39 init) bill (show 99 ≤ j by omega)
      (by omega)
    rcases (z.resolve_left (fun dense => (not_le_of_gt small) (dense n nj))).2 with h|h
    · omega
    have b := over_span (s:=s) nj.le 2 (fun k l e => h k (by omega) e)
    omega
  have many : ∀ k < j, 3 ≤ (moves s k).card :=
    fun k h => le_of_not_gt fun e => ex ⟨k,h,e⟩
  have base := (bridge91 (Align.verified39 init)).1
  have w := high_three_window s 99 j (by omega) (fun k _ e => many k e)
  omega

#print axioms ramp70
#print axioms wide70
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pairs70.lean

```lean
import Ramp70
import Tally56

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {a k : ℕ}

/-- Sum a linear lower bound for Q at the middle of successive pairs of turns. -/
theorem pairs70 (cmp : ∀ i ≤ 848, mass z i univ ≤ mass s i univ)
    (cap : a+2*k ≤ 848) (p d : ℤ)
    (floor : ∀ i < k, p + 2*d*i ≤ excess39 z (a+2*i+1)) :
    net50 s a + (k:ℤ)*(p+2+d*(k-1:ℤ)) ≤ net50 s (a+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := ih (by omega) (fun i h => floor i (by omega))
    have f := floor k (by omega)
    let j := a+2*k
    have x := earn50 (cmp j (by unfold j;omega))
    have y := earn50 (cmp (j+1) (by unfold j;omega))
    have h := joint50 z j
    change p + 2*d*k ≤ excess39 z (j+1) at f
    have pay : net50 s j + (p + 2*d*k) + 2 ≤ net50 s (j+1+1) := by
      unfold need at x y
      unfold excess39 at f
      omega
    rw [show a+2*(k+1)=j+1+1 by unfold j; omega,Nat.cast_succ]
    have eq : ((k:ℤ)+1)*(p+2+d*(k+1-1:ℤ)) =
        (k:ℤ)*(p+2+d*(k-1:ℤ))+(p+2*d*k)+2 := by ring
    rw [eq]
    unfold j at pay ⊢
    omega

theorem count70 (init : Reached z 0) (bill : Package70O z)
    (cmp : ∀ i ≤ 848, mass z i univ ≤ mass s i univ) : 56499 ≤ net50 s 652 := by
  classical
  by_cases ex : ∃ t, t < 158 ∧ splitAt z t
  · let t := Nat.find ex
    obtain ⟨l,sp⟩ : t < 158 ∧ splitAt z t := Nat.find_spec ex
    have prior : ∀ k < t, ¬splitAt z k := fun k h e =>
      Nat.find_min ex h ⟨h.trans l,e⟩
    have e := curve50 (verified39 init) (opening170 init) (k:=61)
      (fun i h => cmp i (by omega)) (by decide)
    change (6229:ℤ) ≤ net50 s 140 at e
    have b := pairs70 (a:=140) (k:=9) cmp (by decide) 161 2 (by
      intro i h
      have w := ramp70 init bill prior sp (by omega) (j:=140+2*i+1) (by omega) (by omega)
      omega)
    change net50 s 140 + 1611 ≤ net50 s 158 at b
    have c := pairs70 (a:=158) (k:=247) cmp (by decide) 195 0 (by
      intro i h
      have w := ramp70 init bill prior sp (by omega) (j:=158+2*i+1) (by omega) (by omega)
      omega)
    change net50 s 158 + 48659 ≤ net50 s 652 at c
    omega
  have late : ∀ k < 158, ¬splitAt z k := fun k h e => ex ⟨k,h,e⟩
  have e := curve50 (verified39 init) (opening170 init) (k:=67)
    (fun i h => cmp i (by omega)) (by decide)
  change (7225:ℤ) ≤ net50 s 152 at e
  have b := pairs70 (a:=152) (k:=13) cmp (by decide) 171 1 (by
    intro i h
    have w := steady70 init (verified39 init) bill (n:=152+2*i+1) (by omega) (by omega)
    omega)
  change net50 s 152 + 2405 ≤ net50 s 178 at b
  have c := pairs70 (a:=178) (k:=237) cmp (by decide) 196 0 (by
    intro i h
    have w := wide70 init bill late (j:=178+2*i+1) (by omega) (by omega)
    omega)
  change net50 s 178 + 46926 ≤ net50 s 652 at c
  omega

#print axioms pairs70
#print axioms count70
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Volume70.lean

```lean
import Pairs70

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy}

theorem lateCurve70 (s : Strategy) (q : ℕ) (le : q ≤ 98) :
    56499 + (q:ℤ)*(197-q) ≤ net50 s (652+2*q) ∧
    56597 + (q:ℤ)*(196-q) ≤ net50 s (653+2*q) := by
  obtain ⟨z,init,h⟩ := transfer50 s 848 (by decide)
  have cmp (j : ℕ) (l : j ≤ 848) := (h j l).1
  have bill := package70O init
  have first := count70 init bill cmp
  have high0 := steady70 init (verified39 init) bill (n:=652) (by decide) le_rfl
  unfold excess39 at high0
  have level (j : ℕ) (lo : 652 ≤ j) (hi : j ≤ 848) :
      (j:ℤ) + 847 ≤ high z j := by
    induction j,lo using Nat.le_induction with
    | base => omega
    | succ j e ih =>
      have b := ih (by omega)
      have := (advance_quota (s:=z) (q:=1) (n:=j) (by omega) (by decide)).2
      omega
  have b := pairs70 (a:=652) (k:=q) cmp (by omega) 194 (-1) (by
    intro i h
    have w := level (652+2*i+1) (by omega) (by omega)
    unfold excess39
    omega)
  have eq : (q:ℤ)*(194+2+(-1)*(q-1:ℤ)) = q*(197-(q:ℤ)) := by ring
  rw [eq] at b
  have e : 56499 + (q:ℤ)*(197-q) ≤ net50 s (652+2*q) := by omega
  refine ⟨e,?_⟩
  let j := 652+2*q
  have u := level j (by unfold j;omega) (by unfold j;omega)
  have c := total_bound z j
  have x := earn50 (cmp j (by unfold j;omega))
  have l : (j:ℤ) = 652+2*(q:ℤ) := by unfold j;omega
  rw [show 653+2*q=j+1 by unfold j;omega,
      show (q:ℤ)*(196-q)=q*(197-(q:ℤ))-q by ring]
  change 56499 + (q:ℤ)*(197-q) ≤ net50 s j at e
  unfold need at x
  omega

theorem sites59061 (s : Strategy) : 59061 + freed s 680 ≤ (burn s 680).card := by
  have e := (lateCurve70 s 14 (by decide)).1
  change (59061:ℤ) ≤ net50 s 680 at e
  unfold net50 at e
  omega

theorem sites64437 (s : Strategy) : 64437 + freed s 765 ≤ (burn s 765).card := by
  have e := (lateCurve70 s 56 (by decide)).2
  change (64437:ℤ) ≤ net50 s 765 at e
  unfold net50 at e
  omega

theorem sites66201 (s : Strategy) : 66201 + freed s 848 ≤ (burn s 848).card := by
  have e := (lateCurve70 s 98 (by decide)).1
  change (66201:ℤ) ≤ net50 s 848 at e
  unfold net50 at e
  omega

theorem horizon640 {m K : ℕ} (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ K) :
    Contained (play s (3*K-640)) ∧ burn s (3*K-640) = burn s m := by
  have := (guards849 stop).trans budget
  have a := sites66201 s
  exact Geom.horizon_volume (u:=848) stop budget (by omega) (by omega) (by omega)

#print axioms lateCurve70
#print axioms sites59061
#print axioms sites64437
#print axioms sites66201
#print axioms horizon640
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```
