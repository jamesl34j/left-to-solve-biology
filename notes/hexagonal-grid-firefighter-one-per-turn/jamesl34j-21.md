# At least 766 guards for containment and 54,094 sites burned by turn 765

Partial Lean proof by jamesl34j with Codex GPT-6 for [one firefighter per turn](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

For the model use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). One origin burns at date zero. Each turn protects at most one site before the simultaneous spread. Wasted requests and advance placements are allowed. Date $t$ precedes turn $t+1$.

The first-pair accounting in [desk 21929](https://github.com/jamesl34j/left-to-solve-biology/blob/016bbad56904ff2c1e97f2c00a7a268fa7daf28f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-19.md) implied at least 737 guards. Strengthening both the first pair and a later restart gives the following results for arbitrary strategies, with no assumption about the geometry of the guards. The containment question remains open.

| Theorem under Align | Conclusion |
| --- | --- |
| guards766, date766 | If a play is contained at date $m$ with final exterior boundary size $R$, then $766\le R\le m$ |
| sites52245 | By turn 680 at least 52,245 sites burn, up from [44,753](https://github.com/jamesl34j/left-to-solve-biology/blob/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md) |
| sites54094 | By turn 765 at least 54,094 sites burn |
| lateCurve62 | Both parities of every intermediate date from 588 through 765 |
| horizon580 | Any successful play with $R\le K$ is already contained with the same burned set at $3K-580$ |

All three site estimates add the full unused exposure allowance of the original strategy. Write $G_j$ for the guards reached by the spread through turn $j$. The allowance through date $u$ is $\sum_{j=1}^u(j-|G_j|)\ge0$. Thus the inequalities allow guards in advance and account for their exposure dates. The namespace prefix is Bio.hexagonal_grid_firefighter_one_per_turn.

## A parity improvement and two bounds for the first adjacent pair

The notation follows Calendar52. Write $h_i$ for directional heights, $M_i$ for lattice maxima, $H=\sum_i h_i$, $w_i=h_i+h_{-i}$, $q(t)=H(t)-3t$, $Q(t)=H(t)-2t$, and $Z_i=2Q-w_i+1$. The first split, at date $t$, advances $a,b,-a$ in cyclic order $a,b,-c,-a,-b,c$. Write $N<U$ for the dates when the current runs of $-a,a$ started. The prefix certificate guarantees $17\le N$, $U<t$, $q(N)\ge18$, and $q(N)+w_b(N)-N\ge18$. Direction $b$ has been advancing since before $N$.

### Between restarts

Let $x$ be the first date in $[N,U)$ with just three advances, and $g=q(U)-q(N)$. If none exists, $U-N\le g$, otherwise $x-N\le g$.

* In the alternating case $b,c,-a$, charge each isolated side separately. With $S=\{a,-b,-c,b\}$, $-a$'s missed turn at $N-1$ gives $\sum_{i\in S}M_i(x)+M_{-a}(N)+2\le |F_b(x)|+x$. The isolated capacity $|F_b|+M_b\le M_a+M_{-c}+\beta_b$ cancels two terms. Doubling and using the active parity of $b$ gives
  $$
    2h_b(x)+h_{-b}(x)+h_{-a}(N)+1\le 2x.
  $$
  The same holds for $c$ in place of $b$. Transport to $N$ using uninterrupted growth of $b$, monotonicity for the other heights, and the speed limit for $-c$ up to $t$.
* In the consecutive case $b,-c,-a$, set $\alpha=\beta_a$. The projected pair $b,-c$ gives $Q(N)\le h_a(U)+h_{-a}(N)+1$. Keeping the actual cost of $c$ instead of substituting its height ceiling, and using $2M_c(x)\ge h_a(N)-h_b(N)$, also gives
  $$
   Q(N)\le h_a(U)+h_{-a}(N)+1-\alpha+h_c(U)-h_a(N)+h_b(N).
  $$
* At date $U-1$ use the projected pair $b,-c$ together with the full segment for $c$. Keeping the pair offsets together reduces the previous allowance of seven to $3+2\alpha$, giving
  $$
  h_b(U)+2h_c(U)+h_{-c}(U)\le 3U-N+h_a(U)+h_{-b}(U)+3+2\alpha.
  $$

### Why the consecutive case costs nineteen units

At $t$, if $t\equiv h_{-c}(t)\equiv \alpha\bmod 2$, the fresh points on $b$ cannot reach the lattice maximum $M_{-c}(t)$. They have the opposite parity to $t$ and direction $-c$ is stationary. Thus the singleton $b$ capacity improves by one under this parity condition.

Write $A,B,D,E=h_a(N),h_b(N),h_{-a}(N),h_{-b}(N)$, $X=h_a(U)$, $P=M_a(U)$, $R=M_{-a}(N)$, $q_0=q(N)$, and $m_i=M_i(t)$. The three slacks
$$
 u=B+2m_{-b}-N+q_0-17-\alpha,\quad
 v=2R+2P-N-q_0+2,\quad
 w=B+2m_c-A
$$
are nonnegative by the prefix estimate, the projected pair estimate and the corner inequality, respectively. Also $u+v\ge1$. Indeed $v=0$ forces $D=2R+\alpha$, so $q_0\equiv N\equiv D\equiv\alpha$. Then $u=0$ is incompatible with $B\equiv N$.

Let $\delta=(2\alpha-1)(t\bmod 2)$. The singleton bill for $b$ and $h_a(t)-A\le q(t)-q_0$ give
$$
 u+v+w\le q(t)-q_0-17-\alpha+\delta .
$$
The endpoint improvement subtracts two from this bound when applicable. If $q(t)\le q_0+18$, necessarily equality holds, $w=0$, $u+v=1$, $t\equiv\alpha$, and $h_{-c}(t)\not\equiv t$.

At least one of $-c,-b,c$ advanced on the previous turn, since the other axes besides $a$ gained at least two. Such a direction now has height of parity $t$. The first was excluded. If $-b$ advanced, its height now lies at least one above $E$ and at most $2m_{-b}-\alpha$ by parity, forcing $u\ge2$. If $c$ advanced, $h_c(U)<h_c(t)\le2m_c+\alpha$. The stronger projected estimate and $w=0$ force $N+q_0\le X+D$, hence $v\ge1$ and $u=0$. Then $h_{-b}(t)=2m_{-b}+1-\alpha$ and $q_0\equiv1-\alpha$. But $q(t)\equiv h_c(t)+h_{-b}(t)+h_{-c}(t)\equiv\alpha$, contradicting $q(t)=q_0+18$.

Thus $q(t)\ge q_0+19$ in this case. The linear combinations in Prices61 give $q(t)\ge37$ over all three cases. They also supply $2Z_i(t)+3q(t)\ge341$ on every axis.

### A returning split and a second estimate for the sparse turn

At the first date $n$ with fewer than three advances, the advancing directions are adjacent, $i,j$. The older run belongs to $i$, and the younger run of $j$ starts at $r$. Let $d$ be the other neighbour of $i$. Write
$$
 R=r+q(n),\quad
 L(x)=h_{-i}(x)+h_{-j}(x)+x-h_d(x),\quad
 D_i(x)=x-h_i(x).
$$
As before $R\ge Z_d(t)$, and at some $v\in[t,r)$ the fire splits on the $d$ axis with $Q(v)=w_d(v)$.

The tight case is $i=b,j=-c,d=a$, with $b$ advancing continuously from $t$ through $v$. Put
$$
 P=3q(t)+t-h_a(t)-2(t-h_b(t))+h_{-b}(t)+h_c(t)+1 .
$$
The joint estimate at $v$ gives $P\le v+q(n)+2$. If $r=v+1$, direction $-c$ is idle at $v$ and active at $r$, so its unchanged height and lattice maximum give a sharper parity offset at $v$. This saves one unit and yields $P\le R$ in all cases.

Also $h_b(r)\ge h_b(t)+v+1-t$. If $v+1<r$, then $-c$ missed the turn just before $r$, so at least one of $b,-b,c$ must have advanced that turn. If $r=v+1$, the saved unit in the joint estimate replaces this advance. Together these give
$$
 3(P-D_b(t))+2(h_{-b}(t)+h_c(t))
 \le 3(q(n)+h_b(r))+2(h_{-b}(r)+h_c(r))+1.
$$
Combining these bounds with the prices at $t$ and the other axis cases gives
$$
 3R+L(t)+3q(t)\ge517,
$$
and at least one of
$$
 3R+L(t)+3q(t)\ge526,\qquad
 3R+2L(r)-3D_i(r)+3q(t)\ge525.
$$

The original sparse corner estimate gives $3(n-R)\ge L(t)+3$. Keeping a copy of the older direction's deficit in the same calculation also gives $3(n-R)\ge 2L(r)-3D_i(r)+2$. The two alternatives therefore give $3(n+q(t))\ge527$, so $n+q(t)\ge176$ and $Q(n)\ge176$.

Small linear programs helped select the inequalities. Lean proves all the bounds by arithmetic and geometry from the existing prefix certificate. The argument uses no optimization oracle and no new brute-force prefix search.

## Why the return estimate gets stronger

Continue with $n$ the first date with fewer than three moving directions. To avoid overloading $R$ from the split discussion, write $A=Q(n)$ and $s=q(n)$. Here $A\ge176$ and $s\ge37$. From now on a pair refers to two moving height maxima.

First transport the estimates above to $n$. With $i$ older, $j$ younger and $d$ the other neighbor of $i$, we know $h_i(n)\ge r+q(n)+1$. Both $h_x(k)$ and $D_x(k)=k-h_x(k)$ are nondecreasing. Also $D_i$ is constant from $r$ to $n$. With $U=h_{-i}(n)+h_{-j}(n)+D_d(n)$ the transported prices in Package62 are
$$3h_i(n)+U+3s\ge520$$
and at least one of
$$3h_i(n)+U+3s\ge529,\qquad 3h_i(n)+2U-3D_i(n)+3s\ge528.$$

Suppose a direction that missed a move on or after $n$ returns on a pair date $v$, with at least two movers throughout. Then
$$v+2Q(v)\ge3\cdot174+69.$$
Here we deliberately use the weaker opening parameter 174 so that the 517 inequality applies directly. The stronger 176 is used separately in the four final cases.

For the proof in Price62, take the earliest return $y$ in any direction. Write $i$ for its companion and $\Delta=Q(y)-A$. As before $y+Q(y)\ge 3A-n$. A price below the displayed bound forces the run of $i$ to start before 73. Thus $i$ has run continuously from $n$. In fact $i$ was the **older** member there. The younger run starts strictly after a critical split at date $v'$ with $v'\ge2q(v')\ge72$.

Let $T(k)=h_{\ell(i)}(k)+h_{r(i)}(k)$. Combining the first transported bound and the transverse span inequality gives
$$519+T(n)\le 2h_i(n)+3A.$$
This is rigid62. One of the neighbors was absent at $n$ and can gain at most $\Delta$ through $y$, because each gain before $y$ occurs on a dense date. The other gains at most $y-n$. The front estimate slope61 gives
$$ A+h_i(y)-1\le T(y)\le T(n)+\Delta+y-n.$$
Also $T(y)\le n+\Delta+y$. Substitute $h_i(y)=h_i(n)+y-n$. These estimates imply $3(A-174)+2\Delta\ge2s-5$. Together with $y+Q(y)\ge 2A+s$ they contradict the proposed low price. This argument uses the actual missing height at $n$, preserving information lost by replacing it with its speed limit.

## Last pair and terminal boundary

As in desk 21929 let $u$ start the run leading to the first single mover, $v$ be the first pair of that run and $L=Q(v)-(v-u)$. If $2Q(v)+u\le762$, Support62 applies the strengthened return estimate to show that the companion has run continuously since $n$ and the two movers are adjacent. In the far case the first sparse date $y$ after its hypothetical restart satisfies $Q(y)\le L$ and $y\le v-A-1$. The three upper bounds contradict the return price. The near case already follows from gather40 with the earlier opening parameter 170.

The four orientations of Late62 are those of Late61. For the continuing direction older at $n$, use the two alternative transported bounds. For the continuing direction younger, retain the price **in the other orientation** as well as the age estimates. The signed height speed limit for the missing neighbor, tension monotonicity and the two-run capacities give a contradiction in each case. Thus $2Q(v)+u\ge763$. The first singleton at $m$ satisfies $H(m)-m\ge764$, so receipt54 and the existing normalization give $R\ge766$.

## Site counts

Use one normal representative through date 765 from the prefix comparison in [desk 21911](https://github.com/jamesl34j/left-to-solve-biology/blob/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md). On this representative the singleton estimate preserves $Q(j)\ge\min(j+18,176)$ for $99\le j\le588$. Write $V$ for the original play's cumulative burn count minus its unused exposure allowance. The increment of $V$ is at least the representative's $\operatorname{need}(j)=\sum_i M_i(j)+2-j$.

* If the first split occurs by date 140, the earlier timing estimate and the new pair bound give $\operatorname{need}(j)\ge\min(j-51,89)$ from 122 to 588. Add these terms through 587 to $V(122)\ge4870$. This yields $V(588)\ge46173$.
* Otherwise any first pair has date at least 142. The previous early estimate gives $V(152)\ge7225$. From date 160 through 586 we have $Q(j)\ge178$ and $\operatorname{need}(j)\ge90$. These estimates give at least the same lower bound at 588.

Now $H(j)\ge j+764$ until 765 since the height front must keep moving. Summing costs one or two dates at a time gives, for $0\le k\le88$,
$$V(588+2k)\ge46173+k(178-k),\qquad V(589+2k)\ge46262+k(177-k).$$
Take $k=46$ in the first inequality and $k=88$ in the second. The horizon bound uses the earlier checkpoint inequality with this improved site count.

## Checking the proof

Use Lean and Mathlib 4.33.1. Extract the Lean blocks below under their headings in order. Keep the current directory and the compiled dependencies on LEAN_PATH. For each module X check the exit status and axiom reports from

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Only propext, Classical.choice and Quot.sound occur in the reported axiom lists.

Start with [desk 21929](https://github.com/jamesl34j/left-to-solve-biology/blob/016bbad56904ff2c1e97f2c00a7a268fa7daf28f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-19.md) through Receipt61 and its pinned dependencies, including all modules through Tally56 of [desk 21911](https://github.com/jamesl34j/left-to-solve-biology/blob/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md). Credit to the earlier contributors for normalization, the prefix tables, occupied segments, projections and deadline arguments as recorded there. No new computational prefix or optimization result is assumed.

## Endpoint61.lean

```lean
import Middle60
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t m n r : ℕ} {i a b c d : D}

/-- A singleton capacity with arbitrary upper bounds on the two
neighbouring coordinates of the fresh points. -/
theorem constrained61 (act : active s t i) (l r : ℤ)
    (bound : ∀ p ∈ front s t {i}, value (left i) p ≤ l ∧ value (right i) p ≤ r) :
    ((front s t {i}).card : ℤ) + M s t i ≤ l+r+bonus i := by
  let u := M s t i + 1 - bonus i - r
  have sub (p : V) (mp : p ∈ front s t {i}) : value (left i) p ∈ Icc u l := by
    have h := lower_sum mp
    have := bound p mp
    apply mem_Icc.mpr
    unfold u
    omega
  have card : (front s t {i}).card ≤ (Icc u l).card := by
    refine card_le_card_of_injOn (value (left i)) sub ?_
    intro p mp q mq e
    obtain ⟨a',b'⟩ := past_active p mp
    obtain ⟨c',g⟩ := past_active q mq
    exact by_point i (le_antisymm (past_max _ _ c' g _ a') (past_max _ _ a' b' _ c')) e
  obtain ⟨p,hp,k⟩ := active_iff.mp act
  have w := mem_Icc.mp (sub p (mem_filter.mpr ⟨hp,i,mem_singleton.mpr rfl,k⟩))
  rw [Int.card_Icc] at card
  unfold u at *
  omega

/-- An idle neighbour whose height has the current parity cannot have
its maximal coordinate represented on next turn's front if the sign
matches the current parity. -/
theorem endpoint61 (off : ¬active s t d) (par : (t:ℤ)%2=bonus d)
    (col : (t:ℤ)%2=H s t d%2) {p : V} (mp : p ∈ front s t {i}) :
    value d p ≤ M s t d - 1 := by
  obtain ⟨hit,g⟩ := past_active p mp
  have bit' := fresh_bit hit (fun k => (lt_irrefl _) (g p k))
  have high' : height d p ≤ H s (t+1) d := peak_lb _ hit
  have low := bonus_upper s t d
  have z := short_step s t d
  change 2*M s t d - bonus d ≤ H s t d at z
  unfold active at off
  unfold height sgn at high'
  unfold bonus at par low z
  split at par <;> rename_i h
  · rw [if_pos h] at high' low z
    omega
  rw [if_neg h] at high' low z
  omega

theorem improve61 (h : sides a b c) (u : active s t a) (v : active s t b)
    (off : ¬active s t c) (par : (t:ℤ)%2=bonus c)
    (col : (t:ℤ)%2=H s t c%2) :
    ((front s t {a}).card : ℤ) + H s t a ≤ M s t b + M s t c + M s t a := by
  have lin : ((front s t {a}).card : ℤ) + M s t a ≤
      M s (t+1) b + (M s t c - 1) + bonus a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply constrained61 u
      exact fun _ mp => ⟨peak_lb _ (past_active _ mp).1,endpoint61 off par col mp⟩
    rw [add_comm (M s (t+1) (right a))]
    apply constrained61 u
    exact fun _ mp => ⟨endpoint61 off par col mp,peak_lb _ (past_active _ mp).1⟩
  have eq := next_mass v
  have w := both_endpoints h u v
  have z : bonus a + bonus b = 1 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  omega

theorem split61 (p : pattern s t a b c)
    (par : (t:ℤ)%2=bonus a) (col : (t:ℤ)%2=H s t (opp c)%2) :
    H s t b - M s t a + M s t c + M s t (opp b) +
      paid s t (opp a) + paid s t a + 2 ≤ t := by
  have e : sides b a (opp c) ∧ c ∉ ({a,opp a} : Finset D) ∧
      opp c ∉ ({a,opp a} : Finset D) ∧ b ∉ ({a,opp a} : Finset D) ∧ a ≠ opp a := by
    rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have m' := paid_need (c:=c) s t {a,opp a} {b} e.2.1 e.2.2.1 (by
    intro i' h
    rw [mem_singleton.mp h]
    exact e.2.2.2.1) (by
    intro i' h
    rcases p.2.2.2.2 i' h with w|w|w <;> simp [w])
  have lin := improve61 e.1 p.2.2.1 p.2.1 (pat_quiet p).2.1
    (by rw [(sign_pattern p.1).2.2.2.2.1];exact par) col
  unfold need at m'
  rw [side_mass s t p.1] at m'
  simp [mass,e.2.2.2.2] at m'
  omega

/-- Before the first split some additional direction must advance
on the preceding turn. Record the final height and its parity. -/
theorem penultimate61 (p : pattern s t a b c) (early : ∀ k < t, ¬splitAt s k)
    (ut : n < t) :
    ((t:ℤ)%2 = H s t (opp c)%2) ∨
      ((t:ℤ)%2 = H s t (opp b)%2 ∧ H s n (opp b) < H s t (opp b)) ∨
      ((t:ℤ)%2 = H s t c%2 ∧ H s n c < H s t c) := by
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  change t=m+1 at eq
  have hit (i : D) (act : active s m i) :
      (t:ℤ)%2 = H s t i%2 ∧ H s n i < H s t i := by
    have v := move_parity act
    have u := height_mono s i (show n ≤ m by omega)
    have w := height_change s m i
    unfold active at act
    rw [eq]
    omega
  have z := other_axes s a (show m ≤ t by omega) early
  rw [side_high _ _ p.1,side_high s t p.1] at z
  have y := height_change s m b
  by_cases g : active s m (opp c)
  · exact Or.inl (hit _ g).1
  by_cases e : active s m (opp b)
  · exact Or.inr (Or.inl (hit _ e))
  refine Or.inr (Or.inr (hit _ ?_))
  unfold active at *
  rw [eq] at z
  omega

#print axioms split61
#print axioms penultimate61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Debit61.lean

```lean
import Endpoint61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n r : ℕ} {a b c : D}

set_option maxHeartbeats 2300000 in
/-- Parity on the two restart dates. If the bill just attains the
previous lower bound, no direction is available to accompany the
three split movers on their preceding turn. -/
theorem debit61 (n t A B D E X V Y Z F C' E' P R q Q δ α : ℤ)
    (pb : n%2=B%2) (pd : n%2=D%2) (sy : α=0 ∨ α=1)
    (p : δ=(2*α-1)*(t%2)) (pn : Q%2=(F+Y+Z)%2)
    (e : n+18 ≤ q+B+E) (cm : A ≤ B + 2*C')
    (a : X ≤ 2*P+1-α) (d : D ≤ 2*R+α) (el : E ≤ Y)
    (y : Y ≤ 2*E'+1-α) (z : Z ≤ 2*C'+α)
    (row : n+q ≤ X+D+1) (sharp : n+q ≤ X+D+1-α+V-A+B)
    (cost : 2*B-2*n + 2*C'+2*E'+2*R+2*P+2 ≤ Q-q+A+δ)
    (better : t%2=α → t%2=F%2 →
      2*B-2*n + 2*C'+2*E'+2*R+2*P+4 ≤ Q-q+A+δ)
    (prev : t%2=F%2 ∨ (t%2=Y%2 ∧ E<Y) ∨ (t%2=Z%2 ∧ V<Z)) :
    q+19 ≤ Q := by
  have cap : δ ≤ α := by rcases sy with h|h <;> rw [h] at p <;> omega
  let b := B+2*E'-n+q-17-α
  let f := 2*R+2*P-n-q+2
  have b0 : 0 ≤ b := by unfold b;omega
  have f0 : 0 ≤ f := by unfold f;omega
  have low : 1 ≤ b+f := by
    by_contra! bad
    have a1 : b=0 := by omega
    have a2 : f=0 := by omega
    unfold b at a1
    unfold f at a2
    have d1 : D=2*R+α := by omega
    omega
  by_contra! no
  simp only [b,f] at low b0 f0
  have rise : Q=q+18 := by omega
  have sat : A=B+2*C' := by omega
  have eq : δ=α := by omega
  have ph : t%2=α := by rcases sy with h|h <;> rw [h] at p <;> omega
  have off : t%2≠F%2 := by intro v;have := better ph v;omega
  rcases prev with g|⟨g,j⟩|⟨g,j⟩
  · exact off g
  · omega
  have tall : n+q ≤ X+D := by omega
  have all : B+2*E'-n+q-17-α=0 := by omega
  omega

/-- Consecutive triple b,−c,−a. Project b,−c, leaving the restart charge
for −a in full. The opposite signs of b and −c remove the parity loss. -/
theorem row61 (side : sides a b c) (nr : n ≤ r) (kick : ∃ k, k+1=n ∧ ¬active s k (opp a))
    (ab : active s r b) (ag : active s r (opp c)) (off : ¬active s r a)
    (all' : ∀ d, active s r d → d=opp a ∨ d=b ∨ d=opp c) :
    high s r - 2*(r:ℤ) ≤ span s r a + r - n + 1 - bonus a +
      H s r c - 2*M s r c := by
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

set_option maxHeartbeats 3500000 in
/-- Let N and U be the restart dates of the isolated direction and
the direction opposite it. At the first turn with three advances
between these dates, b and −a both advance. The third advance is
either c or −c. The intervening four-advance turns finance its delay. -/
theorem middle61 (p : pattern s t a b c) (early : ∀ i < t, ¬splitAt s i)
    (gap : lastIdle s t a < t) (base : 18 ≤ surplusH s 17) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    let gain := surplusH s u - surplusH s n
    (u:ℤ) - n ≤ gain ∨
    (high s n - 2*(n:ℤ) ≤ span s n a + gain + 1 ∧
      high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 ∧
      high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 - bonus a +
        H s u c - H s n a + H s n b ∧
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
    constructor
    · have f := row61 p.1 nr kick ab ag oa only
      have h := height_mono s a ru.le
      have w := height_mono s c ru.le
      have u' : M s n c ≤ M s r c := peak_mono _ _ nr
      have v := sharp_corner39 s n
        (show sides (opp b) (opp a) c from by
          rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
      rw [(opp_facts a).2,(opp_facts b).2] at v
      unfold span at f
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

#print axioms middle61
#print axioms debit61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Spread61.lean

```lean
import Debit61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n r : ℕ} {a b c : D}

set_option maxHeartbeats 2500000 in
/-- The consecutive case of the first triple between the two restarts
forces nineteen additional units of surplus. -/
theorem spread61 (p : pattern s t a b c) (prior : ∀ k < t, ¬splitAt s k)
    (gap : lastIdle s t a < t)
    (fund : 18 ≤ bonus_width s (lastIdle s t (opp a)) b) :
    let n := lastIdle s t (opp a)
    let u := lastIdle s t a
    high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 →
    high s n - 2*(n:ℤ) ≤ H s u a + H s n (opp a) + 1 - bonus a +
      H s u c - H s n a + H s n b →
    surplusH s n + 19 ≤ surplusH s t := by
  intro n u row sharp
  have vn : lastIdle s t b < n := (run_order p prior).1
  have nu : n < u := (run_order p prior).2
  have nt : n < t := nu.trans gap
  have dphase := move_parity ((idle_bounds s t (opp a)).2.2 n le_rfl nt)
  have bphase := move_parity ((idle_bounds s t b).2.2 n vn.le nt)
  have tb := uninterrupted vn.le nt.le
  have td := idle_run s t (opp a)
  have ea := other_axes s a nt.le prior
  have ma := active_mass p.2.1
  have pa := lower_bill s t a
  have pd := lower_bill s t (opp a)
  have me := bonus_upper s t (opp b)
  have mc := bonus_upper s t c
  obtain ⟨_,bc,bd,be,_,sy⟩ := sign_pattern p.1
  rw [bc] at mc
  rw [bd] at pd
  rw [be] at me
  have mm : M s n c ≤ M s t c := peak_mono _ _ nt.le
  have angle := sharp_corner39 s n
    (show sides (opp b) (opp a) c from by
      rcases p.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide)
  rw [(opp_facts a).2,(opp_facts b).2] at angle
  have prev := penultimate61 p prior gap
  have eu := height_mono s (opp b) nu.le
  change u < t at gap
  change H s u a ≤ 2*paid s t a + 1 - bonus a at pa
  change H s n (opp a) ≤ 2*paid s t (opp a)+1-(1-bonus a) at pd
  change H s t (opp a) + n = H s n (opp a) + t at td
  change 18 ≤ bonus_width s n b at fund
  unfold bonus_width span at fund
  apply debit61 n t (H s n a) (H s n b) (H s n (opp a)) (H s n (opp b))
    (H s u a) (H s u c) (H s t (opp b)) (H s t c) (H s t (opp c))
    (M s t c) (M s t (opp b)) (paid s t a) (paid s t (opp a)) _ _
    (offsetH t a) (bonus a) bphase dphase sy rfl
  · have e := side_high s t p.1
    have h := move_parity p.2.1
    have i := move_parity p.2.2.1
    have j := move_parity p.2.2.2.1
    unfold surplusH;omega
  · unfold surplusH;omega
  · omega
  · exact pa
  · omega
  · exact height_mono _ _ nt.le
  · exact me
  · omega
  · unfold surplusH;omega
  · unfold surplusH;omega
  · have fb := (split_accounts p).2.2.2.2
    unfold surplusH offsetH
    linarith only [td,tb,ma,ea,fb]
  · intro hi col
    have fb := split61 p hi col
    unfold surplusH offsetH
    linarith only [td,tb,ma,ea,fb]
  simp only [u] at eu ⊢
  omega

#print axioms spread61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Prices61.lean

```lean
import Spread61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t : ℕ} {a b c : D}

/-- Linear prices at the first split. The three cases are classified by
the first triple between the two last stationary turns, if any. -/
def Prices61 (s : Strategy) (t : ℕ) (a b c : D) : Prop :=
  341 ≤ 2*horizonCost s t a + 3*surplusH s t ∧
  344 ≤ 2*horizonCost s t c + 3*surplusH s t ∧
  530 ≤ 3*horizonCost s t a + H s t b + H s t (opp c) + 3*surplusH s t ∧
  171 ≤ horizonCost s t b + surplusH s t ∧
  170 ≤ 3*surplusH s t + span s t a ∧ 170 ≤ 3*surplusH s t + span s t b ∧
  37 ≤ surplusH s t ∧ 47 ≤ (t:ℤ) ∧
  20 ≤ H s t a ∧ 20 ≤ H s t (opp a) ∧
  (∀ R : ℤ,
    3*surplusH s t + t - H s t a - 2*((t:ℤ)-H s t b) + H s t (opp b) + H s t c + 1 ≤ R →
      517 ≤ 3*R + H s t (opp b) + H s t c + t - H s t a + 3*surplusH s t ∧
      530 ≤ 3*R + H s t (opp b) + H s t c + t - H s t (opp a) + 3*surplusH s t ∧
      526 ≤ 3*R + 2*(H s t (opp b) + H s t c + t - H s t a) -
        3*((t:ℤ)-H s t b) + 3*surplusH s t)

set_option maxHeartbeats 65000000 in
theorem prices61 (initial : Reached s 0) (p : pattern s t a b c)
    (prior : ∀ k < t, ¬splitAt s k) : Prices61 s t a b c := by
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
  simp only [offsetH, surplusH, span, bonus_width, baseH, n, u] at nSum uSum ud td ub tb ta ug tg te tc uc ue ua na ng ea wa wb wc qt pa pd angleG angleA mm loss off qn qu fnA fnB tr cap rt
  unfold Prices61 horizonCost surplusH span
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | intro R ry;refine ⟨?_,?_,?_⟩
    | have ry := qn
  all_goals
    rcases tr with aux|⟨aux,row,sharp,extra⟩|⟨aux,extra,cap',iso1,iso2,iso3⟩
    all_goals first
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,aux,extra,cap',iso1,iso2,iso3]
      | linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,aux,cap]
      | have plus := rt row sharp
        rcases extra with h|h|h|h
        all_goals linarith only [nSum,uSum,tSum,ud,td,ub,tb,ta,ug,tg,te,tc,uc,ue,ua,na,ng,gc,
          ea,wa,wb,wc,qt,ma,mb,md,pa,pd,me,mc,mg,mg',pb,fA,fD,f0,fb,fAB,fBD,
          angleG,angleA,mm,loss,off,pos,one,qn,qu,zeroE,zeroD,zeroA,zeroC,zeroH,zeroN,
          lossD,ug',nb,eu,ec,fnA,fnB,step,big,ry,aux,h,row,sharp,plus]

#print axioms prices61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Reserve61.lean

```lean
import Reserve60
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t v n r : ℕ} {a b c d i j : D}

/-- If the younger member of the pair missed the preceding turn
after the crossing, at least one of the three directions b,−b,c
advanced that turn. -/
theorem next61 (side : sides a b c) (rn : r ≤ n)
    (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u (opp c))
    (vr : v+1 < r) :
    H s (v+1) b + H s (v+1) (opp b) + H s (v+1) c + 1 ≤
      H s r b + H s r (opp b) + H s r c := by
  rcases kick with h|⟨u,rfl,off⟩
  · omega
  have un : u < n := by omega
  have card := dense u un
  have z := high_step s u
  rw [side_high s (u+1) side,side_high s u side] at z
  have u1 := height_change s u a
  have u2 := height_change s u (opp a)
  have m1 := height_mono s b (show v+1 ≤ u by omega)
  have m2 := height_mono s (opp b) (show v+1 ≤ u by omega)
  have m3 := height_mono s c (show v+1 ≤ u by omega)
  unfold active at off
  omega

/-- A returning split with b already advancing preserves a weighted
combination of its progress and the two rear heights through date r. -/
theorem pressure61 (p : pattern s t a b c) (pre : ∀ k < t, ¬splitAt s k)
    (rn : r ≤ n) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (g : active s r (opp c)) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u (opp c))
    (short : high s r - span s r a < 2*(r:ℤ)) :
    let P := 3*surplusH s t + t - H s t a - 2*((t:ℤ)-H s t b) +
      H s t (opp b) + H s t c + 1
    3*surplusH s t + t ≤ (r:ℤ)+surplusH s n ∨
      3*(P-((t:ℤ)-H s t b)) + 2*(H s t (opp b)+H s t c) ≤
      3*(surplusH s n + H s r b) + 2*(H s r (opp b)+H s r c) + 1 := by
  intro P
  have tr := (reserve50 p pre rn dense short).1
  obtain ⟨v,x,y,z,tv,vr,ax,pat,eq⟩ := critical50 tr.le pre
    (fun k h => dense k (h.trans_le rn)) short
  have charge := age50 pat eq
  have q : surplusH s t ≤ surplusH s v := by
    have z := high_three_window s t v tv (fun k _ h => dense k (by omega))
    unfold surplusH;omega
  have w : surplusH s v ≤ surplusH s n := by
    have z := high_three_window s v n (by omega) (fun k _ h => dense k h)
    unfold surplusH;omega
  by_cases young : t ≤ lastIdle s v y
  · left;omega
  have old := (idle_bounds s v y).2.2 t (by omega)
  have hit : active s t y := by
    rcases tv.eq_or_lt with h|h
    · rw [h];exact pat.2.2.1
    exact old h
  obtain ⟨ex,ey,ez⟩ := same_axis50 p pat.1 ax hit
  subst a b c
  right
  have h := repeat50 pat tv eq (by omega)
  have v1 := height_change s v y
  have by' := pat.2.2.1
  have run := uninterrupted (show lastIdle s v y ≤ t by omega) tv
  have le : v+1 ≤ r := by omega
  have advance := height_mono s y le
  have t1 : t ≤ v+1 := by omega
  have e := height_mono s (opp y) t1
  have f := height_mono s z t1
  unfold active at by'
  unfold P
  rcases le.eq_or_lt with h'|h'
  · have cost := repeat60 pat tv eq (by omega) vr g
    have e' := height_mono s (opp y) le
    have f' := height_mono s z le
    omega
  have more := next61 p.1 rn dense kick h'
  omega

theorem transverse61 (p : pattern s t a b c) (pre : ∀ k < t, ¬splitAt s k)
    (rn : r ≤ n) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (short : high s r - span s r d < 2*(r:ℤ))
    (which : d=c ∨ d=opp c)
    (ta : 170 ≤ 3*surplusH s t + span s t a)
    (tb : 170 ≤ 3*surplusH s t + span s t b)
    (q : 37 ≤ surplusH s t) (late : 47 ≤ (t:ℤ)) :
    172 ≤ (r:ℤ)+surplusH s n+surplusH s t := by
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

/-- Keeping a copy of the speed deficit of the older mover allows
the alternate weighting of the pair estimate used in route61. -/
theorem sparse_corner61 (ne : i ≠ j) (a : active s n i) (b : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (rn : r ≤ n) (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j)
    (h : sides i j c)
    (short : high s r - span s r c < 2*(r:ℤ)) :
    2*(H s r (opp i) + H s r (opp j) + (r:ℤ) - H s r c) -
      3*((r:ℤ)-H s r i) + 2 ≤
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
  have pos : 0 ≤ bonus i := by unfold bonus;split <;> decide
  have low := rate_from s c rn
  unfold need at ps
  rw [side_mass s n h] at ps
  unfold span at short
  rw [side_high s r h] at short
  omega

#print axioms sparse_corner61
#print axioms transverse61
#print axioms pressure61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Calendar61.lean

```lean
import Prices61
import Reserve61
import Results40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {t n r : ℕ} {a b c d i j : D}

theorem tariff61 (p : pattern s t a b c) (z : Prices61 s t a b c) :
    ∀ i, 341 ≤ 2*horizonCost s t i + 3*surplusH s t := by
  obtain ⟨za,zc,_,wb,_,_,q,_,_,_,_⟩ := z
  intro i
  have e : i=a ∨ i=opp a ∨ i=b ∨ i=opp b ∨ i=c ∨ i=opp c := by
    have := p.1
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> fin_cases i <;> decide
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> try rw [flip_cost]
  all_goals omega

theorem orient61 (side : sides a b c) (adj : sides i j a)
    (h : ({opp i,opp j} : Finset D) = {opp b,c}) : i=b ∧ j=opp c := by
  have ne : i ≠ opp c := by
    intro z
    rw [z] at adj
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases adj with ⟨rfl,u⟩|⟨rfl,u⟩ <;>
      revert u <;> fin_cases a <;> decide
  have eq : j=opp c := by
    have v : c ∈ ({opp i,opp j} : Finset D) := by rw [h];simp
    simp only [mem_insert,mem_singleton] at v
    rcases v with v|v
    · rw [v,(opp_facts i).2] at ne
      exact (ne rfl).elim
    rw [v,(opp_facts j).2]
  have v : opp i ∈ ({opp b,c} : Finset D) := by rw [←h];simp
  simp only [mem_insert,mem_singleton] at v
  rcases v with v|v
  · constructor
    · have w := congrArg opp v
      rwa [(opp_facts i).2,(opp_facts b).2] at w
    exact eq
  rw [←v,(opp_facts i).2] at ne
  exact (ne rfl).elim

set_option maxHeartbeats 4500000 in
theorem route61 (p : pattern s t a b c) (z : Prices61 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (rn : r ≤ n)
    (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (side : sides i j d) (ai : active s r i) (aj : active s r j)
    (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    517 ≤ 3*((r:ℤ) + surplusH s n) + H s t (opp i) + H s t (opp j) +
      t - H s t d + 3*surplusH s t ∧
    (526 ≤ 3*((r:ℤ) + surplusH s n) + H s t (opp i) + H s t (opp j) +
      t - H s t d + 3*surplusH s t ∨
     525 ≤ 3*((r:ℤ) + surplusH s n) +
       2*(H s r (opp i) + H s r (opp j) + r - H s r d) -
       3*((r:ℤ)-H s r i) + 3*surplusH s t) := by
  obtain ⟨tr,base,_,_,_⟩ := reserve50 p pre rn dense short
  obtain ⟨_,_,far,wb,ta,tb,q,late,ha,hd,ends⟩ := z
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
    obtain ⟨fa,fd,_⟩ := ends _ old
    have same := pair_height s t h
    rcases e with u|u
    · subst d
      obtain ⟨u,v⟩ := orient61 p.1 side h
      subst i j
      rw [(opp_facts c).2]
      refine ⟨by omega,?_⟩
      rcases pressure61 p pre rn dense act kick short with big|pr
      · have := h_lo s t c;omega
      right
      have speed := rate_from s a tr.le
      have pay := (ends _ le_rfl).2.2
      omega
    rw [u];omega
  have weight : 20 ≤ H s t (opp i) + H s t (opp j) := by
    have qa := h_lo s t b
    have qb := h_lo s t c
    have qc := h_lo s t (opp c)
    have qd := h_lo s t (opp b)
    rcases k with k|k|k|k <;> rw [pair_height s t k] <;> omega
  rcases e with e|e|e
  · rw [e] at base;omega
  · rw [e,flip_cost] at base;omega
  have ful := transverse61 p pre rn dense short e ta tb q late
  omega

theorem charged61 (p : pattern s t a b c) (z : Prices61 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k) (dense : ∀ k < n, 3 ≤ (moves s k).card)
    (ne : i ≠ j) (ai : active s n i) (aj : active s n j)
    (pair : ∀ x, active s n x → x=i ∨ x=j)
    (side : sides i j d) (rn : r ≤ n)
    (kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j)
    (ri : ∀ k, r ≤ k → k < n → active s k i)
    (rj : ∀ k, r ≤ k → k < n → active s k j)
    (short : high s r - span s r d < 2*(r:ℤ)) :
    176 ≤ (n:ℤ)+surplusH s t := by
  have ir : active s r i := by
    rcases rn.eq_or_lt with eq|lt
    · rwa [eq]
    exact ri _ le_rfl lt
  have jr : active s r j := by
    rcases rn.eq_or_lt with eq|lt
    · rwa [eq]
    exact rj _ le_rfl lt
  have cost := route61 p z pre rn dense side ir jr kick short
  have corner' := sparse_corner ne ai aj pair rn kick ri rj side short
  have corner'' := sparse_corner61 ne ai aj pair rn kick ri rj side short
  have tr : t < r := (reserve50 p pre rn dense short).1
  have h1 := height_mono s (opp i) tr.le
  have h2 := height_mono s (opp j) tr.le
  have h3 := rate_from s d (tr.le.trans rn)
  unfold surplusH at cost ⊢
  omega

theorem haul61 (p : pattern s t a b c) (z : Prices61 s t a b c)
    (pre : ∀ k < t, ¬splitAt s k)
    (many : ∀ k < n, 3 ≤ (moves s k).card) (small : (moves s n).card < 3) :
    176 ≤ (n:ℤ)+surplusH s t := by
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
    exact charged61 p z pre many ne ai aj pair (Or.inl ⟨rfl,rfl⟩) rn (kick _) ri rj
      (close_axis ai aj pair rn ri rj)
  have rn := (idle_bounds s n i).1
  have rj := fun k (h : lastIdle s n i ≤ k) => (idle_bounds s n (left i)).2.2 k (e.trans h)
  have ri := (idle_bounds s n i).2.2
  have side : sides (left i) i (opp (right i)) := by fin_cases i <;> unfold sides <;> decide
  have short := close_axis ai aj pair rn ri rj
  apply charged61 p z pre many ne.symm aj ai (fun x h => (pair x h).symm) side rn (kick _) rj ri
  unfold span at short ⊢
  rw [(opp_facts (right i)).2]
  omega

#print axioms haul61
theorem surplus61 (initial : Reached s 0) (prior : ∀ k < t, ¬splitAt s k)
    (sp : splitAt s t) : 37 ≤ surplusH s t := by
  obtain ⟨a,b,c,p⟩ := orient sp
  obtain ⟨_,_,_,_,_,_,q,_⟩ := prices61 initial p prior
  exact q

#print axioms surplus61
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Rigid62.lean

```lean
import Receipt61

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n v B X : ℕ} {i j : D}

/-- A short restart date at the first pair identifies its senior member.
The rotated bill then controls its two neighbors together. -/
theorem rigid62 (init : Reached s 0) (many : ∀ k < n, 3 ≤ (moves s k).card)
    (few : (moves s n).card < 3) (ai : active s n i)
    (shortRun : lastIdle s n i < 73) (price : FirstBill60 s n X) :
    (X:ℤ)+2 + H s n (left i) + H s n (right i) ≤
      2*H s n i + 3*excess39 s n := by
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
    have tr := (reserve50 p clean rn many short).1
    obtain ⟨v,x',y,z',tv,vr,_,pat,eq⟩ := critical50 tr.le clean
      (fun k h => many k (h.trans_le rn)) short
    have charge := age50 pat eq
    have rise := high_three_window s t v tv (fun k _ h => many k (by omega))
    unfold surplusH at charge q
    omega
  obtain ⟨l,el⟩ := first_adjacent39 s n many few
  have il : i ∈ moves s n := mem_filter.mpr ⟨mem_univ _,ai⟩
  have jl : j ∈ moves s n := mem_filter.mpr ⟨mem_univ _,aj⟩
  rw [el] at il jl
  have order : j = left i ∨ j = right i := by
    simp only [mem_insert,mem_singleton] at il jl
    rcases il with rfl|rfl <;> rcases jl with rfl|rfl
    · exact (ne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (by fin_cases j <;> decide)
    exact (ne rfl).elim
  obtain ⟨d,side⟩ : ∃ d, sides i j d := order.elim
    (fun e => ⟨right i,Or.inl ⟨e,rfl⟩⟩) (fun e => ⟨left i,Or.inr ⟨e,rfl⟩⟩)
  have both := fun x h => (pair x h).symm
  have amount := price.2 i j d ne.symm ai aj both lt side
  have transverse := thirdSpan54 side pair
  have total := side_high s n side
  unfold span at transverse
  unfold excess39
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

#print axioms rigid62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Price62.lean

```lean
import Rigid62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v : ℕ} {j : D}

theorem absent62 (nv : n ≤ v)
    (two : ∀ k, n ≤ k → k < v → 2 ≤ (moves s k).card)
    (prior : ∀ k, n ≤ k → k < v → (moves s k).card < 3 →
      ∀ i, active s k i → active s n i) (miss : ¬active s n j) :
    H s v j ≤ H s n j + excess39 s v - excess39 s n := by
  induction v,nv using Nat.le_induction with
  | base => omega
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

set_option maxHeartbeats 1400000 in
theorem price62 {B X : ℕ} (init : Align.Reached s 0)
    (bank : (B:ℤ) ≤ excess39 s n) (price : FirstBill60 s n X) (good : 3*B ≤ X+5)
    (early : ∀ k < n, 3 ≤ (moves s k).card)
    (first : (moves s n).card < 3)
    (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (on : active s v j)
    (later : n < lastIdle s v j) :
    3*(B:ℤ)+69 ≤ (v:ℤ) + 2*excess39 s v := by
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
      H s y d ≤ H s n d + excess39 s y - excess39 s n := by
    apply absent62 (by unfold p at py;omega) (fun k l h => two k l (h.le.trans yv)) _ miss
    intro k nk ky f i ai
    rcases nk.eq_or_lt with e|e
    · exact e.symm ▸ ai
    exact (idle_bounds s k i).2.2 n (no k ky f i ai) e
  have ny := np.le.trans py
  have q := (firstBill490 init early first).1
  have late := ((Align.opening170 init).2 n early first).1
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
  have old := rigid62 init early first main (by omega) price
  unfold excess39 at old
  have slope := (slope61 ne ai jy pair py kick (idle_bounds s y j).2.2).2
  have ln := height_rate s n (left i)
  have rn := height_rate s n (right i)
  have x' := rate_from s (left i) ny
  have z := rate_from s (right i) ny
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

#print axioms price62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Support62.lean

```lean
import Price62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n v y p u m B : ℕ} {i j d : D}

theorem no_restart62 {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (good : 3*B ≤ X+5) (large : 170 ≤ B) (cap : B ≤ 178)
    (first : (moves s n).card < 3) (uv : u ≤ v) (early0 : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+B ≤ high s n) (two : ∀ k, n ≤ k → k ≤ v → 2 ≤ (moves s k).card)
    (few : (moves s v).card < 3) (act : active s v j)
    (bound : (lastIdle s v j:ℤ)+1 ≤ 4*(v:ℤ) - high s v - u)
    (early : 340 ≤ v)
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
  have yu : y ≤ u := by omega
  have extra := over_span (s:=s) yu 2 (fun k l e => two k (by omega) (by omega))
  have finalRun := high_three_window s u v uv denseEnd
  omega

theorem support62 {B : ℕ} {X : ℕ} (init : Align.Reached s 0) (price : FirstBill60 s n X)
    (good : 3*B ≤ X+5) (large : 170 ≤ B) (cap : B ≤ 178)
    (first : (moves s n).card < 3) (_one : sole s m d) (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card)
    (kn : 99 ≤ n) (nu : n ≤ u) (early : ∀ k < n, 3 ≤ (moves s k).card)
    (bank : 2*(n:ℤ)+B ≤ high s n)
    (far : 340 ≤ v) (low : (B:ℤ) + 3*(v:ℤ) ≤ high s v + u)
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
  have bound := no_restart62 (u:=u) init price good large cap first uv early bank many (by omega) aj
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

#print axioms no_restart62
#print axioms support62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Late62.lean

```lean
import Support62
import Missing60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {u v m n : ℕ} {j d c : D}

def Strong62 (s : Strategy) (n : ℕ) : Prop :=
  (176:ℤ) ≤ excess39 s n ∧ 3*(n:ℤ)+37 ≤ high s n ∧ FirstBill60 s n 517 ∧
  ∀ i j d, i ≠ j → active s n i → active s n j → (∀ x, active s n x → x=i ∨ x=j) →
    lastIdle s n i ≤ lastIdle s n j → sides i j d →
    529 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) +
      n - H s n d + 3*(high s n - 3*(n:ℤ)) ∨
    528 ≤ 3*H s n i + 2*(H s n (opp i) + H s n (opp j) + n - H s n d) -
      3*((n:ℤ)-H s n i) + 3*(high s n - 3*(n:ℤ))

set_option maxHeartbeats 7300000 in
theorem lateCost62 (init : Reached s 0)
    (price : ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong62 s r)
    (one : sole s m d)
    (uv : u ≤ v) (vm : v ≤ m)
    (kick : ∃ k, u=k+1 ∧ ¬active s k d)
    (run : ∀ r, u ≤ r → r < m → active s r d)
    (ne : j ≠ d) (aj : active s v j) (ad : active s v d)
    (pair : ∀ i, active s v i → i=j ∨ i=d)
    (dense : ∀ r, u ≤ r → r < v → 3 ≤ (moves s r).card)
    (prior : ∀ r, 91 ≤ r → r < u → 2 ≤ (moves s r).card) :
    763 ≤ (v:ℤ) + excess39 s v + (high s v + u - 3*(v:ℤ)) := by
  classical
  have op := opening170 init
  obtain ⟨_,n,kn,nu,early,two,support⟩ :=
    gather40 op one uv vm kick run ne aj pair dense prior
  obtain ⟨bank,start,small,young⟩ := price n early two
  unfold excess39 at bank
  have b := over_span (s:=s) nu 2 (fun k l h => prior k (by omega) h)
  have g := high_three_window s u v uv dense
  obtain ⟨_,width⟩ := firstPair54 init early two
  by_contra! refute
  unfold excess39 at refute
  have low : 2*(high s v-2*(v:ℤ))+u ≤ 762 := by omega
  obtain ⟨⟨c,side⟩,pn⟩ : (∃ c, sides j d c) ∧ lastIdle s v j ≤ n := by
    by_cases far : 340 ≤ v
    · exact support62 (B:=174) init small (by decide) (by decide) (by decide) two one uv vm kick run ne aj ad pair dense prior kn nu early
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
      have vold := height_mono s c nv
      have cmp := height_rate s n c
      have maxD := height_rate s v d
      have cv := height_rate s v c
      cases max_choice (0:ℤ) ((v:ℤ) - 3*(high s n - 2*(n:ℤ)) + n + (high s v + u - 3*(v:ℤ))) with
      | inl h =>
        rw [h] at miss
        rcases e with e|e <;> linarith only [highL,bank,start,e,angle,sign,grow,oldd,a1,a2,a3,miss,eq,low,old,qj,
          jd,jc,cv,maxD,oldc,sums,sumv,sign_j]
      | inr h =>
        rw [h] at miss
        rcases e with e|e <;> linarith only [highL,bank,start,e,angle,sign,grow,oldd,a1,a2,a3,miss,eq,low,old,qj,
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
    have miss := missing60 nu uv two many dense (c:=c) (by
      intro act
      have z1 : c ≠ d ∧ c ≠ j := by
        rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> decide
      exact (both c act).elim z1.1 z1.2)
    unfold excess39 at miss
    cases max_choice (0:ℤ) ((v:ℤ) - 3*(high s n - 2*(n:ℤ)) + n + (high s v + u - 3*(v:ℤ))) with
    | inl h =>
      rw [h] at miss
      rcases rotated with rotated|rotated <;> linarith only [a1,a2,a3,tight,highL,bank,start,sums,sumv,od,grow,old,oldd,z,w,eq,low,
        zz,zy,rotated,angle,sg,sign_j,miss,sv,jd,jc,qj,oc]
    | inr h =>
      rw [h] at miss
      rcases rotated with rotated|rotated <;> linarith only [a1,a2,a3,tight,highL,bank,start,sums,sumv,od,grow,old,oldd,z,w,eq,low,
        zz,zy,rotated,angle,sg,sign_j,miss,jd,jc,qj,oc,oldc]
  subst i
  have rel : sides c j (opp d) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases j <;> unfold sides <;> decide
  obtain ⟨zz,zy,_,z⟩ := lower _ rel
  unfold surplusH at z zz zy
  norm_num only [Nat.cast_ofNat] at zz zy
  have runD := height_run uv (fun k l h => run k l (h.trans_le vm))
  have oldD := height_mono s d nu
  have cv := height_rate s v c
  linarith only [a1,a2,a3,sign_j,cv,sumv,tight,highL,bank,start,sums,oc,grow,old,oldd,z,w,eq,low,zz,zy,
    runD,oldD,jc,qj,od,oldc]

#print axioms lateCost62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Bank62.lean

```lean
import Late62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {m n j : ℕ}

def Package62 (s : Strategy) : Prop :=
  ∀ r, (∀ k < r, 3 ≤ (moves s k).card) → (moves s r).card < 3 → Strong62 s r

theorem sole_floor62 {d : D} (raw : Stage39 s) (init : Align.Reached s 0) (bill : Package62 s) (late : 99 ≤ m)
    (many : ∀ r, 99 ≤ r → r < m → 2 ≤ (moves s r).card)
    (one : sole s m d) : 764 ≤ high s m - (m:ℤ) := by
  obtain ⟨u,v,j,ku,uv,vm,kick,run,ne,aj,ad,pair,big,dense,prior⟩ := extract39 raw late many one
  have z := lateCost62 init bill one uv vm kick run ne aj ad pair dense prior
  have floor : 99 ≤ v := by
    have := both_runs39 uv vm kick run ne pair
    omega
  have g := over_span (s:=s) vm 2 (fun i l h => many i (by omega) h)
  have y := run_end39 (uv.trans vm) kick run one
  unfold excess39 at z
  omega

theorem sharp_boundary62 (raw : Stage39 s) (init : Align.Reached s 0) (bill : Package62 s)
    (stop : Contained (play s m)) :
    766 ≤ (rim (burn s m)).card := by
  obtain ⟨n,late,many,d,one⟩ := first_single39 raw stop
  have z := sole_floor62 raw init bill late many one
  have f := receipt54 stop n
  omega

theorem persistent62 (init : Align.Reached s 0) (raw : Stage39 s) (bill : Package62 s) (late : 99 ≤ n)
    (early : n ≤ 588) :
    (∀ r < n, 3 ≤ (moves s r).card) ∨
    ((176:ℤ) ≤ excess39 s n ∧
      (764 ≤ high s n - (n:ℤ) ∨ ∀ r, 99 ≤ r → r < n → 2 ≤ (moves s r).card)) := by
  induction n,late using Nat.le_induction with
  | base => exact Or.inl (no_sparse99 (Align.opening170 init))
  | succ j h ih =>
    have step := high_step s j
    have paid : (176:ℤ) ≤ excess39 s j ∧
        (764 ≤ high s j - (j:ℤ) ∨ ∀ r, 99 ≤ r → r < j → 2 ≤ (moves s r).card) ∨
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
      by_cases high : 764 ≤ high s j - (j:ℤ)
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
        apply sole_floor62 raw init bill h prior (d:=d)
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

theorem steady62 (init : Align.Reached s 0) (raw : Stage39 s) (bill : Package62 s) (late : 99 ≤ n)
    (early : n ≤ 588) : min (n+18:ℤ) 176 ≤ excess39 s n := by
  rcases persistent62 init raw bill late early with dense|price
  · have h := (bridge91 raw).1
    have g := high_three_window s 99 n late (fun i _ h => dense i h)
    unfold excess39
    omega
  exact le_trans (min_le_right _ _) price.1

#print axioms sole_floor62
#print axioms sharp_boundary62
#print axioms steady62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Package62.lean

```lean
import Calendar61
import Bank62
import First60

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset Align
variable {s : Strategy} {n : ℕ}

set_option maxHeartbeats 1200000 in
theorem package62 (init : Reached s 0) : Package62 s := by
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
  have z := prices61 init p clean
  have count := haul61 p z clean many few
  have q := z.2.2.2.2.2.2.1
  unfold surplusH at count q
  have g := high_three_window s t n tn.le (fun k _ h => many k h)
  have start : 3*(n:ℤ)+37 ≤ high s n := by omega
  refine ⟨by unfold excess39;omega,start,?_⟩
  suffices common : ∀ i j d, i ≠ j → active s n i → active s n j →
      (∀ x, active s n x → x=i ∨ x=j) → lastIdle s n i ≤ lastIdle s n j → sides i j d →
      520 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) +
        n - H s n d + 3*(high s n - 3*(n:ℤ)) ∧
      (529 ≤ 3*H s n i + H s n (opp i) + H s n (opp j) +
        n - H s n d + 3*(high s n - 3*(n:ℤ)) ∨
      528 ≤ 3*H s n i + 2*(H s n (opp i) + H s n (opp j) + n - H s n d) -
        3*((n:ℤ)-H s n i) + 3*(high s n - 3*(n:ℤ))) by
    refine ⟨⟨by omega,?_⟩,fun i j d a b c e f h => (common i j d a b c e f h).2⟩
    intro i j d a b c e f h
    have x := (common i j d a b c e f h).1
    omega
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
  have kick : r=0 ∨ ∃ u, r=u+1 ∧ ¬active s u j :=
    (Nat.eq_zero_or_pos _).imp_right (last_idle_step39 s n j)
  have price := route61 p z clean rn many side ir jr kick short
  have hi' := height_mono s (opp i) rn
  have hj' := height_mono s (opp j) rn
  have hd' := rate_from s d rn
  have l := height_run rn ri
  obtain ⟨_,_,bound,_⟩ := weighted_age40 (opening170 init) few many ne ai aj pair old side
  have hi := height_mono s (opp i) tn.le
  have hj := height_mono s (opp j) tn.le
  have hd := rate_from s d tn.le
  unfold surplusH at price bound
  unfold r at price hi' hj' hd' l
  rcases price with ⟨e,h|h⟩ <;> omega

#print axioms package62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {m : ℕ}

theorem guards766 (stop : Contained (play s m)) : 766 ≤ (rim (burn s m)).card := by
  obtain ⟨A,ok,nf,pos⟩ := small_boundary stop (le_refl _)
  obtain ⟨q,n,h,g,run,_⟩ := realize_normal ok 17
  have reached := low ⟨ok.1,fun j _ => (ok.2 j).1⟩ nf pos run
  exact (sharp_boundary62 (verified39 reached) reached (package62 reached) h).trans g

theorem date766 (stop : Contained (play s m)) : 766 ≤ m :=
  (guards766 stop).trans ((card_le_card (rim_walls stop)).trans (walls_card s m))

#print axioms guards766
#print axioms date766
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Light62.lean

```lean
import Bank62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {j t : ℕ}

theorem light62 (init : Align.Reached s 0) (bill : Package62 s)
    (prior : ∀ i < t, ¬splitAt s i) (sp : splitAt s t) (time : t ≤ 140)
    (lo : 122 ≤ j) (hi : j ≤ 588) :
    min ((j:ℤ)-51) 89 ≤ need s j := by
  have area := total_bound s j
  unfold need
  rcases persistent62 init (Align.verified39 init) bill (show 99 ≤ j by omega) hi with dense|paid
  · rcases le_total j t with short|long
    · have q := timing56 init prior sp short (by omega)
      unfold surplusH at q
      omega
    have q := timing56 init prior sp le_rfl (show 17 ≤ t by
      obtain ⟨a,b,c,p⟩ := orient sp
      have x := (prices52 init p prior).2.2.2.2.2.2.2.2.1
      omega)
    have g := high_three_window s t j long (fun k _ e => dense k e)
    unfold surplusH at q
    omega
  unfold excess39 at paid
  omega

theorem wide62 (init : Align.Reached s 0) (bill : Package62 s)
    (late : ∀ i < 141, ¬splitAt s i)
    (lo : 160 ≤ j) (hi : j ≤ 586) : 90 ≤ need s j := by
  classical
  have big : 2*(j:ℤ)+178 ≤ high s j := by
    by_cases ex : ∃ n, n < j ∧ (moves s n).card < 3
    · let n := Nat.find ex
      obtain ⟨nj,small⟩ : n < j ∧ (moves s n).card < 3 := Nat.find_spec ex
      have prior : ∀ k < n, 3 ≤ (moves s k).card :=
        fun k h => le_of_not_gt fun e => Nat.find_min ex h ⟨h.trans nj,e⟩
      have past : 141 < n := by
        by_contra! bad
        exact (not_le_of_gt small) (before_split s n (fun k h => late k (by omega)))
      have w := (bill _ prior small).2.1
      have z := persistent62 init (Align.verified39 init) bill (show 99 ≤ j by omega)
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
  have h := total_bound s j
  unfold need
  omega

#print axioms light62
#print axioms wide62
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Count62.lean

```lean
import Light62
import Tally56

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy} {a b t : ℕ}

theorem segment62 (ab : a ≤ b) (p : ℤ) (floor : ∀ i, a ≤ i → i < b → p ≤ need z i)
    (cmp : ∀ i ≤ 765, mass z i univ ≤ mass s i univ) (cap : b ≤ 765) :
    net50 s a + (b-a:ℕ)*p ≤ net50 s b := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ k l ih =>
    have y := ih (fun i h e => floor i h (by omega)) (by omega)
    have w := floor k l (by omega)
    have f := earn50 (cmp k (by omega))
    rw [show k+1-a=k-a+1 by omega,Nat.cast_succ,add_mul,one_mul]
    omega


theorem line62 (init : Reached z 0) (bill : Package62 z)
    (prior : ∀ k < t, ¬splitAt z k) (sp : splitAt z t) (time : t ≤ 140)
    (cmp : ∀ i ≤ 765, mass z i univ ≤ mass s i univ) :
    46173 ≤ net50 s 588 := by
  have e := curve50 (verified39 init) (opening170 init) (k:=52)
    (fun i h => cmp i (by omega)) (by decide)
  change (4870:ℤ) ≤ net50 s 122 at e
  have ramp (j : ℕ) (lo : 122 ≤ j) (hi : j ≤ 140) :
      2*net50 s 122 + ((j:ℤ)-122)*((j:ℤ)+19) ≤ 2*net50 s j := by
    induction j,lo using Nat.le_induction with
    | base => norm_num
    | succ j h ih =>
      have last := ih (by omega)
      have x := light62 init bill prior sp time h (by omega)
      have step := earn50 (cmp j (by omega))
      rw [Nat.cast_succ]
      have cost : (j:ℤ)-51 ≤ need z j := by omega
      linarith only [last,cost,step]
  have start := ramp 140 (by decide) le_rfl
  have pay := segment62 (show 140 ≤ 588 by decide) 89
    (fun i l h => by
      have := light62 init bill prior sp time (j:=i) (by omega) (by omega)
      omega) cmp (by decide)
  change net50 s 140 + 39872 ≤ net50 s 588 at pay
  omega

theorem wait62 (init : Reached z 0) (bill : Package62 z)
    (late : ∀ i < 141, ¬splitAt z i) (cmp : ∀ i ≤ 765, mass z i univ ≤ mass s i univ) :
    46173 ≤ net50 s 588 := by
  have e := curve50 (verified39 init) (opening170 init) (k:=67)
    (fun i h => cmp i (by omega)) (by decide)
  change (7225:ℤ) ≤ net50 s 152 at e
  have rate (i : ℕ) (lo : 152 ≤ i) (hi : i < 588) :
      min (i+18:ℤ) 176 + 1 ≤ 2*need z i := by
    have q := steady62 init (verified39 init) bill (n:=i) (by omega) (by omega)
    have x := total_bound z i
    unfold excess39 at q
    unfold need
    omega
  have x := segment62 (show 152 ≤ 160 by decide) 86
    (fun i l h => by have := rate i l (by omega);omega) cmp (by decide)
  have y := segment62 (show 160 ≤ 586 by decide) 90
    (fun i l h => wide62 init bill late l (by omega)) cmp (by decide)
  have w := segment62 (show 586 ≤ 588 by decide) 89
    (fun i l h => by have := rate i (by omega) h;omega) cmp (by decide)
  omega

theorem count62 (init : Reached z 0) (bill : Package62 z)
    (cmp : ∀ i ≤ 765, mass z i univ ≤ mass s i univ) : 46173 ≤ net50 s 588 := by
  classical
  by_cases ex : ∃ t, t < 141 ∧ splitAt z t
  · let t := Nat.find ex
    obtain ⟨l,sp⟩ : t < 141 ∧ splitAt z t := Nat.find_spec ex
    have prior : ∀ k < t, ¬splitAt z k := fun k h e =>
      Nat.find_min ex h ⟨h.trans l,e⟩
    exact line62 init bill prior sp (by omega) cmp
  exact wait62 init bill (fun i h a => ex ⟨i,h,a⟩) cmp

#print axioms line62
#print axioms wait62
#print axioms count62
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```

## Volume62.lean

```lean
import Count62
import Package62

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Load
variable {s z : Strategy}

theorem lateCurve62 (s : Strategy) (q : ℕ) (le : q ≤ 88) :
    46173 + (q:ℤ)*(178-q) ≤ net50 s (588+2*q) ∧
    46262 + (q:ℤ)*(177-q) ≤ net50 s (589+2*q) := by
  obtain ⟨z,init,h⟩ := transfer50 s 765 (by decide)
  have cmp (j : ℕ) (l : j ≤ 765) := (h j l).1
  have bill := package62 init
  have first := count62 init bill cmp
  have high0 := steady62 init (verified39 init) bill (n:=588) (by decide) le_rfl
  unfold excess39 at high0
  have level (j : ℕ) (lo : 588 ≤ j) (hi : j ≤ 765) :
      (j:ℤ) + 764 ≤ high z j := by
    induction j,lo using Nat.le_induction with
    | base => omega
    | succ j e ih =>
      have b := ih (by omega)
      have := (advance_quota (s:=z) (q:=1) (n:=j) (by omega) (by decide)).2
      omega
  have bound (i : ℕ) (cap : i ≤ 88) :
      46173 + (i:ℤ)*(178-i) ≤ net50 s (588+2*i) := by
    induction i with
    | zero => simpa using first
    | succ i ih =>
      let j := 588+2*i
      have v : 46173 + (i:ℤ)*(178-i) ≤ net50 s j := ih (by omega)
      have x := earn50 (cmp j (by unfold j;omega))
      have y := earn50 (cmp (j+1) (by unfold j;omega))
      have u := joint50 z j
      have g := level (j+1) (by unfold j;omega) (by unfold j;omega)
      have l : (j:ℤ) = 588+2*(i:ℤ) := by unfold j;omega
      rw [show 588+2*(i+1)=j+1+1 by unfold j;omega,Nat.cast_succ,
        show ((i:ℤ)+1)*(178-(i+1))=i*(178-(i:ℤ))+177-2*i by ring]
      unfold need at x y
      omega
  have e := bound q le
  refine ⟨e,?_⟩
  let j := 588+2*q
  have u := level j (by unfold j;omega) (by unfold j;omega)
  have c := total_bound z j
  have x := earn50 (cmp j (by unfold j;omega))
  have l : (j:ℤ) = 588+2*(q:ℤ) := by unfold j;omega
  rw [show 589+2*q=j+1 by unfold j;omega,
      show (q:ℤ)*(177-q)=q*(178-(q:ℤ))-q by ring]
  change 46173 + (q:ℤ)*(178-q) ≤ net50 s j at e
  unfold need at x
  omega

theorem sites52245 (s : Strategy) : 52245 + freed s 680 ≤ (burn s 680).card := by
  have e := (lateCurve62 s 46 (by decide)).1
  change (52245:ℤ) ≤ net50 s 680 at e
  unfold net50 at e
  omega

theorem sites54094 (s : Strategy) : 54094 + freed s 765 ≤ (burn s 765).card := by
  have e := (lateCurve62 s 88 (by decide)).2
  change (54094:ℤ) ≤ net50 s 765 at e
  unfold net50 at e
  omega

theorem horizon580 {m K : ℕ} (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ K) :
    Contained (play s (3*K-580)) ∧ burn s (3*K-580) = burn s m := by
  have := (guards766 stop).trans budget
  have a := sites54094 s
  exact Geom.horizon_volume (u:=765) stop budget (by omega) (by omega) (by omega)

#print axioms lateCurve62
#print axioms sites52245
#print axioms sites54094
#print axioms horizon580
end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```
