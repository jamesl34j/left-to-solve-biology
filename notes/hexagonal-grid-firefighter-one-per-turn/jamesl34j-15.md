# Arbitrarily many single coordinate advances in a single honeycomb play

Partial result by jamesl34j with Codex GPT-6 for [one firefighter on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The containment question remains open.

For every positive integer $N$, a legal strategy alternates three coordinate advances with a single advance for $2N$ consecutive turns, from turn $6N+1$ through $8N$.

For each integer $n \ge 2$ we construct a play whose total ordinary coordinate width rises by just one on turn $4n$. In a closely related play both pending directions must advance on that turn. The latter conclusion depends only on the burned set just before that turn, even when guards may be paid for ahead of time.

Use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81), with the fire starting at the origin. Each turn permits one protection before the spread. A redundant or illegal request has no effect. [Desk 21904](https://github.com/jamesl34j/left-to-solve-biology/blob/8bf71d22e5f1303c40c765324d3274874a3d8b27/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-13.md) gives an earlier example of a one-unit increase on turn eight. The construction below proves a whole family without relying on that example.

`BendFamily50.lean` imports only `SplitProof`. All declarations below are in
`Bio.hexagonal_grid_firefighter_one_per_turn.Bend`. In the conventions of
the game write $x=-X,\ y=-Y,\ z=Z$ and $A(x,y)=(-x,-y,0)$,
$B(x,y)=(-x,-y,1)$. An A-to-B step increases one of $x,y,z$ by one.
A B-to-A step decreases one by one. The sum of the ordinary widths, counting
occupied rows, is $W=3+\mathrm{mass}$.

## Schedule

Choose any integer $n\ge2$. For $i=0,\ldots,n-1$, request the guards
$B(i,1)$ and $A(-1,-i)$, in that order, on successive turns.
Then request $B(i,-n-i)$ for $i=0,\ldots,m-1$.

* With $m=n$, make no further effective requests. The strategy requests
  the burning origin, a no-op in the game model.
* With $m=n-1$, spend all $n+1$ remaining turns through date $4n$
  on $A(n+i,n-i)$ for $i=0,\ldots,n$.

## Exact evolution

For $0\le t\le4n$, put $u=\lceil t/2\rceil$ and $v=\lfloor t/2\rfloor$.
The six maxima in the directions $x,y,z,-x,-y,-z$ in the first play are

$$
(u,\max(0,u-n),\min(n,u),0,v,v).
$$

The second play adds one to the third entry from date $4n-1$ and subtracts
one from the sixth entry at date $4n$. Thus $W=2t+3$ throughout both
plays except for $W=2t+4$ at date $4n-1$ in the second play.
Theorems `trajectory` and `slow_step` establish an arbitrarily late step
where just one ordinary maximum increases. It comes immediately after a
step where three increase. A proof by a universal per-turn bound of two
would therefore fail, even after discarding any fixed initial period.

The key upper bound is `confined`. It combines $x\ge0$ with an extra
delay when $y>0$, and allows crossing $z=n$ only after the shortened
third arm ends. It follows by considering the three possible neighbours
on each sublattice. Explicit paths attain all the maxima.

## Cost of slowing the first play

At date $4n-1$, all $3n$ guards of the first play have been forced by
exposure to the fire. Its only remaining ordinary advances are

* $-y$ at $A(n+i,-2n)$ for $0\le i\le n$.
* $-z$ at $A(n+i,n-i)$ for $0\le i\le n$.

The two lists are disjoint and each has $n+1$ sites, by
`y_candidates`, `z_candidates`, `arms_dis` and `cost`.
At most $n$ additional guards can have been placed through date $4n$.
Either direction alone requires one more. Stopping both needs
$5n+2$ guards in total, exceeding the cumulative budget by $n+2$
(`halt_cost`).

Theorem `rigid_step` applies to **any strategy** with that same burned
set at date $4n-1$, even if its guard history differs. Permanent
protection implies that inclusion of burned sets on a common date forces
the same inclusion on all earlier dates (`trace_prefix`). Hence the
$3n$ exposed guards cannot be reassigned. Both advances must occur,
and no other one can occur.

These results concern the two explicit plays and the matching-shape
condition. They give neither a general lower bound of $2t+3$ for
$W$ nor a stationary step.

## Arbitrarily many single advances in one legal play

The extension `BendRuns50.lean` imports `BendFamily50`. In namespace
`Bend.Roll`, the theorem `runs` proves that for every positive integer
$N$, one strategy realizes the pattern

$$
     3,1,3,1,\ldots,3,1
$$

of ordinary width increments $N$ times in succession, from turn
$6N+1$ through turn $8N$. Thus there is no uniform bound on the
number of single advances in a play. There can be arbitrarily long
intervals in which every even turn has just one advance. The extra
growth on odd turns offsets this exactly. This construction does not
settle whether two single advances may be adjacent.

## How to play

Use $x=-X,\ y=-Y,\ z=Z$, with $A(x,y)=(-x,-y,0)$ and
$B(x,y)=(-x,-y,1)$. For a more general play choose $m<n\le2m$.
The displayed example uses $m=N,\ n=2N$.

1. For $0\le i<n$ alternate the requests $B(i,1)$, $A(-1,-i)$.
2. Request $B(i,-n-i)$ in increasing order for $0\le i<m$.
3. On the diagonal $x+y=n+m+1$ of A sites, start by requesting
   $x=n,\ldots,n+m+1$, in increasing order, through turn $2(n+m+1)$.
4. For $j=1,\ldots,n-m-1$ extend that diagonal by one site at either
   end. Request $x=n-j$ and then $x=n+m+1+j$. This takes the play to
   turn $4n$.

The first three lines imply the enclosure `confined`.
If $y>0$ then $2y+2n\le t+\varepsilon$. If $z>n$ then
$2z+2m\le t+\varepsilon$. In either case $2x+t\ge4n+\varepsilon$,
where $\varepsilon$ is the sublattice bit.
In particular $x\ge0$ throughout. On the fourth diagonal the middle
segment is protected in time by the bound on $-z$ from travel speed.
The right extensions are in time by the bound on $x$, and the left
extensions use the extra delay for positive $y$. Any first crossing
of $-z=n+m$ would require one of these protected sites. This gives
`lowZ`.

## Exact maxima

Put $u=\lceil t/2\rceil$, $v=\lfloor t/2\rfloor$.
For $0\le t\le4n$ the maxima of $x,y,z,-x,-y,-z$ are respectively

$$
  u,\quad \max(0,u-n),\quad \max(\min(n,u),u-m),\quad
  0,\quad v,\quad\min(n+m,v).
$$

The lower bounds are witnessed by explicit paths. For example, the path
attaining the positive $y$ maximum turns toward decreasing $x$
when it reaches the last diagonal. The path attaining positive $z$
resumes at fixed $x=m$ beyond the third line. Consequently the mass
is $2t$ through turn $2(n+m)$, and $2t+(t\bmod2)$ thereafter
through turn $4n$. During this final interval the positive maxima all
increase on odd turns and only the $-y$ maximum increases on even turns.

## Reproduction

Use Lean and Mathlib 4.33.1. Save [SplitProof.lean](https://github.com/jamesl34j/left-to-solve-biology/blob/e856f6a018489e6b5777426bc5d9f725b8754cc7/research/hexagonal-grid-firefighter-one-per-turn/round2/SplitProof.lean) and the two Lean blocks below in the same directory. Add that directory to LEAN_PATH and compile in this order.

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SplitProof.olean SplitProof.lean
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o BendFamily50.olean BendFamily50.lean

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o BendRuns50.olean BendRuns50.lean

All three commands should exit successfully. The nine axiom reports use only propext, Classical.choice and Quot.sound.

## BendFamily50.lean

```lean
import SplitProof

/-!
# A pair of exact plays on the honeycomb

Use x = -X, y = -Y and z = Z, so that x + y + z is the sublattice bit.
In this notation, the six ordinary maxima are taken in the directions
x, y, z, -x, -y, -z. The sum of the three occupied row counts is mass + 3.

For n ≥ 2, the play line n n keeps mass equal to 2t through turn 4n.
The play line n (n-1) has a single unit of excess at t = 4n-1 and
only one ordinary maximum increases on turn 4n. See trajectory and slow_step.

The fire shape of the first play at t = 4n-1 forces exactly two ordinary
maxima to increase next, regardless of any advance protection (rigid_step).
Neither construction attains a stationary combined width.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Bend
open Finset Front
variable {n i j k t : ℕ} {s : Strategy} {p q : V} {x y : ℤ}

variable {m : ℕ} {d : D} {r : Strategy} {a b : ℤ}

/-! ## Two plays and the protected sites -/

def A (x y : ℤ) : V := (-x,-y,0)
def B (x y : ℤ) : V := (-x,-y,1)

def fence1 (i : ℕ) := B i 1
def fence2 (i : ℕ) := A (-1) (-(i:ℤ))
def fence3 (n i : ℕ) := B i (-(n:ℤ)-i)
def fence4 (n i : ℕ) := A ((n:ℤ)+i) ((n:ℤ)-i)

def request (n m t : ℕ) : V :=
  if t < 2*n then
    if t%2=0 then fence1 (t/2) else fence2 (t/2)
  else if t < 2*n+m then fence3 n (t-2*n)
  else if m < n ∧ t < 4*n then fence4 n (t-(2*n+m))
  else origin

def line (n m : ℕ) : Strategy := fun t _ _ => request n m t

/-- Both plays share the first two arms. The short third arm frees a
    turn, which is spent with the remaining guards on a fourth arm. -/
def valid (n m : ℕ) : Prop := 2 ≤ n ∧ (m = n ∨ m+1 = n)

def bannedA (n m : ℕ) (x y : ℤ) : Prop :=
  (x = -1 ∧ -(n:ℤ) < y ∧ y ≤ 0) ∨
  (m < n ∧ n ≤ x ∧ x ≤ 2*n ∧ x+y = 2*n)
def bannedB (n m : ℕ) (x y : ℤ) : Prop :=
  (0 ≤ x ∧ x < n ∧ y = 1) ∨ (0 ≤ x ∧ x < m ∧ x+y = -(n:ℤ))

def banned (n m : ℕ) (p : V) :=
  if p.2.2 = 0 then bannedA n m (-p.1) (-p.2.1)
  else bannedB n m (-p.1) (-p.2.1)

@[simp] theorem banA (n m : ℕ) (x y : ℤ) : banned n m (A x y) ↔ bannedA n m x y := by
  simp [banned,A]
@[simp] theorem banB (n m : ℕ) (x y : ℤ) : banned n m (B x y) ↔ bannedB n m x y := by
  simp [banned,B]

theorem chosen (ok : valid n m) (t : ℕ) :
    request n m t = origin ∨ banned n m (request n m t) := by
  unfold valid at ok
  unfold request
  split_ifs
  · exact Or.inr ((banB _ _ _ _).mpr (Or.inl ⟨by omega,by omega,rfl⟩))
  · exact Or.inr ((banA _ _ _ _).mpr (Or.inl ⟨rfl,by omega,by omega⟩))
  · exact Or.inr ((banB _ _ _ _).mpr (Or.inr ⟨by omega,by omega,by omega⟩))
  · exact Or.inr ((banA _ _ _ _).mpr (Or.inr ⟨by omega,by omega,by omega,by omega⟩))
  exact Or.inl rfl

theorem wall_banned (ok : valid n m) (g : p ∈ walls (line n m) t) : banned n m p := by
  induction t with
  | zero => exact (notMem_empty _ g).elim
  | succ t ih =>
    rw [wall_step] at g
    split at g
    · exact ih g
    rename_i no
    change request n m t ∉ burn (line n m) t at no
    rcases mem_insert.mp g with rfl|h
    · exact (chosen ok t).resolve_left (fun e => no (e.symm ▸ origin_burn _ _))
    exact ih h

theorem toward (ok : valid n m) (seen : p ∈ burn (line n m) t)
    (adj : q ∈ nbrs p) (free : ¬banned n m q) : q ∈ burn (line n m) (t+1) :=
  (spread seen adj).resolve_right (fun h => free (wall_banned ok h))

theorem knocks (ok : valid n m) (h : banned n m p) :
    ∃ t d, request n m t = p ∧ (t:ℤ) < height d p := by
  unfold valid at ok
  rcases p with ⟨i,j,e⟩
  fin_cases e
  · simp [banned,bannedA] at h
    rcases h with ⟨a,b,c⟩|⟨a,b,c,d⟩
    · refine ⟨2*j.toNat+1,2,?_,?_⟩
      · rw [request,if_pos (by omega),if_neg (by omega)]
        simp [fence2,A]
        omega
      simp [height,sgn,value,Z,X,Y,bit]
      omega
    refine ⟨2*n+m+(-i-(n:ℤ)).toNat,5,?_,?_⟩
    · rw [request,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      simp [fence4,A]
      omega
    simp [height,sgn,value,Z,X,Y,bit]
    omega
  simp [banned,bannedB] at h
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · refine ⟨2*(-i).toNat,5,?_,?_⟩
    · rw [request,if_pos (by omega),if_pos (by omega)]
      simp [fence1,B]
      omega
    simp [height,sgn,value,Z,X,Y,bit]
    omega
  refine ⟨2*n+(-i).toNat,4,?_,?_⟩
  · rw [request,if_neg (by omega),if_pos (by omega)]
    simp [fence3,B]
    omega
  simp [height,sgn,value,Y,bit]
  omega

theorem placed {d : D} (e : request n m i = p) (fast : (i:ℤ) < height d p) :
    p ∈ walls (line n m) (i+1) := by
  have f : p ∉ burn (line n m) i := fun a =>
    (not_le_of_gt fast) ((peak_lb _ a).trans (height_rate _ _ _))
  have eq : line n m i (burn (line n m) i) (walls (line n m) i) = p := e
  rw [wall_step,eq,if_neg f]
  exact mem_insert_self ..

theorem free (ok : valid n m) (hit : p ∈ burn (line n m) t) : ¬ banned n m p := by
  intro h
  obtain ⟨i,d,e,fast⟩ := knocks ok h
  have rate : (i:ℤ) < t := fast.trans_le ((peak_lb _ hit).trans (height_rate _ _ _))
  exact disjoint_left.mp (burn_free _ _) hit (walls_mono _ (by omega) (placed e fast))

/-! ## A piecewise linear enclosure -/

def zone (n m t : ℕ) (p : V) :=
  0 ≤ -X p ∧
  (0 < -Y p → 4*(n:ℤ)+bit p ≤ 2*(-X p)+t ∧ 2*(-Y p)+2*n ≤ t+bit p) ∧
  ((n:ℤ) < Z p → m<n ∧ 4*(n:ℤ) ≤ (t:ℤ)+bit p ∧ Z p = n+1 ∧ (bit p = 1 → 1 ≤ -X p))

lemma moveAB (adj : q ∈ nbrs (A x y)) :
    q = B x y ∨ q = B (x+1) y ∨ q = B x (y+1) := by
  simp [nbrs,A,B] at adj ⊢
  rcases adj with rfl|rfl|rfl <;> simp <;> omega

lemma moveBA (adj : q ∈ nbrs (B x y)) :
    q = A x y ∨ q = A (x-1) y ∨ q = A x (y-1) := by
  simp [nbrs,A,B] at adj ⊢
  rcases adj with rfl|rfl|rfl <;> simp <;> omega

lemma types (v : V) : v = A (-X v) (-Y v) ∨ v = B (-X v) (-Y v) := by
  rcases v with ⟨i,j,e⟩
  fin_cases e <;> simp [A,B,X,Y]

lemma quick (d : D) (hit : p ∈ burn s t) : height d p ≤ t :=
  (peak_lb (height d) hit).trans (height_rate _ _ _)

set_option maxHeartbeats 800000 in
lemma zoneAB (ok : valid n m) (time : t < 4*n)
    (old : zone n m t (A x y)) (hit : A x y ∈ burn (line n m) t)
    (adj : q ∈ nbrs (A x y)) (safe : ¬banned n m q) :
    zone n m (t+1) q := by
  have a := quick 0 hit
  have b := quick 4 hit
  unfold valid at ok
  simp [zone,A,height,sgn,value,X,Y,Z,bit] at old a b
  rcases moveAB adj with rfl|rfl|rfl <;>
    simp [zone,bannedB,B,banned,X,Y,Z,bit] at safe ⊢ <;> omega

set_option maxHeartbeats 800000 in
lemma zoneBA (ok : valid n m) (time : t < 4*n)
    (old : zone n m t (B x y)) (adj : q ∈ nbrs (B x y)) (safe : ¬banned n m q) :
    zone n m (t+1) q := by
  unfold valid at ok
  simp [zone,B,X,Y,Z,bit] at old
  rcases moveBA adj with rfl|rfl|rfl <;>
    simp [zone,bannedA,A,banned,X,Y,Z,bit] at safe ⊢ <;> omega

theorem confined (ok : valid n m) (time : t ≤ 4*n) (hit : p ∈ burn (line n m) t) :
    zone n m t p := by
  induction t generalizing p with
  | zero =>
    rw [show p = origin from mem_singleton.mp hit]
    simp [zone,origin,X,Y,Z,bit]
  | succ t ih =>
    have safe := free ok hit
    rw [burn_step] at hit
    rcases mem_union.mp hit with old|fresh
    · have r := ih (by omega) old
      unfold zone at r ⊢
      omega
    obtain ⟨v,early,edge⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
    rcases types v with f|f <;> rw [f] at early edge
    · exact zoneAB ok time (ih (by omega) early) early edge safe
    exact zoneBA ok time (ih (by omega) early) edge safe

/-! ## Witness paths to the coordinate extremes -/

theorem edgeAB (north : x ≤ a ∧ y ≤ b ∧ a+b ≤ x+y+1) : B a b ∈ nbrs (A x y) := by
  simp [nbrs,A,B]
  omega

theorem toB (ok : valid n m) (old : A x y ∈ burn (line n m) t) (time : t+1 = k)
    (north : x ≤ a ∧ y ≤ b ∧ a+b ≤ x+y+1) (safe : ¬bannedB n m a b) :
    B a b ∈ burn (line n m) k := by
  subst k
  exact toward ok old (edgeAB north) (by rwa [banB])

theorem toA (ok : valid n m) (old : B x y ∈ burn (line n m) t) (time : t+1 = k)
    (south : a ≤ x ∧ b ≤ y ∧ x+y ≤ a+b+1) (safe : ¬bannedA n m a b) :
    A a b ∈ burn (line n m) k := by
  subst k
  exact toward ok old (reverse_nbr (edgeAB south)) (by rwa [banA])

/-- Burn a geodesic in the positive z direction. -/
theorem upA (ok : valid n m) (small : i ≤ n) :
    A 0 (-(i:ℤ)) ∈ burn (line n m) (2*i) := by
  induction i with
  | zero => exact mem_singleton.mpr (by simp [A])
  | succ i ih =>
    have z := ok.1
    have east : B 0 (-(i:ℤ)) ∈ burn (line n m) (2*i+1) :=
      toB ok (ih (by omega)) rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

theorem upB (ok : valid n m) (small : i < n) :
    B 0 (-(i:ℤ)) ∈ burn (line n m) (2*i+1) :=
  toB ok (upA ok small.le) rfl (by omega) (by unfold bannedB; omega)

/-- Switch from positive z to positive x, keeping negative y at maximum speed. -/
theorem fanA (ok : valid n m) (small : i ≤ n) (j : ℕ) :
    A j (-((i:ℤ)+j)) ∈ burn (line n m) (2*(i+j)) := by
  induction j with
  | zero => simpa using upA ok small
  | succ j ih =>
    have z := ok.1
    have east : B ((j:ℤ)+1) (-((i:ℤ)+j)) ∈ burn (line n m) (2*(i+j)+1) :=
      toB ok ih rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

theorem fanB (ok : valid n m) (small : i ≤ n) (j : ℕ) :
    B ((j:ℤ)+1) (-((i:ℤ)+j)) ∈ burn (line n m) (2*(i+j)+1) :=
  toB ok (fanA ok small j) rfl (by omega) (by unfold bannedB; omega)

/-- Burn a geodesic in the negative z direction. -/
theorem eastA (ok : valid n m) (small : i < 2*n ∨ m=n) :
    A i 0 ∈ burn (line n m) (2*i) := by
  induction i with
  | zero => exact mem_singleton.mpr (by simp [A])
  | succ i ih =>
    have z := ok.1
    have east : B ((i:ℤ)+1) 0 ∈ burn (line n m) (2*i+1) :=
      toB ok (ih (by omega)) rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

theorem eastB (ok : valid n m) (small : i < 2*n) :
    B ((i:ℤ)+1) 0 ∈ burn (line n m) (2*i+1) := by
  have z := ok.1
  exact toB ok (eastA ok (Or.inl small)) rfl (by omega) (by unfold bannedB; omega)

/-- Once past the end of the first line, gain y at each odd step. -/
theorem farA (ok : valid n m) (long : n ≤ i) (small : i+j < 2*n ∨ m=n) :
    A i j ∈ burn (line n m) (2*(i+j)) := by
  induction j with
  | zero => simpa using eastA ok small
  | succ j ih =>
    have z := ok.1
    have east : B i ((j:ℤ)+1) ∈ burn (line n m) (2*(i+j)+1) :=
      toB ok (ih (by omega)) rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

theorem farB (ok : valid n m) (long : n ≤ i) (small : i+j < 2*n) :
    B i ((j:ℤ)+1) ∈ burn (line n m) (2*(i+j)+1) := by
  have z := ok.1
  exact toB ok (farA ok long (Or.inl small)) rfl (by omega) (by unfold bannedB; omega)

/-- The omitted last guard of the third line burns exactly on turn 4n−1. -/
theorem breach (ok : valid n m) (short : m<n) :
    B m (-(n:ℤ)-m) ∈ burn (line n m) (4*n-1) := by
  unfold valid at ok
  exact toB ok (fanA ok (i:=n) le_rfl m) (by omega) (by omega) (by unfold bannedB; omega)

/-! ## Exact widths and steps of size one -/

def ceiling (t : ℕ) := ((t:ℤ)+1)/2
def floorH (t : ℕ) := (t:ℤ)/2
def topY (n t : ℕ) := max (0:ℤ) (ceiling t-n)
def topZ (n m t : ℕ) : ℤ :=
  if m<n ∧ 4*n ≤ t+1 then (n:ℤ)+1 else min n (ceiling t)
def negZ (n m t : ℕ) : ℤ :=
  if m<n ∧ 4*n ≤ t then 2*(n:ℤ)-1 else floorH t

/-- At the short arm's last date, the fourth line catches every
    possible point on the new negative-z level. -/
theorem negZ_cap (ok : valid n m) (time : t ≤ 4*n) (hit : p ∈ burn (line n m) t) :
    -Z p ≤ negZ n m t := by
  have vz := confined ok time hit
  have z := quick 5 hit
  have xh := quick 0 hit
  simp [height,sgn,value] at z xh
  unfold zone at vz
  unfold negZ floorH
  split
  · by_contra! fail
    have bad := free ok hit
    rcases types p with eq|eq <;> rw [eq] at bad z xh vz fail <;>
      simp [A,B,X,Y,Z,bit,banned,bannedA,bannedB] at bad z xh vz fail <;> omega
  have positive : 0 ≤ bit p := by unfold bit; omega
  omega

theorem bounds (ok : valid n m) (time : t ≤ 4*n) (hit : p ∈ burn (line n m) t) :
    -X p ≤ ceiling t ∧ -Y p ≤ topY n t ∧ Z p ≤ topZ n m t ∧
    X p ≤ 0 ∧ Y p ≤ floorH t ∧ -Z p ≤ negZ n m t := by
  have vz := confined ok time hit
  have xh := quick 0 hit
  have zh := quick 2 hit
  have yh := quick 4 hit
  have z := negZ_cap ok time hit
  have color : 0 ≤ bit p ∧ bit p ≤ 1 := by unfold bit; omega
  simp [height,sgn,value] at xh zh yh
  unfold zone at vz
  unfold topY topZ floorH ceiling
  split <;> omega

lemma reach (d : D) (hit : p ∈ burn s i) (it : i ≤ t) : value d p ≤ M s t d :=
  peak_lb _ (burn_mono _ it hit)

theorem leadX (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 0 = ceiling t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).1)
  unfold ceiling
  by_cases zero : t=0
  · subst t
    exact nonneg _ _ _
  let j := (t-1)/2
  have a := reach 0 (fanB ok (Nat.zero_le n) j) (show 2*(0+j)+1 ≤ t by unfold j; omega)
  simp [value,B,X] at a
  unfold j at a
  omega

theorem leadY (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 1 = topY n t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).2.1)
  have z := nonneg (line n m) t 1
  unfold topY ceiling
  by_cases small : t ≤ 2*n
  · omega
  let j := (t-1)/2-n
  have a := reach 1 (farB ok (i:=n) le_rfl (j:=j) (by unfold j; omega))
    (show 2*(n+j)+1 ≤ t by unfold j; omega)
  simp [value,Y,B] at a
  unfold j at a
  omega

theorem leadZ (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 2 = topZ n m t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).2.2.1)
  have pos := ok.1
  unfold topZ ceiling
  split
  · rename_i e
    have a := reach 2 (breach ok e.1) (show 4*n-1 ≤ t by omega)
    simp [value,B,Z,X,Y,bit] at a
    omega
  have z := nonneg (line n m) t 2
  by_cases zero : t=0
  · omega
  let j := min ((t-1)/2) (n-1)
  have a := reach 2 (upB ok (i:=j) (by unfold j; omega))
    (show 2*j+1 ≤ t by unfold j; omega)
  simp [value,B,Z,X,Y,bit] at a
  unfold j at a
  omega

theorem baseX (ok : valid n m) (time : t ≤ 4*n) : M (line n m) t 3 = 0 := by
  exact le_antisymm (peak_le fun _ h => (bounds ok time h).2.2.2.1) (nonneg _ _ _)

theorem baseY (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 4 = floorH t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).2.2.2.2.1)
  have a := reach 4 (fanA ok (Nat.zero_le n) (t/2)) (show 2*(0+t/2) ≤ t by omega)
  simp [value,Y,A] at a
  unfold floorH
  omega

theorem baseZ (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 5 = negZ n m t := by
  apply le_antisymm
  · exact peak_le (fun _ h => negZ_cap ok time h)
  have lo := ok.1
  have j : negZ n m t < 2*(n:ℤ) ∨ m=n := by
    unfold valid at ok
    unfold negZ floorH
    split <;> omega
  have a := reach 5 (eastA ok (i:=(negZ n m t).toNat) (by omega))
    (show 2*(negZ n m t).toNat ≤ t by unfold negZ floorH; split <;> omega)
  simp [value,A,Z,X,Y,bit] at a
  omega

/-- Exact ordinary mass throughout both plays. Add three for the sum
    of the numbers of occupied rows. -/
theorem trajectory (ok : valid n m) (time : t ≤ 4*n) :
    mass (line n m) t univ =
      2*(t:ℤ) + if m<n ∧ t+1=4*n then 1 else 0 := by
  unfold mass
  rw [six,leadX ok time,leadY ok time,leadZ ok time,baseX ok time,baseY ok time,baseZ ok time]
  unfold negZ topZ topY floorH ceiling
  split_ifs <;> omega

theorem slow_step (hn : 2 ≤ n) :
    (plus (line n (n-1)) (4*n-1) univ).card = 1 := by
  have ok : valid n (n-1) := ⟨hn,Or.inr (by omega)⟩
  have step := plus_mass (line n (n-1)) (4*n-1) univ
  rw [trajectory ok (show 4*n-1+1 ≤ 4*n by omega),trajectory ok (by omega)] at step
  split_ifs at step <;> omega

/-! ## Mandatory guards and candidate sets -/

def block (n : ℕ) : Finset V :=
  ((range n).image fence1 ∪ (range n).image fence2) ∪ (range n).image (fence3 n)

lemma valid_full (hn : 2 ≤ n) : valid n n := ⟨hn,Or.inl rfl⟩

lemma in_block (p : V) (n : ℕ) :
    p ∈ block n ↔ ∃ i < n, p = fence1 i ∨ p = fence2 i ∨ p = fence3 n i := by
  simp only [block,mem_union,mem_image,mem_range]
  constructor
  · rintro ((⟨i,h,rfl⟩|⟨i,h,rfl⟩)|⟨i,h,rfl⟩)
    · exact ⟨i,h,Or.inl rfl⟩
    · exact ⟨i,h,Or.inr (Or.inl rfl)⟩
    exact ⟨i,h,Or.inr (Or.inr rfl)⟩
  rintro ⟨i,h,rfl|rfl|rfl⟩
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  · exact Or.inl (Or.inr ⟨i,h,rfl⟩)
  exact Or.inr ⟨i,h,rfl⟩

lemma block_count (n : ℕ) : (block n).card = 3*n := by
  have dis : Disjoint ((range n).image fence1 ∪ (range n).image fence2)
      ((range n).image (fence3 n)) := by
    apply disjoint_left.mpr
    intro p m h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp m with f|f <;> obtain ⟨j,_,e⟩ := mem_image.mp f <;>
      simp [fence1,fence2,fence3,A,B] at e
    omega
  have dis' : Disjoint ((range n).image fence1) ((range n).image fence2) := by
    apply disjoint_left.mpr
    intro p m h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp m
    simp [fence1,fence2,A,B] at e
  have i1 : Function.Injective fence1 := by intro i j e; simp [fence1,B] at e; omega
  have i2 : Function.Injective fence2 := by intro i j e; simp [fence2,A] at e; omega
  have i3 : Function.Injective (fence3 n) := by intro i j e; simp [fence3,B] at e; omega
  rw [block,card_union_of_disjoint dis,card_union_of_disjoint dis',
    card_image_of_injective _ i1,card_image_of_injective _ i2,
    card_image_of_injective _ i3,card_range]
  omega

lemma wall_full (hn : 2 ≤ n) (late : 3*n ≤ t) : walls (line n n) t = block n := by
  ext p
  constructor
  · intro m
    have b := wall_banned (valid_full hn) m
    rw [in_block]
    rcases p with ⟨i,j,e⟩
    fin_cases e
    · simp [banned,bannedA] at b
      refine ⟨j.toNat,by omega,Or.inr (Or.inl ?_)⟩
      simp [fence2,A]
      omega
    simp [banned,bannedB] at b
    refine ⟨(-i).toNat,by omega,?_⟩
    rcases b with h|h
    · left
      simp [fence1,B]
      omega
    right; right
    simp [fence3,B]
    omega
  intro f
  obtain ⟨i,hi,rfl|rfl|rfl⟩ := (in_block _ _).mp f
  · have e : request n n (2*i) = fence1 i := by
      rw [request,if_pos (by omega),if_pos (by omega),show 2*i/2=i by omega]
    apply walls_mono _ (show 2*i+1 ≤ t by omega)
    exact placed (d:=5) e (by simp [height,sgn,value,fence1,B,Z,X,Y,bit])
  · have e : request n n (2*i+1) = fence2 i := by
      rw [request,if_pos (by omega),if_neg (by omega),show (2*i+1)/2=i by omega]
    apply walls_mono _ (show 2*i+1+1 ≤ t by omega)
    exact placed (d:=2) e (by simp [height,sgn,value,fence2,A,Z,X,Y,bit]; omega)
  have e : request n n (2*n+i) = fence3 n i := by
    rw [request,if_neg (by omega),if_pos (by omega),show (2*n+i)-2*n=i by omega]
  apply walls_mono _ (show 2*n+i+1 ≤ t by omega)
  exact placed (d:=4) e (by simp [height,sgn,value,fence3,B,Y,bit]; omega)

lemma all_exposed (hn : 2 ≤ n) (late : 4*n-2 ≤ t) :
    seen (line n n) t = block n := by
  rw [seen,wall_full hn (by omega)]
  apply inter_eq_right.mpr
  intro p m
  have ok := valid_full hn
  obtain ⟨i,hi,rfl|rfl|rfl⟩ := (in_block _ _).mp m
  · exact mem_biUnion.mpr ⟨_,burn_mono _ (show 2*i ≤ t by omega)
      (eastA ok (Or.inr rfl)),edgeAB (by omega)⟩
  · exact mem_biUnion.mpr ⟨_,burn_mono _ (show 2*i+1 ≤ t by omega)
      (upB ok hi),reverse_nbr (edgeAB (by omega))⟩
  exact mem_biUnion.mpr ⟨_,burn_mono _ (show 2*(n+i) ≤ t by omega)
    (fanA ok le_rfl i),edgeAB (by omega)⟩

/-- Available candidates that enlarge a given ordinary coordinate,
    measured before the next protection request. -/
def candidates (s : Strategy) (t : ℕ) (d : D) :=
  (((burn s t).biUnion nbrs \ (burn s t ∪ walls s t))).filter (gained (burn s t) d)

lemma open_turn (hn : 2 ≤ n) (d : D) :
    candidates (line n n) (4*n-1) d =
      (burn (line n n) (4*n)).filter (gained (burn (line n n) (4*n-1)) d) := by
  have one : burn (line n n) (4*n) =
      burn (line n n) (4*n-1) ∪ ((burn (line n n) (4*n-1)).biUnion nbrs \ block n) := by
    have a := burn_step (line n n) (4*n-1)
    rw [show 4*n-1+1 = 4*n by omega,wall_full hn (by omega)] at a
    exact a
  rw [one,candidates,wall_full hn (by omega)]
  ext p
  simp only [mem_filter,mem_union,mem_sdiff]
  constructor
  · rintro ⟨⟨m,f⟩,g⟩
    exact ⟨Or.inr ⟨m,fun h => f (Or.inr h)⟩,g⟩
  rintro ⟨h,g⟩
  have miss : p ∉ burn (line n n) (4*n-1) := fun m => (lt_irrefl _) (g _ m)
  obtain ⟨e,l⟩ := h.resolve_left miss
  exact ⟨⟨e,fun b => b.elim miss l⟩,g⟩

/-! ## The two disjoint advancing classes -/

def downY (n i : ℕ) := A ((n:ℤ)+i) (-2*(n:ℤ))

theorem advance_iff (hn : 2 ≤ n) :
    p ∈ candidates (line n n) (4*n-1) d ↔
      p ∈ burn (line n n) (4*n) ∧ M (line n n) (4*n-1) d < value d p := by
  rw [open_turn hn d,mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := peak_witness (value d) (line n n) (4*n-1)
    change peak (value d) (line n n) (4*n-1) < _
    rw [← e]
    exact h x hx
  exact fun h x hx => lt_of_le_of_lt (peak_lb _ hx) h

theorem y_candidates (hn : 2 ≤ n) :
    candidates (line n n) (4*n-1) 4 = (range (n+1)).image (downY n) := by
  ext v
  have ok := valid_full hn
  rw [advance_iff hn,baseY ok (by omega)]
  constructor
  · rintro ⟨a,h⟩
    have y := quick 4 a
    have x := quick 0 a
    have z := (bounds ok le_rfl a).2.2.1
    rcases v with ⟨i,j,b⟩
    simp [height,value,sgn,topZ,ceiling,floorH,bit,Z,X,Y] at h x y z
    refine mem_image.mpr ⟨(-i-(n:ℤ)).toNat,mem_range.mpr (by omega),?_⟩
    simp [downY,A]
    omega
  intro g
  obtain ⟨i,f,rfl⟩ := mem_image.mp g
  have k := mem_range.mp f
  have v := fanA ok (i:=n-i) (by omega) (n+i)
  rw [show 2*(n-i+(n+i))=4*n by omega] at v
  constructor
  · unfold downY
    convert v using 1
    simp [A]
    omega
  simp [value,Y,downY,A,floorH]
  omega

theorem z_candidates (hn : 2 ≤ n) :
    candidates (line n n) (4*n-1) 5 = (range (n+1)).image (fence4 n) := by
  ext v
  have ok := valid_full hn
  rw [advance_iff hn,baseZ ok (by omega)]
  constructor
  · rintro ⟨a,h⟩
    have z := quick 5 a
    have x := quick 0 a
    have y := (bounds ok le_rfl a).2.1
    rcases v with ⟨i,j,b⟩
    simp [height,value,sgn,topY,negZ,ceiling,floorH,bit,Z,X,Y] at h x y z
    refine mem_image.mpr ⟨(-i-(n:ℤ)).toNat,mem_range.mpr (by omega),?_⟩
    simp [fence4,A]
    omega
  intro g
  obtain ⟨i,f,rfl⟩ := mem_image.mp g
  have k := mem_range.mp f
  have v := farA ok (i:=n+i) (by omega) (j:=n-i) (Or.inr rfl)
  rw [show 2*(n+i+(n-i))=4*n by omega] at v
  constructor
  · unfold fence4
    convert v using 1
    simp [A]
    omega
  simp [value,Z,X,Y,fence4,A,bit,negZ,floorH]
  omega

theorem other_empty (hn : 2 ≤ n) (a : d ≠ 4) (b : d ≠ 5) :
    candidates (line n n) (4*n-1) d = ∅ := by
  have ok := valid_full hn
  have e := show M (line n n) (4*n) d ≤ M (line n n) (4*n-1) d by
    fin_cases d
    · change M (line n n) (4*n) 0 ≤ M (line n n) (4*n-1) 0
      rw [leadX ok le_rfl,leadX ok (by omega)]
      unfold ceiling
      omega
    · change M (line n n) (4*n) 1 ≤ M (line n n) (4*n-1) 1
      rw [leadY ok le_rfl,leadY ok (by omega)]
      unfold topY ceiling
      omega
    · change M (line n n) (4*n) 2 ≤ M (line n n) (4*n-1) 2
      rw [leadZ ok le_rfl,leadZ ok (by omega)]
      unfold topZ ceiling
      split_ifs <;> omega
    · change M (line n n) (4*n) 3 ≤ M (line n n) (4*n-1) 3
      rw [baseX ok le_rfl,baseX ok (by omega)]
    · exact (a rfl).elim
    · exact (b rfl).elim
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  obtain ⟨m,i⟩ := (advance_iff hn).mp h
  exact (not_le_of_gt i) ((peak_lb _ m).trans e)

theorem cost (hn : 2 ≤ n) (d : D) :
    (candidates (line n n) (4*n-1) d).card = if d=4 ∨ d=5 then n+1 else 0 := by
  split
  · rename_i h
    rcases h with rfl|rfl
    · have inj : Function.Injective (downY n) := by intro a b h; simp [downY,A] at h; omega
      rw [y_candidates hn,card_image_of_injective _ inj,card_range]
    have inj : Function.Injective (fence4 n) := by intro a b h; simp [fence4,A] at h; omega
    rw [z_candidates hn,card_image_of_injective _ inj,card_range]
  rename_i h
  rw [other_empty hn (not_or.mp h).1 (not_or.mp h).2,card_empty]

/-! ## Rigidity under arbitrary advance placements -/

/-- Reaching a superset by the same date forces the analogous inclusion
    at every earlier date. This uses permanent protection. -/
theorem trace_prefix (e : burn r t ⊆ burn s t) (h : i ≤ t) : burn r i ⊆ burn s i := by
  induction i with
  | zero => exact fun _ h => h
  | succ i ih =>
    intro v m
    have late := e (burn_mono r h m)
    rw [burn_step] at m
    rcases mem_union.mp m with a|a
    · exact burn_mono s (Nat.le_succ i) (ih (by omega) a)
    obtain ⟨p,b,f⟩ := mem_biUnion.mp (mem_sdiff.mp a).1
    exact (spread (ih (by omega) b) f).resolve_right fun w =>
      disjoint_left.mp (burn_free s t) late (walls_mono s h w)

theorem forced_walls (hn : 2 ≤ n) (same : burn s (4*n-1) = burn (line n n) (4*n-1)) :
    block n ⊆ walls s (4*n-1) := by
  intro p m
  have early := trace_prefix same.symm.subset (show 4*n-2 ≤ 4*n-1 by omega)
  have miss : p ∉ burn s (4*n-1) := by
    rw [same]
    apply disjoint_right.mp (burn_free (line n n) (4*n-1))
    rw [wall_full hn (by omega)]
    exact m
  have exposed := all_exposed hn (show 4*n-2 ≤ 4*n-2 by omega)
  rw [← exposed] at m
  obtain ⟨v,a,b⟩ := mem_biUnion.mp (mem_inter.mp m).1
  have st := spread (early a) b
  rw [show 4*n-2+1=4*n-1 by omega] at st
  exact st.resolve_left miss

lemma block_dis (hn : 2 ≤ n) (d : D) :
    Disjoint (block n) (candidates (line n n) (4*n-1) d) := by
  apply disjoint_left.mpr
  intro p a b
  rw [← wall_full hn (show 3*n ≤ 4*n-1 by omega)] at a
  exact (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_union_right _ a)

lemma arms_dis (hn : 2 ≤ n) :
    Disjoint (candidates (line n n) (4*n-1) 4) (candidates (line n n) (4*n-1) 5) := by
  rw [y_candidates hn,z_candidates hn]
  apply disjoint_left.mpr
  intro p a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,h,e⟩ := mem_image.mp b
  have l := mem_range.mp h
  simp [fence4,downY,A] at e
  omega

/-- The number of protections required to stop both remaining ordinary
    directions from this old fire is 5n+2, against an available 4n. -/
theorem halt_cost (hn : 2 ≤ n) :
    (block n ∪ (candidates (line n n) (4*n-1) 4 ∪
      candidates (line n n) (4*n-1) 5)).card = 5*n+2 := by
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨block_dis hn 4,block_dis hn 5⟩),
      card_union_of_disjoint (arms_dis hn),block_count,cost hn,cost hn,
      if_pos (Or.inl rfl),if_pos (Or.inr rfl)]
  omega

lemma hard_step (hn : 2 ≤ n) (same : burn s (4*n-1) = burn (line n n) (4*n-1))
    (h : d=4 ∨ d=5) : d ∈ plus s (4*n-1) univ := by
  by_contra miss
  have need : block n ∪ candidates (line n n) (4*n-1) d ⊆ walls s (4*n-1+1) := by
    intro p a
    rcases mem_union.mp a with a|a
    · exact walls_mono s (Nat.le_succ _) (forced_walls hn same a)
    obtain ⟨m,g⟩ := mem_filter.mp a
    obtain ⟨v,b,c⟩ := mem_biUnion.mp (mem_sdiff.mp m).1
    rw [← same] at b g
    apply (spread b c).resolve_left
    intro f
    exact miss (mem_filter.mpr ⟨mem_univ _,p,mem_filter.mpr ⟨f,g⟩⟩)
  have k := (card_le_card need).trans (walls_card _ _)
  rw [card_union_of_disjoint (block_dis hn d),block_count,cost hn,if_pos h] at k
  omega

lemma forced_only (hn : 2 ≤ n) (same : burn s (4*n-1) = burn (line n n) (4*n-1))
    (h : d ∈ plus s (4*n-1) univ) : d=4 ∨ d=5 := by
  by_contra miss
  obtain ⟨_,p,hp⟩ := mem_filter.mp h
  obtain ⟨m,g⟩ := mem_filter.mp hp
  have f : p ∉ burn s (4*n-1) := fun l => lt_irrefl _ (g _ l)
  rw [burn_step] at m
  obtain ⟨a,w⟩ := mem_sdiff.mp ((mem_union.mp m).resolve_left f)
  have e : p ∈ candidates (line n n) (4*n-1) d := by
    rw [candidates,wall_full hn (by omega),← same]
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,?_⟩,g⟩
    intro h
    exact w (walls_mono s (Nat.le_succ _) (forced_walls hn same ((mem_union.mp h).resolve_left f)))
  rw [other_empty hn (not_or.mp miss).1 (not_or.mp miss).2] at e
  exact notMem_empty p e

/-- Even arbitrary advance placements cannot slow the next step from this
    fire shape. The only condition on the strategy is the final burn set. -/
theorem rigid_step (hn : 2 ≤ n) (same : burn s (4*n-1) = burn (line n n) (4*n-1)) :
    plus s (4*n-1) univ = {4,5} := by
  ext d
  rw [mem_insert,mem_singleton]
  exact ⟨forced_only hn same,hard_step hn same⟩

#print axioms trajectory
#print axioms slow_step
#print axioms all_exposed
#print axioms cost
#print axioms halt_cost
#print axioms rigid_step

end Bio.hexagonal_grid_firefighter_one_per_turn.Bend

```

## BendRuns50.lean

```lean
import BendFamily50


/-!
# Repeated one-unit steps in the combined ordinary width

For every N > 0 this file constructs a play with N consecutive
pairs of turns whose ordinary width increments are 3 and 1.
Coordinates and directions follow BendFamily50. See runs for the
existence statement and trajectory for the complete width profile.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Bend.Roll
open Finset Front
variable {n i j k t : ℕ} {s : Strategy} {p q : V} {x y : ℤ}

variable {m : ℕ} {a b : ℤ}

/-! ## The four lines and necessary protection -/

def valid (n m : ℕ) : Prop := m < n ∧ n ≤ 2*m

/-- A final diagonal at x+y=n+m+1. The initial segment is placed
    in consecutive turns, followed by extensions at alternate ends. -/
def lastWall (n m i : ℕ) := A i ((n:ℤ)+m+1-i)

def request (n m t : ℕ) : V :=
  if t < 2*n then
    if t%2=0 then fence1 (t/2) else fence2 (t/2)
  else if t < 2*n+m then fence3 n (t-2*n)
  else if t < 2*(n+m+1) then lastWall n m (n+(t-(2*n+m)))
  else if t < 4*n then
    if t%2=0 then lastWall n m (2*n+m-t/2) else lastWall n m (t/2+1)
  else origin

def line (n m : ℕ) : Strategy := fun t _ _ => request n m t

def bannedA (n m : ℕ) (x y : ℤ) : Prop :=
  (x = -1 ∧ -(n:ℤ) < y ∧ y ≤ 0) ∨
  (m < x ∧ x ≤ 2*n ∧ x+y = (n:ℤ)+m+1)

def banned (n m : ℕ) (p : V) :=
  if p.2.2 = 0 then bannedA n m (-p.1) (-p.2.1)
  else bannedB n m (-p.1) (-p.2.1)

@[simp] theorem banA (n m : ℕ) (x y : ℤ) : banned n m (A x y) ↔ bannedA n m x y := by
  simp [banned,A]
@[simp] theorem banB (n m : ℕ) (x y : ℤ) : banned n m (B x y) ↔ bannedB n m x y := by
  simp [banned,B]

theorem chosen (ok : valid n m) (t : ℕ) :
    request n m t = origin ∨ banned n m (request n m t) := by
  unfold valid at ok
  unfold request
  split_ifs
  · exact Or.inr ((banB _ _ _ _).mpr (Or.inl ⟨by omega,by omega,rfl⟩))
  · exact Or.inr ((banA _ _ _ _).mpr (Or.inl ⟨rfl,by omega,by omega⟩))
  · exact Or.inr ((banB _ _ _ _).mpr (Or.inr ⟨by omega,by omega,by omega⟩))
  · exact Or.inr ((banA _ _ _ _).mpr (Or.inr ⟨by omega,by omega,by omega⟩))
  · exact Or.inr ((banA _ _ _ _).mpr (Or.inr ⟨by omega,by omega,by omega⟩))
  · exact Or.inr ((banA _ _ _ _).mpr (Or.inr ⟨by omega,by omega,by omega⟩))
  exact Or.inl rfl

theorem wall_banned (ok : valid n m) (g : p ∈ walls (line n m) t) : banned n m p := by
  induction t with
  | zero => exact (notMem_empty _ g).elim
  | succ t ih =>
    rw [wall_step] at g
    split at g
    · exact ih g
    rename_i no
    change request n m t ∉ burn (line n m) t at no
    rcases mem_insert.mp g with rfl|h
    · exact (chosen ok t).resolve_left (fun e => no (e.symm ▸ origin_burn _ _))
    exact ih h

theorem toward (ok : valid n m) (seen : p ∈ burn (line n m) t)
    (adj : q ∈ nbrs p) (free : ¬banned n m q) : q ∈ burn (line n m) (t+1) :=
  (spread seen adj).resolve_right (fun h => free (wall_banned ok h))

/-- A requested point which eventually burns must already have burnt
    before the request. -/
lemma back (e : request n m i = p) (hit : p ∈ burn (line n m) t) :
    p ∈ burn (line n m) i := by
  by_cases late : t ≤ i
  · exact burn_mono _ late hit
  by_contra miss
  have h : p ∈ walls (line n m) (i+1) := by
    change line n m i (burn (line n m) i) (walls (line n m) i) = p at e
    rw [wall_step,e,if_neg miss]
    exact mem_insert_self ..
  exact disjoint_left.mp (burn_free _ _) hit (walls_mono _ (by omega) h)

def firstWalls (n m : ℕ) (p : V) :=
  if p.2.2 = 0 then -p.1 = -1 ∧ -(n:ℤ) < -p.2.1 ∧ -p.2.1 ≤ 0
  else bannedB n m (-p.1) (-p.2.1)

theorem knocks (ok : valid n m) (h : firstWalls n m p) :
    ∃ t d, request n m t = p ∧ (t:ℤ) < height d p := by
  unfold valid at ok
  rcases p with ⟨i,j,e⟩
  fin_cases e
  · simp [firstWalls] at h
    rcases h with ⟨a,b,c⟩
    · refine ⟨2*j.toNat+1,2,?_,?_⟩
      · rw [request,if_pos (by omega),if_neg (by omega)]
        simp [fence2,A]
        omega
      simp [height,sgn,value,Z,X,Y,bit]
      omega
  simp [firstWalls,bannedB] at h
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · refine ⟨2*(-i).toNat,5,?_,?_⟩
    · rw [request,if_pos (by omega),if_pos (by omega)]
      simp [fence1,B]
      omega
    simp [height,sgn,value,Z,X,Y,bit]
    omega
  refine ⟨2*n+(-i).toNat,4,?_,?_⟩
  · rw [request,if_neg (by omega),if_pos (by omega)]
    simp [fence3,B]
    omega
  simp [height,sgn,value,Y,bit]
  omega

theorem free (ok : valid n m) (hit : p ∈ burn (line n m) t) : ¬firstWalls n m p := by
  intro h
  obtain ⟨i,d,e,fast⟩ := knocks ok h
  exact (not_le_of_gt fast) (quick d (back e hit))

/-! ## The upper enclosure -/

def zone (n m t : ℕ) (p : V) :=
  0 ≤ -X p ∧
  (0 < -Y p → 4*(n:ℤ)+bit p ≤ 2*(-X p)+t ∧ 2*(-Y p)+2*n ≤ t+bit p) ∧
  ((n:ℤ) < Z p → 4*(n:ℤ)+bit p ≤ 2*(-X p)+t ∧ 2*Z p+2*m ≤ t+bit p)
set_option maxHeartbeats 800000 in
lemma zoneAB (ok : valid n m) (time : t < 4*n)
    (old : zone n m t (A x y)) (hit : A x y ∈ burn (line n m) t)
    (adj : q ∈ nbrs (A x y)) (safe : ¬firstWalls n m q) :
    zone n m (t+1) q := by
  have a := quick 0 hit
  have b := quick 4 hit
  unfold valid at ok
  simp [zone,A,height,sgn,value,X,Y,Z,bit] at old a b
  rcases moveAB adj with rfl|rfl|rfl <;>
    simp [zone,bannedB,B,firstWalls,X,Y,Z,bit] at safe ⊢ <;> omega

set_option maxHeartbeats 800000 in
lemma zoneBA (ok : valid n m) (time : t < 4*n)
    (old : zone n m t (B x y)) (adj : q ∈ nbrs (B x y)) (safe : ¬firstWalls n m q) :
    zone n m (t+1) q := by
  unfold valid at ok
  simp [zone,B,X,Y,Z,bit] at old
  rcases moveBA adj with rfl|rfl|rfl <;>
    simp [zone,A,firstWalls,X,Y,Z,bit] at safe ⊢ <;> omega

theorem confined (ok : valid n m) (time : t ≤ 4*n) (hit : p ∈ burn (line n m) t) :
    zone n m t p := by
  induction t generalizing p with
  | zero =>
    rw [show p = origin from mem_singleton.mp hit]
    simp [zone,origin,X,Y,Z,bit]
  | succ t ih =>
    have safe := free ok hit
    rw [burn_step] at hit
    rcases mem_union.mp hit with old|fresh
    · have r := ih (by omega) old
      unfold zone at r ⊢
      omega
    obtain ⟨v,early,edge⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
    rcases types v with f|f <;> rw [f] at early edge
    · exact zoneAB ok time (ih (by omega) early) early edge safe
    exact zoneBA ok time (ih (by omega) early) edge safe


/-! ## Witness paths along the two turns -/

theorem toB (ok : valid n m) (old : A x y ∈ burn (line n m) t) (time : t+1 = k)
    (north : x ≤ a ∧ y ≤ b ∧ a+b ≤ x+y+1) (safe : ¬bannedB n m a b) :
    B a b ∈ burn (line n m) k := by
  subst k
  exact toward ok old (edgeAB north) (by rwa [banB])

theorem toA (ok : valid n m) (old : B x y ∈ burn (line n m) t) (time : t+1 = k)
    (south : a ≤ x ∧ b ≤ y ∧ x+y ≤ a+b+1) (safe : ¬bannedA n m a b) :
    A a b ∈ burn (line n m) k := by
  subst k
  exact toward ok old (reverse_nbr (edgeAB south)) (by rwa [banA])

/-- Burn a geodesic in the positive z direction. -/
theorem upA (ok : valid n m) (small : i ≤ n) :
    A 0 (-(i:ℤ)) ∈ burn (line n m) (2*i) := by
  induction i with
  | zero => exact mem_singleton.mpr (by simp [A])
  | succ i ih =>
    have z := ok.1
    have east : B 0 (-(i:ℤ)) ∈ burn (line n m) (2*i+1) :=
      toB ok (ih (by omega)) rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

theorem upB (ok : valid n m) (small : i < n) :
    B 0 (-(i:ℤ)) ∈ burn (line n m) (2*i+1) :=
  toB ok (upA ok small.le) rfl (by omega) (by unfold bannedB; omega)

/-- Switch from positive z to positive x, keeping negative y at maximum speed. -/
theorem fanA (ok : valid n m) (small : i ≤ n) (j : ℕ) :
    A j (-((i:ℤ)+j)) ∈ burn (line n m) (2*(i+j)) := by
  induction j with
  | zero => simpa using upA ok small
  | succ j ih =>
    have z := ok.1
    have east : B ((j:ℤ)+1) (-((i:ℤ)+j)) ∈ burn (line n m) (2*(i+j)+1) :=
      toB ok ih rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

theorem fanB (ok : valid n m) (small : i ≤ n) (j : ℕ) :
    B ((j:ℤ)+1) (-((i:ℤ)+j)) ∈ burn (line n m) (2*(i+j)+1) :=
  toB ok (fanA ok small j) rfl (by omega) (by unfold bannedB; omega)

/-- Burn a geodesic in the negative z direction. -/
theorem eastA (ok : valid n m) (small : i ≤ n+m) :
    A i 0 ∈ burn (line n m) (2*i) := by
  induction i with
  | zero => exact mem_singleton.mpr (by simp [A])
  | succ i ih =>
    have z := ok.1
    have east : B ((i:ℤ)+1) 0 ∈ burn (line n m) (2*i+1) :=
      toB ok (ih (by omega)) rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

def bend (n m j : ℕ) : ℤ := n - max 0 ((j:ℤ)-m)

/-- Turn at the new diagonal, gaining y while moving toward smaller x. -/
theorem farA (ok : valid n m) (small : j ≤ n) :
    A (bend n m j) j ∈ burn (line n m) (2*(n+j)) := by
  induction j with
  | zero =>
    rw [show bend n m 0 = (n:ℤ) by unfold bend; omega]
    simpa using eastA ok (show n ≤ n+m by omega)
  | succ j ih =>
    have east : B (bend n m j) ((j:ℤ)+1) ∈ burn (line n m) (2*(n+j)+1) :=
      toB ok (ih (by omega)) rfl (by omega) (by unfold bannedB bend; omega)
    exact toA ok east (by omega) (by unfold bend; omega) (by unfold bannedA bend; omega)

theorem farB (ok : valid n m) (small : j ≤ n) :
    B (bend n m j) ((j:ℤ)+1) ∈ burn (line n m) (2*(n+j)+1) :=
  toB ok (farA ok small) rfl (by omega) (by unfold bannedB bend; omega)

/-- After the third wall, turn toward larger z without changing x. -/
theorem overA (ok : valid n m) (j : ℕ) :
    A m (-((n:ℤ)+m+j)) ∈ burn (line n m) (2*(n+m+j)) := by
  induction j with
  | zero => simpa using fanA ok le_rfl m
  | succ j ih =>
    have east : B m (-((n:ℤ)+m+j)) ∈ burn (line n m) (2*(n+m+j)+1) :=
      toB ok ih rfl (by omega) (by unfold bannedB; omega)
    exact toA ok east (by omega) (by omega) (by unfold bannedA; omega)

theorem overB (ok : valid n m) (j : ℕ) :
    B m (-((n:ℤ)+m+j)) ∈ burn (line n m) (2*(n+m+j)+1) :=
  toB ok (overA ok j) rfl (by omega) (by unfold bannedB; omega)

/-! ## The fourth diagonal prevents further negative z growth -/

theorem wall_complete (ok : valid n m) (xrange : (m:ℤ) < x ∧ x ≤ 2*n)
    (level : x+y=(n:ℤ)+m+1) (hit : A x y ∈ burn (line n m) t) : False := by
  have cut := ok
  unfold valid at cut
  by_cases left : x < n
  · let j := 2*(2*n+m-x.toNat)
    have e : request n m j = A x y := by
      unfold j
      rw [request,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_pos (by omega),if_pos (by omega)]
      simp [lastWall,A]
      omega
    have a := (confined ok (t:=j) (by unfold j; omega) (back e hit)).2.1
    simp [A,X,Y,bit] at a
    unfold j at a
    omega
  by_cases mid : x ≤ (n:ℤ)+m+1
  · let j := n+m+x.toNat
    have e : request n m j = A x y := by
      unfold j
      rw [request,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      simp [lastWall,A]
      omega
    have a := quick 5 (back e hit)
    simp [height,sgn,value,A,X,Y,Z,bit] at a
    unfold j at a
    omega
  let j := 2*x.toNat-1
  have e : request n m j = A x y := by
    unfold j
    rw [request,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),if_neg (by omega)]
    simp [lastWall,A]
    omega
  have a := quick 0 (back e hit)
  simp [height,sgn,value,A,X,bit] at a
  unfold j at a
  omega

theorem lowZ (ok : valid n m) (time : t ≤ 4*n) (hit : p ∈ burn (line n m) t) :
    -Z p ≤ (n:ℤ)+m := by
  induction t generalizing p with
  | zero =>
    rw [show p = origin from mem_singleton.mp hit]
    simp [origin,X,Y,Z,bit]
    omega
  | succ t ih =>
    have full := hit
    rw [burn_step] at hit
    rcases mem_union.mp hit with old|fresh
    · exact ih (by omega) old
    obtain ⟨v,early,edge⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
    have z := ih (by omega) early
    by_contra! bad
    rcases types v with f|f <;> rw [f] at z edge
    · rcases moveAB edge with rfl|rfl|rfl <;> simp [A,B,X,Y,Z,bit] at bad z <;> omega
    have yb := (confined ok time full).2.1
    have xb := quick 0 full
    rcases moveBA edge with rfl|rfl|rfl <;>
      simp [height,sgn,value,A,B,X,Y,Z,bit] at xb yb bad z <;>
      exact wall_complete ok (by simp [X]; omega) (by simp [X,Y]; omega) full

/-! ## Exact widths and alternating steps -/

def topZ (n m t : ℕ) : ℤ := max (min n (ceiling t)) (ceiling t-m)
def negZ (n m t : ℕ) : ℤ := min ((n:ℤ)+m) (floorH t)

theorem bounds (ok : valid n m) (time : t ≤ 4*n) (hit : p ∈ burn (line n m) t) :
    -X p ≤ ceiling t ∧ -Y p ≤ topY n t ∧ Z p ≤ topZ n m t ∧
    X p ≤ 0 ∧ Y p ≤ floorH t ∧ -Z p ≤ negZ n m t := by
  have vz := confined ok time hit
  have xh := quick 0 hit
  have zh := quick 2 hit
  have yh := quick 4 hit
  have z := lowZ ok time hit
  have zh' := quick 5 hit
  have color : 0 ≤ bit p ∧ bit p ≤ 1 := by unfold bit; omega
  simp [height,sgn,value] at xh zh yh zh'
  unfold zone at vz
  unfold topY topZ negZ floorH ceiling
  omega

theorem leadX (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 0 = ceiling t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).1)
  unfold ceiling
  by_cases zero : t=0
  · subst t
    exact nonneg _ _ _
  let j := (t-1)/2
  have a := reach 0 (fanB ok (Nat.zero_le n) j) (show 2*(0+j)+1 ≤ t by unfold j; omega)
  simp [value,B,X] at a
  unfold j at a
  omega

theorem leadY (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 1 = topY n t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).2.1)
  have z := nonneg (line n m) t 1
  unfold topY ceiling
  by_cases small : t ≤ 2*n
  · omega
  let j := (t-1)/2-n
  have a := reach 1 (farB ok (j:=j) (by unfold j; omega))
    (show 2*(n+j)+1 ≤ t by unfold j; omega)
  simp [value,Y,B] at a
  unfold j at a
  omega


theorem leadZ (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 2 = topZ n m t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).2.2.1)
  have pos := ok.1
  unfold topZ ceiling
  by_cases large : 2*(n+m) < t
  · let j := (t-1)/2-(n+m)
    have a := reach 2 (overB ok j) (show 2*(n+m+j)+1 ≤ t by unfold j; omega)
    simp [value,B,Z,X,Y,bit] at a
    unfold j at a
    omega
  have z := nonneg (line n m) t 2
  by_cases zero : t=0
  · omega
  let j := min ((t-1)/2) (n-1)
  have a := reach 2 (upB ok (i:=j) (by unfold j; omega))
    (show 2*j+1 ≤ t by unfold j; omega)
  simp [value,B,Z,X,Y,bit] at a
  unfold j at a
  omega

theorem baseX (ok : valid n m) (time : t ≤ 4*n) : M (line n m) t 3 = 0 := by
  exact le_antisymm (peak_le fun _ h => (bounds ok time h).2.2.2.1) (nonneg _ _ _)

theorem baseY (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 4 = floorH t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).2.2.2.2.1)
  have a := reach 4 (fanA ok (Nat.zero_le n) (t/2)) (show 2*(0+t/2) ≤ t by omega)
  simp [value,Y,A] at a
  unfold floorH
  omega

theorem baseZ (ok : valid n m) (time : t ≤ 4*n) :
    M (line n m) t 5 = negZ n m t := by
  apply le_antisymm
  · exact peak_le (fun _ h => (bounds ok time h).2.2.2.2.2)
  let j := min (t/2) (n+m)
  have a := reach 5 (eastA ok (i:=j) (by unfold j; omega))
    (show 2*j ≤ t by unfold j; omega)
  simp [value,A,Z,X,Y,bit] at a
  unfold j at a
  unfold negZ floorH
  omega

theorem trajectory (ok : valid n m) (time : t ≤ 4*n) :
    mass (line n m) t univ =
      2*(t:ℤ) + if 2*(n+m)<t then (t:ℤ)%2 else 0 := by
  unfold mass
  rw [six,leadX ok time,leadY ok time,leadZ ok time,baseX ok time,baseY ok time,baseZ ok time]
  unfold negZ topZ topY floorH ceiling
  split <;> omega

/-- On the last 2(n−m) turns the number of advancing ordinary
    directions alternates between three and one. -/
theorem window (ok : valid n m) (late : 2*(n+m) ≤ t) (time : t < 4*n) :
    (plus (line n m) t univ).card = if t%2=0 then 3 else 1 := by
  have step := plus_mass (line n m) t univ
  rw [trajectory ok time,trajectory ok (by omega)] at step
  split_ifs at step ⊢ <;> omega

theorem runs (N : ℕ) (pos : 0 < N) :
    ∃ s : Strategy, ∀ j < N,
      (plus s (6*N+2*j) univ).card = 3 ∧
      (plus s (6*N+2*j+1) univ).card = 1 := by
  refine ⟨line (2*N) N,?_⟩
  intro j hj
  have ok : valid (2*N) N := ⟨by omega,by omega⟩
  rw [window ok (by omega) (by omega),window ok (by omega) (by omega),
      if_pos (by omega),if_neg (by omega)]
  exact ⟨rfl,rfl⟩

#print axioms trajectory
#print axioms window
#print axioms runs
end Bio.hexagonal_grid_firefighter_one_per_turn.Bend.Roll
```
