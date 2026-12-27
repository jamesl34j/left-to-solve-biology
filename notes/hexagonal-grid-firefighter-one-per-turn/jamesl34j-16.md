# Every play increases ordinary width for 285 turns, with no adjacent stalls through turn 680

Partial Lean result by jamesl34j with Codex GPT-6 for [one firefighter per turn on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).

The sum of the three ordinary coordinate widths strictly increases on each of the first **285 turns**. Every pair of successive turns through turn 680 increases the sum at least once. This improves the 17-turn result in [Desk 21904](https://github.com/jamesl34j/left-to-solve-biology/blob/8bf71d22e5f1303c40c765324d3274874a3d8b27/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-13.md) and the 30-turn result in [Desk 21911](https://github.com/jamesl34j/left-to-solve-biology/blob/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md). Whether the fire can be contained is still open. These bounds do not exhibit a stall.

Use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) with one burning origin. Each turn, protect at most one site before the spread. All conclusions above apply directly to every strategy, including advance placements. For a date $t$ write $M(t)$ for the sum of ordinary maxima in six signed directions. It differs from the total number of occupied rows on the three axes by the constant three. A stall at date $t$ means no increase on turn $t+1$. The height maxima can still increase at a stall.

| Claim | Lean theorem in Align |
| --- | --- |
| Every stall date is at least 285 | progress285 |
| Stall dates of opposite parity are at least 169 apart if the later date is at most 679 | phase680 |
| All stall dates through date 453 have the same parity | one_color453 |
| Through date 622 the ordered stall dates can change parity at most once | one_switch622 |
| $M(t+2)\ge M(t)+1$ whenever $t<679$ | two_gain679 |

Names are relative to Bio.hexagonal_grid_firefighter_one_per_turn. The first part of the argument gives parameterized bounds. The final sharpening in Scale57 uses a paired-front estimate from the 681-guard proof.

## Argument

### First stationary sum of ordinary coordinate widths

The date t denotes the step from t to t+1. Write M(r) for the sum of the six ordinary coordinate maxima and H(r) for the sum of the six doubled heights. A stall is M(t+1)=M(t). `Align.progression50` proves strict increase for every strategy at all dates

    t < 3A + 8 + min(2⌊B/2⌋+1, 6A+9),

given normalized first-split surplus at least A and the normalized `Opening40` hypothesis at B, with A≥27 and B≥4A+16. For A=35 and B=165 this covers the first 278 steps, including the step from 277 to 278. This finite bound leaves the eventual behavior open.

Suppose t is the first stall. By parity, the moving height directions lie in an alternating triple {a,−b,−c}, where b,c are the neighbors of a. Order this triple by the starts u≤v≤w of their final uninterrupted runs. An empty run starts at t. Let J be the sum of the three ordinary maxima at their respective start dates, P(r) the complementary triple's sum at r, and Z=M_a(u)+M_{−a}(t).

* `spend50` charges all three starting maxima to the complementary triple. At the latest pause one can include the paused direction in the credit calculation without enlarging the front, obtaining the opposite pair required by the history bound. With no positive pause, the initial credit suffices. Consequently P(t)+J+2≤t.
* Every earlier step of parity t increased P. Thus P(t)−P(v)≥⌊(t−v)/2⌋. Up to v only a can have increased beyond its contribution to J. The parity correction in the increase of M_a cancels the rounding loss in the previous count. `prior_clock50` gives 2M(v)+3−2v+u≤t.
* The single-direction capacity bounds at t and the corner inequalities on [u,v] give the other restrictions in `clock_obstacle50`. Transfer to a normalized play using `rotate_bound50` only after deriving these restrictions. The normalized play need not have its first stall at t.

Write F(r)=2M(r)+3 on the normalized play, Q=F(u)−3u and R=F(v)−2v. For t≤3B, the normalized height bounds ensure H(t)≥2t on the original play. The transferred restrictions are

    span(u) ≤ 2Z+1 on one axis,
    2Z+F(r)−3r+4 ≤ u for every u≤r≤v,
    u+Q+1 ≤ v,   R+2u ≤ 2Z+2v+3,   R+u ≤ t.

The first two force a normalized split strictly before u by `reserve_span`. Thereafter through 3B, H(r)≥min(3r+A,2r+B). Apply the two-date height bound `joint50` at u,u+1 when u<v. It gives either 2Z+A+6≤u or 2Z+B+5≤2u. Independently `thin50` traces the axis back to its last doubly idle step. There at most two ordinary directions increase, so `double_strip` and `joint50` force the lower bounds on Z in `axis_floor50`. Integer arithmetic in `lag_horizon50` gives u≥3A+8 and v≥4A+9. Since R is odd, R≥min(2⌊B/2⌋+1,6A+9). The first-stall bound follows from R+u≤t. For t>3B the result already follows numerically.

### A refinement using just the four other directions

`Joint54` refines the double-idle calculation. Keep the axial span D exact and use the two-date inequality only on the four remaining directions. On an idle step k→k+1 for this axis, its ordinary width m and its span D stay fixed. The total ordinary width M(k) is at most k+min(D,2m), and M(k+1)≤M(k)+2. Hence

    H(k+1) ≤ D + M(k) + M(k+1) − 2m + 2
           ≤ D + 2k + 4 + 2⌊D/2⌋.

Here min(D,2m)−m≤⌊D/2⌋, so both bounds in `double_strip` matter. Trace back from u to just after the last double idle, or to the origin if there was none. At the resulting date j≤u, `thin54` proves

    u + H(j) ≤ D(u) + 2⌊D(u)/2⌋ + 3j + 2.

Since D(u)≤2Z+1, the right side is at most 4Z+3j+3. The estimates in `Axis54` now force u≥3A+10. The same date-v argument gives R≥min(2⌊B/2⌋+1,6A+11), and `Align.progression54` gives strict increase for all earlier steps than their summed bound. With A=36 from `surplus54` and B=165, `Align.progress283` covers all strategies through the step from 282 to 283.

### A credit bound for every active set

`Front.history_window55` allows any set A of directions to be charged. For each i in A choose a date f(i) in [r,t] when i is inactive. With any disjoint S, the estimate is

    credit(r,A∪S) + Σ_{i∈A} M_i(f(i)) ≤ credit(t,S).

Remove a direction with latest chosen date. Its inclusion does not affect the front at that instant and its ordinary maximum accounts for the credit difference. Credit monotonicity bridges successive dates, including ties. This argument preserves the actual starting credit and works even for S empty. Choosing the last inactive step of each direction gives `global_paid55` and `repeated55`.

For each height direction moving on step t, count the consecutive steps immediately before t on which it also moved. Let L(t) be the sum of these counts, excluding t itself. For every r≤t, `Front.window_ages55` gives

    L(t) ≥ min(t−r, H(t)−2t+2·credit(r,all)−5).

If a direction moves throughout [r,t], it contributes at least t−r. Otherwise charge all six directions using their last pauses. The six height upper bounds in terms of the charged maxima and subsequent run lengths yield the second term. Setting r=0 gives L(t)≥min(t,H(t)−2t+1).

With the normalized height bound and transfer, `Align.ages495` proves L(t)≥min(t,160) through t=495 for **every** play. Even at arbitrary t, `Align.ages162` gives L(t)≥min(t,162) if every date in [146,t) had an ordinary gain. The latter uses the two-date height estimate at 146,147, then propagates M(t)−t. Thus at dates with L(t)≥160 a currently moving direction has at least 27 prior consecutive advances. With only two moving directions the minimum for one of them is 80.

### Opposite parities of stationary steps

`Front.flip55` applies to every pair p<t of opposite-parity stalls, with no opening assumption or cutoff. It gives

    t + p ≥ 2M(p) + 3.

It suffices to take the earliest such t after p. The triple that can move at t was idle at p, so its charged maxima at t cover all three of its ordinary maxima at p. The complementary triple grew on every date of parity t in [p,t), contributing at least ⌊(t−p)/2⌋. Insert both lower bounds in `cap_sum50`.

For p≤494 the normalized height floor at p+1 and M(p+1)=M(p) imply t≥p+167. For p≥495 the width floor M(495)≥576 gives p+t≥1155. Since p≥283, all stalls through date 449 have one parity. These are finite restrictions on width growth and do not decide whether any stall is possible.

`Tail55` sharpens the second case by induction. For 495≤n<660 it proves

    n+657 ≤ 2M(n) + 1{there is a gain at n}.

At a gain the ordinary mass increases by at least one. At a stall the indicator must increase on the next step, since two adjacent stalls starting at n would give n+1≥660 by the opposite-parity estimate. Consequently every pair of opposite-parity stalls through date 659 is spaced by at least 167. There can be at most one parity change in the list of stalls through 616 by `one_switch616`. Every pair of consecutive steps ending at date 659 or earlier contributes at least one ordinary gain by `two_gain659`.

### Final sharpening

The proxy is $2M(v)+3-2v$ at the second restart $v$ of the representative. In the proof of progress285 the earlier inequalities give $u\ge118$ and $v\ge155$. When testing a first stall below 285, high_count54 is available at $v$. It gives $167\le 2(M(v)+2-v)$. The right side is even, so the proxy is at least 167. The first-stall inequality gives $t\ge u+167\ge285$.

Take any two opposite-parity stalls $p<t<680$. The play and its representative satisfy the ordinary width comparison at $p+1$. For $p+1\le513$, high_count54 on the representative and $M(p+1)=M(p)$ on the actual play give $2M(p)\ge2p+166$. The universal flip55 bound $p+t\ge2M(p)+3$ then forces $t\ge p+169$. For $p+1\ge514$ the representative has $H(p+1)\ge p+680$ by remain57. Hence $2M(p)\ge p+677$, which would force $t\ge680$. The parity and two-step restrictions now follow by integer arithmetic.

## Reproduction

Use Lean and Mathlib 4.33.1. First follow [Desk 21911](https://github.com/jamesl34j/left-to-solve-biology/blob/02d897e6ad22c98d42802de1d26c2a31b5e66732/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-14.md) with its pinned prerequisites through Bank54 and Surplus54 inclusive. This supplies the earlier opening tables, Uniform49, FarPlus39, Results40, Calendar52, Carry50, Reach50, Bank54 and Surplus54. The later Timing and Tally files are unnecessary here. Save each new block below under the indicated filename. Compile in order with the dependencies and this directory on LEAN_PATH.

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Check each exit status and axiom report. Only propext, Classical.choice and Quot.sound are used. Importing Scale57 includes all the new modules. The code uses the normalization and prefix estimates of retiredrats [#1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367) via the pinned dependency chain.

## Triple50.lean

```lean
import Uniform49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

def roots50 (s : Strategy) (t : ℕ) (a b c : D) : Prop :=
  sides a b c ∧ bonus a = (t:ℤ)%2 ∧
    lastIdle s t a ≤ lastIdle s t (opp b) ∧
      lastIdle s t (opp b) ≤ lastIdle s t (opp c)

private theorem sort50 (f : D → ℕ) (i j k : D) :
    (f i ≤ f j ∧ f j ≤ f k) ∨ (f i ≤ f k ∧ f k ≤ f j) ∨
    (f j ≤ f i ∧ f i ≤ f k) ∨ (f j ≤ f k ∧ f k ≤ f i) ∨
    (f k ≤ f i ∧ f i ≤ f j) ∨ (f k ≤ f j ∧ f j ≤ f i) := by omega

theorem roots_exist50 (s : Strategy) (t : ℕ) : ∃ a b c, roots50 s t a b c := by
  by_cases h : (t:ℤ)%2=0
  · rcases sort50 (lastIdle s t) 3 4 5 with x|x|x|x|x|x
    · exact ⟨3,1,2,by unfold sides; decide,h.symm,x⟩
    · exact ⟨3,2,1,by unfold sides; decide,h.symm,x⟩
    · exact ⟨4,0,2,by unfold sides; decide,h.symm,x⟩
    · exact ⟨4,2,0,by unfold sides; decide,h.symm,x⟩
    · exact ⟨5,0,1,by unfold sides; decide,h.symm,x⟩
    · exact ⟨5,1,0,by unfold sides; decide,h.symm,x⟩
  have y : (t:ℤ)%2=1 := by omega
  rcases sort50 (lastIdle s t) 0 1 2 with x|x|x|x|x|x
  · exact ⟨0,4,5,by unfold sides; decide,y.symm,x⟩
  · exact ⟨0,5,4,by unfold sides; decide,y.symm,x⟩
  · exact ⟨1,3,5,by unfold sides; decide,y.symm,x⟩
  · exact ⟨1,5,3,by unfold sides; decide,y.symm,x⟩
  · exact ⟨2,3,4,by unfold sides; decide,y.symm,x⟩
  · exact ⟨2,4,3,by unfold sides; decide,y.symm,x⟩

theorem sets50 (h : sides a b c) :
    (bonus a = 0 ∧ ({a,opp b,opp c} : Finset D)={3,4,5} ∧
      ({opp a,b,c} : Finset D)={0,1,2}) ∨
    (bonus a = 1 ∧ ({a,opp b,opp c} : Finset D)={0,1,2} ∧
      ({opp a,b,c} : Finset D)={3,4,5}) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide

theorem opposite50 (h : sides a b c) :
    a ≠ opp b ∧ a ≠ opp c ∧ opp b ≠ opp c ∧ opp a ≠ b ∧ opp a ≠ c ∧ b ≠ c ∧
    opp a ≠ opp b ∧ opp a ≠ opp c ∧ ∀ d ∈ ({a,opp b,opp c} : Finset D),
      d ∉ ({opp a,b,c} : Finset D) ∧ opp d ∈ ({opp a,b,c} : Finset D) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide

theorem colors50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0) :
    (∀ d ∈ ({opp a,b,c} : Finset D), ¬active s t d) ∧
      ∀ d, active s t d → d ∈ ({a,opp b,opp c} : Finset D) := by
  have test : (∀ d ∈ ({opp a,b,c} : Finset D), bonus d ≠ bonus a) ∧
      (∀ d : D, bonus d = bonus a → d ∈ ({a,opp b,opp c} : Finset D)) := by
    rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  exact ⟨fun d hd z => test.1 d hd ((no_gain49 idle z).trans h.2.1.symm),
    fun d z => test.2 d ((no_gain49 idle z).trans h.2.1.symm)⟩

/-- Charge all three directions of a color to the other color.
The final charge uses the latest pause to obtain an opposite pair. -/
theorem spend50 (s : Strategy) (t : ℕ) (side : sides a b c) :
    3 + paid s t a + paid s t (opp b) + paid s t (opp c) ≤ credit s t {opp a,b,c} := by
  classical
  obtain ⟨ab,ac,bc,_,_,_,_,_,apart⟩ := opposite50 side
  let A : Finset D := {a,opp b,opp c}
  let S : Finset D := {opp a,b,c}
  suffices 3 + ∑ i ∈ A, paid s t i ≤ credit s t S by
    simp [A,ab,ac,bc] at this
    unfold S at this
    omega
  obtain ⟨i,e,g⟩ := exists_max_image A (pause s t) (by simp [A])
  rcases pause_cases s t i with z|⟨_,off⟩
  · have zero : ∑ j ∈ A, paid s t j = 0 := by
      apply sum_eq_zero
      intro j m
      have u := g j m
      unfold paid
      rw [show pause s t j = 0 by omega]
      exact (peak_zero _ s).trans (origin_val _).1
    rw [zero,add_zero]
    unfold S
    rcases sets50 side with ⟨_,_,eq⟩|⟨_,_,eq⟩ <;> rw [eq]
    · exact (open_credit49 s t).1
    exact (open_credit49 s t).2
  have outside : i ∉ S := (apart _ e).1
  have pre := history (c:=i) (n:=pause s t i) s t (A.erase i) (insert i S)
    (fun j m h => (mem_insert.mp h).elim (mem_erase.mp m).1
      (apart _ (mem_erase.mp m).2).1)
    (mem_insert_self ..) (mem_insert_of_mem (apart _ e).2)
    (fun j m => g j (mem_erase.mp m).2)
  have eq : front s (pause s t i) S = front s (pause s t i) (insert i S) := by
    apply restricted (subset_insert _ _)
    intro j m x
    exact (mem_insert.mp m).resolve_left (fun h => off (h ▸ x))
  apply le_trans _ (show credit s (pause s t i) S ≤ credit s t S from
    credit_mono s S (by omega))
  rw [←add_sum_erase A _ e]
  unfold credit mass at pre ⊢
  rw [←eq,sum_insert outside] at pre
  have id : paid s t i = M s (pause s t i) i := rfl
  omega

#print axioms spend50

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Atoms50.lean

```lean
import Triple50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

noncomputable def bill50 (s : Strategy) (t : ℕ) (a b c : D) :=
  paid s t a + paid s t (opp b) + paid s t (opp c)

noncomputable def still50 (s : Strategy) (t : ℕ) (a b c : D) :=
  M s t (opp a) + M s t b + M s t c

noncomputable def face50 (s : Strategy) (t : ℕ) (a b c : D) :=
  M s t a + M s t (opp b) + M s t (opp c)

theorem cap_sum50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0) :
    still50 s t a b c + bill50 s t a b c + 2 ≤ t := by
  have x := spend50 s t h.1
  have y := seen_le s t
  obtain ⟨_,_,_,ab,ac,bc,_⟩ := opposite50 h.1
  unfold credit at x
  rw [off_front49 (colors50 h idle).1,card_empty] at x
  simp [mass,ab,ac,bc] at x
  unfold still50 bill50
  omega

theorem cap_one50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0) :
    2*M s t a + M s t (opp a) + paid s t (opp b) + paid s t (opp c) + 2 ≤
      (t:ℤ) + bonus a := by
  obtain ⟨ab,ac,bc,_,_,_,p,q,_⟩ := opposite50 h.1
  obtain ⟨off,on'⟩ := colors50 h idle
  have l : ¬active s t b := off b (by simp)
  have r : ¬active s t c := off c (by simp)
  have bound : ((front s t {a}).card:ℤ) + M s t a ≤
      M s t b + M s t c + bonus a := by
    rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cap49 l r
    have := cap49 r l
    omega
  have z := paid_need (c:=a) s t {opp b,opp c} {a}
    (by simp [ab,ac]) (by simp [p,q]) (by simp [ab,ac]) (by
      intro i hi
      have m := on' i hi
      simp only [mem_insert,mem_singleton] at m ⊢
      exact m.symm)
  unfold need at z
  rw [side_mass s t h.1] at z
  simp [mass,bc] at z
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Orbit50.lean

```lean
import Atoms50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

theorem span_upper50 (s : Strategy) (t : ℕ) (a : D) :
    H s t a + lastIdle s t a ≤ 2*paid s t a + 1 - bonus a + t := by
  have h := idle_run s t a
  have q := bonus_upper s (lastIdle s t a) a
  rw [(idle_bounds s t a).2.1] at q
  unfold baseH at h
  omega

theorem elapsed50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0) :
    high s t + lastIdle s t a + lastIdle s t (opp b) + lastIdle s t (opp c) + 1 ≤
      5*(t:ℤ) := by
  have z := cap_sum50 h idle
  unfold still50 bill50 at z
  obtain ⟨p,q,l,m,n,_⟩ := sign_pattern h.1
  have x := span_upper50 s t a
  have y := span_upper50 s t (opp b)
  have g := span_upper50 s t (opp c)
  have k := bonus_upper s t (opp a)
  have f := bonus_upper s t b
  have i := bonus_upper s t c
  rw [side_high s t h.1]
  omega

theorem last_height50 (active' : lastIdle s t d < t) (par : bonus d = (t:ℤ)%2) :
    H s t d + bonus d = 2*M s t d := by
  cases t with
  | zero => omega
  | succ t =>
    have a : active s t d := (idle_bounds s (t+1) d).2.2 t (by omega) (by omega)
    have m := move_parity a
    have g := height_change s t d
    have l : 2*M s (t+1) d - bonus d ≤ H s (t+1) d := short_step s (t+1) d
    have h := bonus_upper s (t+1) d
    unfold active at a
    omega

theorem bend50 (h : sides a b c) (s : Strategy) (t : ℕ) :
    H s t b ≤ H s t a + 2*M s t (opp c) := by
  apply peak_le
  intro x hx
  have rel : height b x = height a x + 2*value (opp c) x := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [(adjacent_rel a x).1,flip]
      omega
    rw [(adjacent_rel a x).2,flip]
    omega
  have u : height a x ≤ H s t a := peak_lb _ hx
  have v : value (opp c) x ≤ M s t (opp c) := peak_lb _ hx
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Early50.lean

```lean
import Orbit50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

theorem early_mass50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0)
    (live' : 2*(t:ℤ) ≤ high s t) (v : ℕ) (start : lastIdle s t a ≤ v) (date : v ≤ lastIdle s t (opp b)) :
    2*mass s v univ + 3 - 3*v + M s t (opp a) + 1 + bonus a ≤
      paid s t (opp b) + paid s t (opp c) ∧
    2*mass s v univ + 3 - 3*v + 2*(paid s t a + M s t (opp a)) + 4 ≤
      lastIdle s t a := by
  obtain ⟨side,par,le,ge⟩ := h
  have ut := (idle_bounds s t a).1
  have vt := (idle_bounds s t (opp b)).1
  have wt := (idle_bounds s t (opp c)).1
  have run := elapsed50 ⟨side,par,le,ge⟩ idle
  have l := last_height50 (show lastIdle s t a < t by omega) par
  have age := idle_run s t a
  unfold baseH at age
  have r := uninterrupted (show lastIdle s t a ≤ v by omega) (show v ≤ t by omega)
  have cap := cap_one50 ⟨side,par,le,ge⟩ idle
  have mb : M s v (opp b) ≤ paid s t (opp b) := by
    rw [←(idle_bounds s t (opp b)).2.1]
    exact peak_mono _ _ date
  have mc : M s v (opp c) ≤ paid s t (opp c) := by
    rw [←(idle_bounds s t (opp c)).2.1]
    exact peak_mono _ _ (by omega)
  have g := bend50 side s v
  have f := bend50 (a:=a) (b:=c) (c:=b) (by rcases side with e|e; exact Or.inr e.symm; exact Or.inl e.symm) s v
  obtain ⟨_,_,p,q,i,_⟩ := sign_pattern side
  have low (x : D) : 2*M s v x - bonus x ≤ H s v x := short_step s v x
  have g₁ := low b
  have f₁ := low c
  have x₁ := low a
  have y₁ : 2*paid s t a - bonus a ≤ H s (lastIdle s t a) a := by
    rw [←(idle_bounds s t a).2.1]
    exact short_step s (lastIdle s t a) a
  have xo : M s v (opp a) ≤ M s t (opp a) := peak_mono _ _ (by omega)
  have xy := (sign_pattern side).1
  have xz := (sign_pattern side).2.1
  have round : M s v a + M s v b ≤ H s v a + paid s t (opp c) := by omega
  rw [side_mass s v side]
  constructor <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Pair50.lean

```lean
import Early50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

theorem second_cap50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0) :
    2*M s t (opp b) + M s t b + paid s t a + paid s t (opp c) + 2 ≤
      (t:ℤ) + bonus a := by
  obtain ⟨ab,ac,bc,ab',ac',bc',p,q,_⟩ := opposite50 h.1
  obtain ⟨off,on'⟩ := colors50 h idle
  have l : ¬active s t (opp a) := off _ (by simp)
  have r : ¬active s t c := off c (by simp)
  have sb : sides (opp b) (opp a) c := by
    rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> unfold sides <;> decide
  have e : bonus (opp b) = bonus a := (sign_pattern h.1).2.2.2.1
  have bound : ((front s t {opp b}).card:ℤ) + M s t (opp b) ≤
      M s t (opp a) + M s t c + bonus (opp b) := by
    rcases sb with ⟨y,z⟩|⟨y,z⟩
    · rw [y] at l
      rw [z] at r
      rw [y,z]
      exact cap49 l r
    rw [y] at l
    rw [z] at r
    rw [y,z]
    have := cap49 r l
    omega
  have sb' : b ≠ a ∧ b ≠ opp c := by
    rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have z := paid_need (c:=opp b) s t {a,opp c} {opp b}
    (by simp [ab.symm,bc]) (by rw [(opp_facts b).2]; simp [sb'.1,sb'.2])
    (by simp [ab.symm,bc]) (by
      intro i hi
      have m := on' i hi
      simp only [mem_insert,mem_singleton] at m ⊢
      exact m.elim (fun f => Or.inl (Or.inl f))
        (fun y => y.elim Or.inr (fun f => Or.inl (Or.inr f))))
  unfold need at z
  rw [side_mass s t h.1] at z
  simp [mass,ac] at z
  omega

theorem paid_date50 (s : Strategy) (t : ℕ) (d : D) (par : bonus d = (t:ℤ)%2) :
    2*paid s t d + t ≤ 2*M s t d + lastIdle s t d := by
  rcases lt_or_eq_of_le (idle_bounds s t d).1 with l|e
  · have k := last_height50 l par
    have x := idle_run s t d
    have y : 2*paid s t d - bonus d ≤ H s (lastIdle s t d) d := by
      rw [←(idle_bounds s t d).2.1]
      exact short_step s _ _
    unfold baseH at x
    omega
  have h := (idle_bounds s t d).2.1
  rw [e] at h ⊢
  omega

theorem clock_pair50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0) :
    M s t (opp a) + bill50 s t a b c + paid s t a + 2 ≤
      (lastIdle s t a:ℤ) + bonus a ∧
    M s t b + bill50 s t a b c + paid s t (opp b) + 2 ≤
      (lastIdle s t (opp b):ℤ) + bonus a := by
  have p := cap_one50 h idle
  have q := second_cap50 h idle
  have r := paid_date50 s t a h.2.1
  have e : bonus (opp b) = bonus a := (sign_pattern h.1).2.2.2.1
  have u := paid_date50 s t (opp b) (e.trans h.2.1)
  unfold bill50
  omega

theorem cross50 (h : sides a b c) (s : Strategy) (t : ℕ) :
    M s t c ≤ M s t a + M s t (opp b) + 1 - bonus a := by
  obtain ⟨x,hx,e⟩ := peak_witness (value c) s t
  have v : value c x = value a x + value (opp b) x + sgn c * bit x := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;>
      simp [value,left,right,opp,sgn,Z] <;> omega
  have hi : sgn c * bit x ≤ bonus c := by
    unfold bonus sgn bit
    split <;> simp
    omega
  have ac := (sign_pattern h).2.1
  have m : value a x ≤ M s t a := peak_lb _ hx
  have n : value (opp b) x ≤ M s t (opp b) := peak_lb _ hx
  change value c x = M s t c at e
  omega

#print axioms clock_pair50
#print axioms cross50

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Gap50.lean

```lean
import Pair50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

theorem drift50 (s : Strategy) (t : ℕ) (d : D) (u v : ℕ)
    (date : u = lastIdle s t d) (uv : u ≤ v) (vt : v ≤ t) :
    2*M s v d + u ≤ 2*paid s t d + v + 1 := by
  have h := uninterrupted (d:=d) (show lastIdle s t d ≤ v by omega) vt
  have g := span_upper50 s t d
  have a : 2*M s v d - bonus d ≤ H s v d := short_step s v d
  omega

theorem half_gap50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0)
    (u v : ℕ) (first : u=lastIdle s t a) (second : v=lastIdle s t (opp b)) :
    mass s u univ + 1 ≤ paid s t a + M s t (opp a) + v ∧
    mass s v univ + u ≤ paid s t a + M s t (opp a) + 2*(v:ℤ) ∧
    2*mass s v univ + 3 + u ≤ 2*(t:ℤ) + v := by
  have uv : u ≤ v := by rw [first,second];exact h.2.2.1
  have vw : v ≤ lastIdle s t (opp c) := by rw [second];exact h.2.2.2
  have wt := (idle_bounds s t (opp c)).1
  have vt := vw.trans wt
  have ut := uv.trans vt
  have mono (d : D) (x : ℕ) (le : x ≤ t) : M s x d ≤ M s t d := peak_mono _ _ le
  have earlier (d : D) (x : ℕ) (le : x ≤ lastIdle s t d) : M s x d ≤ paid s t d := by
    rw [←(idle_bounds s t d).2.1]
    exact peak_mono _ _ le
  have g := (clock_pair50 h idle).2
  have q := cap_sum50 h idle
  have old := drift50 s t a u v first uv vt
  have a0 := mono (opp a) u ut
  have a1 := mono (opp a) v vt
  have b0 := mono b u ut
  have b1 := mono b v vt
  have c1 := mono c v vt
  have au := earlier a u first.le
  have bu := earlier (opp b) u (uv.trans second.le)
  have bv := earlier (opp b) v second.le
  have cu := earlier (opp c) u (uv.trans vw)
  have cv := earlier (opp c) v vw
  have k := cross50 h.1 s u
  have l := cross50 h.1 s v
  rw [side_mass s u h.1,side_mass s v h.1]
  unfold bill50 still50 at *
  omega


end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Prior50.lean

```lean
import Gap50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}


/-- Every earlier turn of the same parity had to increase one of the
three coordinates which are stationary at t. -/
theorem prior_mass50 (h : roots50 s t a b c) (vt : v ≤ t)
    (prior : ∀ k < t, 1 ≤ (plus s k univ).card) :
    2*still50 s v a b c + t ≤ 2*still50 s t a b c + v + ((t:ℤ)-v)%2 := by
  let P : Finset D := {opp a,b,c}
  have claim (k : ℕ) (lo : v ≤ k) (hi : k ≤ t) :
      2*mass s v P+k+((t:ℤ)-k)%2 ≤ 2*mass s k P+v+((t:ℤ)-v)%2 := by
    induction k, lo using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have e := ih (by omega)
      have g := plus_mass s k P
      by_cases par : (k:ℤ)%2=(t:ℤ)%2
      · obtain ⟨i,hi'⟩ := card_pos.mp (prior k hi)
        have diff := (range_step49.mp hi').2
        have side : ∀ i : D, bonus i ≠ bonus a → i ∈ P := by
          unfold P
          rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
        have m : i ∈ plus s k P := mem_filter.mpr
          ⟨side i (by have := h.2.1;omega),(mem_filter.mp hi').2⟩
        have n := card_pos.mpr ⟨i,m⟩
        omega
      omega
  have z := claim t vt le_rfl
  obtain ⟨_,_,_,ab,ac,bc,_⟩ := opposite50 h.1
  simp [P,mass,ab,ac,bc] at z
  unfold still50
  omega

theorem prior_clock50 (h : roots50 s t a b c) (idle : (plus s t univ).card=0)
    (prior : ∀ k < t, 1 ≤ (plus s k univ).card)
    (u v : ℕ) (first : u=lastIdle s t a) (second : v=lastIdle s t (opp b)) :
    2*mass s v univ + 3 - 2*v + u ≤ (t:ℤ) := by
  have uv : u ≤ v := by rw [first,second];exact h.2.2.1
  have vw : v ≤ lastIdle s t (opp c) := by rw [second];exact h.2.2.2
  have vt := vw.trans (idle_bounds s t (opp c)).1
  have old := drift50 s t a u v first uv vt
  have q := cap_sum50 h idle
  have p := prior_mass50 h vt prior
  have bv : M s v (opp b) = paid s t (opp b) := by rw [second,(idle_bounds s t (opp b)).2.1]
  have cv : M s v (opp c) ≤ paid s t (opp c) := by
    rw [←(idle_bounds s t (opp c)).2.1]
    exact peak_mono _ _ vw
  have precise : 2*M s v a + u + ((t:ℤ)-v)%2 ≤ 2*paid s t a + v + 1 := by
    by_cases par : (t:ℤ)%2=(v:ℤ)%2
    · omega
    have act : active s v a := (idle_bounds s t a).2.2 v (by omega) (by omega)
    have hv := active_mass act
    have hu := span_upper50 s t a
    have trade := uninterrupted (show lastIdle s t a ≤ v by omega) vt
    have p := h.2.1
    by_cases zero : bonus a=0
    · rw [zero] at hv
      omega
    rw [show bonus a=1 by omega] at hv
    omega
  rw [side_mass s v h.1]
  unfold still50 bill50 at *
  omega

theorem clock_obstacle50 (idle : (plus s t univ).card=0) 
    (prior : ∀ k < t, 1 ≤ (plus s k univ).card) (live' : 2*(t:ℤ) ≤ high s t) :
    ∃ d : D, ∃ u v : ℕ, ∃ z : ℤ, u ≤ v ∧ v ≤ t ∧
      M s u d + M s u (opp d) ≤ z ∧
      2*z+(2*mass s u univ+3-3*u)+4 ≤ u ∧
      (u:ℤ)+(2*mass s u univ+3-3*u)+1 ≤ v ∧
      (2*mass s v univ+3-2*v)+2*u ≤ 2*z+2*v+3 ∧
      (2*mass s v univ+3-2*v)+u ≤ (t:ℤ) ∧
      ∀ r, u ≤ r → r ≤ v → 2*z+(2*mass s r univ+3-3*r)+4 ≤ u := by
  obtain ⟨a,b,c,h⟩ := roots_exist50 s t
  obtain ⟨_,gap⟩ := early_mass50 h idle live' _ le_rfl h.2.2.1
  have sharp := prior_clock50 h idle prior _ _ rfl rfl
  obtain ⟨first,mid,_⟩ := half_gap50 h idle _ _ rfl rfl
  refine ⟨a,_,_,paid s t a + M s t (opp a),h.2.2.1,(idle_bounds s t (opp b)).1,?_,?_,?_,?_,sharp,?_⟩
  · rw [(idle_bounds s t a).2.1]
    have := (show M s (lastIdle s t a) (opp a) ≤ M s t (opp a) from peak_mono _ _ (idle_bounds s t a).1)
    omega
  · omega
  · omega
  · omega
  intro r hu hv
  have p := (early_mass50 h idle live' r hu hv).2
  omega

#print axioms prior_clock50
#print axioms clock_obstacle50

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Obstacle50.lean

```lean
import Orbit50
import Reach50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

/-- Witness date at which excess height must be small. -/
theorem thin50 (s : Strategy) (d : D) (u : ℕ) :
    ∃ j ≤ u, 2*(u:ℤ)+high s j ≤ 2*span s u d+4*j+3 ∧
      (u:ℤ)+span s j d ≤ span s u d+j := by
  induction u with
  | zero =>
    have e : high s 0 = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).2
    have a := h_lo s 0 d
    have b := h_lo s 0 (opp d)
    refine ⟨0,le_rfl,?_⟩
    unfold span
    omega
  | succ k ih =>
    have a := height_mono s d (show k ≤ k+1 by omega)
    have b := height_mono s (opp d) (show k ≤ k+1 by omega)
    by_cases step : span s k d + 1 ≤ span s (k+1) d
    · obtain ⟨j,l,z,w⟩ := ih
      exact ⟨j,by omega,by omega⟩
    have off : ¬active s k d := by unfold active;unfold span at step;omega
    have idle : ¬active s k (opp d) := by unfold active;unfold span at step;omega
    have c := (double_strip off idle).2
    let T := univ.filter (fun i : D => i ≠ d ∧ i ≠ opp d ∧ bonus i ≠ (k:ℤ)%2)
    have sub : plus s k univ ⊆ T := by
      intro i m
      obtain ⟨l,r⟩ := range_step49.mp m
      have on' := (mem_filter.mp l).2
      exact mem_filter.mpr ⟨mem_univ _,fun e => off (e ▸ on'),fun e => idle (e ▸ on'),r⟩
    have size : T.card = 2 := by
      unfold T
      rcases (show (k:ℤ)%2=0 ∨ (k:ℤ)%2=1 by omega) with l|l <;>
        rw [l] <;> fin_cases d <;> decide
    have m := card_le_card sub
    have n := plus_mass s k univ
    have h := joint50 s k
    refine ⟨k+1,le_rfl,?_,by omega⟩
    unfold span at *
    omega

#print axioms thin50

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Stem50.lean

```lean
import Obstacle50
import Results40

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}

noncomputable def proxy50 (s : Strategy) (t : ℕ) : ℤ :=
  2*mass s t univ + 3

def Surplus50 (z : Strategy) (A : ℕ) : Prop :=
  ∀ k : ℕ, (∀ j < k, ¬splitAt z j) → splitAt z k → (A:ℤ) ≤ surplusH z k

theorem regime50 {A B : ℕ} (raw : Reached z 0) (op : Opening40 z B) (income : Surplus50 z A)
    (early : t ≤ 3*B) :
    (∀ j < t, ¬splitAt z j) ∨ (A:ℤ) ≤ surplusH z t ∨
      2*(t:ℤ)+B ≤ high z t := by
  classical
  by_cases dense : ∀ j < t, 3 ≤ (moves z j).card
  · by_cases ex : ∃ j < t, splitAt z j
    · let r := Nat.find ex
      obtain ⟨l,p⟩ : r < t ∧ splitAt z r := Nat.find_spec ex
      have pre : ∀ j < r, ¬splitAt z j := fun j a y => Nat.find_min ex a ⟨a.trans l,y⟩
      have q := income r pre p
      have g := high_three_window z r t l.le (fun j _ h => dense j h)
      unfold surplusH at q ⊢
      omega
    left
    exact fun j a h => ex ⟨j,a,h⟩
  have age : 99 ≤ t := by
    by_contra! low
    exact dense (fun j h => no_sparse99 op _ (h.trans low))
  have z' := (persistent40 (verified39 raw) op age (by omega)).resolve_left dense
  have b := z'.1
  unfold excess39 at b
  exact Or.inr (Or.inr (by omega))

theorem floor50 {B : ℕ} (raw : Reached z 0) (op : Opening40 z B) (early : t ≤ 3*B) (late : 17 ≤ t) :
    min (3*(t:ℤ)+18) (2*(t:ℤ)+B) ≤ high z t := by
  rcases regime50 raw op (A:=27) (fun _ pre sp => (boost39 raw pre sp).1)
      early with pre|p|q
  · have h := (q17 raw pre late).1
    unfold surplusH at h
    omega
  · unfold surplusH at p
    omega
  omega

/-- Even at the first short axis we retain a lower bound on its size. -/
theorem axis_floor50 {A B : ℕ} (raw : Reached z 0) (op : Opening40 z B)
    (income : Surplus50 z A) (early : u ≤ 3*B) (d : D) :
    (u:ℤ)+A ≤ 2*span z u d+3 ∨ (B:ℤ) ≤ 2*span z u d+3 ∨
    2*(u:ℤ)+12 ≤ 3*span z u d ∨ 2*(u:ℤ) ≤ 2*span z u d+3 := by
  obtain ⟨j,ju,h,b⟩ := thin50 z d u
  rcases regime50 raw op income (ju.trans early) with pre|p|q
  · by_cases late : 17 ≤ j
    · have r := (q17 raw pre late).2 d
      unfold bonus_width at r
      omega
    by_cases start : 2 ≤ j
    · have g := fast_growth raw pre start
      unfold surplusH at g
      omega
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · have : high z 0 = 0 := sum_eq_zero fun i _ => (peak_zero _ z).trans (origin_val i).2
      omega
    have := first_high z
    omega
  · unfold surplusH at p
    omega
  omega

#print axioms regime50
#print axioms axis_floor50

end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Witness50.lean

```lean
import Prior50
import Stem50
import Carry50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}

theorem stationary_proxy50 {B : ℕ} (seed : ∀ z : Strategy, Reached z 0 → Opening40 z B)
    (big : 6 ≤ B) (s : Strategy) (t : ℕ)
    (idle : (plus s t univ).card=0)
    (prior : ∀ k < t, 1 ≤ (plus s k univ).card) (early : t ≤ 3*B) :
    ∃ p : Strategy, Reached p 0 ∧ ∃ i : D, ∃ u v : ℕ, ∃ Z : ℤ, u ≤ v ∧ v ≤ t ∧
      span p u i ≤ 2*Z+1 ∧
      2*Z + (proxy50 p u - 3*u) + 4 ≤ u ∧
      (u:ℤ) + (proxy50 p u - 3*u) + 1 ≤ v ∧
      (proxy50 p v - 2*v) + 2*u ≤ 2*Z+2*v+3 ∧
      (proxy50 p v - 2*v) + u ≤ (t:ℤ) ∧
      ∀ r, u ≤ r → r ≤ v → 2*Z + (proxy50 p r - 3*r) + 4 ≤ u := by
  have k : 17 ≤ t := by
    by_contra! low
    have := progress17 s t low
    omega
  obtain ⟨p,σ,raw,opp',le⟩ := rotate_bound50 s t k
  have m (j : ℕ) (jt : j ≤ t) : mass p j univ ≤ mass s j univ := by
    unfold mass
    rw [←Equiv.sum_comp σ (M s j)]
    exact sum_le_sum (fun i _ => (le j jt i).1)
  have live' : 2*(t:ℤ) ≤ high s t := by
    have total := floor50 raw (seed p raw) early k
    have h := total_bound p t
    have g := m t le_rfl
    have w (i : D) : 2*M s t i - bonus i ≤ H s t i := short_step s t i
    have lower : 2*mass s t univ ≤ high s t + 3 := by
      have a := sum_le_sum (s:=(univ:Finset D)) (fun i _ => w i)
      rw [sum_sub_distrib,←mul_sum] at a
      have b : ∑ i : D, bonus i = 3 := by decide
      unfold mass high
      omega
    omega
  obtain ⟨d,u,v,Z,uv,vt,width,capital,delay,power,final,bank⟩ := clock_obstacle50 idle prior live'
  obtain ⟨e,rfl⟩ := σ.surjective d
  refine ⟨p,raw,e,u,v,Z,uv,vt,?_,?_⟩
  · have u₁ := (le u (uv.trans vt) e).1
    have u₂ := (le u (uv.trans vt) (opp e)).1
    rw [opp'] at u₂
    have t₁ := bonus_upper p u e
    have t₂ := bonus_upper p u (opp e)
    have sign : bonus e + bonus (opp e) = 1 := by fin_cases e <;> decide
    unfold span
    omega
  have u' := m u (uv.trans vt)
  have v' := m v vt
  unfold proxy50
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro r l g
  have b := bank r l g
  have a := m r (g.trans vt)
  omega

theorem split_needed50 (u : ℕ) (d : D) {Z : ℤ}
    (width : span z u d ≤ 2*Z+1) (gap : 2*Z+(proxy50 z u-3*u)+4 ≤ u) :
    ¬(∀ i < u, ¬splitAt z i) := by
  intro p
  have c := reserve_span z d (Nat.zero_le u) p
  have zero : high z 0 = 0 := sum_eq_zero fun i _ => (peak_zero _ z).trans (origin_val i).2
  have e := h_lo z 0 d
  have f := h_lo z 0 (opp d)
  have b := total_bound z u
  unfold proxy50 at gap
  unfold span at *
  omega

#print axioms stationary_proxy50

end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Dates50.lean

```lean
import Witness50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}

theorem post_split50 {A B : ℕ} (raw : Reached z 0) (op : Opening40 z B)
    (income : Surplus50 z A) (cap : t ≤ 3*B) (needed : ¬(∀ i < t, ¬splitAt z i)) :
    3*(t:ℤ)+A ≤ proxy50 z t ∨ 2*(t:ℤ)+B ≤ proxy50 z t := by
  have c := (regime50 raw op income cap).resolve_left needed
  have high' := total_bound z t
  unfold surplusH at c
  unfold proxy50
  omega


theorem tighten50 {A B : ℕ} {Z : ℤ} (raw : Reached z 0) (op : Opening40 z B)
    (income : Surplus50 z A) (cap : v ≤ 3*B) (needed : ¬(∀ i < u, ¬splitAt z i))
    (gap : ∀ r, u ≤ r → r ≤ v → 2*Z + (proxy50 z r - 3*r) + 4 ≤ u) :
    v ≤ u ∨ 2*Z+(A:ℤ)+6 ≤ u ∨ 2*Z+(B:ℤ)+5 ≤ 2*u := by
  by_cases le : u+1 ≤ v
  · have c := (regime50 raw op income (le.trans cap)).resolve_left
      (fun pre => needed (fun i l => pre i (by omega)))
    have x := gap u le_rfl (by omega)
    have y := gap (u+1) (by omega) le
    have j := joint50 z u
    unfold surplusH at c
    unfold proxy50 at x y
    omega
  omega

/-- Numeric consequences of the two-date obstruction, with A the
guaranteed surplus at the first split and B the guaranteed excess
after the first sparse turn. -/
theorem lag_horizon50 {Q R Z : ℤ} {A B : ℕ}
    (ia : 27 ≤ A) (op : 4*A+16 ≤ B) (odd : R%2=1)
    (gap : 2*Z+Q+4 ≤ (u:ℤ)) (later : (u:ℤ)+Q+1 ≤ v)
    (middle : R+2*u ≤ 2*Z+2*v+3) (last : R+u ≤ (t:ℤ))
    (shape : (u:ℤ)+A ≤ 4*Z+5 ∨ (B:ℤ) ≤ 4*Z+5 ∨
        2*(u:ℤ)+12 ≤ 6*Z+3 ∨ 2*(u:ℤ) ≤ 4*Z+5)
    (sharp : v ≤ u ∨ 2*Z+(A:ℤ)+6 ≤ u ∨ 2*Z+(B:ℤ)+5 ≤ 2*u)
    (atU : (A:ℤ) ≤ Q ∨ (B:ℤ) ≤ Q+u) (atV : (v:ℤ)+A ≤ R ∨ (B:ℤ) ≤ R) :
    3*A+8 ≤ u ∧ 4*A+9 ≤ v ∧ 3*A+8+min (2*(B/2)+1) (6*A+9) ≤ t := by
  have old : 3*A+8 ≤ u := by omega
  have pay : 4*(A:ℤ)+8 ≤ u+Q := by omega
  have sup : (min (2*(B/2)+1) (6*A+9) : ℕ) ≤ R := by omega
  omega

theorem stall_budget50 {A B : ℕ} (seed : ∀ z : Strategy, Reached z 0 → Opening40 z B)
    (rise : ∀ z : Strategy, Reached z 0 → Surplus50 z A)
    (ia : 27 ≤ A) (rel : 4*A+16 ≤ B)
    (idle : (plus s t univ).card=0) (prior : ∀ k < t, 1 ≤ (plus s k univ).card) :
    3*A+8+min (2*(B/2)+1) (6*A+9) ≤ t := by
  by_cases age : t ≤ 3*B
  · obtain ⟨p,raw,d,u,v,Z,uv,vt,width,gap,later,middle,last,bank⟩ :=
      stationary_proxy50 seed (by omega) s t idle prior age
    have op := seed p raw
    have step := rise p raw
    have test := split_needed50 u d width gap
    have atU := post_split50 raw op step (show u ≤ 3*B by omega) test
    have atV := post_split50 raw op step (show v ≤ 3*B by omega)
      (fun pre => test (fun j h => pre j (h.trans_le uv)))
    have w := axis_floor50 raw op step (uv.trans (vt.trans age)) d
    have odd : (proxy50 p v-2*v)%2 = 1 := by unfold proxy50; omega
    have sharp := tighten50 raw op step (vt.trans age) test bank
    exact (lag_horizon50 ia rel odd gap later middle last (by omega) sharp
      (by omega) (by omega)).2.2
  omega

/-- Uniform range growth from two lower bounds for normalized plays. -/
theorem progression50 {A B : ℕ} (seed : ∀ z : Strategy, Reached z 0 → Opening40 z B)
    (rise : ∀ z : Strategy, Reached z 0 → Surplus50 z A)
    (ia : 27 ≤ A) (rel : 4*A+16 ≤ B) (s : Strategy) (t : ℕ)
    (early : t < 3*A+8+min (2*(B/2)+1) (6*A+9)) : 1 ≤ (plus s t univ).card := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! small
    exact (not_le_of_gt early) (stall_budget50 seed rise ia rel (s:=s) (t:=t)
      (by omega) (fun k hk => ih k hk (hk.trans early)))

#print axioms progression50


end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Record50.lean

```lean
import Dates50
import Calendar52

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}


theorem income35 (z : Strategy) (initial : Reached z 0) : Surplus50 z 35 := by
  intro t pre sp
  obtain ⟨a,b,c,p⟩ := orient sp
  exact (prices52 initial p pre).2.2.2.2.2.2.1

/-- At least one ordinary coordinate limit advances on each of the first 278 turns. -/
theorem progress278 (s : Strategy) (t : ℕ) (early : t < 278) : 1 ≤ (plus s t univ).card :=
  progression50 (A:=35) (B:=165) (fun _ a => opening165 a) income35
    (by decide) (by decide) s t early

#print axioms progress278

end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Joint54.lean

```lean
import Dates50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}


/-- The two-date upper bound with the transverse heights retained exactly. -/
theorem other54 (s : Strategy) (d : D) (k : ℕ) :
    high s (k+1) + M s k d + M s k (opp d) + M s (k+1) d + M s (k+1) (opp d) ≤
      span s (k+1) d + mass s k univ + mass s (k+1) univ + 2 := by
  have h (i : D) : H s (k+1) i ≤ M s k i + M s (k+1) i + 1 - bonus i := by
    have p := bonus_upper s k i
    have q := bonus_upper s (k+1) i
    have r := height_change s k i
    omega
  have side : sides d (left d) (right d) := Or.inl ⟨rfl,rfl⟩
  have a := h (left d)
  have b := h (right d)
  have c := h (opp (left d))
  have e := h (opp (right d))
  have sign (i : D) : bonus i + bonus (opp i) = 1 := by fin_cases i <;> decide
  have p := sign (left d)
  have q := sign (right d)
  rw [side_high _ _ side,side_mass _ k side,side_mass _ (k+1) side]
  unfold span
  omega

/-- Witness date at which excess height must be small. -/
theorem thin54 (s : Strategy) (d : D) (u : ℕ) :
    ∃ j ≤ u, (u:ℤ)+high s j ≤ span s u d+2*(span s u d/2)+3*j+2 ∧
      (u:ℤ)+span s j d ≤ span s u d+j := by
  induction u with
  | zero =>
    have e : high s 0 = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).2
    have a := h_lo s 0 d
    have b := h_lo s 0 (opp d)
    refine ⟨0,le_rfl,?_⟩
    unfold span
    omega
  | succ k ih =>
    have a := height_mono s d (show k ≤ k+1 by omega)
    have b := height_mono s (opp d) (show k ≤ k+1 by omega)
    by_cases step : span s k d + 1 ≤ span s (k+1) d
    · obtain ⟨j,l,z,w⟩ := ih
      exact ⟨j,by omega,by omega⟩
    have off : ¬active s k d := by unfold active;unfold span at step;omega
    have idle : ¬active s k (opp d) := by unfold active;unfold span at step;omega
    obtain ⟨f,c⟩ := double_strip off idle
    let T := univ.filter (fun i : D => i ≠ d ∧ i ≠ opp d ∧ bonus i ≠ (k:ℤ)%2)
    have sub : plus s k univ ⊆ T := by
      intro i m
      obtain ⟨l,r⟩ := range_step49.mp m
      have on' := (mem_filter.mp l).2
      exact mem_filter.mpr ⟨mem_univ _,fun e => off (e ▸ on'),fun e => idle (e ▸ on'),r⟩
    have size : T.card = 2 := by
      unfold T
      rcases (show (k:ℤ)%2=0 ∨ (k:ℤ)%2=1 by omega) with l|l <;>
        rw [l] <;> fin_cases d <;> decide
    have m := card_le_card sub
    have n := plus_mass s k univ
    have h := other54 s d k
    rw [stationary off,stationary idle] at h
    have round : mass s k univ ≤ (k:ℤ) + M s k d + M s k (opp d) + span s k d/2 := by omega
    refine ⟨k+1,le_rfl,?_,by omega⟩
    unfold span at *
    omega

#print axioms thin54

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Axis54.lean

```lean
import Joint54
import Surplus54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}


theorem axis_floor54 {A B : ℕ} {Z : ℤ} (raw : Reached z 0) (op : Opening40 z B)
    (income : Surplus50 z A) (early : u ≤ 3*B) (d : D) (width : span z u d ≤ 2*Z+1) :
    (u:ℤ)+A ≤ 4*Z+3 ∨ (B:ℤ) ≤ 4*Z+3 ∨
    2*(u:ℤ)+14 ≤ 6*Z ∨ (u:ℤ) ≤ 2*Z+17 := by
  obtain ⟨j,ju,h,b⟩ := thin54 z d u
  have aux : (u:ℤ)+high z j ≤ 4*Z+3*j+3 := by omega
  rcases regime50 raw op income (ju.trans early) with pre|p|q
  · by_cases late : 17 ≤ j
    · have r := (q17 raw pre late).2 d
      unfold bonus_width at r
      omega
    have x := h_lo z j d
    have y := h_lo z j (opp d)
    unfold span at b width
    omega
  · unfold surplusH at p
    omega
  omega

theorem sharp_start54 {Q Z : ℤ} {A B : ℕ}
    (ia : 27 ≤ A) (op : 4*A+16 ≤ B)
    (later : (u:ℤ)+Q+1 ≤ v)
    (shape : (u:ℤ)+A ≤ 4*Z+3 ∨ (B:ℤ) ≤ 4*Z+3 ∨
        2*(u:ℤ)+14 ≤ 6*Z ∨ (u:ℤ) ≤ 2*Z+17)
    (sharp : v ≤ u ∨ 2*Z+(A:ℤ)+6 ≤ u ∨ 2*Z+(B:ℤ)+5 ≤ 2*u)
    (atU : (A:ℤ) ≤ Q ∨ (B:ℤ) ≤ Q+u) : 3*A+10 ≤ u := by
  omega

theorem income36 (z : Strategy) (initial : Reached z 0) : Surplus50 z 36 :=
  fun _ pre sp => surplus54 initial pre sp

#print axioms sharp_start54
#print axioms income36


end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Record54.lean

```lean
import Axis54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}


theorem stall_budget54 {A B : ℕ} (seed : ∀ z : Strategy, Reached z 0 → Opening40 z B)
    (rise : ∀ z : Strategy, Reached z 0 → Surplus50 z A)
    (ia : 27 ≤ A) (rel : 4*A+16 ≤ B)
    (idle : (plus s t univ).card=0) (prior : ∀ k < t, 1 ≤ (plus s k univ).card) :
    3*A+10+min (2*(B/2)+1) (6*A+11) ≤ t := by
  by_cases age : t ≤ 3*B
  · obtain ⟨p,raw,d,u,v,Z,uv,vt,width,gap,later,middle,last,bank⟩ :=
      stationary_proxy50 seed (by omega) s t idle prior age
    have op := seed p raw
    have step := rise p raw
    have test := split_needed50 u d width gap
    have atU := post_split50 raw op step (show u ≤ 3*B by omega) test
    have atV := post_split50 raw op step (show v ≤ 3*B by omega)
      (fun pre => test (fun j h => pre j (h.trans_le uv)))
    have w := axis_floor54 raw op step (uv.trans (vt.trans age)) d width
    have odd : (proxy50 p v-2*v)%2 = 1 := by unfold proxy50; omega
    have sharp := tighten50 raw op step (vt.trans age) test bank
    have old := sharp_start54 ia rel later w sharp (by omega)
    have pay : 4*(A:ℤ)+10 ≤ proxy50 p u - 2*u := by omega
    omega
  omega

theorem progression54 {A B : ℕ} (seed : ∀ z : Strategy, Reached z 0 → Opening40 z B)
    (rise : ∀ z : Strategy, Reached z 0 → Surplus50 z A)
    (ia : 27 ≤ A) (rel : 4*A+16 ≤ B) (s : Strategy) (t : ℕ)
    (early : t < 3*A+10+min (2*(B/2)+1) (6*A+11)) : 1 ≤ (plus s t univ).card := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! small
    exact (not_le_of_gt early) (stall_budget54 seed rise ia rel (s:=s) (t:=t)
      (by omega) (fun k hk => ih k hk (hk.trans early)))

theorem progress283 (s : Strategy) (t : ℕ) (early : t < 283) :
    1 ≤ (plus s t univ).card :=
  progression54 (A:=36) (B:=165) (fun _ a => opening165 a) income36
    (by decide) (by decide) s t early

#print axioms progress283


end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Window55.lean

```lean
import Orbit50
import FarPlus39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}


/-- Select one inactive step per direction in A. The entire credit
of the original set survives when the directions are removed in
order of those steps. The dates can coincide. -/
theorem history_window55 (s : Strategy) (A S : Finset D) (f : D → ℕ)
    (rt : r ≤ t) (apart : ∀ i ∈ A, i ∉ S)
    (spec : ∀ i ∈ A, r ≤ f i ∧ f i ≤ t ∧ ¬active s (f i) i) :
    credit s r (A ∪ S) + ∑ i ∈ A, M s (f i) i ≤ credit s t S := by
  classical
  induction A using Finset.strongInductionOn generalizing t S with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with e|h
    · rw [e,sum_empty,add_zero,empty_union]
      exact credit_mono s S rt
    obtain ⟨i,mi,big⟩ := exists_max_image A f h
    obtain ⟨base,lt,off⟩ := spec i mi
    have out := apart i mi
    have p := ih (A.erase i) (erase_ssubset mi) (S:=insert i S) base (by
      intro j e m
      exact (mem_insert.mp m).elim (mem_erase.mp e).1 (apart j (mem_erase.mp e).2))
      (by
        intro j e
        have u := (mem_erase.mp e).2
        exact ⟨(spec j u).1,big j u,(spec j u).2.2⟩)
    have eq : front s (f i) S = front s (f i) (insert i S) := by
      apply restricted (subset_insert _ _)
      intro j m a
      exact (mem_insert.mp m).resolve_left (fun g => off (g ▸ a))
    have un : A.erase i ∪ insert i S = A ∪ S := by
      ext j
      by_cases same : j=i
      · simp [same,mi]
      simp [same]
    rw [un] at p
    apply le_trans _ (show credit s (f i) S ≤ credit s t S from credit_mono s S lt)
    rw [←add_sum_erase A _ mi]
    unfold credit mass at p ⊢
    rw [←eq,sum_insert out] at p
    omega

theorem window_cost55 (s : Strategy) (A : Finset D) (f : D → ℕ)
    (rt : r ≤ t) (spec : ∀ i ∈ A, r ≤ f i ∧ f i ≤ t ∧ ¬active s (f i) i) :
    credit s r A + ∑ i ∈ A, M s (f i) i ≤ (seen s t).card := by
  have p := history_window55 s A ∅ f rt (by simp) spec
  rw [union_empty] at p
  have z : credit s t ∅ = (seen s t).card := by simp [credit,mass,front]
  rwa [z] at p

#print axioms window_cost55

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Age55.lean

```lean
import Window55

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}


/-- Charge the last occurrences in the interval [r,t). -/
theorem recent55 (s : Strategy) (A : Finset D) (rt : r < t)
    (halt : ∀ i ∈ A, r < lastIdle s t i) :
    credit s r A + ∑ i ∈ A, paid s t i ≤ (t:ℤ) := by
  let f (i : D) := lastIdle s t i - 1
  have last (i : D) (e : i ∈ A) : r ≤ f i ∧ f i ≤ t-1 ∧ ¬active s (f i) i ∧
      M s (f i) i = paid s t i := by
    have pos := halt i e
    have e' := (idle_bounds s t i).1
    obtain ⟨k,eq,off⟩ := last_idle_step39 s t i (by omega)
    have val := (idle_bounds s t i).2.1
    rw [eq,stationary off] at val
    rw [show f i = k by unfold f;omega]
    exact ⟨by omega,by omega,off,val⟩
  have p := window_cost55 s A f (r:=r) (t:=t-1) (by omega)
    (fun i m => ⟨(last i m).1,(last i m).2.1,(last i m).2.2.1⟩)
  have q := seen_le s (t-1)
  rw [sum_congr rfl (fun i m => (last i m).2.2.2)] at p
  exact p.trans (by omega)

noncomputable def retired55 (s : Strategy) (t : ℕ) : Finset D :=
  univ.filter (fun i => 0 < lastIdle s t i)

/-- All six stored maxima are covered by the first t guards, after
subtracting the initial credit of directions with an inactive step. -/
theorem global_paid55 (s : Strategy) (t : ℕ) (pos : 0 < t) :
    credit s 0 (retired55 s t) + ∑ i : D, paid s t i ≤ (t:ℤ) := by
  have p := recent55 s (retired55 s t) pos (fun _ e => (mem_filter.mp e).2)
  have sub : ∑ i ∈ retired55 s t, paid s t i = ∑ i : D, paid s t i := by
    apply sum_subset (subset_univ _)
    intro i m n
    have z : lastIdle s t i = 0 := Nat.eq_zero_of_not_pos (fun h => n (mem_filter.mpr ⟨m,h⟩))
    rw [←(idle_bounds s t i).2.1,z]
    exact (peak_zero _ s).trans (origin_val _).1
  rwa [sub] at p

theorem six_age55 (s : Strategy) (t : ℕ) :
    high s t + ∑ i : D, (lastIdle s t i:ℤ) ≤ 2*(∑ i : D, paid s t i) + 6*t + 3 := by
  have q := sum_le_sum (s:=univ) (fun i _ => span_upper50 s t i)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum] at q
  have a : ∑ i : D, bonus i = 3 := by decide
  have b : (univ:Finset D).card = 6 := by decide
  simp only [sum_const,b,nsmul_eq_mul] at q
  unfold high
  omega

theorem repeated55 (s : Strategy) (rt : r < t) (halt : ∀ i, r < lastIdle s t i) :
    high s t + (∑ i : D, (lastIdle s t i:ℤ)) + 2*credit s r univ ≤ 8*t + 3 := by
  have h := recent55 s univ rt (fun i _ => halt i)
  have p := six_age55 s t
  omega

#print axioms global_paid55
#print axioms repeated55

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Run55.lean

```lean
import Age55

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}


/-- Number of immediately preceding advances by each direction
advancing on step t, summed over those directions. -/
noncomputable def ages55 (s : Strategy) (t : ℕ) : ℤ :=
  ∑ i ∈ moves s t, ((t:ℤ) - lastIdle s (t+1) i)

theorem fresh_moves55 : d ∈ moves s t ↔ lastIdle s (t+1) d ≤ t := by
  have a := (idle_bounds s (t+1) d).1
  constructor
  · intro m
    by_contra! later
    obtain ⟨i,e,off⟩ := last_idle_step39 s (t+1) d (by omega)
    exact off (by rw [show i=t by omega];exact (mem_filter.mp m).2)
  intro h
  exact mem_filter.mpr ⟨mem_univ _,(idle_bounds s (t+1) d).2.2 t h (Nat.lt_succ_self t)⟩

theorem age_sum55 (s : Strategy) (t : ℕ) :
    ages55 s t + (moves s t).card + (∑ i : D, (lastIdle s (t+1) i:ℤ)) = 6*((t:ℤ)+1) := by
  have e : (∑ i ∈ moves s t, ((t:ℤ) - lastIdle s (t+1) i + 1)) =
      ∑ i : D, ((t:ℤ) + 1 - lastIdle s (t+1) i) := by
    apply Eq.trans _ (sum_subset (subset_univ (moves s t)) ?_)
    · exact sum_congr rfl (fun _ _ => by omega)
    intro i _ off
    have a := (idle_bounds s (t+1) i).1
    rw [fresh_moves55] at off
    omega
  rw [sum_add_distrib,sum_sub_distrib (s:=univ)] at e
  have n : (univ:Finset D).card = 6 := by decide
  simp only [sum_const,n,nsmul_eq_mul] at e
  unfold ages55
  omega

/-- If the current directions have too little prior movement for the
available credit, one of them has been advancing throughout [r,t]. -/
theorem window_ages55 (s : Strategy) (rt : r ≤ t) :
    min ((t:ℤ)-r) (high s t - 2*t + 2*credit s r univ - 5) ≤ ages55 s t := by
  by_cases halt : ∀ i, r < lastIdle s (t+1) i
  · have e := repeated55 s (show r < t+1 by omega) halt
    have a := age_sum55 s t
    have b := high_step s t
    omega
  push Not at halt
  obtain ⟨i,l⟩ := halt
  have m : i ∈ moves s t := fresh_moves55.mpr (l.trans rt)
  have q : (t:ℤ) - lastIdle s (t+1) i ≤ ages55 s t := by
    unfold ages55
    apply single_le_sum (f:=fun j => (t:ℤ)-lastIdle s (t+1) j) _ m
    intro j g
    have := fresh_moves55.mp g
    omega
  omega

theorem age_bound55 (s : Strategy) (t : ℕ) :
    min (t:ℤ) (high s t - 2*t + 1) ≤ ages55 s t := by
  have h := window_ages55 s (Nat.zero_le t)
  have g := first_credit s
  omega

#print axioms age_bound55
#print axioms window_ages55

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Banner55.lean

```lean
import Run55
import Stem50
import Calendar52

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}


theorem lower55 (s : Strategy) (t : ℕ) :
    2*mass s t univ ≤ high s t + 3 := by
  have u (i : D) : 2*M s t i - bonus i ≤ H s t i := short_step s t i
  have a := sum_le_sum (s:=(univ:Finset D)) (fun i _ => u i)
  rw [sum_sub_distrib,←mul_sum] at a
  have b : ∑ i : D, bonus i = 3 := by decide
  unfold mass high
  omega

theorem prefix_ages55 {B : ℕ} (seed : ∀ z : Strategy, Reached z 0 → Opening40 z B)
    (s : Strategy) (t : ℕ) (early : t ≤ 3*B) :
    min (t:ℤ) ((B:ℤ)-5) ≤ ages55 s t := by
  have b := age_bound55 s t
  by_cases late : 17 ≤ t
  · obtain ⟨z,raw,h⟩ := transfer50 s t late
    have e := floor50 raw (seed _ raw) early late
    have m := (h t le_rfl).2.1
    omega
  have g := first50 s t (by omega)
  have m := lower55 s t
  unfold need at g
  by_cases zero : t=0
  · subst t
    have z : high s 0 = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).2
    omega
  by_cases one : t=1
  · subst t
    have := first_high s
    omega
  omega

theorem sustained_ages55 {B : ℕ} (seed : ∀ z : Strategy, Reached z 0 → Opening40 z B)
    (big : 99 ≤ B) (s : Strategy) (t : ℕ)
    (prior : ∀ k, B-19 ≤ k → k < t → 1 ≤ (plus s k univ).card) :
    min (t:ℤ) (2*((B-1)/2:ℕ)-2 : ℤ) ≤ ages55 s t := by
  by_cases lt : t ≤ B-18
  · have := prefix_ages55 seed s t (by omega)
    omega
  let u := B-18
  have age : 17 ≤ u := by unfold u;omega
  obtain ⟨z,raw,h⟩ := transfer50 s u age
  have e := floor50 raw (seed _ raw) (show u ≤ 3*B by unfold u;omega) age
  have joint := joint50 z (u-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at joint
  have l := (h (u-1) (by omega)).1
  have m := (h u le_rfl).1
  have old := plus_mass s (u-1) univ
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at old
  have p := prior (u-1) (by unfold u;omega) (by unfold u;omega)
  have run (j : ℕ) (start : u ≤ j) (stop : j ≤ t) :
      mass s u univ + j ≤ mass s j univ + u := by
    induction j,start using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      have x := ih (by omega)
      have y := plus_mass s i univ
      have a := prior i (by unfold u at *;omega) (by omega)
      omega
  have late := run t (by unfold u;omega) le_rfl
  have bound := age_bound55 s t
  have lower := lower55 s t
  unfold u at *
  omega

theorem ages495 (s : Strategy) (t : ℕ) (early : t ≤ 495) :
    min (t:ℤ) 160 ≤ ages55 s t :=
  prefix_ages55 (B:=165) (fun _ h => opening165 h) s t early

theorem ages162 (s : Strategy) (t : ℕ)
    (prior : ∀ k, 146 ≤ k → k < t → 1 ≤ (plus s k univ).card) :
    min (t:ℤ) 162 ≤ ages55 s t :=
  sustained_ages55 (B:=165) (fun _ h => opening165 h) (by decide) s t prior

#print axioms ages495
#print axioms ages162

end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Flip55.lean

```lean
import Prior50
import Record50

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w : ℕ} {a b c d : D}

theorem between55 (h : roots50 s t a b c) (vt : v ≤ t)
    (prior : ∀ k, v ≤ k → k < t → (k:ℤ)%2 = (t:ℤ)%2 → 1 ≤ (plus s k univ).card) :
    2*still50 s v a b c + t ≤ 2*still50 s t a b c + v + ((t:ℤ)-v)%2 := by
  let P : Finset D := {opp a,b,c}
  have claim (k : ℕ) (lo : v ≤ k) (hi : k ≤ t) :
      2*mass s v P+k+((t:ℤ)-k)%2 ≤ 2*mass s k P+v+((t:ℤ)-v)%2 := by
    induction k, lo using Nat.le_induction with
    | base => exact le_rfl
    | succ k lo' ih =>
      have e := ih (by omega)
      have g := plus_mass s k P
      by_cases par : (k:ℤ)%2=(t:ℤ)%2
      · obtain ⟨i,hi'⟩ := card_pos.mp (prior k lo' hi par)
        have diff := (range_step49.mp hi').2
        have side : ∀ i : D, bonus i ≠ bonus a → i ∈ P := by
          unfold P
          rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
        have m : i ∈ plus s k P := mem_filter.mpr
          ⟨side i (by have := h.2.1;omega),(mem_filter.mp hi').2⟩
        have n := card_pos.mpr ⟨i,m⟩
        omega
      omega
  have z := claim t vt le_rfl
  obtain ⟨_,_,_,ab,ac,bc,_⟩ := opposite50 h.1
  simp [P,mass,ab,ac,bc] at z
  unfold still50
  omega


/-- Two stalls of opposite parity require a gap of at least
twice the earlier total width, minus twice its date, plus three. -/
theorem flip55 (s : Strategy) (p t : ℕ) (pt : p < t)
    (left' : (plus s p univ).card=0) (right' : (plus s t univ).card=0)
    (different : (p:ℤ)%2 ≠ (t:ℤ)%2) :
    2*mass s p univ + 3 ≤ (t:ℤ)+p := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    obtain ⟨a,b,c,h⟩ := roots_exist50 s t
    have clear (k : ℕ) (pk : p ≤ k) (kt : k < t) (eq : (k:ℤ)%2=(t:ℤ)%2) :
        1 ≤ (plus s k univ).card ∨ 2*mass s p univ + 3 ≤ (t:ℤ)+p := by
      by_cases idle : (plus s k univ).card=0
      · have old := ih k kt (by omega) idle (by omega)
        omega
      omega
    by_contra! small
    have gain := between55 h pt.le
      (fun k pk kt eq => (clear k pk kt eq).resolve_right (not_le_of_gt small))
    have earlier (d : D) (col : bonus d=bonus a) : M s p d ≤ paid s t d := by
      have off : ¬active s p d := by
        intro g
        have x := no_gain49 left' g
        have y := h.2.1
        omega
      have e : p ≤ pause s t d := le_max' _ p (mem_insert_of_mem
        (mem_filter.mpr ⟨mem_range.mpr pt,off⟩))
      exact peak_mono _ _ e
    have x := earlier a rfl
    have y := earlier (opp b) (sign_pattern h.1).2.2.2.1
    have z := earlier (opp c) (sign_pattern h.1).2.2.2.2.1
    have cost := cap_sum50 h right'
    rw [side_mass s p h.1] at small
    unfold bill50 still50 at *
    omega

#print axioms flip55

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Phase55.lean

```lean
import Flip55
import Record54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}


theorem phase55 (s : Strategy) (p t : ℕ) (pt : p < t)
    (left' : (plus s p univ).card=0) (right' : (plus s t univ).card=0)
    (different : (p:ℤ)%2 ≠ (t:ℤ)%2) :
    283 ≤ p ∧ p+167 ≤ t ∨ 495 ≤ p ∧ 1155 ≤ p+t := by
  have start : 283 ≤ p := by
    by_contra! e
    have := progress283 s p e
    omega
  let k := min (p+1) 495
  have late : 17 ≤ k := by unfold k;omega
  have early : k ≤ 3*165 := by unfold k;omega
  obtain ⟨z,raw,h⟩ := transfer50 s k late
  have e := floor50 raw (opening165 raw) early late
  have g := (h k le_rfl).1
  have w := total_bound z k
  have x := plus_mass s p univ
  have m : mass s k univ ≤ mass s (p+1) univ := by
    unfold mass
    exact sum_le_sum (fun i _ => peak_mono _ _ (show k ≤ p+1 by unfold k;omega))
  have charge := flip55 s p t pt left' right' different
  unfold k at *
  omega

theorem one_color449 (s : Strategy) (p t : ℕ) (pt : p ≤ t) (early : t ≤ 449)
    (left' : (plus s p univ).card=0) (right' : (plus s t univ).card=0) :
    (p:ℤ)%2 = (t:ℤ)%2 := by
  by_contra diff
  have z := phase55 s p t (by omega) left' right' diff
  omega

/-- At most one parity change in the chronological list of stationary
ordinary-width steps through date 577. -/
theorem one_switch577 (s : Strategy) (p q t : ℕ) (pq : p < q) (qt : q < t) (early : t ≤ 577)
    (first : (plus s p univ).card=0) (second : (plus s q univ).card=0)
    (third : (plus s t univ).card=0) :
    (p:ℤ)%2 = (q:ℤ)%2 ∨ (q:ℤ)%2 = (t:ℤ)%2 := by
  by_contra! diff
  have k := phase55 s p q pq first second diff.1
  have w := phase55 s q t qt second third diff.2
  omega

#print axioms phase55
#print axioms one_color449
#print axioms one_switch577

end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Tail55.lean

```lean
import Phase55

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {n t r u v w : ℕ} {a b c d : D}


/-- While the preceding mass estimate excludes two successive stalls,
each pair of steps contributes at least one ordinary gain. -/
theorem tail_gain55 (s : Strategy) (n : ℕ) (late : 495 ≤ n) (early : n < 660) :
    (n:ℤ)+657 ≤ 2*mass s n univ + (if (plus s n univ).card=0 then 0 else 1) := by
  induction n, late using Nat.le_induction with
  | base =>
    obtain ⟨z,raw,h⟩ := transfer50 s 495 (by decide)
    have e := floor50 raw (opening165 raw) (by decide : 495 ≤ 3*165) (by decide)
    have g := (h 495 le_rfl).1
    have w := total_bound z 495
    split <;> omega
  | succ k _ ih =>
    have p := ih (by omega)
    have x := plus_mass s k univ
    by_cases left' : (plus s k univ).card=0
    · by_cases right' : (plus s (k+1) univ).card=0
      · have charge := flip55 s k (k+1) (by omega) left' right' (by omega)
        rw [if_pos left'] at p
        omega
      rw [if_pos left'] at p
      rw [if_neg right']
      omega
    rw [if_neg left'] at p
    split <;> omega

theorem phase660 (s : Strategy) (p t : ℕ) (pt : p < t)
    (left' : (plus s p univ).card=0) (right' : (plus s t univ).card=0)
    (different : (p:ℤ)%2 ≠ (t:ℤ)%2) :
    (283 ≤ p ∧ p+167 ≤ t) ∨ 660 ≤ t := by
  rcases phase55 s p t pt left' right' different with x|h
  · exact Or.inl x
  right
  by_contra! low
  have m := tail_gain55 s p h.1 (by omega)
  rw [if_pos left'] at m
  have charge := flip55 s p t pt left' right' different
  omega

theorem one_switch616 (s : Strategy) (p q t : ℕ) (pq : p < q) (qt : q < t) (early : t ≤ 616)
    (first : (plus s p univ).card=0) (second : (plus s q univ).card=0)
    (third : (plus s t univ).card=0) :
    (p:ℤ)%2 = (q:ℤ)%2 ∨ (q:ℤ)%2 = (t:ℤ)%2 := by
  by_contra! diff
  have k := phase660 s p q pq first second diff.1
  have w := phase660 s q t qt second third diff.2
  omega

theorem two_gain659 (s : Strategy) (t : ℕ) (early : t < 659) :
    mass s t univ + 1 ≤ mass s (t+2) univ := by
  have h := plus_mass s t univ
  have k := plus_mass s (t+1) univ
  change mass s (t+2) univ = mass s (t+1) univ + (plus s (t+1) univ).card at k
  by_contra! low
  have q := phase660 s t (t+1) (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms phase660
#print axioms one_switch616
#print axioms two_gain659

end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```

## Scale57.lean

```lean
import Tail55
import Banner55
import Bank54

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Deadlines Front
variable {s z : Strategy} {t : ℕ}

/-- The paired count on the representative improves the proxy even at equality. -/
theorem progress285 (s : Strategy) (t : ℕ) (early : t < 285) :
    1 ≤ (plus s t univ).card := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! small
    have idle : (plus s t univ).card = 0 := by omega
    have prior (k : ℕ) (hk : k < t) := ih k hk (hk.trans early)
    have seed : ∀ z : Strategy, Reached z 0 → Opening40 z 165 := fun _ r => opening165 r
    have age : t ≤ 3*165 := by omega
    obtain ⟨p,raw,d,u,v,Z,uv,vt,width,gap,later,middle,last,bank⟩ :=
      stationary_proxy50 seed (by omega) s t idle prior age
    have op := seed p raw
    have step := income36 p raw
    have test := split_needed50 u d width gap
    have atU := post_split50 raw op step (show u ≤ 3*165 by omega) test
    have w := axis_floor54 raw op step (uv.trans (vt.trans age)) d width
    have sharp := tighten50 raw op step (vt.trans age) test bank
    have old := sharp_start54 (by decide : 27 ≤ 36) (by decide : 4*36+16 ≤ 165)
      later w sharp (by omega)
    have pay : 154 ≤ proxy50 p u - 2*u := by omega
    have next := high_count54 raw (verified39 raw) op (j:=v)
      (by omega) (by omega) (by omega)
    unfold need at next
    unfold proxy50 at *
    omega

theorem remain57 (init : Reached z 0) (lo : 514 ≤ t) (hi : t ≤ 680) :
    (t:ℤ)+679 ≤ high z t := by
  induction t,lo using Nat.le_induction with
  | base =>
    have h := steady54 init (verified39 init) (opening165 init) (n:=514) (by decide) le_rfl
    unfold excess39 at h
    omega
  | succ j le ih =>
    have p := ih (by omega)
    have a := (advance_quota (s:=z) (n:=j) (q:=1) (by omega) le_rfl).2
    omega

theorem phase680 (s : Strategy) (p t : ℕ) (pt : p < t)
    (left' : (plus s p univ).card=0) (right' : (plus s t univ).card=0)
    (different : (p:ℤ)%2 ≠ (t:ℤ)%2) :
    (285 ≤ p ∧ p+169 ≤ t) ∨ 680 ≤ t := by
  by_cases late : 680 ≤ t
  · exact Or.inr late
  have start : 285 ≤ p := by
    by_contra! e
    have := progress285 s p e
    omega
  have bill := flip55 s p t pt left' right' different
  obtain ⟨z,init,h⟩ := transfer50 s (p+1) (by omega)
  have w := (h (p+1) le_rfl).1
  have same := plus_mass s p univ
  by_cases small : p+1 ≤ 513
  · have a := high_count54 init (verified39 init) (opening165 init)
      (j:=p+1) (by omega) (by omega) small
    unfold need at a
    omega
  have g := remain57 init (t:=p+1) (by omega) (by omega)
  have x := total_bound z (p+1)
  omega

theorem one_color453 (s : Strategy) (p t : ℕ) (pt : p ≤ t) (early : t ≤ 453)
    (left' : (plus s p univ).card=0) (right' : (plus s t univ).card=0) :
    (p:ℤ)%2 = (t:ℤ)%2 := by
  by_contra diff
  have z := phase680 s p t (by omega) left' right' diff
  omega

#print axioms progress285
#print axioms one_color453
theorem one_switch622 (s : Strategy) (p q t : ℕ) (pq : p < q) (qt : q < t) (early : t ≤ 622)
    (first : (plus s p univ).card=0) (second : (plus s q univ).card=0)
    (third : (plus s t univ).card=0) :
    (p:ℤ)%2 = (q:ℤ)%2 ∨ (q:ℤ)%2 = (t:ℤ)%2 := by
  by_contra! diff
  have k := phase680 s p q pq first second diff.1
  have w := phase680 s q t qt second third diff.2
  omega

theorem two_gain679 (s : Strategy) (t : ℕ) (early : t < 679) :
    mass s t univ + 1 ≤ mass s (t+2) univ := by
  have h := plus_mass s t univ
  have k := plus_mass s (t+1) univ
  change mass s (t+2) univ = mass s (t+1) univ + (plus s (t+1) univ).card at k
  by_contra! low
  have q := phase680 s t (t+1) (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms phase680
#print axioms one_switch622
#print axioms two_gain679

end Bio.hexagonal_grid_firefighter_one_per_turn.Align
```
