# How a first deficit must arise

For the model use [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). One origin burns at date zero. Each turn protects at most one site before the simultaneous spread. Wasted requests and advance placements are allowed. Date $t$ precedes turn $t+1$.

The main result `containment_trace65` gives a necessary sequence of ordinary gains for any strategy achieving containment. It involves an earlier crossing, a final loss of surplus, and a final string of pairs. Every intervening pair of steps of type 3,1 costs at least eight dates in the resulting time bound. Credit measures the total front size plus exposed protections minus the sum of the six ordinary maxima.

We first give the single-step bounds used to limit the sequence. Each sign strictly exceeds five-sixths of its positive target until a first deficit. When global credit is still three the lower bound improves to six-sevenths up to an additive parity correction. These are bounds on the two groups separately. Their sum does not by itself exclude a first deficit.

# The cost of a singleton gain

`Singleton63` imports `Cross61` and `Joint39`. `Lock63` imports `Singleton63` and `Central61`. All names below are in `Front`.

## Conventions

Date p refers to the transition from p to p+1. Write M_i(p) for the maximum of the signed ordinary coordinate i, U(p) for the sum of all six maxima, and g(p) = U(p) − 2p. At each date only one sign is eligible for ordinary gains. For the sign eligible at dates congruent to r modulo 2, write X_r(k) for the sum of its three maxima at k. Its target T_r(k) is twice the number of eligible dates strictly before k. The two targets sum to 2k. Write w_r(k) = T_r(k) − X_r(k).

The six adjusted heights H may also advance without an ordinary gain. L_i(p) = lastIdle(s,p,i) denotes the start of the final uninterrupted run of adjusted advances up to p. It is zero if no interruptions occurred. Write P_i(p) = M_i(L_i(p)).

## A singleton needs a long run

Suppose the ordinary gain at p occurs only in direction i. Put X = X_p(p), Y = U(p) − X and w = w_p(p). All other adjusted advances come from the opposite sign. After removing i, `paid_need` forces the front of this opposite sign to have at least U(p)+2−p−M_i(p)+P_i(p) points. The three separate front capacities sum to at most 2X+2+3(p mod 2)−Y, because each of the three maxima of the gaining sign occurs twice in the sum of neighboring maxima and only i gains. This argument permits empty fronts as well. Combining the estimates gives `singleton63`,

    2g(p) + 3w ≤ M_i(p) − P_i(p).

The active parity of i and its adjusted height run give `streak63`,

    L_i(p) + 4g(p) + 6w ≤ p.

Neither inequality assumes a first deficit. At a crossing with w = 0 and g ≥ 1 the run has length at least four. At a subsequent singleton of this sign with w ≥ 1 before the final pair the run has length at least ten. A different earlier singleton of this sign interrupts the run, so the separation in dates is at least twelve by parity (`change63`).

## A uniform estimate for both signs

Suppose U(k) ≥ 2k for k < t+2. Then `sign_floor63` gives

    6 X_r(k) ≥ 5 T_r(k)     for every r and k ≤ t+1.

Induct on k. Dates on which the sign is ineligible leave both sides unchanged. The empty gain case contradicts `width_ceiling49`, and two or more gains preserve the estimate. On a singleton date p the next total requires g(p) ≥ 1, hence 6w ≤ p−4. After the singleton the deficit increases by one. Thus 6(w+1) ≤ p+2, and evenness gives 6(w+1) ≤ p+2−(p mod 2), precisely the new target.

## Locking a wing at a centered pair

In `Fork60 s t a b c d`, the gain at t is the pair b,c, at t+1 it is the singleton a, and the third direction of the pair's sign is d. Write n = t+1. Suppose again U(k) ≥ 2k for k < t+2 and take any earlier singleton i at p < t of the pair's sign. Then `lock63` shows that either i is one of b,c and advances in adjusted height at every date p through t+1, or both inequalities hold,

    L_a(t+2) + 6 + 2p − 2w_t(p) ≤ n,
    3 L_a(t+2) + 22 + 5p + L_i(p) ≤ 3n.

Indeed, a wing already advancing continuously from p must be the unique ordinary gainer there. In the other case both wings' maxima at p+1 are covered by their P costs at t+2, and the third maximum is bounded by M_d(n). The earlier central bill then gives the first inequality. Applying `streak63` and g(p) ≥ 1 gives the second. At a crossing w_t(p) = 0, so `cross_lock63` requires L_a(t+2)+2p+6 ≤ n whenever a wing does not persist from that crossing.

These are necessary conditions. They do not exclude all centered pairs or prove the full containment conjecture.

# Accounting for every singleton and its two neighbouring directions

At date $p$, suppose the next ordinary gain is a singleton in
direction $b$. Let $X$ denote the sign eligible on this transition,
$Y$ the opposite sign. Write $X(p)$ and $Y(p)$ for the sums of
the three ordinary maxima of each sign, $T_X(p)$ for twice the number
of earlier transitions eligible for $X$, and define

$$
    s=X(p)+Y(p)-2p,\qquad l=T_X(p)-X(p).
$$

Write $B_b=M_b+M_{\bar b}$, $C$ for the full credit at date $p$,
$u=p+1-\#\mathrm{seen}(p)$, and $P_b$ for the maximum of $b$ at
its last idle date through $p$. The two neighbours of $b$ have
sign $Y$. Let $D$ be the total number of missed opportunities
of these two directions through date $p$, counting both when
neither gains. It equals $T_Y(p)-M_{\rm left}-M_{\rm right}$.

## A four-strip identity

Every signed mover lies among $b$, its neighbours, and its opposite.
Assign each front point to one of their strips by `strip_cover62`.
The strip for direction $i$ has room

$$
    R_i=M_{\mathrm{left}(i)}+M_{\mathrm{right}(i)}+\beta_i-M_i .
$$

Summing these four integers gives $2X(p)+1+2(p\bmod2)-B_b$.
Let $w$ be this sum minus the total front size. It is nonnegative,
and any individual strip's unfilled room is at most $w$. The credit
definition then gives the exact identity `singleton_balance64`

$$
     B_b+2l+s+C+u+w=p+2 .
$$

In particular, at the earlier crossing in `Cross61` where $l=0$
and $s\ge1$, one has $B_b\le p-2$. Equality forces $s=1$,
every guard already seen, every strip at capacity, and credit exactly
three throughout the history up to $p$. These are `cross_axis64`
and `tight_axis64`.

## Incorporating missed opportunities

Since $M_{\bar b}=s+l+D$, the lower bound
$M_b\ge2s+3l+P_b$ from `singleton63` yields `singleton_cost64`

$$
     6l+4s+P_b+D+C+u+w\le p+2 .
$$

In particular `singleton_delay64` states
$6l+4s+P_b+D+1\le p$. These inequalities do not require any
assumption on earlier dates.

For any choice of sign $X$ and date $k$ strictly before a first
deficit, `singles_floor64` proves

$$
  6(T_X(k)-X(k))+
    \#\{j<k:\text{one gain, on sign }Y\}\ \le\ k .
$$

Each opposite singleton misses at least one of the two neighbours.
At an $X$-singleton the surplus before that transition is at least
one, so `singleton_delay64` absorbs the additional unit of sign
shortfall. On other transitions the left side can increase by at
most one. The result gives a stronger bound when opposite singletons
have already used part of the available time.

# Where an advancing front can originate

Suppose the full credit through date $p$ is three, its minimum
possible value. For a direction $i$, let $r$ be the date of its
last restart, equal to the last idle index plus one, or zero if the
direction has never been idle. Let $L,R$ be its neighbours.

Theorem `track65` gives the following alternative for **each** point
$x$ on the new $i$-front of transition $p$.

$$
     v_L(x)\ge M_L(r)\quad\text{or}\quad v_R(x)\ge M_R(r).
$$

At a positive restart date the credit was unchanged. The billing
identity `billed49` therefore forces each new front point at that date
to also lie on a different advancing front. Opposite directions cannot
share a point. A shared point in an adjacent direction is at least at
the old maximum of that neighbour. If the second direction is two
steps away in cyclic order, the relation between their two heights
and the intermediate coordinate gives the same conclusion. Date zero
follows directly from the coordinate relation.

During a continuous run each point has a predecessor on the previous
front, and both adjacent ordinary coordinates are nondecreasing on
that edge. Induction gives the displayed alternative. Projecting the
two subsets onto the respective coordinates gives `edge_count65`

$$
   \#\text{strip}_i(p)\le
   (M_L(p)-M_L(r))+(M_R(p)-M_R(r))+2 .
$$

## Consequence at a singleton

Use the definitions from the four-strip argument above. Assume the total ordinary
mass has reached at least twice the date at all dates through $p$.
Apply the estimate to $i=\bar b$, opposite the singleton, and put
$\delta=p\bmod2$. At its restart date, bounding the other three
ordinary maxima by their grid speeds gives

$$
     2(M_L(r)+M_R(r)+M_i(r))\ge r-\delta-1 .
$$

The continuous run yields $2(M_i(p)-M_i(r))\ge p-r-1$.
Comparing the preceding count with the available room in that strip
gives `trace_waste65`

$$
     p+\delta\le 4M_i(p)+6+2w.
$$

Now $M_i(p)=s+l+D$. Combining the last estimate with
$6l+4s+P_b+D+w+1\le p$ gives `flat_cost65`

$$
    \boxed{20l+12s+4P_b+\delta\le 3p+2.}
$$

This improves the asymptotic coefficient for the possible sign
shortfall from $1/6$ to $3/20$ on histories with minimum credit.
The minimum-credit hypothesis matters in the restart argument.
The result leaves open whether a first deficit can occur.

# Opposite advances and a sharper sign estimate

This builds on the notation in the singleton cost argument above. The chain is `Arc65` importing `ArcCost64`, then `Strict65`, then `Latch66` also importing `ArcCount65`, then `Roof66`. The flat-credit argument uses the edge count of `ArcCount65` directly. It is independent of `ArcFlat65`.

## Every singleton costs time on both sides

Take a singleton ordinary gain b at date p. Write e = opp b, α = p mod 2, X for the gaining sign's mass, w for its target minus X, and g = U(p) − 2p as before. Write B and E for the maxima of b and e at p, and A,F for the two maxima neighboring b. Let C,D denote the two neighboring e. Thus X = B+C+D.

Remove e from the front accounting by `paid_need`. Only b and its two neighbors remain. Since the ordinary gain is b, `strip_cover62` covers these fronts by the three strips computed using the maxima at p. Their combined capacity is X+1+α. The front requirement U(p)+2−p+P_e(p)−E therefore gives `side_gap65`,

    p + α − A − F ≥ 1 + P_e(p).

Combining with the earlier singleton delay gives `axis_price65`,

    6w + 4g + 2 + P_b(p) + P_e(p) ≤ p.

Also E = w+g+p+α−A−F. Consequently E−P_e(p) ≥ w+g+1. As each pair of adjusted advances on e adds one ordinary gain, its current run must have length at least 2w+2g+1 (`opposite_age65`). If g ≥ 1 and w ≥ 0 then the earlier run bound on b is at least that large too. Thus both b and e advanced in adjusted height at every one of these preceding dates (`same_axis65`).

As long as U(j) ≥ 2j through k, each sign has

    6 X_r(k) ≥ 5 T_r(k) + min(2,T_r(k)).

This is `sign_floor65`. It follows by the induction in `sign_floor63`, using the improved singleton charge. On a singleton with the next total still at least its target, g ≥ 1, so 6(w+1) ≤ p. The new target is p+2−α. Both sides are even, so the difference is at least two.

## When the global credit is still three

Assume U(j) ≥ 2j through p, credit at p is at most three, g ≥ 1 and w ≥ 0. Put r = L_e(p). If L_b(p) > r, the uninterrupted run on e is longer than the one on b. The latter lasts at least 6w+4g dates. Thus E ≥ 3w+2g.

Otherwise both b and e advance throughout [r,p), so their ordinary maxima together advance by p−r. The two directions neighboring b have combined maxima at r at most r+α. Hence U(r) ≥ 2r gives

    C(r) + D(r) ≥ p − α − B − E.

This is `trapped66`. By `edge_count65`, the strip of e has at most C+D−C(r)−D(r)+2 points. Its nominal capacity C+D+α−E therefore exceeds its size by at least p−B−2E−2. This much waste enters `singleton_balance64`. As global credit is at least three and unused guard capacity is nonnegative, the balance implies

    E ≥ 2w + g − 1.

This holds in either case (`flat_axis66`). Combining with B ≥ 3w+2g+P_b(p) and the upper bound on B+E from the singleton balance yields `flat_price66`,

    7w + 4g + P_b(p) ≤ p.

Inducting as above gives `flat_floor66` for the two signs through every date k with no ordinary deficit up to k and credit at most three at k,

    6 T_r(k) ≤ 7 X_r(k) + 1 + (r mod 2).

Indeed credit is nondecreasing, so the preceding singleton estimate is available at each inductive step with w ≥ 0. If w < 0 a singleton leaves that sign at or above target. This last estimate is conditional on the credit cap. The strict five-sixths estimate requires no such cap.

## Necessary sequence of gains before the first deficit

`containment_trace65` concerns the actual strategy and does not normalize it. Here m(k) is the sum of all six ordinary maxima and C(k) the global credit. Write t+2 for the first deficit date, n=t+1, X(k) for the amount on the sign eligible on step t, Y for the complementary sign and T(k) for the X target. Put D(k)=T(k)−X(k). Dates label the start of each turn. Count ordinary coordinate increases, independently of additional height motion. For containment at date N let R denote the number of vertices in the outer vertex boundary of the burned set at N.

Three earlier dates matter.

* At p the final pair’s sign X falls below its target. Its singleton occurs between two triples of sign Y.
* Let r be the last date before t of t’s parity with m(r)>2r. Then p+2 ≤ r ≤ t−2, and m(r)=2r+1. Steps r,r+1 give another centered pair followed by a singleton. At every date j of the same parity with r<j≤t we have m(j)=2j. This is `final_drop64`. To see why, the surplus at p is positive. Losing a positive surplus over two steps requires exactly three gains, since adjacent singletons are impossible. The order 1,2 is excluded by the triple required after a low X singleton.
* Let q be the last non-pair step before t. The pure pair tail from q+1 through t and m(t)=2t force q to be a singleton with m(q)=2q+1. It must be of sign Y, since a low X singleton would require a triple immediately afterward. The reverse centered theorem applies to steps q,q+1. This is `tail_exists63`. In particular q≥p+3 and r+1≤q<t.

Between r+2 and t−1, each complete X,Y pair is 2,2 or 3,1 by `options64`. Let B count the latter. In Lean this is the cardinality of `bursts64 s t r (t+1)`. The range includes r and t, but both have exactly two gains, so neither contributes. By `bridge64`, q=r+1 exactly when B=0. Otherwise q is the second step of the last intervening 3,1 pair.

### Restarts and changes of credit

`restart63` is independent of any deficit assumption. If a direction d resumes height motion after an idle step and global credit stays flat, one of d’s two neighbors must make an ordinary gain in this two-step interval. Indeed, an extremal point in the restarted direction must inherit an earlier moving direction by `billed49`. It cannot inherit the opposite direction. If the two directions have the same sign, their heights sum to twice the ordinary coordinate in their common neighboring direction. That coordinate has to gain. If their signs differ, the inherited direction is active twice, so gains once.

Consequently a gain on d, missed on the preceding eligible step and separated from it by a singleton on −d, costs at least one permanent unit of credit. Apply the restart test to whichever of the two intervening transitions first restores height motion. This is `reboot63`.

At r+2 the earlier pair either returns unchanged or all three X directions gain. In the first case both step pairs around the singleton are centered, fixing the same two neighbors. In the second case the missing direction returns across its opposite singleton. Thus C(t)≥4 and D(r)≥3 by `precursor64`.

### Quantitative restriction

The only steps that reduce D after r are the B triples. The shortfall at t+1 must still be at least C(t)−2. Hence `burst_budget64` gives

    B + C(t) − 2 ≤ D(r).

Take the last X singleton k before r. The spacing theorem applied to the earlier centered pair gives k+4≤r. No subsequent X step through r decreases its gain count below two, so D(r)≤D(k)+1. The singleton inequalities of `Singleton63`, `ArcCost64` and `Arc65` give

    6(B+C(t)−2) + 4 ≤ r.

Here the fourth unit comes from the forced shortfall in the two neighbors’ joint speed at a singleton. `duration_plus64` retains the price and motion data of the actual singleton. The B triples occupy B distinct dates of the right parity strictly between r and t. The injection j↦(j−r−2)/2 gives r+2+2B≤t. If C(t)=3 the first such triple cannot occur at r+2, saving another two dates whenever B>0. Together, `total_time65` proves

    8B + 6(C(t)−2) + 6 ≤ t,
    8B + 14 ≤ t   when B>0.

Containment makes the final front empty, so the final mass plus credit is at most R. The first deficit therefore exists. Since m(t+2)=2t+3 and neither mass nor credit decreases,

    R ≥ 2t+3+C(t) ≥ 16B+13C(t)−9.

These inequalities restrict the shape and cost of a potential counterexample. They do not establish that such a counterexample exists or that it is impossible.

## Newly burned points on old extremal lines

`Stale65` and `StaleCount65` do not require a first deficit or normalization. At step j select any set U(j) of points with the following properties.

* The point first burns at date j+1 and is outside the union of the height fronts at step j.
* In at least one direction d it lies on the highest occupied height line at date j+1, on the sublattice where d has just one forward edge.

The direction can differ between points. Each selected point x has an outward neighbor y with a unique possible burned predecessor x. If y burns, it belongs to the next height front. If guarded, it is newly exposed because x was not burning earlier. In either case y cannot have come from an award to the current front, since x is its only possible parent and x is outside that front. Different selected points have different outward neighbors. The full count therefore increases credit by at least |U(j)| on the transition from j to j+1.

`StaleHistory65` sums these inequalities and applies the timing and terminal cost estimates. For S the total number of selected points over j < t and B the number of intervening 3,1 pairs after the last surplus loss, a first deficit at t+2 requires

    8B + 6S + 12 ≤ t.

Any later containment needs outer vertex boundary size at least 16B+13S+30. These bounds are useful when old extremal lines receive new points away from every moving height front. No positive lower bound on S is assumed.

## Dependencies

Start with [note 22](https://github.com/jamesl34j/left-to-solve-biology/blob/dd5e72239348df97e6a44b7c1f4956769d2aa69b/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-22.md) and its linked sources, including Joint39, Range49 and Continue49. All new declarations are in the Front namespace.

## Checking the proof

Use Lean and Mathlib 4.33.1. Extract the Lean blocks below under their headings in order. Keep the current directory and the compiled dependencies on LEAN_PATH. For each module X check the exit status and axiom reports from

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Only propext, Classical.choice and Quot.sound occur in the reported axiom lists.

## Singleton63.lean

```lean
import Cross61
import Joint39
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {p t r : ℕ} {i b : D}

lemma width63 (s : Strategy) (p : ℕ) (i : D) :
    ((front s p {i}).card : ℤ) + M s p i ≤
      M s (p+1) (left i) + M s (p+1) (right i) + bonus i := by
  by_cases ok : active s p i
  · exact fresh_capacity ok
  have q : front s p {i} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    exact ok (active_iff.mpr ⟨x,past_active _ h⟩)
  have h := segment_cap50 (s:=s) (t:=p) (d:=i) (A:=∅) (empty_subset _) (by simp)
  have y : M s p (left i) ≤ M s (p+1) (left i) := peak_mono _ _ (Nat.le_succ _)
  have z : M s p (right i) ≤ M s (p+1) (right i) := peak_mono _ _ (Nat.le_succ _)
  rw [q]
  omega

lemma width_total63 (s : Strategy) (p : ℕ) (b : D) :
    M s p (left (left b)) + M s p (right (left b)) +
    M s p (left (right b)) + M s p (right (right b)) +
    M s p (left (opp b)) + M s p (right (opp b)) =
      2*(M s p b + M s p (opp (left b)) + M s p (opp (right b))) := by
  fin_cases b <;> simp [left,right,opp] <;> ring

/-- At a singleton ordinary gain the rest of the active front is
contained in the three directions of the opposite sign. Their
capacity forces the singleton to have started sufficiently early. -/
theorem singleton63 (one : plus s p univ = {b}) :
    2*(mass s p univ - 2*(p:ℤ)) + 3*(target61 p p - mass s p (gainSet61 p)) +
      paid s p b ≤ M s p b := by
  have source : b ∈ plus s p univ := by rw [one];simp
  have sign := (range_step49.mp source).2
  have bg : bonus b + (p:ℤ)%2 = 1 := by
    have z : bonus b=0 ∨ bonus b=1 := by unfold bonus;split <;> decide
    omega
  let Y : Finset D := {left b,right b,opp b}
  have sym : ∀ i : D, bonus i ≠ bonus b ↔ i ∈ Y := by
    intro i
    unfold Y
    fin_cases b <;> fin_cases i <;> decide
  have x : gainSet61 p = {b,opp (left b),opp (right b)} := by
    ext i
    have z : bonus i=0 ∨ bonus i=1 := by unfold bonus;split <;> decide
    have e : bonus i=bonus b ↔ i ∈ ({b,opp (left b),opp (right b)} : Finset D) := by
      fin_cases b <;> fin_cases i <;> decide
    rw [←e,gainSet61,mem_filter]
    simp only [mem_univ,true_and]
    omega
  have diff : b ≠ opp (left b) ∧ b ≠ opp (right b) ∧ opp (left b) ≠ opp (right b) ∧
      left b ≠ b ∧ opp (left b) ≠ b ∧ opp (right b) ≠ b := by fin_cases b <;> decide
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩ := diff
  have need' := paid_need (c:=left b) s p {b} Y (by simp [d₄]) (by simp [d₅])
    (by
      intro i m v
      exact (sym i).mpr m (congrArg bonus (mem_singleton.mp v)))
    (by
      intro i act
      by_cases e : bonus i = bonus b
      · have r : i ∈ plus s p univ := range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,act⟩,by omega⟩
        rw [one] at r
        exact Or.inl r
      exact Or.inr ((sym i).mp e))
  have bound := joint_bound39 s p {left b} {right b,opp b}
  have bound' := joint_bound39 s p {right b} {opp b}
  rw [singleton_union] at bound bound'
  have l := width63 s p (left b)
  have r := width63 s p (right b)
  have o := width63 s p (opp b)
  have total := width_total63 s (p+1) b
  have fix (i : D) (ne : i ≠ b) : M s (p+1) i = M s p i := by
    refine le_antisymm (le_of_not_gt ?_) (peak_mono _ _ (Nat.le_succ _))
    intro h
    have g : i ∈ plus s p univ := mem_filter.mpr ⟨mem_univ _,gain_iff.mpr h⟩
    rw [one] at g
    exact ne (mem_singleton.mp g)
  rw [fix _ d₅,fix _ d₆,one_growth50 one] at total
  have count : bonus (left b) + bonus (right b) + bonus (opp b) = 3*(1-bonus b) := by
    fin_cases b <;> decide
  have all := side_mass s p (show sides b (left b) (right b) from Or.inl ⟨rfl,rfl⟩)
  unfold need Y at need'
  rw [sum_singleton,show mass s p {b}=M s p b by unfold mass;rw [sum_singleton]] at need'
  rw [x,show mass s p {b,opp (left b),opp (right b)} =
      M s p b + (M s p (opp (left b)) + M s p (opp (right b))) by
    unfold mass;rw [sum_insert (by simp [d₁,d₂]),sum_pair d₃]]
  unfold target61
  omega

theorem cross_cost63 (w : Cross61 s t p) (one : plus s p univ = {b}) :
    paid s p b + 2*(mass s p univ - 2*(p:ℤ)) ≤ M s p b ∧
      paid s p b + 2 ≤ M s p b := by
  have eq := w.eq
  have par := w.parity
  have same : gainSet61 p = gainSet61 t := by unfold gainSet61; rw [par]
  have z := singleton63 one
  rw [same] at z
  have h := w.high
  unfold target61 at z
  omega

/-- The singleton has already moved continuously for four dates per
unit of total surplus and six extra per unit of sign deficit. -/
theorem streak63 (one : plus s p univ = {b}) :
    (lastIdle s p b:ℤ) + 4*(mass s p univ - 2*(p:ℤ)) +
      6*(target61 p p - mass s p (gainSet61 p)) ≤ p := by
  have source : b ∈ plus s p univ := by rw [one];simp
  have a := active_mass (mem_filter.mp (range_step49.mp source).1).2
  have z := (range_step49.mp source).2
  have b' := lower_bill s p b
  have h := idle_run s p b
  have w := singleton63 one
  rcases (show bonus b=0 ∨ bonus b=1 by unfold bonus;split <;> decide) with e|e <;>
    rw [e] at a b' <;> omega

theorem cross_streak63 (w : Cross61 s t p) (one : plus s p univ = {b}) :
    (lastIdle s p b:ℤ) + 4*(mass s p univ - 2*(p:ℤ)) ≤ p ∧
      lastIdle s p b + 4 ≤ p := by
  have eq := w.eq
  have par := w.parity
  have same : gainSet61 p = gainSet61 t := by unfold gainSet61; rw [par]
  have z := streak63 one
  rw [same] at z
  have h := w.high
  unfold target61 at z
  omega

#print axioms streak63
#print axioms cross_streak63
#print axioms singleton63
#print axioms cross_cost63
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Lock63.lean

```lean
import Singleton63
import Central61
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {p t r u k : ℕ} {i j a b c d : D}

lemma excess63 (prior : before60 s (t+2)) (lt : p < t)
    (one : plus s p univ = {i}) : 2*(p:ℤ)+1 ≤ mass s p univ := by
  have mid := prior (p+1) (by omega)
  rw [plus_mass,one,card_singleton] at mid
  omega

/-- If a singleton on the pair's sign does not persist as a wing,
all three maxima at p+1 enter the bill for the final central run. -/
theorem lock63 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (lt : p < t) (par : (p:ℤ)%2=(t:ℤ)%2) (one : plus s p univ = {i}) :
    ((i=b ∨ i=c) ∧ ∀ k, p ≤ k → k ≤ t+1 → active s k i) ∨
    ((lastIdle s (t+2) a:ℤ) + 6 + 2*p +
        2*(mass s p (gainSet61 t) - target61 t p) ≤ (t:ℤ)+1 ∧
     3*(lastIdle s (t+2) a:ℤ) + 22 + 5*p + lastIdle s p i ≤ 3*((t:ℤ)+1)) := by
  by_cases ok : ∃ j, (j=b ∨ j=c) ∧ lastIdle s (t+2) j ≤ p
  · obtain ⟨j,wing,run⟩ := ok
    have z : bonus j = ((t:ℤ)+1)%2 := by
      have x := (colors_fork60 h).2.1
      have y := (labels60 h.side).2.2.2.1
      rcases wing with rfl|rfl <;> omega
    have id : j ∈ plus s p univ := range_step49.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(idle_bounds s (t+2) j).2.2 p run (by omega)⟩,by omega⟩
    rw [one,mem_singleton] at id
    subst i
    exact Or.inl ⟨wing,fun k u v => (idle_bounds s (t+2) j).2.2 k (run.trans u) (by omega)⟩
  right
  have pay (j : D) (wing : j=b ∨ j=c) : M s (p+1) j ≤ paid s (t+2) j := by
    have due : p < lastIdle s (t+2) j := lt_of_not_ge (fun e => ok ⟨j,wing,e⟩)
    rw [←(idle_bounds s (t+2) j).2.1]
    exact peak_mono _ _ due
  have charge : mass s (p+1) (gainSet61 t) ≤
      M s (t+1) d + paid s (t+2) b + paid s (t+2) c := by
    obtain ⟨bc,bd,cd,_⟩ := labels60 h.side
    rw [fork_set61 h,mass,sum_insert (by simp [bc,bd]),sum_pair cd]
    have x := pay b (Or.inl rfl)
    have y := pay c (Or.inr rfl)
    have z : M s (p+1) d ≤ M s (t+1) d := peak_mono _ _ (by omega)
    omega
  rw [color_step61,if_pos par,one,card_singleton] at charge
  have age := central_bill61 h prior
  have sign := (colors_fork60 h).2.2
  have many := excess63 prior lt one
  have y := streak63 one
  rw [show gainSet61 p = gainSet61 t by unfold gainSet61; rw [par]] at y
  unfold target61 at y ⊢
  omega

/-- In particular no change after the crossing can occur unless
the crossing lies in the early part of the history. -/
theorem cross_lock63 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (w : Cross61 s t p) (one : plus s p univ = {i}) :
    ((i=b ∨ i=c) ∧ ∀ k, p ≤ k → k ≤ t+1 → active s k i) ∨
      lastIdle s (t+2) a + 2*p + 6 ≤ t+1 := by
  rcases lock63 h prior w.early w.parity one with ok|⟨late,_⟩
  · exact Or.inl ok
  right
  have q := w.eq
  have z := w.parity
  unfold target61 at late
  omega

/-- Different singleton directions after a crossing require at least
twelve dates between their ordinary gains. -/
theorem change63 (w : Cross61 s t p) (prior : before60 s (t+2))
    (pu : p < u) (ut : u < t) (ru : r < u) (par : (u:ℤ)%2=(t:ℤ)%2)
    (same : (r:ℤ)%2=(u:ℤ)%2)
    (first : plus s r univ = {i}) (second : plus s u univ = {j}) (ne : i ≠ j) :
    r + 12 ≤ u := by
  have off : r < lastIdle s u j := by
    by_contra! miss
    have a' := (idle_bounds s u j).2.2 r miss ru
    have co := (range_step49.mp (show j ∈ plus s u univ by rw [second];simp)).2
    have m : j ∈ plus s r univ := range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,a'⟩,by omega⟩
    rw [first,mem_singleton] at m
    exact ne m.symm
  have age := streak63 second
  rw [show gainSet61 u = gainSet61 t by unfold gainSet61; rw [par]] at age
  have z := w.later u pu (by omega)
  have h := excess63 prior ut second
  unfold target61 at age z
  omega

/-- Through the date before a first ordinary deficit, each sign has
at least five sixths of its own two-gains-per-eligible-turn target. -/
theorem sign_floor63 (prior : before60 s (t+2)) (le : k ≤ t+1) (r : ℕ) :
    5*target61 r k ≤ 6*mass s k (gainSet61 r) := by
  induction k with
  | zero =>
    have z : 0 ≤ mass s 0 (gainSet61 r) := sum_nonneg fun i _ => nonneg s 0 i
    unfold target61
    omega
  | succ p ih =>
    have z := ih (by omega)
    have step := color_step61 s r p
    have lo := prior p (by omega)
    have next := prior (p+1) (by omega)
    cases eq : (plus s p univ).card with
    | zero =>
      have := (width_ceiling49 eq).1
      omega
    | succ m =>
      split at step
      · rename_i same
        by_cases one : m=0
        · obtain ⟨i,h⟩ := card_eq_one.mp (show (plus s p univ).card=1 by omega)
          have age := streak63 h
          rw [show gainSet61 p = gainSet61 r by unfold gainSet61; rw [same]] at age
          rw [plus_mass,eq] at next
          unfold target61 at age ⊢
          omega
        unfold target61 at z ⊢
        omega
      unfold target61 at z ⊢
      omega

#print axioms cross_lock63
#print axioms change63
#print axioms sign_floor63
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## ArcBalance64.lean

```lean
import ReverseStrips62
import Singleton63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}
variable {p : ℕ}

abbrev four64 (b : D) : Finset D := {b,left b,right b,opp b}

noncomputable def room64 (s : Strategy) (p : ℕ) (i : D) : ℤ :=
  M s p (left i) + M s p (right i) + bonus i - M s p i

noncomputable def waste64 (s : Strategy) (p : ℕ) (b : D) : ℤ :=
  (∑ i ∈ four64 b, room64 s p i) - (front s p univ).card

lemma four_cover64 (one : plus s p univ = {b}) :
    front s p univ ⊆ (four64 b).biUnion (strip62 s p) := by
  apply Subset.trans _ (strip_cover62 (by rw [one]; exact singleton_subset_iff.mpr (by simp [four64])))
  intro x h
  obtain ⟨m,i,_,g⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨m,i,?_,g⟩
  have act : active s p i := active_iff.mpr ⟨x,m,g⟩
  by_cases ne : bonus i ≠ bonus b
  · unfold four64
    fin_cases b <;> fin_cases i <;> first | decide | exact (ne (by decide)).elim
  have src : b ∈ plus s p univ := by rw [one]; simp
  have gain : i ∈ plus s p univ := range_step49.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,act⟩,by rw [not_ne_iff.mp ne]; exact (range_step49.mp src).2⟩
  rw [one] at gain
  rw [mem_singleton.mp gain]
  simp [four64]

lemma room_bound64 (s : Strategy) (p : ℕ) (i : D) :
    ((strip62 s p i).card : ℤ) ≤ room64 s p i := by
  have x := strip_size62 s p i
  unfold room64
  omega

lemma waste_lower64 (one : plus s p univ = {b}) :
    0 ≤ waste64 s p b ∧ ∀ i ∈ four64 b,
      room64 s p i - (strip62 s p i).card ≤ waste64 s p b := by
  let gap : D → ℤ := fun i => room64 s p i - (strip62 s p i).card
  have pos (i : D) (_ : i ∈ four64 b) : 0 ≤ gap i := sub_nonneg.mpr (room_bound64 s p i)
  have cap : ∑ i ∈ four64 b, gap i ≤ waste64 s p b := by
    have z := (card_le_card (four_cover64 one)).trans card_biUnion_le
    unfold gap waste64
    rw [sum_sub_distrib,←Nat.cast_sum]
    gcongr
  exact ⟨(sum_nonneg pos).trans cap,fun _ m => (single_le_sum pos m).trans cap⟩

lemma room_sum64 (one : plus s p univ = {b}) :
    (∑ i ∈ four64 b, room64 s p i) + breadth50 s p b =
      2*mass s p (gainSet61 p) + 1 + 2*((p:ℤ)%2) := by
  have src : b ∈ plus s p univ := by rw [one]; simp
  have sign := (range_step49.mp src).2
  have bg : bonus b + (p:ℤ)%2 = 1 := by
    have z : bonus b=0 ∨ bonus b=1 := by unfold bonus;split <;> decide
    omega
  have x : gainSet61 p = {b,opp (left b),opp (right b)} := by
    ext i
    have z : bonus i=0 ∨ bonus i=1 := by unfold bonus;split <;> decide
    have e : bonus i=bonus b ↔ i ∈ ({b,opp (left b),opp (right b)} : Finset D) := by
      fin_cases b <;> fin_cases i <;> decide
    rw [←e,gainSet61,mem_filter]
    simp only [mem_univ,true_and]
    omega
  have diff : b ≠ opp (left b) ∧ b ≠ opp (right b) ∧ opp (left b) ≠ opp (right b) ∧
      b ≠ left b ∧ b ≠ right b ∧ b ≠ opp b ∧ left b ≠ right b ∧
      left b ≠ opp b ∧ right b ≠ opp b := by fin_cases b <;> decide
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,d₉⟩ := diff
  have count : bonus (left b) + bonus (right b) + bonus (opp b) = 3*(1-bonus b) := by
    fin_cases b <;> decide
  have total := width_total63 s p b
  rw [x]
  simp only [four64, mass, sum_insert (show b ∉ ({opp (left b),opp (right b)}:Finset D)
      by simp [d₁,d₂]),sum_pair d₃,
    sum_insert (show b ∉ ({left b,right b,opp b}:Finset D) by simp [d₄,d₅,d₆]),
    sum_insert (show left b ∉ ({right b,opp b}:Finset D) by simp [d₇,d₈]),sum_pair d₉]
  unfold room64 breadth50
  omega

theorem singleton_balance64 (one : plus s p univ = {b}) :
    breadth50 s p b + 2*(target61 p p - mass s p (gainSet61 p)) +
      (mass s p univ - 2*(p:ℤ)) + credit s p univ +
      ((p:ℤ)+1-(seen s p).card) + waste64 s p b = (p:ℤ)+2 := by
  have x := room_sum64 one
  unfold target61 credit waste64
  omega

theorem singleton_axis64 (one : plus s p univ = {b}) :
    breadth50 s p b + 2*(target61 p p - mass s p (gainSet61 p)) +
      (mass s p univ - 2*(p:ℤ)) + credit s p univ ≤ (p:ℤ)+2 := by
  have x := singleton_balance64 one
  have y := (waste_lower64 one).1
  have z := seen_le s p
  omega

#print axioms singleton_axis64
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## ArcCost64.lean

```lean
import ArcBalance64

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}
variable {p : ℕ}

noncomputable def sideLate64 (s : Strategy) (p : ℕ) (b : D) : ℤ :=
  (p:ℤ) + (p:ℤ)%2 - M s p (left b) - M s p (right b)

lemma side_nonneg64 (one : plus s p univ = {b}) : 0 ≤ sideLate64 s p b := by
  have sign := (range_step49.mp (show b ∈ plus s p univ by rw [one];simp)).2
  have z : bonus b=0 ∨ bonus b=1 := by unfold bonus;split <;> decide
  have other : bonus (left b) + bonus b = 1 ∧ bonus (right b) + bonus b = 1 := by
    fin_cases b <;> decide
  have l := travel_cap60 s p (left b)
  have r := travel_cap60 s p (right b)
  unfold sideLate64
  omega

lemma opposite_breakdown64 (one : plus s p univ = {b}) :
    M s p (opp b) = mass s p univ - 2*(p:ℤ) +
      (target61 p p - mass s p (gainSet61 p)) + sideLate64 s p b := by
  have sign := (range_step49.mp (show b ∈ plus s p univ by rw [one];simp)).2
  have bg : bonus b + (p:ℤ)%2 = 1 := by
    have z : bonus b=0 ∨ bonus b=1 := by unfold bonus;split <;> decide
    omega
  have x : gainSet61 p = {b,opp (left b),opp (right b)} := by
    ext i
    have z : bonus i=0 ∨ bonus i=1 := by unfold bonus;split <;> decide
    have e : bonus i=bonus b ↔ i ∈ ({b,opp (left b),opp (right b)} : Finset D) := by
      fin_cases b <;> fin_cases i <;> decide
    rw [←e,gainSet61,mem_filter]
    simp only [mem_univ,true_and]
    omega
  have dif : b ≠ opp (left b) ∧ b ≠ opp (right b) ∧
      opp (left b) ≠ opp (right b) := by fin_cases b <;> decide
  have all := side_mass s p (show sides b (left b) (right b) from Or.inl ⟨rfl,rfl⟩)
  rw [x,show mass s p {b,opp (left b),opp (right b)} =
      M s p b + (M s p (opp (left b)) + M s p (opp (right b))) by
    unfold mass;rw [sum_insert (by simp [dif.1,dif.2.1]),sum_pair dif.2.2]]
  unfold target61 sideLate64
  omega

/-- The lateness of both neighbouring directions, the previous
    charge of the singleton and all additional credit cost time. -/
theorem singleton_cost64 (one : plus s p univ = {b}) :
    6*(target61 p p - mass s p (gainSet61 p)) +
      4*(mass s p univ - 2*(p:ℤ)) + paid s p b + sideLate64 s p b +
      credit s p univ + ((p:ℤ)+1-(seen s p).card) + waste64 s p b ≤ (p:ℤ)+2 := by
  have x := singleton_balance64 one
  have y := opposite_breakdown64 one
  have z := singleton63 one
  unfold breadth50 at x
  omega

theorem singleton_delay64 (one : plus s p univ = {b}) :
    6*(target61 p p - mass s p (gainSet61 p)) +
      4*(mass s p univ - 2*(p:ℤ)) + 1 + paid s p b + sideLate64 s p b ≤ (p:ℤ) := by
  have z := singleton_cost64 one
  have x := seen_le s p
  have y := (waste_lower64 one).1
  have u : 3 ≤ credit s p univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le p))
  omega

lemma cross_axis64 (w : Cross61 s t p) (one : plus s p univ = {b}) :
    breadth50 s p b + 2 ≤ (p:ℤ) := by
  have z := singleton_axis64 one
  have c := w.parity
  have h := w.high
  have y := w.eq
  have eq : gainSet61 p = gainSet61 t := by unfold gainSet61;rw [c]
  have u : 3 ≤ credit s p univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le p))
  rw [eq] at z
  unfold target61 at z
  omega

theorem tight_axis64 (w : Cross61 s t p) (one : plus s p univ = {b})
    (sharp : (p:ℤ) ≤ breadth50 s p b + 2) :
    mass s p univ = 2*(p:ℤ)+1 ∧ (seen s p).card = p+1 ∧
      (∀ j ≤ p, credit s j univ = 3) ∧
      ∀ i ∈ four64 b, ((strip62 s p i).card : ℤ) = room64 s p i := by
  have bal := singleton_balance64 one
  have c := w.parity
  have h := w.high
  have y := w.eq
  have eq : gainSet61 p = gainSet61 t := by unfold gainSet61;rw [c]
  have u : 3 ≤ credit s p univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le p))
  have q := seen_le s p
  have x := waste_lower64 one
  rw [eq] at bal
  unfold target61 at bal
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j jp
    have low : 3 ≤ credit s j univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le j))
    have high : credit s j univ ≤ credit s p univ := credit_mono s univ jp
    omega
  intro i m
  have r := room_bound64 s p i
  have z := x.2 i m
  omega

#print axioms singleton_delay64
#print axioms cross_axis64
#print axioms tight_axis64
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## ArcSchedule64.lean

```lean
import ArcCost64

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}
variable {p : ℕ}

/-- All earlier singleton transitions with sign opposite to that at t. -/
noncomputable def otherSingles64 (s : Strategy) (t k : ℕ) : Finset ℕ :=
  (range k).filter (fun j => (j:ℤ)%2 ≠ (t:ℤ)%2 ∧ (plus s j univ).card = 1)

lemma singles_step64 (s : Strategy) (t k : ℕ) :
    (otherSingles64 s t (k+1)).card = (otherSingles64 s t k).card +
      if (k:ℤ)%2 ≠ (t:ℤ)%2 ∧ (plus s k univ).card = 1 then 1 else 0 := by
  unfold otherSingles64
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  simp

/-- Each singleton in the other sign leaves at least one missed
    opportunity in every chosen pair of that sign. -/
lemma side_calendar64 (s : Strategy) (t k : ℕ) (b : D)
    (par : bonus b + (t:ℤ)%2 = 1) :
    ((otherSingles64 s t k).card:ℤ) + mass s k {left b,right b} ≤ target61 (t+1) k := by
  induction k with
  | zero =>
    have m : mass s 0 {left b,right b}=0 := sum_eq_zero fun i _ =>
      (peak_zero _ s).trans (origin_val i).1
    simp only [otherSingles64,range_zero,filter_empty,card_empty,Nat.cast_zero,m]
    unfold target61
    omega
  | succ k ih =>
    let A := ({left b,right b}:Finset D)
    have sub : plus s k A ⊆ plus s k univ := fun i m =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    have total := card_le_card sub
    have two : (plus s k A).card ≤ 2 := by
      have h := card_le_card (show plus s k A ⊆ A from filter_subset _ _)
      exact h.trans (le_of_eq (card_pair (show left b ≠ right b by fin_cases b <;> decide)))
    have same (e : (k:ℤ)%2=(t:ℤ)%2) : (plus s k A).card=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i m
      have g := (range_step49.mp (sub m)).2
      have other : bonus (left b) + bonus b = 1 ∧ bonus (right b) + bonus b = 1 := by
        fin_cases b <;> decide
      rcases mem_insert.mp (mem_filter.mp m).1 with u|u
      · rw [u] at g
        omega
      rw [mem_singleton.mp u] at g
      omega
    change ((otherSingles64 s t (k+1)).card:ℤ) + mass s (k+1) A ≤ _
    rw [singles_step64,plus_mass]
    change ((otherSingles64 s t k).card:ℤ) + mass s k A ≤ _ at ih
    unfold target61 at ih ⊢
    by_cases e : (k:ℤ)%2=(t:ℤ)%2
    · have z := same e
      rw [if_neg (by omega)]
      omega
    split <;> omega

lemma singles_cost64 (one : plus s p univ = {b}) (par : (p:ℤ)%2 = (t:ℤ)%2) :
    6*(target61 t p - mass s p (gainSet61 t)) +
      4*(mass s p univ - 2*(p:ℤ)) + 1 + paid s p b +
      (otherSingles64 s t p).card ≤ (p:ℤ) := by
  have sign := (range_step49.mp (show b ∈ plus s p univ by rw [one];simp)).2
  have z : bonus b=0 ∨ bonus b=1 := by unfold bonus;split <;> decide
  have n := side_calendar64 s t p b (by omega)
  have eq : gainSet61 p = gainSet61 t := by unfold gainSet61;rw [par]
  have x := singleton_delay64 one
  rw [eq] at x
  rw [show mass s p {left b,right b} = M s p (left b) + M s p (right b) by
    unfold mass;rw [sum_pair (show left b ≠ right b by fin_cases b <;> decide)]] at n
  unfold sideLate64 at x
  unfold target61 at x n ⊢
  omega

/-- Uniform sign bound up to any date before a first deficit. Every
    opposite-sign singleton already used tightens the upper bound. -/
theorem singles_floor64 (prior : before60 s n) (lt : k < n) (t : ℕ) :
    6*(target61 t k - mass s k (gainSet61 t)) +
      (otherSingles64 s t k).card ≤ (k:ℤ) := by
  induction k with
  | zero =>
    have m : mass s 0 (gainSet61 t)=0 := sum_eq_zero fun i _ =>
      (peak_zero _ s).trans (origin_val i).1
    simp only [otherSingles64,range_zero,filter_empty,card_empty,Nat.cast_zero,m]
    unfold target61
    omega
  | succ p ih =>
    have pre := ih (by omega)
    have start := prior p (by omega)
    have mid := prior (p+1) lt
    rw [singles_step64,color_step61]
    by_cases e : (p:ℤ)%2=(t:ℤ)%2
    · rw [if_pos e,if_neg (by omega)]
      by_cases one : (plus s p univ).card=1
      · obtain ⟨b,f⟩ := card_eq_one.mp one
        have cost := singles_cost64 f e
        have charge := bill_nonneg s p b
        rw [plus_mass,one] at mid
        unfold target61 at cost ⊢
        omega
      have pos : 0 < (plus s p univ).card := by
        by_contra! low
        have z := (width_ceiling49 (s:=s) (t:=p) (by omega)).1
        omega
      unfold target61 at pre ⊢
      omega
    rw [if_neg e]
    unfold target61 at pre ⊢
    split <;> omega

#print axioms singles_cost64
#print axioms singles_floor64
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Restart63.lean

```lean
import Range49
import Continue49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


lemma two_arrows63 (f : D) (x : V) :
    height (left f) x + height (right f) x = 2*value f x := by
  have h := adjacent_rel f x
  have g := relation f x
  unfold height at h ⊢
  omega

lemma distinct_front63 {x : V} (mem : x ∈ burn s (t+1))
    (u : past (burn s t) d x) (v : past (burn s t) i x)
    (ne : i ≠ d) (same : bonus d = bonus i) :
    ∃ f, f ≠ opp d ∧ bonus f + bonus d = 1 ∧ f ∈ plus s t univ := by
  have check : ∀ d i : D, i ≠ d → bonus d = bonus i →
      ∃ f : D, f ≠ opp d ∧ bonus f + bonus d = 1 ∧
        ((left f = d ∧ right f = i) ∨ (left f = i ∧ right f = d)) := by decide
  obtain ⟨f,n,c,h⟩ := check d i ne same
  refine ⟨f,n,c,mem_filter.mpr ⟨mem_univ _,⟨x,mem_filter.mpr ⟨mem,?_⟩⟩⟩⟩
  intro z m
  have r := u z m
  have p := v z m
  have a := two_arrows63 f x
  have b := two_arrows63 f z
  rcases h with ⟨l,w⟩|⟨l,w⟩ <;> rw [l,w] at a b <;> omega

/-- At constant global credit, every restart occurs beside an
ordinary gain in one of the two incident steps. -/
theorem restart63 (off : ¬active s t d) (on : active s (t+1) d)
    (flat : credit s (t+1) univ ≤ credit s t univ) :
    ∃ i, i ≠ opp d ∧ bonus i + bonus d = 1 ∧
      (i ∈ plus s t univ ∨ i ∈ plus s (t+1) univ) := by
  obtain ⟨x,m,g⟩ := active_iff.mp on
  have h : x ∈ front s (t+1) univ := mem_filter.mpr ⟨m,d,mem_univ _,g⟩
  obtain ⟨y,hy,p⟩ := mem_biUnion.mp (billed49 flat (mem_union_left _ h))
  obtain ⟨_,_,i,_,u,v⟩ := mem_filter.mp p
  have a : active s t i := active_iff.mpr ⟨y,(mem_filter.mp hy).1,u⟩
  have b : active s (t+1) i := active_iff.mpr ⟨x,m,v⟩
  have ne : i ≠ d := fun e => off (e ▸ a)
  by_cases same : bonus d = bonus i
  · obtain ⟨f,n,c,w⟩ := distinct_front63 m g v ne same
    exact ⟨f,n,c,Or.inr w⟩
  have op : i ≠ opp d := by
    intro e
    rw [e] at v
    have opposite (z : V) : height (opp d) z = -height d z := by
      have flip' : sgn (opp d) = -sgn d := by fin_cases d <;> decide
      simp only [height,flip,flip',neg_mul]
      omega
    have v' := v origin (origin_burn s _)
    have g' := g origin (origin_burn s _)
    rw [opposite,opposite] at v'
    omega
  have z : bonus i + bonus d = 1 := by
    have val (f : D) : bonus f=0 ∨ bonus f=1 := by unfold bonus; split <;> simp
    have z₁ := val i
    have z₂ := val d
    omega
  refine ⟨i,op,z,?_⟩
  by_cases e : bonus i = (t:ℤ)%2
  · exact Or.inr (range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,by omega⟩)
  exact Or.inl (range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,e⟩)

#print axioms restart63

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## ArcTrace65.lean

```lean
import ArcCost64
import Restart63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}
variable {x y : V} {p : ℕ}

def edge65 (s : Strategy) (r : ℕ) (i : D) (x : V) : Prop :=
  M s r (left i) ≤ value (left i) x ∨ M s r (right i) ≤ value (right i) x

lemma past_value65 (u : past (burn s r) i x) : M s r i ≤ value i x := by
  apply peak_le
  intro y m
  have a := u y m
  have b := bitdiff i x
  have c := bitdiff i y
  unfold height at a
  omega

lemma shared65 (v : past (burn s r) i x) (w : past (burn s r) d x) (ne : d ≠ i) :
    edge65 s r i x := by
  have facts : d=left i ∨ d=right i ∨ d=opp i ∨ d=opp (left i) ∨ d=opp (right i) := by
    fin_cases i <;> fin_cases d <;> first | decide | exact (ne (by decide)).elim
  have flip' (j : D) (z : V) : height (opp j) z = -height j z := by
    have f : sgn (opp j) = -sgn j := by fin_cases j <;> decide
    simp only [height,flip,f,neg_mul]
    omega
  rcases facts with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (past_value65 w)
  · exact Or.inr (past_value65 w)
  · have h := v origin (origin_burn s r)
    have u := w origin (origin_burn s r)
    rw [flip',flip'] at u
    omega
  · right
    apply peak_le
    intro z m
    have h := v z m
    have u := w z m
    rw [flip',flip',(adjacent_rel i z).1,(adjacent_rel i x).1] at u
    omega
  left
  apply peak_le
  intro z m
  have h := v z m
  have u := w z m
  rw [flip',flip',(adjacent_rel i z).2,(adjacent_rel i x).2] at u
  omega

lemma start65 (src : r=0 ∨ ∃ j, r=j+1 ∧ ¬ active s j i)
    (low : credit s r univ ≤ 3) (m : x ∈ front s r {i}) :
    edge65 s r i x := by
  rcases src with rfl|⟨j,rfl,off⟩
  · have l : M s 0 (left i)=0 := (peak_zero _ s).trans (origin_val _).1
    have r : M s 0 (right i)=0 := (peak_zero _ s).trans (origin_val _).1
    have z : M s 0 i=0 := (peak_zero _ s).trans (origin_val _).1
    have t := lower_sum m
    have b : bonus i ≤ 1 := by unfold bonus;split <;> decide
    unfold edge65
    omega
  have flat : credit s (j+1) univ ≤ credit s j univ :=
    low.trans ((first_credit s).trans (credit_mono s univ (Nat.zero_le _)))
  obtain ⟨mx,g⟩ := past_active x m
  have h : x ∈ front s (j+1) univ := mem_filter.mpr ⟨mx,i,mem_univ _,g⟩
  obtain ⟨y,hy,p⟩ := mem_biUnion.mp (billed49 flat (mem_union_left _ h))
  obtain ⟨_,_,d,_,u,v⟩ := mem_filter.mp p
  have a : active s j d := active_iff.mpr ⟨y,(mem_filter.mp hy).1,u⟩
  exact shared65 g v (fun e => off (e ▸ a))

lemma track65 (src : r=0 ∨ ∃ j, r=j+1 ∧ ¬ active s j i)
    (low : credit s r univ ≤ 3) (rp : r ≤ p)
    (run : ∀ k, r ≤ k → k < p → active s k i) (m : x ∈ front s p {i}) :
    edge65 s r i x := by
  induction p,rp using Nat.le_induction generalizing x with
  | base => exact start65 src low m
  | succ k rk ih =>
    obtain ⟨mx,g⟩ := past_active x m
    rw [burn_step] at mx
    rcases mem_union.mp mx with old|fresh
    · exact (lt_irrefl _ (g x old)).elim
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp (mem_sdiff.mp fresh).1
    obtain ⟨z,mz,hz⟩ := active_iff.mp (run k rk (by omega))
    have step := (local_step i e).1
    have adv := g y hy
    have z' := g z mz
    have prev : y ∈ front s k {i} := by
      refine mem_filter.mpr ⟨hy,i,mem_singleton_self _,?_⟩
      intro u mu
      have h := hz u mu
      omega
    have hl := (local_step (left i) e).1
    have hr := (local_step (right i) e).1
    rw [(adjacent_rel i x).1,(adjacent_rel i y).1] at hl
    rw [(adjacent_rel i x).2,(adjacent_rel i y).2] at hr
    have earlier := ih (fun j l u => run j l (by omega)) prev
    unfold edge65 at *
    omega

#print axioms track65
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## ArcCount65.lean

```lean
import ArcTrace65

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}
variable {x y : V} {p : ℕ}

lemma strip_count65 (rp : r ≤ p) (adj : d = left i ∨ d = right i) :
    (((strip62 s p i).filter fun x => M s r d ≤ value d x).card:ℤ) ≤
      M s p d - M s r d + 1 := by
  let A := (strip62 s p i).filter fun x => M s r d ≤ value d x
  have neq : d ≠ i := by
    rcases adj with rfl|rfl
    · exact (different i).1
    exact (different i).2.1
  have lower : M s r d ≤ M s p d := peak_mono _ _ rp
  have x : A.card ≤ (Icc (M s r d) (M s p d)).card := by
    refine card_le_card_of_injOn (value d) ?_ ?_
    · intro u h
      obtain ⟨m,l⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨l,(mem_filter.mp m).2 d neq⟩
    intro x mx y my e
    obtain ⟨a,b⟩ := past_active x (mem_filter.mp (mem_filter.mp mx).1).1
    obtain ⟨c,g⟩ := past_active y (mem_filter.mp (mem_filter.mp my).1).1
    have eq := le_antisymm (past_max _ _ c g _ a) (past_max _ _ a b _ c)
    apply by_point i eq
    rcases adj with rfl|rfl
    · exact e
    have h := (adjacent_rel i x).1
    have j := (adjacent_rel i y).1
    have ix : height (left i) x = height (left i) y := by omega
    have si := (side (left i) x).1
    have bx := (side (left i) x).2
    have by' := (side (left i) y).2
    unfold height at ix
    rcases si with u|u <;> rw [u] at ix <;> omega
  rw [Int.card_Icc] at x
  unfold A at x
  omega

theorem edge_count65 (src : r=0 ∨ ∃ j, r=j+1 ∧ ¬ active s j i)
    (low : credit s r univ ≤ 3) (rp : r ≤ p)
    (run : ∀ k, r ≤ k → k < p → active s k i) :
    ((strip62 s p i).card:ℤ) ≤ M s p (left i) + M s p (right i) -
      M s r (left i) - M s r (right i) + 2 := by
  let A (d : D) := (strip62 s p i).filter fun x => M s r d ≤ value d x
  have sub : strip62 s p i ⊆ A (left i) ∪ A (right i) := by
    intro x m
    rcases track65 src low rp run (mem_filter.mp m).1 with q|q
    · exact mem_union_left _ (mem_filter.mpr ⟨m,q⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,q⟩)
  have c := (card_le_card sub).trans (card_union_le _ _)
  unfold A at c
  have l := strip_count65 (s:=s) (i:=i) rp (Or.inl rfl)
  have r' := strip_count65 (s:=s) (i:=i) rp (Or.inr rfl)
  omega

#print axioms edge_count65
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## ArcFlat65.lean

```lean
import ArcCount65

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r k : ℕ} {a b c d i : D}
variable {p : ℕ}

/-- At a no-deficit date, the two neighbouring maxima must already
    be large, even if the chosen direction is small. -/
lemma reserve_side65 (high : 2*(r:ℤ) ≤ mass s r univ) (i : D) :
    (r:ℤ) - bonus i - 1 ≤ 2*(M s r (left i) + M s r (right i) + M s r i) := by
  have s₀ := side_mass s r (show sides i (left i) (right i) from Or.inl ⟨rfl,rfl⟩)
  have x := travel_cap60 s r (opp i)
  have y := travel_cap60 s r (opp (left i))
  have z := travel_cap60 s r (opp (right i))
  have h : bonus (opp i) + bonus (opp (left i)) + bonus (opp (right i)) =
      1 + bonus i := by fin_cases i <;> decide
  omega

lemma trace_waste65 (prior : before60 s (p+1)) (low : credit s p univ ≤ 3)
    (one : plus s p univ = {b}) :
    (p:ℤ) + (p:ℤ)%2 ≤ 4*M s p (opp b) + 6 + 2*waste64 s p b := by
  let i := opp b
  let r := lastIdle s p i
  have rp : r ≤ p := (idle_bounds s p i).1
  have src : r=0 ∨ ∃ j, r=j+1 ∧ ¬ active s j i :=
    (Nat.eq_zero_or_pos _).imp_right (last_idle_step39 s p i)
  have run : ∀ k, r ≤ k → k < p → active s k i := (idle_bounds s p i).2.2
  have low' : credit s r univ ≤ 3 := (credit_mono s univ rp).trans low
  have cap := edge_count65 src low' rp run
  have z := (waste_lower64 one).2 i (by simp [i,four64])
  have x := reserve_side65 (prior r (by omega)) i
  have v := height_run rp run
  have h := short_step s r i
  change 2*M s r i - bonus i ≤ H s r i at h
  have u := bonus_upper s p i
  have g := (range_step49.mp (show b ∈ plus s p univ by rw [one];simp)).2
  have co : bonus i + bonus b = 1 := by unfold i;fin_cases b <;> decide
  have sign : bonus b = 0 ∨ bonus b = 1 := by unfold bonus;split <;> decide
  unfold room64 at z
  change (p:ℤ) + (p:ℤ)%2 ≤ 4*M s p i + 6 + 2*waste64 s p b
  omega

theorem flat_cost65 (prior : before60 s (p+1)) (low : credit s p univ ≤ 3)
    (one : plus s p univ = {b}) :
    20*(target61 p p - mass s p (gainSet61 p)) +
      12*(mass s p univ - 2*(p:ℤ)) + 4*paid s p b + (p:ℤ)%2 ≤ 3*(p:ℤ)+2 := by
  have z := trace_waste65 prior low one
  have x := opposite_breakdown64 one
  have y := singleton_cost64 one
  have u : 3 ≤ credit s p univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le p))
  have a := seen_le s p
  have v := singleton_delay64 one
  omega

#print axioms trace_waste65
#print axioms flat_cost65
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Arc65.lean

```lean
import ArcCost64
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {p t r u k : ℕ} {i j a b c d : D}

lemma side_ring65 (s : Strategy) (p : ℕ) (b : D) :
    M s p (left (left b)) + M s p (right (left b)) +
    M s p (left (right b)) + M s p (right (right b)) =
      2*M s p b + M s p (opp (left b)) + M s p (opp (right b)) := by
  fin_cases b <;> simp [left,right,opp] <;> ring

/-- Removing the direction opposite an ordinary singleton leaves
    only the central strip and its two neighboring strips. -/
theorem side_gap65 (one : plus s p univ = {b}) :
    paid s p (opp b) + 1 ≤ sideLate64 s p b := by
  have src : b ∈ plus s p univ := by rw [one];simp
  have sign := (range_step49.mp src).2
  have bg : bonus b + (p:ℤ)%2 = 1 := by
    have z : bonus b=0 ∨ bonus b=1 := by unfold bonus;split <;> decide
    omega
  have sym : ∀ i : D, bonus i ≠ bonus b ↔ i ∈ ({left b,right b,opp b} : Finset D) := by
    intro i
    fin_cases b <;> fin_cases i <;> decide
  have diff : b ≠ left b ∧ b ≠ right b ∧ left b ≠ right b ∧ b ≠ opp b ∧
      left b ≠ opp b ∧ right b ≠ opp b ∧ opp (left b) ≠ opp b := by fin_cases b <;> decide
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇⟩ := diff
  have need' := paid_need (c:=left b) s p {opp b} {b,left b,right b} (by simp [d₅]) (by simp [d₇])
    (by
      intro i m
      simp only [mem_insert,mem_singleton] at m ⊢
      rcases m with rfl|rfl|rfl <;> assumption)
    (by
      intro i act
      by_cases e : bonus i = bonus b
      · have y : i ∈ plus s p univ := range_step49.mpr ⟨mem_filter.mpr ⟨mem_univ _,act⟩,by omega⟩
        rw [one,mem_singleton] at y
        exact Or.inr (mem_insert.mpr (Or.inl y))
      have z := (sym i).mp e
      simp only [mem_insert,mem_singleton] at z ⊢
      tauto)
  have gains : plus s p univ ⊆ {b,left b,right b} := by rw [one];simp
  have cap := (card_le_card (strip_cover62 gains)).trans card_biUnion_le
  simp [d₁,d₂,d₃] at cap
  have l := strip_size62 s p (left b)
  have r := strip_size62 s p (right b)
  have m := strip_size62 s p b
  have total := side_ring65 s p b
  have count : bonus (left b) + bonus (right b) = 2*(1-bonus b) := by
    fin_cases b <;> decide
  have all := side_mass s p (show sides b (left b) (right b) from Or.inl ⟨rfl,rfl⟩)
  unfold need at need'
  rw [sum_singleton,show mass s p {opp b}=M s p (opp b) by unfold mass;rw [sum_singleton]] at need'
  unfold sideLate64
  omega

theorem axis_price65 (one : plus s p univ = {b}) :
    6*(target61 p p - mass s p (gainSet61 p)) +
      4*(mass s p univ - 2*(p:ℤ)) + 2 + paid s p b + paid s p (opp b) ≤ (p:ℤ) := by
  have z := singleton_delay64 one
  have y := side_gap65 one
  omega

#print axioms side_gap65
#print axioms axis_price65
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Strict65.lean

```lean
import Arc65
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {p t r k : ℕ} {b : D}

/-- The interruption of the opposite direction also has an explicit deadline. -/
theorem opposite_age65 (one : plus s p univ = {b}) :
    (lastIdle s p (opp b):ℤ) + 2*(mass s p univ - 2*(p:ℤ)) +
      2*(target61 p p - mass s p (gainSet61 p)) + 1 ≤ p := by
  have gap := side_gap65 one
  have decomp := opposite_breakdown64 one
  have price := lower_bill s p (opp b)
  have len := idle_run s p (opp b)
  have x : 2*M s p (opp b) - bonus (opp b) ≤ H s p (opp b) := short_step _ _ _
  omega

/-- For a weak sign, a singleton forces a whole preceding interval of
    simultaneous adjusted advances on both sides of the same axis. -/
theorem same_axis65 (one : plus s p univ = {b})
    (high : 2*(p:ℤ)+1 ≤ mass s p univ)
    (weak : mass s p (gainSet61 p) ≤ target61 p p)
    (early : k < p)
    (late : (p:ℤ) ≤ k + 2*(mass s p univ - 2*(p:ℤ)) +
      2*(target61 p p - mass s p (gainSet61 p)) + 1) :
    active s k b ∧ active s k (opp b) := by
  have x := opposite_age65 one
  have y := streak63 one
  exact ⟨(idle_bounds s p b).2.2 k (by omega) early,
    (idle_bounds s p (opp b)).2.2 k (by omega) early⟩

/-- The sign floor is strict as soon as its target is positive. -/
theorem sign_floor65 (prior : before60 s (t+2)) (le : k ≤ t+1) (r : ℕ) :
    5*target61 r k + min 2 (target61 r k) ≤ 6*mass s k (gainSet61 r) := by
  induction k with
  | zero =>
    have z : 0 ≤ mass s 0 (gainSet61 r) := sum_nonneg fun i _ => nonneg s 0 i
    unfold target61
    omega
  | succ p ih =>
    have z := ih (by omega)
    have step := color_step61 s r p
    have lo := prior p (by omega)
    have next := prior (p+1) (by omega)
    cases eq : (plus s p univ).card with
    | zero =>
      have := (width_ceiling49 eq).1
      omega
    | succ m =>
      split at step
      · rename_i same
        by_cases one : m=0
        · obtain ⟨i,h⟩ := card_eq_one.mp (show (plus s p univ).card=1 by omega)
          have age := axis_price65 h
          have a := bill_nonneg s p i
          have b := bill_nonneg s p (opp i)
          rw [show gainSet61 p = gainSet61 r by unfold gainSet61; rw [same]] at age
          rw [plus_mass,eq] at next
          unfold target61 at age ⊢
          omega
        unfold target61 at z ⊢
        omega
      unfold target61 at z ⊢
      omega

#print axioms opposite_age65
#print axioms same_axis65
#print axioms sign_floor65
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Latch66.lean

```lean
import Strict65
import ArcCount65
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {p t r k : ℕ} {b : D}

lemma trapped66 (one : plus s p univ = {b}) (high : 2*(r:ℤ) ≤ mass s r univ)
    (rp : r < p)
    (rb : ∀ k, r ≤ k → k < p → active s k b)
    (re : ∀ k, r ≤ k → k < p → active s k (opp b)) :
    (p:ℤ) ≤ M s r (left (opp b)) + M s r (right (opp b)) +
      M s p b + M s p (opp b) + bonus (opp b) := by
  have src : b ∈ plus s p univ := by rw [one];simp
  have act := (mem_filter.mp (range_step49.mp src).1).2
  have sign := (range_step49.mp src).2
  have a := active_mass act
  have b₁ := active_mass (rb r le_rfl rp)
  have b₂ := active_mass (re r le_rfl rp)
  have up := bonus_upper s p (opp b)
  have l := height_run rp.le rb
  have m := height_run rp.le re
  have v := side_mass s r
    (show sides (opp b) (left (opp b)) (right (opp b)) from Or.inl ⟨rfl,rfl⟩)
  rw [(opp_facts b).2] at v
  have x := travel_cap60 s r (opp (left (opp b)))
  have y := travel_cap60 s r (opp (right (opp b)))
  have eq : bonus (opp (left (opp b))) = bonus (opp b) ∧
      bonus (opp (right (opp b))) = bonus (opp b) := by fin_cases b <;> decide
  rw [eq.1] at x
  rw [eq.2] at y
  have h : bonus b = 0 ∧ bonus (opp b) = 1 ∨ bonus b = 1 ∧ bonus (opp b) = 0 := by
    fin_cases b <;> decide
  rcases h with ⟨e,f⟩|⟨e,f⟩ <;>
    rw [e] at a b₁ <;> rw [f] at b₂ <;> omega

theorem flat_axis66 (prior : before60 s (p+1)) (low : credit s p univ ≤ 3)
    (one : plus s p univ = {b}) (high : 2*(p:ℤ)+1 ≤ mass s p univ)
    (weak : mass s p (gainSet61 p) ≤ target61 p p) :
    2*(target61 p p - mass s p (gainSet61 p)) + (mass s p univ - 2*(p:ℤ))
      ≤ M s p (opp b) + 1 := by
  let r := lastIdle s p (opp b)
  have st := opposite_age65 one
  have rp : r < p := by unfold r;omega
  have re : ∀ k, r ≤ k → k < p → active s k (opp b) := (idle_bounds s p (opp b)).2.2
  by_cases e : lastIdle s p b ≤ r
  · have rb : ∀ k, r ≤ k → k < p → active s k b := fun k u v =>
      (idle_bounds s p b).2.2 k (e.trans u) v
    have src : r=0 ∨ ∃ j, r=j+1 ∧ ¬ active s j (opp b) :=
      (Nat.eq_zero_or_pos _).imp_right (last_idle_step39 s p (opp b))
    have low' : credit s r univ ≤ 3 := (credit_mono s univ rp.le).trans low
    have cap := edge_count65 src low' rp.le re
    have gap := (waste_lower64 one).2 (opp b) (by simp [four64])
    have trap := trapped66 one (prior r (by omega)) rp rb re
    have bal := singleton_balance64 one
    have cost : 3 ≤ credit s p univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le p))
    have seen' := seen_le s p
    unfold room64 at gap
    unfold breadth50 at bal
    omega
  have age := streak63 one
  have u := height_run rp.le re
  have v := bonus_upper s p (opp b)
  have w : 2*M s r (opp b) - bonus (opp b) ≤ H s r (opp b) := short_step _ _ _
  have y := nonneg s r (opp b)
  omega

theorem flat_price66 (prior : before60 s (p+1)) (low : credit s p univ ≤ 3)
    (one : plus s p univ = {b}) (high : 2*(p:ℤ)+1 ≤ mass s p univ)
    (weak : mass s p (gainSet61 p) ≤ target61 p p) :
    7*(target61 p p - mass s p (gainSet61 p)) + 4*(mass s p univ - 2*(p:ℤ)) +
      paid s p b ≤ p := by
  have opp' := flat_axis66 prior low one high weak
  have axis := singleton_axis64 one
  have price := singleton63 one
  have cost : 3 ≤ credit s p univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le p))
  unfold breadth50 at axis
  omega

#print axioms trapped66
#print axioms flat_axis66
#print axioms flat_price66
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Roof66.lean

```lean
import Latch66
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {p t r k : ℕ} {b : D}

/-- When credit is still at the minimum, both signs achieve the
    six-sevenths bound up to a parity correction. -/
theorem flat_floor66 (prior : before60 s (t+2)) (le : k ≤ t+1)
    (low : credit s k univ ≤ 3) (r : ℕ) :
    6*target61 r k ≤ 7*mass s k (gainSet61 r) + 1 + (r:ℤ)%2 := by
  induction k with
  | zero =>
    have z : 0 ≤ mass s 0 (gainSet61 r) := sum_nonneg fun i _ => nonneg s 0 i
    unfold target61
    omega
  | succ p ih =>
    have low' : credit s p univ ≤ 3 := (credit_mono s univ (Nat.le_succ p)).trans low
    have z := ih (by omega) low'
    have step := color_step61 s r p
    have lo := prior p (by omega)
    have next := prior (p+1) (by omega)
    cases eq : (plus s p univ).card with
    | zero =>
      have := (width_ceiling49 eq).1
      omega
    | succ m =>
      split at step
      · rename_i same
        by_cases one : m=0
        · obtain ⟨i,h⟩ := card_eq_one.mp (show (plus s p univ).card=1 by omega)
          rw [plus_mass,eq] at next
          have cols : gainSet61 p = gainSet61 r := by unfold gainSet61;rw [same]
          by_cases weak : mass s p (gainSet61 p) ≤ target61 p p
          · have age := flat_price66 (fun j l => prior j (by omega)) low' h (by omega) weak
            have a := bill_nonneg s p i
            rw [cols] at age
            unfold target61 at age ⊢
            omega
          rw [cols] at weak
          unfold target61 at weak ⊢
          omega
        unfold target61 at z ⊢
        omega
      unfold target61 at z ⊢
      omega

#print axioms flat_floor66
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Tail63.lean

```lean
import Adjacent63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


theorem pure_width63 (s : Strategy) (le : r ≤ t)
    (pair : ∀ j, r ≤ j → j < t → (plus s j univ).card=2) :
    mass s t univ + 2*r = mass s r univ + 2*t := by
  induction t,le using Nat.le_induction with
  | base => rfl
  | succ k lt ih =>
    have m := ih (fun j a b => pair j a (by omega))
    have step := plus_mass s k univ
    have x := pair k lt (by omega)
    omega

structure Tail63 (s : Strategy) (t p q : ℕ) : Prop where
  room : p+3 ≤ q
  early : q < t
  parity : (q:ℤ)%2 ≠ (t:ℤ)%2
  one : (plus s q univ).card=1
  count : mass s q univ=2*(q:ℤ)+1
  pair : ∀ j, q < j → j ≤ t → (plus s j univ).card=2
  exact : ∀ j, q < j → j ≤ t+1 → mass s j univ=2*(j:ℤ)

/-- The last non-pair preceding the final pair must be another
singleton of the same sign as the last step. Its next pair is therefore
centered, and mass has no surplus throughout the pure pair tail. -/
theorem tail_exists63 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) (w : Cross61 s t p) :
    ∃ q, Tail63 s t p q := by
  let A := (range t).filter (fun j => (plus s j univ).card≠2)
  have room := gap61 h prior w.early w.parity w.one
  have step := (crossing_sandwich63 w prior).2
  have m : p+1 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  obtain ⟨q,e,top⟩ := exists_max_image A id ⟨p+1,m⟩
  have pq : p+1 ≤ q := top _ m
  have qt := mem_range.mp (mem_filter.mp e).1
  have off := (mem_filter.mp e).2
  obtain ⟨start,final,two,_⟩ := first_dip50 (prior t (by omega))
    (by have := prior (t+1) (by omega);omega) dip
  have pair (j : ℕ) (l : q < j) (u : j ≤ t) : (plus s j univ).card=2 := by
    by_cases last : j=t
    · rwa [last]
    by_contra ne
    exact l.not_ge (top _ (mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩))
  have exact' (j : ℕ) (l : q < j) (u : j ≤ t+1) : mass s j univ=2*(j:ℤ) := by
    have z := pure_width63 s u (fun i ji it => pair i (by omega) (by omega))
    omega
  have one : (plus s q univ).card=1 := by
    have x := exact' (q+1) (by omega) (by omega)
    have y := prior q (by omega)
    have z := plus_mass s q univ
    by_contra! ne
    have t0 := (width_ceiling49 (s:=s) (t:=q) (by omega)).1
    omega
  have par : (q:ℤ)%2 ≠ (t:ℤ)%2 := by
    intro same
    have y := after_three63 one (fun i l => prior i (by omega))
      (w.later q (by omega) (by omega)).le same
    have z := pair (q+1) (by omega) (by omega)
    omega
  have diff := w.parity
  have size := exact' (q+1) (by omega) (by omega)
  have turn := plus_mass s q univ
  have r : p+3 ≤ q := by
    have n : p+1 ≠ q := by intro f; rw [f] at step; omega
    omega
  exact ⟨q,r,qt,par,one,by omega,pair,exact'⟩

#print axioms tail_exists63

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Reboot63.lean

```lean
import Restart63
import Tail63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


/-- A gain across the opposite singleton, if absent at the prior
eligible date, consumes a permanent unit of global credit. -/
theorem reboot63 (absent : d ∉ plus s t univ)
    (one : plus s (t+1) univ = {opp d})
    (again : d ∈ plus s (t+2) univ) :
    credit s t univ + 1 ≤ credit s (t+2) univ := by
  have u := (range_step49.mp again).2
  have v : bonus d = 0 ∨ bonus d = 1 := by unfold bonus; split <;> simp
  have off : ¬active s t d := fun h => absent (range_step49.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h⟩,by omega⟩)
  have on : active s (t+2) d := (mem_filter.mp (range_step49.mp again).1).2
  by_contra! low
  have flat := credit_mono s univ (Nat.le_succ t)
  have flat' := credit_mono s univ (Nat.le_succ (t+1))
  change credit s t univ ≤ credit s (t+1) univ at flat
  change credit s (t+1) univ ≤ credit s (t+2) univ at flat'
  by_cases e : active s (t+1) d
  · obtain ⟨i,n,c,h⟩ := restart63 off e (by omega)
    rcases h with g|g
    · have y := (range_step49.mp g).2
      omega
    exact n (mem_singleton.mp (one ▸ g))
  obtain ⟨i,n,c,h⟩ := restart63 e on
    (show credit s (t+2) univ ≤ credit s (t+1) univ by omega)
  rcases h with g|g
  · exact n (mem_singleton.mp (one ▸ g))
  have y := (range_step49.mp g).2
  omega

theorem fork_price63 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (three : (plus s (t+2) univ).card = 3) :
    credit s t univ + 1 ≤ credit s (t+2) univ := by
  obtain ⟨_,bd,cd,_,_⟩ := labels60 h.side
  have m : d ∈ gainSet61 t := by rw [fork_set61 h];simp
  have eq : plus s (t+2) univ = gainSet61 t := by
    apply eq_of_subset_of_card_le
    · intro i v
      have p := (range_step49.mp v).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [three]
    unfold gainSet61
    rcases show (t:ℤ)%2=0 ∨ (t:ℤ)%2=1 by omega with e|e <;> rw [e] <;> decide
  apply reboot63 (d:=d)
  · rw [h.first]
    simp [Ne.symm bd,Ne.symm cd]
  · rw [h.second,←(only_center60 h prior).1,(opp_facts a).2]
  rwa [eq]

#print axioms reboot63
#print axioms fork_price63

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Drop64.lean

```lean
import Tail63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


structure FinalDrop64 (s : Strategy) (t p r : ℕ) : Prop where
  room : p+2 ≤ r
  late : r+2 ≤ t
  parity : (r:ℤ)%2 = (t:ℤ)%2
  massBefore : mass s r univ = 2*(r:ℤ)+1
  pair : (plus s r univ).card=2
  one : (plus s (r+1) univ).card=1
  flat : ∀ k, r < k → k ≤ t → (k:ℤ)%2 = (t:ℤ)%2 → mass s k univ = 2*(k:ℤ)

/-- The last loss of a positive two-step surplus before the dip
has to be a second centered fork, with exactly one unit to lose. -/
theorem final_drop64 (prior : before60 s (t+2))
    (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) (w : Cross61 s t p) :
    ∃ r, FinalDrop64 s t p r := by
  classical
  let A := (range t).filter (fun j : ℕ => (j:ℤ)%2=(t:ℤ)%2 ∧ 2*(j:ℤ) < mass s j univ)
  have start := prior t (by omega)
  have last := (first_dip50 start (by have := prior (t+1) (by omega);omega) dip).1
  have up := w.high
  have m : p ∈ A := mem_filter.mpr ⟨mem_range.mpr w.early,w.parity,by omega⟩
  obtain ⟨r,e,top⟩ := exists_max_image A id ⟨p,m⟩
  have pr : p ≤ r := top _ m
  have rt := mem_range.mp (mem_filter.mp e).1
  obtain ⟨same,high⟩ := (mem_filter.mp e).2
  have later (k : ℕ) (l : r < k) (b : k ≤ t) (c : (k:ℤ)%2=(t:ℤ)%2) :
      mass s k univ=2*(k:ℤ) := by
    by_cases eq : k=t
    · rwa [eq]
    have s0 := prior k (by omega)
    by_contra ne
    exact l.not_ge (top _ (mem_filter.mpr ⟨mem_range.mpr (by omega),c,by omega⟩))
  have low := later (r+2) (by omega) (by omega) (by omega)
  have pre := prior (r+1) (by omega)
  have z := plus_mass s r univ
  have y := plus_mass s (r+1) univ
  change mass s (r+2) univ = _ at y
  have pos : 1 ≤ (plus s (r+1) univ).card := by
    by_contra! e
    have c := (width_ceiling49 (s:=s) (t:=r+1) (by omega)).1
    omega
  have left : 2 ≤ (plus s r univ).card := by
    by_contra! few
    have e : (plus s r univ).card=1 := by
      by_contra ne
      have c := (width_ceiling49 (s:=s) (t:=r) (by omega)).1
      omega
    have deficit : mass s r (gainSet61 t) ≤ target61 t r := by
      rcases pr.eq_or_lt with q|q
      · rw [←q]
        have x := w.eq
        have v := w.parity
        unfold target61
        omega
      exact (w.later r q (by omega)).le
    have c := after_three63 e (fun k l => prior k (by omega)) deficit same
    omega
  have kp := w.parity
  have strict : p < r := by
    have y := w.one
    by_contra! x
    rw [show p=r by omega] at y
    omega
  exact ⟨r,by omega,by omega,same,by omega,by omega,by omega,later⟩

theorem no_late_single64 (u : FinalDrop64 s t p r) (prior : before60 s (t+2))
    (l : r < k) (b : k ≤ t) (c : (k:ℤ)%2=(t:ℤ)%2) :
    2 ≤ (plus s k univ).card := by
  have x := u.flat k l b c
  have y := prior (k+1) (by omega)
  have z := plus_mass s k univ
  omega

#print axioms final_drop64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Compare64.lean

```lean
import Drop64
import Reboot63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


/-- After the last loss, the shortfall of the first sign cannot
increase. At an eligible date a triple cuts the shortfall by one. -/
theorem final_monotone64 (u : FinalDrop64 s t p r) (prior : before60 s (t+2))
    (l : r ≤ k) (b : k ≤ t) :
    target61 t (k+1) - mass s (k+1) (gainSet61 t) ≤
    target61 t k - mass s k (gainSet61 t) := by
  have x := color_step61 s t k
  unfold target61
  split at x
  · rename_i same
    have y : 2 ≤ (plus s k univ).card := by
      rcases l.eq_or_lt with e|e
      · rw [←e,u.pair]
      exact no_late_single64 u prior e b same
    omega
  omega

theorem final_compare64 (u : FinalDrop64 s t p r) (prior : before60 s (t+2)) {j : ℕ}
    (l : r ≤ j) (bound : j ≤ k) (b : k ≤ t+1) :
    target61 t k - mass s k (gainSet61 t) ≤
    target61 t j - mass s j (gainSet61 t) := by
  induction k,bound using Nat.le_induction with
  | base => exact le_rfl
  | succ m jm ih =>
    exact (final_monotone64 u prior (l.trans jm) (by omega)).trans (ih (by omega))

theorem matching_pair64 (h : Fork60 s t a b c d) (prior : before60 s (t+3))
    (two : (plus s (t+2) univ).card=2) :
    plus s (t+2) univ = {b,c} := by
  obtain ⟨i,j,k,l,w⟩ := reverse_exists62 (s:=s) (t:=t+1)
    (by rw [h.second,card_singleton]) two
  have opp1 := only_center60 h (fun x g => prior x (by omega))
  have opp2 := reverse_center62 w prior
  have eq : i=a := by simpa using w.first.symm.trans h.second
  rw [eq] at opp2
  change plus s (t+1+1) univ = _
  rw [w.second]
  rcases opp1.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases opp2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | rfl | apply pair_comm

#print axioms final_compare64
#print axioms matching_pair64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Surge64.lean

```lean
import Compare64

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


/-- A triple immediately after the preceding loss costs one unit
of credit and simultaneously uses one unit of the deficient color.
Consequently the color had to be short by at least three. -/
theorem surge64 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) (three : (plus s (r+2) univ).card=3) :
    4 ≤ credit s t univ ∧
    3 ≤ target61 t r - mass s r (gainSet61 t) := by
  have rt := u.late
  obtain ⟨i,j,k,l,w⟩ := fork_exists60 u.pair u.one
  have rise := fork_price63 w (fun x g => prior x (by omega)) three
  have base : 3 ≤ credit s r univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le r))
  have mono : credit s (r+2) univ ≤ credit s t univ := credit_mono s _ rt
  have close := centered_color61 h (only_center60 h prior).1
  have less := final_compare64 u prior (show r ≤ r+3 by omega) (show r+3 ≤ t+1 by omega) le_rfl
  have s₁ := color_step61 s t r
  have s₂ := color_step61 s t (r+1)
  have s₃ := color_step61 s t (r+2)
  have co := u.parity
  rw [if_pos co,u.pair] at s₁
  rw [if_neg (by omega)] at s₂
  rw [if_pos (by omega),three] at s₃
  change mass s (r+2) (gainSet61 t) = _ at s₂
  change mass s (r+3) (gainSet61 t) = _ at s₃
  unfold target61 at less close ⊢
  omega

/-- Each first dip requires a separate earlier centered pair/singleton.
Either the very same pair returns, or the return of all three directions
forces the preceding color shortfall and credit increases. -/
theorem precursor64 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) :
    ∃ i, Fork60 s r i (left i) (right i) (opp i) ∧
      (plus s (r+2) univ = {left i,right i} ∨
       (plus s (r+2) univ).card = 3 ∧ 4 ≤ credit s t univ ∧
       3 ≤ target61 t r - mass s r (gainSet61 t)) := by
  have rt := u.late
  obtain ⟨i,j,k,l,w⟩ := fork_exists60 u.pair u.one
  have small : before60 s (r+2) := fun x g => prior x (by omega)
  have side := only_center60 w small
  have standard : Fork60 s r i (left i) (right i) (opp i) := by
    rw [side.1]
    rcases side.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact w
    exact exchange60 w
  refine ⟨i,standard,?_⟩
  have same := u.parity
  have low := no_late_single64 u prior (show r < r+2 by omega) rt (by omega)
  have top := gains_three61 s (r+2)
  by_cases e : (plus s (r+2) univ).card = 2
  · exact Or.inl (matching_pair64 standard (fun x g => prior x (by omega)) e)
  have q : (plus s (r+2) univ).card = 3 := by omega
  exact Or.inr ⟨q,surge64 h prior u q⟩

#print axioms precursor64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Bursts64.lean

```lean
import Surge64

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


noncomputable def bursts64 (s : Strategy) (t r k : ℕ) : Finset ℕ :=
  (range k).filter (fun j : ℕ => r ≤ j ∧ (j:ℤ)%2=(t:ℤ)%2 ∧ (plus s j univ).card=3)

theorem burst_count64 (u : FinalDrop64 s t p r) (prior : before60 s (t+2))
    (lo : r ≤ k) (hi : k ≤ t+1) :
    ((bursts64 s t r k).card:ℤ) + (target61 t k - mass s k (gainSet61 t)) =
      target61 t r - mass s r (gainSet61 t) := by
  induction k,lo using Nat.le_induction with
  | base =>
    have none : bursts64 s t r r = ∅ := by
      ext j
      simp [bursts64]
      omega
    simp [none]
  | succ j le ih =>
    have pre := ih (by omega)
    have step := color_step61 s t j
    have cap := gains_three61 s j
    have size : (bursts64 s t r (j+1)).card =
        (bursts64 s t r j).card +
        if (j:ℤ)%2=(t:ℤ)%2 ∧ (plus s j univ).card=3 then 1 else 0 := by
      unfold bursts64
      rw [range_add_one,filter_insert]
      simp only [le,true_and]
      split
      · rw [card_insert_of_notMem (by simp)]
      simp
    unfold target61 at pre ⊢
    split at step
    · rename_i same
      have few : 2 ≤ (plus s j univ).card := by
        rcases le.eq_or_lt with e|e
        · rw [←e,u.pair]
        exact no_late_single64 u prior e (by omega) same
      split at size
      · omega
      omega
    split at size <;> omega

theorem burst_budget64 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) :
    ((bursts64 s t r (t+1)).card:ℤ) + credit s t univ - 2 ≤
      target61 t r - mass s r (gainSet61 t) := by
  have late := u.late
  have x := burst_count64 u prior (show r ≤ t+1 by omega) le_rfl
  have y := centered_color61 h (only_center60 h prior).1
  omega

/-- Every complete pair of steps strictly after the previous loss
and before the terminal pair is either 2,2 or 3,1 on ordinary gains. -/
theorem options64 (u : FinalDrop64 s t p r) (prior : before60 s (t+2))
    (l : r < k) (b : k < t) (c : (k:ℤ)%2=(t:ℤ)%2) :
    ((plus s k univ).card=2 ∧ (plus s (k+1) univ).card=2) ∨
    (k ∈ bursts64 s t r (t+1) ∧ (plus s k univ).card=3 ∧
      (plus s (k+1) univ).card=1) := by
  have low := no_late_single64 u prior l b.le c
  have top := gains_three61 s k
  have f := u.flat k l b.le c
  have g := u.flat (k+2) (by omega) (by omega) (by omega)
  have first := plus_mass s k univ
  have second := plus_mass s (k+1) univ
  change mass s (k+2) univ = _ at second
  by_cases y : (plus s k univ).card=2
  · exact Or.inl ⟨y,by omega⟩
  exact Or.inr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),l.le,c,by omega⟩,by omega,by omega⟩

#print axioms burst_budget64
#print axioms options64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Duration64.lean

```lean
import Bursts64
import Singleton63

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


theorem last_shortfall64 (h : Fork60 s t a b c d) (prior : before60 s (t+2)) :
    ∃ k i, k+4 ≤ t ∧ (k:ℤ)%2=(t:ℤ)%2 ∧ plus s k univ = {i} ∧
      (∀ j, k < j → j ≤ t → (j:ℤ)%2=(t:ℤ)%2 → 2 ≤ (plus s j univ).card) ∧
      target61 t t - mass s t (gainSet61 t) ≤
      target61 k k - mass s k (gainSet61 k) + 1 := by
  obtain ⟨p,w⟩ := cross_exists61 h (only_center60 h prior).1 prior
  let A := (range t).filter (fun k : ℕ => (k:ℤ)%2=(t:ℤ)%2 ∧ (plus s k univ).card=1)
  have m : p ∈ A := mem_filter.mpr ⟨mem_range.mpr w.early,w.parity,w.one⟩
  obtain ⟨k,e,top⟩ := exists_max_image A id ⟨p,m⟩
  have kt := mem_range.mp (mem_filter.mp e).1
  obtain ⟨same,one⟩ := (mem_filter.mp e).2
  obtain ⟨i,g⟩ := card_eq_one.mp one
  have many (j : ℕ) (l : k < j) (b : j ≤ t) (c : (j:ℤ)%2=(t:ℤ)%2) :
      2 ≤ (plus s j univ).card := by
    by_cases eq : j=t
    · rw [eq,h.first,card_pair (labels60 h.side).1]
    by_contra! few
    have pos := prior j (by omega)
    have y : (plus s j univ).card=1 := by
      by_contra ne
      have z := (width_ceiling49 (s:=s) (t:=j) (by omega)).1
      omega
    exact l.not_ge (top _ (mem_filter.mpr ⟨mem_range.mpr (by omega),c,y⟩))
  refine ⟨k,i,gap61 h prior kt same one,same,g,many,?_⟩
  have same' : gainSet61 k = gainSet61 t := by unfold gainSet61;rw [same]
  rw [same']
  have aux (j : ℕ) (kj : k+1 ≤ j) (jt : j ≤ t) :
      target61 t j - mass s j (gainSet61 t) ≤
      target61 k k - mass s k (gainSet61 t) + 1 := by
    induction j,kj using Nat.le_induction with
    | base =>
      have step := color_step61 s t k
      rw [if_pos same,one] at step
      unfold target61
      omega
    | succ j lo ih =>
      have z := ih (by omega)
      have step := color_step61 s t j
      unfold target61 at z ⊢
      split at step
      · rename_i x
        have q := many j (by omega) (by omega) x
        omega
      omega
  exact aux t kt le_rfl

/-- A six-turn cost for every intervening triple and every unit
of accumulated credit beyond the base two. -/
theorem duration64 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) :
    ∃ k i, k+4 ≤ r ∧ (k:ℤ)%2=(t:ℤ)%2 ∧ plus s k univ = {i} ∧
      (lastIdle s k i:ℤ) + 6*(((bursts64 s t r (t+1)).card:ℤ) + credit s t univ - 2)
        + 2 ≤ r := by
  have cap := burst_budget64 h prior u
  have rt := u.late
  obtain ⟨i,j,l,m,g⟩ := fork_exists60 u.pair u.one
  obtain ⟨k,e,lt,co,one,_,less⟩ := last_shortfall64 g (fun x f => prior x (by omega))
  have same := u.parity
  have eq : gainSet61 r = gainSet61 t := by unfold gainSet61;rw [same]
  rw [eq] at less
  have x := streak63 one
  have y := prior (k+1) (by omega)
  rw [plus_mass,one,card_singleton] at y
  unfold target61 at less cap x
  exact ⟨k,e,lt,by omega,one,by omega⟩

#print axioms duration64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Bridge64.lean

```lean
import Duration64
import ArcCost64

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


/-- At the latest singleton on this sign before the earlier loss,
both bounds on lateness hold for the very same direction and date. -/
theorem duration_plus64 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) :
    ∃ k i, k+4 ≤ r ∧ (k:ℤ)%2=(t:ℤ)%2 ∧ plus s k univ = {i} ∧
      max ((lastIdle s k i:ℤ)+2) (paid s k i + sideLate64 s k i + 3) +
      6*(((bursts64 s t r (t+1)).card:ℤ) + credit s t univ - 2) ≤ r := by
  have cap := burst_budget64 h prior u
  have rt := u.late
  obtain ⟨i,j,l,m,g⟩ := fork_exists60 u.pair u.one
  obtain ⟨k,e,lt,co,one,_,less⟩ := last_shortfall64 g (fun x f => prior x (by omega))
  have same := u.parity
  have eq : gainSet61 r = gainSet61 t := by unfold gainSet61;rw [same]
  rw [eq] at less
  have x := streak63 one
  have cost := singleton_delay64 one
  have y := prior (k+1) (by omega)
  rw [plus_mass,one,card_singleton] at y
  unfold target61 at less cap x cost
  exact ⟨k,e,lt,by omega,one,by omega⟩

/-- The final non-pair is exactly the singleton in the preceding
loss if and only if there were no intervening 3,1 steps. -/
theorem bridge64 (u : FinalDrop64 s t p r) (z : Tail63 s t p q)
    (prior : before60 s (t+2)) :
    r+1 ≤ q ∧
    (q = r+1 ↔ bursts64 s t r (t+1) = ∅) ∧
    (r+1 < q → ∃ j, q=j+1 ∧ j ∈ bursts64 s t r (t+1)) := by
  have rt := u.late
  have qt := z.early
  have v := u.one
  have pq : r+1 ≤ q := by
    by_contra! early
    have c := z.pair (r+1) early (by omega)
    omega
  have op := z.parity
  have last (h : r+1 < q) : ∃ j, q=j+1 ∧ j ∈ bursts64 s t r (t+1) := by
    let j := q-1
    have e : q=j+1 := by unfold j;omega
    refine ⟨j,e,?_⟩
    rcases options64 u prior (show r < j by omega) (by omega) (by omega) with y|y
    · rw [←e,z.one] at y
      omega
    exact y.1
  refine ⟨pq,⟨?_,?_⟩,last⟩
  · intro eq
    apply eq_empty_iff_forall_notMem.mpr
    intro j w
    obtain ⟨m,jr,c,inc⟩ := mem_filter.mp w
    have ub := mem_range.mp m
    have g : r < j := by
      by_contra! h
      rw [show j=r by omega,u.pair] at inc
      omega
    have two := z.pair j (by omega) (by omega)
    omega
  intro none
  by_contra! ne
  obtain ⟨j,_,m⟩ := last (by omega)
  rw [none] at m
  exact notMem_empty _ m

#print axioms duration_plus64
#print axioms bridge64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Timeline64.lean

```lean
import Bridge64

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


lemma burst_spacing64 (h : Fork60 s t a b c d)
    (kt : k ≤ t) (same : (k:ℤ)%2=(t:ℤ)%2)
    (start : ∀ j ∈ bursts64 s t r (t+1), k ≤ j) :
    k + 2*(bursts64 s t r (t+1)).card ≤ t := by
  have fact (j : ℕ) (m : j ∈ bursts64 s t r (t+1)) :
      k ≤ j ∧ j < t ∧ (j:ℤ)%2=(t:ℤ)%2 := by
    obtain ⟨w,_,par,three⟩ := mem_filter.mp m
    have ub := mem_range.mp w
    have y : j ≠ t := by
      intro e
      rw [e,h.first,card_pair (labels60 h.side).1] at three
      omega
    exact ⟨start j m,by omega,par⟩
  have cap : (bursts64 s t r (t+1)).card ≤ (range ((t-k)/2)).card := by
    apply card_le_card_of_injOn (fun j => (j-k)/2)
    · intro j m
      obtain ⟨l,g,c⟩ := fact j m
      exact mem_range.mpr (show (j-k)/2 < (t-k)/2 by omega)
    intro i x j y eq
    obtain ⟨a₁,b₁,c₁⟩ := fact i x
    obtain ⟨a₂,b₂,c₂⟩ := fact j y
    change (i-k)/2=(j-k)/2 at eq
    omega
  rw [card_range] at cap
  omega

theorem burst_time64 (h : Fork60 s t a b c d) (u : FinalDrop64 s t p r) :
    r+2 + 2*(bursts64 s t r (t+1)).card ≤ t := by
  have same := u.parity
  apply burst_spacing64 h (r:=r) u.late (by omega)
  intro j m
  obtain ⟨_,l,par,three⟩ := mem_filter.mp m
  have y : j≠r := by
    intro e
    rw [e,u.pair] at three
    omega
  omega

/-- The intervening 3,1 pairs cost two actual dates each, in addition
to six earlier dates forced by the last single gain on their sign. -/
theorem total_time64 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) :
    8*((bursts64 s t r (t+1)).card:ℤ) + 6*(credit s t univ - 2) + 5 ≤ t := by
  obtain ⟨k,i,_,_,one,cost⟩ := duration_plus64 h prior u
  have len := burst_time64 h u
  have paid' := bill_nonneg s k i
  have side := side_nonneg64 one
  omega

#print axioms total_time64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Contained64.lean

```lean
import Timeline64

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


theorem stop_deficit64 (stop : Contained (play s n)) :
    mass s n univ + credit s n univ ≤ (rim (burn s n)).card ∧
    mass s n univ < 2*(n:ℤ) := by
  have z : front s n univ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨m,i,_,g⟩ := mem_filter.mp h
    exact quiet stop le_rfl i (active_iff.mpr ⟨x,m,g⟩)
  have low : 3 ≤ credit s n univ := (first_credit s).trans (credit_mono s univ (Nat.zero_le n))
  have seen := final_guards stop n
  have late := seen_le s n
  unfold credit at low ⊢
  rw [z,card_empty] at low ⊢
  omega

theorem locate64 (s : Strategy) (bad : mass s n univ < 2*(n:ℤ)) :
    ∃ t, t+2 ≤ n ∧ before60 s (t+2) ∧ mass s (t+2) univ < 2*((t:ℤ)+2) := by
  classical
  let A := (range (n+1)).filter (fun j : ℕ => mass s j univ < 2*(j:ℤ))
  have m : n ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩
  obtain ⟨k,e,low⟩ := exists_min_image A id ⟨n,m⟩
  obtain ⟨l,u⟩ := mem_filter.mp e
  have le := mem_range.mp l
  have two : 2 ≤ k := by
    by_contra! early
    rcases show k=0 ∨ k=1 by omega with eq|eq
    · have y : 0 ≤ mass s 0 univ := sum_nonneg fun i _ => nonneg s 0 i
      rw [eq] at u
      omega
    have y := mass_one s
    rw [eq] at u
    omega
  obtain ⟨t,rfl⟩ : ∃ t, k=t+2 := ⟨k-2,by omega⟩
  refine ⟨t,by omega,?_,by omega⟩
  intro j g
  by_contra! q
  exact g.not_ge (low _ (mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩))

/-- At containment the first deficit has used at least twice its
starting date plus the realized credit and three further guards. -/
theorem terminal_cost64 (stop : Contained (play s n)) (tn : t+2 ≤ n)
    (prior : before60 s (t+2)) (dip : mass s (t+2) univ < 2*((t:ℤ)+2)) :
    2*(t:ℤ)+3+credit s t univ ≤ (rim (burn s n)).card := by
  have final := (stop_deficit64 stop).1
  have c : credit s t univ ≤ credit s n univ := credit_mono s univ (by omega)
  have m : mass s (t+2) univ ≤ mass s n univ := sum_le_sum fun i _ => peak_mono _ _ tn
  have x := first_dip50 (prior t (by omega)) (by have := prior (t+1) (by omega);omega) dip
  have y := plus_mass s (t+1) univ
  change mass s (t+2) univ = _ at y
  omega

theorem containment_trace64 (stop : Contained (play s n)) :
    ∃ t p r q, t+2 ≤ n ∧ before60 s (t+2) ∧ mass s (t+2) univ < 2*((t:ℤ)+2) ∧
      Cross61 s t p ∧ FinalDrop64 s t p r ∧ Tail63 s t p q ∧
      8*((bursts64 s t r (t+1)).card:ℤ) + 6*(credit s t univ - 2) + 5 ≤ t ∧
      2*(t:ℤ)+3+credit s t univ ≤ (rim (burn s n)).card ∧
      16*((bursts64 s t r (t+1)).card:ℤ)+13*credit s t univ-11 ≤
        (rim (burn s n)).card := by
  obtain ⟨t,tn,prior,dip⟩ := locate64 s (stop_deficit64 stop).2
  obtain ⟨a,h⟩ := dip_center60 prior dip
  obtain ⟨p,w⟩ := cross_exists61 h (only_center60 h prior).1 prior
  obtain ⟨r,u⟩ := final_drop64 prior dip w
  obtain ⟨q,z⟩ := tail_exists63 h prior dip w
  have x := total_time64 h prior u
  have y := terminal_cost64 stop tn prior dip
  exact ⟨t,p,r,q,tn,prior,dip,w,u,z,x,y,by omega⟩

#print axioms containment_trace64

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Receipt65.lean

```lean
import Contained64
import Arc65

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


theorem total_time65 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) :
    8*((bursts64 s t r (t+1)).card:ℤ) + 6*(credit s t univ - 2) + 6 ≤ t ∧
    ((bursts64 s t r (t+1)).Nonempty →
      8*((bursts64 s t r (t+1)).card:ℤ) + 14 ≤ t) := by
  obtain ⟨k,i,_,_,one,cost⟩ := duration_plus64 h prior u
  have len := burst_time64 h u
  have paid' := bill_nonneg s k i
  have other := bill_nonneg s k (opp i)
  have side := side_gap65 one
  have c : 3 ≤ credit s t univ := (first_credit s).trans (credit_mono s _ (Nat.zero_le _))
  refine ⟨by omega,?_⟩
  rintro ⟨j,w⟩
  by_cases high : 4 ≤ credit s t univ
  · omega
  obtain ⟨m,y,g⟩ := precursor64 h prior u
  have pair : (plus s (r+2) univ).card = 2 := by
    rcases g with e|e
    · rw [e,card_pair (different m).2.2]
    omega
  have same := u.parity
  have first (v : ℕ) (e : v ∈ bursts64 s t r (t+1)) : r+4 ≤ v ∧ v < t := by
    obtain ⟨a',b',c',d'⟩ := mem_filter.mp e
    have top := mem_range.mp a'
    have miss : v ≠ r := by intro x; rw [x,u.pair] at d'; omega
    have miss' : v ≠ r+2 := by intro x; rw [x,pair] at d'; omega
    have final : v ≠ t := by
      intro x
      rw [x,h.first,card_pair (labels60 h.side).1] at d'
      omega
    omega
  have f := first j w
  have z := burst_spacing64 h (r:=r) (show r+4 ≤ t by omega) (by omega)
    (fun v e => (first v e).1)
  omega

/-- A necessary history and guard budget for containment. All dates
and gain counts concern the actual strategy, without normalization. -/
theorem containment_trace65 (stop : Contained (play s n)) :
    ∃ t p r q, t+2 ≤ n ∧ before60 s (t+2) ∧ mass s (t+2) univ < 2*((t:ℤ)+2) ∧
      Cross61 s t p ∧ FinalDrop64 s t p r ∧ Tail63 s t p q ∧
      8*((bursts64 s t r (t+1)).card:ℤ) + 6*(credit s t univ - 2) + 6 ≤ t ∧
      2*(t:ℤ)+3+credit s t univ ≤ (rim (burn s n)).card ∧
      16*((bursts64 s t r (t+1)).card:ℤ)+13*credit s t univ-9 ≤
        (rim (burn s n)).card := by
  obtain ⟨t,p,r,q,tn,prior,dip,w,u,z,_,y,_⟩ := containment_trace64 stop
  obtain ⟨a,h⟩ := dip_center60 prior dip
  have x := (total_time65 h prior u).1
  exact ⟨t,p,r,q,tn,prior,dip,w,u,z,x,y,by omega⟩

#print axioms total_time65
#print axioms containment_trace65

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Stale65.lean

```lean
import Continue49
import SplitProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


lemma single_link65 {x y z : V} (no : ¬branches x d)
    (edge : y ∈ forward x d) (back : z ∈ nbrs y)
    (same : height d z = height d x) : z = x := by
  obtain ⟨a,b⟩ := mem_filter.mp edge
  rcases x with ⟨i,j,u⟩
  fin_cases d <;> fin_cases u <;> simp [branches,sgn,bit] at no
  all_goals
    simp [nbrs] at a
    rcases a with rfl|rfl|rfl <;> simp [height,sgn,value,X,Y,Z,bit] at b
    all_goals try omega
    all_goals
      simp [nbrs] at back
      rcases back with rfl|rfl|rfl <;>
        simp [height,sgn,value,X,Y,Z,bit] at same ⊢ <;> omega

/-- A newly burned point arriving at an old support line, away
from all advancing faces, forces a strict increase in credit whenever
its outward link has a unique predecessor at the support level. -/
theorem stale65 {x : V} (fresh : x ∈ burn s (t+1)) (new : x ∉ burn s t)
    (inside : x ∉ front s t univ) (level : height d x = H s (t+1) d)
    (single : ¬branches x d) :
    credit s t univ + 1 ≤ credit s (t+1) univ := by
  obtain ⟨y,hy,_⟩ := forward_one d x
  obtain ⟨edge,rise⟩ := mem_filter.mp hy
  have top : past (burn s (t+1)) d y := by
    intro z m
    have a : height d z ≤ H s (t+1) d := peak_lb _ m
    omega
  have only (z : V) (m : z ∈ burn s (t+1)) (a : y ∈ nbrs z) : z=x := by
    have b := (local_step d a).1
    have w : height d z ≤ H s (t+1) d := peak_lb _ m
    exact single_link65 single hy (reverse_nbr a) (by omega)
  have live : y ∈ front s (t+1) univ ∪ (seen s (t+1) \ seen s t) := by
    rcases spread fresh edge with hit|guard
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,d,mem_univ _,top⟩)
    refine mem_union_right _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,fresh,edge⟩,guard⟩,?_⟩)
    intro old
    obtain ⟨z,m,f⟩ := mem_biUnion.mp (mem_inter.mp old).1
    exact new ((only z (burn_mono s (Nat.le_succ t) m) f) ▸ m)
  by_contra! low
  obtain ⟨z,m,g⟩ := mem_biUnion.mp (billed49
    (show credit s (t+1) univ ≤ credit s t univ by omega) live)
  have eq := only z (mem_filter.mp m).1 (mem_filter.mp g).1
  exact inside (eq ▸ m)

#print axioms stale65

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## StaleCount65.lean

```lean
import Stale65

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


theorem uncovered65 {D0 : Finset V}
    (part : D0 ⊆ front s (t+1) univ ∪ (seen s (t+1) \ seen s t))
    (apart : Disjoint D0 ((front s t univ).biUnion (award univ (burn s t) (burn s (t+1))))) :
    credit s t univ + (D0.card:ℤ) ≤ credit s (t+1) univ := by
  have sub : (front s t univ).biUnion (award univ (burn s t) (burn s (t+1))) ⊆
      front s (t+1) univ ∪ (seen s (t+1) \ seen s t) := by
    intro y hy
    obtain ⟨p,mp,won⟩ := mem_biUnion.mp hy
    obtain ⟨e,_,d,md,live,top⟩ := mem_filter.mp won
    have mb := (mem_filter.mp mp).1
    rcases spread mb e with hit|guard
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,d,md,top⟩)
    refine mem_union_right _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,mb,e⟩,guard⟩,?_⟩)
    intro old
    obtain ⟨v,mv,f⟩ := mem_biUnion.mp (mem_inter.mp old).1
    have a := live v mv
    have b := (local_step d f).1
    have c := top p mb
    omega

  have cap := card_le_card (union_subset part sub)
  rw [card_union_of_disjoint apart] at cap
  have a := award_sum s t univ
  have b := card_sdiff_add_card_eq_card (show seen s t ⊆ seen s (t+1) from seen_mono s (Nat.le_succ t))
  have c := card_union_le (front s (t+1) univ) (seen s (t+1) \ seen s t)
  unfold credit
  rw [plus_mass]
  omega

lemma stale_link65 {x : V} (fresh : x ∈ burn s (t+1)) (new : x ∉ burn s t)
    (inside : x ∉ front s t univ) (level : height d x = H s (t+1) d)
    (single : ¬branches x d) :
    ∃ y, y ∈ nbrs x ∧ y ∈ front s (t+1) univ ∪ (seen s (t+1) \ seen s t) ∧
      y ∉ (front s t univ).biUnion (award univ (burn s t) (burn s (t+1))) ∧
      ∀ z ∈ burn s (t+1), y ∈ nbrs z → z=x := by
  obtain ⟨y,hy,_⟩ := forward_one d x
  obtain ⟨edge,rise⟩ := mem_filter.mp hy
  have top : past (burn s (t+1)) d y := by
    intro z m
    have a : height d z ≤ H s (t+1) d := peak_lb _ m
    omega
  have only (z : V) (m : z ∈ burn s (t+1)) (a : y ∈ nbrs z) : z=x := by
    have b := (local_step d a).1
    have w : height d z ≤ H s (t+1) d := peak_lb _ m
    exact single_link65 single hy (reverse_nbr a) (by omega)
  have live : y ∈ front s (t+1) univ ∪ (seen s (t+1) \ seen s t) := by
    rcases spread fresh edge with hit|guard
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,d,mem_univ _,top⟩)
    refine mem_union_right _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,fresh,edge⟩,guard⟩,?_⟩)
    intro old
    obtain ⟨z,m,f⟩ := mem_biUnion.mp (mem_inter.mp old).1
    exact new ((only z (burn_mono s (Nat.le_succ t) m) f) ▸ m)
  refine ⟨y,edge,live,?_,only⟩
  intro used
  obtain ⟨z,m,g⟩ := mem_biUnion.mp used
  have eq := only z (mem_filter.mp m).1 (mem_filter.mp g).1
  exact inside (eq ▸ m)

theorem stale_count65 (U : Finset V)
    (good : ∀ x ∈ U, x ∈ burn s (t+1) ∧ x ∉ burn s t ∧ x ∉ front s t univ ∧
      ∃ d, height d x = H s (t+1) d ∧ ¬branches x d) :
    credit s t univ + (U.card:ℤ) ≤ credit s (t+1) univ := by
  have each (x : V) (m : x ∈ U) :
      ∃ y, y ∈ nbrs x ∧ y ∈ front s (t+1) univ ∪ (seen s (t+1) \ seen s t) ∧
        y ∉ (front s t univ).biUnion (award univ (burn s t) (burn s (t+1))) ∧
        ∀ z ∈ burn s (t+1), y ∈ nbrs z → z=x := by
    obtain ⟨a,b,c,d,e,f⟩ := good x m
    exact stale_link65 a b c e f
  choose! f h using each
  have same : (U.image f).card = U.card := by
    apply card_image_of_injOn
    intro x m z n eq
    have edge := (h x m).1
    rw [eq] at edge
    exact (h z n).2.2.2 x (good x m).1 edge
  rw [←same]
  apply uncovered65
  · intro y m
    obtain ⟨x,u,rfl⟩ := mem_image.mp m
    exact (h x u).2.1
  refine disjoint_left.mpr ?_
  intro y m
  obtain ⟨x,u,rfl⟩ := mem_image.mp m
  exact (h x u).2.2.1

#print axioms stale_count65

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## StaleHistory65.lean

```lean
import StaleCount65
import Receipt65

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t r u v w p q k : ℕ} {a b c d i j : D}


def stale_sets65 (s : Strategy) (t : ℕ) (U : ℕ → Finset V) : Prop :=
  ∀ j < t, ∀ x ∈ U j, x ∈ burn s (j+1) ∧ x ∉ burn s j ∧ x ∉ front s j univ ∧
    ∃ d, height d x = H s (j+1) d ∧ ¬branches x d

theorem stale_history65 (U : ℕ → Finset V) (good : stale_sets65 s t U) :
    3 + (∑ j ∈ range t, ((U j).card : ℤ)) ≤ credit s t univ := by
  induction t with
  | zero => simpa using first_credit s
  | succ j ih =>
    rw [sum_range_succ]
    have a := stale_count65 (U j) (good j (by omega))
    have b := ih (fun k lt => good k (by omega))
    omega

theorem stale_time65 (h : Fork60 s t a b c d) (prior : before60 s (t+2))
    (u : FinalDrop64 s t p r) (U : ℕ → Finset V) (good : stale_sets65 s t U) :
    8*((bursts64 s t r (t+1)).card:ℤ) + 6*(∑ j ∈ range t, ((U j).card : ℤ)) + 12 ≤ t := by
  have z := (total_time65 h prior u).1
  have b := stale_history65 U good
  omega

theorem stale_rim65 (stop : Contained (play s n)) (tn : t+2 ≤ n)
    (prior : before60 s (t+2)) (dip : mass s (t+2) univ < 2*((t:ℤ)+2))
    (u : FinalDrop64 s t p r) (U : ℕ → Finset V) (good : stale_sets65 s t U) :
    16*((bursts64 s t r (t+1)).card:ℤ) + 13*(∑ j ∈ range t, ((U j).card : ℤ)) + 30 ≤
      (rim (burn s n)).card := by
  obtain ⟨a,h⟩ := dip_center60 prior dip
  have x := stale_time65 h prior u U good
  have y := terminal_cost64 stop tn prior dip
  have z := stale_history65 U good
  omega

#print axioms stale_time65
#print axioms stale_rim65

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```
