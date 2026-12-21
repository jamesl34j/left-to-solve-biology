# A simultaneous exchange rule and finite search bounds for one firefighter on the honeycomb

This is a partial result on [one protection per turn](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The unbounded containment question remains open. The proof below uses the game definitions in [PR 81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) by gabriellignelli, with the conjecture itself omitted. It checks both directions of the calendar reduction, proves a simultaneous exchange rule and bounds the area, duration and detours of any successful play.

## Main results

For a finite final burn A, write K for the number of sites outside A adjacent to A. Include guards in holes. A grid line is a zigzag path of constant coordinate in one of the three families of the honeycomb. Let W count the occupied lines, summed over the three families. Let E count the nonempty contiguous segments of A in these lines, counting each segment once. Thus E−W counts additional segments beyond the first on each line. Here W includes three origin levels, unlike the sum of the six extents in PR 1137.

* **Simultaneous exchanges.** Starting from any successful play, there exists a successful play with no more guards due by any date. In this play every nonempty set of r guards sharing a deadline has at least r+1 distinct neighbours other than their respective first contacts, counting the union of the other two neighbours of each guard. This last test can be applied to an entire proposed batch, including its subsets. It rules out a cycle of guards whose pairs of other neighbours form the edges of the cycle.
* **Shape and time.** At the first stop t, with N sites burnt, one has
  
      K ≤ t ≤ N,   6N ≤ W²,   W ≤ K,   t+2 ≤ E,   E+W ≤ 3K.

  In particular any search for a successful defense using at most 425 boundary sites need only go through turn 1188. This is a sufficient search horizon. It does not assert that a search to that horizon has been carried out.
* **Detours.** At each burnt site v, its first arrival time is at most its coordinate 1-norm plus 2(E−W). Hence the geometry forces a deadline test without computing intrinsic distances. The bound E ≥ K+2 alone excludes every region with at most one extra segment.
* **Exact finite tests.** With K bounded by k it suffices to search inside the window below and use labels strictly below k. In a separate criterion, if at turn n a play has at most n+1 boundary sites, its earlier protections can be rescheduled to have exactly the same burnt region at n and no further spread at n+1.

## Calendar and exchange proof

Write L for the first time a vertex burns. On any internal edge the two times differ by at most one. At date t, count all sites outside A with an internal neighbour of label less than t. Call this set D(t). Every such site must be protected by t. Conversely it suffices that the source has label zero, the local edge inequalities hold and |D(t)| ≤ t for every t. Labels may underestimate actual arrival times. Defend outstanding obligations in order of first deadline. After n turns at most t−n obligations for each t ≥ n remain. This invariant proves that the burn stays within A and respects the proposed lower labels. It must stop since A is finite. Dropping unreachable parts and taking actual arrival times can only decrease the cumulative counts. These assertions are `necessary`, `served`, `calendar_iff` and `realized`.

The deadline reduction and single exchanges originate in thatoneguy006's desk notes 1722 and 1732, as presented in [TheBeems, PR 346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346). We use the following simultaneous exchange. Pick any nonempty set S of guards first due at d. A neighbour of one of those guards is dangerous if it is inside with time greater than d+1, or outside and not already due by d+1. Call the union of these sites B.

Suppose |B| ≤ |S|. Open all of S with label d and delete the members of B from A. Keep the other labels. Every retained neighbour of S has label between d−1 and d+1. The source remains present. Through d the new obligations are contained in the old obligations minus S. At later dates only members of B may be added. So the cumulative counts never increase and strictly decrease at d. No connectedness assumption on the modified region is necessary.

Minimize the sum of cumulative counts through 3K over successful plays whose profiles are pointwise dominated by the given one. The duration bound below puts every actual deadline within that range. The exchange would strictly lower this sum, so every nonempty batch has strictly more targets than guards. For a singleton its first contact is safe, hence both remaining neighbours are dangerous. This gives independence of guards and the four-turn separation of the first and second internal contacts by bipartite parity. A newly burning site and a new guard cannot share a neighbour outside the previously burnt region. See `batch_budget`, `batch_normal_form`, `four_turns`, `shared` and the joint theorem `simultaneous`.

## Counting lines, area and travel

For a site (i,j,b) in PR 81 use X=i, Y=j, Z=i+j+b. The equivalent triple with sum b is (−X,−Y,Z). Orient each family by a cyclic rule. Mark the guard just after the last site on each occupied line. The three sets of marks are disjoint by the cyclic incoming and outgoing tests of [CaseyRDolan, PR 1137](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1137). This gives W ≤ K. For each family separately, all segment ends have distinct forward guards. The guard before the very first segment of each occupied line is an additional distinct guard. Summing these three bounds gives E+W ≤ 3K. In particular each family occupies at most K/2 lines.

Suppose there are a, b', c occupied levels of X, Y, Z respectively. They are intervals by connectivity. For fixed X, the integer 2Y+b distinguishes sites. Bounds on Y and Z cut out two intervals of allowed values. For the two outermost rows together these give a maximum of 2(b'+c)−2(a−1) sites. Remove these rows in pairs. A single central row has at most b'+c−1 sites, by the opposite endpoint parities when b'=c. Consequently

    2N + a² + (a mod 2) ≤ 2a(b'+c)
    6N + (W−3a)² + 3(a mod 2) ≤ W².

For travel, use the line heights −Y−Z, X+Z and Y−X. Each increases by one along its oriented line and changes by at most one on any edge. On the step changing the corresponding fixed coordinate that height is constant. Two sites on the same occupied segment differ in arrival time by at most their height difference in absolute value.

At a site p record all segments containing some v with L(v) + |height(v)−height(p)| ≤ L(p), using the applicable height. Each family starts with at least one record. Records persist along an earliest path. Each step adds a new segment in the family whose fixed coordinate changes, since that height did not change and a previous record would contradict the preceding segment inequality. This proves L(p)+3 ≤ E. One further turn suffices to stop. If the coordinate moved toward zero, its new level has already been seen, so the number of recorded segments in excess of recorded levels increases by at least one. Each step either increases the coordinate 1-norm or spends one of these excess segments. This proves the detour bound.

The finite test `finite_iff` uses the window 2(|c|+1) ≤ k on each coordinate c. Its labels can be capped at k−1 because at dates t ≥ k the total number of guards is already within budget. The label and site functions outside this window are immaterial. The theorem `boundary_criterion` characterizes the full conjecture by a lower bound of n+2 boundary sites at every time n of every play.

## Verification

Save the single Lean block as `HoneycombProof.lean`. In the biology repository's Lean and Mathlib 4.33.1 environment, run

    lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true HoneycombProof.lean

The file is self-contained apart from Mathlib. The axiom reports at the end should list only propext, Classical.choice and Quot.sound. It does not import a conjectural statement or use external enumeration. Written with Codex, GPT-6, for jamesl34j.

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Honeycomb firefighter. A finite, bounded calendar criterion, following desk
notes 1722/1732 as quoted in PR 346. Uses the game definitions in PR 81
(gabriellignelli). No unproved statement of non-containment is imported.
-/

namespace Bio
namespace hexagonal_grid_firefighter_one_per_turn

/-- Vertices of the hexagonal grid: `(i, j, ε)`, `ε = 0` for sublattice `A`,
`ε = 1` for sublattice `B`. -/
abbrev V := ℤ × ℤ × Fin 2

/-- The three neighbours of a vertex in the honeycomb graph. -/
def nbrs (x : V) : Finset V :=
  if x.2.2 = 0 then
    {(x.1, x.2.1, 1), (x.1 - 1, x.2.1, 1), (x.1, x.2.1 - 1, 1)}
  else
    {(x.1, x.2.1, 0), (x.1 + 1, x.2.1, 0), (x.1, x.2.1 + 1, 0)}

/-- One turn of the game: the defender protects the vertex chosen by the strategy
(no effect if the strategy illegally chooses an infected vertex), then the
infection spreads to all unprotected neighbours of infected vertices. -/
def step (strat : ℕ → Finset V → Finset V → V) (t : ℕ)
    (st : Finset V × Finset V) : Finset V × Finset V :=
  let v := strat t st.1 st.2
  let prot' := if v ∈ st.1 then st.2 else insert v st.2
  (st.1 ∪ ((st.1.biUnion nbrs) \ prot'), prot')

/-- The play of a strategy: at time `0` the origin `(0, 0, 0)` is infected and
nothing is protected; each step is one turn (protect, then spread). -/
def play (strat : ℕ → Finset V → Finset V → V) : ℕ → Finset V × Finset V
  | 0 => ({(0, 0, 0)}, ∅)
  | t + 1 => step strat t (play strat t)

/-- A state is contained when every neighbour of every infected vertex is
protected or already infected: the spread has stopped. -/
def Contained (st : Finset V × Finset V) : Prop :=
  ∀ u ∈ st.1, ∀ w ∈ nbrs u, w ∈ st.1 ∨ w ∈ st.2

end hexagonal_grid_firefighter_one_per_turn
end Bio
namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
abbrev Strategy := ℕ → Finset V → Finset V → V
def origin : V := (0,0,0)
abbrev burn (s : Strategy) (t : ℕ) := (play s t).1
abbrev walls (s : Strategy) (t : ℕ) := (play s t).2

def rim (A : Finset V) := A.biUnion nbrs \ A
def due (A : Finset V) (L : V → ℕ) (t : ℕ) :=
  (A.filter (fun u => L u < t)).biUnion nbrs \ A

variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

theorem mem_rim : v ∈ rim A ↔ v ∉ A ∧ ∃ u ∈ A, v ∈ nbrs u := by
  simp only [rim, mem_sdiff, mem_biUnion, and_comm]

theorem mem_due : v ∈ due A L t ↔ v ∉ A ∧ ∃ u ∈ A, v ∈ nbrs u ∧ L u < t := by
  simp only [due, mem_sdiff, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨⟨x, ⟨a,b⟩, c⟩, d⟩
    exact ⟨d, x, a, c, b⟩
  · rintro ⟨d, x, a, c, b⟩
    exact ⟨⟨x, ⟨a,b⟩, c⟩, d⟩

theorem due_sub : due A L t ⊆ rim A := by
  intro x hx
  obtain ⟨a,y,b,c,_⟩ := mem_due.mp hx
  exact mem_rim.mpr ⟨a,y,b,c⟩

theorem wall_step (s : Strategy) (t : ℕ) :
    walls s (t+1) = if s t (burn s t) (walls s t) ∈ burn s t then walls s t
      else insert (s t (burn s t) (walls s t)) (walls s t) := by
  rfl

theorem burn_step (s : Strategy) (t : ℕ) :
    burn s (t+1) = burn s t ∪ ((burn s t).biUnion nbrs \ walls s (t+1)) := by
  rfl

theorem burn_mono (s : Strategy) : Monotone (burn s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [burn_step]
  exact subset_union_left

theorem walls_mono (s : Strategy) : Monotone (walls s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [wall_step]
  split
  · exact le_rfl
  · exact subset_insert _ _

theorem origin_burn (s : Strategy) (n : ℕ) : origin ∈ burn s n :=
  burn_mono s (Nat.zero_le n) (mem_singleton.mpr rfl)

theorem walls_card (s : Strategy) (t : ℕ) : (walls s t).card ≤ t := by
  induction t with
  | zero => exact le_of_eq (card_empty)
  | succ t ih =>
    rw [wall_step]
    split
    · omega
    · exact (card_insert_le _ _).trans (by omega)

theorem spread (hu : u ∈ burn s n) (hv : v ∈ nbrs u) :
    v ∈ burn s (n+1) ∨ v ∈ walls s (n+1) := by
  by_cases hw : v ∈ walls s (n+1)
  · exact Or.inr hw
  left
  rw [burn_step]
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hu,hv⟩,hw⟩)

theorem strict_growth (h : ¬ Contained (play s (n+1))) :
    (burn s n).card < (burn s (n+1)).card := by
  by_contra! e
  have eq := eq_of_subset_of_card_le (burn_mono s (Nat.le_succ n)) e
  apply h
  intro x hx y hy
  exact spread (eq.symm ▸ (show x ∈ burn s (n+1) from hx) : x ∈ burn s n) hy

theorem bounded_stop (h : ∀ n, burn s n ⊆ A) :
    ∃ n ≤ A.card, Contained (play s n) := by
  by_contra! no
  have aux (n : ℕ) (hn : n ≤ A.card) : n < (burn s n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨origin, origin_burn s 0⟩
    | succ n ih => exact lt_of_le_of_lt (ih (by omega)) (strict_growth (no (n+1) hn))
  exact (aux _ le_rfl).not_ge (card_le_card (h _))

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- Local certificate. Labels may underestimate true arrival times. -/
structure Calendar (A : Finset V) (L : V → ℕ) : Prop where
  seed : origin ∈ A
  zero : L origin = 0
  edge : ∀ x ∈ A, ∀ y ∈ nbrs x, y ∈ A → L y ≤ L x + 1
  budget : ∀ t, (due A L t).card ≤ t

/-- First time reached, with an irrelevant default for unburnt sites. -/
noncomputable def first (s : Strategy) (v : V) : ℕ := by
  classical
  exact if h : ∃ k, v ∈ burn s k then Nat.find h else 0

theorem first_mem (h : v ∈ burn s n) : v ∈ burn s (first s v) := by
  classical
  unfold first
  rw [dif_pos (show ∃ k, v ∈ burn s k from ⟨n,h⟩)]
  exact Nat.find_spec (show ∃ k, v ∈ burn s k from ⟨n,h⟩)

theorem first_le (h : v ∈ burn s n) : first s v ≤ n := by
  classical
  unfold first
  rw [dif_pos (show ∃ k, v ∈ burn s k from ⟨n,h⟩)]
  exact Nat.find_min' _ h

theorem burn_free (s : Strategy) (n : ℕ) : Disjoint (burn s n) (walls s n) := by
  induction n with
  | zero => exact disjoint_empty_right _
  | succ n ih =>
    rw [burn_step, disjoint_union_left]
    constructor
    · rw [wall_step]
      split
      · exact ih
      · exact disjoint_insert_right.mpr ⟨by assumption, ih⟩
    · exact sdiff_disjoint

theorem rim_walls (h : Contained (play s n)) : rim (burn s n) ⊆ walls s n := by
  intro x hx
  obtain ⟨a,y,b,c⟩ := mem_rim.mp hx
  exact (h y b x c).resolve_left a

theorem necessary (h : Contained (play s n)) : Calendar (burn s n) (first s) where
  seed := origin_burn s n
  zero := Nat.eq_zero_of_le_zero (first_le (origin_burn s 0))
  edge := by
    intro x hx y hy byn
    have hx0 := first_mem hx
    by_cases e : n ≤ first s x + 1
    · exact (first_le byn).trans e
    rcases spread hx0 hy with f|g
    · exact first_le f
    · exact False.elim (disjoint_left.mp (burn_free s n) byn (walls_mono s (by omega) g))
  budget := by
    intro t
    apply le_trans _ (walls_card s t)
    apply card_le_card
    by_cases e : n ≤ t
    · exact (due_sub.trans (rim_walls h)).trans (walls_mono s e)
    intro y hy
    obtain ⟨out,x,inside,xy,early⟩ := mem_due.mp hy
    rcases spread (first_mem inside) xy with f|g
    · exact False.elim (out (burn_mono s (by omega) f))
    · exact walls_mono s (by omega) g

/-- On every move serve a remaining site with the earliest deadline,
and waste the move at the origin if the schedule is exhausted. -/
noncomputable def chooseGuard (A : Finset V) (L : V → ℕ) (P : Finset V) : V := by
  classical
  let Q := fun t => (due A L t \ P).Nonempty
  exact if h : ∃ t, Q t then (Nat.find_spec h).choose else origin

theorem guard_urgent {P : Finset V} (h : (due A L t \ P).Nonempty) :
    chooseGuard A L P ∈ due A L t \ P := by
  classical
  let Q := fun k => (due A L k \ P).Nonempty
  have e : ∃ k, Q k := ⟨t,h⟩
  have le : Nat.find e ≤ t := Nat.find_min' e h
  unfold chooseGuard
  dsimp only
  rw [dif_pos (show ∃ k, (due A L k \ P).Nonempty from e)]
  have hx := (Nat.find_spec e).choose_spec
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨c,y,d,f,g⟩ := mem_due.mp a
  exact mem_sdiff.mpr ⟨mem_due.mpr ⟨c,y,d,f,lt_of_lt_of_le g le⟩,b⟩

noncomputable def defend (A : Finset V) (L : V → ℕ) : Strategy :=
  fun _ _ P => chooseGuard A L P

theorem served (h : Calendar A L) (n : ℕ) :
    burn (defend A L) n ⊆ A ∧
    (∀ v ∈ burn (defend A L) n, L v ≤ n) ∧
    (∀ t ≥ n, (due A L t \ walls (defend A L) n).card ≤ t - n) := by
  let s := defend A L
  induction n with
  | zero =>
    change ({origin} : Finset V) ⊆ A ∧ (∀ v ∈ ({origin} : Finset V), L v ≤ 0) ∧
      (∀ t ≥ 0, (due A L t \ ∅).card ≤ t - 0)
    exact ⟨singleton_subset_iff.mpr h.seed, by simp [h.zero], by simpa using h.budget⟩
  | succ n ih =>
    obtain ⟨hin,hearly,hrem⟩ := ih
    have next (t : ℕ) (ht : t ≥ n + 1) :
        (due A L t \ walls s (n+1)).card ≤ t - (n+1) := by
      have sub : due A L t \ walls s (n+1) ⊆ due A L t \ walls s n :=
        sdiff_subset_sdiff Subset.rfl (walls_mono s (Nat.le_succ n))
      by_cases hp : (due A L t \ walls s n).Nonempty
      · let x := chooseGuard A L (walls s n)
        have hx : x ∈ due A L t \ walls s n := guard_urgent hp
        have free : x ∉ burn s n := fun z => (mem_due.mp (mem_sdiff.mp hx).1).1 (hin z)
        have hit : x ∈ walls s (n+1) := by
          rw [wall_step]
          change x ∈ if x ∈ burn s n then _ else insert x _
          rw [if_neg free]
          exact mem_insert_self _ _
        have strict : due A L t \ walls s (n+1) ⊂ due A L t \ walls s n :=
          ⟨sub, fun rev => (mem_sdiff.mp (rev hx)).2 hit⟩
        have k := (card_lt_card strict).trans_le (hrem t (by omega))
        omega
      · rw [not_nonempty_iff_eq_empty.mp hp] at sub
        exact (card_le_card sub).trans (by simp)
    have paid : due A L (n+1) ⊆ walls s (n+1) := by
      apply sdiff_eq_empty_iff_subset.mp
      exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using next (n+1) le_rfl))
    have both (v : V) (hv : v ∈ burn s (n+1)) : v ∈ A ∧ L v ≤ n+1 := by
      rw [burn_step] at hv
      rcases mem_union.mp hv with old|front
      · exact ⟨hin old, Nat.le_succ_of_le (hearly v old)⟩
      obtain ⟨y,nw⟩ := mem_sdiff.mp front
      obtain ⟨u,hu,uv⟩ := mem_biUnion.mp y
      have e : v ∈ A := by
        by_contra out
        exact nw (paid (mem_due.mpr ⟨out,u,hin hu,uv,Nat.lt_succ_of_le (hearly u hu)⟩))
      exact ⟨e, (h.edge u (hin hu) v uv e).trans (Nat.succ_le_succ (hearly u hu))⟩
    exact ⟨fun x hx => (both x hx).1,fun x hx => (both x hx).2,next⟩

theorem sufficient (h : Calendar A L) :
    ∃ n ≤ A.card, Contained (play (defend A L) n) :=
  bounded_stop fun k => (served h k).1

theorem calendar_iff : (∃ s : Strategy, ∃ n, Contained (play s n)) ↔
    ∃ A L, Calendar A L := by
  constructor
  · rintro ⟨s,n,h⟩
    exact ⟨_,_,necessary h⟩
  · rintro ⟨A,L,h⟩
    obtain ⟨n,_,hn⟩ := sufficient h
    exact ⟨_,n,hn⟩

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/- Sweep one way on each of the three families of grid lines. This uses
the marking idea of PR 1137, expressed directly in the game of PR 81. -/
def X (p : V) := p.1
def Y (p : V) := p.2.1
def bit (p : V) : ℤ := p.2.2.val
def Z (p : V) := X p + Y p + bit p

def sx (p : V) : V :=
  if p.2.2 = 0 then (p.1,p.2.1-1,1) else (p.1,p.2.1,0)
def sy (p : V) : V :=
  if p.2.2 = 0 then (p.1,p.2.1,1) else (p.1+1,p.2.1,0)
def sz (p : V) : V :=
  if p.2.2 = 0 then (p.1-1,p.2.1,1) else (p.1,p.2.1+1,0)

def mark (A : Finset V) (f g h : V → V) (q : V) : Prop :=
  f q ∉ A ∧ (if q.2.2 = 0 then g q else h q) ∈ A

theorem sweep (A : Finset V) (axis height : V → ℤ) (f g h : V → V)
    (data : ∀ p, f p ∈ nbrs p ∧ axis (f p) = axis p ∧
      height (f p) = height p + 1 ∧
      (if (f p).2.2 = 0 then g (f p) else h (f p)) = p)
    [DecidablePred (mark A f g h)] :
    (A.image axis).card ≤ ((rim A).filter (mark A f g h)).card := by
  have sub : A.image axis ⊆ ((rim A).filter (mark A f g h)).image axis := by
    intro i hi
    obtain ⟨p,hp,eq⟩ := mem_image.mp hi
    let line := A.filter fun z => axis z = i
    obtain ⟨q,hq,hm⟩ := exists_max_image line height ⟨p, mem_filter.mpr ⟨hp,eq⟩⟩
    obtain ⟨mem,e⟩ := mem_filter.mp hq
    obtain ⟨a,b,c,d⟩ := data q
    obtain ⟨_,b',c',_⟩ := data (f q)
    have out : f q ∉ A := by
      intro old
      have := hm (f q) (mem_filter.mpr ⟨old,b.trans e⟩)
      omega
    have next : f (f q) ∉ A := by
      intro old
      have := hm (f (f q)) (mem_filter.mpr ⟨old,b'.trans (b.trans e)⟩)
      omega
    exact mem_image.mpr ⟨f q, mem_filter.mpr ⟨mem_rim.mpr ⟨out,q,mem,a⟩,
      next, d.symm ▸ mem⟩, b.trans e⟩
  exact (card_le_card sub).trans card_image_le

theorem perimeter (A : Finset V) :
    (A.image X).card + (A.image Y).card + (A.image Z).card ≤ (rim A).card := by
  classical
  have hx := sweep A X (fun p => -2 * Y p - bit p) sx sy sz (by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [X,Y,bit,sx,sy,sz,nbrs]
    omega)
  have hy := sweep A Y (fun p => 2 * X p + bit p) sy sz sx (by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [X,Y,bit,sx,sy,sz,nbrs]
    omega)
  have hz := sweep A Z (fun p => Y p - X p) sz sx sy (by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [Z,X,Y,bit,sx,sy,sz,nbrs] <;> omega)
  let M := (rim A).filter (mark A sx sy sz)
  let N := (rim A).filter (mark A sy sz sx)
  let O := (rim A).filter (mark A sz sx sy)
  have h1 : Disjoint M N := by
    rw [disjoint_left]
    intro v a b
    obtain ⟨i,j⟩ := (mem_filter.mp a).2
    obtain ⟨k,l⟩ := (mem_filter.mp b).2
    by_cases he : v.2.2 = 0
    · exact k (by simpa [he] using j)
    · exact i (by simpa [he] using l)
  have h2 : Disjoint (M ∪ N) O := by
    rw [disjoint_left]
    intro v a b
    obtain ⟨k,l⟩ := (mem_filter.mp b).2
    rcases mem_union.mp a with a|a
    · obtain ⟨i,j⟩ := (mem_filter.mp a).2
      by_cases he : v.2.2 = 0
      · exact i (by simpa [he] using l)
      · exact k (by simpa [he] using j)
    · obtain ⟨i,j⟩ := (mem_filter.mp a).2
      by_cases he : v.2.2 = 0
      · exact k (by simpa [he] using j)
      · exact i (by simpa [he] using l)
  have sub : M ∪ N ∪ O ⊆ rim A :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have le := card_le_card sub
  rw [card_union_of_disjoint h2, card_union_of_disjoint h1] at le
  exact (Nat.add_le_add (Nat.add_le_add hx hy) hz).trans le

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- A line family is oriented, with a height increasing exactly by one
on that family and changing by at most one on any edge. -/
structure Sweep (f : V → V) (h : V → ℤ) : Prop where
  adj : ∀ p, f p ∈ nbrs p
  inc : ∀ p, h (f p) = h p + 1
  inj : Function.Injective f
  bound : ∀ p q, q ∈ nbrs p → h p - 1 ≤ h q ∧ h q ≤ h p + 1

/-- A line segment internal to a region. -/
def Along (A : Finset V) (f : V → V) (p q : V) (m : ℕ) : Prop :=
  f^[m] p = q ∧ ∀ i ≤ m, f^[i] p ∈ A

variable {f : V → V} {h : V → ℤ} {p q : V} {m : ℕ}

theorem along_inc (a : Sweep f h) (e : Along A f p q n) : h q = h p + n := by
  rw [← e.1]
  clear e
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',a.inc,ih]; omega

theorem get_end (a : Sweep f h) (hp : p ∈ A) :
    ∃ q ∈ A, f q ∉ A ∧ ∃ m, Along A f p q m := by
  classical
  let R := A.filter fun q => ∃ m, Along A f p q m
  have start : p ∈ R := mem_filter.mpr ⟨hp,0,rfl,by
    intro i hi
    have : i = 0 := by omega
    subst i
    exact hp⟩
  obtain ⟨q,hq,big⟩ := exists_max_image R h ⟨p,start⟩
  obtain ⟨mem,n,e⟩ := mem_filter.mp hq
  refine ⟨q,mem,?_,n,e⟩
  intro inside
  have step : f^[n+1] p = f q := by rw [Function.iterate_succ_apply', e.1]
  have inR : f q ∈ R := by
    refine mem_filter.mpr ⟨inside,n+1,step,?_⟩
    intro i hi
    by_cases c : i = n+1
    · rw [c,step]; exact inside
    · exact e.2 i (by omega)
  have := big _ inR
  rw [a.inc] at this
  omega

theorem reverse_nbr (hu : u ∈ nbrs v) : v ∈ nbrs u := by
  rcases v with ⟨i,j,b⟩
  fin_cases b <;> simp [nbrs] at hu <;> rcases hu with rfl|rfl|rfl <;> simp [nbrs]

/-- Equal terminal labels on a line bound the difference of any locally
Lipschitz time stamps. -/
theorem same_end (a : Sweep f h) (C : Calendar A L)
    (e : Along A f u q m) (d : Along A f v q n) (ord : n ≤ m) :
    L v ≤ L u + (m-n) ∧ L u ≤ L v + (m-n) := by
  induction m generalizing u with
  | zero =>
    have : n = 0 := by omega
    subst n
    have x : u = q := e.1
    have y : v = q := d.1
    simp [x,y]
  | succ m ih =>
    by_cases eq : n = m+1
    · subst n
      have xu : u = v := (a.inj.iterate (m+1)) (e.1.trans d.1.symm)
      simp [xu]
    have e' : Along A f (f u) q m := by
      constructor
      · rw [← Function.iterate_succ_apply]
        exact e.1
      · intro i hi
        rw [← Function.iterate_succ_apply]
        exact e.2 _ (by omega)
    have step := C.edge u (e.2 0 (by omega)) (f u) (a.adj u) (e.2 1 (by omega))
    have back := C.edge (f u) (e.2 1 (by omega)) u (reverse_nbr (a.adj u)) (e.2 0 (by omega))
    have le := ih e' (by omega)
    omega

/-- Terminal vertices of occupied segments in a given line family. -/
def ends (A : Finset V) (f : V → V) := A.filter fun q => f q ∉ A

theorem ends_le (a : Sweep f h) (A : Finset V) :
    (ends A f).card ≤ (rim A).card := by
  refine card_le_card_of_injOn f ?_ (fun _ _ _ _ e => a.inj e)
  intro v hv
  obtain ⟨inA,out⟩ := mem_filter.mp hv
  exact mem_rim.mpr ⟨out,_,inA,a.adj _⟩

/-- A counter records segments with a point sufficiently early to reach p
according to the height lower bound. -/
noncomputable def counted (A : Finset V) (L : V → ℕ) (f : V → V) (h : V → ℤ)
    (p : V) : Finset V := by
  classical
  exact (ends A f).filter fun q => ∃ v ∈ A, (∃ m, Along A f v q m) ∧
    (L v : ℤ) + h v - h p ≤ L p ∧ (L v : ℤ) + h p - h v ≤ L p

open scoped Classical

theorem counted_le (a : Sweep f h) :
    (counted A L f h p).card ≤ (rim A).card :=
  (card_filter_le _ _).trans (ends_le a A)

theorem counted_pos (a : Sweep f h) (hp : p ∈ A) :
    0 < (counted A L f h p).card := by
  obtain ⟨q,hq,edge,r⟩ := get_end a hp
  exact card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,edge⟩,p,hp,r,by omega,by omega⟩⟩

theorem growth (a : Sweep f h) (C : Calendar A L) (hv : v ∈ A)
    (e : v ∈ nbrs u) (d : L v = L u + 1) :
    (counted A L f h u).card ≤ (counted A L f h v).card ∧
    (h u = h v → (counted A L f h u).card < (counted A L f h v).card) := by
  have sub : counted A L f h u ⊆ counted A L f h v := by
    intro q hq
    obtain ⟨mem,w,hw,r,l,b⟩ := mem_filter.mp hq
    have := a.bound u v e
    exact mem_filter.mpr ⟨mem,w,hw,r,by omega,by omega⟩
  refine ⟨card_le_card sub,fun eq => card_lt_card ⟨sub,?_⟩⟩
  obtain ⟨q,hq,edge,m,r⟩ := get_end a hv
  have fresh : q ∈ counted A L f h v :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hq,edge⟩,v,hv,⟨m,r⟩,by omega,by omega⟩
  intro rev
  obtain ⟨_,w,_,⟨n,t⟩,l,b⟩ := mem_filter.mp (rev fresh)
  have r1 := along_inc a r
  have r2 := along_inc a t
  rcases Nat.le_total m n with k|k
  · have := (same_end a C t r k).1
    omega
  · have := (same_end a C r t k).2
    omega

def hx (v : V) := -Y v - Z v
def hy (v : V) := X v + Z v
def hz (v : V) := Y v - X v

theorem changes {p q : V} (h : q ∈ nbrs p) :
    (hx p - 1 ≤ hx q ∧ hx q ≤ hx p + 1) ∧
    (hy p - 1 ≤ hy q ∧ hy q ≤ hy p + 1) ∧
    (hz p - 1 ≤ hz q ∧ hz q ≤ hz p + 1) ∧
    (hx p = hx q ∨ hy p = hy q ∨ hz p = hz q) := by
  rcases p with ⟨i,j,b⟩
  fin_cases b <;> simp [nbrs] at h <;> rcases h with rfl|rfl|rfl <;>
    simp [hx,hy,hz,Z,X,Y,bit] <;> omega

theorem sweepx : Sweep sx hx where
  adj := by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [sx,nbrs]
  inc := by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [sx,hx,Z,X,Y,bit] <;> omega
  inj := by
    rintro ⟨i,j,b⟩ ⟨k,l,c⟩ e
    fin_cases b <;> fin_cases c <;> simp [sx] at e ⊢ <;> omega
  bound := fun _ _ e => (changes e).1

theorem sweepy : Sweep sy hy where
  adj := by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [sy,nbrs]
  inc := by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [sy,hy,Z,X,Y,bit] <;> omega
  inj := by
    rintro ⟨i,j,b⟩ ⟨k,l,c⟩ e
    fin_cases b <;> fin_cases c <;> simp [sy] at e ⊢ <;> omega
  bound := fun _ _ e => (changes e).2.1

theorem sweepz : Sweep sz hz where
  adj := by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [sz,nbrs]
  inc := by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [sz,hz,X,Y] <;> omega
  inj := by
    rintro ⟨i,j,b⟩ ⟨k,l,c⟩ e
    fin_cases b <;> fin_cases c <;> simp [sz] at e ⊢ <;> omega
  bound := fun _ _ e => (changes e).2.2.1

noncomputable def totalMarks (A : Finset V) (L : V → ℕ) (v : V) :=
  (counted A L sx hx v).card + (counted A L sy hy v).card +
    (counted A L sz hz v).card

theorem marks_grow (C : Calendar A L) (hv : v ∈ A)
    (e : v ∈ nbrs u) (d : L v = L u + 1) :
    totalMarks A L u < totalMarks A L v := by
  obtain ⟨a,b⟩ := growth sweepx C hv e d
  obtain ⟨c,f⟩ := growth sweepy C hv e d
  obtain ⟨g,i⟩ := growth sweepz C hv e d
  unfold totalMarks
  rcases (changes e).2.2.2 with x|y|z
  · have := b x; omega
  · have := f y; omega
  · have := i z; omega

/-- Every arrival carries one new segment per step, plus three at the origin. -/
theorem arrival_marks (hc : Contained (play s n)) (t : ℕ)
    (v : V) (hv : v ∈ burn s n) (e : first s v = t) :
    t + 3 ≤ totalMarks (burn s n) (first s) v := by
  induction t generalizing v with
  | zero =>
    have a := counted_pos (L:= first s) sweepx hv
    have b := counted_pos (L:= first s) sweepy hv
    have c := counted_pos (L:= first s) sweepz hv
    unfold totalMarks
    omega
  | succ t ih =>
    have hit := first_mem hv
    rw [e,burn_step] at hit
    rcases mem_union.mp hit with old|front
    · have := first_le old
      omega
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp (mem_sdiff.mp front).1
    have le := first_le hv
    have uA : u ∈ burn s n := burn_mono s (by omega) hu
    have a := (necessary hc).edge u uA v h hv
    have b := first_le hu
    have d := marks_grow (necessary hc) hv h (by omega)
    have i := ih u uA (by omega)
    omega

/-- A detour-sensitive horizon in terms of exposed directed edges. -/
def exits (A : Finset V) := (ends A sx).card + (ends A sy).card + (ends A sz).card

theorem arrival_exits (hc : Contained (play s n)) (hv : v ∈ burn s n) :
    first s v + 3 ≤ exits (burn s n) := by
  classical
  apply (arrival_marks hc _ v hv rfl).trans
  exact Nat.add_le_add (Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _))
    (card_filter_le _ _)

theorem exits_le (A : Finset V) : exits A ≤ 3*(rim A).card := by
  have a := ends_le sweepx A
  have b := ends_le sweepy A
  have c := ends_le sweepz A
  unfold exits
  omega

theorem arrival_le (hc : Contained (play s n)) (hv : v ∈ burn s n) :
    first s v + 3 ≤ 3 * (rim (burn s n)).card :=
  (arrival_exits hc hv).trans (exits_le _)

/-- If a defense succeeds, it succeeds on the same region by E - 2 turns,
where E counts the outgoing edges, even if many guards are shared. -/
theorem earlier (hc : Contained (play s n)) :
    ∃ t ≤ n, t+2 ≤ exits (burn s n) ∧ burn s t = burn s n ∧ Contained (play s t) := by
  let m := exits (burn s n) - 3
  have base := arrival_exits hc (origin_burn s n)
  have bound : m+3 = exits (burn s n) := by unfold m; omega
  by_cases hn : n ≤ m+1
  · exact ⟨n,le_rfl,by omega,rfl,hc⟩
  have rev : burn s n ⊆ burn s m := by
    intro v hv
    have := arrival_exits hc hv
    exact burn_mono s (by omega) (first_mem hv)
  have eq : burn s (m+1) = burn s n := Subset.antisymm (burn_mono s (show m+1 ≤ n by omega))
    (rev.trans (burn_mono s (Nat.le_succ m)))
  refine ⟨m+1,by omega,by omega,eq,?_⟩
  intro v hv w hw
  exact spread (rev (burn_mono s (show m+1 ≤ n by omega) hv)) hw

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- The boundary is charged once per segment, and one more time per
occupied line. The extra charge is the point just before the first run. -/
theorem charge_lines (A : Finset V) (f g : V → V) (h axis : V → ℤ)
    (a : Sweep f h)
    (back : ∀ p, f (g p) = p ∧ axis (g p) = axis p) :
    (ends A f).card + (A.image axis).card ≤ (rim A).card := by
  let S := (ends A f).image f
  have eq : S.card = (ends A f).card := card_image_of_injective _ a.inj
  have sub : S ⊆ rim A := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨z,y⟩ := mem_filter.mp hp
    exact mem_rim.mpr ⟨y,p,z,a.adj p⟩
  have extra : A.image axis ⊆ (rim A \ S).image axis := by
    intro i hi
    obtain ⟨v,hv,e⟩ := mem_image.mp hi
    obtain ⟨p,hp,small⟩ := exists_min_image (A.filter fun x => axis x = i) h
      ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
    obtain ⟨x,y⟩ := mem_filter.mp hp
    obtain ⟨b,c⟩ := back p
    have fall := a.inc (g p)
    rw [b] at fall
    have out : g p ∉ A := by
      intro z
      have := small (g p) (mem_filter.mpr ⟨z,c.trans y⟩)
      omega
    have no : g p ∉ S := by
      intro z
      obtain ⟨u,hu,eu⟩ := mem_image.mp z
      have ef := a.inj (show f u = f (g (g p)) by rw [eu,(back (g p)).1])
      have au := (mem_filter.mp hu).1
      rw [ef] at au
      have := small (g (g p)) (mem_filter.mpr ⟨au,(back (g p)).2.trans (c.trans y)⟩)
      have lower := a.inc (g (g p))
      rw [(back (g p)).1] at lower
      omega
    have adj : g p ∈ nbrs p := by
      apply reverse_nbr
      have e := a.adj (g p)
      rw [b] at e
      exact e
    exact mem_image.mpr ⟨g p,mem_sdiff.mpr ⟨mem_rim.mpr ⟨out,p,x,adj⟩,no⟩,c.trans y⟩
  have k := (card_le_card extra).trans card_image_le
  have l := card_sdiff_add_card_eq_card sub
  omega

def width (A : Finset V) := (A.image X).card + (A.image Y).card + (A.image Z).card

theorem direction_counts (A : Finset V) :
    (ends A sx).card + (A.image X).card ≤ (rim A).card ∧
    (ends A sy).card + (A.image Y).card ≤ (rim A).card ∧
    (ends A sz).card + (A.image Z).card ≤ (rim A).card := by
  have a := charge_lines A sx (fun p => if p.2.2 = 0 then sy p else sz p) hx X
    sweepx (by rintro ⟨i,j,b⟩; fin_cases b <;> simp [X,sx,sy,sz])
  have b := charge_lines A sy (fun p => if p.2.2 = 0 then sz p else sx p) hy Y
    sweepy (by rintro ⟨i,j,b⟩; fin_cases b <;> simp [Y,sx,sy,sz])
  have c := charge_lines A sz (fun p => if p.2.2 = 0 then sx p else sy p) hz Z
    sweepz (by rintro ⟨i,j,b⟩; fin_cases b <;> simp [Z,X,Y,bit,sx,sy,sz] <;> omega)
  exact ⟨a,b,c⟩

theorem exit_width (A : Finset V) : exits A + width A ≤ 3*(rim A).card := by
  obtain ⟨a,b,c⟩ := direction_counts A
  unfold exits width
  omega

theorem thin_time (hc : Contained (play s n)) :
    ∃ t ≤ n, t + 2 + width (burn s n) ≤ 3 * (rim (burn s n)).card ∧
      burn s t = burn s n ∧ Contained (play s t) := by
  obtain ⟨t,le,b,eq,hc'⟩ := earlier hc
  exact ⟨t,le,(Nat.add_le_add_right b _).trans (exit_width _),eq,hc'⟩

theorem lines_le {f : V → V} {h : V → ℤ} (a : Sweep f h) (axis : V → ℤ) (same : ∀ p, axis (f p) = axis p)
    (A : Finset V) : (A.image axis).card ≤ (ends A f).card := by
  have sub : A.image axis ⊆ (ends A f).image axis := by
    intro i hi
    obtain ⟨p,hp,e⟩ := mem_image.mp hi
    obtain ⟨q,hq,out,m,r⟩ := get_end a hp
    have eq : ∀ n, axis (f^[n] p) = axis p := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',same,ih]
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,out⟩, by rw [← r.1,eq,e]⟩
  exact (card_le_card sub).trans card_image_le

theorem half (A : Finset V) :
    2 * (A.image X).card ≤ (rim A).card ∧
    2 * (A.image Y).card ≤ (rim A).card ∧
    2 * (A.image Z).card ≤ (rim A).card := by
  obtain ⟨u,v,w⟩ := direction_counts A
  have a := lines_le sweepx X (by rintro ⟨i,j,b⟩; fin_cases b <;> rfl) A
  have b := lines_le sweepy Y (by rintro ⟨i,j,b⟩; fin_cases b <;> rfl) A
  have c := lines_le sweepz Z (by
    rintro ⟨i,j,b⟩
    fin_cases b <;> simp [Z,X,Y,bit,sz] <;> omega) A
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- In a row, the staggered Y-coordinate identifies vertices uniquely. -/
def pos (v : V) := 2 * Y v + bit v

theorem row_inj {p q : V} (h : X p = X q) (g : pos p = pos q) : p = q := by
  rcases p with ⟨a,b,i⟩
  rcases q with ⟨c,d,j⟩
  simp only [X, pos, Y, bit] at h g
  have e : i = j := Fin.ext (by omega)
  have f : b = d := by omega
  exact Prod.ext h (Prod.ext f e)

theorem row_bound (S : Finset V) (i l r : ℤ) (ne : S.Nonempty)
    (h : ∀ v ∈ S, X v = i ∧ l ≤ pos v ∧ pos v ≤ r) :
    (S.card : ℤ) ≤ r+1-l := by
  have bd : S.card ≤ (Icc l r).card :=
    card_le_card_of_injOn pos (fun v hv => mem_Icc.mpr (h v hv).2)
      (fun p hp q hq e => row_inj ((h p hp).1.trans (h q hq).1.symm) e)
  rw [Int.card_Icc] at bd
  have := card_pos.mpr ne
  omega

/-- Every occupied row is bounded by four interval constraints. -/
theorem row_four {S : Finset V} {i j J k K : ℤ}
    (ne : S.Nonempty)
    (h : ∀ v ∈ S, X v = i ∧ j ≤ Y v ∧ Y v ≤ J ∧ k ≤ Z v ∧ Z v ≤ K) :
    (S.card : ℤ) ≤ 2*(J-k+i)+3 ∧ (S.card : ℤ) ≤ 2*(K-j-i)+1 ∧
    (S.card : ℤ) ≤ J-j+K-k+1 := by
  have data (v : V) (hv : v ∈ S) :
      X v = i ∧ 2*j ≤ pos v ∧ pos v ≤ 2*J+1 ∧
      2*k-1-2*i ≤ pos v ∧ pos v ≤ 2*K-2*i := by
    have aux := h v hv
    unfold Z at aux
    unfold pos
    unfold bit at *
    omega
  have m := row_bound S i (2*k-1-2*i) (2*J+1) ne (by
    intro v hv
    obtain ⟨e,_,a,b,_⟩ := data v hv
    exact ⟨e,b,a⟩)
  have n := row_bound S i (2*j) (2*K-2*i) ne (by
    intro v hv
    obtain ⟨e,a,_,_,b⟩ := data v hv
    exact ⟨e,a,b⟩)
  have p := row_bound S i (2*j) (2*J+1) ne (by
    intro v hv
    obtain ⟨e,a,b,_⟩ := data v hv
    exact ⟨e,a,b⟩)
  have q := row_bound S i (2*k-1-2*i) (2*K-2*i) ne (by
    intro v hv
    obtain ⟨e,_,_,a,b⟩ := data v hv
    exact ⟨e,a,b⟩)
  omega

/-- Remove the two outer rows at once. The third constraint in row_four
saves one vertex when only the central row remains. -/
theorem row_pairs (d : ℕ) (S : Finset V) (l j J k K : ℤ)
    (box : ∀ v ∈ S, l ≤ X v ∧ X v < l+d ∧ j ≤ Y v ∧ Y v ≤ J ∧ k ≤ Z v ∧ Z v ≤ K)
    (levels : ∀ i : ℤ, l ≤ i → i < l+d → ∃ v ∈ S, X v = i) :
    2*(S.card : ℤ) + (d : ℤ)^2 + (d % 2 : ℕ) ≤
      2*(d : ℤ)*(J-j+K-k+2) := by
  induction d using Nat.twoStepInduction generalizing S l with
  | zero =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
      have := box v hv
      omega
    simp [e]
  | one =>
    obtain ⟨v,hv,_⟩ := levels l le_rfl (by omega)
    have a := row_four (i:=l) (j:=j) (J:=J) (k:=k) (K:=K) ⟨v,hv⟩ (S:=S) (by
      intro v hv
      obtain ⟨a,b,c⟩ := box v hv
      exact ⟨by omega,c⟩)
    norm_num
    omega
  | more d ih _ =>
    let r := l+d+1
    let L := S.filter fun v => X v = l
    let T := S.filter fun v => ¬ X v = l
    let R := T.filter fun v => X v = r
    let M := T.filter fun v => ¬ X v = r
    have sumL : L.card + T.card = S.card := card_filter_add_card_filter_not _
    have sumR : R.card + M.card = T.card := card_filter_add_card_filter_not _
    have eL : L.Nonempty := by
      obtain ⟨v,hv,h⟩ := levels l le_rfl (by omega)
      exact ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
    have eR : R.Nonempty := by
      obtain ⟨v,hv,h⟩ := levels r (by omega) (by omega)
      exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,by omega⟩,h⟩⟩
    have a := (row_four (i:=l) (j:=j) (J:=J) (k:=k) (K:=K) eL (by
      intro v hv
      obtain ⟨b,c⟩ := mem_filter.mp hv
      exact ⟨c,(box v b).2.2⟩)).1
    have b := (row_four (i:=r) (j:=j) (J:=J) (k:=k) (K:=K) eR (by
      intro v hv
      obtain ⟨b,c⟩ := mem_filter.mp hv
      exact ⟨c,(box v (mem_filter.mp b).1).2.2⟩)).2.1
    have sub := ih M (l+1) (by
      intro v hv
      obtain ⟨b,c⟩ := mem_filter.mp hv
      obtain ⟨h,e⟩ := mem_filter.mp b
      obtain ⟨u,w,z⟩ := box v h
      exact ⟨by omega, by omega,z⟩) (by
      intro i u w
      obtain ⟨v,hv,e⟩ := levels i (by omega) (by omega)
      exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,by omega⟩,by omega⟩,e⟩)
    have c : (S.card : ℤ) = L.card + (R.card : ℤ) + M.card := by omega
    rw [show (d+2)%2 = d%2 by omega]
    push_cast at sub ⊢
    unfold r at b
    linarith only [a,b,c,sub]

/-- Grid coordinates move by at most one along a game edge. -/
def UnitStep (f : V → ℤ) := ∀ p q, q ∈ nbrs p →
    f p - 1 ≤ f q ∧ f q ≤ f p + 1

theorem steps : UnitStep X ∧ UnitStep Y ∧ UnitStep Z := by
  have all (p q : V) (h : q ∈ nbrs p) :
      (X p - 1 ≤ X q ∧ X q ≤ X p + 1) ∧
      (Y p - 1 ≤ Y q ∧ Y q ≤ Y p + 1) ∧
      (Z p - 1 ≤ Z q ∧ Z q ≤ Z p + 1) := by
    rcases p with ⟨a,b,c⟩
    fin_cases c <;> simp [nbrs] at h <;> rcases h with rfl|rfl|rfl <;>
      simp [X,Y,Z,bit] <;> omega
  exact ⟨fun p q h => (all p q h).1,fun p q h => (all p q h).2.1,
    fun p q h => (all p q h).2.2⟩

theorem between {f : V → ℤ} (hf : UnitStep f) (s : Strategy)
    (i : ℤ) (n : ℕ) (v : V) (h : v ∈ burn s n)
    (hi : f origin ≤ i ∧ i ≤ f v ∨ f v ≤ i ∧ i ≤ f origin) :
    i ∈ (burn s n).image f := by
  induction n generalizing v with
  | zero =>
    have e : v = origin := mem_singleton.mp h
    subst v
    exact mem_image.mpr ⟨_,origin_burn s 0,by omega⟩
  | succ n ih =>
    by_cases eq : f v = i
    · exact mem_image.mpr ⟨v,h,eq⟩
    apply image_mono f (burn_mono s (Nat.le_succ n))
    rw [burn_step] at h
    rcases mem_union.mp h with old|new
    · exact ih v old hi
    obtain ⟨w,hw,e⟩ := mem_biUnion.mp (mem_sdiff.mp new).1
    have := hf w v e
    exact ih w hw (by omega)

theorem interval {f : V → ℤ} (hf : UnitStep f) (s : Strategy) (n : ℕ) :
    ∃ l r : ℤ, (burn s n).image f = Icc l r ∧
      (↑((burn s n).image f).card : ℤ) = r+1-l := by
  have ne : (burn s n).Nonempty := ⟨_,origin_burn s n⟩
  obtain ⟨v,hv,le⟩ := exists_min_image _ f ne
  obtain ⟨w,hw,ge⟩ := exists_max_image _ f ne
  have e : (burn s n).image f = Icc (f v) (f w) := by
    ext i
    constructor
    · intro hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨le z hz,ge z hz⟩
    · intro hi
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      by_cases c : f origin ≤ i
      · exact between hf s i n w hw (Or.inl ⟨c,b⟩)
      · exact between hf s i n v hv (Or.inr ⟨a,by omega⟩)
  refine ⟨f v,f w,e,?_⟩
  rw [e,Int.card_Icc]
  have := le w hw
  omega

/-- An anisotropic area bound. Thin projections lose the square of their
discrepancy from one third of the number of guards. -/
theorem area_gap (s : Strategy) (n : ℕ) (k₀ : ℕ) (hk : width (burn s n) ≤ k₀) :
    let A := burn s n
    let k : ℤ := k₀
    let a := (A.image X).card
    6*(A.card : ℤ) + (k - 3*a)^2 + 3*((a%2 : ℕ) : ℤ) ≤ k^2 := by
  obtain ⟨l,r,hx,cx⟩ := interval steps.1 s n
  obtain ⟨j,J,hy,cy⟩ := interval steps.2.1 s n
  obtain ⟨k,K,hz,cz⟩ := interval steps.2.2 s n
  let A := burn s n
  let a := (A.image X).card
  have card : (a : ℤ) = r+1-l := cx
  have cover := row_pairs a A l j J k K (by
    intro v hv
    have ex := mem_Icc.mp (hx ▸ (mem_image_of_mem X hv : X v ∈ (burn s n).image X))
    have ey := mem_Icc.mp (hy ▸ (mem_image_of_mem Y hv : Y v ∈ (burn s n).image Y))
    have ez := mem_Icc.mp (hz ▸ (mem_image_of_mem Z hv : Z v ∈ (burn s n).image Z))
    omega) (by
    intro i e g
    apply mem_image.mp
    rw [show A = burn s n from rfl,hx]
    exact mem_Icc.mpr ⟨e,by omega⟩)
  unfold width at hk
  have eq : (a:ℤ) + (J-j+K-k+2) ≤ (k₀ : ℤ) := by
    unfold A a at *
    omega
  have prod := mul_le_mul_of_nonneg_left eq (show (0:ℤ) ≤ a by omega)
  change 6*(A.card : ℤ) + ((k₀ : ℤ) - 3*(a:ℤ))^2 + 3*((a%2 : ℕ) : ℤ) ≤
    (k₀ : ℤ)^2
  linarith only [prod,cover]

theorem area (s : Strategy) (n : ℕ) (k₀ : ℕ) (hk : width (burn s n) ≤ k₀) :
    6 * (burn s n).card ≤ k₀ ^ 2 := by
  have h := area_gap s n k₀ hk
  dsimp only at h
  have e := sq_nonneg ((k₀ : ℤ) - 3 * ((burn s n).image X).card)
  have hh : 6*((burn s n).card : ℤ) ≤ (k₀ : ℤ)^2 := by omega
  exact_mod_cast hh

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- Number of final boundary sites, counting holes as well as the exterior. -/
def Success (k : ℕ) := ∃ (s : Strategy) (t : ℕ),
  Contained (play s t) ∧ (rim (burn s t)).card ≤ k

def window (k : ℕ) (v : V) :=
  2 * ((X v).natAbs + 1) ≤ k ∧ 2 * ((Y v).natAbs + 1) ≤ k ∧
  2 * ((Z v).natAbs + 1) ≤ k

theorem range_bound {f : V → ℤ} (hf : UnitStep f) (zero : f origin = 0)
    (hv : v ∈ burn s n) : (f v).natAbs + 1 ≤ ((burn s n).image f).card := by
  obtain ⟨l,r,eq,c⟩ := interval hf s n
  have x := mem_image_of_mem f hv
  have y := mem_image_of_mem f (origin_burn s n)
  rw [eq,mem_Icc] at x y
  omega

theorem fits {k : ℕ} (e : (rim (burn s n)).card ≤ k)
    (hv : v ∈ burn s n) : window k v := by
  obtain ⟨a,b,c⟩ := half (burn s n)
  have x := range_bound steps.1 rfl hv
  have y := range_bound steps.2.1 rfl hv
  have z := range_bound steps.2.2 rfl hv
  unfold window
  omega

/-- Only membership inside the finite window and labels on A are queried.
The final budget inequality at k and all later ones are automatic. -/
structure Test (k : ℕ) (A : Finset V) (L : V → ℕ) : Prop where
  seed : origin ∈ A
  box : ∀ v ∈ A, window k v
  cost : (rim A).card ≤ k
  size : 6*A.card ≤ (width A)^2
  zero : L origin = 0
  small : ∀ v ∈ A, L v < k
  edge : ∀ x ∈ A, ∀ y ∈ nbrs x, y ∈ A → L y ≤ L x + 1
  dates : ∀ t < k, (due A L t).card ≤ t

theorem finite_necessary {k : ℕ} (h : Contained (play s n))
    (le : (rim (burn s n)).card ≤ k) :
    Test k (burn s n) (fun p => min (first s p) (k-1)) := by
  have C := necessary h
  have pos : 0 < k := by
    have x := (fits le C.seed).1
    omega
  refine ⟨C.seed,fun _ h => fits le h,le,area s n _ le_rfl,?_,?_,?_,?_⟩
  · simp [C.zero]
  · intro v _
    omega
  · intro x hx y hy mem
    have := C.edge x hx y hy mem
    omega
  · intro t ht
    refine le_trans (card_le_card ?_) (C.budget t)
    intro v hv
    obtain ⟨out,x,hx,adj,early⟩ := mem_due.mp hv
    exact mem_due.mpr ⟨out,x,hx,adj,by omega⟩

theorem Test.calendar {k : ℕ} (h : Test k A L) : Calendar A L := by
  refine ⟨h.seed,h.zero,h.edge,?_⟩
  intro t
  rcases lt_or_ge t k with a|a
  · exact h.dates t a
  · exact (card_le_card due_sub).trans (h.cost.trans a)

theorem wall_limit (A : Finset V) (L : V → ℕ) (n : ℕ) :
    walls (defend A L) n ⊆ rim A := by
  classical
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    rw [wall_step]
    split
    · exact ih
    · rename_i valid
      refine insert_subset ?_ ih
      change chooseGuard A L (walls (defend A L) n) ∈ rim A
      by_cases e : ∃ t, (due A L t \ walls (defend A L) n).Nonempty
      · obtain ⟨t,hp⟩ := e
        exact due_sub (mem_sdiff.mp (guard_urgent hp)).1
      · have chk : chooseGuard A L (walls (defend A L) n) = origin := by
          unfold chooseGuard
          dsimp only
          rw [dif_neg e]
        exact False.elim (valid (by
          change chooseGuard A L (walls (defend A L) n) ∈ burn (defend A L) n
          rw [chk]
          exact origin_burn _ _))

theorem finite_iff (k : ℕ) : Success k ↔ ∃ A L, Test k A L := by
  constructor
  · rintro ⟨s,t,h,le⟩
    exact ⟨_,_,finite_necessary h le⟩
  · rintro ⟨A,L,h⟩
    obtain ⟨t,_,hc⟩ := sufficient h.calendar
    exact ⟨_,t,hc,(card_le_card ((rim_walls hc).trans
      (wall_limit A L t))).trans h.cost⟩

theorem first_stop (hc : Contained (play s n)) :
    ∃ t ≤ n, Contained (play s t) ∧ burn s t = burn s n ∧
      t ≤ (burn s t).card ∧ t + 2 + width (burn s t) ≤ 3*(rim (burn s t)).card := by
  classical
  have e : ∃ i, Contained (play s i) := ⟨n,hc⟩
  let t := Nat.find e
  have h : Contained (play s t) := Nat.find_spec e
  have le : t ≤ n := Nat.find_min' e hc
  have frozen (u : ℕ) (hu : t ≤ u) : burn s u = burn s t := by
    induction u,hu using Nat.le_induction with
    | base => rfl
    | succ u _ ih =>
      apply Subset.antisymm
      · intro v hv
        rw [burn_step,ih] at hv
        rcases mem_union.mp hv with a|b
        · exact a
        obtain ⟨w,hw,adj⟩ := mem_biUnion.mp (mem_sdiff.mp b).1
        rcases h w hw v adj with a|p
        · exact a
        · exact False.elim ((mem_sdiff.mp b).2 (walls_mono s (by omega) p))
      · exact ih ▸ (burn_mono s (Nat.le_succ u))
  have count (u : ℕ) (hu : u < t) : u < (burn s u).card := by
    induction u with
    | zero => exact card_pos.mpr ⟨_,origin_burn _ _⟩
    | succ u ih =>
      have no : ¬ Contained (play s (u+1)) := Nat.find_min e hu
      exact lt_of_le_of_lt (ih (by omega)) (strict_growth no)
  obtain ⟨u,a,b,_,c⟩ := thin_time h
  have eq : u = t := le_antisymm a (Nat.find_min' e c)
  refine ⟨t,le,h,(frozen n le).symm,?_,eq ▸ b⟩
  by_cases ht : t = 0
  · omega
  have m := count (t-1) (by omega)
  have r := card_le_card (burn_mono s (Nat.sub_le t 1))
  omega

/-- The actual time stamps on a partial play already meet every past
obligation. The only extra test is the size of the current boundary. -/
theorem prefix_calendar (h : (rim (burn s n)).card ≤ n+1) :
    Calendar (burn s n) (first s) where
  seed := origin_burn s n
  zero := Nat.eq_zero_of_le_zero (first_le (origin_burn s 0))
  edge := by
    intro x hx y hy byn
    by_cases e : n ≤ first s x + 1
    · exact (first_le byn).trans e
    rcases spread (first_mem hx) hy with f|g
    · exact first_le f
    · exact False.elim (disjoint_left.mp (burn_free s n) byn (walls_mono s (by omega) g))
  budget := by
    intro t
    by_cases e : n < t
    · exact (card_le_card due_sub).trans (h.trans e)
    apply le_trans _ (walls_card s t)
    apply card_le_card
    intro y hy
    obtain ⟨out,x,inside,xy,early⟩ := mem_due.mp hy
    rcases spread (first_mem inside) xy with f|g
    · exact False.elim (out (burn_mono s (by omega) f))
    · exact walls_mono s (by omega) g

/-- All sites in the reference region remain unprotected under this schedule.
Every point reached by the reference strategy through time n is also reached
on the new schedule by that time. -/
theorem replay (s : Strategy) (n : ℕ) (L : V → ℕ) (t : ℕ) (ht : t ≤ n) :
    burn s t ⊆ burn (defend (burn s n) L) t := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    intro v hv
    have mem := burn_mono s ht hv
    have old := ih (by omega)
    rw [burn_step] at hv
    rcases mem_union.mp hv with a|b
    · exact burn_mono _ (Nat.le_succ t) (old a)
    obtain ⟨u,hu,e⟩ := mem_biUnion.mp (mem_sdiff.mp b).1
    rcases spread (old hu) e with x|y
    · exact x
    · exact False.elim ((mem_rim.mp (wall_limit _ _ _ y)).1 mem)

/-- An exact finite-turn criterion. Earlier moves may be rescheduled.
The new defense has precisely the same burn at time n and stops by n+1. -/
theorem close_prefix (h : (rim (burn s n)).card ≤ n+1) :
    ∃ d : Strategy, burn d n = burn s n ∧ burn d (n+1) = burn s n ∧
      Contained (play d (n+1)) := by
  let d := defend (burn s n) (first s)
  have cal := prefix_calendar h
  have eq : burn d n = burn s n :=
    Subset.antisymm (served cal n).1 (replay s n _ n le_rfl)
  have eq' : burn d (n+1) = burn s n :=
    Subset.antisymm (served cal _).1 (eq ▸ burn_mono d (Nat.le_succ n))
  refine ⟨d,eq,eq',?_⟩
  intro x hx y hy
  have early : x ∈ burn d n := by
    change x ∈ burn d (n+1) at hx
    rw [eq',← eq] at hx
    exact hx
  exact spread early hy

theorem boundary_criterion :
    (¬ ∃ (s : Strategy) (t : ℕ), Contained (play s t)) ↔
      ∀ (s : Strategy) (n : ℕ), n+2 ≤ (rim (burn s n)).card := by
  constructor
  · intro no s n
    by_contra! small
    obtain ⟨d,_,_,h⟩ := close_prefix (s:=s) (n:=n) (by omega)
    exact no ⟨d,_,h⟩
  · rintro all ⟨s,t,h⟩
    have low := all s t
    have high := (card_le_card (rim_walls h)).trans (walls_card s t)
    omega

/-- Both time and the spatial search domain are explicit. -/
theorem finite_time (k : ℕ) :
    Success k ↔ ∃ (s : Strategy) (t : ℕ), Contained (play s t) ∧
      (rim (burn s t)).card ≤ k ∧ t + width (burn s t) + 2 ≤ 3*k ∧
      6*t ≤ (width (burn s t))^2 ∧ ∀ v ∈ burn s t, window k v := by
  constructor
  · rintro ⟨s,n,cost,le⟩
    obtain ⟨t,_,hc,eq,small,time⟩ := first_stop cost
    rw [← eq] at le
    exact ⟨s,t,hc,le,by omega,(Nat.mul_le_mul_left 6 small).trans (area s t _ le_rfl),
      fun v hv => fits le hv⟩
  · rintro ⟨s,t,h,b,_⟩
    exact ⟨s,t,h,b⟩

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- Duplicate line labels among a collection of terminal vertices. -/
def excess (axis : V → ℤ) (S : Finset V) : ℕ := S.card - (S.image axis).card

theorem excess_mono (axis : V → ℤ) {S T : Finset V} (h : S ⊆ T) :
    excess axis S ≤ excess axis T := by
  have sub : T.image axis ⊆ S.image axis ∪ (T \ S).image axis := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    by_cases hv' : v ∈ S
    · exact mem_union_left _ (mem_image_of_mem _ hv')
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hv,hv'⟩))
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b : ((T \ S).image axis).card ≤ (T \ S).card := card_image_le
  have c := card_sdiff_add_card_eq_card h
  unfold excess
  omega

theorem excess_strict (axis : V → ℤ) {S T : Finset V} (h : S ⊆ T)
    (ht : v ∈ T) (hs : v ∉ S) (hi : axis v ∈ S.image axis) :
    excess axis S < excess axis T := by
  have e := excess_mono axis (insert_subset ht h)
  apply lt_of_lt_of_le _ e
  unfold excess
  rw [card_insert_of_notMem hs, image_insert, insert_eq_of_mem hi]
  have : (S.image axis).card ≤ S.card := card_image_le
  omega

variable {f : V → V} {h axis : V → ℤ}

structure Direction (f : V → V) (h axis : V → ℤ) : Prop where
  sweep : Sweep f h
  fixed : ∀ p, axis (f p) = axis p
  step : UnitStep axis
  orth : ∀ p q, q ∈ nbrs p → axis p ≠ axis q → h p = h q
  zero : axis origin = 0

theorem along_fixed (d : Direction f h axis) {m : ℕ} (r : Along A f u v m) :
    axis v = axis u := by
  rw [← r.1]
  clear r
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',d.fixed,ih]

open scoped Classical

theorem record (d : Direction f h axis) (hp : v ∈ A) :
    axis v ∈ (counted A L f h v).image axis := by
  obtain ⟨q,hq,edge,m,r⟩ := get_end d.sweep hp
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,edge⟩,
    v,hp,⟨m,r⟩,by omega,by omega⟩,along_fixed d r⟩

theorem grow_sub (a : Sweep f h) (e : v ∈ nbrs u) (g : L v = L u+1) (A : Finset V) :
    counted A L f h u ⊆ counted A L f h v := by
  intro q hq
  obtain ⟨mem,w,hw,r,l,b⟩ := mem_filter.mp hq
  have := a.bound u v e
  exact mem_filter.mpr ⟨mem,w,hw,r,by omega,by omega⟩

theorem record_new (d : Direction f h axis) (C : Calendar A L) (hv : v ∈ A)
    (e : v ∈ nbrs u) (g : L v = L u+1) (changed : axis u ≠ axis v)
    (past : axis v ∈ (counted A L f h u).image axis) :
    excess axis (counted A L f h u) < excess axis (counted A L f h v) := by
  have a := d.sweep
  have eq := d.orth u v e changed
  obtain ⟨q,hq,edge,m,r⟩ := get_end a hv
  have fresh : q ∈ counted A L f h v :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hq,edge⟩,v,hv,⟨m,r⟩,by omega,by omega⟩
  apply excess_strict axis (grow_sub a e g A) fresh _ (by rw [along_fixed d r]; exact past)
  intro old
  obtain ⟨_,w,_,⟨n,t⟩,l,b⟩ := mem_filter.mp old
  have r1 := along_inc a r
  have r2 := along_inc a t
  rcases Nat.le_total m n with k|k
  · have := (same_end a C t r k).1
    omega
  · have := (same_end a C r t k).2
    omega

/-- When a site has positive arrival time it has an earlier neighbour at
exactly one less. -/
theorem previous (C : Contained (play s n)) (hv : v ∈ burn s n)
    (ht : first s v = t+1) :
    ∃ u ∈ burn s n, v ∈ nbrs u ∧ first s u = t := by
  have hit := first_mem hv
  rw [ht,burn_step] at hit
  rcases mem_union.mp hit with old|front
  · have := first_le old
    omega
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp (mem_sdiff.mp front).1
  have le := first_le hv
  have uA : u ∈ burn s n := burn_mono s (by omega) hu
  have a := (necessary C).edge u uA v h hv
  have b := first_le hu
  exact ⟨u,uA,h,by omega⟩

theorem seen_interval (d : Direction f h axis) (C : Contained (play s n))
    (t : ℕ) (v : V) (hv : v ∈ burn s n) (e : first s v = t)
    (i : ℤ) (hi : 0 ≤ i ∧ i ≤ axis v ∨ axis v ≤ i ∧ i ≤ 0) :
    i ∈ (counted (burn s n) (first s) f h v).image axis := by
  induction t generalizing v with
  | zero =>
    have z := first_mem hv
    rw [e] at z
    have eq : v = origin := mem_singleton.mp z
    have := d.zero
    rw [show i = axis v by rw [eq] at hi ⊢; omega]
    exact record d hv
  | succ t ih =>
    by_cases q : i = axis v
    · rw [q]; exact record d hv
    obtain ⟨u,hu,w,r⟩ := previous C hv e
    have := d.step u v w
    exact image_mono axis (grow_sub d.sweep w (show first s v = first s u+1 by omega) _)
      (ih u hu r (by omega))

noncomputable def score (A : Finset V) (L : V → ℕ) (f : V → V) (h axis : V → ℤ)
    (v : V) := (axis v).natAbs + 2 * excess axis (counted A L f h v)

theorem score_change (d : Direction f h axis) (C : Contained (play s n))
    (hu : u ∈ burn s n) (hv : v ∈ burn s n) (e : v ∈ nbrs u)
    (g : first s v = first s u + 1) :
    let z := score (burn s n) (first s) f h axis
    z u ≤ z v ∧ (axis u ≠ axis v → z u < z v) := by
  have mono := excess_mono axis (grow_sub d.sweep e g (burn s n))
  dsimp only [score]
  by_cases r : axis u = axis v
  · rw [r]; omega
  have step := d.step u v e
  by_cases tt : (axis u).natAbs < (axis v).natAbs
  · omega
  have past := seen_interval d C _ u hu rfl (axis v) (by omega)
  have k := record_new d (necessary C) hv e g r past
  omega

theorem axis_change (e : v ∈ nbrs u) :
    (X u ≠ X v ∧ hx u = hx v) ∨ (Y u ≠ Y v ∧ hy u = hy v) ∨
    (Z u ≠ Z v ∧ hz u = hz v) := by
  rcases u with ⟨i,j,b⟩
  fin_cases b <;> simp [nbrs] at e <;> rcases e with rfl|rfl|rfl <;>
    simp [X,Y,Z,bit,hx,hy,hz] <;> omega

theorem dirs : Direction sx hx X ∧ Direction sy hy Y ∧ Direction sz hz Z := by
  have orth (p q : V) (e : q ∈ nbrs p) :
      (X p ≠ X q → hx p = hx q) ∧ (Y p ≠ Y q → hy p = hy q) ∧
      (Z p ≠ Z q → hz p = hz q) := by
    rcases p with ⟨i,j,b⟩
    fin_cases b <;> simp [nbrs] at e <;> rcases e with rfl|rfl|rfl <;>
      simp [X,Y,Z,bit,hx,hy,hz] <;> omega
  refine ⟨⟨sweepx,?_,steps.1,fun p q e => (orth p q e).1,rfl⟩,
    ⟨sweepy,?_,steps.2.1,fun p q e => (orth p q e).2.1,rfl⟩,
    ⟨sweepz,?_,steps.2.2,fun p q e => (orth p q e).2.2,rfl⟩⟩
  · rintro ⟨i,j,b⟩; fin_cases b <;> rfl
  · rintro ⟨i,j,b⟩; fin_cases b <;> rfl
  · rintro ⟨i,j,b⟩; fin_cases b <;> simp [X,Y,Z,bit,sz] <;> omega

theorem triple_score (C : Contained (play s n)) (t : ℕ) (v : V)
    (hv : v ∈ burn s n) (g : first s v = t) :
    t ≤ score (burn s n) (first s) sx hx X v +
        score (burn s n) (first s) sy hy Y v +
        score (burn s n) (first s) sz hz Z v := by
  induction t generalizing v with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨u,hu,e,he⟩ := previous C hv g
    have h : first s v = first s u + 1 := by omega
    have b := ih u hu he
    obtain ⟨x,xx⟩ := score_change dirs.1 C hu hv e h
    obtain ⟨y,yy⟩ := score_change dirs.2.1 C hu hv e h
    obtain ⟨z,zz⟩ := score_change dirs.2.2 C hu hv e h
    rcases axis_change e with ⟨k,_⟩|⟨k,_⟩|⟨k,_⟩
    · have := xx k; omega
    · have := yy k; omega
    · have := zz k; omega

theorem score_le (d : Direction f h axis) :
    score A L f h axis v + 2*(A.image axis).card ≤
    (axis v).natAbs + 2*(ends A f).card := by
  have sub : counted A L f h v ⊆ ends A f := filter_subset _ _
  have a := excess_mono axis sub
  have b : ((ends A f).image axis).card ≤ (ends A f).card := card_image_le
  have c : (A.image axis).card ≤ ((ends A f).image axis).card := by
    apply card_le_card
    intro i hi
    obtain ⟨p,hp,e⟩ := mem_image.mp hi
    obtain ⟨q,hq,out,m,r⟩ := get_end d.sweep hp
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,out⟩,(along_fixed d r).trans e⟩
  unfold score
  unfold excess at *
  omega

def radius (v : V) := (X v).natAbs + (Y v).natAbs + (Z v).natAbs

/-- Each two units of additional travel require at least one repeated
line segment beyond the first segment on each occupied line. -/
theorem detour (C : Contained (play s n)) (hv : v ∈ burn s n) :
    first s v + 2 * width (burn s n) ≤ radius v + 2 * exits (burn s n) := by
  have b := triple_score C _ v hv rfl
  have x := score_le (A:=burn s n) (L:=first s) (v:=v) dirs.1
  have y := score_le (A:=burn s n) (L:=first s) (v:=v) dirs.2.1
  have z := score_le (A:=burn s n) (L:=first s) (v:=v) dirs.2.2
  unfold width radius exits
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- The geometry forces a set of obligations independently of play order. -/
def forced (A : Finset V) (t : ℕ) :=
  due A (fun v => radius v + 2 * (exits A - width A)) t

theorem forced_budget (C : Contained (play s n)) (t : ℕ) :
    (forced (burn s n) t).card ≤ t := by
  apply le_trans _ ((necessary C).budget t)
  apply card_le_card
  intro y hy
  obtain ⟨out,v,hv,adj,hp⟩ := mem_due.mp hy
  have k := detour C hv
  exact mem_due.mpr ⟨out,v,hv,adj,by omega⟩

theorem gaps_needed (C : Contained (play s n)) :
    (rim (burn s n)).card + 2 ≤ exits (burn s n) ∧
    width (burn s n) + 2 ≤ exits (burn s n) := by
  obtain ⟨i,_,b,eq,stop⟩ := earlier C
  have h := (card_le_card (rim_walls stop)).trans (walls_card s i)
  rw [eq] at h
  have a : width (burn s n) ≤ (rim (burn s n)).card := perimeter _
  omega

/-- A guard for which every internal neighbour requires a late arrival. -/
theorem late (C : Contained (play s n)) :
    let A := burn s n
    let k := (rim A).card
    ∃ q ∈ rim A, ∀ v ∈ A, q ∈ nbrs v →
      k ≤ first s v + 1 ∧ k ≤ radius v + 1 + 2 * (exits A - width A) := by
  let A := burn s n
  let k := (rim A).card
  have hk : 0 < k := by
    have := (fits (s:=s) (n:=n) le_rfl (origin_burn s n)).1
    unfold k A
    omega
  have no : ¬ rim A ⊆ due A (first s) (k-1) := by
    intro sub
    have : k ≤ k-1 := (card_le_card sub).trans ((necessary C).budget (k-1))
    omega
  obtain ⟨q,hq,miss⟩ := not_subset.mp no
  refine ⟨q,hq,?_⟩
  intro v hv adj
  have lb : k ≤ first s v + 1 := by
    by_contra! e
    exact miss (mem_due.mpr ⟨(mem_rim.mp hq).1,v,hv,adj,by omega⟩)
  have h : first s v + 2 * width A ≤ radius v + 2 * exits A := detour C hv
  refine ⟨lb,?_⟩
  change k ≤ radius v + 1 + 2 * (exits A - width A)
  omega

/-- If a proposed horizon leaves too little width for even the first t burns,
every success with cost at most k can already be found by that horizon. -/
theorem horizon (k H : ℕ) (ineq : (3*k - H - 3)^2 < 6*(H+1))
    (h : Success k) : ∃ s : Strategy, ∃ t ≤ H,
      Contained (play s t) ∧ (rim (burn s t)).card ≤ k := by
  obtain ⟨s,t,hc,cost,time,area,_⟩ := (finite_time k).mp h
  refine ⟨s,t,?_,hc,cost⟩
  by_contra! e
  have bound : width (burn s t) ≤ 3*k-H-3 := by omega
  have sq := Nat.pow_le_pow_left bound 2
  omega

theorem horizon425 (h : Success 425) :
    ∃ s : Strategy, ∃ t ≤ 1188,
      Contained (play s t) ∧ (rim (burn s t)).card ≤ 425 :=
  horizon 425 1188 (by decide) h

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- The first turn on which a boundary site has to be defended. -/
def Deadline (A : Finset V) (L : V → ℕ) (x : V) (d : ℕ) :=
  x ∈ due A L d ∧ ∀ t < d, x ∉ due A L t

theorem due_mono {d : ℕ} (e : d ≤ t) : due A L d ⊆ due A L t := by
  intro q hq
  obtain ⟨b,w,hw,adj,r⟩ := mem_due.mp hq
  exact mem_due.mpr ⟨b,w,hw,adj,r.trans_le e⟩

theorem has_date {x : V} (h : x ∈ rim A) (L : V → ℕ) :
    ∃ d, Deadline A L x d := by
  obtain ⟨a,u,b,c⟩ := mem_rim.mp h
  have e : ∃ d, x ∈ due A L d :=
    ⟨L u + 1,mem_due.mpr ⟨a,u,b,c,by omega⟩⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ hlt => Nat.find_min e hlt⟩

variable {x : V} {d : ℕ}

theorem Deadline.out (h : Deadline A L x d) : x ∉ A := (mem_due.mp h.1).1

theorem Deadline.lower (h : Deadline A L x d) (hv : v ∈ A) (e : v ∈ nbrs x) :
    d ≤ L v + 1 := by
  by_contra! k
  exact h.2 _ k (mem_due.mpr ⟨h.out,v,hv,reverse_nbr e,by omega⟩)

theorem Deadline.touch (h : Deadline A L x d) :
    ∃ p ∈ nbrs x, p ∈ A ∧ L p + 1 = d := by
  obtain ⟨_,v,hv,a,b⟩ := mem_due.mp h.1
  exact ⟨v,reverse_nbr a,hv,le_antisymm b (h.lower hv (reverse_nbr a))⟩

/-- A neighbour is dangerous if opening the guard could advance its clock
or create a new obligation by the following turn. -/
def danger (A : Finset V) (L : V → ℕ) (x : V) (d : ℕ) : Finset V :=
  (nbrs x).filter fun y => if y ∈ A then d+1 < L y else y ∉ due A L (d+1)

theorem danger_in (a : v ∈ A) (b : v ∈ nbrs x) :
    v ∈ danger A L x d ↔ d+1 < L v := by simp [danger,a,b]

theorem danger_out (a : v ∉ A) (b : v ∈ nbrs x) :
    v ∈ danger A L x d ↔ v ∉ due A L (d+1) := by simp [danger,a,b]

end Bio.hexagonal_grid_firefighter_one_per_turn

namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/-- Converting labels back to an actual play cannot increase any cumulative
deadline count, even if the region has disconnected pieces. -/
theorem realized (C : Calendar A L) (e : Contained (play (defend A L) n)) (t : ℕ) :
    due (burn (defend A L) n) (first (defend A L)) t ⊆ due A L t := by
  intro y hy
  obtain ⟨out,v,hv,adj,early⟩ := mem_due.mp hy
  have w := rim_walls e (mem_rim.mpr ⟨out,v,hv,adj⟩)
  have gone := (mem_rim.mp (wall_limit A L n w)).1
  have lower := (served C _).2.1 v (first_mem hv)
  exact mem_due.mpr ⟨gone,v,(served C n).1 hv,adj,lower.trans_lt early⟩

noncomputable def Profile (s : Strategy) (n t : ℕ) :=
  (due (burn s n) (first s) t).card

theorem profile_le (s : Strategy) (n t : ℕ) :
    Profile s n t ≤ (rim (burn s n)).card := card_le_card due_sub

theorem profile_full (s : Strategy) (n : ℕ) :
    (rim (burn s n)).card ≤ Profile s n (n+1) := by
  apply card_le_card
  intro v hv
  obtain ⟨out,y,hy,a⟩ := mem_rim.mp hv
  exact mem_due.mpr ⟨out,y,hy,a,Nat.lt_succ_of_le (first_le hy)⟩

def Regular (A : Finset V) (L : V → ℕ) :=
  ∀ x d, Deadline A L x d → 2 ≤ (danger A L x d).card

/-- Finite minimization measure. With at most k guards, every true first
contact by a successful play occurs within the range being summed. -/
noncomputable def burden (k : ℕ) (s : Strategy) (n : ℕ) :=
  ∑ i ∈ range (3*k+1), Profile s n i

theorem three (p : V) : (nbrs p).card = 3 := by
  rcases p with ⟨i,j,c⟩
  have ne : i ≠ i-1 := by omega
  have neg : j ≠ j-1 := by omega
  have ne' : i-1 ≠ i := by omega
  fin_cases c <;> simp [nbrs,card_insert_of_notMem,ne,neg,ne']

variable {x : V} {d : ℕ}

/-- After the first touch, BOTH remaining neighbours are dangerous.
In particular they cannot be early contacts or earlier guards. -/
theorem other_two (R : Regular A L) (h : Deadline A L x d)
    (a : u ∈ nbrs x) (mem : u ∈ A) (early : L u + 1 = d)
    (e : v ∈ nbrs x) (ne : v ≠ u) : v ∈ danger A L x d := by
  have out : u ∉ danger A L x d := by
    rw [danger_in mem a]
    omega
  have sub : danger A L x d ⊆ (nbrs x).erase u := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,(mem_filter.mp hy).1⟩
  have eq := card_erase_add_one a
  rw [three] at eq
  have k := R x d h
  rw [eq_of_subset_of_card_le sub (by omega)]
  exact mem_erase.mpr ⟨ne,e⟩

theorem no_early_guard (R : Regular A L) (h : Deadline A L x d)
    (e : v ∈ nbrs x) : v ∉ due A L (d+1) := by
  intro hx
  obtain ⟨p,hp,mem,early⟩ := h.touch
  have out := (mem_due.mp hx).1
  have ne : v ≠ p := by rintro rfl; contradiction
  exact ((danger_out out e).mp (other_two R h hp mem early e ne)) hx

theorem independent (R : Regular A L) (hx : x ∈ rim A) (e : v ∈ nbrs x) :
    v ∉ rim A := by
  intro hv
  obtain ⟨d,a⟩ := has_date hx L
  obtain ⟨j,b⟩ := has_date hv L
  rcases le_total j d with k|k
  · exact no_early_guard R a e (due_mono (Nat.le_succ_of_le k) b.1)
  · exact no_early_guard R b (reverse_nbr e) (due_mono (Nat.le_succ_of_le k) a.1)

theorem contact (R : Regular A L) (h : Deadline A L x d) :
    ∃ u ∈ nbrs x, u ∈ A ∧ L u + 1 = d ∧
      ∀ v ∈ nbrs x, v ∈ A → v ≠ u → d + 2 ≤ L v := by
  obtain ⟨p,hp,mem,early⟩ := h.touch
  exact ⟨p,hp,mem,early,fun v e hv ne =>
    (danger_in hv e).mp (other_two R h hp mem early e ne)⟩

/-- Common-neighbour propagation in the normal form. A boundary decision
and a burn at the same date cannot have a common neighbour outside the
previously burnt region. -/
theorem shared (R : Regular A L) (C : Calendar A L)
    (h : Deadline A L x d) (hv : v ∈ A) (e : L v ≤ d)
    (hx : w ∈ nbrs x) (hy : w ∈ nbrs v) : w ∈ A ∧ L w + 1 = d := by
  have mem : w ∈ A := by
    by_contra out
    exact independent R (due_sub h.1) hx (mem_rim.mpr ⟨out,v,hv,hy⟩)
  obtain ⟨p,_,_,early,rest⟩ := contact R h
  have limit := C.edge v hv w hy mem
  by_cases eq : w = p
  · exact ⟨mem,eq.symm ▸ early⟩
  have := rest w hx mem eq
  omega

theorem bit_edge (h : v ∈ nbrs u) : bit v + bit u = 1 := by
  rcases u with ⟨i,j,b⟩
  fin_cases b <;> simp [nbrs] at h <;> rcases h with rfl|rfl|rfl <;> rfl

theorem parity (C : Contained (play s n)) (t : ℕ) (v : V)
    (hv : v ∈ burn s n) (g : first s v = t) : bit v = (t%2 : ℕ) := by
  induction t generalizing v with
  | zero =>
    have e := first_mem hv
    rw [g] at e
    have eq : v = origin := mem_singleton.mp e
    rw [eq]; rfl
  | succ t ih =>
    obtain ⟨u,hu,edge,prev⟩ := previous C hv g
    have := ih u hu prev
    have add := bit_edge edge
    omega

theorem four_turns (C : Contained (play s n)) (R : Regular (burn s n) (first s))
    (h : Deadline (burn s n) (first s) x d) :
    ∃ u ∈ nbrs x, u ∈ burn s n ∧ first s u + 1 = d ∧
      ∀ v ∈ nbrs x, v ∈ burn s n → v ≠ u → first s u + 4 ≤ first s v := by
  obtain ⟨p,hp,mem,early,other⟩ := contact R h
  refine ⟨p,hp,mem,early,?_⟩
  intro v hv a ne
  have k := other v hv a ne
  have l := parity C _ v a rfl
  have b := parity C _ p mem rfl
  have f := bit_edge hp
  have g := bit_edge hv
  omega

end Bio.hexagonal_grid_firefighter_one_per_turn
namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset
variable {s : Strategy} {n t : ℕ} {u v w : V} {A : Finset V} {L : V → ℕ}

/- Simultaneous exchanges at one deadline. This is stronger than
testing the legal opening of a single site at a time. -/
variable {S : Finset V} {d : ℕ}

def Batch (A : Finset V) (L : V → ℕ) (S : Finset V) (d : ℕ) :=
  ∀ x ∈ S, Deadline A L x d

def targets (A : Finset V) (L : V → ℕ) (S : Finset V) (d : ℕ) :=
  S.biUnion fun x => danger A L x d

def replaceAll (A : Finset V) (L : V → ℕ) (S : Finset V) (d : ℕ) :=
  S ∪ (A \ targets A L S d)

def constantOn (L : V → ℕ) (S : Finset V) (d : ℕ) (v : V) :=
  if v ∈ S then d else L v

theorem target_of_contact (b : Batch A L S d) (mem : v ∈ A) :
    v ∉ S := fun h => (b v h).out mem

theorem target_late (mem : v ∈ A) (bad : v ∈ targets A L S d) :
    d + 1 < L v := by
  obtain ⟨x,_,e⟩ := mem_biUnion.mp bad
  exact (danger_in mem (mem_filter.mp e).1).mp e

theorem batch_sub (C : Calendar A L) (b : Batch A L S d) (t : ℕ) :
    due (replaceAll A L S d) (constantOn L S d) t ⊆
      (due A L t \ S) ∪ (if d < t then targets A L S d else ∅) := by
  intro y hy
  obtain ⟨out,u,hu,adj,early⟩ := mem_due.mp hy
  have ys : y ∉ S := fun h => out (mem_union_left _ h)
  have cond : y ∈ A → y ∈ targets A L S d :=
    fun mem => by
      by_contra free
      exact out (mem_union_right _ (mem_sdiff.mpr ⟨mem,free⟩))
  rcases mem_union.mp hu with born|old
  · have dt : d < t := by simpa [constantOn,born] using early
    rw [if_pos dt]
    by_cases bad : y ∈ targets A L S d
    · exact mem_union_right _ bad
    have a : y ∉ A := fun k => bad (cond k)
    have e : y ∈ due A L (d+1) := by
      by_contra e
      exact bad (mem_biUnion.mpr ⟨u,born,(danger_out a adj).mpr e⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨due_mono dt e,ys⟩)
  · have a := (mem_sdiff.mp old).1
    have e : L u < t := by simpa [constantOn,target_of_contact b a] using early
    by_cases k : y ∈ A
    · have bad := cond k
      have late := target_late k bad
      have limit := C.edge u a y adj k
      rw [if_pos (show d < t by omega)]
      exact mem_union_right _ bad
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_due.mpr ⟨k,u,a,adj,e⟩,ys⟩)

theorem batch_budget (C : Calendar A L) (b : Batch A L S d)
    (small : (targets A L S d).card ≤ S.card) (t : ℕ) :
    (due (replaceAll A L S d) (constantOn L S d) t).card + (if t = d then S.card else 0)
      ≤ (due A L t).card := by
  have bound := (card_le_card (batch_sub C b t)).trans (card_union_le _ _)
  by_cases a : d ≤ t
  · have sub : S ⊆ due A L t := fun x hx => due_mono a (b x hx).1
    have k := card_sdiff_add_card_eq_card sub
    split at bound
    · rw [if_neg (by omega : t ≠ d)]
      omega
    · simp only [card_empty] at bound
      rw [if_pos (by omega : t = d)]
      omega
  · rw [if_neg (by omega : ¬d < t),card_empty] at bound
    rw [if_neg (by omega : t ≠ d)]
    have : (due A L t \ S).card ≤ (due A L t).card := card_le_card sdiff_subset
    omega

theorem batch_calendar (C : Calendar A L) (b : Batch A L S d)
    (small : (targets A L S d).card ≤ S.card) :
    Calendar (replaceAll A L S d) (constantOn L S d) := by
  have eq (p : V) (mem : p ∈ A) : constantOn L S d p = L p :=
    if_neg (target_of_contact b mem)
  refine ⟨?_,(eq _ C.seed).trans C.zero,?_,?_⟩
  · apply mem_union_right
    refine mem_sdiff.mpr ⟨C.seed,fun bad => ?_⟩
    have e := target_late C.seed bad
    rw [C.zero] at e
    omega
  · intro p hp q adj hq
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · simp [constantOn,hp,hq]
    · obtain ⟨a,z⟩ := mem_sdiff.mp hq
      rw [show constantOn L S d p = d from if_pos hp,eq _ a]
      exact le_of_not_gt (fun bad => z
        (mem_biUnion.mpr ⟨p,hp,(danger_in a adj).mpr bad⟩))
    · have a := (mem_sdiff.mp hp).1
      rw [show constantOn L S d q = d from if_pos hq,eq _ a]
      exact (b q hq).lower a (reverse_nbr adj)
    · obtain ⟨a,_⟩ := mem_sdiff.mp hp
      obtain ⟨c,_⟩ := mem_sdiff.mp hq
      rw [eq _ a,eq _ c]
      exact C.edge p a q adj c
  · intro t
    have := (batch_budget C b small t).trans (C.budget t)
    omega

def Expands (A : Finset V) (L : V → ℕ) :=
  ∀ S : Finset V, S.Nonempty → ∀ d, Batch A L S d → S.card < (targets A L S d).card

theorem Expands.regular (h : Expands A L) : Regular A L := by
  intro x d hx
  have e := h {x} (singleton_nonempty _) d (by
    intro y hy
    rw [mem_singleton.mp hy]
    exact hx)
  simp [targets] at e
  omega

theorem improve_batch (C : Contained (play s n))
    (ne : S.Nonempty) (b : Batch (burn s n) (first s) S d)
    (small : (targets (burn s n) (first s) S d).card ≤ S.card) :
    ∃ z : Strategy, ∃ m, Contained (play z m) ∧
      (∀ t, Profile z m t ≤ Profile s n t) ∧ Profile z m d < Profile s n d := by
  have k := batch_calendar (necessary C) b small
  obtain ⟨r,_,stop⟩ := sufficient k
  have all (t : ℕ) :=
    (Nat.add_le_add_right (card_le_card (realized k stop t)) (if t=d then S.card else 0)).trans
      (batch_budget (necessary C) b small t)
  refine ⟨_,_,stop,fun t => (Nat.le_add_right _ _).trans (all t),?_⟩
  have e := all d
  rw [if_pos rfl] at e
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (card_pos.mpr ne)) e

/-- Starting from ANY successful play, find a regular one with no higher
cumulative count at ANY date. No extremal-region assumption is needed. -/
theorem batch_normal_form (hc : Contained (play s n)) :
    ∃ z : Strategy, ∃ m, Contained (play z m) ∧
      (∀ t, Profile z m t ≤ Profile s n t) ∧
      (rim (burn z m)).card ≤ (rim (burn s n)).card ∧
      Expands (burn z m) (first z) := by
  classical
  let k := (rim (burn s n)).card
  let P := fun i => ∃ z : Strategy, ∃ m, Contained (play z m) ∧
    (∀ t, Profile z m t ≤ Profile s n t) ∧ burden k z m = i
  have ex : ∃ i, P i := ⟨_,s,n,hc,fun _ => le_rfl,rfl⟩
  obtain ⟨z,m,stop,dom,eq⟩ := Nat.find_spec ex
  have cost : (rim (burn z m)).card ≤ k :=
    (profile_full z m).trans ((dom _).trans (profile_le s n _))
  refine ⟨z,m,stop,dom,cost,?_⟩
  intro S ne d b
  by_contra! notwo
  obtain ⟨x,hx⟩ := ne
  obtain ⟨p,_,hp,hd⟩ := (b x hx).touch
  have bound := (arrival_le stop hp).trans (Nat.mul_le_mul_left 3 cost)
  obtain ⟨z',m',stop',le,lt⟩ := improve_batch stop ⟨x,hx⟩ b notwo
  have smaller : burden k z' m' < burden k z m :=
    sum_lt_sum (fun t _ => le t) ⟨d,mem_range.mpr (by omega),lt⟩
  rw [eq] at smaller
  exact Nat.find_min ex smaller ⟨z',m',stop',fun t => (le t).trans (dom t),rfl⟩

/-- All normal-form tests hold together, with a pointwise dominated
calendar. This lets a prefix enumeration reject a whole candidate batch. -/
theorem simultaneous (hc : Contained (play s n)) :
    ∃ z : Strategy, ∃ m, Contained (play z m) ∧
      (∀ t, Profile z m t ≤ Profile s n t) ∧
      (rim (burn z m)).card ≤ (rim (burn s n)).card ∧
      Expands (burn z m) (first z) ∧
      (∀ x ∈ rim (burn z m), ∀ y ∈ nbrs x, y ∉ rim (burn z m)) ∧
      (∀ x d, Deadline (burn z m) (first z) x d →
        ∃ p ∈ nbrs x, p ∈ burn z m ∧ first z p + 1 = d ∧
          ∀ v ∈ nbrs x, v ∈ burn z m → v ≠ p → first z p + 4 ≤ first z v) ∧
      (∀ x d, Deadline (burn z m) (first z) x d →
        ∀ v ∈ burn z m, first z v ≤ d → ∀ w ∈ nbrs x, w ∈ nbrs v →
          w ∈ burn z m ∧ first z w + 1 = d) := by
  obtain ⟨z,m,stop,dom,le,ex⟩ := batch_normal_form hc
  exact ⟨z,m,stop,dom,le,ex,fun _ hx _ e => independent ex.regular hx e,
    fun _ _ h => four_turns stop ex.regular h,
    fun _ _ h _ hv early _ a b => shared ex.regular (necessary stop) h hv early a b⟩

end Bio.hexagonal_grid_firefighter_one_per_turn

#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.perimeter
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.calendar_iff
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.growth
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.arrival_exits
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.exit_width
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.thin_time
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.area_gap
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.finite_iff
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.close_prefix
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.boundary_criterion
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.finite_time
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.detour
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.gaps_needed
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.forced_budget
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.late
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.horizon
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.horizon425
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.batch_budget
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.batch_normal_form
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.four_turns
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.shared
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.simultaneous
```
