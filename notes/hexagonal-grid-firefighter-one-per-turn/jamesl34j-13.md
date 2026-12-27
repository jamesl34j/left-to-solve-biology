# A first stall in ordinary width requires six more small jumps than large jumps

Partial Lean result by jamesl34j with Codex (GPT-6), for [one firefighter per turn on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The main containment question is open.

**Every strategy increases its total coordinate width on each of the first 17 turns.** An increase of just one is possible on turn eight. At the first turn with zero increase, there must already have been at least six more one-unit increases than three-unit increases. For the positioned normal openings specified below, there is no stall on any of the first 30 turns. We do not know whether a stall can ever occur.

## Two measurements

At date t write W(t) for the sum of the three coordinate widths across all burned sites. Each width counts the maximum minus the minimum plus one in one of the coordinates i, j and i+j+ε of [the base game](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). Thus W(t) is 3 plus the sum of the six signed coordinate maxima, called mass in SplitProof. Write H(t) for the sum of the six signed height maxima. The color ε contributes to the heights. The turn taking date t to t+1 is numbered t+1. Set J(t)=W(t+1)−W(t).

The increments of W and H count the sets plus and moves, respectively. By range_step49 the former consists exactly of those moving directions with bonus unequal to t modulo two. There are three directions of each bonus. In particular 0 ≤ J(t) ≤ 3 and the height increment lies between J(t) and J(t)+3.

The upper difference of three is sharp even when J(t)=1. Use these protections in chronological order in the coordinates of SplitProof.

    (0,0,1)    (−1,1,0)    (1,−1,1)    (−2,1,0)
    (−3,0,1)   (3,−3,0)    (3,−2,1)    (4,−3,0)

Every request is a new site on the current boundary. The last step increases W from 18 to 19 and H from 30 to 34. Example49 proves a list simulation equivalent to the game, then uses kernel decisions for this small example. See Front.Sample49.valid, one_more, four_moves and Front.gap_example49. The statement does not assert a successful containment.

## A stall forces a width deficit

Let P and N be the sum of the three bonus-one maxima and of the three bonus-zero maxima, respectively. Both sums start at zero. For a set of directions S, credit means the size of its advancing front plus the number of exposed guards, minus the sum of maxima in S. Both triples start with credit at least three. Credit cannot decrease.

When t is even and J(t)=0, all three bonus-one directions are stationary in height, giving an empty front for this triple. Hence P ≤ t−2. Projecting the remaining front onto each of its three lines gives 2N+2 ≤ P+t. For odd t the corresponding bounds are N ≤ t−2 and 2P ≤ N+t+1. These are even_pressure49 and odd_pressure49. In fact the bonus-zero triple already has credit at least five from date one, giving N ≤ t−4 for an odd stall.

Suppose a site x advances direction d but no direction in S. If the credit of S stays constant for the next step, every new S-front site and newly seen guard must receive an award from an S-front parent. A forward child y of x cannot receive such an award. It would require two successive increases in one S-height, but x did not advance that height and y is at most one unit higher. Nor was y an old seen guard, since every burnt neighbor of y has the new d-height of x. Thus y burns and again advances d outside S. Continue49 iterates this argument.

Take S to be the positive triple. At date two, if its credit is still three, the global bound gives at least two front sites outside S. A finite check of the third shell in Begin49 shows they advance distinct negative directions. Both directions keep advancing until the positive credit increases. At an even date t this forces negative mass at least t−1, contradicting the stationary bound of t−2. Thus positive credit is at least four, yielding the stronger estimate in Double49.

Consequently on **either** parity a stall gives P+N ≤ 2t−6. In width units that is W(t+1)=W(t) ≤ 2t−3. Before a first stall, every earlier increment is one, two or three. If a and b count the earlier ones and threes, telescoping gives W(t) = 3+2t−a+b, hence a ≥ b+6. This is Front.stall_test49.

## Why a stall must come late

Since H(t+1) ≤ 2(P+N)+3 when the width does not move, a stall requires H(t+1) ≤ 4t−9. Date49 gives a preliminary 14-turn exclusion from the initial heights and at least three movers per turn through the first thirteen turns. Uniform49 strengthens this to 17.

For 14 ≤ t < 17, if no split has happened before t, the bound H(t) ≥ 3t+5 and at least three movers suffice. Otherwise let r<t be the first split. The earlier lemmas of [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367) give r ≥ 12 and H(r) ≥ 2r+20. Through r+4, the reserve on each pair of opposite directions allows the post-split bound H(t+1) ≥ 2t+24 when r+2 ≤ t+1 ≤ r+4. For the fifth turn, fifth49 uses the extra move available when H(r) is even, or the extra unit of starting height when it is odd. In both cases H(r+5) ≥ 2r+32. These bounds contradict a stall. See Front.progress17.

For the final module only, assume the additional opening condition Reached s 0 from [note 6](https://github.com/jamesl34j/left-to-solve-biology/blob/6ab1bf4344a6ed02cea091737e3f75afeb2db6e5/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-6.md). A concrete sufficient hypothesis is a finite region A containing the origin with Fits A 17, Normal A 18 and Positioned A, whose intrinsic balls are the given burn sets through date 17. Then the checked opening tables and bridge91 give H(t+1) ≥ 3(t+1)+18 for 17 ≤ t < 30, again impossible at a stall. See Align.positioned_stall49. Normalization can change the opening. This last result is restricted to the stated hypotheses.

## Replaying the Lean files

Use Lean and Mathlib 4.33.1. Start with [SplitProof.lean](https://github.com/jamesl34j/left-to-solve-biology/blob/e856f6a018489e6b5777426bc5d9f725b8754cc7/research/hexagonal-grid-firefighter-one-per-turn/round2/SplitProof.lean) and the GrowthProof block from [the growth note](https://github.com/jamesl34j/left-to-solve-biology/blob/0236516837293b176572cef9cfd8f6a09579eb67/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-3.md). From the pinned [retiredrats #1367 note](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md), extract the following seven modules for the unrestricted 17-turn result.

    Calendar Ledger Ordering Spacing Surplus Window Transfer

Save each new Lean block below under its heading. Compile in order with the dependencies and this directory on LEAN_PATH, checking the exit status after each file X.

    lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Axiom reports should use only propext, Classical.choice and Quot.sound.

Example49 needs only SplitProof. Through Double49 the only external dependencies are SplitProof and GrowthProof. Uniform49 additionally needs Transfer with its imports. For Normal30 only, follow the instructions of note 6 through FinalBounds39, including the pinned Part and Rise tables. Keep the same module names. All claims above are independent of the separate numerical enumeration through turn nine.

## Example49.lean

```lean
import SplitProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Sample49
open Finset

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def walk (p : V) : List V :=
  if p.2.2 = 0 then
    [(p.1,p.2.1,1), (p.1-1,p.2.1,1), (p.1,p.2.1-1,1)]
  else
    [(p.1,p.2.1,0), (p.1+1,p.2.1,0), (p.1,p.2.1+1,0)]

theorem walk_ok (p v : V) : v ∈ walk p ↔ v ∈ nbrs p := by
  unfold walk nbrs
  split <;> simp

def route : ℕ → V
  | 0 => (0,0,1)
  | 1 => (-1,1,0)
  | 2 => (1,-1,1)
  | 3 => (-2,1,0)
  | 4 => (-3,0,1)
  | 5 => (3,-3,0)
  | 6 => (3,-2,1)
  | _ => (4,-3,0)

def policy : Strategy := fun t _ _ => route t

def run : ℕ → List V × List V
  | 0 => ([origin],[])
  | t+1 =>
    let a := run t
    let v := route t
    let g := if v ∈ a.1 then a.2 else v::a.2
    let q := (a.1.flatMap walk).filter fun p => !(g.contains p)
    ((a.1 ++ q).eraseDups, g)

theorem run_ok (t : ℕ) :
    burn policy t = (run t).1.toFinset ∧ walls policy t = (run t).2.toFinset := by
  induction t with
  | zero => simp [burn, walls, play, run, origin]
  | succ t ih =>
    have g : walls policy (t+1) = (run (t+1)).2.toFinset := by
      rw [wall_step, ih.1, ih.2]
      unfold policy
      simp only [run, List.mem_toFinset]
      split <;> simp
    refine ⟨?_,g⟩
    rw [burn_step, ih.1, g]
    ext p
    simp [run, walk_ok]

def maxVal (f : V → ℤ) : List V → ℤ
  | [] => 0
  | x::xs => max (f x) (maxVal f xs)

theorem max_bound (f : V → ℤ) (l : List V) (b : ℤ) :
    maxVal f l ≤ b ↔ 0 ≤ b ∧ ∀ v ∈ l, f v ≤ b := by
  induction l with
  | nil => simp [maxVal]
  | cons x l ih => simp only [maxVal, max_le_iff, ih, List.forall_mem_cons]; tauto

theorem match_val (f : V → ℤ) (t : ℕ) (z : 0 ≤ f origin) : maxVal f (run t).1 = peak f policy t := by
  apply le_antisymm
  · apply (max_bound _ _ _).mpr
    refine ⟨z.trans (peak_lb f (origin_burn policy t)), fun v hv => peak_lb _ ?_⟩
    rw [(run_ok t).1]
    exact List.mem_toFinset.mpr hv
  obtain ⟨p,hp,e⟩ := peak_witness (f) policy t
  rw [(run_ok t).1] at hp
  rw [← e]
  exact ((max_bound f (run t).1 _).mp le_rfl).2 p (List.mem_toFinset.mp hp)

def score (t : ℕ) : ℤ :=
  let m := fun d => maxVal (value d) (run t).1
  m 0 + m 1 + m 2 + m 3 + m 4 + m 5

theorem score_ok (t : ℕ) : score t = mass policy t univ := by
  have eq : (univ : Finset D) = {0,1,2,3,4,5} := by decide
  unfold score mass
  rw [eq]
  have val (d : D) : maxVal (value d) (run t).1 = M policy t d :=
    match_val _ t (origin_val d).1.ge
  simp [val]
  ring

def highScore (t : ℕ) : ℤ :=
  let m := fun d => maxVal (height d) (run t).1
  m 0 + m 1 + m 2 + m 3 + m 4 + m 5

theorem highScore_ok (t : ℕ) : highScore t = high policy t := by
  have eq : (univ : Finset D) = {0,1,2,3,4,5} := by decide
  unfold highScore high
  rw [eq]
  have val (d : D) : maxVal (height d) (run t).1 = H policy t d :=
    match_val _ t (origin_val d).2.ge
  simp [val]
  ring

theorem atSeven : score 7 = 15 := by decide +kernel
theorem atEight : score 8 = 16 := by decide +kernel

theorem one_more : (plus policy 7 univ).card = 1 := by
  have h := plus_mass policy 7 univ
  rw [← score_ok, ← score_ok, atSeven, atEight] at h
  omega

def immediate (t : ℕ) : Bool :=
  let v := route t
  let a := run t
  (a.1.flatMap walk).contains v && !(a.1.contains v) && !(a.2.contains v)

theorem all_immediate : (List.range 8).all immediate = true := by decide +kernel

theorem valid (t : ℕ) (h : t < 8) :
    route t ∈ rim (burn policy t) ∧ route t ∉ walls policy t := by
  have a := List.all_eq_true.mp all_immediate t (List.mem_range.mpr h)
  simp [immediate, walk_ok] at a
  rw [(run_ok t).1, (run_ok t).2, mem_rim]
  simp only [List.mem_toFinset]
  refine ⟨⟨a.1.2,?_⟩,a.2⟩
  simpa using a.1.1

theorem four_moves : (moves policy 7).card = 4 := by
  have a : highScore 7 = 30 := by decide +kernel
  have b : highScore 8 = 34 := by decide +kernel
  have h := high_step policy 7
  rw [← highScore_ok, ← highScore_ok, a, b] at h
  omega

#print axioms four_moves
#print axioms one_more
#print axioms valid
end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Sample49

```

## Range49.lean

```lean
import GrowthProof
import Example49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

variable {s : Strategy} {t : ℕ} {d : D}

/-- On every turn parity picks out exactly those moving directions
that enlarge the three ordinary coordinate ranges. -/
theorem range_step49 :
    d ∈ plus s t univ ↔ d ∈ moves s t ∧ bonus d ≠ (t:ℤ) % 2 := by
  simp only [plus, moves, mem_filter, mem_univ, true_and, gain_iff]
  by_cases h : active s t d
  · have a := active_mass h
    have b := bonus_upper s (t+1) d
    have c := short_step s (t+1) d
    change 2*M s (t+1) d - bonus d ≤ H s (t+1) d at c
    have e := height_change s t d
    have q := move_parity h
    have j : bonus d = 0 ∨ bonus d = 1 := by unfold bonus; split <;> simp
    unfold active at h ⊢
    rcases j with y|y <;> rw [y] at a b c ⊢ <;> omega
  have f := stationary h
  simp [f,h]

def quietColor49 (t : ℕ) : Finset D :=
  univ.filter (fun d => bonus d = (t:ℤ)%2)

theorem three49 (t : ℕ) : (quietColor49 t).card = 3 := by
  have h : (t:ℤ)%2 = 0 ∨ (t:ℤ)%2 = 1 := by omega
  unfold quietColor49
  rcases h with y|y <;> rw [y] <;> decide

theorem split_count49 (s : Strategy) (t : ℕ) :
    (moves s t).card =
      (plus s t univ).card + (moves s t ∩ quietColor49 t).card := by
  have e : plus s t univ = moves s t \ quietColor49 t := by
    ext i
    simp only [range_step49, mem_sdiff, quietColor49, mem_filter, mem_univ, true_and]
  rw [e]
  exact (card_sdiff_add_card_inter _ _).symm

/-- The additive constant three cannot be decreased, even under
the restriction that every selection is immediately exposed. -/
theorem sharp_gap49 (s : Strategy) (t : ℕ) :
    (moves s t).card ≤ (plus s t univ).card + 3 := by
  rw [split_count49]
  exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans (three49 t).le) _

theorem gap_example49 :
    ∃ p : Strategy, (moves p 7).card = 4 ∧ (plus p 7 univ).card = 1 ∧
      ∀ j < 8, p j (burn p j) (walls p j) ∈ rim (burn p j) ∧
        p j (burn p j) (walls p j) ∉ walls p j :=
  ⟨Sample49.policy, Sample49.four_moves, Sample49.one_more, Sample49.valid⟩

#print axioms range_step49
#print axioms split_count49
#print axioms sharp_gap49
#print axioms gap_example49
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Open49.lean

```lean
import GrowthProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

/-- Every neighbor of the origin lies on a positive and a negative
front. Both restricted credits therefore start at three or more. -/
theorem open_credit49 (s : Strategy) (t : ℕ) :
    3 ≤ credit s t {0,1,2} ∧ 3 ≤ credit s t {3,4,5} := by
  have opening (S : Finset D)
      (covers : ∀ p ∈ nbrs origin, ∃ i ∈ S, 0 < height i p) : 3 ≤ credit s t S := by
    have sub : nbrs origin ⊆ front s 0 S ∪ seen s 0 := by
      intro p e
      rcases spread (origin_burn s 0) e with hit|guard
      · obtain ⟨i,hi,up⟩ := covers p e
        refine mem_union_left _ (mem_filter.mpr ⟨hit,i,hi,?_⟩)
        intro z mz
        rw [show z=origin from mem_singleton.mp mz,(origin_val i).2]
        exact up
      · exact mem_union_right _ (mem_inter.mpr
          ⟨mem_biUnion.mpr ⟨origin,origin_burn s 0,e⟩,guard⟩)
    have m : mass s 0 S = 0 :=
      sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).1
    have cnt := (card_le_card sub).trans (card_union_le _ _)
    rw [three] at cnt
    apply le_trans _ (show credit s 0 S ≤ credit s t S from credit_mono s S (Nat.zero_le t))
    unfold credit
    rw [m]
    omega
  constructor
  · apply opening
    intro p e
    simp [origin,nbrs] at e
    rcases e with rfl|rfl|rfl
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  · apply opening
    intro p e
    simp [origin,nbrs] at e
    rcases e with rfl|rfl|rfl
    · exact ⟨3,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨5,by decide,by decide⟩

#print axioms open_credit49

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Pressure49.lean

```lean
import Range49
import Open49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t : ℕ} {d : D}

theorem off_front49 {S : Finset D} (off : ∀ i ∈ S, ¬active s t i) :
    front s t S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p h
  obtain ⟨i,m,a⟩ := nonzero p h
  exact off i m a

theorem cap49 (l : ¬active s t (left d)) (r : ¬active s t (right d)) :
    ((front s t {d}).card:ℤ) + M s t d ≤ M s t (left d) + M s t (right d) + bonus d := by
  by_cases act : active s t d
  · exact single_capacity act l r
  have z : front s t {d} = ∅ := off_front49 (by
    intro i m
    rw [mem_singleton.mp m]
    exact act)
  obtain ⟨p,h,e⟩ := peak_witness (value d) s t
  change value d p = M s t d at e
  have a : value (left d) p ≤ M s t (left d) := peak_lb _ h
  have b : value (right d) p ≤ M s t (right d) := peak_lb _ h
  have c := relation d p
  have u : sgn d * bit p ≤ bonus d := by
    unfold bonus sgn bit
    split <;> simp
    omega
  rw [z,card_empty]
  omega

theorem three_front49 (s : Strategy) (t : ℕ) (a b c : D) :
    ((front s t {a,b,c}).card:ℤ) ≤
      (front s t {a}).card + (front s t {b}).card + (front s t {c}).card := by
  have sub : front s t {a,b,c} ⊆ front s t {a} ∪ front s t {b} ∪ front s t {c} := by
    intro p h
    obtain ⟨hit,i,g,f⟩ := mem_filter.mp h
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨hit,_,mem_singleton_self _,f⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hit,_,mem_singleton_self _,f⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hit,_,mem_singleton_self _,f⟩)
  have boundA := (card_le_card sub).trans (card_union_le _ _)
  have boundB := card_union_le (front s t {a}) (front s t {b})
  omega

theorem no_gain49 (idle : (plus s t univ).card = 0) (a : active s t d) :
    bonus d = (t:ℤ)%2 := by
  by_contra ne
  have m : d ∈ plus s t univ := range_step49.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,a⟩,ne⟩
  exact (card_pos.mpr ⟨d,m⟩).ne' idle

/-- If no ordinary coordinate range increases, the entire moving
front lies in the three directions with the opposite parity. -/
theorem even_pressure49 (idle : (plus s t univ).card = 0) (par : (t:ℤ)%2=0)
    (paid : 3 ≤ credit s t {0,1,2}) :
    mass s t {0,1,2} + 2 ≤ t ∧ 2*mass s t {3,4,5} + 2 ≤ mass s t {0,1,2} + t := by
  have off (d : D) (p : d ∈ ({0,1,2} : Finset D)) : ¬active s t d := by
    intro a
    have y : bonus d = 1 := by fin_cases d <;> first | rfl | contradiction
    have := no_gain49 idle a
    omega
  have that : front s t {3,4,5} = front s t univ := by
    apply restricted (subset_univ _)
    intro i _ a
    have h := (no_gain49 idle a).trans par
    fin_cases i <;> first | decide | contradiction
  have g := cap49 (d:=3) (off _ (by decide)) (off _ (by decide))
  have h := cap49 (d:=4) (off _ (by decide)) (off _ (by decide))
  have j := cap49 (d:=5) (off _ (by decide)) (off _ (by decide))
  have u := three_front49 s t 3 4 5
  rw [that] at u
  have lower := need_bound s t
  have bound := seen_le s t
  unfold credit at paid
  rw [off_front49 off,card_empty] at paid
  unfold need mass at lower
  rw [six] at lower
  simp [left,right,bonus] at g h j
  simp [mass] at paid ⊢
  omega

theorem odd_pressure49 (idle : (plus s t univ).card = 0) (par : (t:ℤ)%2=1)
    (paid : 3 ≤ credit s t {3,4,5}) :
    mass s t {3,4,5} + 2 ≤ t ∧ 2*mass s t {0,1,2} ≤ mass s t {3,4,5} + t + 1 := by
  have off (d : D) (p : d ∈ ({3,4,5} : Finset D)) : ¬active s t d := by
    intro a
    have y : bonus d = 0 := by fin_cases d <;> first | rfl | contradiction
    have := no_gain49 idle a
    omega
  have that : front s t {0,1,2} = front s t univ := by
    apply restricted (subset_univ _)
    intro i _ a
    have h := (no_gain49 idle a).trans par
    fin_cases i <;> first | decide | contradiction
  have g := cap49 (d:=0) (off _ (by decide)) (off _ (by decide))
  have h := cap49 (d:=1) (off _ (by decide)) (off _ (by decide))
  have j := cap49 (d:=2) (off _ (by decide)) (off _ (by decide))
  have u := three_front49 s t 0 1 2
  rw [that] at u
  have lower := need_bound s t
  have bound := seen_le s t
  unfold credit at paid
  rw [off_front49 off,card_empty] at paid
  unfold need mass at lower
  rw [six] at lower
  simp [left,right,bonus] at g h j
  simp [mass] at paid ⊢
  omega

theorem mass_pair49 (s : Strategy) (t : ℕ) :
    mass s t univ = mass s t {0,1,2} + mass s t {3,4,5} := by
  unfold mass
  rw [six]
  simp [add_assoc]

/-- A stationary combined coordinate range forces a strict deficit
from two units of total range growth per turn, before that turn. -/
theorem still49 (idle : (plus s t univ).card = 0) :
    mass s t univ + 4 ≤ 2*(t:ℤ)+(t:ℤ)%2 := by
  rw [mass_pair49]
  obtain ⟨a,b⟩ := open_credit49 s t
  have parity : (t:ℤ)%2=0 ∨ (t:ℤ)%2=1 := by omega
  rcases parity with z|z
  · obtain ⟨p,q⟩ := even_pressure49 idle z a
    omega
  obtain ⟨p,q⟩ := odd_pressure49 idle z b
  omega

theorem still_height49 (idle : (plus s t univ).card = 0) :
    high s t + 5 ≤ 4*(t:ℤ) + 2*((t:ℤ)%2) := by
  have := still49 idle
  have := total_bound s t
  omega

#print axioms still49
#print axioms still_height49
#print axioms even_pressure49
#print axioms odd_pressure49
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Strong49.lean

```lean
import Pressure49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t : ℕ}

theorem negative_credit49 (s : Strategy) (ht : 1 ≤ t) :
    5 ≤ credit s t {3,4,5} := by
  have cover : ∀ v ∈ shell, ∃ i ∈ ({3,4,5} : Finset D), 2 ≤ height i v := by decide
  have sub : front s 1 univ ⊆ front s 1 {3,4,5} := by
    intro v m
    obtain ⟨i,hi,vh⟩ := cover v (shell_front s m)
    refine mem_filter.mpr ⟨(mem_filter.mp m).1,i,hi,?_⟩
    intro p mp
    have h : height i p ≤ H s 1 i := peak_lb _ mp
    have k := height_rate s 1 i
    omega
  have hi := first_high s
  have pos (i : D) (h : bonus i = 1) : H s 1 i ≤ M s 1 i := by
    have u := bonus_upper s 1 i
    have v := height_rate s 1 i
    have w := nonneg s 1 i
    omega
  have a0 := pos 0 (by decide)
  have a1 := pos 1 (by decide)
  have a2 := pos 2 (by decide)
  have h0 := height_rate s 1 3
  have h1 := height_rate s 1 4
  have h2 := height_rate s 1 5
  have first : 2 ≤ mass s 1 {0,1,2} := by
    unfold high at hi
    rw [six] at hi
    simp [mass]
    omega
  have g := global_bound s 1
  rw [mass_pair49] at g
  have u := card_le_card sub
  apply le_trans _ (show credit s 1 {3,4,5} ≤ credit s t {3,4,5} from credit_mono s _ ht)
  unfold credit
  omega

theorem odd_strong49 (idle : (plus s t univ).card = 0) (par : (t:ℤ)%2=1) :
    mass s t {3,4,5} + 4 ≤ t ∧ mass s t univ + 6 ≤ 2*(t:ℤ) := by
  have pay := negative_credit49 s (show 1 ≤ t by omega)
  have h := (odd_pressure49 idle par (by omega)).2
  have off (d : D) (p : d ∈ ({3,4,5} : Finset D)) : ¬active s t d := by
    intro a
    have y : bonus d = 0 := by fin_cases d <;> first | rfl | contradiction
    have := no_gain49 idle a
    omega
  have bound := seen_le s t
  unfold credit at pay
  rw [off_front49 off,card_empty] at pay
  rw [mass_pair49]
  omega

#print axioms negative_credit49
#print axioms odd_strong49
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Date49.lean

```lean
import Strong49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t : ℕ}

/-- A zero increment in ordinary width restricts even the height
after the turn. Both quantities are measured from the initial site. -/
theorem stall_end49 (idle : (plus s t univ).card = 0) :
    high s (t+1) + 5 + 4*((t:ℤ)%2) ≤ 4*(t:ℤ) := by
  have e := plus_mass s t univ
  have h := total_bound s (t+1)
  have a := still49 idle
  by_cases p : (t:ℤ)%2 = 1
  · have b := (odd_strong49 idle p).2
    omega
  omega

theorem progress49 (s : Strategy) (t : ℕ) (early : t < 14) :
    1 ≤ (plus s t univ).card := by
  by_contra! bad
  have idle : (plus s t univ).card = 0 := by omega
  have limit := stall_end49 idle
  have m (i : ℕ) : high s i ≤ high s (i+1) := by
    have := high_step s i
    omega
  have u1 := first_high s
  have u2 := high_step s 1
  have k := opening13 s 1 (by decide)
  have u3 := third_high s
  have u4 := fourth_high s (fun i e => clean11 s i (by omega))
  by_cases cap : t < 3
  · have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · change high s (0+1) ≥ 5 at u1
      omega
    · omega
    · change high s (2+1) ≥ 13 at u3
      omega
  have h := over_span (s:=s) (show 4 ≤ min 13 (t+1) by omega) 3
    (fun i _ e => opening13 s i (by omega))
  have u := m 13
  by_cases top : t = 13
  · subst t
    rw [min_eq_left (by decide)] at h
    omega
  rw [min_eq_right (by omega)] at h
  omega

/-- Every ordinary width stall is preceded by several abnormally
small increments. This includes all the moves up to but not including
the first stall, with no restriction on the strategy. -/
def losses49 (s : Strategy) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, (2 - (plus s i univ).card)

theorem budget49 (s : Strategy) (t : ℕ) :
    2*(t:ℤ) ≤ mass s t univ + losses49 s t := by
  induction t with
  | zero =>
    have a : mass s 0 univ = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).1
    simp [a]
  | succ n ih =>
    have x := plus_mass s n univ
    unfold losses49 at ih ⊢
    rw [sum_range_succ]
    omega

theorem deficit_before49 (idle : (plus s t univ).card = 0) :
    4 + 2*((t:ℤ)%2) ≤ losses49 s t := by
  have a := budget49 s t
  have b := still49 idle
  by_cases h : (t:ℤ)%2=1
  · have := (odd_strong49 idle h).2
    omega
  omega

#print axioms stall_end49
#print axioms progress49
#print axioms deficit_before49

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Count49.lean

```lean
import Date49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t : ℕ}

theorem three_ranges49 (s : Strategy) (t : ℕ) : (plus s t univ).card ≤ 3 := by
  apply le_trans _ (three49 (t+1)).le
  apply card_le_card
  intro d h
  have u := (range_step49.mp h).2
  have a : bonus d = 0 ∨ bonus d = 1 := by unfold bonus; split <;> simp
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

noncomputable def frequency49 (s : Strategy) (t k : ℕ) : ℕ :=
  ((range t).filter (fun j => (plus s j univ).card = k)).card

theorem frequency_step49 (s : Strategy) (t k : ℕ) :
    frequency49 s (t+1) k =
      frequency49 s t k + if (plus s t univ).card = k then 1 else 0 := by
  unfold frequency49
  rw [range_add_one, filter_insert]
  have p : t ∉ (range t).filter (fun j => (plus s j univ).card = k) := by simp
  split <;> simp [p]

theorem telescope49 (pre : ∀ i < t, 0 < (plus s i univ).card) :
    mass s t univ + frequency49 s t 1 = 2*(t:ℤ) + frequency49 s t 3 := by
  induction t with
  | zero =>
    have z : mass s 0 univ = 0 := sum_eq_zero fun i _ => (peak_zero _ s).trans (origin_val i).1
    simp [z, frequency49]
  | succ n ih =>
    have b := ih (fun i h => pre i (by omega))
    have lim := three_ranges49 s n
    have a := pre n (by omega)
    rw [plus_mass, frequency_step49, frequency_step49]
    split_ifs <;> omega

/-- A first stall requires strictly more one-unit than three-unit
increments among the preceding turns. -/
theorem imbalance49 (pre : ∀ i < t, 0 < (plus s i univ).card)
    (idle : (plus s t univ).card = 0) :
    14 ≤ t ∧ frequency49 s t 3 + 4 + 2*(t%2) ≤ frequency49 s t 1 := by
  have w := telescope49 pre
  have z := still49 idle
  constructor
  · by_contra! h
    have p := progress49 s t h
    omega
  by_cases h : (t:ℤ)%2 = 1
  · have u := (odd_strong49 idle h).2
    omega
  omega

#print axioms three_ranges49
#print axioms telescope49
#print axioms imbalance49

end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Begin49.lean

```lean
import GrowthProof

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem second_minus49 : ∀ f ∈ shell.powersetCard 3,
    2 ≤ ((f.biUnion outer) \ ({0,1,2} : Finset D)).card := by decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem third_unique49 : ∀ i : D, ∀ x ∈ thirdShell, ∀ y ∈ thirdShell,
    2 ≤ height i x → 2 ≤ height i y →
    (∀ j ∈ ({0,1,2} : Finset D), height j x ≤ 2) →
    (∀ j ∈ ({0,1,2} : Finset D), height j y ≤ 2) → x=y := by decide

theorem begin_mass49 (s : Strategy) :
    2 + mass s 2 {0,1,2} ≤ mass s 2 univ := by
  obtain ⟨f,h,e⟩ := second_sites s
  let S : Finset D := {0,1,2}
  let U := (f.biUnion outer) \ S
  have card : 2 ≤ U.card := second_minus49 f
    (mem_powersetCard.mpr ⟨h.trans (shell_front s),e⟩)
  have high (i : D) (m : i ∈ U) : (1:ℤ) ≤ M s 2 i := by
    obtain ⟨v,g,l⟩ := mem_biUnion.mp (mem_sdiff.mp m).1
    have a := (mem_filter.mp l).2
    have u : height i v ≤ H s 2 i := peak_lb _ (mem_filter.mp (h g)).1
    have b := bonus_upper s 2 i
    have : 0 ≤ bonus i := by unfold bonus;split <;> decide
    omega
  have inc := sum_le_sum (s:=U) high
  simp at inc
  have sub : U ⊆ univ \ S := by
    intro i m
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp m).2⟩
  have z : ∑ i ∈ U, M s 2 i ≤ mass s 2 (univ \ S) :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nonneg s 2 i)
  have q : mass s 2 (univ \ S) + mass s 2 S = mass s 2 univ :=
    sum_sdiff (subset_univ _)
  change 2 + mass s 2 S ≤ _
  omega

theorem begin49 (s : Strategy) (c : credit s 2 {0,1,2} ≤ 3) :
    ∃ i j : D, i ≠ j ∧ (∃ x ∈ front s 2 {i}, x ∉ front s 2 {0,1,2}) ∧
      (∃ x ∈ front s 2 {j}, x ∉ front s 2 {0,1,2}) := by
  let S : Finset D := {0,1,2}
  let F := front s 2 univ \ front s 2 S
  have card : 1 < F.card := by
    have a := global_bound s 2
    have b : 2 + mass s 2 S ≤ mass s 2 univ := begin_mass49 s
    have g : credit s 2 S ≤ 3 := c
    unfold credit at g
    have e := card_le_card (show front s 2 univ ⊆ F ∪ front s 2 S by
      intro v h
      by_cases u : v ∈ front s 2 S
      · exact mem_union_right _ u
      exact mem_union_left _ (mem_sdiff.mpr ⟨h,u⟩))
    have z := card_union_le F (front s 2 S)
    omega
  have info (v : V) (h : v ∈ F) :
      v ∈ thirdShell ∧ v ∉ front s 2 S ∧ (∀ j ∈ S, height j v ≤ 2) ∧
      ∃ i, v ∈ front s 2 {i} ∧ 2 ≤ height i v := by
    obtain ⟨p,out⟩ := mem_sdiff.mp h
    obtain ⟨m,i,_,l⟩ := mem_filter.mp p
    have ni : i ∉ S := fun hi => out (mem_filter.mpr ⟨m,i,hi,l⟩)
    refine ⟨third_front s p,out,?_,i,mem_filter.mpr ⟨m,i,mem_singleton_self _,l⟩,?_⟩
    · intro j hj
      by_contra! large
      apply out
      refine mem_filter.mpr ⟨m,j,hj,?_⟩
      intro x hx
      have f : height j x ≤ H s 2 j := peak_lb _ hx
      have u := height_rate s 2 j
      omega
    · obtain ⟨x,hx,e⟩ := peak_witness (height i) s 1
      have f := l x (burn_mono s (by decide : 1 ≤ 2) hx)
      have g := minus_one s i ni
      change height i x = H s 1 i at e
      omega
  obtain ⟨x,h,y,g,ne⟩ := one_lt_card.mp card
  obtain ⟨fx,outx,ax,i,mx,hx⟩ := info x h
  obtain ⟨fy,outy,ay,j,my,hy⟩ := info y g
  refine ⟨i,j,?_,⟨x,mx,outx⟩,⟨y,my,outy⟩⟩
  rintro rfl
  exact ne (third_unique49 i x fx y fy hx hy ax ay)

#print axioms begin49

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Continue49.lean

```lean
import Pressure49
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n t : ℕ} {d : D} {S : Finset D}

/-- At equality every next moving site and newly seen guard has
a parent advancing one of the specified directions. -/
theorem billed49 (eq : credit s (n+1) S ≤ credit s n S) :
    front s (n+1) S ∪ (seen s (n+1) \ seen s n) ⊆
    (front s n S).biUnion (award S (burn s n) (burn s (n+1))) := by
  have sub : (front s n S).biUnion (award S (burn s n) (burn s (n+1))) ⊆
      front s (n+1) S ∪ (seen s (n+1) \ seen s n) := by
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
  have a := award_sum s n S
  have b := card_sdiff_add_card_eq_card (show seen s n ⊆ seen s (n+1) from seen_mono s (Nat.le_succ n))
  have c := card_union_le (front s (n+1) S) (seen s (n+1) \ seen s n)
  unfold credit at eq
  rw [plus_mass] at eq
  have same := eq_of_subset_of_card_le sub (by omega)
  exact same.ge

theorem continue49 (eq : credit s (n+1) S ≤ credit s n S)
    (h : ∃ x ∈ front s n {d}, x ∉ front s n S) :
    ∃ x ∈ front s (n+1) {d}, x ∉ front s (n+1) S := by
  obtain ⟨x,m,f⟩ := h
  obtain ⟨p,a⟩ := past_active x m
  obtain ⟨y,e,_⟩ := forward_one d x
  obtain ⟨v,w⟩ := past_forward p a e
  have edge := (mem_filter.mp e).1
  have off : y ∉ front s (n+1) S ∪ (seen s (n+1) \ seen s n) := by
    intro q
    obtain ⟨b,hb,c⟩ := mem_biUnion.mp (billed49 eq q)
    obtain ⟨_,_,i,h,g,u⟩ := mem_filter.mp c
    apply f
    refine mem_filter.mpr ⟨p,i,h,?_⟩
    intro z hz
    have i1 := g z hz
    have i2 := u b (mem_filter.mp hb).1
    have i3 := (local_step i edge).1
    omega
  have hit : y ∈ burn s (n+1+1) := by
    rcases spread p edge with yb|yg
    · exact yb
    exfalso
    apply off
    refine mem_union_right _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,p,edge⟩,yg⟩,?_⟩)
    intro old
    obtain ⟨z,hz,fz⟩ := mem_biUnion.mp (mem_inter.mp old).1
    have h1 := w z (burn_mono s (Nat.le_succ n) hz) fz
    exact (a z hz).ne h1
  exact ⟨y,mem_filter.mpr ⟨hit,d,mem_singleton_self _,v⟩,fun u => off (mem_union_left _ u)⟩

theorem run49 (nt : n ≤ t) (eq : credit s t S ≤ credit s n S)
    (h : ∃ x ∈ front s n {d}, x ∉ front s n S) :
    H s n d + (t:ℤ) ≤ H s t d + n := by
  have aux : H s n d + (t:ℤ) ≤ H s t d + n ∧
      ∃ x ∈ front s t {d}, x ∉ front s t S := by
    induction t,nt using Nat.le_induction with
    | base => exact ⟨le_rfl,h⟩
    | succ m le ih =>
      have u : credit s m S ≤ credit s (m+1) S := credit_mono s _ (Nat.le_succ _)
      have g : credit s n S ≤ credit s m S := credit_mono s _ le
      obtain ⟨j,z⟩ := ih (u.trans eq)
      obtain ⟨x,hx,_⟩ := id z
      have act : active s m d := active_iff.mpr ⟨x,past_active x hx⟩
      unfold active at act
      exact ⟨by omega,continue49 (eq.trans g) z⟩
  exact aux.1

#print axioms run49
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Double49.lean

```lean
import Continue49
import Begin49

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t : ℕ} {d : D}

/-- A site of the second front outside all three positive directions
has a negative direction that keeps moving while their credit is flat. -/
theorem exclusive49 (start : 2 ≤ t) (par : (t:ℤ)%2=0)
    (low : credit s t {0,1,2} ≤ 3)
    (h : ∃ x ∈ front s 2 {d}, x ∉ front s 2 {0,1,2}) :
    (d=3 ∨ d=4 ∨ d=5) ∧ (t:ℤ) + H s 2 d ≤ 2*M s t d + 2 := by
  have paid := (open_credit49 s 2).1
  have run := run49 start (low.trans paid) h
  obtain ⟨x,m,f⟩ := h
  obtain ⟨p,a⟩ := past_active x m
  have off : d ∉ ({0,1,2} : Finset D) := fun h => f (mem_filter.mpr ⟨p,d,h,a⟩)
  have act : active s 2 d := active_iff.mpr ⟨x,p,a⟩
  have z := move_parity act
  have u := upper s t d
  have lb : (t:ℤ) + H s 2 d ≤ 2*M s t d + 2 := by split at u <;> omega
  exact ⟨by fin_cases d <;> first | decide | contradiction,lb⟩

theorem two_neg49 {i j : D} (start : 2 ≤ t) (par : (t:ℤ)%2=0)
    (low : credit s t {0,1,2} ≤ 3) (ne : i ≠ j)
    (a : ∃ x ∈ front s 2 {i}, x ∉ front s 2 {0,1,2})
    (b : ∃ x ∈ front s 2 {j}, x ∉ front s 2 {0,1,2}) :
    (t:ℤ) ≤ mass s t {3,4,5} + 1 := by
  obtain ⟨pi,ai⟩ := exclusive49 start par low a
  obtain ⟨pj,aj⟩ := exclusive49 start par low b
  have big := second_high s
  unfold high at big
  rw [six] at big
  have g0 := height_rate s 2 0
  have g1 := height_rate s 2 1
  have g2 := height_rate s 2 2
  have g3 := height_rate s 2 3
  have g4 := height_rate s 2 4
  have g5 := height_rate s 2 5
  have n3 := nonneg s t 3
  have n4 := nonneg s t 4
  have n5 := nonneg s t 5
  simp [mass]
  rcases pi with rfl|rfl|rfl <;> rcases pj with rfl|rfl|rfl <;> first | contradiction | omega

theorem even_strong49 (idle : (plus s t univ).card = 0) (par : (t:ℤ)%2=0) :
    mass s t {0,1,2} + 3 ≤ t ∧ mass s t univ + 6 ≤ 2*(t:ℤ) := by
  obtain ⟨p,q⟩ := even_pressure49 idle par (open_credit49 s t).1
  have n : 0 ≤ mass s t {0,1,2} := sum_nonneg (fun i _ => nonneg s t i)
  have start : 2 ≤ t := by omega
  have pay : 4 ≤ credit s t {0,1,2} := by
    by_contra! small
    have low : credit s t {0,1,2} ≤ 3 := by omega
    have step : credit s 2 {0,1,2} ≤ credit s t {0,1,2} := credit_mono s _ start
    obtain ⟨i,j,ne,a,b⟩ := begin49 s (step.trans low)
    have enough := two_neg49 start par low ne a b
    omega
  have off (d : D) (p : d ∈ ({0,1,2} : Finset D)) : ¬active s t d := by
    intro a
    have y : bonus d = 1 := by fin_cases d <;> first | rfl | contradiction
    have := no_gain49 idle a
    omega
  have bound := seen_le s t
  unfold credit at pay
  rw [off_front49 off,card_empty] at pay
  rw [mass_pair49]
  omega

#print axioms even_strong49
#print axioms two_neg49
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Uniform49.lean

```lean
import Double49
import Count49
import Transfer

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {t r : ℕ}

theorem width_ceiling49 (idle : (plus s t univ).card = 0) :
    mass s t univ + 6 ≤ 2*(t:ℤ) ∧ high s (t+1) + 9 ≤ 4*(t:ℤ) := by
  have cap : mass s t univ + 6 ≤ 2*(t:ℤ) := by
    by_cases p : (t:ℤ)%2 = 0
    · exact (even_strong49 idle p).2
    exact (odd_strong49 idle (by omega)).2
  have a := total_bound s (t+1)
  have q := plus_mass s t univ
  exact ⟨cap,by omega⟩

/-- Five turns after a first split. -/
theorem fifth49 (sp : splitAt s r) (clean : ∀ i < r, ¬splitAt s i) :
    2*(r:ℤ)+32 ≤ high s (r+5) := by
  have age := (first_split_bounds sp clean).1
  have hr := split_twenty sp clean
  have g := gain_after (u:=r+4) sp clean (by omega)
    (fun d => by have := reserve_five s d (t:=r) (by omega) clean; omega)
  have more (j : ℕ) (l : r ≤ j) (start : 2*(j:ℤ) ≤ high s j)
      (up : 4*(j:ℤ) + high s r ≤ high s j + 4*r + 5) :
      high s j + 2 ≤ high s (j+1) := by
    have b := two_or_more start (by
      intro i
      have c := reserve_five s i (t:=r) (by omega) clean
      have w := span_mono s i l
      unfold span at c w
      omega)
    have e := high_step s j
    omega
  have big : high s r + 11 ≤ high s (r+4) ∨ 2*(r:ℤ)+31 ≤ high s (r+4) := by
    by_cases even : high s r % 2 = 0
    · have a := high_step s r
      rw [sp.1] at a
      have b := high_step s (r+1)
      have c := high_step s (r+2)
      change high s (r+2) = _ at b
      change high s (r+3) = _ at c
      have e := (post_split sp clean).1
      have f := (post_split sp clean).2 even
      have u := more (r+3) (by omega) (by omega) (by omega)
      left
      change high s (r+3) + 2 ≤ high s (r+4) at u
      omega
    right
    omega
  rcases big with u|u
  · have y := more (r+4) (by omega) (by omega) (by omega)
    change high s (r+4)+2 ≤ high s (r+5) at y
    omega
  have a := need_bound s (r+4)
  have v := total_bound s (r+4)
  unfold need at a
  obtain ⟨x,p⟩ := card_pos.mp (show 0 < (front s (r+4) univ).card by omega)
  obtain ⟨d,_,h⟩ := nonzero x p
  have z : 0 < (moves s (r+4)).card :=
    card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have y := high_step s (r+4)
  change high s (r+5) = _ at y
  omega

theorem progress17 (s : Strategy) (t : ℕ) (early : t < 17) :
    1 ≤ (plus s t univ).card := by
  classical
  by_cases small : t < 14
  · exact progress49 s t small
  by_contra! bad
  have cap := (width_ceiling49 (s:=s) (t:=t) (by omega)).2
  by_cases ex : ∃ r < t, splitAt s r
  · let r := Nat.find ex
    obtain ⟨lt,sp⟩ : r < t ∧ splitAt s r := Nat.find_spec ex
    have clean : ∀ i < r, ¬splitAt s i :=
      fun i h a => Nat.find_min ex h ⟨h.trans lt,a⟩
    have start := (first_split_bounds sp clean).1
    have high0 := split_twenty sp clean
    by_cases short : t ≤ r+3
    · have g := gain_after (u:=t+1) sp clean (by omega)
        (fun d => by have := reserve_five s d (t:=r) (by omega) clean; omega)
      omega
    have h := fifth49 sp clean
    rw [show r+5=t+1 by omega] at h
    omega
  have clear : ∀ i < t, ¬splitAt s i := fun i h a => ex ⟨i,h,a⟩
  have h := prefix_five s t (by omega) clear
  have m := before_split s t clear
  have y := high_step s t
  omega

theorem stall_test49 (pre : ∀ i < t, 0 < (plus s i univ).card)
    (idle : (plus s t univ).card = 0) :
    17 ≤ t ∧ frequency49 s t 3 + 6 ≤ frequency49 s t 1 := by
  have h := telescope49 pre
  have cap := (width_ceiling49 idle).1
  constructor
  · by_contra! low
    have := progress17 s t low
    omega
  omega

#print axioms width_ceiling49
#print axioms fifth49
#print axioms progress17
#print axioms stall_test49
end Bio.hexagonal_grid_firefighter_one_per_turn.Front

```

## Normal30.lean

```lean
import Uniform49
import FinalBounds39

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Align
open Finset Front Deadlines Checker Load
variable {s : Strategy} {t : ℕ}

/-- The extra 18-step opening hypothesis from the checked normal-form
tables extends the necessary age. This is a restricted result. -/
theorem normal_stall49 (initial : Reached s 0)
    (idle : (plus s t univ).card = 0) : 30 ≤ t := by
  have f := (width_ceiling49 idle).2
  have low : 17 ≤ t := by
    by_contra! h
    have := progress17 s t h
    omega
  by_contra! small
  have h := (bridge91 (verified39 initial)).2.2 (t+1) (by omega) (by omega)
  omega

/-- A version directly on a fixed finite region, in the orientation of
the opening tables. Only the first seventeen burned sets must agree. -/
theorem positioned_stall49 {A : Finset V} (o : origin ∈ A)
    (fits : Fits A 17) (nf : Normal A 18) (pos : Positioned A)
    (play17 : ∀ k ≤ 17, burn s k = ball A k)
    (idle : (plus s t univ).card = 0) : 30 ≤ t :=
  normal_stall49 (low ⟨o,fits⟩ nf pos play17) idle

#print axioms normal_stall49
#print axioms positioned_stall49
end Bio.hexagonal_grid_firefighter_one_per_turn.Align

```
