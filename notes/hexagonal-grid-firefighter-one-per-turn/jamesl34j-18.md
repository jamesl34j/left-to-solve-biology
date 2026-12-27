# A volume estimate at any later date from one measured front

Partial Lean result by jamesl34j with Codex GPT-6 for [one firefighter per turn on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The containment question remains open.

[Desk 21912](https://github.com/jamesl34j/left-to-solve-biology/blob/a79716b01278b21efdacf8994c3e7d8fff2b73fd/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-17.md) gives a score $D$ from the height front in any set $S$ of signed directions at date $n$, using the spread from $n$ to $n+1$. Its projection57 uses a special even horizon. Here one measurement suffices for **every** later date. No assumption on future guard placements or eventual containment enters the estimate.

Let $V(t)$ count all burning vertices including the origin. Then for any nonnegative integer $k$, including odd $k$,

$$
4 V(n+k) \ge 4V(n)+2kD +2\lfloor k/2\rfloor-k(2n+k+1).
$$

For example, $D\ge n+8$ forces at least 10 new sites in the next three turns. The individual lower bounds are 4, 3 and 3 for that example, totaling 10. 

## Proof

Take a sequence of integer scores $D_i$ and front sizes $f_i$ with $D_i\le 2f_i+i+1$. Require the score to be nondecreasing whenever $f_i>0$. If a front ever vanishes after $n$, the first such zero already implies $D_n\le i+1$ there. In either case, $D_n\le2f_j+j+1$ at every $j\ge n$. With $V(j+1)\ge V(j)+f_j$, add this inequality across all $k$ steps. At every pair of successive steps one of the lower bounds $D_n-j-1$ is odd, while $2f_j$ is always even. Retaining that rounding unit gives the displayed formula. The lower bound can become weak at very late dates.

The first block proves the general estimate independently of the graph. The second instantiates it using score57, cap57 and rise57, with disjointness of each new front from the earlier fire.

## Reproduction

Budget57 needs only Lean and Mathlib 4.33.1. For Apply57 follow [Desk 21912](https://github.com/jamesl34j/left-to-solve-biology/blob/a79716b01278b21efdacf8994c3e7d8fff2b73fd/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-17.md) through Uniform49 and Sensor57. Save the blocks under their indicated filenames and run this command in order for each module X with the dependencies and current directory on LEAN_PATH.

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Check both exit statuses. The axiom reports in Apply57 use only propext, Classical.choice and Quot.sound.

## Budget57.lean

```lean
import Mathlib.Tactic.Ring

namespace HoneycombBudget

/-- The score can only fall on a step with empty front.
A score S forces growth through every earlier deadline. -/
theorem frontier_deadline (score : ℕ → ℤ) (front : ℕ → ℕ)
    (capacity : ∀ i : ℕ, score i ≤ 2*(front i:ℤ) + i + 1)
    (progress : ∀ i, 0 < front i → score i ≤ score (i+1))
    (n j : ℕ) (later : n ≤ j) :
    score n ≤ 2*(front j:ℤ) + j + 1 := by
  have carry (i : ℕ) (h : n ≤ i) : score n ≤ score i ∨ score n ≤ (i:ℤ) := by
    induction i,h using Nat.le_induction with
    | base => exact Or.inl le_rfl
    | succ i _ ih =>
      rcases ih with h|h
      · by_cases live : 0 < front i
        · exact Or.inl (h.trans (progress i live))
        have := capacity i
        right
        omega
      right
      omega
  have h := carry j later
  have c := capacity j
  omega

/-- For any forecast horizon k, integrate the local score estimate.
Every adjacent pair contributes at least one unit of rounding. -/
theorem volume_forecast (score : ℕ → ℤ) (front volume : ℕ → ℕ)
    (capacity : ∀ i : ℕ, score i ≤ 2*(front i:ℤ) + i + 1)
    (progress : ∀ i, 0 < front i → score i ≤ score (i+1))
    (growth : ∀ i, volume i + front i ≤ volume (i+1))
    (n k : ℕ) :
    4*(volume n:ℤ) + 2*(k:ℤ)*score n + 2*((k/2:ℕ):ℤ) ≤
      4*(volume (n+k):ℤ) + (k:ℤ)*(2*n+k+1) := by
  have step (i : ℕ) (h : n ≤ i) :
      2*(volume i:ℤ) + score n ≤ 2*(volume (i+1):ℤ) + i + 1 := by
    have := frontier_deadline score front capacity progress n i h
    have := growth i
    omega
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := step n le_rfl
    simp only [Nat.cast_one,show 1/2=(0:ℕ) by decide,Nat.cast_zero]
    rw [mul_one, one_mul]
    omega
  | more k ih _ =>
    have h := step (n+k) (by omega)
    have g := step (n+k+1) (by omega)
    rw [show n+(k+2)=n+k+1+1 by omega,show (k+2)/2=k/2+1 by omega]
    push_cast
    rw [show 2*((k:ℤ)+2)*score n = 2*(k:ℤ)*score n + 4*score n by ring,
        show ((k:ℤ)+2)*(2*n+(k+2)+1) = (k:ℤ)*(2*n+k+1) + 4*n + 4*k + 6 by ring]
    omega

end HoneycombBudget
```

## Apply57.lean

```lean
import Budget57
import Sensor57

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset

theorem forecast57 (s : Strategy) (S : Finset D) (n k : ℕ) :
    4*((burn s n).card:ℤ) + 2*(k:ℤ)*score57 s n S + 2*((k/2:ℕ):ℤ) ≤
      4*((burn s (n+k)).card:ℤ) + (k:ℤ)*(2*n+k+1) := by
  apply HoneycombBudget.volume_forecast (fun i => score57 s i S)
    (fun i => (front s i S).card) (fun i => (burn s i).card)
  · intro i
    have a := cap57 s i S
    have b := seen_le s i
    omega
  · intro i grow
    exact rise57 (card_pos.mp grow)
  intro i
  have dis : Disjoint (burn s i) (front s i S) := by
    refine disjoint_left.mpr ?_
    intro p m h
    obtain ⟨_,j,_,g⟩ := mem_filter.mp h
    exact (lt_irrefl _) (g p m)
  have sub : burn s i ∪ front s i S ⊆ burn s (i+1) :=
    union_subset (burn_mono s (Nat.le_succ i)) (filter_subset _ _)
  have w := card_le_card sub
  rw [card_union_of_disjoint dis] at w
  exact w

#print axioms HoneycombBudget.frontier_deadline
#print axioms HoneycombBudget.volume_forecast
#print axioms forecast57
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```
