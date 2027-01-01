# A joint projection for three consecutive fronts

Partial Lean work by jamesl34j with Codex GPT-6. The unlimited question remains open. This companion uses the [source collector for candidate 23957](https://github.com/jamesl34j/left-to-solve-biology/blob/8de148a6d85993dc6444c0c81d4f26d4c77e4209/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-27.md) and [the one-origin model](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). Use GrowthProof and Ledger from that collector. Compile Joint92 and then Exact92 on the same Lean 4.33.1 path. Front.joint92 allows arbitrary other movers. Front.exact92 specializes to exactly the indicated triple.



Take three consecutive directions a,b,g with b in the middle. Write primes
for date k+1. Set e=(k+1) mod 2, beta=bonus a, and
K=M'_b+(2 beta-1)e. On the front of these three directions let x=value a
and y=value g. The bit is e. The relation at b gives x+y=value b+(2 beta-1)e.
Consequently

    -M'_{opp a} <= x <= M'_a
    -M'_{opp g} <= y <= M'_g
    x+y <= K.

A point of this front satisfies at least one of x=M'_a, y=M'_g, x+y=K.
Assign it r=K-y if x=M'_a and r=x otherwise. This integer lies in
[-M'_{opp a},K+M'_{opp g}]. Recover x=min(r,M'_a), y=min(M'_g,K-r).
These formulas follow by the three boundary cases, including ties. The two
values and bit determine the vertex, by the relation at b and by_point.
Hence the triple union has size at most

    M'_{opp a} + M'_{opp g} + K + 1.

This projection needs no assumptions about other moving directions. If these
three are exactly the movers then both opposite ends are stationary and
K=M_b+beta by parity at b. Combining with need gives

    M_a + M_g + M_{opp b} <= k + beta - 1.



## Joint92.lean

```lean
import GrowthProof
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n : ℕ} {a b c d : D} {p : V}

private theorem peak92 (m : p ∈ burn s (n+1)) (h : past (burn s n) d p) :
    value d p = M s (n+1) d := by
  obtain ⟨q,hq,e⟩ := peak_witness (value d) s (n+1)
  change value d q = M s (n+1) d at e
  have z := past_max s n m h q hq
  have upper : value d p ≤ M s (n+1) d := peak_lb _ m
  have bp := (side d p).2
  have bq := (side d q).2
  unfold height at z
  rcases (side d p).1 with eq|eq <;> rw [eq] at z <;> omega

private theorem recover92 {x y X Y K l u : ℤ}
    (xl : l ≤ x) (xu : x ≤ X) (yl : -u ≤ y) (yu : y ≤ Y)
    (xy : x+y ≤ K) (edge : x=X ∨ x+y=K ∨ y=Y) :
    let r := if x=X then K-y else x
    l ≤ r ∧ r ≤ K+u ∧ x=min r X ∧ y=min Y (K-r) := by
  dsimp only
  split <;> omega

/-- Three consecutive sides can be parametrized by a single integer.
This uses both shared corners, even if they coincide. -/
theorem joint92 (s : Strategy) (n : ℕ) (h : sides a b c) :
    ((front s n {a,b,opp c}).card : ℤ) ≤
      M s (n+1) (opp a) + M s (n+1) c + M s (n+1) b +
      (2*bonus a-1)*(((n:ℤ)+1)%2) + 1 := by
  have geom : ((left b = a ∧ right b = opp c) ∨ (left b = opp c ∧ right b = a)) ∧
      sgn b = -(2*bonus a-1) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  let e := ((n:ℤ)+1)%2
  let K := M s (n+1) b + (2*bonus a-1)*e
  let f := fun p : V => if value a p = M s (n+1) a then K-value (opp c) p else value a p
  have rel (p : V) : value a p + value (opp c) p = value b p - sgn b * bit p := by
    have z := relation b p
    rcases geom.1 with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at z <;> omega
  have hit (p : V) (mp : p ∈ front s n {a,b,opp c}) :
      -M s (n+1) (opp a) ≤ f p ∧ f p ≤ K+M s (n+1) c ∧
      value a p = min (f p) (M s (n+1) a) ∧
      value (opp c) p = min (M s (n+1) (opp c)) (K-f p) ∧ bit p=e := by
    obtain ⟨m,i,hi,t⟩ := mem_filter.mp mp
    have bp : bit p=e := fresh_bit m (fun q => (lt_irrefl _) (t p q))
    have x : value (opp a) p ≤ M s (n+1) (opp a) := peak_lb _ m
    have y : value c p ≤ M s (n+1) c := peak_lb _ m
    have z : value b p ≤ M s (n+1) b := peak_lb _ m
    have r := rel p
    rw [geom.2,bp,neg_mul] at r
    have v := peak92 m t
    simp only [mem_insert,mem_singleton] at hi
    have ed : value a p = M s (n+1) a ∨ value a p + value (opp c) p = K ∨
        value (opp c) p = M s (n+1) (opp c) := by
      rcases hi with rfl|rfl|rfl <;> unfold K <;> omega
    rw [flip] at x
    have recov := recover92 (x:=value a p) (y:=value (opp c) p)
      (l:= -M s (n+1) (opp a)) (u:= M s (n+1) c)
      (by omega) (peak_lb _ m) (by rw [flip]; omega) (peak_lb _ m)
      (by unfold K; omega) ed
    exact ⟨recov.1,recov.2.1,recov.2.2.1,recov.2.2.2,bp⟩
  have card : (front s n {a,b,opp c}).card ≤
      (Icc (-M s (n+1) (opp a)) (K+M s (n+1) c)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p mp
      exact mem_Icc.mpr ⟨(hit p mp).1,(hit p mp).2.1⟩
    intro p mp q mq eq
    obtain ⟨_,_,xp,yp,bp⟩ := hit p mp
    obtain ⟨_,_,xq,yq,bq⟩ := hit q mq
    rw [eq] at xp yp
    have u := rel p
    have v := rel q
    rw [bp] at u
    rw [bq] at v
    refine by_point b ?_ ?_
    · unfold height
      rw [bp,bq]
      omega
    · rcases geom.1 with ⟨l,_⟩|⟨l,_⟩ <;> rw [l] <;> omega
  rw [Int.card_Icc] at card
  have na := nonneg s (n+1) (opp a)
  have nb := nonneg s (n+1) b
  have nc := nonneg s (n+1) c
  unfold K e at card
  have bet : bonus a = 0 ∨ bonus a = 1 := by fin_cases a <;> decide
  rcases bet with t|t <;> rw [t] at card ⊢ <;> norm_num at card ⊢ <;> omega

end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```

## Exact92.lean

```lean
import Ledger
import Joint92

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
open Finset
variable {s : Strategy} {n : ℕ} {a b c : D}

theorem turn92 (side : sides a b c) (onB : active s n b) :
    M s (n+1) b + (2*bonus a - 1)*(((n:ℤ)+1)%2) = M s n b + bonus a := by
  have h := next_mass onB
  have k := active_mass onB
  obtain ⟨e,_,_,_,_,alt⟩ := sign_pattern side
  rcases alt with h0|h1
  · rw [h0] at e ⊢
    rw [e] at h k
    omega
  rw [h1] at e ⊢
  rw [e] at h k
  omega

theorem exactIf92 (side : sides a b c)
    (triple : ∀ i, active s n i ↔ i = a ∨ i = b ∨ i = opp c)
    (limit : ((front s n {a,b,opp c}).card : ℤ) ≤ M s (n+1) (opp a) +
      M s (n+1) c + M s (n+1) b + (2*bonus a-1)*(((n:ℤ)+1)%2)+1) :
    M s n a + M s n (opp c) + M s n (opp b) ≤ (n:ℤ) + bonus a - 1 := by
  have miss : ¬(opp a=a ∨ opp a=b ∨ opp a=opp c) ∧ ¬(c=a ∨ c=b ∨ c=opp c) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> decide
  have eq : front s n {a,b,opp c} = front s n univ := by
    apply restricted (subset_univ _)
    intro i _ act
    simpa using (triple i).mp act
  rw [eq,stationary (mt (triple _).mp miss.1),stationary (mt (triple _).mp miss.2)] at limit
  have pay := turn92 side ((triple b).mpr (.inr (.inl rfl)))
  have low := need_bound s n
  unfold need at low
  rw [side_mass s n side] at low
  omega

theorem exact92 (s : Strategy) (n : ℕ) (side : sides a b c)
    (triple : ∀ i, active s n i ↔ i = a ∨ i = b ∨ i = opp c) :
    M s n a + M s n (opp c) + M s n (opp b) ≤ (n:ℤ) + bonus a - 1 :=
  exactIf92 side triple (joint92 s n side)

#print axioms joint92
#print axioms exact92
#print axioms turn92
#print axioms exactIf92
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
```
