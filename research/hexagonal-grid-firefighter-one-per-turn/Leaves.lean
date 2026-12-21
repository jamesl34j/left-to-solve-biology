import HoneycombProof

/- An obstruction at a supporting line of the final burn. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset

variable {s : Strategy} {n : ℕ} {u v p q w g : V}

/-- The source cannot be a leaf. Every leaf is reached along its only
possible internal edge. -/
theorem leaf_time (C : Contained (play s n)) (hu : u ∈ burn s n)
    (only : ∀ z ∈ nbrs u, z ∈ burn s n → z = p) :
    p ∈ burn s n ∧ first s u = first s p + 1 := by
  cases e : first s u with
  | zero =>
    have sub : nbrs u ⊆ insert p (due (burn s n) (first s) 1) := by
      intro z hz
      by_cases h : z ∈ burn s n
      · exact mem_insert.mpr (Or.inl (only z hz h))
      · exact mem_insert.mpr (Or.inr (mem_due.mpr ⟨h,u,hu,hz,by omega⟩))
    have a := (card_le_card sub).trans (card_insert_le _ _)
    have b := (necessary C).budget 1
    rw [three] at a
    omega
  | succ t =>
    obtain ⟨x,hx,adj,hit⟩ := previous C hu e
    have eq := only x (reverse_nbr adj) hx
    subst x
    exact ⟨hx,by omega⟩

/-- Two leaf contacts of a guard with no other contact cannot have
parents joined by a burnt two-edge path. -/
theorem leaf_gap (C : Contained (play s n)) (R : Regular (burn s n) (first s))
    (a : u ∈ burn s n) (b : v ∈ burn s n) (ne : u ≠ v)
    (la : ∀ z ∈ nbrs u, z ∈ burn s n → z = p)
    (lb : ∀ z ∈ nbrs v, z ∈ burn s n → z = q)
    (out : g ∉ burn s n) (gu : u ∈ nbrs g) (gv : v ∈ nbrs g)
    (both : ∀ z ∈ nbrs g, z ∈ burn s n → z = u ∨ z = v)
    (pw : w ∈ nbrs p) (qw : w ∈ nbrs q) : w ∉ burn s n := by
  intro hw
  obtain ⟨hp,ep⟩ := leaf_time C a la
  obtain ⟨hq,eq⟩ := leaf_time C b lb
  have edge := (necessary C).edge
  have t₁ := edge p hp w pw hw
  have t₂ := edge q hq w qw hw
  have t₃ := edge w hw p (reverse_nbr pw) hp
  have t₄ := edge w hw q (reverse_nbr qw) hq
  have hg : g ∈ rim (burn s n) := mem_rim.mpr ⟨out,u,a,reverse_nbr gu⟩
  obtain ⟨d,hd⟩ := has_date hg (first s)
  obtain ⟨z,hz,mz,_,sep⟩ := four_turns C R hd
  rcases both z hz mz with rfl|rfl
  · have := sep v gv b ne.symm
    omega
  · have := sep u gu a ne
    omega

/-- At the smallest X coordinate, if only color one occurs, each
occupied position must be a leaf. -/
theorem single_row (i j : ℤ) (row : ∀ y : ℤ, (i,y,0) ∉ burn s n) :
    ∀ z ∈ nbrs (i,j,1), z ∈ burn s n → z = (i+1,j,0) := by
  intro z h m
  simp [nbrs] at h
  rcases h with rfl|rfl|rfl
  · exact False.elim (row _ m)
  · rfl
  · exact False.elim (row _ m)

theorem pair_hole (C : Contained (play s n)) (R : Regular (burn s n) (first s))
    (i j : ℤ) (low : ∀ z ∈ burn s n, i ≤ X z)
    (row : ∀ y : ℤ, (i,y,0) ∉ burn s n)
    (a : (i,j,1) ∈ burn s n) (b : (i,j+1,1) ∈ burn s n) :
    (i+1,j,1) ∉ burn s n := by
  refine leaf_gap C R a b (by simp) (single_row i j row)
    (single_row i (j+1) row) (row (j+1)) (by simp [nbrs]) (by simp [nbrs])
    ?_ (by simp [nbrs]) (by simp [nbrs])
  intro z h m
  have lim := low z m
  simp [nbrs] at h
  rcases h with rfl|rfl|rfl <;> simp [X] at lim ⊢

/-- In regular play the minimum X row consisting only of color one cannot
contain three consecutive occupied positions. -/
theorem no_triple (C : Contained (play s n)) (R : Regular (burn s n) (first s))
    (i j : ℤ) (low : ∀ z ∈ burn s n, i ≤ X z)
    (row : ∀ y : ℤ, (i,y,0) ∉ burn s n)
    (a : (i,j-1,1) ∈ burn s n) (b : (i,j,1) ∈ burn s n) :
    (i,j+1,1) ∉ burn s n := by
  intro c
  have left := pair_hole C R i (j-1) low row a (by simpa using b)
  have right := pair_hole C R i j low row b c
  obtain ⟨par,ep⟩ := leaf_time C b (single_row i j row)
  have lone : ∀ z ∈ nbrs (i+1,j,0), z ∈ burn s n → z = (i,j,1) := by
    intro z h m
    simp [nbrs] at h
    rcases h with rfl|rfl|rfl
    · exact False.elim (right m)
    · rfl
    · exact False.elim (left m)
  have eq := (leaf_time C par lone).2
  omega

/-- Each block of three on the minimum X row leaves a vacancy, so
a run of 3m positions contains at most 2m burnt sites. -/
theorem row_density (C : Contained (play s n)) (R : Regular (burn s n) (first s))
    (i j : ℤ) (low : ∀ z ∈ burn s n, i ≤ X z)
    (row : ∀ y : ℤ, (i,y,0) ∉ burn s n) (m : ℕ) :
    ((range (3*m)).filter fun r : ℕ => (i,j+(r:ℤ),1) ∈ burn s n).card ≤ 2*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let F := fun r : ℕ => (i,j+(r:ℤ),1) ∈ burn s n
    let k := 3*m
    have no : F k → F (k+1) → ¬F (k+2) := by
      intro a b c
      dsimp only [F] at a b c
      refine no_triple C R i (j+(k:ℤ)+1) low row ?_ ?_ ?_
      · simpa using a
      · simpa [add_assoc] using b
      · rw [add_assoc,show (1:ℤ)+1 = 2 by decide]
        simpa [add_assoc] using c
    change ((range k).filter F).card ≤ 2*m at ih
    rw [show 3*(m+1) = k+2+1 by omega]
    change ((range (k+2+1)).filter F).card ≤ 2*(m+1)
    rw [range_add_one,range_add_one,range_add_one,filter_insert,filter_insert,filter_insert]
    by_cases a : F k <;> by_cases b : F (k+1) <;> by_cases c : F (k+2)
    all_goals
      first
      | exact False.elim (no a b c)
      | simp only [a,b,c,if_true,if_false]
        have h₁ := card_insert_le k ((range k).filter F)
        have h₂ := card_insert_le (k+1) ((range k).filter F)
        have h₃ := card_insert_le (k+2) ((range k).filter F)
        have h₄ := card_insert_le (k+1) (insert k ((range k).filter F))
        have h₅ := card_insert_le (k+2) (insert k ((range k).filter F))
        have h₆ := card_insert_le (k+2) (insert (k+1) ((range k).filter F))
        omega

end Bio.hexagonal_grid_firefighter_one_per_turn

#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.leaf_gap
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.pair_hole
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.no_triple
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.row_density
