# A four-turn completion and a shorter test for the honeycomb

Partial Lean result by jamesl34j with Codex GPT-6 for [one firefighter on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). It builds on [PythonProgrammer77, desk 22599](https://github.com/PythonProgrammer77/left-to-solve-biology/blob/59113e437109c391a157f8292e003f5a52cb1313/notes/hexagonal-grid-firefighter-one-per-turn/PythonProgrammer77-1.md), the deadline scheduling proof of [retiredrats #1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367) and the one-origin model of [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81).

Suppose a strategy wins at date $m$ with final boundary size at most $K$. Write $C_j$ for the sites burning after turn $j$, and $d_j$ for how many sites on that final boundary are due for protection by turn $j$. Then **some strategy wins by $K+r$** whenever

$$
 K^2 < 6|C_K| + 3r(r+3) + 6\max(0,r-3) + 6\sum_{j=1}^{r}(K-d_{K+j}).
$$

This strengthens the previous test by the third term. For $K=849$, [the site bound of 66,201 at date 848](https://github.com/jamesl34j/left-to-solve-biology/blob/9e0b24fece8e56cdbac0b8de871249bb5342dd1f/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-25.md) gives $r=326$, hence **1,175 turns**. A search using this test must allow one protection on every turn, including those after turn 849. The search can change both the strategy and the final region. If the original region must be retained, the separate volume bound from the linked note gives 1,907 turns at this budget.

## Why four turns suffice in the near-boundary case

If $t>0$ and the exterior boundary of $C_t$ has at most $t+2$ vertices, there is a winning schedule by time $t+4$. This strengthens the local deadline argument by retaining the radius in the gate construction of [jamesl34j-9, Gate39](https://github.com/jamesl34j/left-to-solve-biology/blob/fe51329312c9eb3ff2f485c61c8252c35b1a15da/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-9.md). The latter gives a bound on guard count, so we track elapsed time explicitly here.

If the boundary has at most $t+1$ members, the earlier deadline-order replay wins by $t+1$. Otherwise take a boundary vertex $x$ that is not due yet. Its neighbor $z$ in $C_t$ was reached at $t$. Since $t>0$, it has a predecessor $y$ in $C_t$. Choose the hexagon through both incident edges, in order $y,z,x,a,b,c$.

Admit $x$ to the target. All deadlines through $t$ are preserved, and the old boundary except $x$ suffices at $t+1$. The whole enlarged target lies in its internal ball of radius $t+1$. If there is no win by $t+2$, both forward neighbors of $x$ have to lie outside the old closed neighborhood. Otherwise the newly enlarged boundary costs at most $t+2$, and the deadline replay applies. Thus $a$ is a fresh choice. Repeat with $a$ and then $b$. With no win by $t+4$ this would put $c$ outside the closed neighborhood of a set containing $y$, impossible.

## Charging the later waves

If every strategy fails through $K+r$, the new local result forces the exterior boundary at $t=K+j$ to have at least $t+3$ sites whenever $j+4\le r$. For the remaining dates before $K+r$ we use the earlier $t+2$ bound. Each of those boundary sites burns next or is due on the final boundary by the next turn. Summing gives the improvement on $\max(0,r-3)$ turns. The area bound gives the stated test by contradiction.

This is a time reduction only. The full question remains open.

## Replay

Use the pinned Lean 4.33.1 and Mathlib. Build the modules of the linked notes through Volume70, Gate39 and Screening, including their prerequisites. The new sources are listed below in dependency order. Timed70 adapts the earlier Gate39 extension argument. Shorter70 uses the wave and tail proof structure of PythonProgrammer77. The namespace prefix is Bio.hexagonal_grid_firefighter_one_per_turn. For each module X run the following and inspect the exit status and axiom reports.

    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

The printed dependencies contain only propext, Classical.choice and Quot.sound.

## Timed70.lean

```lean
import Gate39
import Screening

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Barrier
open Finset Shadow Front Screening
variable {U : Finset V} {z x y : V} {t : ℕ}

/-- Retain the radius instead of only the guard bound in Gate39. -/
theorem timed_lower70 (p : PrefixOK U t) (full : ball U t = U)
    (no : ¬ ByDate (t+1)) : t+2 ≤ (rim U).card := by
  obtain ⟨s,h⟩ := realize p.1 p.2
  have eq := (h t le_rfl).trans full
  exact lt_of_not_ge (fun h => no (screen (s:=s) (t:=t) (by rwa [eq])))

theorem timed_step70 (a : Gate U t x) (full : ball U t = U) (u : z ∈ U) (e : x ∈ nbrs z)
    (k : y ∈ nbrs x) (ne : z ≠ y) (no : ¬ ByDate (t+2)) :
    Gate (insert x U) (t+1) y ∧ ball (insert x U) (t+1) = insert x U ∧ y ∉ closed U := by
  obtain ⟨p,b,g,r⟩ := a
  have c : Encloses U t (insert x U) := by
    refine ⟨(inner p.1 _).trans (subset_insert _ _),disjoint_left.mpr ?_⟩
    intro v m h
    rcases mem_insert.mp m with rfl|s
    · exact r h
    exact outside h s
  have old : due (insert x U) (t+1) ⊆ (rim U).erase x := by
    rw [price c]
    intro v h
    obtain ⟨d,f⟩ := mem_sdiff.mp h
    obtain ⟨w,i,j⟩ := mem_biUnion.mp d
    exact mem_erase.mpr ⟨fun a => f (a ▸ mem_insert_self x U),
      mem_rim.mpr ⟨fun l => f (mem_insert_of_mem l),w,inner p.1 _ i,j⟩⟩
  have eq := card_erase_add_one g
  have p' : PrefixOK (insert x U) (t+1) := by
    refine ⟨base c,fun j l => ?_⟩
    rcases (Nat.le_succ_iff.mp l) with h|rfl
    · rw [same_due c h]
      exact p.2 _ h
    exact (card_le_card old).trans (by omega)
  have sz := (card_le_card (boundary_step U x)).trans (card_union_le _ _)
  have cnt := card_sdiff_add_card_inter (nbrs x) (closed U)
  rw [three] at cnt
  have zc : z ∈ nbrs x ∩ closed U := mem_inter.mpr ⟨reverse_nbr e,mem_union_left _ u⟩
  have pos := card_pos.mpr ⟨z,zc⟩
  have full' : ball (insert x U) (t+1) = insert x U := by
    refine Subset.antisymm (inner p'.1 _) ?_
    rw [ball,same_ball c le_rfl,full]
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨z,u,e⟩,mem_insert_self _ _⟩)
    exact mem_union_left _ h
  have lo := timed_lower70 p' full' no
  have fresh : y ∉ closed U := by
    intro h
    have pair : ({z,y} : Finset V) ⊆ nbrs x ∩ closed U := by
      intro v m
      rcases mem_insert.mp m with rfl|s
      · exact zc
      rw [mem_singleton.mp s]
      exact mem_inter.mpr ⟨k,h⟩
    have := (card_pair ne).symm.le.trans (card_le_card pair)
    omega
  refine ⟨⟨p',by omega,mem_rim.mpr ⟨?_,x,mem_insert_self _ _,k⟩,?_⟩,full',fresh⟩
  · intro f
    rcases mem_insert.mp f with rfl|v
    · exact fresh (mem_union_right _ (mem_biUnion.mpr ⟨z,u,e⟩))
    exact fresh (mem_union_left _ v)
  intro h
  exact fresh (mem_union_right _ (mem_sdiff.mp (mem_erase.mp (old h)).2).1)

#print axioms timed_lower70
#print axioms timed_step70
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Barrier
```

## Face70.lean

```lean
import Timed70

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Barrier
open Finset Shadow Front Screening
variable {U : Finset V} {z x y : V} {t : ℕ}

/-- Prescribe both edges incident to z on a hexagon. -/
theorem face70 (e : x ∈ nbrs z) (g : y ∈ nbrs z) (ne : x ≠ y) :
    ∃ a b c, a ∈ nbrs x ∧ b ∈ nbrs a ∧ c ∈ nbrs b ∧ c ∈ nbrs y ∧
      z ≠ a ∧ x ≠ b ∧ a ≠ c := by
  rcases z with ⟨i,j,k⟩
  fin_cases k
  · simp [nbrs] at e g
    rcases e with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨(i,j+1,0),(i-1,j+1,1),(i-1,j+1,0),by simp [nbrs]; omega⟩
    · exact ⟨(i+1,j,0),(i+1,j-1,1),(i+1,j-1,0),by simp [nbrs]; omega⟩
    · exact ⟨(i-1,j+1,0),(i-1,j+1,1),(i,j+1,0),by simp [nbrs]⟩
    · exact (ne rfl).elim
    · exact ⟨(i-1,j,0),(i-1,j-1,1),(i,j-1,0),by simp [nbrs]; omega⟩
    · exact ⟨(i+1,j-1,0),(i+1,j-1,1),(i+1,j,0),by simp [nbrs]⟩
    · exact ⟨(i,j-1,0),(i-1,j-1,1),(i-1,j,0),by simp [nbrs]; omega⟩
    · exact (ne rfl).elim
  · simp [nbrs] at e g
    rcases e with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨(i,j-1,1),(i+1,j-1,0),(i+1,j-1,1),by simp [nbrs]; omega⟩
    · exact ⟨(i-1,j,1),(i-1,j+1,0),(i-1,j+1,1),by simp [nbrs]; omega⟩
    · exact ⟨(i+1,j-1,1),(i+1,j-1,0),(i,j-1,1),by simp [nbrs]; omega⟩
    · exact (ne rfl).elim
    · exact ⟨(i+1,j,1),(i+1,j+1,0),(i,j+1,1),by simp [nbrs]⟩
    · exact ⟨(i-1,j+1,1),(i-1,j+1,0),(i-1,j,1),by simp [nbrs]; omega⟩
    · exact ⟨(i,j+1,1),(i+1,j+1,0),(i+1,j,1),by simp [nbrs]⟩
    · exact (ne rfl).elim

/-- The hexagon can be chosen through an already burning edge.
The last vertex then lies in the closed neighborhood of the old fire. -/
theorem timed70 (s : Strategy) (pos : 0 < t)
    (cap : (rim (burn s t)).card ≤ t+2) : ByDate (t+4) := by
  by_contra no
  have p := possible s t
  have full : ball (burn s t) t = burn s t := inside_game s le_rfl
  have lo := timed_lower70 p full (fun h => no (later h (by omega)))
  obtain ⟨x,g,r⟩ : ∃ x ∈ rim (burn s t), x ∉ due (burn s t) t := by
    by_contra! all
    have h : rim (burn s t) ⊆ due (burn s t) t := fun v e => all v e
    have := (card_le_card h).trans (p.2 t le_rfl)
    omega
  obtain ⟨out,z,u,e⟩ := mem_rim.mp g
  obtain ⟨y,hy,edge⟩ : ∃ y ∈ burn s t, y ∈ nbrs z := by
    have h : z ∈ ball (burn s t) t := by rwa [full]
    cases t with
    | zero => omega
    | succ t =>
      rw [ball] at h
      rcases mem_union.mp h with old|new
      · exact (r (by rw [due]; exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,old,e⟩,out⟩)).elim
      obtain ⟨y,b,a⟩ := mem_biUnion.mp (mem_inter.mp new).1
      exact ⟨y,inner p.1 _ b,reverse_nbr a⟩
  obtain ⟨a,b,c,i,j,k,w,q,f,v⟩ := face70 e edge (fun eq => out (eq.symm ▸ hy))
  obtain ⟨ga,fa,_⟩ := timed_step70 ⟨p,cap,g,r⟩ full u e i q (fun h => no (later h (by omega)))
  obtain ⟨gb,fb,_⟩ := timed_step70 ga fa (mem_insert_self _ _) i j f (fun h => no (later h (by omega)))
  have exit := (timed_step70 gb fb (mem_insert_self _ _) j k v no).2.2
  exact exit (mem_union_right _ (mem_biUnion.mpr ⟨y,mem_insert_of_mem (mem_insert_of_mem hy),w⟩))

#print axioms face70
#print axioms timed70
end Bio.hexagonal_grid_firefighter_one_per_turn.Deadlines.Barrier
```

## Shorter70.lean

```lean
import Face70
import Volume70

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Screening
open Finset Deadlines Front
variable {s : Strategy} {m K r t T : ℕ}

/-- An extra unit on every date with four turns of the exclusion still to run. -/
theorem local70 (no : ¬ByDate T) (early : t+1 ≤ T) (pos : 0 < t)
    (le : t+1 ≤ m) (s : Strategy) :
    (burn s t).card + (t+2) + (if t+4 ≤ T then 1 else 0) ≤
    (burn s (t+1)).card + (due (burn s m) (t+1)).card := by
  split
  next enough =>
    have size : t+3 ≤ (rim (burn s t)).card := by
      exact lt_of_not_ge (fun h => no (later (Barrier.timed70 s pos h) enough))
    have cover : rim (burn s t) ⊆ (burn s (t+1) \ burn s t) ∪ due (burn s m) (t+1) := by
      intro y hy
      obtain ⟨out,x,hx,path⟩ := mem_rim.mp hy
      rcases spread hx path with fire|guard
      · exact mem_union_left _ (mem_sdiff.mpr ⟨fire,out⟩)
      apply mem_union_right
      rw [due,inside_game s (show t ≤ m by omega)]
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,path⟩,fun bad =>
        disjoint_left.mp (burn_free s m) bad (walls_mono s le guard)⟩
    have h := (card_le_card cover).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (burn_mono s (show t ≤ t+1 by omega))] at h
    have mono := card_le_card (burn_mono s (show t ≤ t+1 by omega))
    omega
  next =>
    exact wave (fun h => no (later h early)) le s

theorem cost70 (no : ¬ByDate (K+r)) (le : K+r ≤ m) (pos : 0 < K)
    (budget : (rim (burn s m)).card ≤ K) :
    2*(burn s K).card + r*(r+3) + 2*(r-3) +
      2*(∑ j ∈ range r, (K - (due (burn s m) (K+j+1)).card)) ≤
      2*(burn s (K+r)).card := by
  suffices every : ∀ i ≤ r,
      2*(burn s K).card + i*(i+3) + 2*min i (r-3) +
        2*(∑ j ∈ range i, (K - (due (burn s m) (K+j+1)).card)) ≤
        2*(burn s (K+i)).card by
    simpa only [min_eq_right (Nat.sub_le r 3)] using every r le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    have before := ih (by omega)
    have now := local70 no (t:=K+i) (by omega) (by omega) (m:=m) (by omega) s
    have fit : (due (burn s m) (K+i+1)).card ≤ K := by
      refine le_trans (card_le_card ?_) budget
      intro x hx
      rw [due] at hx
      obtain ⟨near,out⟩ := mem_sdiff.mp hx
      obtain ⟨z,hz,e⟩ := mem_biUnion.mp near
      exact mem_rim.mpr ⟨out,z,inner (origin_burn s m) _ hz,e⟩
    rw [sum_range_succ,← Nat.add_assoc K i]
    have grow : (i+1)*(i+1+3) = i*(i+3)+2*(i+2) := by ring
    rw [grow]
    split at now <;> omega

theorem shorter70 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (area : K^2 < 6*(burn s K).card + 3*r*(r+3) + 6*(r-3) +
      6*(∑ j ∈ range r, (K - (due (burn s m) (K+j+1)).card))) :
    ByDate (K+r) := by
  by_contra no
  have pos := (Align.guards849 stop).trans budget
  have le : K+r ≤ m := le_of_not_gt (fun h => no ⟨s,m,h.le,stop⟩)
  have low := cost70 no le (by omega) budget
  have high := Geom.area budget
  unfold Geom.cap at high
  have sub := card_le_card (burn_mono s le)
  rw [mul_assoc 3 r (r+3)] at area
  omega

theorem screen849 (stop : Contained (play s m))
    (budget : (rim (burn s m)).card ≤ 849) : ByDate 1175 := by
  have count := Align.sites66201 s
  have mono := card_le_card (burn_mono s (show 848 ≤ 849 by decide))
  refine shorter70 (r:=326) stop budget (lt_of_lt_of_le ?_ (Nat.le_add_right _ _))
  norm_num
  omega

#print axioms local70
#print axioms cost70
#print axioms shorter70
#print axioms screen849
end Bio.hexagonal_grid_firefighter_one_per_turn.Screening
```
