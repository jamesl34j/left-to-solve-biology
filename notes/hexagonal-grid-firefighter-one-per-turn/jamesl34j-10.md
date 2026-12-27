# At most six infinite branches in the honeycomb firefighter game

Partial Lean result by jamesl34j with Codex GPT-6 for [one firefighter per turn](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The actual containment question remains open.

Consider the graph induced by all vertices that ever burn. **Deleting any finite vertex set leaves at most six infinite connected components.** In a fixed-width strip there are at most two. More generally, three infinite branches already force quadratic growth. These statements apply to every strategy. There is no assumption that the conjecture is true.

## Precise scope

Use the game of [gabriellignelli #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). The neighbors of $(i,j,0)$ are $(i,j,1),(i-1,j,1),(i,j-1,1)$, and edges are undirected. At date zero only $(0,0,0)$ is burning. At each turn protect at most one site then spread to every unguarded neighbor. A request on a burning or protected site has no effect.

Write $A_t$ for the fire after $t$ turns and $a_t$ for its size. Names in this note are in Bio.hexagonal_grid_firefighter_one_per_turn.Geom. The proof uses three row families, indexed by $i,j,i+j+b$ for color $b$.

* **six_ends** rules out seven disjoint unbounded regions outside any finite deletion. A region is closed under burnt neighbors outside the deletion and has vertices with arbitrarily late arrival times. Each infinite connected component of the remaining graph satisfies those conditions since every date is finite. The formulation allows unions of components.
* **strip_ends** rules out three such regions whenever the number of occupied values in any one coordinate is uniformly bounded.
* **three_large** and **Separated.core** imply that three such regions force $\liminf a_t/t^2\ge1/6$. The formal inequality, for every integer $q\ge1$ and a fixed cutoff $k$, is $q^2(t-u)_+^2\le6(q+1)^2 a_t$ with $u=k+2((q+1)L_k)^2+1$. First let $t$ grow with $q$ fixed, then increase $q$.
* **multiple_growth** improves this for four, five or six regions. For $r+3$ regions the bound is $r(t-k)_+^2\le3a_t+2(r+3)L_k(t-k)_+$. The corresponding lower limits for $a_t/t^2$ are $1/3,2/3,1$. Limit statements here are elementary consequences on paper of the finite Lean estimates. No optimality claim is made.

## Why a finite observation can already exclude seven branches

Let $L_t$ count the edges from $A_t$ to its complement. This is also the number of occupied intervals in the three families of zigzag rows, counted with multiplicities. Let $w_t$ be the sum of the three numbers of occupied coordinate values.

Fix a cutoff $k<t$. After deleting $A_k$ from $A_t$, an arm is a union of components containing a vertex first reached at $t$. Arms need to be disjoint. By tracing predecessors one step back, any such family persists at every intermediate date strictly after $k$. A permanent family outside any finite deletion gives such a family at all dates after a suitable cutoff. Indeed, take $k$ late enough to include every eventually burnt vertex of the deletion, then discard the core from each region. Arbitrarily late arrivals allow the predecessor argument at every subsequent date.

**Charging a branch.** Add the core to one arm. A latest vertex still has distance $t$ from the source inside the resulting set, since a causal path to it need never leave the arm after the core. By the segment argument of retiredrats, this requires at least $t+3$ distinct row labels. A label is a row direction and the exterior site just before an occupied segment in that row. A label pointing into the core is charged to the core's $L_k$ labels. One pointing into the arm is a label for the full fire and cannot be charged by another arm. Thus $r$ arms require $r(t+3)\le L_t+rL_k$.

**Charging two dates.** The number of edges to guarded sites contributes at most three per guard at each date. Put $F=A_{t+1}\setminus A_t$. Every unguarded outgoing edge at date $t$ using the new guard set goes to $F$. An edge from $A_{t+1}$ to its exterior avoiding those guards must leave from $F$. At each new vertex the incoming and outgoing edges together use at most three. Consequently

$$
L_t+L_{t+1}\le 6(t+1)+3(a_{t+1}-a_t).
$$

Summing gives multiple_growth. For three branches the single-date inequality $L_t+w_t\le3\lvert\partial A_t\rvert$ gives $3(a_{t+1}-a_t)+3L_k\ge w_t+6$. Use $6a_t\le w_t^2$ to get the quadratic estimate by induction. Also $a_t\le(2t+1)W$ when the fire uses at most $W$ rows in one family. This gives the explicit obstruction $t\le 2u+48W$ for three arms, with $q=1$ in the definition of $u$ above.

## Seven arms would force too much area

Set $v=t+1$. The ambient bound $6a_t\le9v^2$ follows from the speed limit on each signed coordinate. Suppose seven arms exist at $t$. Give all remaining noncore components to the first arm. For each arm let $p_i$ count its distinct labels on the full fire plus $L_k$. Each $p_i\ge v$ and $\sum p_i\le L_t+7L_k$. The area of that arm together with the core is at most $p_i^2/6$. The proof extends the connected-set area bound using internal reachability alone.

If $\sum p_i\le8v$ then $v\le p_i\le2v$ for each $i$, so $p_i^2+2v^2\le3vp_i$. Above that sum the ambient bound already suffices. In both cases

$$
6a_t+14v^2\le3v(L_t+7L_k).
$$

Let $B=k+2+L_k$. The following alternation uses the two-date bound for the area rows, and the preceding display for the surface rows. All constants include the initial dates.

| Quantity | Certified lower bound |
| --- | --- |
| $9L_t$ | $63v-63B$ |
| $54a_t$ | $72v^2-333Bv$ |
| $9L_t$ | $66v-174B$ |
| $54a_t$ | $78v^2-777Bv$ |
| $9L_t$ | $68v-322B$ |
| $54a_t$ | $82v^2-1369Bv$ |

The last row contradicts $54a_t\le81v^2$ once $t+1>1369B$. See Fan.six_bound. This only assumes separation of the seven growing arms through date $t$. They could merge later.

## Supplement on the last date of a possible win

The last three files also sharpen the search horizon of [Desk 21768](https://github.com/jamesl34j/left-to-solve-biology/blob/4faa77a15227f71b03d5ee05c51f067a25124b19/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-8.md). Let $K$ bound the final exterior boundary of an eventual winner. If date $t$ is still live and $t+d=3K$, then for every $u\le t$ the theorem checkpoint gives

$$
24K+6a_u\le d^2+3d+6u.
$$

The extra area charge comes from guards touching two or more burnt neighbors. Every such guard shares each of its coordinates with some burnt vertex. Adding them to the fire for the purpose of counting area increases none of the three coordinate ranges. A late path also needs $t+3$ labels in the final fire, and each boundary site accounts for at most one label plus two extra if it has multiple contacts. Combine these facts with the geometric horizon and the intervening growth.

In particular all such winners are already contained by $3K-427$ with the same final burnt set. More generally choose $d$ with $542\le3K-d$ and $d^2+3d<24K+171288+6F_{18}$. Here $F_{18}$ is unused cumulative deadline capacity through turn 18. If $K\ge547$ is the first possible budget, one may instead take $d^2+3d<30K+168006$ with $K-5\le3K-d$. The last improvement uses [Desk 21773](https://github.com/jamesl34j/left-to-solve-biology/blob/fe51329312c9eb3ff2f485c61c8252c35b1a15da/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-9.md) to force two new sites per turn through $K-5$. See horizon_inside, horizon427 and first_budget.

## Reproduction

Credit to @retiredrats for the line, area and path-label lemmas in [#1367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1367), which build on B. Grußien's chain counting. Earlier game and direction arguments include [#81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81), [#346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346), [#1281](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1281) and [#1373](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1373).

Use Lean and Mathlib 4.33.1. Start with [SplitProof.lean](https://github.com/jamesl34j/left-to-solve-biology/blob/e856f6a018489e6b5777426bc5d9f725b8754cc7/research/hexagonal-grid-firefighter-one-per-turn/round2/SplitProof.lean) and the GrowthProof block from [the growth note](https://github.com/jamesl34j/left-to-solve-biology/blob/0236516837293b176572cef9cfd8f6a09579eb67/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-3.md). From the pinned [retiredrats #1367 note](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/9b41cefb009f79c52fa37803c4f3fb5c29852785/notes/hexagonal-grid-firefighter-one-per-turn/retiredrats-1.md), extract these modules in order.

    Rows Edges Calendar Ledger Ordering Spacing Surplus Window Transfer Area
    Brick Schedules Legalize Equivalence Deadlines Lines Perimeter Chains
    Capacity Receipts Trails

Save each new Lean block below under its heading. Compile in order with the dependencies and this directory on LEAN_PATH, checking the exit status after each file X.

    lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o X.olean X.lean

Axiom reports should use only propext, Classical.choice and Quot.sound.

The first ten files through Ends45 suffice for every branch result. They need none of the Part or Rise tables. For the optional last three files add the dependencies through Scope40 of Desk 21768 and through Sparks40 of Desk 21773. This supplement does use the earlier kernel tables.

## Arms44.lean

```lean
import Trails
/-! Three branches separated after a fixed cutoff force a quadratic
    amount of fire. The separation need hold only through the tested date. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {A B C E : Finset V} {s : Strategy} {k t j : ℕ}

/-- A union of components after deleting the date-k fire, containing a
    vertex first reached at date t. No assumption about the future. -/
def Arm (s : Strategy) (k t : ℕ) (B : Finset V) : Prop :=
  B ⊆ burn s t \ burn s k ∧
  (∀ x ∈ B, ∀ y ∈ nbrs x, y ∈ burn s t → y ∈ B ∨ y ∈ burn s k) ∧
  ∃ x ∈ B, x ∉ burn s (t-1)

def Triple (s : Strategy) (k t : ℕ) : Prop :=
  ∃ A B C, Arm s k t A ∧ Arm s k t B ∧ Arm s k t C ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

theorem smaller_ball (sub : A ⊆ B) (t : ℕ) : ball A t ⊆ ball B t := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    rw [ball,ball]
    refine union_subset_union ih (inter_subset_inter ?_ sub)
    intro x h
    obtain ⟨y,m,v⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨y,ih m,v⟩

theorem Arm.time (h : Arm s k t B) : k < t := by
  obtain ⟨x,m,_⟩ := h.2.2
  obtain ⟨a,b⟩ := mem_sdiff.mp (h.1 m)
  exact lt_of_not_ge (fun l => b (burn_mono s l a))

theorem Arm.prev (h : Arm s k (t+1) B) (lt : k < t) : Arm s k t (B ∩ burn s t) := by
  have le : burn s t ⊆ burn s (t+1) := burn_mono s (Nat.le_succ _)
  refine ⟨fun _ a => mem_sdiff.mpr ⟨(mem_inter.mp a).2,
    (mem_sdiff.mp (h.1 (mem_inter.mp a).1)).2⟩,?_,?_⟩
  · intro x hx y e u
    exact (h.2.1 x (mem_inter.mp hx).1 y e (le u)).imp_left fun a => mem_inter.mpr ⟨a,u⟩
  obtain ⟨x,m,late⟩ := h.2.2
  have now := (mem_sdiff.mp (h.1 m)).1
  rw [burn_step] at now
  rw [Nat.add_sub_cancel] at late
  obtain ⟨adj,free⟩ := mem_sdiff.mp ((mem_union.mp now).resolve_left late)
  obtain ⟨y,yh,e⟩ := mem_biUnion.mp adj
  have last : y ∉ burn s (t-1) := by
    intro p
    rcases spread p e with u|u
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at u
      exact late u
    exact free (walls_mono s (by omega : t-1+1 ≤ t+1) u)
  have b := (h.2.1 _ m _ (reverse_nbr e) (le yh)).resolve_right
    (fun l => last (burn_mono s (by omega : k ≤ t-1) l))
  exact ⟨y,mem_inter.mpr ⟨b,yh⟩,last⟩

theorem Triple.prev (h : Triple s k (t+1)) (lt : k < t) : Triple s k t := by
  obtain ⟨A,B,C,a,b,c,x,y,z⟩ := h
  exact ⟨_,_,_,a.prev lt,b.prev lt,c.prev lt,
    Disjoint.mono inter_subset_left inter_subset_left x,
    Disjoint.mono inter_subset_left inter_subset_left y,
    Disjoint.mono inter_subset_left inter_subset_left z⟩

theorem Arm.restricted (h : Arm s k t B) (jt : j ≤ t) :
    burn s j ∩ (burn s k ∪ B) ⊆ ball (burn s k ∪ B) j := by
  induction j with
  | zero => exact inter_subset_left
  | succ j ih =>
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    by_cases early : j+1 ≤ k
    · apply smaller_ball (show burn s k ⊆ burn s k ∪ B from subset_union_left) (j+1)
      rwa [inside_game s early]
    have prev := ih (by omega)
    rw [ball]
    rcases mem_union.mp b with l|l
    · exact mem_union_left _ (prev (mem_inter.mpr
        ⟨burn_mono s (by omega : k ≤ j) l,b⟩))
    rw [burn_step] at a
    rcases mem_union.mp a with v|v
    · exact mem_union_left _ (prev (mem_inter.mpr ⟨v,b⟩))
    obtain ⟨y,m,e⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
    have good := h.2.1 x l y (reverse_nbr e) (burn_mono s (by omega : j ≤ t) m)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨y,
      prev (mem_inter.mpr ⟨m,mem_union.mpr good.symm⟩),e⟩,b⟩)

def part (A B : Finset V) := (labels A).filter fun p => ahead p.1 p.2 ∈ B

theorem Arm.charge (h : Arm s k t B) :
    t+3 ≤ (labels (burn s k)).card + (part (burn s t) B).card := by
  let C := burn s k ∪ B
  have sub : C ⊆ burn s t :=
    union_subset (burn_mono s h.time.le) (h.1.trans sdiff_subset)
  obtain ⟨x,m,l⟩ := h.2.2
  have hit : x ∈ ball C t := h.restricted le_rfl (mem_inter.mpr
    ⟨(mem_sdiff.mp (h.1 m)).1,mem_union_right _ m⟩)
  have early (i : ℕ) (lt : i < t) : x ∉ ball C i := by
    intro e
    have u := smaller_ball sub i e
    rw [inside_game s lt.le] at u
    exact l (burn_mono s (by omega : i ≤ t-1) u)
  obtain ⟨U,p,big,_⟩ := segments (mem_union_left B (origin_burn s k)) hit early
  have map : labels C ⊆ labels (burn s k) ∪ part (burn s t) B := by
    rintro ⟨d,y⟩ e
    obtain ⟨a,f⟩ := mem_filter.mp e
    obtain ⟨d',b⟩ := mem_product.mp a
    have out := (mem_rim.mp b).1
    have g : y ∈ nbrs (ahead d y) := reverse_nbr (oriented_ends d y).2.2.2.2.1
    rcases mem_union.mp f with old|new
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨d',
        mem_rim.mpr ⟨fun z => out (mem_union_left _ z),_,old,g⟩⟩,old⟩)
    have outside : y ∉ burn s t := fun z =>
      out (mem_union.mpr (h.2.1 _ new _ g z).symm)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨d',mem_rim.mpr ⟨outside,_,sub f,g⟩⟩,sub f⟩,new⟩)
  exact big.trans ((card_le_card (p.trans map)).trans (card_union_le _ _))

theorem disjoint_part (h : Disjoint B C) : Disjoint (part A B) (part A C) :=
  disjoint_left.mpr fun _ m n => disjoint_left.mp h (mem_filter.mp m).2 (mem_filter.mp n).2

theorem Triple.labels_bound (h : Triple s k t) :
    3*(t+3) ≤ 3*(labels (burn s k)).card + (labels (burn s t)).card := by
  obtain ⟨A,B,C,a,b,c,x,y,z⟩ := h
  have all : part (burn s t) A ∪ part (burn s t) B ∪ part (burn s t) C ⊆ labels (burn s t) :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have count := card_le_card all
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_part y,disjoint_part z⟩),
      card_union_of_disjoint (disjoint_part x)] at count
  have := a.charge
  have := b.charge
  have := c.charge
  omega

#print axioms Arm.charge
#print axioms Triple.prev
#print axioms Triple.labels_bound
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Contacts45.lean

```lean
import Arms44
/-! Count edges twice, once at each of two consecutive dates. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset
variable {A B C P F : Finset V} {s : Strategy} {t : ℕ}

def crossCount (A B : Finset V) : ℕ := ∑ x ∈ A, (nbrs x ∩ B).card

theorem cross_swap (A B : Finset V) : crossCount A B = crossCount B A := by
  have count (T : Finset V) (x : V) :
      (nbrs x ∩ T).card = ∑ y ∈ T, if y ∈ nbrs x then 1 else 0 := by
    rw [←sum_filter,show T.filter (fun y => y ∈ nbrs x) = nbrs x ∩ T by ext; simp [and_comm]]
    simp
  simp_rw [crossCount,count]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ =>
    if_congr ⟨reverse_nbr,reverse_nbr⟩ rfl rfl))

theorem cross_bound (A B : Finset V) : crossCount A B ≤ 3*A.card := by
  have h := sum_le_sum (s:=A) (fun x _ => (card_le_card
    (show nbrs x ∩ B ⊆ nbrs x from inter_subset_left)).trans (three x).le)
  simpa [crossCount,Nat.mul_comm] using h

theorem contacts (A : Finset V) (x : V) :
    (nbrs x ∩ A).card = unitCost A 0 x + unitCost A 1 x + unitCost A 2 x := by
  rw [show nbrs x ∩ A = (nbrs x).filter (fun y => y ∈ A) by ext; simp]
  rw [card_eq_sum_ones,sum_filter]
  rcases x with ⟨i,j,e⟩
  have n : i ≠ i-1 := by omega
  have m : j ≠ j-1 := by omega
  have T (x y z : V) (h : x ∉ ({y,z} : Finset V)) (ne : y ≠ z) :
      (∑ v ∈ ({x,y,z} : Finset V), if v ∈ A then 1 else 0) =
        (if x ∈ A then 1 else 0)+((if y ∈ A then 1 else 0)+(if z ∈ A then 1 else 0)) := by
    rw [sum_insert h,sum_insert (by simpa using ne),sum_singleton]
  fin_cases e
  · rw [nbrs,if_pos (by rfl),T _ _ _ (by simp [n,m]) (by simp [Ne.symm n])]
    simp [unitCost,ahead,lower,higher,add_comm,add_left_comm]
  rw [nbrs,if_neg (by simp),T _ _ _ (by simp) (by simp)]
  simp [unitCost,ahead,lower,higher,add_comm,add_assoc]

theorem label_edges (A : Finset V) : (labels A).card = crossCount (rim A) A := by
  simp_rw [cost_all,crossCount,contacts]

theorem cross_union (dis : Disjoint B C) (A : Finset V) :
    crossCount (B ∪ C) A = crossCount B A + crossCount C A := sum_union dis

theorem cross_mono (h : B ⊆ C) (A : Finset V) : crossCount B A ≤ crossCount C A :=
  sum_le_sum_of_subset h

theorem charge_first (A B P : Finset V) (reach : rim A ⊆ B ∪ P) :
    (labels A).card ≤ 3*P.card + crossCount (B \ A) A := by
  rw [label_edges]
  have inc : rim A ⊆ P ∪ (B \ A) := by
    intro x h
    rcases mem_union.mp (reach h) with b|b
    · exact mem_union_right _ (mem_sdiff.mpr ⟨b,(mem_rim.mp h).1⟩)
    exact mem_union_left _ b
  have e : crossCount (P ∪ (B \ A)) A ≤ crossCount P A + crossCount (B \ A) A := by
    unfold crossCount
    rw [←sum_union_inter]
    exact Nat.le_add_right _ _
  exact (cross_mono inc A).trans (e.trans (Nat.add_le_add_right (cross_bound _ _) _))

theorem charge_next (sub : A ⊆ B) (reach : rim A ⊆ B ∪ P) :
    (labels B).card ≤ 3*P.card + crossCount (B \ A) (rim B) := by
  rw [label_edges,cross_swap]
  have e : crossCount B (rim B) = crossCount A (rim B) + crossCount (B \ A) (rim B) := by
    rw [←cross_union (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a),
      union_sdiff_of_subset sub]
  rw [e]
  refine Nat.add_le_add_right ?_ _
  have h : crossCount A (rim B) ≤ crossCount A P := by
    refine sum_le_sum fun x m => card_le_card ?_
    intro y v
    obtain ⟨q,k⟩ := mem_inter.mp v
    have o := (mem_rim.mp k).1
    have a : y ∈ rim A := mem_rim.mpr ⟨fun p => o (sub p),x,m,q⟩
    exact mem_inter.mpr ⟨q,(mem_union.mp (reach a)).resolve_left o⟩
  exact h.trans ((cross_swap _ _).le.trans (cross_bound _ _))

theorem charge_pair (sub : A ⊆ B) (reach : rim A ⊆ B ∪ P) :
    (labels A).card + (labels B).card + 3*A.card ≤ 6*P.card + 3*B.card := by
  have h := charge_first A B P reach
  have g := charge_next sub reach
  have f : crossCount (B \ A) A + crossCount (B \ A) (rim B) ≤ 3*(B \ A).card := by
    rw [cross_swap _ A,cross_swap _ (rim B)]
    have d : Disjoint A (rim B) := disjoint_left.mpr fun _ a b => (mem_rim.mp b).1 (sub a)
    rw [←cross_union d,cross_swap]
    exact cross_bound _ _
  have := card_sdiff_add_card_eq_card sub
  omega

theorem two_labels (s : Strategy) (t : ℕ) :
    (labels (burn s t)).card + (labels (burn s (t+1))).card + 3*(burn s t).card ≤
      6*(t+1) + 3*(burn s (t+1)).card := by
  have reach : rim (burn s t) ⊆ burn s (t+1) ∪ walls s (t+1) := by
    intro x m
    obtain ⟨_,y,n,e⟩ := mem_rim.mp m
    exact mem_union.mpr (spread n e)
  have k := charge_pair (burn_mono s (show t ≤ t+1 by omega)) reach
  have := walls_card s (t+1)
  omega

#print axioms label_edges
#print axioms charge_pair
#print axioms two_labels
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Fans45.lean

```lean
import Contacts45
open scoped BigOperators
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Front
variable {s : Strategy} {k t r : ℕ}

def Fan (s : Strategy) (k t r : ℕ) : Prop :=
  ∃ B : Fin r → Finset V, (∀ i, Arm s k t (B i)) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j)

theorem Fan.prev (h : Fan s k (t+1) r) (lt : k < t) : Fan s k t r := by
  obtain ⟨B,a,b⟩ := h
  exact ⟨fun i => B i ∩ burn s t,fun i => (a i).prev lt,
    fun i j ne => Disjoint.mono inter_subset_left inter_subset_left (b i j ne)⟩

theorem Fan.count (h : Fan s k t r) :
    r*(t+3) ≤ r*(labels (burn s k)).card + (labels (burn s t)).card := by
  obtain ⟨B,a,b⟩ := h
  let L := fun i => part (burn s t) (B i)
  have sub : univ.biUnion L ⊆ labels (burn s t) := by
    intro x h
    obtain ⟨i,_,v⟩ := mem_biUnion.mp h
    exact (mem_filter.mp v).1
  have size := card_le_card sub
  rw [card_biUnion (fun i _ j _ e => disjoint_part (b i j e))] at size
  have hsum : (∑ _i : Fin r, (t+3)) ≤
      ∑ i : Fin r, ((labels (burn s k)).card + (L i).card) := by
    exact sum_le_sum fun i _ => (a i).charge
  rw [sum_const_nat (m:=t+3) (fun _ _ => rfl),sum_add_distrib,
    sum_const_nat (m:=(labels (burn s k)).card) (fun _ _ => rfl),card_univ,Fintype.card_fin] at hsum
  exact hsum.trans (Nat.add_le_add_left size _)

theorem axis_length (s : Strategy) (t : ℕ) (d : Axis) :
    width (burn s t) d ≤ t+1 := by
  obtain ⟨x,h,lo⟩ := exists_min_image (burn s t) (coord d) ⟨origin,origin_burn s t⟩
  have sub : (burn s t).image (coord d) ⊆ Icc (coord d x) (coord d x + (t:ℤ)) := by
    intro a e
    obtain ⟨y,f,rfl⟩ := mem_image.mp e
    refine mem_Icc.mpr ⟨lo y f,?_⟩
    have low (i : D) : height i x ≤ (t:ℤ) := (peak_lb _ h).trans (height_rate _ _ _)
    have up (i : D) : height i y ≤ (t:ℤ) := (peak_lb _ f).trans (height_rate _ _ _)
    fin_cases d
    · have a := low 0
      have b := up 3
      simp [height,value,coord,sgn,X,bit] at a b ⊢
      omega
    · have a := low 1
      have b := up 4
      simp [height,value,coord,sgn,Y,bit] at a b ⊢
      omega
    have a := low 5
    have b := up 2
    simp [height,value,coord,sgn,X,Y,Z,bit] at a b ⊢
    omega
  exact (card_le_card sub).trans (by rw [Int.card_Icc];omega)

theorem open_area (s : Strategy) (t : ℕ) : 6*(burn s t).card ≤ 9*(t+1)^2 := by
  have h : widths (burn s t) ≤ 3*(t+1) := by
    have a := axis_length s t 0
    have b := axis_length s t 1
    have c := axis_length s t 2
    unfold widths
    omega
  have y := (squared s t).trans (Nat.pow_le_pow_left h 2)
  rwa [mul_pow] at y

theorem Fan.eight (h : Fan s k t 8) :
    5*(t-k)^2 ≤ 3*(burn s t).card + 16*(labels (burn s k)).card*(t-k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases lt_or_ge k t with lt|ge
    · have p := h.prev lt
      have a := p.count
      have b := h.count
      have c := two_labels s t
      have z := ih p
      have f : t = (t-k)+k := (Nat.sub_add_cancel lt.le).symm
      rw [show t+1-k = (t-k)+1 by omega]
      nlinarith only [a,b,c,z,f,Nat.zero_le k]
    by_cases eq : k = t
    · subst k
      have old : 0 < (labels (burn s t)).card := by
        obtain ⟨_,sub,more,_⟩ := segments (origin_burn s t)
          (show origin ∈ Deadlines.ball (burn s t) 0 from mem_singleton_self _)
          (fun _ b => (Nat.not_lt_zero _ b).elim)
        exact lt_of_lt_of_le (by omega) (card_le_card sub)
      rw [show t+1-t = 1 by omega]
      omega
    rw [Nat.sub_eq_zero_of_le (show t+1 ≤ k by omega)]
    simp

theorem Fan.seven_bound (h : Fan s k t 8) :
    t ≤ 20*k + 32*(labels (burn s k)).card + 19 := by
  by_contra! bad
  have lt : k < t := by omega
  have large := h.eight
  have upper := open_area s t
  have mult := Nat.mul_le_mul_right t bad.le
  have eq : t = (t-k)+k := (Nat.sub_add_cancel lt.le).symm
  generalize t-k = u at large eq
  subst t
  nlinarith only [large,upper,mult,bad,Nat.zero_le k,Nat.zero_le ((labels (burn s k)).card*k)]

#print axioms Fan.count
#print axioms Fan.eight
#print axioms Fan.seven_bound
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## BranchArea45.lean

```lean
import Fans45
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {s : Strategy} {k t : ℕ} {A B : Finset V} {v : V}

theorem span_ball (o : origin ∈ A) (d : Axis) (h : v ∈ ball A t) (z : ℤ)
    (between : coord d v ≤ z ∧ z ≤ 0 ∨ 0 ≤ z ∧ z ≤ coord d v) :
    z ∈ A.image (coord d) := by
  induction t generalizing v with
  | zero =>
    have e : v = origin := mem_singleton.mp h
    rw [e,zero] at between
    exact mem_image.mpr ⟨origin,o,by rw [zero];omega⟩
  | succ t ih =>
    by_cases eq : coord d v = z
    · exact mem_image.mpr ⟨v,inner o _ h,eq⟩
    rw [ball] at h
    rcases mem_union.mp h with j|j
    · exact ih j between
    obtain ⟨x,m,n⟩ := mem_biUnion.mp (mem_inter.mp j).1
    have := little d n
    exact ih m (by omega)

theorem tight_ball (o : origin ∈ A) (fill : A ⊆ ball A t) (d : Axis) :
    ∃ a, Strip A d a (width A d) := by
  obtain ⟨x,m,lo⟩ := exists_min_image A (coord d) ⟨origin,o⟩
  obtain ⟨y,n,hi⟩ := exists_max_image A (coord d) ⟨origin,o⟩
  have sub : Icc (coord d x) (coord d y) ⊆ A.image (coord d) := by
    intro z h
    obtain ⟨a,b⟩ := mem_Icc.mp h
    rcases le_total z 0 with e|e
    · exact span_ball o d (fill m) z (.inl ⟨a,e⟩)
    exact span_ball o d (fill n) z (.inr ⟨e,b⟩)
  have p := card_le_card sub
  rw [Int.card_Icc] at p
  refine ⟨coord d x,fun v hv => ⟨lo v hv,?_⟩⟩
  have := hi v hv
  unfold width
  omega

theorem ball_surface (o : origin ∈ A) (fill : A ⊆ ball A t) :
    6*A.card ≤ (labels A).card^2 := by
  obtain ⟨_,a⟩ := tight_ball o fill 0
  obtain ⟨_,b⟩ := tight_ball o fill 1
  obtain ⟨_,c⟩ := tight_ball o fill 2
  have nonneg (x y z : ℤ) : 0 ≤ penalty x y z := by
    unfold penalty
    nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have sq : 6*A.card ≤ (width A 0 + width A 1 + width A 2)^2 := by
    exact_mod_cast (le_add_of_nonneg_right (nonneg _ _ _)).trans (shape a b c)
  have edges : (rim A).card ≤ (labels A).card := by
    rw [label_edges,crossCount,card_eq_sum_ones]
    refine sum_le_sum fun x m => ?_
    obtain ⟨_,y,h,k⟩ := mem_rim.mp m
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨reverse_nbr k,h⟩⟩
  exact sq.trans (Nat.pow_le_pow_left ((perimeter A).trans edges) _)

theorem Arm.bill (h : Arm s k t B) :
    6*(burn s k ∪ B).card ≤ ((labels (burn s k)).card + (part (burn s t) B).card)^2 := by
  let C := burn s k ∪ B
  have sub : C ⊆ burn s t :=
    union_subset (burn_mono s h.time.le) (h.1.trans sdiff_subset)
  have fill : C ⊆ ball C t :=
    fun _ m => h.restricted le_rfl (mem_inter.mpr ⟨sub m,m⟩)
  have map : labels C ⊆ labels (burn s k) ∪ part (burn s t) B := by
    rintro ⟨d,y⟩ e
    obtain ⟨a,f⟩ := mem_filter.mp e
    obtain ⟨d',b⟩ := mem_product.mp a
    have out := (mem_rim.mp b).1
    have g : y ∈ nbrs (ahead d y) := reverse_nbr (oriented_ends d y).2.2.2.2.1
    rcases mem_union.mp f with old|new
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨d',
        mem_rim.mpr ⟨fun z => out (mem_union_left _ z),_,old,g⟩⟩,old⟩)
    have outside : y ∉ burn s t := fun z =>
      out (mem_union.mpr (h.2.1 _ new _ g z).symm)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨d',mem_rim.mpr ⟨outside,_,sub f,g⟩⟩,sub f⟩,new⟩)
  have bound := ball_surface (mem_union_left B (origin_burn s k)) fill
  exact bound.trans (Nat.pow_le_pow_left
    ((card_le_card map).trans (card_union_le _ _)) _)

#print axioms ball_surface
#print axioms Arm.bill
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Partition45.lean

```lean
import BranchArea45
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset
variable {s : Strategy} {k t : ℕ}

/-- Give every unassigned vertex outside the core to branch zero.
    It cannot touch an assigned branch, by the isolation hypothesis. -/
theorem Fan.partition (h : Fan s k t 7) :
    ∃ C : Fin 7 → Finset V, (∀ i, Arm s k t (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      burn s t ⊆ univ.biUnion (fun i => burn s k ∪ C i) := by
  obtain ⟨B,a,d⟩ := h
  let R := (burn s t \ burn s k) \ univ.biUnion B
  let C := fun i => if i = (0 : Fin 7) then B i ∪ R else B i
  have incl (i : Fin 7) : B i ⊆ C i := by
    unfold C
    split
    · exact subset_union_left
    exact Subset.rfl
  have which {i : Fin 7} {x : V} (m : x ∈ C i) : x ∈ B i ∨ i = 0 ∧ x ∈ R := by
    by_cases e : i = 0
    · rw [show C i = B i ∪ R by simp [C,e]] at m
      exact (mem_union.mp m).imp_right fun v => ⟨e,v⟩
    left
    simpa [C,e] using m
  have off {i : Fin 7} {x : V} (e : x ∈ R) (m : x ∈ B i) : False :=
    (mem_sdiff.mp e).2 (mem_biUnion.mpr ⟨i,mem_univ _,m⟩)
  refine ⟨C,?_,?_,?_⟩
  · intro i
    obtain ⟨x,m,l⟩ := (a i).2.2
    refine ⟨?_,?_,x,incl i m,l⟩
    · intro v e
      rcases which e with b|⟨_,r⟩
      · exact (a i).1 b
      exact (mem_sdiff.mp r).1
    intro u m v e f
    rcases which m with b|⟨eq,r⟩
    · exact ((a i).2.1 _ b _ e f).imp_left fun p => incl i p
    by_cases old : v ∈ burn s k
    · exact Or.inr old
    have good : v ∈ R := by
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨f,old⟩,?_⟩
      intro use
      obtain ⟨j,_,g⟩ := mem_biUnion.mp use
      have q := mem_sdiff.mp (mem_sdiff.mp r).1
      exact off r (((a j).2.1 _ g _ (reverse_nbr e) q.1).resolve_right q.2)
    left
    rw [show C i = B i ∪ R by simp [C,eq]]
    exact mem_union_right _ good
  · intro i j ne
    refine disjoint_left.mpr ?_
    intro v e f
    rcases which e with b|⟨eq,r⟩ <;> rcases which f with c|⟨eq',r'⟩
    · exact disjoint_left.mp (d i j ne) b c
    · exact off r' b
    · exact off r c
    exact ne (eq.trans eq'.symm)
  intro v m
  by_cases a : v ∈ univ.biUnion B
  · obtain ⟨i,_,b⟩ := mem_biUnion.mp a
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (incl i b)⟩
  refine mem_biUnion.mpr ⟨0,mem_univ _,?_⟩
  by_cases b : v ∈ burn s k
  · exact mem_union_left _ b
  have r : v ∈ R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,b⟩,a⟩
  exact mem_union_right _ (show v ∈ C 0 from by simp [C,r])

theorem Fan.bills (h : Fan s k t 7) :
    ∃ p : Fin 7 → ℕ, (∀ i, t+1 ≤ p i) ∧
      (∑ i, p i) ≤ 7*(labels (burn s k)).card + (labels (burn s t)).card ∧
      6*(burn s t).card ≤ ∑ i, (p i)^2 := by
  obtain ⟨C,a,d,all⟩ := h.partition
  let L := fun i => part (burn s t) (C i)
  let p := fun i => (labels (burn s k)).card + (L i).card
  refine ⟨p,fun i => le_trans (by omega : t+1 ≤ t+3) (a i).charge,?_,?_⟩
  · have sub : univ.biUnion L ⊆ labels (burn s t) := by
      intro x h
      obtain ⟨i,_,v⟩ := mem_biUnion.mp h
      exact (mem_filter.mp v).1
    have size := card_le_card sub
    rw [card_biUnion (fun i _ j _ e => disjoint_part (d i j e))] at size
    unfold p
    rw [sum_add_distrib,sum_const_nat (m:=(labels (burn s k)).card) (fun _ _ => rfl),
      card_univ,Fintype.card_fin]
    exact Nat.add_le_add_left size _
  have z := (card_le_card all).trans card_biUnion_le
  apply le_trans (Nat.mul_le_mul_left 6 z)
  rw [Finset.mul_sum]
  exact sum_le_sum (fun i _ => (a i).bill)

#print axioms Fan.partition
#print axioms Fan.bills
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Bootstrap45.lean

```lean
import Partition45
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset
variable {s : Strategy} {k t : ℕ}

/-- Tangent-free bound by the chord of x² on [u,2u]. -/
private theorem chord {a b u : ℕ} (p : Fin 7 → ℕ)
    (low : ∀ i, u ≤ p i) (room : ∑ i, p i ≤ b) (area : a ≤ ∑ i, (p i)^2)
    (all : a ≤ 9*u^2) : a + 14*u^2 ≤ 3*u*b := by
  rcases le_total (8*u) b with big|small
  · nlinarith only [all,Nat.mul_le_mul_left (3*u) big,sq_nonneg u]
  have cap (i : Fin 7) : p i ≤ 2*u := by
    have rem := sum_le_sum (s:=univ.erase i) (fun j _ => low j)
    rw [sum_const_nat (m:=u) (fun _ _ => rfl),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at rem
    have full := sum_erase_add (univ : Finset (Fin 7)) p (mem_univ i)
    omega
  have bill (i : Fin 7) : (p i)^2 + 2*u^2 ≤ 3*u*p i := by
    nlinarith only [low i,cap i]
  have costs := sum_le_sum (s:=univ) (fun i _ => bill i)
  rw [sum_add_distrib,sum_const_nat (m:=2*u^2) (fun _ _ => rfl),
    card_univ,Fintype.card_fin,← Finset.mul_sum] at costs
  nlinarith only [area,costs,Nat.mul_le_mul_left (3*u) room]

theorem Fan.strength (h : Fan s k t 7) :
    6*(burn s t).card + 14*(t+1)^2 ≤
      3*(t+1)*(7*(labels (burn s k)).card + (labels (burn s t)).card) := by
  obtain ⟨p,l,b,a⟩ := h.bills
  exact chord p l b a (open_area s t)

def baseTime (s : Strategy) (k : ℕ) := k+2+(labels (burn s k)).card

def SlopeCharge (s : Strategy) (k r e : ℕ) :=
  ∀ t, Fan s k t 7 →
    r*(t+1) ≤ 9*(labels (burn s t)).card + e*baseTime s k

def GrowthCharge (s : Strategy) (k r e : ℕ) :=
  ∀ t, Fan s k t 7 →
    r*(t+1)^2 ≤ 54*(burn s t).card + e*baseTime s k*(t+1)

theorem initial_charge (s : Strategy) (k : ℕ) : SlopeCharge s k 63 63 := by
  intro t h
  have := h.count
  unfold baseTime
  omega

private theorem from_area {r e m n : ℕ} (he : GrowthCharge s k r e)
    (a : 3*m ≤ r+126) (b : e+189 ≤ 3*n) : SlopeCharge s k m n := by
  intro t h
  have z := h.strength
  have u := he t h
  have c : (labels (burn s k)).card ≤ baseTime s k := by unfold baseTime;omega
  by_contra! bad
  have small := Nat.mul_lt_mul_of_pos_left bad (by omega : 0 < 3*(t+1))
  nlinarith only [u,small,Nat.mul_le_mul_left 9 z,Nat.mul_le_mul_right ((t+1)^2) a,
    Nat.mul_le_mul_right (baseTime s k*(t+1)) b,Nat.mul_le_mul_left (189*(t+1)) c]

private theorem from_surface {r e m n : ℕ} (he : SlopeCharge s k r e)
    (hi : m ≤ 82) (a : m+54 = 2*r) (b : 4*e+81 ≤ n) (big : 82 ≤ n) :
    GrowthCharge s k m n := by
  intro t h
  induction t with
  | zero =>
    obtain ⟨_,a,_⟩ := h
    have := (a 0).time
    omega
  | succ t ih =>
    rcases lt_or_ge k t with lt|lt
    · have v := h.prev lt
      have i := ih v
      have x := he t v
      have y := he (t+1) h
      have p := two_labels s t
      have b' : 4*e ≤ n := by omega
      have low : 54 ≤ r + 54 := by omega
      nlinarith only [i,x,y,Nat.mul_le_mul_left 18 p,
        Nat.mul_le_mul_right (baseTime s k) b',a,Nat.mul_le_mul_right t a.le,
        Nat.mul_le_mul_right t a.ge,low]
    have u : t+1+1 ≤ baseTime s k := by unfold baseTime;omega
    have h1 : m ≤ n := by omega
    have g := Nat.mul_le_mul h1 u
    nlinarith only [Nat.mul_le_mul_right (t+1+1) g,Nat.zero_le (burn s (t+1)).card]

theorem Fan.six_bound (h : Fan s k t 7) :
    t+1 ≤ 1369*baseTime s k := by
  have a : GrowthCharge s k 72 333 :=
    from_surface (initial_charge s k) (by decide) (by decide) (by decide) (by decide)
  have b : SlopeCharge s k 66 174 := from_area a (by decide) (by decide)
  have c : GrowthCharge s k 78 777 := from_surface b (by decide) (by decide) (by decide) (by decide)
  have d : SlopeCharge s k 68 322 := from_area c (by decide) (by decide)
  have e : GrowthCharge s k 82 1369 := from_surface d (by decide) (by decide) (by decide) (by decide)
  have bound := e t h
  have z := open_area s t
  by_contra! bad
  have big := Nat.mul_lt_mul_of_pos_right bad (show 0 < t+1 by omega)
  nlinarith only [bound,z,big]

#print axioms Fan.strength
#print axioms Fan.six_bound
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Quadratic44.lean

```lean
import Arms44
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {A B C E : Finset V} {s : Strategy} {k t j : ℕ}

theorem Triple.size (h : Triple s k t) : t-k ≤ (burn s t).card := by
  induction t with
  | zero => omega
  | succ t ih =>
    obtain ⟨A,_,_,a,_⟩ := (show Triple s k (t+1) from h)
    obtain ⟨x,m,f⟩ := a.2.2
    have p := (mem_sdiff.mp (a.1 m)).1
    rw [Nat.add_sub_cancel] at f
    have strict : burn s t ⊂ burn s (t+1) :=
      ⟨burn_mono s (Nat.le_succ _),fun z => f (z p)⟩
    have extra := card_lt_card strict
    rcases lt_or_ge k t with l|l
    · have := ih (h.prev l)
      omega
    omega

theorem Triple.rate (h : Triple s k t) :
    widths (burn s t) + 6 + 3*(burn s t).card ≤
      3*(burn s (t+1)).card + 3*(labels (burn s k)).card := by
  have sub : burn s t ∪ rim (burn s t) ⊆ burn s (t+1) ∪ walls s (t+1) := by
    intro x m
    rcases mem_union.mp m with a|b
    · exact mem_union_left _ (burn_mono s (Nat.le_succ _) a)
    obtain ⟨_,y,n,e⟩ := mem_rim.mp b
    exact mem_union.mpr (spread n e)
  have z := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b => (mem_rim.mp b).1 a)] at z
  have := walls_card s (t+1)
  have := label_cost (burn s t)
  have := h.labels_bound
  omega

private theorem smaller_sq {a b : ℕ} (s : a^2 ≤ b^2) : a ≤ b := by
  by_contra! lt
  exact s.not_gt (Nat.pow_lt_pow_left lt (by decide))

private theorem accelerate {a b l w n q : ℕ}
    (scale : 3*((q+1)*l) ≤ w) (step : w+6+3*a ≤ 3*b+3*l)
    (start : (q*n)^2 ≤ 6*(q+1)^2*a) (area : 6*a ≤ w^2) :
    (q*(n+1))^2 ≤ 6*(q+1)^2*b := by
  have far : q*n ≤ (q+1)*w := by
    apply smaller_sq
    calc
      _ ≤ 6*(q+1)^2*a := start
      _ = (q+1)^2*(6*a) := by ring
      _ ≤ (q+1)^2*w^2 := Nat.mul_le_mul_left _ area
      _ = _ := by ring
  have paid : q*w+6*(q+1)+3*(q+1)*a ≤ 3*(q+1)*b := by
    nlinarith only [Nat.mul_le_mul_left (q+1) step, scale]
  have unit : q^2 ≤ 12*(q+1)^2 := by nlinarith
  nlinarith only [start,unit,Nat.mul_le_mul_left (2*(q+1)) paid,Nat.mul_le_mul_left (2*q) far]

def waitFor (s : Strategy) (k q : ℕ) :=
  k + 2*((q+1)*(labels (burn s k)).card)^2 + 1

/-- For any fixed cutoff k and q, three separate branches still growing at
    t force an explicit quadratic lower bound. Separation after t is free. -/
theorem Triple.quadratic (h : Triple s k t) (q : ℕ) :
    (q*(t-waitFor s k q))^2 ≤ 6*(q+1)^2*(burn s t).card := by
  let l := (labels (burn s k)).card
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases small : t+1 ≤ waitFor s k q
    · rw [Nat.sub_eq_zero_of_le small]
      simp
    have ready : k+2*((q+1)*l)^2+1 ≤ t := Nat.le_of_lt_succ (not_le.mp small)
    have prev := h.prev (by omega)
    have a : t-k ≤ (burn s t).card := prev.size
    have area := squared s t
    have scale : 3*((q+1)*l) ≤ widths (burn s t) := by
      apply smaller_sq
      rw [mul_pow]
      omega
    have atT : waitFor s k q ≤ t := ready
    rw [show t+1-waitFor s k q = t-waitFor s k q+1 by omega]
    exact accelerate scale prev.rate (ih prev) area

#print axioms Triple.size
#print axioms Triple.rate
#print axioms Triple.quadratic
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Skinny44.lean

```lean
import Quadratic44
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {s : Strategy} {k t n : ℕ} {v : V}

theorem along_speed (h : v ∈ burn s t) (d : Axis) :
    -(t:ℤ) ≤ along d v ∧ along d v ≤ (t:ℤ) := by
  induction t generalizing v with
  | zero =>
    rw [show v = origin from mem_singleton.mp h]
    fin_cases d <;> decide
  | succ t ih =>
    rw [burn_step] at h
    rcases mem_union.mp h with a|a
    · have := ih a
      omega
    obtain ⟨x,m,k⟩ := mem_biUnion.mp (mem_sdiff.mp a).1
    have := slope k d
    have := slope (reverse_nbr k) d
    have := ih m
    omega

theorem band_area (s : Strategy) (t : ℕ) (d : Axis) :
    (burn s t).card ≤ width (burn s t) d * (2*t+1) := by
  let f := fun v => (coord d v, along d v)
  have inj : Function.Injective f := fun _ _ h =>
    alone (congrArg Prod.fst h) (congrArg Prod.snd h)
  have sub : (burn s t).image f ⊆
      (burn s t).image (coord d) ×ˢ Icc (-(t:ℤ)) (t:ℤ) := by
    intro z e
    obtain ⟨x,m,rfl⟩ := mem_image.mp e
    exact mem_product.mpr ⟨mem_image_of_mem _ m,mem_Icc.mpr (along_speed m d)⟩
  have cnt := card_le_card sub
  have eq : (Icc (-(t:ℤ)) (t:ℤ)).card = 2*t+1 := by
    rw [Int.card_Icc]
    omega
  rw [card_image_of_injective _ inj,card_product,eq] at cnt
  exact cnt

theorem Triple.width_barrier (h : Triple s k t) (d : Axis) :
    t ≤ 2*waitFor s k 1 + 48*width (burn s t) d := by
  let w := width (burn s t) d
  let u := waitFor s k 1
  have a : (t-u)^2 ≤ 24*(burn s t).card := by simpa [u] using h.quadratic 1
  have b : (burn s t).card ≤ w*(2*t+1) := band_area s t d
  by_contra! z
  change 2*u + 48*w < t at z
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show u ≤ t by omega)
  have e : t-u = j := by omega
  rw [e] at a
  have late : u+48*w+1 ≤ j := by omega
  have big := Nat.mul_le_mul_right t late
  rw [hj] at big b a
  nlinarith only [a,b,big,late,Nat.zero_le (u*u),Nat.zero_le w,Nat.zero_le u]

theorem thin_ends {W : ℕ} {d : Axis} (bound : ∀ t, width (burn s t) d ≤ W) (k : ℕ) :
    ∃ r : ℕ, ∀ t : ℕ, r ≤ t → ¬ Triple s k t := by
  refine ⟨2*waitFor s k 1 + 48*W + 1,fun t h tri => ?_⟩
  have := tri.width_barrier d
  have := bound t
  omega

#print axioms band_area
#print axioms Triple.width_barrier
#print axioms thin_ends
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Regions45.lean

```lean
import Bootstrap45
import Skinny44
/-!
Persistent branches in the entire burnt graph. Unboundedness is expressed
by arbitrarily late first arrivals, equivalent here to infinitude because
each finite time slice is finite.
-/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset
variable {s : Strategy} {k t m : ℕ} {D : Set V}

def ever (s : Strategy) (x : V) := ∃ t, x ∈ burn s t

def Region (s : Strategy) (k : ℕ) (D : Set V) : Prop :=
  (∀ x ∈ D, ever s x ∧ x ∉ burn s k) ∧
  (∀ x ∈ D, ∀ y ∈ nbrs x, ever s y → y ∈ D ∨ y ∈ burn s k) ∧
  (∀ t : ℕ, ∃ x ∈ D, x ∉ burn s t)

def Regions (s : Strategy) (k r : ℕ) :=
  ∃ D : Fin r → Set V, (∀ i, Region s k (D i)) ∧
    ∀ i j, i ≠ j → ∀ x ∈ D i, x ∉ D j

theorem Arm.rollback {A : Finset V} (a : Arm s k m A) (kt : k < t) (le : t ≤ m) :
    ∃ B ⊆ A, Arm s k t B := by
  induction m,le using Nat.le_induction generalizing A with
  | base => exact ⟨A,Subset.rfl,a⟩
  | succ j h ih =>
    obtain ⟨B,sub,ok⟩ := ih (a.prev (by omega))
    exact ⟨B,sub.trans inter_subset_left,ok⟩

theorem Region.at_date (h : Region s k D) (kt : k < t) :
    ∃ B : Finset V, Arm s k t B ∧ ∀ x ∈ B, x ∈ D := by
  classical
  obtain ⟨x,e,r⟩ := h.2.2 t
  have ever' := (h.1 x e).1
  let m := Nat.find ever'
  have hit : x ∈ burn s m := Nat.find_spec ever'
  have later : t < m := lt_of_not_ge fun l => r (burn_mono s l hit)
  let A := (burn s m).filter (fun v => v ∈ D)
  have a : Arm s k m A := by
    refine ⟨fun y p => mem_sdiff.mpr ⟨(mem_filter.mp p).1,(h.1 _ (mem_filter.mp p).2).2⟩,
      ?_,x,mem_filter.mpr ⟨hit,e⟩,?_⟩
    · intro u p v f g
      exact (h.2.1 _ (mem_filter.mp p).2 _ f ⟨m,g⟩).imp_left (fun v => mem_filter.mpr ⟨g,v⟩)
    exact Nat.find_min ever' (show m-1 < m by omega)
  obtain ⟨B,sub,b⟩ := a.rollback kt later.le
  exact ⟨B,b,fun _ p => (mem_filter.mp (sub p)).2⟩

theorem Regions.at_date {r : ℕ} (h : Regions s k r) (kt : k < t) :
    Fan s k t r := by
  obtain ⟨D,a,b⟩ := h
  choose B c f using fun i => (a i).at_date kt
  exact ⟨B,c,fun i j ne => disjoint_left.mpr fun x l r =>
    b i j ne x (f i _ l) (f j _ r)⟩

theorem Regions.three (h : Regions s k 3) (kt : k < t) : Triple s k t := by
  obtain ⟨B,a,b⟩ := h.at_date kt
  exact ⟨B 0,B 1,B 2,a 0,a 1,a 2,b 0 1 (by decide),b 0 2 (by decide),b 1 2 (by decide)⟩

theorem at_most_six (s : Strategy) (k : ℕ) : ¬ Regions s k 7 := by
  intro h
  have late : k < 1369*baseTime s k := by unfold baseTime;omega
  have := (h.at_date late).six_bound
  omega

theorem at_most_two (s : Strategy) (k : ℕ) (d : Axis) (W : ℕ)
    (bound : ∀ t, width (burn s t) d ≤ W) : ¬ Regions s k 3 := by
  intro h
  obtain ⟨r,late⟩ := thin_ends bound k
  exact late (r+k+1) (by omega) (h.three (by omega))

theorem three_large (h : Regions s k 3) (q t : ℕ) :
    (q*(t-waitFor s k q))^2 ≤ 6*(q+1)^2*(burn s t).card := by
  rcases lt_or_ge k t with l|l
  · exact (h.three l).quadratic q
  have u : t ≤ waitFor s k q := by unfold waitFor;omega
  simp [Nat.sub_eq_zero_of_le u]

#print axioms Region.at_date
#print axioms at_most_six
#print axioms at_most_two
#print axioms three_large
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Ends45.lean

```lean
import Regions45
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {s : Strategy} {k t r : ℕ} {U : Finset V}

/-- A lower bound for any specified number of live branches, already
    in a finite position. Useful for four, five and six branches. -/
theorem Fan.growth (h : Fan s k t (r+3)) :
    r*(t-k)^2 ≤ 3*(burn s t).card + 2*(r+3)*(labels (burn s k)).card*(t-k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases lt_or_ge k t with lt|ge
    · have p := h.prev lt
      have a := p.count
      have b := h.count
      have c := two_labels s t
      have z := ih p
      have f : t = (t-k)+k := (Nat.sub_add_cancel lt.le).symm
      rw [show t+1-k = (t-k)+1 by omega]
      have e := congrArg (fun n => r*n) f
      nlinarith only [a,b,c,z,e,Nat.zero_le (r*k),Nat.zero_le r]
    by_cases eq : k = t
    · subst k
      have old : 0 < (labels (burn s t)).card := by
        obtain ⟨_,sub,more,_⟩ := segments (origin_burn s t)
          (show origin ∈ ball (burn s t) 0 from mem_singleton_self _)
          (fun _ b => (Nat.not_lt_zero _ b).elim)
        exact lt_of_lt_of_le (by omega) (card_le_card sub)
      rw [show t+1-t = 1 by omega]
      have f := Nat.mul_le_mul_left (2*(r+3)) (show 1 ≤ (labels (burn s t)).card from old)
      omega
    rw [Nat.sub_eq_zero_of_le (show t+1 ≤ k by omega)]
    simp

/-- Disjoint, unbounded unions of components outside ANY finite
    set of sites. The deleted sites need not themselves burn. -/
def Separated (s : Strategy) (U : Finset V) (r : ℕ) :=
  ∃ D : Fin r → Set V,
    (∀ i, ∀ x ∈ D i, ever s x ∧ x ∉ U) ∧
    (∀ i, ∀ x ∈ D i, ∀ y ∈ nbrs x, ever s y → y ∈ D i ∨ y ∈ U) ∧
    (∀ i, ∀ t : ℕ, ∃ x ∈ D i, x ∉ burn s t) ∧
    (∀ i j, i ≠ j → ∀ x ∈ D i, x ∉ D j)

theorem finite_date (s : Strategy) (U : Finset V) :
    ∃ k, ∀ x ∈ U, ever s x → x ∈ burn s k := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x A _ ih =>
    obtain ⟨k,h⟩ := ih
    by_cases b : ever s x
    · obtain ⟨m,a⟩ := b
      refine ⟨max k m,fun y p r => ?_⟩
      rcases mem_insert.mp p with rfl|f
      · exact burn_mono s (le_max_right _ _) a
      exact burn_mono s (le_max_left _ _) (h y f r)
    refine ⟨k,fun y p r => ?_⟩
    rcases mem_insert.mp p with rfl|f
    · exact (b r).elim
    exact h y f r

theorem Separated.core (h : Separated s U r) : ∃ k : ℕ, Regions s k r := by
  obtain ⟨k,c⟩ := finite_date s U
  obtain ⟨D,a,b,f,g⟩ := h
  refine ⟨k,fun i => {x | x ∈ D i ∧ x ∉ burn s k},?_,?_⟩
  · intro i
    refine ⟨fun x p => ⟨(a i x p.1).1,p.2⟩,?_,?_⟩
    · intro x p y v e
      by_cases old : y ∈ burn s k
      · exact Or.inr old
      exact Or.inl ⟨(b i x p.1 y v e).resolve_right (fun m => old (c y m e)),old⟩
    intro t
    obtain ⟨x,p,o⟩ := f i (max k t)
    exact ⟨x,⟨p,fun m => o (burn_mono s (le_max_left _ _) m)⟩,
      fun m => o (burn_mono s (le_max_right _ _) m)⟩
  exact fun i j ne x p q => g i j ne x p.1 q.1

theorem six_ends (s : Strategy) (U : Finset V) : ¬Separated s U 7 := by
  intro seven
  obtain ⟨k,h⟩ := seven.core
  exact at_most_six s k h

theorem strip_ends (s : Strategy) (U : Finset V) (d : Axis) (W : ℕ)
    (bound : ∀ t, width (burn s t) d ≤ W) : ¬Separated s U 3 := by
  intro three
  obtain ⟨k,h⟩ := three.core
  exact at_most_two s k d W bound h

theorem multiple_growth (h : Separated s U (r+3)) :
    ∃ k, ∀ t, r*(t-k)^2 ≤ 3*(burn s t).card + 2*(r+3)*(labels (burn s k)).card*(t-k) := by
  obtain ⟨k,f⟩ := h.core
  refine ⟨k,fun t => ?_⟩
  rcases lt_or_ge k t with l|l
  · exact (f.at_date l).growth
  simp [Nat.sub_eq_zero_of_le l]

#print axioms Fan.growth
#print axioms six_ends
#print axioms strip_ends
#print axioms multiple_growth
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Inside43.lean

```lean
import Linear
/-! Long paths require extra sites inside the coordinate bounds.
    Account for the boundary sites hit on two or three edges. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines
variable {A : Finset V} {s : Strategy} {m t K : ℕ}

def hits (A : Finset V) (x : V) :=
  unitCost A 0 x + unitCost A 1 x + unitCost A 2 x

def paidInside (A : Finset V) := (rim A).filter fun x => 2 ≤ hits A x

theorem hit_cost (A : Finset V) :
    (labels A).card ≤ (rim A).card + 2*(paidInside A).card := by
  rw [cost_all]
  have bound (x : V) : hits A x ≤ 1+(if 2 ≤ hits A x then 2 else 0) := by
    have cap : hits A x ≤ 3 := by
      simp only [hits,unitCost]
      split_ifs <;> decide
    split <;> omega
  have h := sum_le_sum (s:=rim A) (fun x _ => bound x)
  rw [sum_add_distrib,←sum_filter] at h
  simpa [hits,paidInside,Nat.mul_comm] using h

set_option maxHeartbeats 900000 in
theorem hit_row {x : V} (p : x ∈ paidInside A) (d : Axis) :
    coord d x ∈ A.image (coord d) := by
  have many := (mem_filter.mp p).2
  have go : lower d x ∈ A ∨ higher d x ∈ A := by
    by_contra! miss
    rcases x with ⟨i,j,b⟩
    fin_cases d <;> fin_cases b <;>
      simp [hits,unitCost,ahead,lower,higher] at miss many <;>
      simp [miss.1,miss.2] at many <;> split_ifs at many <;> omega
  obtain ⟨_,a,_,_,_,b,_⟩ := ends d x
  rcases go with l|l
  · exact mem_image.mpr ⟨_,l,a⟩
  exact mem_image.mpr ⟨_,l,b⟩

theorem same_width (A : Finset V) (d : Axis) :
    width (A ∪ paidInside A) d = width A d := by
  unfold width
  rw [image_union,union_eq_left.mpr]
  intro i h
  obtain ⟨x,p,rfl⟩ := mem_image.mp h
  exact hit_row p d

theorem wider {d : Axis} {a : ℤ} (h : Strip A d a (width A d)) :
    Strip (A ∪ paidInside A) d a (width (A ∪ paidInside A) d) := by
  rw [same_width]
  intro x p
  rcases mem_union.mp p with m|m
  · exact h x m
  obtain ⟨y,e,eq⟩ := mem_image.mp (hit_row m d)
  rw [←eq]
  exact h y e

theorem filled_area (s : Strategy) (m : ℕ) :
    6*((burn s m).card + (paidInside (burn s m)).card) ≤ (widths (burn s m))^2 := by
  obtain ⟨_,_,_,a⟩ := tight s m 0
  obtain ⟨_,_,_,b⟩ := tight s m 1
  obtain ⟨_,_,_,c⟩ := tight s m 2
  have nonneg (x y z : ℤ) : 0 ≤ penalty x y z := by
    unfold penalty
    nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have r := (le_add_of_nonneg_right (nonneg _ _ _)).trans
    (shape (wider a) (wider b) (wider c))
  have dis : Disjoint (burn s m) (paidInside (burn s m)) :=
    disjoint_left.mpr fun _ h n => (mem_rim.mp (mem_filter.mp n).1).1 h
  rw [card_union_of_disjoint dis,same_width,same_width,same_width] at r
  unfold widths
  exact_mod_cast r

theorem live_labels (growing : ¬ Contained (play s t)) (le : t ≤ m) :
    t+3 ≤ (labels (burn s m)).card := by
  have fresh : ∃ v ∈ burn s t, ∀ j < t, v ∉ burn s j := by
    cases t with
    | zero => exact ⟨origin,origin_burn s 0,fun j h => (Nat.not_lt_zero j h).elim⟩
    | succ t =>
      by_contra! no
      apply growing
      apply Bridge.equality
      apply Subset.antisymm (burn_mono s (Nat.le_succ _))
      intro v hv
      obtain ⟨i,lt,h⟩ := no v hv
      exact burn_mono s (by omega : i ≤ t) h
  obtain ⟨v,e,p⟩ := fresh
  have hit : v ∈ ball (burn s m) t := by rwa [inside_game s le]
  have early (j : ℕ) (l : j < t) : v ∉ ball (burn s m) j := by
    rw [inside_game s (l.le.trans le)]
    exact p j l
  obtain ⟨U,sub,big,_⟩ := segments (origin_burn s m) hit early
  exact big.trans (card_le_card sub)

theorem crowded (growing : ¬ Contained (play s t)) (le : t ≤ m) :
    6*(burn s m).card + 3*(t+3) ≤ (widths (burn s m))^2 + 3*(rim (burn s m)).card := by
  have := live_labels growing le
  have := hit_cost (burn s m)
  have := filled_area s m
  omega

#print axioms hit_cost
#print axioms filled_area
#print axioms live_labels
#print axioms crowded
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Checkpoint43.lean

```lean
import Inside43
import Scope40
/-! A time-area constraint on every live prefix and every later win. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Align Front Load
variable {s : Strategy} {m K d t u : ℕ}

/-- Includes every already observed day of growth. The simulation need
    only report a live date t and one earlier volume at u ≤ t. -/
theorem checkpoint (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (live' : ¬ Contained (play s t)) (early : u ≤ t) (gap : t+d = 3*K) :
    24*K + 6*(burn s u).card ≤ d^2 + 3*d + 6*u := by
  have le : t ≤ m := le_of_not_gt (fun h => live' (persist stop h.le))
  have area := crowded live' le
  have step := slopes live' early
  have size := card_le_card (burn_mono s le)
  have time := live_labels live' le
  have lbl := label_cost (burn s m)
  have sep : widths (burn s m)+3 ≤ d := by omega
  have sq : (widths (burn s m))^2 + 6*d ≤ d^2 + 9 := by
    have r : 3 ≤ d := by omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le r
    have hw : (widths (burn s m))^2 ≤ j^2 := Nat.pow_le_pow_left (by omega) 2
    rw [hj]
    calc
      _ ≤ j^2 + 6*(3+j) := Nat.add_le_add_right hw _
      _ = _ := by ring
  omega

theorem horizon_volume (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (early : u ≤ 3*K-d) (fit : d ≤ 3*K)
    (saves : d^2 + 3*d + 6*u < 24*K + 6*(burn s u).card) :
    Contained (play s (3*K-d)) ∧ burn s (3*K-d) = burn s m := by
  have c : Contained (play s (3*K-d)) := by
    by_contra late
    exact saves.not_ge (checkpoint stop budget late early (Nat.sub_add_cancel fit))
  exact ⟨c,Subset.antisymm (Deadlines.upper stop _) (Deadlines.upper c _)⟩

theorem horizon_inside (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (early : 542 ≤ 3*K-d)
    (save : d^2 + 3*d < 24*K + 171288 + 6*freed s 18) :
    Contained (play s (3*K-d)) ∧ burn s (3*K-d) = burn s m := by
  have := surplus29090 s
  exact horizon_volume stop budget early (by omega) (by omega)

theorem horizon427 (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K) :
    Contained (play s (3*K-427)) ∧ burn s (3*K-427) = burn s m := by
  have := (guards542 stop).trans budget
  exact horizon_inside stop budget (by omega) (by omega)

#print axioms checkpoint
#print axioms horizon_volume
#print axioms horizon_inside
#print axioms horizon427
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```

## Least43.lean

```lean
import Checkpoint43
import Sparks40
namespace Bio.hexagonal_grid_firefighter_one_per_turn.Geom
open Finset Deadlines Align Front Load Deadlines.Barrier
variable {s : Strategy} {m K d t u : ℕ}

set_option maxRecDepth 4000 in
private theorem tick {u a b c d f g h l m n : ℕ} (j : ℕ) (lo : 542 ≤ j)
    (prev : 29090 + u + 2*(j-542) + (a-b) + (c-d) ≤ f)
    (step : f+2+g+h ≤ l) (ef : m=a+g) (ee : n=c+h) :
    29090 + u + 2*(j+1-542) + (m-b) + (n-d) ≤ l := by omega

/-- Universal until four turns before any not-yet-winnable budget.
    Includes all exposure slack after the early count. -/
theorem straight (s : Strategy) (early : 542 ≤ t) (no : ¬Barrier.Wins (t+4)) :
    29090 + freed s 18 + 2*(t-542) + (freed s t - freed s 542) +
      (excess s t - excess s 542) ≤ (burn s t).card := by
  induction t,early using Nat.le_induction with
  | base => simpa using surplus29090 s
  | succ j late ih =>
    have a := ih (fun h => no (wins_mono h (by omega)))
    have b := two_wave (n:=j) no s
    have f : freed s (j+1) = freed s j + (j+1-(seen s j).card) := by
      unfold freed
      rw [sum_range_succ]
    have e : excess s (j+1) = excess s j + (Barrier.perimeter s j - (j+3)) := by
      unfold excess
      rw [sum_range_succ]
    exact tick j late a b f e

theorem horizon_minimum (stop : Contained (play s m)) (budget : (rim (burn s m)).card ≤ K)
    (no : ¬ Barrier.Wins (K-1)) (high : 547 ≤ K) (early : K-5 ≤ 3*K-d)
    (save : d^2+3*d < 30*K+168006+6*freed s 18 +
      6*(freed s (K-5)-freed s 542)+6*(excess s (K-5)-excess s 542)) :
    Contained (play s (3*K-d)) ∧ burn s (3*K-d) = burn s m := by
  have a := straight s (show 542 ≤ K-5 by omega) (fun h => no (wins_mono h (by omega)))
  exact horizon_volume stop budget early (by omega) (by omega)

/-- A finite check for a first winning budget. When no cheaper win exists
    it suffices to use any date with the displayed constraints. -/
theorem first_budget (no : ¬ Barrier.Wins (K-1)) (high : 547 ≤ K)
    (early : K-5 ≤ 3*K-d) (save : d^2+3*d < 30*K+168006) :
    Barrier.Wins K ↔ ∃ s, Contained (play s (3*K-d)) ∧ (rim (burn s (3*K-d))).card ≤ K := by
  constructor
  · rintro ⟨s,m,h,b⟩
    obtain ⟨c,e⟩ := horizon_minimum h b no high early (by omega)
    exact ⟨s,c,by rw [e];exact b⟩
  rintro ⟨s,c,b⟩
  exact ⟨s,_,c,b⟩

#print axioms straight
#print axioms horizon_minimum
#print axioms first_budget
end Bio.hexagonal_grid_firefighter_one_per_turn.Geom
```
