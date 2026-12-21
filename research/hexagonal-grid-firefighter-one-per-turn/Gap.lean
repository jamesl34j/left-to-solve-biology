import HoneycombProof

/- Refine the area bound by accounting for gaps in occupied rows. -/
namespace Bio.hexagonal_grid_firefighter_one_per_turn
open Finset

variable {A B : Finset V} {f : V → V} {axis h : V → ℤ}

/-- A forward end is either the last on its line or immediately before
an empty position in the coordinate box. -/
theorem count_gaps (d : Direction f h axis) (sub : A ⊆ B)
    (inside : ∀ p ∈ A, ∀ q ∈ A, axis p = axis q → h p ≤ h q → p ≠ q → f p ∈ B) :
    (ends A f).card + A.card ≤ (A.image axis).card + B.card := by
  let S := (ends A f).filter fun p => f p ∈ B
  have small : S.card ≤ (B \ A).card := by
    refine card_le_card_of_injOn f ?_ (fun _ _ _ _ e => d.sweep.inj e)
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨b,(mem_filter.mp a).2⟩
  have outside (p : V) (hp : p ∈ ends A f \ S) : p ∈ A ∧ f p ∉ B := by
    obtain ⟨e,m⟩ := mem_sdiff.mp hp
    exact ⟨(mem_filter.mp e).1,fun g => m (mem_filter.mpr ⟨e,g⟩)⟩
  have last : (ends A f \ S).card ≤ (A.image axis).card := by
    apply card_le_card_of_injOn axis
    · intro p hp
      exact mem_image_of_mem _ (outside p hp).1
    · intro p hp q hq e
      by_contra ne
      obtain ⟨a,b⟩ := outside p hp
      obtain ⟨c,g⟩ := outside q hq
      rcases le_total (h p) (h q) with le|le
      · exact b (inside p a q c e le ne)
      · exact g (inside q c p a e.symm le (Ne.symm ne))
  have eq := card_sdiff_add_card_eq_card (show S ⊆ ends A f from filter_subset _ _)
  have size := card_sdiff_add_card_eq_card sub
  omega

/-- Each segment beyond the first forces one missing site on its line.
A vacant site can be charged at most once per direction. -/
theorem gap_area (s : Strategy) (n : ℕ) :
    let A := burn s n
    6*A.card + 2*exits A ≤ (width A)^2 + 2*width A := by
  obtain ⟨l,r,hx',cx⟩ := interval steps.1 s n
  obtain ⟨j,J,hy',cy⟩ := interval steps.2.1 s n
  obtain ⟨k,K,hz',cz⟩ := interval steps.2.2 s n
  let A := burn s n
  let a := (A.image X).card
  let P := fun v => l ≤ X v ∧ X v ≤ r ∧ j ≤ Y v ∧ Y v ≤ J ∧ k ≤ Z v ∧ Z v ≤ K
  let B := (A ∪ A.biUnion nbrs).filter P
  have box (p : V) (hp : p ∈ A) : P p := by
    have ex := mem_Icc.mp (hx' ▸ (mem_image_of_mem X hp : X p ∈ (burn s n).image X))
    have ey := mem_Icc.mp (hy' ▸ (mem_image_of_mem Y hp : Y p ∈ (burn s n).image Y))
    have ez := mem_Icc.mp (hz' ▸ (mem_image_of_mem Z hp : Z p ∈ (burn s n).image Z))
    exact ⟨ex.1,ex.2,ey.1,ey.2,ez⟩
  have sub : A ⊆ B := fun p hp => mem_filter.mpr ⟨mem_union_left _ hp,box p hp⟩
  have extend (p : V) (hp : p ∈ A) (v : V) (e : v ∈ nbrs p) (ok : P v) : v ∈ B :=
    mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨p,hp,e⟩),ok⟩
  have card : (a : ℤ) = r+1-l := cx
  have cover := row_pairs a B l j J k K (by
    intro v hv
    have point : P v := (mem_filter.mp hv).2
    dsimp only [P] at point
    omega) (by
    intro i e g
    have m : i ∈ (burn s n).image X := by
      rw [hx']
      exact mem_Icc.mpr ⟨e,by omega⟩
    obtain ⟨p,hp,eq⟩ := mem_image.mp m
    exact ⟨p,sub hp,eq⟩)
  let w := width A
  have eq : (a:ℤ) + (J-j+K-k+2) ≤ (w : ℤ) := by
    unfold w width
    dsimp only [a,A] at *
    omega
  have prod := mul_le_mul_of_nonneg_left eq (show (0:ℤ) ≤ a by omega)
  have bound : 6*(B.card : ℤ) ≤ (w : ℤ)^2 := by
    have sq := sq_nonneg ((w : ℤ) - 3*(a:ℤ))
    have even : (0:ℤ) ≤ (a%2 : ℕ) := by omega
    linarith only [prod,cover,sq,even]
  have areaB : 6*B.card ≤ (width A)^2 := by exact_mod_cast bound
  have cxGap := count_gaps dirs.1 sub (by
    intro p hp q hq fixed order ne
    apply extend p hp _ (dirs.1.sweep.adj p)
    have lo := box p hp
    have hi := box q hq
    rcases p with ⟨u,v,b⟩
    rcases q with ⟨u',v',b'⟩
    fin_cases b <;> fin_cases b' <;>
      simp [P,sx,hx,Z,X,Y,bit,Prod.mk.injEq] at lo hi fixed order ne ⊢ <;> omega)
  have cyGap := count_gaps dirs.2.1 sub (by
    intro p hp q hq fixed order ne
    apply extend p hp _ (dirs.2.1.sweep.adj p)
    have lo := box p hp
    have hi := box q hq
    rcases p with ⟨u,v,b⟩
    rcases q with ⟨u',v',b'⟩
    fin_cases b <;> fin_cases b' <;>
      simp [P,sy,hy,Z,X,Y,bit,Prod.mk.injEq] at lo hi fixed order ne ⊢ <;> omega)
  have czGap := count_gaps dirs.2.2 sub (by
    intro p hp q hq fixed order ne
    apply extend p hp _ (dirs.2.2.sweep.adj p)
    have lo := box p hp
    have hi := box q hq
    rcases p with ⟨u,v,b⟩
    rcases q with ⟨u',v',b'⟩
    fin_cases b <;> fin_cases b' <;>
      simp [P,sz,hz,Z,X,Y,bit,Prod.mk.injEq] at lo hi fixed order ne ⊢ <;> omega)
  dsimp only [A,exits,width] at areaB cxGap cyGap czGap ⊢
  omega

/-- A successful defense fits within any horizon satisfying this
arithmetic inequality. -/
theorem gap_horizon (k H : ℕ)
    (ineq : (3*k-H-3)^2 + 2*(3*k-H-3) < 8*(H+1)+4)
    (h : Success k) : ∃ s : Strategy, ∃ t ≤ H,
      Contained (play s t) ∧ (rim (burn s t)).card ≤ k := by
  obtain ⟨s,n,hc,le⟩ := h
  obtain ⟨t,_,stop,eq,small,time⟩ := first_stop hc
  rw [← eq] at le
  obtain ⟨u,ut,dur,same,done⟩ := earlier stop
  refine ⟨s,u,?_,done,by rw [same]; exact le⟩
  by_contra! e
  have limit : width (burn s t) ≤ 3*k-H-3 := by omega
  have area' := gap_area s t
  dsimp only at area'
  have sq := Nat.pow_le_pow_left limit 2
  omega

theorem gap_horizon370 (h : Success 370) :
    ∃ s : Strategy, ∃ t ≤ 1018,
      Contained (play s t) ∧ (rim (burn s t)).card ≤ 370 :=
  gap_horizon 370 1018 (by decide) h

theorem gap_horizon372 (h : Success 372) :
    ∃ s : Strategy, ∃ t ≤ 1024,
      Contained (play s t) ∧ (rim (burn s t)).card ≤ 372 :=
  gap_horizon 372 1024 (by decide) h

theorem gap_horizon425 (h : Success 425) :
    ∃ s : Strategy, ∃ t ≤ 1176,
      Contained (play s t) ∧ (rim (burn s t)).card ≤ 425 :=
  gap_horizon 425 1176 (by decide) h

end Bio.hexagonal_grid_firefighter_one_per_turn

#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.gap_area
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.gap_horizon
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.gap_horizon370
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.gap_horizon372
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.gap_horizon425
