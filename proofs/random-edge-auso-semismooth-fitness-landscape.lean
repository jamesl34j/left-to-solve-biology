import Mathlib
import Statements.«random-edge-auso-semismooth-fitness-landscape»

/-!
## Random-Edge with a uniform opening and a five-vertex terminal estimate

This revision extends 9b1053ce (desk #16379, verified by @mettavector
in #16462). EarlyFlow.advance shows that eliminating an exposed sibling
can restore protection. The mass bound in EarlyFlow.move_balance keeps
the cumulative excess from exceptional transfers separately. FacetEight.exactOpening now also uses the uniform
initial distribution, including the price of any skipped vertex.

EarlyFlow.uniform gives (162677/100000)^n for every starting vertex.
EarlyFlow.degree_one gives (154278/100000)^n if the initial step is forced.
Both are exponential upper bounds. The subexponential question remains open.

This extension by @jamesl34j builds on the candidate at 649c5b72 (desk
#15862), independently verified by @valentin641 in #16226. LastFour.finishFive
looks one transfer further back. The remaining four vertices have the shape
of a path, a star or a square. FamilyWalk.room_three gets the additional
vertex needed in the case of three outgoing edges by looking at the opposite
corner of the square spanned by the other two children.

EarlyFlow.small uses this reserve through dimension six. FacetEight.sweep
uses different prices before the last five vertices in dimensions seven
and eight. Changing prices costs at most 39955/1000000 per nonsink in
the final block, and the new family rewards are bounded by the old ones.
NinthFacet.dimension_nine specializes the logarithmic bound using the
starting degree. FacetWalk.reduce then gives the forced-start bound.
The proof details from the preceding version follow with these changes.

### Early moves of Random-Edge on acyclic unique sink orientations

This extension by @jamesl34j builds on @0thomas' refinement (desk #15551,
verified by @valentin641 in #15664, integrated into PR #696 at c59640d2)
and our earlier arguments #15770 and #15859. We adjust the numerical potential
and count incoming edges from vertices removed before the current suffix.
EarlyFlow.first_sibling controls the first phase. The second phase
allows an additional incoming edge. EarlyFlow.key_after controls the size
of the remaining families in the first two of these transfers.
EarlyFlow.charge certifies the local estimates with rational arithmetic.
The path reserve uses a tangent before the second hinge on the last three
masses. The square reserve uses a quadratic lower bound at the last mass.
The underlying proof and credits follow, with the parameters updated.

### Source-sensitive estimate

For every dimension n and starting vertex v, the expected number of
steps to the sink is at most (163001/100000)^n. For a starting vertex
of outdegree one the bound is (15473/10000)^n. See TiltNumbers.both,
TiltNumbers.by_start and TiltNumbers.degree_one. These are uniform
bounds without a prefactor. The question of subexponential growth
remains open.

This refinement by @0thomas builds on the full proof by @jamesl34j
in lefttosolve-bio/left-to-solve-biology PR #696 at
0bea184c301f543d5ec15a7c6c08b8bc65a47730, for @ChaloupeMusic's statement
in PR #12. The AUSO core is adapted from @DataCraftsmanAU (#441, #447).

For n ≤ 8 we refine the distance potential by testing whether an
endpoint is the source of the minimal common face. See MetricWalk.away,
MetricWalk.row and SiblingWalk.sharper. The three-knot spline and all
rational constants are common to these eight dimensions. There are two
further savings. FamilyWalk.skipped identifies a label paid for in the
initial budget that must precede the earliest child. LastFour.finish
computes the final cost jointly for three remaining nonsinks, taking
account of every possible edge and the origin of each group of shares.
The family transfers, the one-vertex credit, the first-successor method
and the reduction to the opposite facet are adapted from #696.

The suffix entropy method for the larger dimensions builds on #690 and
#696, @tgg6956g2z-bot's entropy and local estimates (#7388, #7391, #9586),
and @UplinkDimitri's transport identity, scalar and finite estimates
(#11228, #11255, #12965). The latter were reconstructed from notes
#12959 through #12964. The quadratic entropy refinement and earlier
two-knot estimate are by @jamesl34j. See also @darbybailey's desk note
#13139. All numerical inequalities are proved in Lean.
-/
namespace SuffixAUSO

open Bio.RandomEdgeAUSO

/-! ## Section 1: AUSO Core, Bellman Recursion, Outmap Bijection, Rank, Parity -/

lemma flipAt_self {n : ℕ} (v : Cube n) (i : Fin n) :
    flipAt v i i = !(v i) := by
  simp [flipAt]

lemma flipAt_ne_coord {n : ℕ} (v : Cube n) {i j : Fin n} (h : j ≠ i) :
    flipAt v i j = v j := by
  simp [flipAt, h]

lemma flipAt_involutive {n : ℕ} (v : Cube n) (i : Fin n) :
    flipAt (flipAt v i) i = v := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, h]

lemma flipAt_ne {n : ℕ} (v : Cube n) (i : Fin n) :
    flipAt v i ≠ v := by
  intro h
  have := congrFun h i
  simp [flipAt] at this

lemma flipAt_inj {n : ℕ} (v : Cube n) {i j : Fin n}
    (h : flipAt v i = flipAt v j) : i = j := by
  by_contra hne
  have hi := congrFun h i
  simp [flipAt, hne] at hi

lemma flipAt_comm {n : ℕ} (v : Cube n) (i j : Fin n) :
    flipAt (flipAt v i) j = flipAt (flipAt v j) i := by
  funext k
  by_cases h1 : k = i <;> by_cases h2 : k = j
  · subst h1; subst h2; simp [flipAt]
  · subst h1; simp [flipAt, h2]
  · subst h2; simp [flipAt, h1]
  · simp [flipAt, h1, h2]

lemma mem_outIdx_iff {n : ℕ} (O : AUSO n) (v : Cube n) (i : Fin n) :
    i ∈ outIdx O v ↔ O.orient v i = true := by
  simp [outIdx]

lemma expAux_nonneg {n : ℕ} (O : AUSO n) :
    ∀ k v, (0 : ℝ) ≤ expAux O k v
  | 0, _ => le_rfl
  | k + 1, v => by
      simp only [expAux]
      split_ifs
      · exact le_rfl
      · have hsum : (0 : ℝ) ≤ ∑ i ∈ outIdx O v, expAux O k (flipAt v i) :=
          Finset.sum_nonneg (fun i _ => expAux_nonneg O k (flipAt v i))
        positivity

lemma expAux_stable_aux {n : ℕ} (O : AUSO n) :
    ∀ m k v, 2 ^ n - 1 - O.rank v ≤ m → m ≤ k →
      expAux O k v = expAux O m v
  | 0, k, v, hm, _ => by
      have hcard : (outIdx O v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hlt := O.rank_mono v i ((mem_outIdx_iff O v i).mp hi)
        have hlt2 := O.rank_lt (flipAt v i)
        omega
      cases k with
      | zero => rfl
      | succ k' => simp [expAux, hcard]
  | m + 1, k, v, hm, hmk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [expAux]
      split_ifs with h0
      · rfl
      · congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hlt := O.rank_mono v i ((mem_outIdx_iff O v i).mp hi)
        have hlt2 := O.rank_lt (flipAt v i)
        exact expAux_stable_aux O m k' (flipAt v i) (by omega) (by omega)

lemma expAux_eq_expSteps {n : ℕ} (O : AUSO n) {k : ℕ} {v : Cube n}
    (hk : 2 ^ n - 1 - O.rank v ≤ k) :
    expAux O k v = expSteps O v := by
  unfold expSteps
  have h1 : 2 ^ n - 1 - O.rank v ≤ 2 ^ n := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hle : k ≤ 2 ^ n ∨ 2 ^ n ≤ k := le_total k (2 ^ n)
  rcases hle with h | h
  · exact (expAux_stable_aux O k (2 ^ n) v hk h).symm
  · exact expAux_stable_aux O (2 ^ n) k v h1 h

lemma expSteps_nonneg {n : ℕ} (O : AUSO n) (v : Cube n) :
    (0 : ℝ) ≤ expSteps O v :=
  expAux_nonneg O (2 ^ n) v

lemma expSteps_eq_zero_of_card_zero {n : ℕ} (O : AUSO n) {v : Cube n}
    (h0 : (outIdx O v).card = 0) :
    expSteps O v = 0 := by
  unfold expSteps
  have hpos : 0 < 2 ^ n := by positivity
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  rw [hm, expAux, if_pos h0]

lemma expSteps_bellman {n : ℕ} (O : AUSO n) {v : Cube n}
    (hne : (outIdx O v).card ≠ 0) :
    expSteps O v =
      1 + (∑ i ∈ outIdx O v, expSteps O (flipAt v i)) / ((outIdx O v).card : ℝ) := by
  have hpos : 0 < 2 ^ n := by positivity
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  change expAux O (2 ^ n) v = _
  rw [hm, expAux, if_neg hne]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hlt := O.rank_mono v i ((mem_outIdx_iff O v i).mp hi)
  have hlt2 := O.rank_lt (flipAt v i)
  have hlt3 := O.rank_lt v
  exact expAux_eq_expSteps O (k := m) (v := flipAt v i) (by omega)

lemma expSteps_le_rank_gap {n : ℕ} (O : AUSO n) :
    ∀ m v, 2 ^ n - 1 - O.rank v ≤ m → expSteps O v ≤ (m : ℝ)
  | 0, v, hm => by
      have h0 : (outIdx O v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hlt := O.rank_mono v i ((mem_outIdx_iff O v i).mp hi)
        have hlt2 := O.rank_lt (flipAt v i)
        omega
      rw [expSteps_eq_zero_of_card_zero O h0]
      simp
  | m + 1, v, hm => by
      by_cases h0 : (outIdx O v).card = 0
      · rw [expSteps_eq_zero_of_card_zero O h0]
        positivity
      · rw [expSteps_bellman O h0]
        have hpos : (0 : ℝ) < ((outIdx O v).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsum : ∑ i ∈ outIdx O v, expSteps O (flipAt v i) ≤
            ∑ _i ∈ outIdx O v, (m : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hlt := O.rank_mono v i ((mem_outIdx_iff O v i).mp hi)
          have hlt2 := O.rank_lt (flipAt v i)
          exact expSteps_le_rank_gap O m (flipAt v i) (by omega)
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hdiv : (∑ i ∈ outIdx O v, expSteps O (flipAt v i)) / ((outIdx O v).card : ℝ) ≤ m := by
          rw [div_le_iff₀ hpos]
          linarith
        push_cast
        linarith

lemma expSteps_le_pow_sub_one {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ (2 ^ n - 1 : ℕ) :=
  expSteps_le_rank_gap O (2 ^ n - 1) v (by omega)

/-! ### Global sink and Szabó–Welzl partial reversal / outmap bijection -/

def IsUSO {n : ℕ} (orient : Cube n → Fin n → Bool) : Prop :=
  (∀ v i, orient (flipAt v i) i = !(orient v i)) ∧
  (∀ p : Fin n → Option Bool, ∃! v, IsSinkIn orient p v)

lemma uso_of_auso {n : ℕ} (O : AUSO n) : IsUSO O.orient :=
  ⟨O.consistent, O.face_unique_sink⟩

def reverseCoord {n : ℕ} (orient : Cube n → Fin n → Bool) (j : Fin n) :
    Cube n → Fin n → Bool :=
  fun v i => if i = j then !(orient v i) else orient v i

lemma isUSO_reverseCoord {n : ℕ} {orient : Cube n → Fin n → Bool}
    (hU : IsUSO orient) (j : Fin n) : IsUSO (reverseCoord orient j) := by
  refine ⟨?_, ?_⟩
  · intro v i
    simp only [reverseCoord]
    split_ifs with h
    · rw [hU.1 v i]
    · exact hU.1 v i
  · intro p
    cases hpj : p j with
    | some b =>
      obtain ⟨v, hv, huniq⟩ := hU.2 p
      refine ⟨v, ?_, ?_⟩
      · refine ⟨hv.1, fun i hi => ?_⟩
        have hne : i ≠ j := by intro heq; subst heq; rw [hpj] at hi; cases hi
        simp [reverseCoord, hne, hv.2 i hi]
      · intro w hw
        apply huniq w
        refine ⟨hw.1, fun i hi => ?_⟩
        have hne : i ≠ j := by intro heq; subst heq; rw [hpj] at hi; cases hi
        have := hw.2 i hi
        simp [reverseCoord, hne] at this
        exact this
    | none =>
      let p0 : Fin n → Option Bool := Function.update p j (some false)
      let p1 : Fin n → Option Bool := Function.update p j (some true)
      obtain ⟨s0, hs0, hu0⟩ := hU.2 p0
      obtain ⟨s1, hs1, hu1⟩ := hU.2 p1
      obtain ⟨s, hs, hus⟩ := hU.2 p
      have hs0_j : s0 j = false := hs0.1 j false (by simp [p0])
      have hs1_j : s1 j = true := hs1.1 j true (by simp [p1])
      have hs0_ne_s1 : s0 ≠ s1 := by
        intro h; have := congrFun h j; rw [hs0_j, hs1_j] at this; cases this
      have sub_sink : ∀ w, IsSinkIn (reverseCoord orient j) p w ↔
          (w = s0 ∨ w = s1) ∧ orient w j = true := by
        intro w
        constructor
        · intro hw
          have hw_sub : w = s0 ∨ w = s1 := by
            cases hwb : w j
            · left
              apply hu0 w
              refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
              · by_cases hij : i = j
                · subst hij; simp [p0] at hib; subst hib; exact hwb
                · simp [p0, hij] at hib; exact hw.1 i b hib
              · have hij : i ≠ j := by intro h; subst h; simp [p0] at hi
                simp [p0, hij] at hi
                have := hw.2 i hi
                simp [reverseCoord, hij] at this
                exact this
            · right
              apply hu1 w
              refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
              · by_cases hij : i = j
                · subst hij; simp [p1] at hib; subst hib; exact hwb
                · simp [p1, hij] at hib; exact hw.1 i b hib
              · have hij : i ≠ j := by intro h; subst h; simp [p1] at hi
                simp [p1, hij] at hi
                have := hw.2 i hi
                simp [reverseCoord, hij] at this
                exact this
          have hwj := hw.2 j hpj
          simp [reverseCoord] at hwj
          exact ⟨hw_sub, hwj⟩
        · rintro ⟨rfl | rfl, htrue⟩
          · refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
            · have hij : i ≠ j := by intro h; subst h; rw [hpj] at hib; cases hib
              exact hs0.1 i b (by simp [p0, hij, hib])
            · by_cases hij : i = j
              · subst hij; simp [reverseCoord, htrue]
              · simp [reverseCoord, hij, hs0.2 i (by simp [p0, hij, hi])]
          · refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
            · have hij : i ≠ j := by intro h; subst h; rw [hpj] at hib; cases hib
              exact hs1.1 i b (by simp [p1, hij, hib])
            · by_cases hij : i = j
              · subst hij; simp [reverseCoord, htrue]
              · simp [reverseCoord, hij, hs1.2 i (by simp [p1, hij, hi])]
      -- Show exactly one of s0, s1 has orient _ j = true
      have hs_eq : s = s0 ∨ s = s1 := by
        cases hsb : s j
        · left
          apply hu0 s
          refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
          · by_cases hij : i = j
            · subst hij; simp [p0] at hib; subst hib; exact hsb
            · simp [p0, hij] at hib; exact hs.1 i b hib
          · have hij : i ≠ j := by intro h; subst h; simp [p0] at hi
            simp [p0, hij] at hi; exact hs.2 i hi
        · right
          apply hu1 s
          refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
          · by_cases hij : i = j
            · subst hij; simp [p1] at hib; subst hib; exact hsb
            · simp [p1, hij] at hib; exact hs.1 i b hib
          · have hij : i ≠ j := by intro h; subst h; simp [p1] at hi
            simp [p1, hij] at hi; exact hs.2 i hi
      have s0_or_s1_sink : ∀ w, (w = s0 ∨ w = s1) → orient w j = false → w = s := by
        intro w hw hfalse
        apply hus w
        rcases hw with rfl | rfl
        · refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
          · have hij : i ≠ j := by intro h; subst h; rw [hpj] at hib; cases hib
            exact hs0.1 i b (by simp [p0, hij, hib])
          · by_cases hij : i = j
            · subst hij; exact hfalse
            · exact hs0.2 i (by simp [p0, hij, hi])
        · refine ⟨fun i b hib => ?_, fun i hi => ?_⟩
          · have hij : i ≠ j := by intro h; subst h; rw [hpj] at hib; cases hib
            exact hs1.1 i b (by simp [p1, hij, hib])
          · by_cases hij : i = j
            · subst hij; exact hfalse
            · exact hs1.2 i (by simp [p1, hij, hi])
      rcases hs_eq with hss0 | hss1
      · -- s = s0, so orient s0 j = false, and orient s1 j must be true
        have h0f : orient s0 j = false := hss0 ▸ hs.2 j hpj
        have h1t : orient s1 j = true := by
          cases h1 : orient s1 j with
          | true => rfl
          | false =>
            have h1s := s0_or_s1_sink s1 (Or.inr rfl) h1
            exact absurd (h1s.trans hss0).symm hs0_ne_s1
        refine ⟨s1, (sub_sink s1).mpr ⟨Or.inr rfl, h1t⟩, fun w hw => ?_⟩
        obtain ⟨rfl | rfl, hwt⟩ := (sub_sink w).mp hw
        · rw [h0f] at hwt; cases hwt
        · rfl
      · -- s = s1, so orient s1 j = false, and orient s0 j must be true
        have h1f : orient s1 j = false := hss1 ▸ hs.2 j hpj
        have h0t : orient s0 j = true := by
          cases h0 : orient s0 j with
          | true => rfl
          | false =>
            have h0s := s0_or_s1_sink s0 (Or.inl rfl) h0
            exact absurd (h0s.trans hss1) hs0_ne_s1
        refine ⟨s0, (sub_sink s0).mpr ⟨Or.inl rfl, h0t⟩, fun w hw => ?_⟩
        obtain ⟨rfl | rfl, hwt⟩ := (sub_sink w).mp hw
        · rfl
        · rw [h1f] at hwt; cases hwt

def reverseSet {n : ℕ} (orient : Cube n → Fin n → Bool) (S : Finset (Fin n)) :
    Cube n → Fin n → Bool :=
  fun v i => if i ∈ S then !(orient v i) else orient v i

lemma isUSO_reverseSet {n : ℕ} {orient : Cube n → Fin n → Bool}
    (hU : IsUSO orient) (S : Finset (Fin n)) : IsUSO (reverseSet orient S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    convert hU using 1
    funext v i; simp [reverseSet]
  | insert j S hj ih =>
    have hstep := isUSO_reverseCoord ih j
    convert hstep using 1
    funext v i
    by_cases hij : i = j
    · subst hij; simp [reverseSet, reverseCoord, hj]
    · simp [reverseSet, reverseCoord, hij]

lemma outIdx_bijective {n : ℕ} (O : AUSO n) :
    Function.Bijective (outIdx O) := by
  classical
  have huniq : ∀ S : Finset (Fin n), ∃! v : Cube n, outIdx O v = S := by
    intro S
    obtain ⟨v, hv, hu⟩ := (isUSO_reverseSet (uso_of_auso O) S).2 (fun _ => none)
    have hiff : ∀ w, IsSinkIn (reverseSet O.orient S) (fun _ => none) w ↔ outIdx O w = S := by
      intro w
      constructor
      · intro hw
        ext i
        rw [mem_outIdx_iff]
        have hi := hw.2 i rfl
        simp only [reverseSet] at hi
        by_cases h : i ∈ S
        · simp [h] at hi
          exact ⟨fun _ => h, fun _ => hi⟩
        · simp [h] at hi
          exact ⟨fun ht => (by rw [hi] at ht; cases ht), fun h' => absurd h' h⟩
      · intro heq
        refine ⟨fun i b h => (by cases h), fun i _ => ?_⟩
        simp only [reverseSet]
        by_cases h : i ∈ S
        · have ht : O.orient w i = true := (mem_outIdx_iff O w i).mp (heq.symm ▸ h)
          simp [h, ht]
        · have hf : O.orient w i = false := by
            cases ho : O.orient w i with
            | false => rfl
            | true => exact absurd (heq ▸ (mem_outIdx_iff O w i).mpr ho) h
          simp [h, hf]
    exact ⟨v, (hiff v).mp hv, fun w hw => hu w ((hiff w).mpr hw)⟩
  refine ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨w, _, hu⟩ := huniq (outIdx O v)
    exact (hu u huv).trans (hu v rfl).symm
  · intro S
    obtain ⟨v, hv, _⟩ := huniq S
    exact ⟨v, hv⟩

lemma card_deg_eq_choose {n : ℕ} (O : AUSO n) (d : ℕ) :
    (Finset.univ.filter (fun v : Cube n => (outIdx O v).card = d)).card = n.choose d := by
  classical
  let e : Cube n ≃ Finset (Fin n) := Equiv.ofBijective (outIdx O) (outIdx_bijective O)
  have h1 : (Finset.univ.filter (fun v : Cube n => (outIdx O v).card = d)).card =
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = d)).card := by
    apply Finset.card_bij (fun v _ => outIdx O v)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    · intro u _ v _ huv
      exact (outIdx_bijective O).1 huv
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨v, hv⟩ := (outIdx_bijective O).2 S
      exact ⟨v, by simp [hv, hS], hv⟩
  rw [h1]
  have h2 : Finset.univ.filter (fun S : Finset (Fin n) => S.card = d) =
      (Finset.univ : Finset (Fin n)).powersetCard d := by
    ext S; simp [Finset.mem_powersetCard]
  rw [h2, Finset.card_powersetCard, Finset.card_fin]

noncomputable def globalSink {n : ℕ} (O : AUSO n) : Cube n :=
  Classical.choose ((outIdx_bijective O).2 ∅)

lemma outIdx_globalSink {n : ℕ} (O : AUSO n) :
    outIdx O (globalSink O) = ∅ :=
  Classical.choose_spec ((outIdx_bijective O).2 ∅)

lemma outIdx_eq_empty_iff {n : ℕ} (O : AUSO n) (v : Cube n) :
    outIdx O v = ∅ ↔ v = globalSink O := by
  constructor
  · intro h
    exact (outIdx_bijective O).1 (h.trans (outIdx_globalSink O).symm)
  · rintro rfl; exact outIdx_globalSink O

lemma card_outIdx_eq_zero_iff {n : ℕ} (O : AUSO n) (v : Cube n) :
    (outIdx O v).card = 0 ↔ v = globalSink O := by
  rw [Finset.card_eq_zero, outIdx_eq_empty_iff]

/-! ### Hypercube parity and bijective topological rank -/

def parity {n : ℕ} (v : Cube n) : Bool :=
  (Finset.univ.filter (fun i : Fin n => v i = true)).card % 2 == 1

lemma parity_flipAt {n : ℕ} (v : Cube n) (i : Fin n) :
    parity (flipAt v i) = !(parity v) := by
  classical
  unfold parity
  let S := Finset.univ.filter (fun j : Fin n => v j = true)
  let S' := Finset.univ.filter (fun j : Fin n => flipAt v i j = true)
  have hcard : S'.card = if v i = true then S.card - 1 else S.card + 1 := by
    cases hvi : v i
    · have hS' : S' = insert i S := by
        ext j
        by_cases hij : j = i
        · subst hij; simp [S, S', flipAt, hvi]
        · dsimp only [S, S']
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
          simp [hij, flipAt_ne_coord v hij]
      have hiS : i ∉ S := by simp [S, hvi]
      simp [hS', Finset.card_insert_of_notMem hiS]
    · have hS : S = insert i S' := by
        ext j
        by_cases hij : j = i
        · subst hij; simp [S, S', flipAt, hvi]
        · dsimp only [S, S']
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
          simp [hij, flipAt_ne_coord v hij]
      have hiS' : i ∉ S' := by simp [S', flipAt, hvi]
      have := Finset.card_insert_of_notMem hiS'
      rw [← hS] at this
      simp [this]
  cases hvi : v i
  · simp only [hvi, Bool.false_eq_true, ↓reduceIte] at hcard
    change (S'.card % 2 == 1) = !(S.card % 2 == 1)
    rw [hcard]
    rcases Nat.mod_two_eq_zero_or_one S.card with hm | hm <;> simp [Nat.add_mod, hm]
  · simp only [hvi, ↓reduceIte] at hcard
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, by simp [S, hvi]⟩
    change (S'.card % 2 == 1) = !(S.card % 2 == 1)
    rw [hcard]
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    rcases Nat.mod_two_eq_zero_or_one m with hm' | hm' <;> simp [Nat.add_mod, hm']

lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

/-- A bijective topological ordering `topoEquiv O : Fin (2 ^ n) ≃ Cube n`
sorted by increasing `O.rank`. -/
noncomputable def topoEquiv {n : ℕ} (O : AUSO n) : Fin (2 ^ n) ≃ Cube n := by
  classical
  let e0 : Cube n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (card_cube n)
  let key : Cube n → ℕ := fun v => O.rank v * 2 ^ n + (e0 v).val
  have hkey_inj : Function.Injective key := by
    intro u v huv
    have hmod : (e0 u).val = (e0 v).val := by
      have := congrArg (· % 2 ^ n) huv
      simp only [key, Nat.mul_add_mod_self_right] at this
      rwa [Nat.mod_eq_of_lt (e0 u).isLt, Nat.mod_eq_of_lt (e0 v).isLt] at this
    exact e0.injective (Fin.ext hmod)
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, card_cube]
  let iso := S.orderIsoOfFin hScard
  refine Equiv.ofBijective (fun k : Fin (2 ^ n) =>
    Classical.choose (Finset.mem_image.mp (iso k).2)) ?_
  have hspec : ∀ k, key (Classical.choose (Finset.mem_image.mp (iso k).2)) = (iso k).1 :=
    fun k => (Classical.choose_spec (Finset.mem_image.mp (iso k).2)).2
  constructor
  · intro a b hab
    dsimp only at hab
    have h1 : (iso a).1 = (iso b).1 := by rw [← hspec a, ← hspec b, hab]
    exact iso.injective (Subtype.ext h1)
  · intro v
    have hvS : key v ∈ S := Finset.mem_image_of_mem key (Finset.mem_univ v)
    refine ⟨iso.symm ⟨key v, hvS⟩, ?_⟩
    apply hkey_inj
    rw [hspec]
    simp

noncomputable def topoRank {n : ℕ} (O : AUSO n) (v : Cube n) : Fin (2 ^ n) :=
  (topoEquiv O).symm v

lemma topoRank_lt_of_orient {n : ℕ} (O : AUSO n) {v : Cube n} {i : Fin n}
    (h : O.orient v i = true) :
    (topoRank O v : ℕ) < (topoRank O (flipAt v i) : ℕ) := by
  classical
  -- Unpack the key monotonicity of topoEquiv
  let e0 : Cube n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (card_cube n)
  let key : Cube n → ℕ := fun u => O.rank u * 2 ^ n + (e0 u).val
  have hkey_inj : Function.Injective key := by
    intro u w huw
    have hmod : (e0 u).val = (e0 w).val := by
      have := congrArg (· % 2 ^ n) huw
      simp only [key, Nat.mul_add_mod_self_right] at this
      rwa [Nat.mod_eq_of_lt (e0 u).isLt, Nat.mod_eq_of_lt (e0 w).isLt] at this
    exact e0.injective (Fin.ext hmod)
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, card_cube]
  let iso := S.orderIsoOfFin hScard
  have hkey_eq : ∀ k : Fin (2 ^ n), key (topoEquiv O k) = (iso k).1 := by
    intro k
    exact (Classical.choose_spec (Finset.mem_image.mp (iso k).2)).2
  have hlt_key : key v < key (flipAt v i) := by
    have hr := O.rank_mono v i h
    have h1 := (e0 v).isLt
    have h2 := (e0 (flipAt v i)).isLt
    dsimp only [key]
    have hmul : O.rank v * 2 ^ n + 2 ^ n ≤ O.rank (flipAt v i) * 2 ^ n := by
      have := Nat.mul_le_mul_right (2 ^ n) hr
      rwa [Nat.succ_mul] at this
    omega
  have h1 : (iso (topoRank O v)).1 < (iso (topoRank O (flipAt v i))).1 := by
    rw [← hkey_eq, ← hkey_eq]
    simp only [topoRank, Equiv.apply_symm_apply]
    exact hlt_key
  exact Fin.lt_def.mp ((iso.lt_iff_lt).mp (Subtype.mk_lt_mk.mpr h1))

lemma topoRank_globalSink {n : ℕ} (O : AUSO n) :
    (topoRank O (globalSink O) : ℕ) = 2 ^ n - 1 := by
  -- Every vertex v != globalSink has an out-neighbor of strictly larger topoRank,
  -- so the vertex of maximum topoRank must be globalSink.
  have hpos : 0 < 2 ^ n := by positivity
  let vmax := topoEquiv O ⟨2 ^ n - 1, by omega⟩
  have hvmax_rank : (topoRank O vmax : ℕ) = 2 ^ n - 1 := by
    simp [topoRank, vmax]
  have hvmax_sink : vmax = globalSink O := by
    rw [← card_outIdx_eq_zero_iff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hlt := topoRank_lt_of_orient O ((mem_outIdx_iff O vmax i).mp hi)
    have hbound := (topoRank O (flipAt vmax i)).isLt
    omega
  rw [← hvmax_sink, hvmax_rank]

end SuffixAUSO

-- Overlapping suffixes, finite large-dimension bound and walk connection by @jamesl34j.
-- Uses EdgeEntropy results by @tgg6956g2z-bot as credited below.

open Finset Real

namespace SuffixRows
noncomputable section

def c (x : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 1 else x j

def b (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | i+1, j => (if j = i+1 then 1 else b x i j) / (1 + x (i+1))

def u (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (i+1), c x j * b x i j * (-log (b x i j))

private theorem sum_div (s : Finset ℕ) (f : ℕ → ℝ) (y : ℝ) :
    (∑ i ∈ s, f i) / y = ∑ i ∈ s, f i / y := by
  simp only [div_eq_mul_inv, sum_mul]

theorem positiveDen {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ℕ) : 0 < 1 + x i := by
  exact add_pos_of_pos_of_nonneg one_pos (hx i)

theorem nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i j : ℕ) : 0 ≤ b x i j := by
  induction i with
  | zero => simp [b]; split <;> simp
  | succ i ih =>
    rw [b]
    exact div_nonneg (by split <;> simp [ih]) (positiveDen hx _).le

theorem row {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ℕ) : ∑ j ∈ range (i+1), c x j * b x i j = 1 := by
  induction i with
  | zero => simp [c,b]
  | succ i ih =>
    rw [sum_range_succ]
    have old : ∑ j ∈ range (i+1), c x j * b x (i+1) j =
        (∑ j ∈ range (i+1), c x j * b x i j) / (1+x (i+1)) := by
      rw [sum_div]
      apply sum_congr rfl
      intro j hj
      rw [b, if_neg (mem_range.mp hj).ne, mul_div_assoc]
    rw [old, ih, b, if_pos rfl]
    simp only [c, Nat.succ_ne_zero, if_false]
    have hp := (positiveDen hx (i+1)).ne'
    field_simp

theorem birth {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i j : ℕ) : b x (i+1) j * (1+x (i+1)) =
    b x i j + (if j=i+1 then 1 else 0) := by
  have past : ∀ n : ℕ, n < j → b x n j = 0 := by
    intro n
    induction n with
    | zero =>
      intro h
      simp [b, Nat.ne_of_gt h]
    | succ n ih =>
      intro h
      rw [b, if_neg (Nat.ne_of_gt h), ih (by omega), zero_div]
  rw [b, div_mul_cancel₀ _ (positiveDen hx _).ne']
  by_cases e : j=i+1
  · subst j
    simp [past i (by omega)]
  · simp [e]

theorem entropy_step {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ℕ) :
    u x (i+1) = u x i / (1+x (i+1)) + log (1+x (i+1)) := by
  have splitTerm : ∀ j : ℕ, j < i+1 →
      c x j * b x (i+1) j * (-log (b x (i+1) j)) =
      c x j * b x i j * (-log (b x i j)) / (1+x (i+1)) +
      c x j * b x (i+1) j * log (1+x (i+1)) := by
    intro j hj
    rw [b, if_neg hj.ne]
    by_cases e : b x i j = 0
    · simp [e]
    · rw [log_div e (positiveDen hx _).ne']
      ring
  have newTerm : -log (b x (i+1) (i+1)) = log (1+x (i+1)) := by
    rw [b, if_pos rfl, one_div, log_inv, neg_neg]
  have hrow := row hx (i+1)
  rw [sum_range_succ] at hrow
  unfold u
  rw [sum_range_succ, newTerm]
  have eq := sum_congr (s₁ := range (i+1)) rfl (fun j hj => splitTerm j (mem_range.mp hj))
  rw [eq, sum_add_distrib, ← sum_div, ← sum_mul, add_assoc, ← add_mul, hrow, one_mul]

def prefixCost (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, log (1 + x (i+1))

theorem ratio {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i k j : ℕ) (hik : i ≤ k) (hji : j ≤ i) (hne : b x i j ≠ 0) :
    b x k j ≠ 0 ∧ log (b x i j) - log (b x k j) = prefixCost x k - prefixCost x i := by
  induction k, hik using Nat.le_induction with
  | base => simp [hne]
  | succ k hik ih =>
    rw [b, if_neg (show j ≠ k+1 by omega)]
    refine ⟨div_ne_zero ih.1 (positiveDen hx _).ne', ?_⟩
    rw [log_div ih.1 (positiveDen hx _).ne']
    have step : prefixCost x (k+1) = prefixCost x k + log (1+x (k+1)) := by
      unfold prefixCost
      rw [sum_range_succ]
    rw [step]
    linarith only [ih.2]

theorem edge_cost {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i k : ℕ) (hik : i ≤ k) (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    ∑ j ∈ range (i+1), c x j * b x i j * log ((a*b x i j)/(d*b x k j)) =
    (log a - prefixCost x i) - (log d - prefixCost x k) := by
  let y := (log a - prefixCost x i) - (log d - prefixCost x k)
  calc
    _ = ∑ j ∈ range (i+1), c x j * b x i j * y := by
      apply sum_congr rfl
      intro j hj
      by_cases h : b x i j = 0
      · simp [h]
      have H := ratio hx i k j hik (Nat.le_of_lt_succ (mem_range.mp hj)) h
      rw [log_div (mul_ne_zero ha h) (mul_ne_zero hd H.1), log_mul ha h, log_mul hd H.1]
      congr 1
      unfold y
      linarith only [H.2]
    _ = _ := by rw [← sum_mul, row hx, one_mul]

end
end SuffixRows

namespace SuffixConstants
open Real Set Finset
noncomputable section

private def gap (x : ℝ) :=
  2*x/(2+x) + x^3/(6*(1+x)*(2+x)) - log (1+x)

private theorem gap_deriv (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt gap (x^4 / (6*(1+x)^2*(2+x)^2)) x := by
  have f := hasDerivAt_id' x
  have g := f.const_add (1:ℝ)
  have h := f.const_add (2:ℝ)
  have a := (f.const_mul (2:ℝ)).div h (by positivity : (2:ℝ)+x ≠ 0)
  have b := (f.pow 3).div ((g.const_mul (6:ℝ)).mul h)
    (by positivity : (6:ℝ)*(1+x)*(2+x) ≠ 0)
  have H := (a.add b).sub (g.log (by positivity : (1:ℝ)+x ≠ 0))
  apply HasDerivAt.congr_deriv H
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

theorem log_cost (x : ℝ) (hx : 0 ≤ x) :
    (2+x)*log (1+x) ≤ 2*x + x^3/(6*(1+x)) := by
  have hd : DifferentiableOn ℝ gap (Ici 0) := fun t ht =>
    (gap_deriv t ht).differentiableAt.differentiableWithinAt
  have mono : MonotoneOn gap (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(gap_deriv t ht').deriv]
    positivity
  have he := mono (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx
  have hzero : gap 0 = 0 := by norm_num [gap]
  rw [hzero] at he
  unfold gap at he
  apply le_trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp he) (by positivity : (0:ℝ) ≤ 2+x))
  apply le_of_eq
  field_simp

end
end SuffixConstants

namespace SuffixTransport
open Finset Real SuffixRows
noncomputable section

theorem off {x : ℕ → ℝ} (i j : ℕ) (h : i < j) : b x i j = 0 := by
  induction i with
  | zero => simp [b, Nat.ne_of_gt h]
  | succ i ih => rw [b, if_neg (Nat.ne_of_gt h), ih (by omega), zero_div]

theorem extend {x : ℕ → ℝ} {i m : ℕ} (hi : i ≤ m) (f : ℕ → ℝ) :
    ∑ j ∈ range (m+1), c x j * b x i j * f j =
    ∑ j ∈ range (i+1), c x j * b x i j * f j := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hi))
  intro j _ hj
  have lt : i < j := by simp only [mem_range] at hj; omega
  simp [off (x := x) i j lt]

theorem rowFull {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {i m : ℕ} (hi : i ≤ m) :
    ∑ j ∈ range (m+1), c x j * b x i j = 1 := by
  simpa using (extend (x := x) hi (fun _ => 1)).trans (by simpa using row hx i)

def drift {E : Type} [Fintype E] (x w : ℕ → ℝ) (p q : E → ℕ) (j : ℕ) :=
  ∑ e, w (p e)*b x (p e) j * log ((w (p e)*b x (p e) j)/(w (q e)*b x (q e) j))

theorem transport_exact {E : Type} [Fintype E] (m s : ℕ) (x w : ℕ → ℝ) (p q : E → ℕ)
    (hx : ∀ i, 0 ≤ x i) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m) :
    ∑ j ∈ range (m+1), c x j * drift x w p q j = prefixCost x m - (prefixCost x s - log (w s)) := by
  let f := fun i => log (w i) - prefixCost x i
  have he : ∀ e : E,
      ∑ j ∈ range (m+1), c x j * (w (p e)*b x (p e) j *
        log ((w (p e)*b x (p e) j)/(w (q e)*b x (q e) j))) =
        w (p e) * (f (p e) - f (q e)) := by
    intro e
    by_cases hz : w (p e) = 0
    · simp [hz]
    let g := fun j => log ((w (p e)*b x (p e) j)/(w (q e)*b x (q e) j))
    calc
      _ = w (p e) * ∑ j ∈ range (m+1), c x j * b x (p e) j * g j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp [g]
        ring
      _ = _ := by
        rw [extend (x := x) (hp e) g]
        exact congrArg (fun r => w (p e) * r)
          (edge_cost hx (p e) (q e) (ho e) _ _ hz (reach e hz))
  unfold drift
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [he]
  rw [balance f]
  dsimp [f]
  rw [sink, log_one]
  ring

end
end SuffixTransport

namespace SuffixFlow
open Finset Real SuffixRows SuffixTransport SuffixConstants
noncomputable section

def steps {E : Type} [Fintype E] (x w : ℕ → ℝ) (p : E → ℕ) (j : ℕ) :=
  ∑ e, w (p e) * b x (p e) j

end
end SuffixFlow

-- Source: Left to Solve desk note #7388 by @tgg6956g2z-bot
open Real

namespace EdgeEntropy
open Set
noncomputable section

def h (a b : ℝ) := (a+b)*log (a+b) - a*log a - b*log b

private def g (t : ℝ) := t * (log (1+t) - log t)
private def f (t : ℝ) := h 1 t - (2+log t)*log 2

private theorem dg {t : ℝ} (ht : 0 < t) :
    HasDerivAt g (log (1+t) - log t + t * (1 / (1+t) - t⁻¹)) t := by
  have h1 := (((hasDerivAt_id' t).const_add 1).log (by dsimp; linarith : 1+t ≠ 0))
  rw [← one_mul (log (1+t) - log t)]
  exact (hasDerivAt_id' t).mul (h1.sub (hasDerivAt_log ht.ne'))

private theorem gm : MonotoneOn g (Ioi 0) := by
  have hd : DifferentiableOn ℝ g (Ioi 0) :=
    fun _ ht => (dg ht).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hd.continuousOn
    (hd.mono interior_subset) ?_
  intro t ht
  have hp : 0 < t := interior_subset ht
  rw [(dg hp).deriv]
  have h1 : 0 < 1+t := by linarith
  have k := one_sub_inv_le_log_of_pos (div_pos h1 hp)
  rw [log_div h1.ne' hp.ne', inv_div] at k
  field_simp at k ⊢
  linarith

private theorem df {t : ℝ} (ht : 0 < t) :
    HasDerivAt f ((g t - log 2)/t) t := by
  have h1 := (hasDerivAt_id' t).const_add 1
  have h2 := hasDerivAt_log ht.ne'
  have H := (((h1.mul (h1.log (by dsimp; linarith : 1+t ≠ 0))).sub_const (1*log 1)).sub
    ((hasDerivAt_id' t).mul h2)).sub ((h2.const_add 2).mul_const (log 2))
  apply HasDerivAt.congr_deriv H
  unfold g
  field_simp
  ring

private theorem f_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  have h1 : (0:ℝ) < 1 := by norm_num
  have hg : g 1 = log 2 := by norm_num [g]
  have hf : f 1 = 0 := by norm_num [f,h]
  have hd : DifferentiableOn ℝ f (Ioi 0) :=
    fun _ hx => (df hx).differentiableAt.differentiableWithinAt
  rw [← hf]
  rcases le_total t 1 with hle | hle
  · have hd' := hd.mono (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1)
    have hanti : AntitoneOn f (Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hd'.continuousOn
        (hd'.mono interior_subset) ?_
      intro x hx
      have h' : x ∈ Ioc (0:ℝ) 1 := interior_subset hx
      rw [(df h'.1).deriv, ← hg]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gm h'.1 h1 h'.2)) h'.1.le
    exact hanti ⟨ht,hle⟩ ⟨h1,le_rfl⟩ hle
  · have hd' := hd.mono (show Ici (1:ℝ) ⊆ Ioi 0 from fun _ hx => lt_of_lt_of_le h1 hx)
    have hmono : MonotoneOn f (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd'.continuousOn
        (hd'.mono interior_subset) ?_
      intro x hx
      have h' : 1 ≤ x := interior_subset hx
      have hx' := h1.trans_le h'
      rw [(df hx').deriv, ← hg]
      exact div_nonneg (sub_nonneg.mpr (gm h1 hx' h')) hx'.le
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hle) hle

theorem entropy_edge (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (2*a - a*log (a/b))*log 2 ≤ h a b := by
  have H := mul_nonneg ha.le (f_nonneg (div_pos hb ha))
  unfold f h at H
  rw [show (1:ℝ)+b/a=(a+b)/a by field_simp, log_div (by positivity) ha.ne',
      log_div hb.ne' ha.ne', log_one] at H
  unfold h
  rw [log_div ha.ne' hb.ne']
  field_simp at H
  linarith

end
end EdgeEntropy

-- Source: Left to Solve desk note #7391 by @tgg6956g2z-bot
open Real Finset
namespace EdgeEntropy
noncomputable section

theorem log_sum {ι : Type} [Fintype ι] (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (hs : ∀ i, 0 < w i → 0 < z i) :
    ∑ i, w i * (log (z i) - log (w i)) ≤
    (∑ i, w i) * (log (∑ i, z i) - log (∑ i, w i)) := by
  by_cases h0 : ∀ i, w i = 0
  · simp [h0]
  obtain ⟨j,hj⟩ := not_forall.mp h0
  have hj' := lt_of_le_of_ne (hw j) (Ne.symm hj)
  let W := ∑ i, w i
  let Z := ∑ i, z i
  have hW : 0 < W := sum_pos' (fun i _ => hw i) ⟨j, mem_univ j, hj'⟩
  have hZ : 0 < Z := sum_pos' (fun i _ => hz i) ⟨j, mem_univ j, hs j hj'⟩
  have hsingle (i : ι) : w i * (log (z i) - log (w i)) ≤
      w i * (log Z - log W) + z i * (W / Z) - w i := by
    rcases (hw i).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul, zero_add, sub_zero]
      exact mul_nonneg (hz i) (by positivity)
    have hi := hs i h
    have aux := log_le_sub_one_of_pos (div_pos (mul_pos hi hW) (mul_pos h hZ))
    rw [log_div (by positivity) (by positivity), log_mul hi.ne' hW.ne',
      log_mul h.ne' hZ.ne'] at aux
    have H := mul_le_mul_of_nonneg_left aux h.le
    rw [mul_sub, mul_sub, show w i * (z i * W / (w i * Z)) = z i * (W / Z) by field_simp] at H
    linarith
  refine le_trans (sum_le_sum (fun i _ => hsingle i)) ?_
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
  change W * _ + Z * (W / Z) - W ≤ W * (log Z - log W)
  rw [show Z * (W / Z) = W by field_simp]
  exact le_of_eq (by ring)

theorem merge {ι : Type} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, h (a i) (b i) ≤ h (∑ i, a i) (∑ i, b i) := by
  let z := fun i => a i + b i
  have hz : ∀ i, 0 ≤ z i := fun i => add_nonneg (ha i) (hb i)
  have A := log_sum a z ha hz (fun i hi => add_pos_of_pos_of_nonneg hi (hb i))
  have B := log_sum b z hb hz (fun i hi => add_pos_of_nonneg_of_pos (ha i) hi)
  calc
    _ = ∑ i, (a i * (log (z i) - log (a i)) + b i * (log (z i) - log (b i))) := by
      apply sum_congr rfl
      intro i _
      unfold h z
      ring
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine le_trans (add_le_add A B) ?_
      unfold z h
      rw [sum_add_distrib]
      exact le_of_eq (by ring)

abbrev Cube (n : ℕ) := Fin n → Bool

def side {n : ℕ} (w : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) : ℝ :=
  w (Fin.cons (α := fun _ => Bool) b x)

theorem split_sum {n : ℕ} (w : Cube (n+1) → ℝ) :
    ∑ x, w x = (∑ x, side w true x) + ∑ x, side w false x := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← Equiv.sum_comp e w, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

def cubeEdges : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, w => cubeEdges n (side w true) + cubeEdges n (side w false) +
    ∑ x, h (side w true x) (side w false x)

theorem cube_entropy (n : ℕ) (w : Cube n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    cubeEdges n w ≤ (∑ x, w x) * log (∑ x, w x) - ∑ x, w x * log (w x) := by
  induction n with
  | zero => simp [cubeEdges, Cube]
  | succ n ih =>
    have hs (b : Bool) : ∀ x, 0 ≤ side w b x := fun x => hw _
    have H := add_le_add (add_le_add (ih _ (hs true)) (ih _ (hs false)))
      (merge _ _ (hs true) (hs false))
    rw [cubeEdges, split_sum w, split_sum (fun x => w x * log (w x))]
    refine le_trans H ?_
    unfold h side
    exact le_of_eq (by ring)

theorem cube_gibbs {n : ℕ} (w z : Cube n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, 0 < w i → 0 < z i) :
    cubeEdges n w ≤ (∑ i, w i) * log (∑ i, z i) - ∑ i, w i * log (z i) := by
  have H := log_sum w z hw hz hs
  simp_rw [mul_sub, sum_sub_distrib] at H
  linarith only [H, cube_entropy n w hw]
end
end EdgeEntropy

namespace OrderedWalk
open Finset Real
noncomputable section

private theorem sum_div_custom {E : Type} (s : Finset E) (f : E → ℝ) (y : ℝ) :
    (∑ i ∈ s, f i) / y = ∑ i ∈ s, f i / y := by
  simp only [div_eq_mul_inv, sum_mul]

def out {E : Type} [Fintype E] (p : E → ℕ) (s : ℕ) := univ.filter (fun e => p e = s)

def Good {E : Type} [Fintype E] (p q : E → ℕ) (m s : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ (∀ i, i < s → w i = 0) ∧
  0 < w s ∧ w m = 1 ∧
  ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m

theorem exists_flow {E : Type} [Fintype E] (p q : E → ℕ) (m : ℕ)
    (order : ∀ e, p e < q e) (endpt : ∀ e, q e ≤ m)
    (live : ∀ i, 1 ≤ i → i < m → (out p i).Nonempty)
    (s : ℕ) (hs : 1 ≤ s) (hm : s ≤ m) : ∃ w, Good p q m s w := by
  classical
  suffices aux : ∀ k i : ℕ, 1 ≤ i → i ≤ m → m-i ≤ k → ∃ w, Good p q m i w from
    aux (m-s) s hs hm le_rfl
  have last : ∃ w, Good p q m m w := by
    refine ⟨fun i => if i=m then 1 else 0, ?_, ?_, ?_, by simp, by simp, ?_⟩
    · intro i; dsimp only; split <;> norm_num
    · intro i; dsimp only; split <;> norm_num
    · intro i hi; simp [hi.ne]
    · intro f
      have he : ∀ e, p e ≠ m := fun e => (lt_of_lt_of_le (order e) (endpt e)).ne
      simp [he]
  intro k
  induction k with
  | zero =>
    intro i hi hle hk
    have h : i = m := by omega
    exact h.symm ▸ last
  | succ k ih =>
    intro i hi hle hk
    by_cases h : i = m
    · subst i; exact last
    have hl : i < m := by omega
    let A := out p i
    have hA : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (live i hi hl))
    have hq : ∀ e ∈ A, i < q e := by
      intro e he
      exact (mem_filter.mp he).2 ▸ order e
    have ex : ∀ e : E, ∃ g, e ∈ A → Good p q m (q e) g := by
      intro e
      by_cases he : e ∈ A
      · have he' := hq e he
        obtain ⟨g,hg⟩ := ih (q e) (by omega) (endpt e) (by omega)
        exact ⟨g,fun _ => hg⟩
      · exact ⟨fun _ => 0,fun t => (he t).elim⟩
    choose g hg using ex
    let w := fun a : ℕ => ((if a=i then 1 else 0) + ∑ e ∈ A, g e a) / (A.card : ℝ)
    have hz : ∀ a, a ≤ i → (∑ e ∈ A, g e a) = 0 := by
      intro a ha
      exact sum_eq_zero fun e he => (hg e he).2.2.1 a (lt_of_le_of_lt ha (hq e he))
    refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      exact div_nonneg (add_nonneg (by split <;> norm_num)
        (sum_nonneg fun e he => (hg e he).1 a)) hA.le
    · intro a
      unfold w
      rw [div_le_iff₀ hA, one_mul]
      by_cases ha : a=i
      · subst a
        rw [if_pos rfl, hz i le_rfl, add_zero]
        exact_mod_cast (show 1 ≤ A.card from card_pos.mpr (live i hi hl))
      · rw [if_neg ha, zero_add]
        simpa using (sum_le_sum (s := A) fun e he => (hg e he).2.1 a)
    · intro a ha
      simp [w, ha.ne, hz a ha.le]
    · simp only [w, hz i le_rfl, add_zero]
      exact div_pos one_pos hA
    · unfold w
      have hm' : ∑ e ∈ A, g e m = ∑ _e ∈ A, (1:ℝ) :=
        sum_congr rfl fun e he => (hg e he).2.2.2.2.1
      simp [hl.ne',hm',hA.ne']
    · intro f
      let y := fun e => f (p e) - f (q e)
      have hsum : ∑ e, ((if p e=i then (1:ℝ) else 0) * y e) =
          ∑ e ∈ A, (f i - f (q e)) := by
        simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
        apply sum_congr rfl
        intro e he
        unfold y
        rw [(mem_filter.mp he).2]
      have hrest : ∑ e, (∑ a ∈ A, g a (p e)) * y e =
          ∑ a ∈ A, (f (q a) - f m) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun a ha => (hg a ha).2.2.2.2.2 f
      have htotal : ∑ e, w (p e)*y e = f i - f m := by
        unfold w
        simp_rw [div_mul_eq_mul_div, add_mul, ← sum_div_custom]
        rw [sum_add_distrib, hsum, hrest, ← sum_add_distrib]
        simp [sum_const]
        rw [← mul_sub, mul_div_cancel_left₀ _ hA.ne']
      exact htotal
theorem reach {E : Type} [Fintype E] {p q : E → ℕ} {m s : ℕ} {w : ℕ → ℝ}
    (h : Good p q m s w) (e : E) (he : w (p e) ≠ 0) : w (q e) ≠ 0 := by
  classical
  intro hz
  obtain ⟨hw,_,_,hs,hm,hb⟩ := h
  have hne : m ≠ q e := by
    intro h'
    rw [← h',hm] at hz
    exact one_ne_zero hz
  let f := fun i : ℕ => if i=q e then (1:ℝ) else 0
  have hz' (a : E) : w (p a)*f (p a) = 0 := by
    by_cases ht : p a=q e
    · simp [ht,hz]
    · simp [f,ht]
  have hpos : 0 < ∑ a, w (p a)*f (q a) := by
    apply sum_pos'
    · intro a _
      exact mul_nonneg (hw _) (by unfold f; split <;> norm_num)
    · exact ⟨e,mem_univ e,by simpa [f] using (lt_of_le_of_ne (hw _) (Ne.symm he))⟩
  have hbal := hb f
  simp only [mul_sub, hz', sum_sub_distrib, sum_const_zero] at hbal
  have hf : f m = 0 := if_neg hne
  have hf' : 0 ≤ f s := by unfold f; split <;> norm_num
  linarith

theorem expected {E : Type} [Fintype E] {p q : E → ℕ} {m s : ℕ} {w : ℕ → ℝ}
    (h : Good p q m s w) (f : ℕ → ℝ) (sink : f m = 0)
    (bellman : ∀ i : ℕ, ∑ e ∈ out p i, (f i - f (q e) - 1) = 0) :
    f s = ∑ e, w (p e) := by
  classical
  have hsum : ∑ e, w (p e) * (f (p e)-f (q e)-1) = 0 := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image p) (g := p)
      (fun a ha => mem_image_of_mem p ha)]
    apply sum_eq_zero
    intro i _
    refine Eq.trans ?_ (show w i * (∑ e ∈ out p i, (f i-f (q e)-1)) = 0 by rw [bellman, mul_zero])
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    rw [(mem_filter.mp he).2]
  have hb := h.2.2.2.2.2 f
  simp only [mul_sub, mul_one, sum_sub_distrib] at hsum hb
  linarith only [hsum,hb,sink]
end
end OrderedWalk

namespace SuffixAUSO
open Bio.RandomEdgeAUSO Finset
open EdgeEntropy (h cubeEdges side)
noncomputable section

def prefixBit {n : ℕ} (a : Bool) (v : Cube n) : Cube (n+1) :=
  Fin.cons (α := fun _ => Bool) a v

theorem flip_zero {n : ℕ} (a : Bool) (v : Cube n) :
    flipAt (prefixBit a v) 0 = prefixBit (!a) v := by
  funext j
  cases j using Fin.cases with
  | zero => simp [prefixBit,flipAt]
  | succ j => simp [prefixBit,flipAt]

theorem flip_succ {n : ℕ} (a : Bool) (v : Cube n) (i : Fin n) :
    flipAt (prefixBit a v) i.succ = prefixBit a (flipAt v i) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [flipAt, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]; simp [prefixBit]
  | succ j =>
    by_cases hh : j = i
    · subst j; simp [prefixBit,flipAt]
    · simp [prefixBit,flipAt,hh]

theorem h_comm (a b : ℝ) : h a b = h b a := by
  unfold h
  rw [add_comm a b]
  ring

def oriented {n : ℕ} (o : Cube n → Fin n → Bool) (w : Cube n → ℝ) (v : Cube n) :=
  ∑ i, if o v i then h (w v) (w (flipAt v i)) else 0

theorem cube_sum (n : ℕ) (o : Cube n → Fin n → Bool) (w : Cube n → ℝ)
    (ho : ∀ v i, o (flipAt v i) i = !(o v i)) :
    ∑ v, oriented o w v = cubeEdges n w := by
  induction n with
  | zero => simp [oriented,cubeEdges]
  | succ n ih =>
    let t := fun (a : Bool) (v : Cube n) (i : Fin n) => o (prefixBit a v) i.succ
    have ht (a : Bool) : ∀ v i, t a (flipAt v i) i = !(t a v i) := by
      intro v i
      unfold t
      rw [← flip_succ, ho]
    have ev (a : Bool) (v : Cube n) :
        side (oriented o w) a v =
        (if o (prefixBit a v) 0 then h (side w a v) (side w (!a) v) else 0) +
          oriented (t a) (side w a) v := by
      change oriented o w (prefixBit a v) = _
      unfold oriented
      rw [Fin.sum_univ_succ, flip_zero]
      simp_rw [flip_succ]
      rfl
    have pair (v : Cube n) :
        side (oriented o w) true v + side (oriented o w) false v =
        oriented (t true) (side w true) v + oriented (t false) (side w false) v +
        h (side w true v) (side w false v) := by
      have e := ho (prefixBit true v) 0
      rw [flip_zero] at e
      rw [ev, ev]
      cases hk : o (prefixBit true v) 0 <;>
        simp [hk] at e <;> simp [e,h_comm (side w false v) (side w true v)] <;> ring
    rw [EdgeEntropy.split_sum, ← sum_add_distrib]
    simp_rw [pair, sum_add_distrib, ih _ _ (ht true), ih _ _ (ht false)]
    rfl

abbrev Arc {n : ℕ} (O : AUSO n) := Σ v : Cube n, ↥(outIdx O v)

def idx {n : ℕ} (O : AUSO n) (v : Cube n) := (topoRank O v).val+1

def src {n : ℕ} (O : AUSO n) (e : Arc O) := idx O e.1

def dst {n : ℕ} (O : AUSO n) (e : Arc O) := idx O (flipAt e.1 e.2.val)

def atRank {n : ℕ} {α : Type} [Zero α] (O : AUSO n) (f : Cube n → α) (i : ℕ) : α :=
  if h : i-1 < 2^n then f (topoEquiv O ⟨i-1,h⟩) else 0

theorem read_idx {n : ℕ} {α : Type} [Zero α] (O : AUSO n) (f : Cube n → α) (v : Cube n) :
    atRank O f (idx O v) = f v := by
  simp [atRank,idx,topoRank]

theorem idx_inj {n : ℕ} (O : AUSO n) : Function.Injective (idx O) := by
  intro u v h
  apply (topoEquiv O).symm.injective
  exact Fin.ext (Nat.succ.inj h)

theorem idx_last {n : ℕ} (O : AUSO n) : idx O (globalSink O) = 2^n := by
  unfold idx
  rw [topoRank_globalSink]
  have : 0 < 2^n := by positivity
  omega

theorem sum_idx {n : ℕ} (O : AUSO n) (f : ℕ → ℝ) :
    ∑ i ∈ range (2^n), f (i+1) = ∑ v : Cube n, f (idx O v) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (topoEquiv O).symm (fun i => f (i.val+1))).symm

theorem sum_arc {n : ℕ} (O : AUSO n) (f : Cube n → Fin n → ℝ) :
    ∑ e : Arc O, f e.1 e.2.val = ∑ v : Cube n, ∑ i ∈ outIdx O v, f v i := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  exact Finset.sum_coe_sort (outIdx O v) (f v)

def degrees {n : ℕ} (O : AUSO n) := atRank O (fun v => (outIdx O v).card)

theorem count_arc {n : ℕ} (O : AUSO n) (f : ℕ → ℝ) :
    ∑ e, f (src O e) = ∑ i ∈ range (2^n), (degrees O (i+1):ℝ)*f (i+1) := by
  unfold src
  rw [sum_idx O (fun i => (degrees O i:ℝ)*f i),
      sum_arc O (fun v _ => f (idx O v))]
  simp [degrees,read_idx]

theorem histogram {n : ℕ} (O : AUSO n) (t : ℝ) :
    ∑ i ∈ range (2^n), t^(degrees O (i+1)) = (1+t)^n := by
  rw [sum_idx O (fun i => t^(degrees O i))]
  simp only [degrees,read_idx]
  let e := Equiv.ofBijective (outIdx O) (outIdx_bijective O)
  have eq : (∑ v, t^(outIdx O v).card) = ∑ s : Finset (Fin n), t^s.card :=
    Equiv.sum_comp e (fun s => t^s.card)
  rw [eq]
  have hp : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
  simpa [hp] using (Finset.prod_one_add (f := fun _ : Fin n => t) Finset.univ).symm

theorem edge_match {n : ℕ} (O : AUSO n) (f : ℕ → ℝ) :
    ∑ e, h (f (src O e)) (f (dst O e)) =
      cubeEdges n (fun v => f (idx O v)) := by
  unfold src dst
  rw [← cube_sum n O.orient _ O.consistent,
    sum_arc O (fun v i => h (f (idx O v)) (f (idx O (flipAt v i))))]
  simp only [oriented,outIdx,sum_filter]

theorem arc_order {n : ℕ} (O : AUSO n) (e : Arc O) : src O e < dst O e := by
  exact Nat.succ_lt_succ (topoRank_lt_of_orient O (mem_filter.mp e.2.property).2)

theorem live_arc {n : ℕ} (O : AUSO n) (i : ℕ) (hi : 1 ≤ i) (hi' : i < 2^n) :
    (OrderedWalk.out (src O) i).Nonempty := by
  let v := topoEquiv O ⟨i-1,by omega⟩
  have e : idx O v = i := by simp [idx,topoRank,v]; omega
  have hd : (outIdx O v).card ≠ 0 := by
    rw [Ne, card_outIdx_eq_zero_iff]
    intro h
    rw [h,idx_last] at e
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
  exact ⟨⟨v,j,hj⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩

def value {n : ℕ} (O : AUSO n) := atRank O (expSteps O)

theorem walk_sink {n : ℕ} (O : AUSO n) : value O (2^n) = 0 := by
  rw [← idx_last O]
  unfold value
  rw [read_idx]
  exact expSteps_eq_zero_of_card_zero O ((card_outIdx_eq_zero_iff O _).mpr rfl)

theorem walk_bellman {n : ℕ} (O : AUSO n) (i : ℕ) :
    ∑ e ∈ OrderedWalk.out (src O) i, (value O i - value O (dst O e) - 1) = 0 := by
  unfold OrderedWalk.out
  rw [sum_filter]
  let y := fun v j => if idx O v = i then
    value O i - value O (idx O (flipAt v j)) - 1 else 0
  change ∑ e : Arc O, y e.1 e.2.val = 0
  rw [sum_arc O y]
  apply sum_eq_zero
  intro v _
  by_cases hi : idx O v = i
  · subst i
    simp only [y, if_pos rfl, value, read_idx]
    by_cases h0 : (outIdx O v).card = 0
    · rw [card_eq_zero.mp h0, sum_empty]
    have hb := expSteps_bellman O h0
    have hc : ((outIdx O v).card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    rw [hb]
    field_simp
    ring
  · simp [y,hi]

end
end SuffixAUSO

namespace LocalFlow
open Real Finset SuffixRows SuffixTransport SuffixFlow EdgeEntropy
open Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

def penalty (x : ℝ) (k : ℕ) := log x + 2 * log 2 * k

theorem upper_log (x : ℝ) (hx : 0 ≤ x) :
    log (1+x) ≤ x - x^2/(2*(1+x)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2+x by positivity)
  refine (SuffixConstants.log_cost x hx).trans ?_
  field_simp
  nlinarith only [pow_nonneg hx 3]

theorem power_saving (n : ℕ) (hn : 0 < (n:ℝ)) :
    (1+1/(n:ℝ))^n * (1+1/(2*(n+1:ℝ))) ≤ exp 1 := by
  let r := 1/(2*((n:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have a := mul_le_mul_of_nonneg_left (upper_log (1/(n:ℝ)) (by positivity)) hn.le
  have b : (n:ℝ) * log (1+1/(n:ℝ)) + r ≤ 1 := by
    refine (add_le_add_left a r).trans_eq ?_
    unfold r
    field_simp; ring
  have e := exp_le_exp.mpr b
  rw [exp_add,exp_nat_mul,exp_log (by positivity)] at e
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp r] : 1+r ≤ exp r)
    (by positivity)) e

end
end LocalFlow

namespace EarlierCutoff
open Real Set Bio.RandomEdgeAUSO

theorem log_lower_cubic (x : ℝ) (hx : 0 ≤ x) :
    2*x/(2+x) + 2/3*(x/(2+x))^3 ≤ log (1+x) := by
  let f := fun t : ℝ => log (1+t) - (2*t/(2+t) + 2/3*(t/(2+t))^3)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (t^4/((1+t)*(2+t)^4)) t := by
    have a := hasDerivAt_id' t
    have b := a.const_add (2:ℝ)
    have nn : 2+t ≠ 0 := by positivity
    have h := ((a.const_add 1).log (by positivity)).sub
      (((a.const_mul 2).div b nn).add (((a.div b nn).pow 3).const_mul (2/3:ℝ)))
    apply HasDerivAt.congr_deriv h
    simp only [Pi.div_apply, show (3 : ℕ) - 1 = 2 by decide]
    field_simp
    ring
  have hf : DifferentiableOn ℝ f (Ici 0) := fun t ht =>
    (hd t ht).differentiableAt.differentiableWithinAt
  have mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuousOn
      (hf.mono interior_subset) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hd t ht').deriv]
    positivity
  have h := mono (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx
  rw [show f 0 = 0 by norm_num [f]] at h
  exact sub_nonneg.mp h

end EarlierCutoff

namespace AllSizes
open Finset Real SuffixRows SuffixTransport LocalFlow OrderedWalk
open SuffixAUSO Bio.RandomEdgeAUSO

theorem end_entropy {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range n, x (i+1) * u x (i+1) + log (1+x n) ≤
    ∑ i ∈ range n, (1+x (i+1)) * log (1+x (i+1)) := by
  have hu : ∀ i, 0 ≤ u x i := by
    intro i
    induction i with
    | zero => simp [u,c,b]
    | succ i ih =>
      rw [entropy_step hx]
      exact add_nonneg (div_nonneg ih (positiveDen hx _).le)
        (log_nonneg (le_add_of_nonneg_right (hx _)))
  have eq : ∀ m, (∑ i ∈ range m, x (i+1) * u x (i+1)) + u x m =
      ∑ i ∈ range m, (1+x (i+1)) * log (1+x (i+1)) := by
    intro m
    induction m with
    | zero => simp [u,c,b]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      have h := congrArg (fun r => r * (1+x (m+1))) (entropy_step hx m)
      rw [add_mul, div_mul_cancel₀ _ (positiveDen hx _).ne'] at h
      linarith only [ih,h]
  refine (add_le_add le_rfl ?_).trans_eq (eq n)
  cases n with
  | zero => omega
  | succ k =>
    rw [entropy_step hx]
    exact le_add_of_nonneg_left (div_nonneg (hu k) (positiveDen hx _).le)

end AllSizes

namespace EarlierCutoff
open Real Bio.RandomEdgeAUSO
theorem geom (n : ℕ) (hn : 54 ≤ n) :
    11/24*((n:ℝ)+5/2)^2*(409/500:ℝ)^n ≤ 1/32 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (54:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [pow_succ (409/500:ℝ) n, ← mul_assoc, mul_right_comm _ ((409/500:ℝ)^n)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ih
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end EarlierCutoff

/-! The finite argument builds on @jamesl34j (PR 696 at 0bea184c),
including @darbybailey's distance potential (desk 13139).
The new pair term distinguishes the sources of minimal faces.
Two vertices at distance r use P r if one is a source there and
J r otherwise. For an ordinary pair at most r - 1 outgoing flips
move closer. An outgoing flip increasing the distance keeps the pair
ordinary. This allows a larger saving on the other successors of one
vertex. All finite coefficients are checked by rational inequalities. -/
namespace MetricWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

def hinge (t x : ℝ) := (max (x-t) 0)^2

theorem inc (t x a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    2*r*a*(x-t) + (2*r-r^2)*a^2 ≤ hinge t (x+a) - hinge t x := by
  unfold hinge
  have h : 0 ≤ 1-r := sub_nonneg.mpr hr'
  by_cases ht : t ≤ x
  · rw [max_eq_left (show 0 ≤ x+a-t by linarith),max_eq_left (sub_nonneg.mpr ht)]
    linarith only [mul_nonneg (mul_nonneg ha h) (sub_nonneg.mpr ht),sq_nonneg (a*(1-r))]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht))]
  have hs : x+a-t ≤ max (x+a-t) 0 := le_max_left _ _
  linarith only [sq_nonneg (max (x+a-t) 0-r*a),
    mul_le_mul_of_nonneg_left hs (mul_nonneg hr ha)]


def F (x : ℝ) := 3657/1000*x^2 - 1307/2500*hinge (1421/25000) x -
  1307/2500*hinge (6951/50000) x - 13057/5000*hinge (47/100) x

@[simp] theorem F_zero : F 0 = 0 := by norm_num [F,hinge,max_def]

def left : ℕ → ℝ
  | 2 | 3 => 1
  | _ => 0

def right : ℕ → ℝ
  | 2 => 1
  | _ => 0

def excess : ℕ → ℝ
  | 1 => 13057/10
  | 2 => 13057/5
  | 3 => 117573/50
  | 4 => 52288/25
  | 5 => 3675/2
  | 6 => 40578/25
  | 7 => 36169/25
  | 8 => 36169/25
  | _ => 0

def extra (d : ℕ) := excess d / (1000*d)


def slope (d : ℕ) := 3657/500 - 1307/1250*left d - 1307/1250*right d
def curve (d : ℕ) :=
  3657/1000 - 1307/2500*(2*left d-(left d)^2) - 1307/2500*(2*right d-(right d)^2)
def offset (d : ℕ) := 1307/1250*left d*(1421/25000) + 1307/1250*right d*(6951/50000)

theorem recipient (d : ℕ) (hd : 1 ≤ d) (hn : d ≤ 8)
    (x a : ℝ) (ha : 0 ≤ a) :
    F (x+a) - F x ≤ slope d*a*x + (curve d*a^2 + offset d*a) := by
  have h : 0 ≤ left d ∧ left d ≤ 1 ∧ 0 ≤ right d ∧ right d ≤ 1 := by
    interval_cases d <;> norm_num [left,right]
  have e := inc (1421/25000) x a (left d) ha h.1 h.2.1
  have g := inc (6951/50000) x a (right d) ha h.2.2.1 h.2.2.2
  have m := inc (47/100) x a 0 ha le_rfl (by norm_num)
  unfold F slope curve offset
  linarith only [e,g,m]

theorem spline_sum {n : ℕ} (p : Cube n → ℝ) (T : Finset (Cube n))
    (hd : 1 ≤ T.card) (hn : T.card ≤ 8) (q : ℝ) (hq : 0 ≤ q) :
    (∑ u ∈ T, (F (p u + q/(T.card:ℝ))-F (p u))) ≤
      q * (slope T.card/T.card*(∑ u ∈ T, p u) + curve T.card/T.card*q + offset T.card) := by
  have hp : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  refine (sum_le_sum (s := T) fun u _ =>
    recipient T.card hd hn (p u) (q/T.card) (div_nonneg hq hp.le)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 2500000 in
/-- Before the final hinge, replace the first hinge by its full square.
If the maximizing point comes before the second hinge, complete a square
on that interval and check monotonicity up to the final hinge. Otherwise
use the full squares for both hinges. On the final interval use a chord
or a nonpositive derivative. -/
theorem envelope (A D C q : ℝ) (hq : q ≤ 1)
    (hd : 1307/1250 < D) (hu : D ≤ 1307/1250+13057/5000 ∨ (1307/1250+13057/5000 ≤ D ∧ A-12799451/62500000 ≤ 2*(D-1307/1250)*(47/100)))
    (mid : (A - 12799451/62500000)^2 ≤ 4*(D - 1307/1250)*(C - 14741225611/1250000000000) ∨
      ((A - 1857247/31250000)^2 ≤ 4*(D - 1307/2500)*(C - 2639147987/1562500000000) ∧
       A - 12799451/62500000 ≤ 2*(D - 1307/1250)*(6951/50000)))
    (last : A-D + (1307/2500*(1-1421/25000)^2 + 1307/2500*(1-6951/50000)^2) + 13057/5000*(1-47/100)^2 ≤ C) :
    A*q-D*q^2 + (1307/2500*hinge (1421/25000) q + 1307/2500*hinge (6951/50000) q) + 13057/5000*hinge (47/100) q ≤ C := by
  have small (x : ℝ) :
      A*x-D*x^2 + (1307/2500*(x-1421/25000)^2 + 1307/2500*hinge (6951/50000) x) ≤ C := by
    rcases mid with h|⟨h,turn⟩
    · have t : hinge (6951/50000) x ≤ (x-6951/50000)^2 := by
        unfold hinge
        rw [max_def]
        split
        · simp [sq_nonneg]
        exact le_rfl
      have z : A*x-D*x^2 + (1307/2500*(x-1421/25000)^2 + 1307/2500*(x-6951/50000)^2) ≤ C := by
        apply le_of_mul_le_mul_left _ (show 0 < 4*(D-1307/1250) by linarith only [hd])
        linarith only [h,sq_nonneg (2*(D-1307/1250)*x-(A-12799451/62500000))]
      linarith only [z,t]
    have z (y : ℝ) : A*y-D*y^2 + 1307/2500*(y-1421/25000)^2 ≤ C := by
      apply le_of_mul_le_mul_left _ (show 0 < 4*(D-1307/2500) by linarith only [hd])
      linarith only [h,sq_nonneg (2*(D-1307/2500)*y-(A-1857247/31250000))]
    unfold hinge
    rcases le_total x (6951/50000) with b|b
    · rw [max_eq_right (sub_nonpos.mpr b)]
      linarith only [z x]
    rw [max_eq_left (sub_nonneg.mpr b)]
    linarith only [z (6951/50000),mul_le_mul_of_nonneg_right turn (sub_nonneg.mpr b),
      mul_nonneg (sub_nonneg.mpr hd.le) (sq_nonneg (x-6951/50000))]
  have low : A*(47/100)-D*(47/100)^2 +
      (1307/2500*(47/100-1421/25000)^2 + 1307/2500*(47/100-6951/50000)^2) ≤ C := by
    simpa only [hinge,max_eq_left (show (0:ℝ) ≤ 47/100-6951/50000 by norm_num)] using small (47/100)
  have ht (w : ℝ) : hinge w q ≤ (q-w)^2 := by
    unfold hinge
    rw [max_def]
    split
    · simp [sq_nonneg]
    · exact le_rfl
  rcases le_total q (47/100) with h|h
  · have e : hinge (47/100) q = 0 := by
      unfold hinge
      rw [max_eq_right (sub_nonpos.mpr h)]
      norm_num
    rw [e]
    linarith only [small q,ht (1421/25000)]
  have e : hinge (47/100) q = (q-47/100)^2 := by
    unfold hinge
    rw [max_eq_left (sub_nonneg.mpr h)]
  rw [e]
  rcases hu with hu | ⟨hu,hb⟩
  case inr =>
    linarith only [ht (1421/25000),ht (6951/50000),low,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (q-47/100))]
  have z := mul_nonneg (sub_nonneg.mpr hu)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq))
  linarith only [ht (1421/25000),ht (6951/50000),z,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_right last (sub_nonneg.mpr h)]

end
end MetricWalk

namespace MetricWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

def axes {n : ℕ} (u w : Cube n) := univ.filter (fun i => u i ≠ w i)

def J : ℕ → ℝ
  | 0 => 0
  | 1 => 13057/10
  | 2 => 0
  | 3 => -13057/10
  | 4 => -78283/50
  | 5 => -181967/100
  | 6 => -50852/25
  | 7 => -221043/100
  | _ => -117903/50

def P : ℕ → ℝ
  | 0 => 0
  | 1 => 13057/10
  | 2 => 0
  | 3 => -39191/50
  | 4 => -13067/10
  | 5 => -167419/100
  | 6 => -194471/100
  | 7 => -107569/50
  | _ => -107569/50

/-- One of the endpoints is the source of the face in which the endpoints
are antipodes. Both containments can be tested using the same set of axes. -/
def sourcePair {n : ℕ} (O : AUSO n) (v w : Cube n) : Prop :=
  axes v w ⊆ outIdx O v ∨ axes v w ⊆ outIdx O w

def K {n : ℕ} (O : AUSO n) (v w : Cube n) : ℝ := by
  classical
  exact if sourcePair O v w then P (axes v w).card else J (axes v w).card

theorem symmK {n : ℕ} (O : AUSO n) (u w : Cube n) : K O u w = K O w u := by
  have h : axes u w = axes w u := by ext i; simp [axes,ne_comm]
  have e : sourcePair O u w ↔ sourcePair O w u := by
    unfold sourcePair
    rw [h, or_comm]
  by_cases a : sourcePair O u w
  · rw [K,K,if_pos a,if_pos (e.mp a),h]
  rw [K,K,if_neg a,if_neg (mt e.mpr a),h]

@[simp] theorem axes_self {n : ℕ} (u : Cube n) : axes u u = ∅ := by simp [axes]
@[simp] theorem zeroK {n : ℕ} (O : AUSO n) (u : Cube n) : K O u u = 0 := by
  simp [K,J,P]

/-- Moving away cannot create a source pair. The moving endpoint now
has an incoming edge in the new coordinate. The stationary endpoint
retains every previously missing outgoing direction. -/
theorem away {n : ℕ} (O : AUSO n) (v w : Cube n) {i : Fin n}
    (hi : i ∈ outIdx O v) (ha : i ∉ axes v w)
    (h : ¬ sourcePair O v w) : ¬ sourcePair O (flipAt v i) w := by
  have e : axes (flipAt v i) w = insert i (axes v w) := by
    ext j
    by_cases hj : j = i
    · subst j
      have hx : v i = w i := by simpa [axes] using ha
      simp [axes,flipAt_self,hx]
    simp [axes,hj,flipAt_ne_coord v hj]
  rintro (a|a)
  · have m := a (show i ∈ axes (flipAt v i) w by rw [e]; exact mem_insert_self _ _)
    rw [mem_outIdx_iff,O.consistent,(mem_outIdx_iff O v i).mp hi] at m
    contradiction
  · exact h (Or.inr (fun j hj => a (by rw [e]; exact mem_insert_of_mem hj)))

theorem flip_card {n : ℕ} (v w : Cube n) (i : Fin n) :
    (axes (flipAt v i) w).card = if i ∈ axes v w then (axes v w).card - 1
      else (axes v w).card + 1 := by
  by_cases ha : i ∈ axes v w
  · rw [if_pos ha]
    have he : axes (flipAt v i) w = (axes v w).erase i := by
      ext j
      by_cases h : j = i
      · subst j
        have hx : v i ≠ w i := (mem_filter.mp ha).2
        cases hv : v i <;> cases hw : w i <;> simp [axes,flipAt_self,hv,hw] at hx ⊢
      simp [axes,h,flipAt_ne_coord v h]
    rw [he,card_erase_of_mem ha]
  rw [if_neg ha]
  have he : axes (flipAt v i) w = insert i (axes v w) := by
    ext j
    by_cases h : j = i
    · subst j
      have hx : v i = w i := by simpa [axes] using ha
      simp [axes,flipAt_self,hx]
    simp [axes,h,flipAt_ne_coord v h]
  rw [he,card_insert_of_notMem ha]

theorem edgeK {n : ℕ} (O : AUSO n) (v : Cube n) (A : Finset (Fin n))
    (u : Cube n) (hu : u ∈ A.image (flipAt v)) : K O v u = (13057/10) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  rw [symmK, K, flip_card, axes_self]
  simp [J,P]

theorem sameK {n : ℕ} (O : AUSO n) (v : Cube n) (A : Finset (Fin n))
    {u w : Cube n} (hu : u ∈ A.image (flipAt v)) (hw : w ∈ A.image (flipAt v)) :
    K O u w = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  have h : (axes v (flipAt v j)).card = 1 := by
    have e : axes v (flipAt v j) = axes (flipAt v j) v := by ext k; simp [axes,ne_comm]
    rw [e,flip_card,axes_self]
    simp
  rw [K,flip_card,h]
  split_ifs <;> norm_num [J,P]

theorem dominates (r : ℕ) : J r ≤ P r := by
  unfold J P
  split <;> norm_num

theorem maxK {n : ℕ} (O : AUSO n) (v w : Cube n) : K O v w ≤ P (axes v w).card := by
  unfold K
  split
  · exact le_rfl
  · exact dominates _

/- Two rows of the distance estimate. For a source pair the count of
moves toward w is bounded by the distance. For a nonsource pair it
is bounded by the distance minus one. -/
set_option maxHeartbeats 13000000 in
theorem matrix (d r : ℕ) (hd : 1 ≤ d) (hn : d ≤ 8) (hr : 1 ≤ r) (hr' : r ≤ 8) :
    (0 ≤ P (r-1) - P (r+1) ∧
     (min d r:ℕ) * (P (r-1) - P (r+1)) + d * (P (r+1) - P r) ≤ excess d) ∧
    (0 ≤ P (r-1) - J (r+1) ∧
     (min d (r-1):ℕ) * (P (r-1) - J (r+1)) + d * (J (r+1) - J r) ≤ excess d) := by
  interval_cases d <;> interval_cases r <;> norm_num [min_def,J,P,excess]

theorem row {n : ℕ} (O : AUSO n) (v w : Cube n) (A : Finset (Fin n))
    (hA : A = outIdx O v) (hd : 1 ≤ A.card) (hn : n ≤ 8) (hne : w ≠ v) :
    (∑ u ∈ A.image (flipAt v), K O u w) - (A.card:ℝ) * K O v w ≤ excess A.card := by
  classical
  have hz : 1 ≤ (axes v w).card := by
    by_contra! hh
    have he : axes v w = ∅ := card_eq_zero.mp (by omega)
    apply hne
    funext i
    by_contra h
    have hi : i ∈ axes v w := mem_filter.mpr ⟨mem_univ _,Ne.symm h⟩
    simp [he] at hi
  have small (B : Finset (Fin n)) : B.card ≤ 8 :=
    (card_le_univ B).trans ((Fintype.card_fin n).le.trans hn)
  let B := A.filter (fun i => i ∈ axes v w)
  let r := (axes v w).card
  let d := A.card
  let b := if sourcePair O v w then P (r+1) else J (r+1)
  have sub : B ⊆ axes v w := fun _ hi => (mem_filter.mp hi).2
  have bd : B.card ≤ d := card_filter_le _ _
  have m := matrix d r hd (small A) hz (small (axes v w))
  have bound : (B.card:ℝ) * (P (r-1) - b) + d * (b - K O v w) ≤ excess d := by
    by_cases h : sourcePair O v w
    · have hmin : (B.card:ℝ) ≤ (min d r:ℕ) := by
        exact_mod_cast (le_min bd (card_le_card sub))
      rw [show b = P (r+1) by simp [b,h],K,if_pos h]
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hmin m.1.1) _) m.1.2
    · have lt : B.card < r := by
        apply Finset.card_lt_card
        refine ⟨sub, fun rev => h (Or.inl ?_)⟩
        rw [← hA]
        exact rev.trans (filter_subset _ _)
      have hmin : (B.card:ℝ) ≤ (min d (r-1):ℕ) := by
        exact_mod_cast (le_min bd (Nat.le_sub_one_of_lt lt))
      rw [show b = J (r+1) by simp [b,h],K,if_neg h]
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hmin m.2.1) _) m.2.2
  have hs (i : Fin n) (hi : i ∈ A) :
      K O (flipAt v i) w ≤ (if i ∈ axes v w then P (r-1)-b else 0) + b := by
    have c := maxK O (flipAt v i) w
    rw [flip_card] at c
    by_cases h : i ∈ axes v w
    · rw [if_pos h] at c
      rwa [if_pos h,sub_add_cancel]
    rw [if_neg h,zero_add]
    by_cases s : sourcePair O v w
    · rw [if_neg h] at c
      simpa only [b,if_pos s] using c
    have ns := away O v w (hA ▸ hi) h s
    rw [K,if_neg ns,flip_card,if_neg h]
    simp only [b,r,if_neg s,le_refl]
  rw [sum_image (fun _ _ _ _ h => flipAt_inj v h)]
  refine le_trans (sub_le_sub (sum_le_sum hs) (le_refl _)) ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold B d at bound
  linarith only [bound]

def send {n : ℕ} (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n)) (u : Cube n) :=
  if u = v then 0 else if u ∈ T then p u + p v / (T.card:ℝ) else p u

theorem effect {n : ℕ} (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (f : Cube n → ℝ → ℝ) :
    (∑ u, f u (send p v T u)) =
      (∑ u, f u (p u)) + (f v 0 - f v (p v)) +
        ∑ u ∈ T, (f u (p u + p v / (T.card:ℝ)) - f u (p u)) := by
  have h (u : Cube n) : f u (send p v T u) =
      f u (p u) + (if u = v then f u 0 - f u (p u) else 0) +
        (if u ∈ T then f u (p u + p v / (T.card:ℝ)) - f u (p u) else 0) := by
    by_cases he : u = v
    · subst u; simp [send,hv]
    by_cases hu : u ∈ T
    · simp [send,he,hu]
    · simp [send,he,hu]
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',← sum_filter]
  simp

theorem linear {n : ℕ} (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (f : Cube n → ℝ) :
    (∑ u, send p v T u * f u) = (∑ u, p u * f u) - p v * f v +
      p v / (T.card:ℝ) * ∑ u ∈ T, f u := by
  rw [effect p v T hv (fun u x => x * f u),mul_sum]
  simp [add_mul,sub_eq_add_neg]

def weight {n : ℕ} (O : AUSO n) (p : Cube n → ℝ) (v : Cube n) := ∑ u, p u * K O v u

def pair {n : ℕ} (O : AUSO n) (p r : Cube n → ℝ) := ∑ u, p u * weight O r u

theorem pair_comm {n : ℕ} (O : AUSO n) (p r : Cube n → ℝ) : pair O p r = pair O r p := by
  unfold pair weight
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symmK]; ring

theorem vanish {n : ℕ} (O : AUSO n) {p : Cube n → ℝ}
    (h : ∀ u w, p u ≠ 0 → p w ≠ 0 → K O u w = 0) : pair O p p = 0 := by
  apply sum_eq_zero
  intro u _
  by_cases hu : p u = 0
  · simp [hu]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun w _ => ?_)
  by_cases hw : p w = 0
  · simp [hw]
  rw [h u w hu hw,mul_zero]

def pot {n : ℕ} (O : AUSO n) (p : Cube n → ℝ) := (∑ u, F (p u)) + pair O p p / 2000

def nextSet {n : ℕ} (O : AUSO n) (v : Cube n) :=
  (outIdx O v).image (flipAt v)

theorem count_next {n : ℕ} (O : AUSO n) (v : Cube n) :
    (nextSet O v).card = (outIdx O v).card :=
  card_image_of_injective _ (fun _ _ h => flipAt_inj v h)

theorem ahead {n : ℕ} {O : AUSO n} {v w : Cube n} (hw : w ∈ nextSet O v) :
    (topoRank O v).val < (topoRank O w).val ∧ parity w = !(parity v) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  exact ⟨topoRank_lt_of_orient O ((mem_outIdx_iff O v i).mp hi),parity_flipAt v i⟩

theorem next_exp {n : ℕ} (O : AUSO n) (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    expSteps O v = 1 + (∑ u ∈ nextSet O v, expSteps O u) / ((nextSet O v).card:ℝ) := by
  rw [expSteps_bellman O hd,count_next]
  unfold nextSet
  rw [sum_image (fun _ _ _ _ h => flipAt_inj v h)]

theorem terminal {n : ℕ} (O : AUSO n) (p : Cube n → ℝ) (hp : ∑ u, p u = 1)
    (hs : ∀ u, u ≠ globalSink O → p u = 0) :
    (∑ u, p u * expSteps O u) + F 1 = pot O p := by
  have hsum (g : Cube n → ℝ → ℝ) (h : ∀ u, g u 0 = 0) :
      (∑ u, g u (p u)) = g (globalSink O) (p (globalSink O)) :=
    sum_eq_single (globalSink O) (fun u _ hu => by rw [hs u hu,h]) (by simp)
  have h1 : p (globalSink O) = 1 := (hsum (fun _ x => x) (by simp)).symm.trans hp
  have he := expSteps_eq_zero_of_card_zero O
    ((card_outIdx_eq_zero_iff O (globalSink O)).mpr rfl)
  have hpair : pair O p p = 0 := by
    apply vanish
    intro u w hu hw
    have a : u = globalSink O := by by_contra h; exact hu (hs _ h)
    have b : w = globalSink O := by by_contra h; exact hw (hs _ h)
    rw [a,b,zeroK]
  unfold pot
  rw [hsum (fun u x => x * expSteps O u) (by simp),hsum (fun _ x => F x) (by simp),
    h1,he,hpair]
  ring

end
end MetricWalk

/-! We call the immediate successors of any vertex siblings. Each pair
shares a processed common neighbor. While three or more siblings remain,
spread_rank gives the earliest sibling at least two outgoing edges, so
sharper saves a degree-dependent coefficient times the product of masses on each such pair. -/

namespace SiblingWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk
noncomputable section

theorem separate {n : ℕ} (O : AUSO n) (v w : Cube n) (S : Finset (Fin n))
    (hfix : ∀ i ∉ S, w i = v i) (hori : ∀ i ∈ S, O.orient w i = O.orient v i) :
    w = v := by
  let p : Fin n → Option Bool := fun i => if i ∈ S then none else some (v i)
  obtain ⟨u,_,uniq⟩ := (isUSO_reverseSet (uso_of_auso O) (outIdx O v)).2 p
  have claim (a : Cube n) (ha : ∀ i ∉ S, a i = v i)
      (ho : ∀ i ∈ S, O.orient a i = O.orient v i) : a = u := by
    apply uniq
    constructor
    · intro i b hb
      by_cases hi : i ∈ S
      · simp [p,hi] at hb
      simp [p,hi] at hb
      exact (ha i hi).trans hb
    intro i hi
    have he : i ∈ S := by simpa [p] using hi
    simp only [reverseSet,mem_outIdx_iff,ho i he]
    cases O.orient v i <;> simp
  exact (claim w hfix hori).trans (claim v (fun _ _ => rfl) (fun _ _ => rfl)).symm

theorem square {n : ℕ} (O : AUSO n) (v : Cube n) {i j : Fin n} (hne : i ≠ j)
    {b : Bool} (hi : O.orient v i = b) (hj : O.orient v j = b) :
    O.orient (flipAt v i) j = b ∨ O.orient (flipAt v j) i = b := by
  by_contra! h
  have hf (p : Bool) (hp : p ≠ b) : (!p) = b := by cases p <;> cases b <;> first | rfl | exact False.elim (hp rfl)
  have es : flipAt (flipAt v i) j = v := by
    apply separate O v _ {i,j}
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      rw [flipAt_ne_coord _ hk.2,flipAt_ne_coord _ hk.1]
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | h'
    · rw [flipAt_comm v _ _,O.consistent,hf _ h.2,hi]
    obtain rfl := Finset.mem_singleton.mp h'
    rw [O.consistent,hf _ h.1,hj]
  have e := congrFun es i
  rw [flipAt_ne_coord _ hne,flipAt_self] at e
  cases he : v i <;> simp [he] at e

theorem back {n : ℕ} (O : AUSO n) {v : Cube n} {i : Fin n} (hi : O.orient v i = false) :
    (topoRank O (flipAt v i)).val < (topoRank O v).val := by
  have h := topoRank_lt_of_orient O (show O.orient (flipAt v i) i = true by
    rw [O.consistent,hi]; rfl)
  rwa [flipAt_involutive] at h

theorem first {n : ℕ} (O : AUSO n) (v : Cube n) {i j : Fin n} (hne : i ≠ j)
    (hi : i ∈ outIdx O v) (hj : j ∈ outIdx O v)
    (hr : (topoRank O (flipAt v i)).val ≤ (topoRank O (flipAt v j)).val) :
    j ∈ outIdx O (flipAt v i) := by
  rw [mem_outIdx_iff] at hi hj ⊢
  rcases square O v hne hi hj with h|h
  · exact h
  by_contra hn
  have h' : O.orient (flipAt v i) j = false := by exact Bool.eq_false_iff.mpr hn
  have t := topoRank_lt_of_orient O h
  have t' := back O h'
  rw [flipAt_comm v _ _] at t'
  exact (not_lt_of_ge hr) (t.trans t')

theorem two_axes {n : ℕ} (v : Cube n) {i j : Fin n} (hne : i ≠ j) :
    axes (flipAt v i) (flipAt v j) = {i,j} := by
  ext k
  by_cases hi : k = i
  · subst k
    simp [axes,flipAt_self,flipAt_ne_coord v hne]
  by_cases hj : k = j
  · subst k
    simp [axes,flipAt_self,flipAt_ne_coord v hne.symm]
  simp [axes,hi,hj,flipAt_ne_coord v hi,flipAt_ne_coord v hj]

theorem spread_rank {n : ℕ} (O : AUSO n) {s v : Cube n} {R : Finset (Cube n)}
    (hr : R ⊆ nextSet O s) (hv : v ∈ R)
    (ht : ∀ w ∈ R, (topoRank O v).val ≤ (topoRank O w).val) :
    (R.erase v).card ≤ (outIdx O v).card := by
  have sub : R.erase v ⊆ (outIdx O v).image (flipAt s) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hr hv)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hr (mem_of_mem_erase hw))
    have hne : i ≠ j := fun e => (mem_erase.mp hw).1 (by rw [e])
    exact mem_image.mpr ⟨j,first O s hne hi hj (ht _ (mem_of_mem_erase hw)),rfl⟩
  exact (Finset.card_le_card sub).trans (card_image_le)

def saving : ℕ → ℝ
  | 2 => 13057/10000
  | 3 => 91429/75000
  | 4 => 117573/100000
  | 5 => 28773/25000
  | 6 => 42787/37500
  | 7 => 398763/350000
  | 8 => 29003/25000
  | _ => 0

theorem saving_nonneg (d : ℕ) : 0 ≤ saving d := by
  unfold saving
  split <;> norm_num

/-- For distinct children of one parent neither endpoint can be a
source on their square. Upon moving farther apart the pair still
uses J. At most one flip can move the two children closer. -/
theorem sharper {n : ℕ} (O : AUSO n) {s v w : Cube n} (hs : v ∈ nextSet O s)
    (hw : w ∈ nextSet O s) (hne : w ≠ v)
    (hd : 1 ≤ (outIdx O v).card) (hu : (outIdx O v).card ≤ 8) :
    (∑ u ∈ nextSet O v, K O u w) - (outIdx O v).card * K O v w ≤
      excess (outIdx O v).card - 1000*saving (outIdx O v).card*(outIdx O v).card := by
  have hz := sameK O s (outIdx O s) hs hw
  rw [hz,mul_zero,sub_zero]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  have hn : i ≠ j := fun e => hne (by rw [e])
  let A := outIdx O (flipAt s i)
  have hni : i ∉ A := by
    rw [show A = outIdx O (flipAt s i) from rfl,mem_outIdx_iff,O.consistent,
      (mem_outIdx_iff O s i).mp hi]
    decide
  have hnj : j ∉ outIdx O (flipAt s j) := by
    rw [mem_outIdx_iff,O.consistent,(mem_outIdx_iff O s j).mp hj]
    decide
  have ns : ¬ sourcePair O (flipAt s i) (flipAt s j) := by
    unfold sourcePair
    rw [two_axes s hn]
    rintro (a|a)
    · exact hni (a (by simp))
    exact hnj (a (by simp))
  have h (k : Fin n) (hk : k ∈ A) :
      K O (flipAt (flipAt s i) k) (flipAt s j) =
        (if k = j then ((26114/10):ℝ) else 0) - (13057/10) := by
    have hki : k ≠ i := fun e => hni (e ▸ hk)
    by_cases hkj : k = j
    · subst k
      rw [K,flip_card,two_axes s hn]
      split <;> norm_num [hn,J,P]
    have na : k ∉ axes (flipAt s i) (flipAt s j) := by
      rw [two_axes s hn]
      simp [hki,hkj]
    have hn' := away O _ _ hk na ns
    rw [K,if_neg hn',flip_card,if_neg na,two_axes s hn]
    norm_num [hn,hkj,J]
  change (∑ u ∈ A.image (flipAt (flipAt s i)), K O u (flipAt s j)) ≤
    excess A.card - 1000*saving A.card*A.card
  rw [sum_image (fun _ _ _ _ e => flipAt_inj _ e),sum_congr rfl h,sum_sub_distrib,
    sum_ite_eq',sum_const,nsmul_eq_mul]
  have b (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 8) :
      (26114/10) - (d:ℝ)*(13057/10) ≤ excess d - 1000*saving d*d := by
    interval_cases d <;> norm_num [excess,saving]
  refine le_trans ?_ (b A.card hd hu)
  split <;> linarith

theorem transferS {n : ℕ} (O : AUSO n) (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hd : 1 ≤ T.card) (hn : n ≤ 8) (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (A : Finset (Fin n)) (hA : A = outIdx O v) (hT : T = A.image (flipAt v))
    (W : Finset (Cube n)) (hW : ∀ w ∈ W, w ≠ v ∧ w ∉ T ∧
      (∑ u ∈ T, K O u w) - T.card * K O v w ≤ excess T.card - 1000 * saving T.card * T.card) :
    (∑ u ∈ T, weight O p u) - (T.card:ℝ) * weight O p v ≤
      excess T.card * (1 - p v - ∑ u ∈ T, p u) +
        (13057/10) * T.card * (p v - ∑ u ∈ T, p u) - 1000 * saving T.card * T.card * (∑ w ∈ W, p w) := by
  have hc : T.card = A.card := by
    rw [hT,card_image_of_injective _ (fun _ _ h => flipAt_inj v h)]
  have hv : v ∉ T := by
    rw [hT]
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact flipAt_ne v i hi
  have hK (u : Cube n) (hu : u ∈ T) : K O v u = (13057/10) :=
    edgeK O v A u (hT ▸ hu)
  have bound (w : Cube n) :
      (∑ u ∈ T, p w * K O u w) - (T.card:ℝ) * (p w * K O v w) ≤
        excess T.card * (p w - (if w = v then p w else 0) - (if w ∈ T then p w else 0)) +
        (13057/10) * T.card * ((if w = v then p w else 0) - (if w ∈ T then p w else 0)) -
        1000 * saving T.card * T.card * (if w ∈ W then p w else 0) := by
    rw [← mul_sum]
    by_cases h : w ∈ W
    · obtain ⟨a,b,c⟩ := hW w h
      rw [if_neg a,if_neg b,if_pos h]
      linarith only [mul_le_mul_of_nonneg_left c (h0 w)]
    rw [if_neg h,mul_zero,sub_zero]
    by_cases e : w = v
    · subst w
      have he : (∑ u ∈ T, K O u v) = T.card * ((13057/10):ℝ) := by
        rw [sum_congr rfl (fun u hu => (symmK O u v).trans (hK u hu)),sum_const,nsmul_eq_mul]
      rw [he,zeroK,if_pos rfl,if_neg hv]
      exact le_of_eq (by ring)
    rw [if_neg e]
    by_cases hw : w ∈ T
    · have hz : ∑ u ∈ T, K O u w = 0 := sum_eq_zero fun u hu =>
        sameK O v A (hT ▸ hu) (hT ▸ hw)
      rw [hz,hK w hw,if_pos hw]
      exact le_of_eq (by ring)
    rw [if_neg hw]
    have m := row O v w A hA (hc ▸ hd) hn e
    rw [← hc,← hT] at m
    linarith only [mul_le_mul_of_nonneg_left m (h0 w)]
  unfold weight
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  refine (sum_le_sum (s := univ) fun w _ => bound w).trans_eq ?_
  rw [sum_sub_distrib, sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
    hp,sum_ite_eq',← sum_filter,← sum_filter]
  simp

theorem changeS {n : ℕ} (O : AUSO n) (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (hd : 1 ≤ T.card) (hn : n ≤ 8) (hp : ∑ u, p u = 1)
    (h0 : ∀ u, 0 ≤ p u) (A : Finset (Fin n)) (hA : A = outIdx O v) (hT : T = A.image (flipAt v))
    (W : Finset (Cube n)) (hW : ∀ w ∈ W, w ≠ v ∧ w ∉ T ∧
      (∑ u ∈ T, K O u w) - T.card * K O v w ≤ excess T.card - 1000 * saving T.card * T.card) :
    pair O (send p v T) (send p v T) / 2000 + saving T.card * p v * (∑ w ∈ W, p w) ≤ pair O p p / 2000 +
      p v * (extra T.card * (1 - p v - ∑ u ∈ T, p u) - (13057/10)/1000 * ∑ u ∈ T, p u) := by
  have hdp : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hK (u : Cube n) (hu : u ∈ T) : K O v u = (13057/10) := edgeK O v A u (hT ▸ hu)
  have add (r : Cube n → ℝ) : pair O (send p v T) r =
      pair O p r - p v * weight O r v + p v / (T.card:ℝ) * ∑ u ∈ T, weight O r u :=
    linear p v T hv (weight O r)
  have src : weight O (send p v T) v = weight O p v + (13057/10) * p v := by
    unfold weight
    rw [linear p v T hv (K O v),zeroK,mul_zero,sub_zero,sum_congr rfl hK,sum_const,nsmul_eq_mul]
    field_simp
  have dst (u : Cube n) (hu : u ∈ T) : weight O (send p v T) u = weight O p u - (13057/10) * p v := by
    unfold weight
    rw [linear p v T hv (K O u),symmK O u v,hK u hu,
      sum_eq_zero (s := T) (fun i hi => sameK O v A (hT ▸ hu) (hT ▸ hi)),mul_zero,add_zero,mul_comm (p v)]
  have hsum : (∑ u ∈ T, weight O (send p v T) u) =
      (∑ u ∈ T, weight O p u) - T.card * ((13057/10) * p v) := by
    rw [sum_congr rfl dst,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [add,MetricWalk.pair_comm O p (send p v T),add,src,hsum]
  have h := mul_le_mul_of_nonneg_left (transferS O p v T hd hn hp h0 A hA hT W hW) (h0 v)
  unfold extra
  field_simp
  linarith only [h]

def increment : ℕ → ℝ
  | 1 => 9317/20000
  | 2 => 36773/50000
  | 3 => 91985/100000
  | 4 => 106052/100000
  | 5 => 56923/50000
  | 6 => 30891/25000
  | 7 => 121/100
  | _ => 0

def rate : ℕ → ℝ
  | 0 => 0
  | k+1 => rate k + increment k

def bonus (k : ℕ) (q : ℝ) : ℝ := rate k * q

theorem rise (k : ℕ) : rate (k+1) = rate k + increment k := by rw [rate]

theorem no_bonus (k : ℕ) (hk : k ≤ 1) (q : ℝ) : bonus k q = 0 := by
  interval_cases k <;> norm_num [bonus,rate,increment]


end
end SiblingWalk
/-! Every transfer leaves a family of equal shares. Debit the bonus
on those shares when a family shrinks. Even the transition from two
members to one can pay a bonus. At degree one the surviving member's
mass is disjoint from the sender and its only recipient. -/

namespace FamilyWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk SiblingWalk
noncomputable section

def costR : ℕ → ℝ
  | 1 => 1127517/1000000
  | 2 => 211553/500000
  | 3 => 53781/250000
  | 4 => 138684/1000000
  | 5 => 103454/1000000
  | 6 => 83472/1000000
  | 7 => 69467/1000000
  | 8 => 61218/1000000
  | _ => 0

def credit (d : ℕ) (q : ℝ) := if d = 1 then (9317:ℝ)/20000 else saving d*q

theorem credit_nonneg (d : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ credit d q := by
  unfold credit
  split
  · norm_num
  exact mul_nonneg (saving_nonneg d) hq

def adjustment (d : ℕ) (q : ℝ) (k : ℕ) := increment k - credit d q*k

/-- At degree one, bound the change using the maximum slope of F. -/
theorem lastSlope (q y : ℝ) (hy : 0 ≤ y) :
    F (y+q) - F q ≤ 166219201/62500000*y := by
  have a := inc (1421/25000) q y 1 hy (by norm_num) le_rfl
  have b := inc (6951/50000) q y 1 hy (by norm_num) le_rfl
  have c := inc (47/100) q y 1 hy (by norm_num) le_rfl
  rw [add_comm y q]
  unfold F
  linarith only [a,b,c]

theorem hinge_bound (t y : ℝ) : hinge t y ≤ (y-t)^2 := by
  unfold hinge
  rw [max_def]
  split
  · simp [sq_nonneg]
  exact le_rfl

theorem floorF (y : ℝ) (hu : y ≤ 1) :
    13057/10000*y^2 + 22112951/62500000*y - 6769/500000 ≤ F y := by
  have a := hinge_bound (1421/25000) y
  have b := hinge_bound (6951/50000) y
  unfold F
  by_cases h : 47/100 ≤ y
  · rw [show hinge (47/100) y = (y-47/100)^2 by
      unfold hinge; rw [max_eq_left (sub_nonneg.mpr h)]]
    linarith only [a,b,h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  rw [show hinge (47/100) y = 0 by
    unfold hinge; rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]; norm_num]
  rcases le_total y (6951/50000) with t|t
  · rw [show hinge (6951/50000) y = 0 by
      unfold hinge; rw [max_eq_right (sub_nonpos.mpr t)]; norm_num]
    linarith only [a,sq_nonneg (y-6132819/76187500)]
  linarith only [a,b,t,sq_nonneg (y-6951/50000)]

/-- When only the sink and its predecessor remain, q+y=1 and the
unused mass in the last transfer vanishes. -/
def closeCredit : ℝ := 113979/1000000

theorem lone (q y w : ℝ) (hy : 0 ≤ y) (hu : y ≤ 1) (hw : w ≤ 1-q-y)
    (c : ℝ) (hc : c = 0 ∨ (q+y = 1 ∧ c = closeCredit)) :
    q + (F (y+q) - F y) - F q + q*(13057/10000*(1-q-y) - 13057/10000*y) +
      9317/20000*w + c ≤ costR 1 := by
  rw [costR]
  rcases hc with rfl|⟨h,rfl⟩
  · linarith only [lastSlope q y hy, floorF y hu, hw, sq_nonneg (q+y-31/44)]
  unfold closeCredit
  linarith only [lastSlope q y hy, floorF y hu, hw, h, congrArg (fun x : ℝ => x^2) h]

/- For fixed d and sender mass q we only need the maximum over
k = 0,...,d. The k = 0 choice always supplies a nonnegative adjustment. -/
set_option maxHeartbeats 28000000 in
theorem capR (d : ℕ) (hd : 2 ≤ d) (hn : d ≤ 8) (k : ℕ) (hk : k ≤ d)
    (q y : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (hy : 0 ≤ y) :
    q - F q + q * (MetricWalk.slope d/d*y + curve d/d*q + offset d) +
      q * (extra d * (1-q-y) - 13057/10000*y) + adjustment d q k*q ≤
      costR d + bonus d (q/d) := by
  let A := 1+extra d+offset d - rate d/d + increment k
  let D := 3657/1000+extra d-curve d/d+saving d*k
  have h : MetricWalk.slope d/d ≤ 13057/10000+extra d ∧
      1307/1250 < D ∧ (D ≤ 1307/1250+13057/5000 ∨ (1307/1250+13057/5000 ≤ D ∧ A-12799451/62500000 ≤ 2*(D-1307/1250)*(47/100))) ∧
      ((A - 12799451/62500000)^2 ≤ 4*(D - 1307/1250)*(costR d - 14741225611/1250000000000) ∨
       ((A - 1857247/31250000)^2 ≤ 4*(D - 1307/2500)*(costR d - 2639147987/1562500000000) ∧
        A - 12799451/62500000 ≤ 2*(D - 1307/1250)*(6951/50000))) ∧
      A-D + (1307/2500*(1-1421/25000)^2 + 1307/2500*(1-6951/50000)^2) + 13057/5000*(1-47/100)^2 ≤ costR d := by
    unfold A D
    interval_cases d <;> interval_cases k <;> norm_num [MetricWalk.slope,curve,offset,left,right,
      costR,extra,excess,rate,increment,saving]
  have e := envelope A D (costR d) q h1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  unfold A D at e
  unfold F bonus adjustment
  rw [credit,if_neg (show d ≠ 1 by omega)]
  rw [show rate d * (q/(d:ℝ)) = rate d/(d:ℝ)*q by ring]
  linarith only [e,mul_le_mul_of_nonneg_right h.1 (mul_nonneg hq hy)]

theorem localR {n : ℕ} (O : AUSO n) (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (hd : 1 ≤ T.card) (hn : T.card ≤ 8)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hsmall : n ≤ 8) (A : Finset (Fin n)) (hA : A = outIdx O v) (hT : T = A.image (flipAt v))
    (W : Finset (Cube n)) (hW : ∀ w ∈ W, w ≠ v ∧ w ∉ T ∧
      (∑ u ∈ T, K O u w) - T.card * K O v w ≤ excess T.card - 1000 * saving T.card * T.card)
    (k : ℕ) (hk : k ≤ T.card) (c : ℝ)
    (hc : c = 0 ∨ (T.card = 1 ∧ p v + (∑ u ∈ T, p u) = 1 ∧ c = closeCredit)) :
    p v + pot O (send p v T) + credit T.card (p v) * (∑ w ∈ W, p w) +
      adjustment T.card (p v) k*p v + c ≤ costR T.card + pot O p + bonus T.card (p v/T.card) := by
  have hdp : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  let y := ∑ u ∈ T, p u
  have hy : 0 ≤ y := sum_nonneg fun _ _ => h0 _
  have hq : p v ≤ 1 := (single_le_sum (s := univ) (f := p)
    (fun u _ => h0 u) (mem_univ v)).trans_eq hp
  unfold pot
  rw [effect p v T hv (fun _ x => F x),F_zero]
  have g := changeS O p v T hv hd hsmall hp h0 A hA hT W hW
  by_cases h1 : T.card = 1
  · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h1
    have huw : u ∉ W := fun hw => (hW u hw).2.1 (by simp [hu])
    have hvw : v ∉ W := fun hw => (hW v hw).1 rfl
    have hne : v ≠ u := by intro he; apply hv; simp [hu,he]
    have htotal : ∑ w ∈ insert v (insert u W), p w ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => h0 w)).trans_eq hp
    rw [sum_insert (by simp [hne,hvw]),sum_insert huw] at htotal
    have hupper : p u ≤ 1 := (single_le_sum (s := univ) (f := p)
      (fun w _ => h0 w) (mem_univ u)).trans_eq hp
    have hh := lone (p v) (p u) (∑ w ∈ W, p w) (h0 u) hupper (by linarith only [htotal]) c (by
      rcases hc with hc|hc
      · exact Or.inl hc
      exact Or.inr ⟨by simpa only [hu,sum_singleton] using hc.2.1,hc.2.2⟩)
    have had : adjustment T.card (p v) k = 0 := by
      rw [h1] at hk ⊢
      interval_cases k <;> norm_num [adjustment,increment,credit]
    rw [had, no_bonus T.card h1.le _, h1]
    rw [h1] at g
    simp only [hu,sum_singleton,Nat.cast_one,div_one] at g ⊢
    norm_num [extra,excess,saving,credit] at g ⊢
    linarith only [hh,g]
  rw [hc.resolve_right (fun h => h1 h.1),add_zero]
  have z := spline_sum p T hd hn (p v) (h0 v)
  have c := capR T.card (by omega) hn k hk (p v) y (h0 v) hq hy
  rw [credit,if_neg h1]
  unfold y at c
  linarith only [z,c,g]

noncomputable def qualified {n : ℕ} (O : AUSO n) (v : Cube n) (T : Finset (Cube n)) := by
  classical
  exact univ.filter (fun w => w ≠ v ∧ w ∉ T ∧
    (∑ u ∈ T, K O u w) - T.card * K O v w ≤ excess T.card - 1000 * saving T.card * T.card)

theorem debit {n : ℕ} (O : AUSO n)
    (s v : Cube n) (p : Cube n → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hpv : 0 ≤ p v)
    (R : Finset (Cube n)) (hr : R ⊆ nextSet O s)
    (ht : ∀ w ∈ R, (topoRank O v).val ≤ (topoRank O w).val)
    (hu : (nextSet O v).card ≤ 8) (g : ℝ) (hg : 0 ≤ g)
    (hmax : ∀ k ≤ (nextSet O v).card, adjustment (nextSet O v).card (p v) k ≤ g) :
    bonus R.card q ≤ bonus (R.erase v).card q +
      credit (nextSet O v).card (p v) *
        (∑ w ∈ qualified O v (nextSet O v), if w ∈ R then q else 0) +
      g * (if v ∈ R then q else 0) := by
  have hcoef := credit_nonneg (nextSet O v).card hpv
  by_cases e : v ∈ R ∧ 2 ≤ R.card
  · obtain ⟨he,hr3⟩ := e
    have size := spread_rank O hr he ht
    have cn := card_erase_of_mem he
    have d2 : 1 ≤ (outIdx O v).card := by omega
    have hW (w : Cube n) (hw : w ∈ R.erase v) :
        w ≠ v ∧ w ∉ nextSet O v ∧
        (∑ u ∈ nextSet O v, K O u w) - (nextSet O v).card * K O v w ≤
          excess (nextSet O v).card - 1000 * saving (nextSet O v).card * (nextSet O v).card := by
      obtain ⟨hne,hwr⟩ := mem_erase.mp hw
      refine ⟨hne,?_,?_⟩
      · intro hy
        have a := edgeK O v (outIdx O v) w hy
        have b := sameK O s (outIdx O s) (hr he) (hr hwr)
        linarith only [a,b]
      rw [count_next] at hu ⊢
      exact sharper O (hr he) (hr hwr) hne d2 hu
    have sub : R.erase v ⊆ qualified O v (nextSet O v) :=
      fun w hw => mem_filter.mpr ⟨mem_univ _,hW w hw⟩
    have masses : (R.erase v).card*q ≤
        ∑ w ∈ qualified O v (nextSet O v), if w ∈ R then q else 0 := by
      have z := sum_le_sum_of_subset_of_nonneg sub
        (f := fun w => if w ∈ R then q else 0) (fun _ _ _ => by split <;> positivity)
      have eq (w : Cube n) (hw : w ∈ R.erase v) : (if w ∈ R then q else 0) = q :=
        if_pos (mem_of_mem_erase hw)
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at z
      exact z
    have upper := hmax (R.erase v).card (by rw [count_next]; exact size)
    unfold adjustment at upper
    have eq := rise (R.erase v).card
    rw [show (R.erase v).card+1 = R.card by omega] at eq
    rw [if_pos he]
    unfold bonus
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right upper hq,
      mul_le_mul_of_nonneg_left masses hcoef]
  have he : bonus R.card q = bonus (R.erase v).card q := by
    by_cases h : v ∈ R
    · have hh : ¬2 ≤ R.card := fun a => e ⟨h,a⟩
      have := card_erase_of_mem h
      rw [no_bonus _ (by omega) q,no_bonus _ (by omega) q]
    rw [erase_eq_of_notMem h]
  rw [he]
  exact (le_add_of_nonneg_right (mul_nonneg hcoef (sum_nonneg fun _ _ =>
    by split <;> positivity))).trans
      (le_add_of_nonneg_right (mul_nonneg hg (by split <;> positivity)))


end
end FamilyWalk

/-! ## The last three nonsinks

At the end of the sweep, four vertices suffice for a better estimate.
The induced undirected graph is a path, star, or square. In the path
case a pair of siblings can occur only at distance two. The price
assigned to the two parity classes below accounts for this. A square
admits no family of two from a parent outside the square.
-/
namespace LastFour
open Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk SiblingWalk FamilyWalk
noncomputable section

def reserve : ℝ := 110823/500000
def edge : ℝ := 13057/10000
def share : ℝ := 9317/20000
def splitFee : ℝ := 10757724053370687/112134792437500000

/-- Supporting line to the quadratic piece between 6951/50000 and 47/100,
also a lower bound at points before the first two breaks. -/
def tangent (a x : ℝ) :=
  13057/5000*(2*a*x-a^2) + 12799451/62500000*x - 14741225611/1250000000000

theorem support (a x : ℝ) :
    tangent a x + 13057/5000*((x-a)^2 - hinge (47/100) x) ≤ F x := by
  unfold F tangent
  linarith only [hinge_bound (1421/25000) x,hinge_bound (6951/50000) x]

theorem below (a x : ℝ) (ha : a ≤ 47/100) :
    tangent a x + 13057/5000*(max (a-x) 0)^2 ≤ F x := by
  refine le_trans ?_ (support a x)
  rcases le_total x a with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    unfold hinge
    rw [max_eq_right (sub_nonpos.mpr (h.trans ha))]
    linarith
  rw [max_eq_right (sub_nonpos.mpr h)]
  unfold hinge
  have e : max (x-47/100) 0 ≤ x-a := max_le (by linarith) (sub_nonneg.mpr h)
  linarith only [pow_le_pow_left₀ (le_max_right _ _) e 2]

/-- At path terminals the last three masses are supported on the
quadratic segment before the second hinge. -/
def earlyTangent (a x : ℝ) :=
  15671/5000*(2*a*x-a^2) + 1857247/31250000*x - 2639147987/1562500000000

theorem steep (a x : ℝ) (ha : a ≤ 6951/50000) (hu : x ≤ 1) :
    earlyTangent a x + edge*(x-a)^2 ≤ F x := by
  have h : hinge (6951/50000) x ≤ (x-a)^2 := by
    unfold hinge
    rcases le_total x (6951/50000) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      simp [sq_nonneg]
    rw [max_eq_left (sub_nonneg.mpr h)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2
  have bound : earlyTangent a x + 13057/5000*((x-a)^2 - hinge (47/100) x) ≤ F x := by
    unfold F earlyTangent
    linarith only [h,hinge_bound (1421/25000) x]
  refine le_trans ?_ bound
  unfold edge hinge
  rcases le_total x (47/100) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [sq_nonneg (x-a)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  have e : x-47/100 ≤ 2/3*(x-a) := by linarith
  linarith only [sq_nonneg (x-a),pow_le_pow_left₀ (sub_nonneg.mpr h) e 2]

theorem straight (x : ℝ) :
    166219201/62500000*x - 735814050611/1250000000000 ≤ F x := by
  unfold F
  linarith only [hinge_bound (1421/25000) x,hinge_bound (6951/50000) x,hinge_bound (47/100) x]

theorem quadratic (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) : edge*x^2 ≤ F x := by
  have h (a : ℝ) (ha : 0 ≤ a) : hinge a x ≤ x^2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hx) 2
  unfold F edge
  have e : hinge (47/100) x ≤ (53/100*x)^2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 2
  linarith only [h (1421/25000) (by norm_num),h (6951/50000) (by norm_num),e,sq_nonneg x]

theorem tangent_le (a x : ℝ) (ha : a ≤ 47/100) : tangent a x ≤ F x := by
  linarith only [below a x ha,sq_nonneg (max (a-x) 0)]

def pathFee (_x y z w : ℝ) := splitFee*y + share*z + (share-splitFee)*w

set_option maxHeartbeats 2000000 in
theorem path_num (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (mass : x+y+z+w=1) :
    3*x+2*y+z + F 1 + pathFee x y z w + reserve ≤
      3*costR 1 + (F x+F y+F z+F w) + edge*(x*y+y*z+z*w-x*w) := by
  have a := straight x
  have b := steep (1196812648707/11213479243750) y (by norm_num) (by linarith)
  have c := steep (563293651373/4485391697500) z (by norm_num) (by linarith)
  have d := steep (1196812648707/11213479243750) w (by norm_num) (by linarith)
  have h1 : F 1 = 2588569969389/1250000000000 := by norm_num [F,hinge,max_def]
  rw [h1]
  rw [show x = 1-y-z-w by linarith] at a ⊢
  unfold earlyTangent edge at b c d
  norm_num only [reserve,pathFee,splitFee,share,edge,costR]
  linarith only [a,b,c,d,sq_nonneg (z-563293651373/4485391697500 + (w-1196812648707/11213479243750)),
    sq_nonneg (w-1196812648707/11213479243750)]

/-- On at least one of the opposite pairs the sum is no larger
than its supporting point. Its two downward deviations suffice
to offset the negative quadratic in the total mass of that pair. -/
theorem square_low (a b x z : ℝ) (ha : a ≤ 47/100) (hb : b ≤ 47/100)
    (hs : x+z ≤ a+b) :
    tangent a x + tangent b z + edge*(x+z-(a+b))^2 ≤ F x + F z := by
  have h : 0 ≤ a+b-(x+z) := sub_nonneg.mpr hs
  have k : a+b-(x+z) ≤ max (a-x) 0 + max (b-z) 0 := by
    linarith only [le_max_left (a-x) 0,le_max_left (b-z) 0]
  unfold edge
  linarith only [below a x ha,below b z hb,pow_le_pow_left₀ h k 2,
    sq_nonneg (max (a-x) 0-max (b-z) 0)]

set_option maxHeartbeats 2000000 in
theorem square_num (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (mass : x+y+z+w=1) :
    2*x+2*y+z + F 1 + reserve ≤
      2*costR 1 + costR 2 + (F x+F y+F z+F w) + edge*((x+z)*(y+w)) := by
  have a := tangent_le (44171/104456) x (by norm_num)
  have b := below (18057/52228) y (by norm_num)
  have c := tangent_le (24171/104456) z (by norm_num)
  have d : 13057/10000*w^2 ≤ F w := quadratic w hw (by linarith)
  have sw := sq_nonneg (w-1/200)
  have h1 : F 1 = 2588569969389/1250000000000 := by norm_num [F,hinge,max_def]
  rw [h1,show x+z = 1-(y+w) by linarith]
  norm_num only [costR,reserve,edge]
  by_cases h : x+z ≤ 44171/104456 + 24171/104456
  · have e := square_low _ _ x z (by norm_num) (by norm_num) h
    rw [show x+z = 1-(y+w) by linarith] at e
    unfold tangent edge at e
    have j := tangent_le (18057/52228) y (by norm_num)
    unfold tangent at j
    linarith only [e,j,d,sw,mass,hw]
  have hs : y+w ≤ 18057/52228 := by linarith
  have t : 18057/52228-(y+w) ≤ max (18057/52228-y) 0 := by
    linarith only [hw,le_max_left (18057/52228-y) 0]
  unfold tangent at a b c
  linarith only [a,b,c,d,sw,pow_le_pow_left₀ (sub_nonneg.mpr hs) t 2,hw,mass,
    sq_nonneg (18057/52228-(y+w))]

theorem star_num (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (mass : x+y+z+w=1) (m : ℝ) (hm : m ≤ 2*x+2*y+z ∨ m ≤ 1) :
    m + F 1 + 41/100 + reserve ≤
      3*costR 1 + (F x+F y+F z+F w) + edge*(z*(1-z)) := by
  have a := quadratic x hx (by linarith)
  have b := quadratic y hy (by linarith)
  have c := quadratic z hz (by linarith)
  have d := quadratic w hw (by linarith)
  have h1 : F 1 = 2588569969389/1250000000000 := by norm_num [F,hinge,max_def]
  rw [h1]
  unfold edge at a b c d
  norm_num only [costR,edge,reserve]
  rcases hm with hm|hm
  · have u := tangent_le (2/5) x (by norm_num)
    have v := tangent_le (2/5) y (by norm_num)
    unfold tangent at u v
    linarith only [hm,u,v,c,d,hz,hw,mass,sq_nonneg (w-23/200)]
  linarith only [a,b,c,d,hm,hz,mass,sq_nonneg (x-1/4),sq_nonneg (y-1/4),sq_nonneg (w-1/4)]


end
end LastFour
namespace LastFour
open Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk SiblingWalk FamilyWalk
noncomputable section

def Adj {n : ℕ} (x y : Cube n) : Prop := ∃ i, y = flipAt x i

theorem Adj.rev {n : ℕ} {x y : Cube n} (h : Adj x y) : Adj y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(flipAt_involutive x i).symm⟩

theorem Adj.par {n : ℕ} {x y : Cube n} (h : Adj x y) : parity y = !(parity x) := by
  obtain ⟨i,rfl⟩ := h
  exact parity_flipAt x i

theorem toAdj {n : ℕ} {x y : Cube n} {O : AUSO n} (h : y ∈ nextSet O x) : Adj x y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨i,rfl⟩

theorem Adj.valK {n : ℕ} {x y : Cube n} (h : Adj x y) (O : AUSO n) : K O x y = 13057/10 := by
  obtain ⟨i,rfl⟩ := h
  exact edgeK O x univ _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem via {n : ℕ} {x y z : Cube n} (O : AUSO n) (h : Adj x y) (k : Adj y z) : K O x z = 0 := by
  obtain ⟨i,rfl⟩ := h.rev
  obtain ⟨j,rfl⟩ := k
  exact sameK O y univ (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

theorem three {n : ℕ} {x y z w : Cube n} (O : AUSO n) (h : Adj x y) (k : Adj y z) (l : Adj z w) :
    -(13057/10) ≤ K O x w := by
  obtain ⟨i,rfl⟩ := h.rev
  obtain ⟨j,rfl⟩ := k.rev
  obtain ⟨t,rfl⟩ := l
  have sm : (axes (flipAt (flipAt z j) i) (flipAt z t)).card ≤ 3 := by
    have hh : (axes z (flipAt z t)).card = 1 := by
      have e : axes z (flipAt z t) = axes (flipAt z t) z := by ext a; simp [axes,ne_comm]
      rw [e,flip_card,axes_self]
      simp
    rw [flip_card,flip_card,hh]
    split_ifs <;> omega
  unfold K
  generalize (axes (flipAt (flipAt z j) i) (flipAt z t)).card = r at *
  interval_cases r <;> split <;> norm_num [P,J]

/-- Every length-two path between distinct vertices uses exactly
the two differing coordinates, in one of the two orders. -/
theorem corners {n : ℕ} {x y z : Cube n} (h : Adj x y) (k : Adj y z) (hxz : x ≠ z) :
    ∃ a b : Cube n, ∀ v, Adj x v → Adj v z → v = a ∨ v = b := by
  obtain ⟨i,rfl⟩ := h.rev
  obtain ⟨j,rfl⟩ := k
  have ne : i ≠ j := by rintro rfl; contradiction
  refine ⟨flipAt (flipAt y i) i,flipAt (flipAt y i) j,?_⟩
  rintro v ⟨l,rfl⟩ hv
  obtain ⟨m,hm⟩ := hv.rev
  have e : (axes (flipAt (flipAt y i) l) (flipAt y j)).card = 1 := by
    rw [hm,flip_card,axes_self]
    simp
  rw [flip_card,two_axes y ne] at e
  have p : l ∈ ({i,j} : Finset (Fin n)) := by
    by_contra ht
    rw [if_neg ht] at e
    simp [ne] at e
  simp only [mem_insert,mem_singleton] at p
  rcases p with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr rfl

structure Block {n : ℕ} (A : Finset (Cube n)) (x y z w : Cube n) : Prop where
  listing : A = {x,y,z,w}
  count : A.card = 4

theorem Block.separate {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    (h : Block A x y z w) :
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  have k := h.count
  rw [h.listing,card_insert_eq_ite,card_insert_eq_ite,card_insert_eq_ite,card_singleton] at k
  simp only [mem_insert,mem_singleton] at k
  split_ifs at k <;> simp_all

theorem Block.total {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    (h : Block A x y z w) (g : Cube n → ℝ) :
    ∑ u ∈ A, g u = g x + g y + g z + g w := by
  obtain ⟨a,b,c,d,e,f⟩ := h.separate
  rw [h.listing,sum_insert (by simp [a,b,c]),sum_insert (by simp [d,e]),
    sum_insert (by simp [f]),sum_singleton]
  ring

theorem Block.supported {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    (h : Block A x y z w) (g : Cube n → ℝ) (hg : ∀ u, u ∉ A → g u = 0) :
    ∑ u, g u = g x + g y + g z + g w := by
  rw [← h.total g]
  exact (sum_subset (subset_univ _) (fun u _ hu => hg u hu)).symm

theorem Block.backwards {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    (h : Block A x y z w) : Block A w z y x := by
  refine ⟨h.listing.trans ?_,h.count⟩
  ext u
  simp only [mem_insert,mem_singleton]
  tauto

/-- Siblings have the same parity. Along any path of three edges
they therefore lie in one of its two pairs of opposite parity classes. -/
theorem parity_classes {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    (h : Block A x y z w) (a : Adj x y) (b : Adj y z)
    (c : Adj z w) (O : AUSO n) (v : Cube n) (R : Finset (Cube n))
    (sub : R ⊆ nextSet O v) (keep : R ⊆ A) :
    R ⊆ {x,z} ∨ R ⊆ {y,w} := by
  have u := a.par
  have u' := b.par
  have u'' := c.par
  by_cases e : parity x = !(parity v)
  · left
    intro m hm
    have p := (ahead (sub hm)).2
    have q := keep hm
    rw [h.listing] at q
    simp only [mem_insert,mem_singleton] at q ⊢
    rcases q with rfl|rfl|rfl|rfl <;> first | tauto | simp_all
  right
  intro m hm
  have p := (ahead (sub hm)).2
  have q := keep hm
  rw [h.listing] at q
  simp only [mem_insert,mem_singleton] at q ⊢
  rcases q with rfl|rfl|rfl|rfl <;> first | tauto | simp_all

theorem full_pair {n : ℕ} {x y : Cube n} {R : Finset (Cube n)} (h : R ⊆ {x,y}) (k : 2 ≤ R.card) :
    R = {x,y} := by
  exact eq_of_subset_of_card_le h (le_trans (card_insert_le _ _) (by simpa using k))

theorem square_single {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    (h : Block A x y z w) (a : Adj x y) (b : Adj y z)
    (c : Adj z w) (d : Adj w x) (O : AUSO n) (v : Cube n) (R : Finset (Cube n))
    (hv : v ∉ A) (sub : R ⊆ nextSet O v) (keep : R ⊆ A) : R.card ≤ 1 := by
  have two {r s t u : Cube n} (a : Adj r s) (b : Adj s t) (c : Adj t u) (d : Adj u r)
      (e : r ≠ t) (f : s ≠ u) (hs : s ∈ A) (hu : u ∈ A) (he : R = {r,t}) : False := by
    obtain ⟨i,j,hc⟩ := corners a b e
    have p := hc s a b
    have q := hc u d.rev c.rev
    have g := hc v (toAdj (sub (show r ∈ R by rw [he]; simp))).rev
      (toAdj (sub (show t ∈ R by rw [he]; simp)))
    have ne : v ≠ s := fun m => hv (m ▸ hs)
    have nt : v ≠ u := fun m => hv (m ▸ hu)
    grind
  by_contra! hR
  obtain ⟨_,i,_,_,j,_⟩ := h.separate
  rcases parity_classes h a b c O v R sub keep with p|p
  · exact two a b c d i j (by rw [h.listing]; simp) (by rw [h.listing]; simp)
      (full_pair p hR)
  exact two b c d a j (Ne.symm i) (by rw [h.listing]; simp) (by rw [h.listing]; simp)
    (full_pair p hR)

structure Live {n : ℕ} (O : AUSO n) (A : Finset (Cube n)) (p : Cube n → ℝ)
    {I : Type} [Fintype I] (q : I → ℝ) (R : I → Finset (Cube n)) : Prop where
  mass : ∑ u, p u = 1
  pos : ∀ u, 0 ≤ p u
  supp : ∀ u, u ∉ A → p u = 0
  pieces : ∀ i, 0 ≤ q i
  origin : ∀ i, ∃ v, v ∉ A ∧ R i ⊆ nextSet O v
  pay : ∀ u, (∑ i, if u ∈ R i then q i else 0) ≤ p u
  active : ∀ i, R i ⊆ A

def settles {n : ℕ} {I : Type} [Fintype I]
    (O : AUSO n) (p : Cube n → ℝ) (q : I → ℝ) (R : I → Finset (Cube n)) (bill : ℝ) :=
  (∑ u, p u * expSteps O u) + F 1 + (∑ i, bonus (R i).card (q i)) + reserve ≤ bill + pot O p

theorem Live.total {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w) :
    p x+p y+p z+p w = 1 := (f.supported p h.supp).symm.trans h.mass

theorem Live.mean {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w) :
    (∑ u, p u * expSteps O u) =
      p x * expSteps O x + p y * expSteps O y + p z * expSteps O z + p w * expSteps O w :=
  f.supported _ (fun u hu => by rw [h.supp u hu,zero_mul])

set_option maxHeartbeats 1500000 in
theorem Live.expand {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w) :
    pot O p = (F (p x)+F (p y)+F (p z)+F (p w)) +
      (p x*p y*K O x y + p x*p z*K O x z + p x*p w*K O x w +
        p y*p z*K O y z + p y*p w*K O y w + p z*p w*K O z w)/1000 := by
  have fee (u : Cube n) : weight O p u =
      p x*K O u x + p y*K O u y + p z*K O u z + p w*K O u w :=
    f.supported _ (fun v hv => by rw [h.supp v hv,zero_mul])
  unfold pot pair
  rw [f.supported (fun u => F (p u)) (fun v hv => by rw [h.supp v hv,F_zero]),
    f.supported (fun u => p u * weight O p u) (fun v hv => by rw [h.supp v hv,zero_mul]),
    fee,fee,fee,fee,zeroK,zeroK,zeroK,zeroK,symmK O y x,symmK O z x,symmK O z y,
    symmK O w x,symmK O w y,symmK O w z]
  ring

theorem Live.path_bill {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) :
    (∑ i, bonus (R i).card (q i)) ≤ pathFee (p x) (p y) (p z) (p w) := by
  have h1 : 0 ≤ splitFee := by norm_num [splitFee]
  have h2 : 0 ≤ share-splitFee := by norm_num [share,splitFee]
  have h3 : 0 ≤ share := by norm_num [share]
  let m := fun (i : I) (u : Cube n) => if u ∈ R i then q i else 0
  have hn (i : I) (u : Cube n) : 0 ≤ m i u := by unfold m; split <;> first | exact h.pieces i | exact le_rfl
  have one (i : I) :
      bonus (R i).card (q i) ≤ splitFee*m i y + share*m i z + (share-splitFee)*m i w := by
    by_cases small : (R i).card ≤ 1
    · rw [no_bonus _ small]
      exact add_nonneg (add_nonneg (mul_nonneg h1 (hn i y)) (mul_nonneg h3 (hn i z)))
        (mul_nonneg h2 (hn i w))
    obtain ⟨v,_,sub⟩ := h.origin i
    have big : 2 ≤ (R i).card := by omega
    have fee : bonus (R i).card (q i) = share*q i := by
      have lim : (R i).card ≤ 2 := by
        rcases parity_classes f a b c O v (R i) sub (h.active i) with e|e
        · exact (card_le_card e).trans ((card_insert_le _ _).trans (by simp))
        exact (card_le_card e).trans ((card_insert_le _ _).trans (by simp))
      rw [le_antisymm lim big]
      norm_num [bonus,share,rate,increment]
    rw [fee]
    rcases parity_classes f a b c O v (R i) sub (h.active i) with e|e
    · have eq : m i z = q i := if_pos (by rw [full_pair e big]; simp)
      rw [eq]
      linarith only [mul_nonneg h1 (hn i y),mul_nonneg h2 (hn i w)]
    have ey : m i y = q i := if_pos (by rw [full_pair e big]; simp)
    have ew : m i w = q i := if_pos (by rw [full_pair e big]; simp)
    rw [ey,ew]
    linarith only [mul_nonneg h3 (hn i z)]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => one i)) ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.pay y) h1)
    (mul_le_mul_of_nonneg_left (h.pay z) h3)) (mul_le_mul_of_nonneg_left (h.pay w) h2)

theorem Live.star_bill {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w) (a : Adj x z) :
    (∑ i, bonus (R i).card (q i)) ≤ 41/100 := by
  have one (i : I) : bonus (R i).card (q i) ≤
      41/100*(∑ u, if u ∈ R i then q i else 0) := by
    obtain ⟨v,_,sub⟩ := h.origin i
    have lt : (R i).card < A.card := by
      apply Finset.card_lt_card
      refine ⟨h.active i,?_⟩
      intro back
      have g := sameK O v (outIdx O v) (sub (back (show x ∈ A by rw [f.listing]; simp)))
        (sub (back (show z ∈ A by rw [f.listing]; simp)))
      linarith only [g,a.valK O]
    rw [f.count] at lt
    rw [← sum_filter,show univ.filter (fun u => u ∈ R i) = R i by ext; simp,
      sum_const,nsmul_eq_mul,← mul_assoc,bonus]
    refine mul_le_mul_of_nonneg_right ?_ (h.pieces i)
    generalize (R i).card = d at *
    interval_cases d <;> norm_num [rate,increment]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => one i)) ?_
  rw [← mul_sum,sum_comm]
  exact mul_le_of_le_one_right (by norm_num) ((sum_le_sum fun u _ => h.pay u).trans_eq h.mass)

theorem Live.square_bill {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) (d : Adj w x) :
    (∑ i, bonus (R i).card (q i)) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨v,hv,sub⟩ := h.origin i
  exact no_bonus _ (square_single f a b c d O v (R i) hv sub (h.active i)) _

theorem Live.path {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w)
    (t : (∑ u, p u * expSteps O u) ≤ 3*p x+2*p y+p z) :
    settles O p q R (3*costR 1) := by
  have num := path_num _ _ _ _ (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.total f)
  have prices := h.path_bill f a b c
  have k := mul_le_mul_of_nonneg_left (three O a b c) (mul_nonneg (h.pos x) (h.pos w))
  unfold settles
  rw [h.expand f,a.valK O,b.valK O,c.valK O,via O a b,via O b c]
  unfold edge at num
  linarith only [num,prices,t,k]

theorem Live.path_middle {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w)
    (t : (∑ u, p u * expSteps O u) ≤ 2*p x+p y+p w) :
    settles O p q R (3*costR 1) := by
  rcases le_total (p w) (p x) with e|e
  · exact h.path f a b c (by linarith only [t,e,h.pos y,h.pos z])
  exact h.path f.backwards c.rev b.rev a.rev (by linarith only [t,e,h.pos z])

theorem Live.square {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) (d : Adj w x)
    (t : (∑ u, p u * expSteps O u) ≤ 2*p x+2*p y+p z) :
    settles O p q R (2*costR 1+costR 2) := by
  have num := square_num _ _ _ _ (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.total f)
  unfold settles
  rw [h.expand f,a.valK O,b.valK O,c.valK O,d.rev.valK O,via O a b,via O b c,
    h.square_bill f a b c d]
  unfold edge at num
  linarith only [num,t]

theorem Live.star {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w)
    (a : Adj x z) (b : Adj y z) (c : Adj z w)
    (t : (∑ u, p u * expSteps O u) ≤ 2*p x+2*p y+p z ∨ (∑ u, p u * expSteps O u) ≤ 1) :
    settles O p q R (3*costR 1) := by
  have num := star_num _ _ _ _ (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.total f) _ t
  rw [show 1-p z = p x+p y+p w by linarith only [h.total f]] at num
  unfold edge at num
  unfold settles
  rw [h.expand f,a.valK O,b.valK O,c.valK O,via O a b.rev,via O b c,via O a c]
  linarith only [num,h.star_bill f a]

theorem only_next {n : ℕ} {x y : Cube n} (O : AUSO n) (hv : nextSet O x = {y}) :
    (outIdx O x).card = 1 ∧ expSteps O x = 1+expSteps O y ∧ Adj x y := by
  have hd : (outIdx O x).card = 1 := by rw [← count_next,hv,card_singleton]
  refine ⟨hd,?_,toAdj (O := O) (by rw [hv]; simp)⟩
  rw [next_exp O x (by omega),hv,card_singleton,sum_singleton]
  norm_num

theorem two_next {n : ℕ} {x y z : Cube n} (O : AUSO n) (hne : y ≠ z) (hv : nextSet O x = {y,z}) :
    (outIdx O x).card = 2 ∧ expSteps O x = 1+(expSteps O y + expSteps O z)/2 ∧ Adj x y ∧ Adj x z := by
  have hd : (outIdx O x).card = 2 := by rw [← count_next,hv]; simp [hne]
  refine ⟨hd,?_,toAdj (O := O) (by rw [hv]; simp),toAdj (O := O) (by rw [hv]; simp)⟩
  rw [next_exp O x (by omega),hv,sum_insert (by simp [hne]),sum_singleton]
  simp [hne]

theorem no_pair {n : ℕ} {x y z : Cube n} (O : AUSO n) (h : Adj y z) (hy : y ∈ nextSet O x) (hz : z ∈ nextSet O x) :
    False := by
  have v := sameK O x (outIdx O x) hy hz
  linarith only [v,h.valK O]

theorem nonempty_single {n : ℕ} {x : Cube n} {U : Finset (Cube n)} (h : U.Nonempty) (sub : U ⊆ {x}) :
    U = {x} := eq_of_subset_of_card_le sub (by rw [card_singleton]; exact card_pos.mpr h)

theorem one_two {n : ℕ} {x y : Cube n} {U : Finset (Cube n)} (h : U.Nonempty) (sub : U ⊆ {x,y}) :
    U = {x} ∨ U = {y} ∨ U = {x,y} := by
  by_cases a : x ∈ U
  · by_cases b : y ∈ U
    · exact Or.inr (Or.inr (Subset.antisymm sub (by intro i hi; simp only [mem_insert,mem_singleton] at hi; grind)))
    left
    apply nonempty_single h
    intro i hi
    have := sub hi
    simp only [mem_insert,mem_singleton] at this ⊢
    grind
  right; left
  apply nonempty_single h
  intro i hi
  have := sub hi
  simp only [mem_insert,mem_singleton] at this ⊢
  grind

theorem choices {n : ℕ} {x y z w : Cube n} (O : AUSO n) (h : (nextSet O x).Nonempty) (sub : nextSet O x ⊆ {y,z,w})
    (b : Adj y z) (c : Adj z w) :
    nextSet O x = {y} ∨ nextSet O x = {z} ∨ nextSet O x = {w} ∨ nextSet O x = {y,w} := by
  by_cases a : z ∈ nextSet O x
  · right; left
    apply nonempty_single h
    intro i hi
    have r := sub hi
    simp only [mem_insert,mem_singleton] at r ⊢
    rcases r with rfl|e|rfl
    · exact (no_pair O b hi a).elim
    · exact e
    exact (no_pair O c a hi).elim
  have r : nextSet O x ⊆ {y,w} := by
    intro i hi
    have m := sub hi
    simp only [mem_insert,mem_singleton] at m ⊢
    grind
  rcases one_two h r with e|e|e <;> tauto

theorem separate_last {n : ℕ} (O : AUSO n) (S : Finset (Cube n)) (k : S.card = 3)
    (hnos : globalSink O ∉ S)
    (closed : ∀ v ∈ S, ∀ u, (topoRank O v).val < (topoRank O u).val →
      u ≠ globalSink O → u ∈ S) :
    ∃ x y z, S = {x,y,z} ∧ nextSet O x ⊆ {y,z,globalSink O} ∧
      nextSet O y ⊆ {z,globalSink O} ∧ nextSet O z = {globalSink O} := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image S (fun u => (topoRank O u).val)
    (card_pos.mp (by omega))
  obtain ⟨y,hy,hmin'⟩ := exists_min_image (S.erase x) (fun u => (topoRank O u).val)
    (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
  obtain ⟨z,hz⟩ := card_eq_one.mp
    (show ((S.erase x).erase y).card = 1 by rw [card_erase_of_mem hy,card_erase_of_mem hx,k])
  have e : S = {x,y,z} := by
    rw [← hz,insert_erase hy,insert_erase hx]
  have hyS := mem_of_mem_erase hy
  have hz' : z ∈ (S.erase x).erase y := by rw [hz]; simp
  have hzS := mem_of_mem_erase (mem_of_mem_erase hz')
  refine ⟨x,y,z,e,?_,?_,?_⟩
  · intro u hu
    by_cases g : u = globalSink O
    · simp [g]
    have r := closed _ hx u (ahead hu).1 g
    rw [e] at r
    have ne : u ≠ x := by rintro rfl; exact (lt_irrefl _) (ahead hu).1
    simp only [mem_insert,mem_singleton] at r ⊢
    rcases r with r|r|r
    · exact (ne r).elim
    · exact Or.inl r
    exact Or.inr (Or.inl r)
  · intro u hu
    by_cases g : u = globalSink O
    · simp [g]
    have ne : u ≠ x := fun he => (not_lt_of_ge (hmin y hyS)) (he ▸ (ahead hu).1)
    have ne' : u ≠ y := by rintro rfl; exact (lt_irrefl _) (ahead hu).1
    have zmem : u ∈ (S.erase x).erase y :=
      mem_erase.mpr ⟨ne',mem_erase.mpr ⟨ne,closed _ hyS u (ahead hu).1 g⟩⟩
    rw [hz] at zmem
    simp [mem_singleton.mp zmem]
  have hne : (nextSet O z).Nonempty := by
    apply card_pos.mp
    rw [count_next]
    exact Nat.pos_of_ne_zero (fun e => hnos (((card_outIdx_eq_zero_iff O z).mp e) ▸ hzS))
  apply nonempty_single hne
  intro u hu
  rw [mem_singleton]
  by_contra g
  have ne : u ≠ x := fun he => (not_lt_of_ge (hmin z hzS)) (he ▸ (ahead hu).1)
  have ne' : u ≠ y := fun he =>
    (not_lt_of_ge (hmin' z (mem_of_mem_erase hz'))) (he ▸ (ahead hu).1)
  have zmem : u ∈ (S.erase x).erase y :=
    mem_erase.mpr ⟨ne',mem_erase.mpr ⟨ne,closed _ hzS u (ahead hu).1 g⟩⟩
  rw [hz] at zmem
  have eq := mem_singleton.mp zmem
  subst u
  exact (lt_irrefl _) (ahead hu).1

/- The order on the last three nonsinks leaves two choices at
the second vertex and four choices at the first in each case. -/
set_option maxHeartbeats 2200000 in
theorem finish {n : ℕ}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (S : Finset (Cube n)) (k : S.card = 3)
    (hnos : globalSink O ∉ S)
    (closed : ∀ v ∈ S, ∀ u, (topoRank O v).val < (topoRank O u).val →
      u ≠ globalSink O → u ∈ S)
    (h : Live O (insert (globalSink O) S) p q R) :
    settles O p q R (∑ u ∈ S, costR (outIdx O u).card) := by
  let w := globalSink O
  let B := insert w S
  obtain ⟨x,y,z,eq,tx,ty,tz⟩ := separate_last O S k hnos closed
  have count : B.card = 4 := by unfold B w; rw [card_insert_of_notMem hnos,k]
  have f : Block B x y z w := by
    refine ⟨?_,count⟩
    unfold B
    rw [eq]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := f.separate
  have nx : (nextSet O x).Nonempty :=
    card_pos.mp (by rw [count_next]; exact Nat.pos_of_ne_zero (mt (card_outIdx_eq_zero_iff O x).mp xw))
  have ny : (nextSet O y).Nonempty :=
    card_pos.mp (by rw [count_next]; exact Nat.pos_of_ne_zero (mt (card_outIdx_eq_zero_iff O y).mp yw))
  obtain ⟨dz,ez,az⟩ := only_next O tz
  have ew : expSteps O w = 0 := expSteps_eq_zero_of_card_zero O
    ((card_outIdx_eq_zero_iff O w).mpr rfl)
  change expSteps O z = 1 + expSteps O w at ez
  have bill : (∑ u ∈ S, costR (outIdx O u).card) =
      costR (outIdx O x).card + costR (outIdx O y).card + costR (outIdx O z).card := by
    rw [eq,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton,add_assoc]
  rw [bill,dz]
  change nextSet O y ⊆ {z,w} at ty
  change nextSet O x ⊆ {y,z,w} at tx
  change Adj z w at az
  rcases one_two ny ty with yy|yy|yy
  · obtain ⟨dy,ey,ay⟩ := only_next O yy
    rw [dy]
    rcases choices O nx tx ay az with xx|xx|xx|xx
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply h.path f ax ay az
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply h.star f ax ay az
      left
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      have g : Block B y z w x := by
        refine ⟨f.listing.trans ?_,count⟩
        ext u
        simp only [mem_insert,mem_singleton]
        tauto
      apply h.path_middle g ay az ax.rev
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    obtain ⟨dx,ex,ax,bx⟩ := two_next O yw xx
    rw [dx,show costR 2+costR 1+costR 1 = 2*costR 1+costR 2 by ring]
    apply h.square f ax ay az bx.rev
    rw [h.mean f,ex,ey,ez,ew]
    linarith
  · obtain ⟨dy,ey,ay⟩ := only_next O yy
    rw [dy]
    have tx' : nextSet O x ⊆ {y,w,z} := by
      intro u hu
      have u' := tx hu
      simp only [mem_insert,mem_singleton] at u' ⊢
      exact u'.imp_right Or.symm
    have g : Block B x y w z := by
      refine ⟨f.listing.trans ?_,count⟩
      ext u
      simp only [mem_insert,mem_singleton]
      tauto
    rcases choices O nx tx' ay az.rev with xx|xx|xx|xx
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply h.path_middle g ax ay az.rev
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply h.star g ax ay az.rev
      right
      rw [h.mean f,ex,ey,ez,ew]
      linarith only [h.total f,h.pos w]
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      have g' : Block B x z w y := by
        refine ⟨f.listing.trans ?_,count⟩
        ext u
        simp only [mem_insert,mem_singleton]
        tauto
      apply h.path_middle g' ax az ay.rev
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    obtain ⟨dx,ex,ax,bx⟩ := two_next O yz xx
    rw [dx,show costR 2+costR 1+costR 1 = 2*costR 1+costR 2 by ring]
    have g' : Block B y x z w := by
      refine ⟨f.listing.trans ?_,count⟩
      ext u
      simp only [mem_insert,mem_singleton]
      tauto
    apply h.square g' ax.rev bx az ay.rev
    rw [h.mean f,ex,ey,ez,ew]
    linarith only [h.pos y]
  exact (no_pair O az (by rw [yy]; simp) (by rw [yy]; simp) (x := y)).elim


end
end LastFour

namespace LastFour
open Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk SiblingWalk FamilyWalk
noncomputable section

/- Five masses suffice for the new terminal reserve. All coordinates
up to the last knot share a single quadratic lower bound. If a mass
exceeds 47/100, each of the other four is at most 53/100. In this case
we use the final supporting line for that mass and a slightly weaker
quadratic for the other four. -/
def reserveFive : ℝ := 127/400

theorem medium (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 53/100) :
    25779/10000*x^2 + 12799451/62500000*x - 14741225611/1250000000000 ≤ F x := by
  have e : hinge (47/100) x ≤ (6/53*x)^2 := by
    unfold hinge
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by positivity)) 2
  unfold F
  linarith only [e,hinge_bound (1421/25000) x,hinge_bound (6951/50000) x,sq_nonneg x]

private theorem belowKnot (x : ℝ) (hu : x ≤ 47/100) :
    13057/5000*x^2 + 12799451/62500000*x - 14741225611/1250000000000 ≤ F x := by
  have e : hinge (47/100) x = 0 := by
    rw [hinge,max_eq_right (sub_nonpos.mpr hu)]
    norm_num
  unfold F
  linarith only [e,hinge_bound (1421/25000) x,hinge_bound (6951/50000) x]

private theorem highFloor {x y z w v : ℝ} (big : 47/100 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v) (mass : x+y+z+w+v = 1) :
    166219201/62500000*x - 735814050611/1250000000000 ≤ F x ∧
    25779/10000*y^2 + 12799451/62500000*y - 14741225611/1250000000000 ≤ F y ∧
    25779/10000*z^2 + 12799451/62500000*z - 14741225611/1250000000000 ≤ F z ∧
    25779/10000*w^2 + 12799451/62500000*w - 14741225611/1250000000000 ≤ F w ∧
    25779/10000*v^2 + 12799451/62500000*v - 14741225611/1250000000000 ≤ F v :=
  ⟨straight x,medium y hy (by linarith),medium z hz (by linarith),
    medium w hw (by linarith),medium v hv (by linarith)⟩

/- Each certificate uses nonnegative products and squares of integer
linear forms. Multiplying the mass equation by each variable lets
linarith compare coefficients after converting linear terms to
quadratic terms. In a large-mass case we shift that coordinate by
47/100 before forming products and squares. -/
private theorem products {x y z w v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    0 ≤ x*x ∧
    0 ≤ x*y ∧
    0 ≤ x*z ∧
    0 ≤ x*w ∧
    0 ≤ x*v ∧
    0 ≤ y*y ∧
    0 ≤ y*z ∧
    0 ≤ y*w ∧
    0 ≤ y*v ∧
    0 ≤ z*z ∧
    0 ≤ z*w ∧
    0 ≤ z*v ∧
    0 ≤ w*w ∧
    0 ≤ w*v ∧
    0 ≤ v*v :=
  ⟨mul_nonneg hx hx,
    mul_nonneg hx hy,
    mul_nonneg hx hz,
    mul_nonneg hx hw,
    mul_nonneg hx hv,
    mul_nonneg hy hy,
    mul_nonneg hy hz,
    mul_nonneg hy hw,
    mul_nonneg hy hv,
    mul_nonneg hz hz,
    mul_nonneg hz hw,
    mul_nonneg hz hv,
    mul_nonneg hw hw,
    mul_nonneg hw hv,
    mul_nonneg hv hv⟩

private theorem distributeMass {x y z w v : ℝ} (hm : x+y+z+w+v = 1) :
    (x+y+z+w+v) * x = 1 * x ∧
    (x+y+z+w+v) * y = 1 * y ∧
    (x+y+z+w+v) * z = 1 * z ∧
    (x+y+z+w+v) * w = 1 * w ∧
    (x+y+z+w+v) * v = 1 * v :=
  ⟨congrArg (fun a : ℝ => a * x) hm,
    congrArg (fun a : ℝ => a * y) hm,
    congrArg (fun a : ℝ => a * z) hm,
    congrArg (fun a : ℝ => a * w) hm,
    congrArg (fun a : ℝ => a * v) hm⟩

private theorem atOne : F 1 = 2588569969389/1250000000000 := by norm_num [F,hinge,max_def]

set_option maxHeartbeats 12000000 in
theorem five_p0 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    3*x+2*y+z+4*v + F 1 + (46585/100000*(y+z)+73546/100000*(w)) + reserveFive ≤
      4*costR 1 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+z*w+x*v-x*w-z*v) - 78283/50000*w*v := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass]),
      sq_nonneg (-7*(x-47/100)-7*y+46*z+13*w-41*v)]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass]),
      sq_nonneg (17*x+25*y+11*z-73*w-17*(v-47/100)),
      sq_nonneg (-19*x+28*y-40*z-40*w+16*(v-47/100)),
      sq_nonneg (-17*x-32*y+45*z-16*w+4*(v-47/100)),
      sq_nonneg (56*x-35*y-45*z-42*w+29*(v-47/100))]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (-609*x-408*y-128*z+5*w+315*v),
      sq_nonneg (-284*x+561*y-71*z-86*w-3*v),
      sq_nonneg (132*x-324*y-694*z-646*w+346*v)]

set_option maxHeartbeats 12000000 in
theorem five_p1 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    3*x+2*y+z+3*v + F 1 + (41000/100000*(x+y+z+w+v)) + reserveFive ≤
      4*costR 1 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+z*w+y*v-x*w-w*v) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass]),
      sq_nonneg (-7*(x-47/100)-7*y+46*z+35*w-38*v)]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass]),
      sq_nonneg (-38*x-7*y+53*z+75*w-18*(v-47/100))]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (44*x-9*y-53*z-90*w+30*v),
      sq_nonneg (111*x-2*y+3*z+8*w-117*v)]

set_option maxHeartbeats 12000000 in
theorem five_p2 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    3*x+2*y+z+2*v + F 1 + (41000/100000*(x+y+z+w+v)) + reserveFive ≤
      4*costR 1 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+z*w+z*v-x*w-x*v) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass]),
      sq_nonneg (3*(x-47/100)+15*y+46*z+5*w-35*v)]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass])]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (-10*x+28*y-19*z-13*w-44*v),
      sq_nonneg (92*x+2*y-34*z-37*w-150*v)]

set_option maxHeartbeats 12000000 in
theorem five_p3 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    3*x+2*y+z+v + F 1 + (41000/100000*(x+y+z+w+v)) + reserveFive ≤
      4*costR 1 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+z*w+w*v-x*w-y*v) - 78283/50000*x*v := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass])]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (-18*x+53*y-6*z-17*w-53*v),
      sq_nonneg (84*x+2*y-33*z-47*w-136*v)]

set_option maxHeartbeats 12000000 in
theorem five_d0 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    3*x+2*y+z+3*v + F 1 + (46585/100000*(w)) + reserveFive ≤
      3*costR 1+costR 2 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+z*w+x*v+z*v-x*w) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass]),
      sq_nonneg (35*(x-47/100)-15*y-28*z-73*w+30*v),
      sq_nonneg (15*(x-47/100)+82*y+21*z-6*w-29*v)]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass]),
      sq_nonneg (12*x-26*(y-47/100)+46*z+5*w-48*v)]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass]),
      sq_nonneg (42*x-62*y-32*z-25*w+13*(v-47/100)),
      sq_nonneg (11*x+8*y+36*z-106*w-36*(v-47/100))]
  have qz := quadratic z hz (by linarith only [mass,hx,hy,hw,hv])
  have qw := steep (81/1000) w (by norm_num) (by linarith only [mass,hx,hy,hz,hv])
  unfold edge at qz
  unfold earlyTangent edge at qw
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      qz,
      qw,
      belowKnot v sm4,
      sq_nonneg (256*x-940*y-271*z+835*w+58*v),
      sq_nonneg (-900*x+627*y+534*z+1306*w+221*v),
      sq_nonneg (555*x+952*y+32*z+398*w-1064*v)]

set_option maxHeartbeats 12000000 in
theorem five_d1 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    3*x+2*y+z+2*v + F 1 + (46585/100000*(z+v)) + reserveFive ≤
      3*costR 1+costR 2 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+z*w+y*v+w*v-x*w) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass]),
      sq_nonneg (-232*(x-47/100)-407*y-200*z-10*w+112*v),
      sq_nonneg (-33*(x-47/100)-118*y+359*z+155*w-155*v)]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass]),
      sq_nonneg (-32*x+8*y+69*z+5*w-45*(v-47/100))]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (94*x-257*y-369*z-8*w+86*v),
      sq_nonneg (-299*x-41*y+166*z+167*w+322*v),
      sq_nonneg (-85*x+162*y-282*z+72*w+206*v)]

set_option maxHeartbeats 12000000 in
theorem five_s0 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    2*x+2*y+z+3*v + F 1 + (46585/100000*(y+w)) + reserveFive ≤
      3*costR 1+costR 2 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+x*w+z*w+x*v-z*v) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass]),
      sq_nonneg (4*x-26*(y-47/100)+46*z+5*w-30*v)]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass]),
      sq_nonneg (58*x-19*y-19*z+20*w+61*(v-47/100)),
      sq_nonneg (4*x-31*y+70*z+19*w+2*(v-47/100))]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (38*x-116*y+9*z+7*w+57*v),
      sq_nonneg (-21*x+20*y+165*z+27*w-50*v),
      sq_nonneg (81*x+55*y+43*z+14*w-76*v)]

set_option maxHeartbeats 12000000 in
theorem five_s1 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    2*x+2*y+z+3*v + F 1 + (46585/100000*(x+z)) + reserveFive ≤
      3*costR 1+costR 2 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+x*w+z*w+y*v-w*v) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass]),
      sq_nonneg (-7*(x-47/100)+8*y+69*z+5*w-32*v)]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass]),
      sq_nonneg (-178*x+281*y+361*z-10*w+155*(v-47/100)),
      sq_nonneg (-71*x-317*y+196*z+155*w-133*(v-47/100))]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (237*x+111*y-389*z-40*w-53*v),
      sq_nonneg (100*x+364*y+289*z+218*w-207*v),
      sq_nonneg (295*x-222*y+89*z+145*w-245*v)]

set_option maxHeartbeats 12000000 in
theorem five_s2 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    2*x+2*y+z+2*v + F 1 + (46585/100000*(y+w)) + reserveFive ≤
      3*costR 1+costR 2 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+x*w+z*w+z*v-x*v) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass]),
      sq_nonneg (24*x-26*(y-47/100)+46*z+5*w-49*v)]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass])]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (79*x-64*y-24*z+3*w-24*v),
      sq_nonneg (66*x+58*y-16*z-11*w-145*v)]

set_option maxHeartbeats 12000000 in
theorem five_s3 (x y z w v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (mass : x+y+z+w+v = 1) :
    2*x+2*y+z+v + F 1 + (46585/100000*(x+z)) + reserveFive ≤
      3*costR 1+costR 2 + (F x+F y+F z+F w+F v) +
      13057/10000*(x*y+y*z+x*w+z*w+w*v-y*v) := by
  rw [atOne]
  norm_num only [reserveFive,costR]
  have eqs := distributeMass mass
  rcases le_total (47/100 : ℝ) x with big|sm0
  · linarith only [mass,
      eqs,
      products (sub_nonneg.mpr big) hy hz hw hv,
      highFloor big hy hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) y with big|sm1
  · linarith only [mass,
      eqs,
      products hx (sub_nonneg.mpr big) hz hw hv,
      highFloor big hx hz hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) z with big|sm2
  · linarith only [mass,
      eqs,
      products hx hy (sub_nonneg.mpr big) hw hv,
      highFloor big hx hy hw hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) w with big|sm3
  · linarith only [mass,
      eqs,
      products hx hy hz (sub_nonneg.mpr big) hv,
      highFloor big hx hy hz hv (by linarith only [mass])]
  rcases le_total (47/100 : ℝ) v with big|sm4
  · linarith only [mass,
      eqs,
      products hx hy hz hw (sub_nonneg.mpr big),
      highFloor big hx hy hz hw (by linarith only [mass])]
  linarith only [mass,
      eqs,
      products hx hy hz hw hv,
      belowKnot x sm0,
      belowKnot y sm1,
      belowKnot z sm2,
      belowKnot w sm3,
      belowKnot v sm4,
      sq_nonneg (68*x-49*y-70*z+3*w-4*v),
      sq_nonneg (33*x+83*y-4*z-11*w-93*v)]

end
end LastFour
namespace LastFour
open Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk SiblingWalk FamilyWalk
noncomputable section

def settlesFive {n : ℕ} {I : Type} [Fintype I]
    (O : AUSO n) (p : Cube n → ℝ) (q : I → ℝ) (R : I → Finset (Cube n)) (bill : ℝ) :=
  (∑ u, p u * expSteps O u) + F 1 + (∑ i, bonus (R i).card (q i)) + reserveFive ≤ bill + pot O p

theorem chain4 {n : ℕ} {v x y z w : Cube n}
    (O : AUSO n) (h : Adj x y) (k : Adj y z) (l : Adj z w) (m : Adj w v) :
    -(78283/50) ≤ K O x v := by
  obtain ⟨i,rfl⟩ := h.rev
  obtain ⟨j,rfl⟩ := k.rev
  obtain ⟨t,rfl⟩ := l.rev
  obtain ⟨u,rfl⟩ := m.rev
  have sm : (axes (flipAt (flipAt (flipAt (flipAt v u) t) j) i) v).card ≤ 4 := by
    rw [flip_card,flip_card,flip_card,flip_card,axes_self,card_empty]
    split_ifs <;> omega
  unfold K
  generalize (axes (flipAt (flipAt (flipAt (flipAt v u) t) j) i) v).card = r at *
  interval_cases r <;> split <;> norm_num [P,J]

theorem Block.fifth {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)}
    (f : Block A x y z w) (hv : v ∉ A) :
    x ≠ v ∧ y ≠ v ∧ z ≠ v ∧ w ≠ v := by
  rw [f.listing] at hv
  simpa [ne_comm] using hv

theorem Block.supportedFive {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)}
    (f : Block A x y z w) (hv : v ∉ A)
    (g : Cube n → ℝ) (hg : ∀ u, u ∉ insert v A → g u = 0) :
    ∑ u, g u = g x + g y + g z + g w + g v := by
  rw [← f.total g,add_comm,← sum_insert hv]
  exact (sum_subset (subset_univ _) (fun u _ hu => hg u hu)).symm

theorem Live.totalFive {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R) (hv : v ∉ A)
    (f : Block A x y z w) : p x+p y+p z+p w+p v = 1 :=
  (f.supportedFive hv p h.supp).symm.trans h.mass

set_option maxHeartbeats 2500000 in
theorem Live.expandFive {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R) (hv : v ∉ A)
    (f : Block A x y z w) :
    pot O p = (F (p x)+F (p y)+F (p z)+F (p w)+F (p v)) +
      (p x*p y*K O x y + p x*p z*K O x z + p x*p w*K O x w +
        p y*p z*K O y z + p y*p w*K O y w + p z*p w*K O z w +
        p x*p v*K O x v + p y*p v*K O y v + p z*p v*K O z v + p w*p v*K O w v)/1000 := by
  have fee (u : Cube n) : weight O p u =
      p x*K O u x + p y*K O u y + p z*K O u z + p w*K O u w + p v*K O u v :=
    f.supportedFive hv _ (fun r hr => by rw [h.supp r hr,zero_mul])
  unfold pot pair
  rw [f.supportedFive hv (fun u => F (p u)) (fun r hr => by rw [h.supp r hr,F_zero]),
    f.supportedFive hv (fun u => p u * weight O p u) (fun r hr => by rw [h.supp r hr,zero_mul]),
    fee,fee,fee,fee,fee,zeroK,zeroK,zeroK,zeroK,zeroK,symmK O y x,symmK O z x,symmK O z y,
    symmK O w x,symmK O w y,symmK O w z,symmK O v x,symmK O v y,symmK O v z,symmK O v w]
  ring

theorem dropFive {n : ℕ} {v : Cube n} {A : Finset (Cube n)}
    (O : AUSO n) (p : Cube n → ℝ)
    (hv : v ∉ A) (hn : (nextSet O v).Nonempty) (hs : nextSet O v ⊆ A) :
    (∑ u, send p v (nextSet O v) u * expSteps O u) =
      (∑ u, p u * expSteps O u) - p v := by
  have hd := card_pos.mpr hn
  rw [count_next] at hd
  rw [linear p v _ (fun t => hv (hs t)) (expSteps O),next_exp O v hd.ne']
  ring

theorem stripLeaf {n : ℕ} {v : Cube n} {A : Finset (Cube n)}
    {L : Finset (Cube n)} (hs : L ⊆ insert v A) : L.erase v ⊆ A := by
  intro u hu
  exact (mem_insert.mp (hs (mem_of_mem_erase hu))).resolve_left (mem_erase.mp hu).1

theorem Live.basicFive {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) :
    (∑ i, bonus (R i).card (q i)) ≤ 41/100 := by
  have one (i : I) : bonus (R i).card (q i) ≤
      41/100*(∑ u, if u ∈ R i then q i else 0) := by
    obtain ⟨u,_,sub⟩ := h.origin i
    have cl := parity_classes f a b c O u ((R i).erase v)
      ((erase_subset _ _).trans sub) (stripLeaf (h.active i))
    have lim : ((R i).erase v).card ≤ 2 := by
      rcases cl with e|e <;> exact (card_le_card e).trans ((card_insert_le _ _).trans (by simp))
    have lt : (R i).card ≤ 3 := by
      rw [card_erase_eq_ite] at lim
      split at lim <;> omega
    rw [← sum_filter,show univ.filter (fun u => u ∈ R i) = R i by ext; simp,
      sum_const,nsmul_eq_mul,← mul_assoc,bonus]
    refine mul_le_mul_of_nonneg_right ?_ (h.pieces i)
    generalize (R i).card = d at *
    interval_cases d <;> norm_num [rate,increment]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => one i)) ?_
  rw [← mul_sum,sum_comm]
  exact mul_le_of_le_one_right (by norm_num) ((sum_le_sum fun u _ => h.pay u).trans_eq h.mass)

theorem Live.leaf_bill {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) (d : Adj w x) (k : Adj v x) :
    (∑ i, bonus (R i).card (q i)) ≤ 46585/100000*p v ∧
    (∑ i, bonus (R i).card (q i)) ≤ 46585/100000*(p y+p w) := by
  let m := fun (i : I) (u : Cube n) => if u ∈ R i then q i else 0
  have hn (i : I) (u : Cube n) : 0 ≤ m i u := by unfold m; split <;> first | exact h.pieces i | exact le_rfl
  have one (i : I) :
      bonus (R i).card (q i) ≤ 46585/100000*m i v ∧
      bonus (R i).card (q i) ≤ 46585/100000*(m i y+m i w) := by
    by_cases small : (R i).card ≤ 1
    · rw [no_bonus _ small]
      exact ⟨mul_nonneg (by norm_num) (hn i v),mul_nonneg (by norm_num) (add_nonneg (hn i y) (hn i w))⟩
    obtain ⟨u,hu,sub⟩ := h.origin i
    have lim := square_single f a b c d O u ((R i).erase v)
      (fun t => hu (mem_insert_of_mem t)) ((erase_subset _ _).trans sub) (stripLeaf (h.active i))
    have mv : v ∈ R i := by
      by_contra hnv
      rw [erase_eq_of_notMem hnv] at lim
      exact small lim
    rw [card_erase_of_mem mv] at lim
    have e : (R i).card = 2 := by omega
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((R i).erase v).card by rw [card_erase_of_mem mv,e]; decide)
    have hrA := stripLeaf (h.active i) hr
    have mr := mem_of_mem_erase hr
    have pe : parity r = parity v := (toAdj (sub mr)).par.trans (toAdj (sub mv)).par.symm
    have pv : parity x = !(parity v) := k.par
    have pz : parity z = !(parity v) := by rw [b.par,a.par,pv]; simp
    rw [f.listing] at hrA
    simp only [mem_insert,mem_singleton] at hrA
    have good : r = y ∨ r = w := by
      rcases hrA with rfl|rfl|rfl|rfl
      · rw [pv] at pe; simp at pe
      · exact Or.inl rfl
      · rw [pz] at pe; simp at pe
      · exact Or.inr rfl
    have fee : bonus (R i).card (q i) = 46585/100000*q i := by
      rw [e]; norm_num [bonus,rate,increment]
    have ev : m i v = q i := if_pos mv
    rw [fee,ev]
    refine ⟨le_rfl,mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
    rcases good with g|g
    · subst y
      have er : m i r = q i := if_pos mr
      rw [er]; exact le_add_of_nonneg_right (hn i w)
    · subst w
      have er : m i r = q i := if_pos mr
      rw [er]; exact le_add_of_nonneg_left (hn i y)
  constructor
  · refine le_trans (sum_le_sum (s := univ) (fun i _ => (one i).1)) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.pay v) (by norm_num)
  refine le_trans (sum_le_sum (s := univ) (fun i _ => (one i).2)) ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.pay y) (h.pay w)) (by norm_num)

theorem Live.line_bill {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) (k : Adj v x) :
    (∑ i, bonus (R i).card (q i)) ≤ 46585/100000*(p y+p z) + 73546/100000*p w := by
  let m := fun (i : I) (u : Cube n) => if u ∈ R i then q i else 0
  have hn (i : I) (u : Cube n) : 0 ≤ m i u := by unfold m; split <;> first | exact h.pieces i | exact le_rfl
  have one (i : I) :
      bonus (R i).card (q i) ≤ 46585/100000*(m i y+m i z)+73546/100000*m i w := by
    obtain ⟨u,_,sub⟩ := h.origin i
    by_cases small : (R i).card ≤ 1
    · rw [no_bonus _ small]
      linarith only [hn i y,hn i z,hn i w]
    have big : 2 ≤ (R i).card := by omega
    by_cases eq : (R i).card = 2
    · have fee : bonus (R i).card (q i) = 46585/100000*q i := by
        rw [eq]; norm_num [bonus,rate,increment]
      rw [fee]
      by_cases ey : y ∈ R i
      · rw [show m i y = q i from if_pos ey]
        linarith only [hn i z,hn i w]
      by_cases ez : z ∈ R i
      · rw [show m i z = q i from if_pos ez]
        linarith only [hn i y,hn i w]
      by_cases ew : w ∈ R i
      · rw [show m i w = q i from if_pos ew]
        linarith only [hn i y,hn i z,h.pieces i]
      have pair : R i ⊆ {v,x} := by
        intro r hr
        have e := h.active i hr
        rw [f.listing] at e
        simp only [mem_insert,mem_singleton] at e ⊢
        grind
      have both := full_pair pair big
      have z0 := sameK O u (outIdx O u) (sub (show v ∈ R i by rw [both]; simp))
        (sub (show x ∈ R i by rw [both]; simp))
      linarith only [z0,k.valK O]
    have cl := parity_classes f a b c O u ((R i).erase v)
      ((erase_subset _ _).trans sub) (stripLeaf (h.active i))
    have lim : ((R i).erase v).card ≤ 2 := by
      rcases cl with e|e <;> exact (card_le_card e).trans ((card_insert_le _ _).trans (by simp))
    have mv : v ∈ R i := by
      by_contra hnv
      rw [erase_eq_of_notMem hnv] at lim
      omega
    rw [card_erase_of_mem mv] at lim
    have e : (R i).card = 3 := by omega
    have eh : 2 ≤ ((R i).erase v).card := by rw [card_erase_of_mem mv]; omega
    rcases cl with j|j
    · have both := full_pair j eh
      have mx : x ∈ R i := mem_of_mem_erase (show x ∈ (R i).erase v by rw [both]; simp)
      have z0 := sameK O u (outIdx O u) (sub mv) (sub mx)
      linarith only [z0,k.valK O]
    have both := full_pair j eh
    have my : y ∈ R i := mem_of_mem_erase (show y ∈ (R i).erase v by rw [both]; simp)
    have mw : w ∈ R i := mem_of_mem_erase (show w ∈ (R i).erase v by rw [both]; simp)
    rw [show m i y = q i from if_pos my,show m i w = q i from if_pos mw,e]
    norm_num [bonus,rate,increment]
    linarith only [hn i z]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => one i)) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (h.pay y) (h.pay z)) (by norm_num))
    (mul_le_mul_of_nonneg_left (h.pay w) (by norm_num))

theorem Block.rotate {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    (f : Block A x y z w) : Block A y z w x := by
  refine ⟨f.listing.trans ?_,f.count⟩
  ext u
  simp only [mem_insert,mem_singleton]
  tauto

theorem Live.swapD0 {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R) (hv : v ∉ A) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) (k : Adj x v) (l : Adj z v) :
    (∑ i, bonus (R i).card (q i)) ≤ 46585/100000*p w := by
  have e : insert v A = insert w {z,v,x,y} := by
    rw [f.listing]; ext u; simp only [mem_insert,mem_singleton]; tauto
  rw [e] at h
  obtain ⟨xy,xz,_,yz,_,_⟩ := f.separate
  obtain ⟨xv,yv,zv,_⟩ := f.fifth hv
  have g : Block {z,v,x,y} z v x y :=
    ⟨rfl,by simp [zv,Ne.symm xz,Ne.symm yz,Ne.symm xv,Ne.symm yv,xy]⟩
  exact (h.leaf_bill g l k.rev a b c.rev).1

theorem Live.swapD1 {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R) (hv : v ∉ A) (f : Block A x y z w)
    (a : Adj x y) (b : Adj y z) (c : Adj z w) (k : Adj y v) (l : Adj w v) :
    (∑ i, bonus (R i).card (q i)) ≤ 46585/100000*(p z+p v) := by
  have e : insert v A = insert x {y,z,w,v} := by
    rw [f.listing]; ext u; simp only [mem_insert,mem_singleton]; tauto
  rw [e] at h
  obtain ⟨_,_,_,yz,yw,zw⟩ := f.separate
  obtain ⟨_,yv,zv,wv⟩ := f.fifth hv
  have g : Block {y,z,w,v} y z w v := ⟨rfl,by simp [yz,yw,zw,yv,zv,wv]⟩
  exact (h.leaf_bill g b c l k.rev a).2

set_option maxHeartbeats 6000000 in
theorem Live.pathFive {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R)
    (hv : v ∉ A) (hn : (nextSet O v).Nonempty) (hs : nextSet O v ⊆ A)
    (f : Block A x y z w) (a : Adj x y) (b : Adj y z) (c : Adj z w)
    (t : let m := send p v (nextSet O v)
         (∑ u, m u * expSteps O u) ≤ 3*m x + 2*m y + m z) :
    settlesFive O p q R (costR (outIdx O v).card + 3*costR 1) := by
  have mass := h.totalFive hv f
  have potEq := h.expandFive hv f
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := f.separate
  obtain ⟨xv,yv,zv,wv⟩ := f.fifth hv
  dsimp only at t
  rw [dropFive O p hv hn hs] at t
  rw [a.valK O,b.valK O,c.valK O,via O a b,via O b c] at potEq
  have outer := mul_le_mul_of_nonneg_left (three O a b c) (mul_nonneg (h.pos x) (h.pos w))
  have base := h.basicFive f a b c
  unfold settlesFive
  rw [← count_next]
  rcases parity_classes f a b c O v _ (Subset.refl _) hs with cl|cl <;>
    rcases one_two hn cl with ht|ht|ht
  · have k : Adj x v := (toAdj (show x ∈ nextSet O v by rw [ht]; simp)).rev
    rw [k.valK O,via O a.rev k] at potEq
    simp [send,ht,xv,yv,zv,Ne.symm xy,Ne.symm xz] at t
    rw [ht,card_singleton]
    have num := five_p0 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,h.line_bill f a b c k.rev,
      outer,
      mul_le_mul_of_nonneg_left (three O b.rev a.rev k) (mul_nonneg (h.pos z) (h.pos v)),
      mul_le_mul_of_nonneg_left (chain4 O c.rev b.rev a.rev k) (mul_nonneg (h.pos w) (h.pos v))]
  · have k : Adj z v := (toAdj (show z ∈ nextSet O v by rw [ht]; simp)).rev
    rw [via O b k,k.valK O,via O c.rev k] at potEq
    simp [send,ht,xv,yv,zv,xz,yz] at t
    rw [ht,card_singleton]
    have num := five_p2 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,base,
      outer,
      mul_le_mul_of_nonneg_left (three O a b k) (mul_nonneg (h.pos x) (h.pos v))]
  · have k : Adj x v := (toAdj (show x ∈ nextSet O v by rw [ht]; simp)).rev
    have l : Adj z v := (toAdj (show z ∈ nextSet O v by rw [ht]; simp)).rev
    rw [k.valK O,via O a.rev k,l.valK O,via O c.rev l] at potEq
    simp [send,ht,xv,yv,zv,Ne.symm xy,Ne.symm xz,xz,yz] at t
    rw [ht,card_insert_of_notMem (by simp [xz]),card_singleton]
    have num := five_d0 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,h.swapD0 hv f a b c k l,
      outer]
  · have k : Adj y v := (toAdj (show y ∈ nextSet O v by rw [ht]; simp)).rev
    rw [via O a k,k.valK O,via O b.rev k] at potEq
    simp [send,ht,xv,yv,zv,xy,Ne.symm yz] at t
    rw [ht,card_singleton]
    have num := five_p1 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,base,
      outer,
      mul_le_mul_of_nonneg_left (three O c.rev b.rev k) (mul_nonneg (h.pos w) (h.pos v))]
  · have k : Adj w v := (toAdj (show w ∈ nextSet O v by rw [ht]; simp)).rev
    rw [via O c k,k.valK O] at potEq
    simp [send,ht,xv,yv,zv,xw,yw,zw] at t
    rw [ht,card_singleton]
    have num := five_p3 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,base,
      outer,
      mul_le_mul_of_nonneg_left (chain4 O a b c k) (mul_nonneg (h.pos x) (h.pos v)),
      mul_le_mul_of_nonneg_left (three O b c k) (mul_nonneg (h.pos y) (h.pos v))]
  · have k : Adj y v := (toAdj (show y ∈ nextSet O v by rw [ht]; simp)).rev
    have l : Adj w v := (toAdj (show w ∈ nextSet O v by rw [ht]; simp)).rev
    rw [via O a k,k.valK O,via O c l,l.valK O] at potEq
    simp [send,ht,xv,yv,zv,xy,Ne.symm yz,xw,yw,zw] at t
    rw [ht,card_insert_of_notMem (by simp [yw]),card_singleton]
    have num := five_d1 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,h.swapD1 hv f a b c k l,
      outer]

set_option maxHeartbeats 6000000 in
theorem Live.squareFive {n : ℕ} {v x y z w : Cube n} {A : Finset (Cube n)} {O : AUSO n}
    {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ} {R : I → Finset (Cube n)}
    (h : Live O (insert v A) p q R)
    (hv : v ∉ A) (hn : (nextSet O v).Nonempty) (hs : nextSet O v ⊆ A)
    (f : Block A x y z w) (a : Adj x y) (b : Adj y z) (c : Adj z w) (d : Adj w x)
    (t : let m := send p v (nextSet O v)
         (∑ u, m u * expSteps O u) ≤ 2*m x + 2*m y + m z) :
    settlesFive O p q R (costR (outIdx O v).card + (2*costR 1+costR 2)) := by
  have mass := h.totalFive hv f
  have potEq := h.expandFive hv f
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := f.separate
  obtain ⟨xv,yv,zv,wv⟩ := f.fifth hv
  dsimp only at t
  rw [dropFive O p hv hn hs] at t
  rw [a.valK O,b.valK O,c.valK O,via O a b,via O b c,d.rev.valK O] at potEq
  have one := square_single f a b c d O v _ hv (Subset.refl _) hs
  unfold settlesFive
  rw [← count_next]
  rcases parity_classes f a b c O v _ (Subset.refl _) hs with cl|cl <;>
    rcases one_two hn cl with ht|ht|ht
  · have k : Adj x v := (toAdj (show x ∈ nextSet O v by rw [ht]; simp)).rev
    rw [k.valK O,via O a.rev k,via O d k] at potEq
    simp [send,ht,xv,yv,zv,Ne.symm xy,Ne.symm xz] at t
    rw [ht,card_singleton]
    have num := five_s0 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,(h.leaf_bill f a b c d k.rev).2,
      mul_le_mul_of_nonneg_left (three O b.rev a.rev k) (mul_nonneg (h.pos z) (h.pos v))]
  · have k : Adj z v := (toAdj (show z ∈ nextSet O v by rw [ht]; simp)).rev
    rw [via O b k,k.valK O,via O c.rev k] at potEq
    simp [send,ht,xv,yv,zv,xz,yz] at t
    rw [ht,card_singleton]
    have num := five_s2 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,(h.leaf_bill f.rotate.rotate c d a b k.rev).2,
      mul_le_mul_of_nonneg_left (three O a b k) (mul_nonneg (h.pos x) (h.pos v))]
  · rw [ht,card_insert_of_notMem (by simp [xz]),card_singleton] at one
    omega
  · have k : Adj y v := (toAdj (show y ∈ nextSet O v by rw [ht]; simp)).rev
    rw [via O a k,k.valK O,via O b.rev k] at potEq
    simp [send,ht,xv,yv,zv,xy,Ne.symm yz] at t
    rw [ht,card_singleton]
    have num := five_s1 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,(h.leaf_bill f.rotate b c d a k.rev).2,
      mul_le_mul_of_nonneg_left (three O c.rev b.rev k) (mul_nonneg (h.pos w) (h.pos v))]
  · have k : Adj w v := (toAdj (show w ∈ nextSet O v by rw [ht]; simp)).rev
    rw [via O d.rev k,via O c k,k.valK O] at potEq
    simp [send,ht,xv,yv,zv,xw,yw,zw] at t
    rw [ht,card_singleton]
    have num := five_s3 (p x) (p y) (p z) (p w) (p v)
      (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.pos v) mass
    linarith only [mass,t,potEq,num,(h.leaf_bill f.backwards c.rev b.rev a.rev d.rev k.rev).2,
      mul_le_mul_of_nonneg_left (three O b c k) (mul_nonneg (h.pos y) (h.pos v))]
  · rw [ht,card_insert_of_notMem (by simp [yw]),card_singleton] at one
    omega


theorem star_num_five (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (mass : x+y+z+w=1) (m : ℝ) (hm : m ≤ 2*x+2*y+z ∨ m ≤ 1) :
    m + F 1 + 41/100 + reserveFive ≤
      3*costR 1 + (F x+F y+F z+F w) + edge*(z*(1-z)) := by
  have a := quadratic x hx (by linarith)
  have b := quadratic y hy (by linarith)
  have c := quadratic z hz (by linarith)
  have d := quadratic w hw (by linarith)
  have h1 : F 1 = 2588569969389/1250000000000 := by norm_num [F,hinge,max_def]
  rw [h1]
  unfold edge at a b c d
  norm_num only [costR,edge,reserveFive]
  rcases hm with hm|hm
  · have u := tangent_le (11/25) x (by norm_num)
    have v := tangent_le (11/25) y (by norm_num)
    have r := steep (11/250) z (by norm_num) (by linarith)
    have t := steep (9/125) w (by norm_num) (by linarith)
    unfold tangent at u v
    unfold earlyTangent edge at r t
    linarith only [hm,u,v,r,t,hz,hw,mass,sq_nonneg (w-9/125)]
  linarith only [a,b,c,d,hm,hz,mass,sq_nonneg (x-1/3),sq_nonneg (y-1/3),sq_nonneg (w-1/3)]



theorem Live.starFive {n : ℕ} {x y z w : Cube n} {A : Finset (Cube n)}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (h : Live O A p q R) (f : Block A x y z w)
    (a : Adj x z) (b : Adj y z) (c : Adj z w)
    (t : (∑ u, p u * expSteps O u) ≤ 2*p x+2*p y+p z ∨ (∑ u, p u * expSteps O u) ≤ 1) :
    settlesFive O p q R (3*costR 1) := by
  have num := star_num_five _ _ _ _ (h.pos x) (h.pos y) (h.pos z) (h.pos w) (h.total f) _ t
  rw [show 1-p z = p x+p y+p w by linarith only [h.total f]] at num
  unfold edge at num
  unfold settlesFive
  rw [h.expand f,a.valK O,b.valK O,c.valK O,via O a b.rev,via O b c,via O a c]
  linarith only [num,h.star_bill f a]

/- A single transfer separates the fifth-last vertex from the last
four. Keep the post-transfer distribution and the family accounts so
that the star case can be settled after the transfer. -/
set_option maxHeartbeats 2400000 in
theorem Live.peelFive {n : ℕ} {v : Cube n}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (hn : n ≤ 8) (S : Finset (Cube n)) (hv : v ∈ S)
    (hmin : ∀ u ∈ S, (topoRank O v).val ≤ (topoRank O u).val)
    (hnos : globalSink O ∉ S)
    (hclosed : ∀ v ∈ S, ∀ w, (topoRank O v).val < (topoRank O w).val →
      w ≠ globalSink O → w ∈ S)
    (h : Live O (insert (globalSink O) S) p q R) :
    ∃ (q' : Option I → ℝ) (R' : Option I → Finset (Cube n)),
      Live O (insert (globalSink O) (S.erase v)) (send p v (nextSet O v)) q' R' ∧
      ∀ b : ℝ, settlesFive O (send p v (nextSet O v)) q' R' b →
        settlesFive O p q R (costR (outIdx O v).card + b) := by
  classical
  have hp := h.mass
  have h0 := h.pos
  have hq := h.pieces
  have hpay := h.pay
  choose s past hr using h.origin
  simp only [mem_insert,not_or] at past
  have hs (u : Cube n) (hu : u ∉ S) (hg : u ≠ globalSink O) : p u = 0 :=
    h.supp u (by simp [hu,hg])
  have hR (i : I) (u : Cube n) (hu : u ∈ R i) (hg : u ≠ globalSink O) : u ∈ S :=
    (mem_insert.mp (h.active i hu)).resolve_left hg
  have hd : (outIdx O v).card ≠ 0 := fun h => hnos
    (((card_outIdx_eq_zero_iff O v).mp h) ▸ hv)
  let T := nextSet O v
  have hl : 1 ≤ T.card := by unfold T; rw [count_next]; omega
  have hm : T.card ≤ 8 := by
    unfold T
    rw [count_next]
    exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn
  have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
  have hp' := linear p v T hvt (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd'.ne',sub_add_cancel] at hp'
  have h0' (u : Cube n) : 0 ≤ send p v T u := by
    unfold send
    split
    · exact le_rfl
    split
    · exact add_nonneg (h0 _) (div_nonneg (h0 _) hd'.le)
    exact h0 _
  have hs' (u : Cube n) (hu : u ∉ S.erase v) (hg : u ≠ globalSink O) :
      send p v T u = 0 := by
    by_cases he : u = v
    · simp [send,he]
    have h : u ∉ S := fun h => hu (mem_erase.mpr ⟨he,h⟩)
    have ht : u ∉ T := fun hx => h (hclosed v hv u (ahead hx).1 hg)
    simp [send,he,ht,hs u h hg]
  have ht (i : I) (w : Cube n) (hw : w ∈ R i) :
      (topoRank O v).val ≤ (topoRank O w).val := by
    by_cases hg : w = globalSink O
    · rw [hg,topoRank_globalSink]
      have := (topoRank O v).isLt
      omega
    exact hmin w (hR i w hw hg)
  let W := qualified O v T
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range (T.card+1)) (adjustment T.card (p v))
    ⟨0,mem_range.mpr (by omega)⟩
  let g := adjustment T.card (p v) k
  have hgmax (j : ℕ) (hj : j ≤ T.card) : adjustment T.card (p v) j ≤ g :=
    hmax j (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hg : 0 ≤ g := by
    simpa [adjustment,increment] using hgmax 0 (Nat.zero_le _)
  have all := sum_le_sum (s := univ) fun i _ =>
    debit O (s i) v p (q i) (hq i) (h0 v) (R i) (hr i) (ht i) hm g hg hgmax
  have swap : (∑ i, ∑ w ∈ W, if w ∈ R i then q i else 0) =
      ∑ w ∈ W, ∑ i, if w ∈ R i then q i else 0 := sum_comm
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,swap] at all
  have bound := mul_le_mul_of_nonneg_left (hpay v) hg
  have bound' := mul_le_mul_of_nonneg_left (sum_le_sum (s := W) fun w _ => hpay w)
    (credit_nonneg T.card (h0 v))
  have z := localR O p v T hvt hl hm hp h0 hn (outIdx O v) rfl rfl W
    (fun w hw => (mem_filter.mp hw).2) k (Nat.le_of_lt_succ (mem_range.mp hk)) 0 (Or.inl rfl)
  let s' : Option I → Cube n := fun i => i.elim v s
  let q' : Option I → ℝ := fun i => i.elim (p v/T.card) q
  let R' : Option I → Finset (Cube n) := fun i => i.elim T (fun j => (R j).erase v)
  have hq' : ∀ i, 0 ≤ q' i := by
    rintro (_ | i)
    · exact div_nonneg (h0 _) hd'.le
    exact hq i
  have hr' : ∀ i, R' i ⊆ nextSet O (s' i) := by
    rintro (_ | i)
    · exact fun _ h => h
    exact fun _ h => hr i (mem_of_mem_erase h)
  have hpay' (w : Cube n) : (∑ i, if w ∈ R' i then q' i else 0) ≤ send p v T w := by
    rw [Fintype.sum_option]
    by_cases he : w = v
    · subst w
      simp [R',hvt,send]
    simp only [R',q',Option.elim_none,Option.elim_some,mem_erase,he,ne_eq,
      not_false_eq_true,true_and,send,if_false]
    by_cases hw : w ∈ T
    · have e : (if w ∈ T then p v/T.card else 0) = p v/T.card := if_pos hw
      rw [if_pos hw,add_comm]
      exact add_le_add (hpay w) e.le
    simpa [hw] using hpay w
  have hR' : ∀ i, ∀ w ∈ R' i, w ≠ globalSink O → w ∈ S.erase v := by
    rintro (_ | i) w hw hg
    · exact mem_erase.mpr ⟨fun e => hvt (e ▸ (show w ∈ T from hw)),
        hclosed v hv w (ahead (show w ∈ T from hw)).1 hg⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hw).1,hR i w (mem_of_mem_erase hw) hg⟩
  have past' : ∀ i, s' i ≠ globalSink O ∧ s' i ∉ S.erase v := by
    rintro (_|i)
    · exact ⟨fun e => hnos (e ▸ hv),notMem_erase _ _⟩
    exact ⟨(past i).1,fun e => (past i).2 (mem_of_mem_erase e)⟩
  refine ⟨q',R',⟨hp',h0',?_,hq',?_,hpay',?_⟩,?_⟩
  · intro u hu
    rw [mem_insert,not_or] at hu
    exact hs' u hu.2 hu.1
  · intro i
    exact ⟨s' i,by rw [mem_insert,not_or]; exact past' i,hr' i⟩
  · intro i u hu
    rw [mem_insert]
    exact or_iff_not_imp_left.mpr (hR' i u hu)
  intro b step
  unfold settlesFive at step ⊢
  change (∑ u, send p v T u * expSteps O u) + F 1 + (∑ i, bonus (R' i).card (q' i)) +
      reserveFive ≤ b + pot O (send p v T) at step
  rw [Fintype.sum_option] at step
  simp only [R',q',Option.elim_none,Option.elim_some] at step
  have drop : (∑ u, send p v T u * expSteps O u) =
      (∑ u, p u * expSteps O u) - p v := by
    rw [linear p v T hvt (expSteps O),next_exp O v hd]
    change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
    ring
  rw [drop] at step
  rw [← count_next O v]
  linarith only [step,z,all,bound,bound']

/- Separate the first nonsink of the five-vertex suffix. Dispatch the
last four by their shape. For a path with an interior sink use whichever
ordering of its two ends gives the larger upper estimate. -/
set_option maxHeartbeats 3200000 in
theorem finishFive {n : ℕ}
    {O : AUSO n} {I : Type} [Fintype I] {p : Cube n → ℝ} {q : I → ℝ}
    {R : I → Finset (Cube n)}
    (hn : n ≤ 8) (U : Finset (Cube n)) (four : U.card = 4)
    (hu : globalSink O ∉ U)
    (up : ∀ v ∈ U, ∀ u, (topoRank O v).val < (topoRank O u).val →
      u ≠ globalSink O → u ∈ U)
    (live : Live O (insert (globalSink O) U) p q R) :
    settlesFive O p q R (∑ u ∈ U, costR (outIdx O u).card) := by
  classical
  obtain ⟨v,hv,hmin⟩ := exists_min_image U (fun u => (topoRank O u).val)
    (card_pos.mp (by omega))
  let S := U.erase v
  have k : S.card = 3 := by unfold S; rw [card_erase_of_mem hv,four]
  have hnos : globalSink O ∉ S := fun he => hu (mem_of_mem_erase he)
  have closed (u : Cube n) (h : u ∈ S) (w : Cube n)
      (a : (topoRank O u).val < (topoRank O w).val) (b : w ≠ globalSink O) : w ∈ S := by
    have r := mem_of_mem_erase h
    exact mem_erase.mpr ⟨fun e => (not_lt_of_ge (hmin u r)) (e ▸ a),up _ r w a b⟩
  let w := globalSink O
  let B := insert w S
  have ng : v ≠ globalSink O := fun e => hu (e ▸ hv)
  have vb : v ∉ B := by simp [B,S,w,ng]
  have nv : (nextSet O v).Nonempty :=
    card_pos.mp (by rw [count_next]; exact Nat.pos_of_ne_zero (mt (card_outIdx_eq_zero_iff O v).mp ng))
  have sub : nextSet O v ⊆ B := by
    intro u mem
    apply mem_insert.mpr
    refine or_iff_not_imp_left.mpr (fun e => mem_erase.mpr ⟨?_,up _ hv u (ahead mem).1 e⟩)
    intro e
    subst u
    exact (lt_irrefl _) (ahead mem).1
  have original : Live O (insert v B) p q R := by
    unfold B S w
    rw [Finset.insert_comm,insert_erase hv]
    exact live
  obtain ⟨q',R',h,recover⟩ := live.peelFive hn U hv hmin hu up
  let m := send p v (nextSet O v)
  change Live O B m q' R' at h
  have middle {a b c d : Cube n} (g : Block B a b c d) (ab : Adj a b) (bc : Adj b c)
      (cd : Adj c d) (t : (∑ u, m u * expSteps O u) ≤ 2*m a+m b+m d) :
      settlesFive O p q R (costR (outIdx O v).card + 3*costR 1) := by
    rcases le_total (m d) (m a) with e|e
    · exact Live.pathFive original vb nv sub g ab bc cd (by
        change _ ≤ 3*m a + 2*m b + m c
        linarith only [t,e,h.pos b,h.pos c])
    exact Live.pathFive original vb nv sub g.backwards cd.rev bc.rev ab.rev (by
      change _ ≤ 3*m d + 2*m c + m b
      linarith only [t,e,h.pos c])
  rw [← sum_erase_add _ (fun u => costR (outIdx O u).card) hv,add_comm]
  change settlesFive O p q R (costR (outIdx O v).card + (∑ u ∈ S, costR (outIdx O u).card))
  obtain ⟨x,y,z,eq,tx,ty,tz⟩ := separate_last O S k hnos closed
  have count : B.card = 4 := by unfold B w; rw [card_insert_of_notMem hnos,k]
  have f : Block B x y z w := by
    refine ⟨?_,count⟩
    unfold B
    rw [eq]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := f.separate
  have nx : (nextSet O x).Nonempty :=
    card_pos.mp (by rw [count_next]; exact Nat.pos_of_ne_zero (mt (card_outIdx_eq_zero_iff O x).mp xw))
  have ny : (nextSet O y).Nonempty :=
    card_pos.mp (by rw [count_next]; exact Nat.pos_of_ne_zero (mt (card_outIdx_eq_zero_iff O y).mp yw))
  obtain ⟨dz,ez,az⟩ := only_next O tz
  have ew : expSteps O w = 0 := expSteps_eq_zero_of_card_zero O
    ((card_outIdx_eq_zero_iff O w).mpr rfl)
  change expSteps O z = 1 + expSteps O w at ez
  have bill : (∑ u ∈ S, costR (outIdx O u).card) =
      costR (outIdx O x).card + costR (outIdx O y).card + costR (outIdx O z).card := by
    rw [eq,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton,add_assoc]
  rw [bill,dz]
  change nextSet O y ⊆ {z,w} at ty
  change nextSet O x ⊆ {y,z,w} at tx
  change Adj z w at az
  rcases one_two ny ty with yy|yy|yy
  · obtain ⟨dy,ey,ay⟩ := only_next O yy
    rw [dy]
    rcases choices O nx tx ay az with xx|xx|xx|xx
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply Live.pathFive original vb nv sub f ax ay az
      change (∑ u, m u * expSteps O u) ≤ 3*m x+2*m y+m z
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply recover
      apply h.starFive f ax ay az
      left
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      have g : Block B y z w x := by
        refine ⟨f.listing.trans ?_,count⟩
        ext u
        simp only [mem_insert,mem_singleton]
        tauto
      apply middle g ay az ax.rev
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    obtain ⟨dx,ex,ax,bx⟩ := two_next O yw xx
    rw [dx,show costR 2+costR 1+costR 1 = 2*costR 1+costR 2 by ring]
    apply Live.squareFive original vb nv sub f ax ay az bx.rev
    change (∑ u, m u * expSteps O u) ≤ 2*m x+2*m y+m z
    rw [h.mean f,ex,ey,ez,ew]
    linarith
  · obtain ⟨dy,ey,ay⟩ := only_next O yy
    rw [dy]
    have tx' : nextSet O x ⊆ {y,w,z} := by
      intro u hu
      have u' := tx hu
      simp only [mem_insert,mem_singleton] at u' ⊢
      exact u'.imp_right Or.symm
    have g : Block B x y w z := by
      refine ⟨f.listing.trans ?_,count⟩
      ext u
      simp only [mem_insert,mem_singleton]
      tauto
    rcases choices O nx tx' ay az.rev with xx|xx|xx|xx
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply middle g ax ay az.rev
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      apply recover
      apply h.starFive g ax ay az.rev
      right
      rw [h.mean f,ex,ey,ez,ew]
      linarith only [h.total f,h.pos w]
    · obtain ⟨dx,ex,ax⟩ := only_next O xx
      rw [dx,show costR 1+costR 1+costR 1 = 3*costR 1 by ring]
      have g' : Block B x z w y := by
        refine ⟨f.listing.trans ?_,count⟩
        ext u
        simp only [mem_insert,mem_singleton]
        tauto
      apply middle g' ax az ay.rev
      rw [h.mean f,ex,ey,ez,ew]
      linarith
    obtain ⟨dx,ex,ax,bx⟩ := two_next O yz xx
    rw [dx,show costR 2+costR 1+costR 1 = 2*costR 1+costR 2 by ring]
    have g' : Block B y x z w := by
      refine ⟨f.listing.trans ?_,count⟩
      ext u
      simp only [mem_insert,mem_singleton]
      tauto
    apply Live.squareFive original vb nv sub g' ax.rev bx az ay.rev
    change (∑ u, m u * expSteps O u) ≤ 2*m y+2*m x+m z
    rw [h.mean f,ex,ey,ez,ew]
    linarith only [h.pos y]
  exact (no_pair O az (by rw [yy]; simp) (by rw [yy]; simp) (x := y)).elim




end
end LastFour

namespace FamilyWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk SiblingWalk
noncomputable section


/-- The sweep stops at four nonsinks to settle the last five vertices jointly.
Three nonsinks use the earlier four-vertex estimate, and shorter suffixes
retain the final-transfer credit from PR #696. -/
def reserveFor (m : ℕ) : ℝ :=
  if 4 ≤ m then LastFour.reserveFive else if 3 ≤ m then LastFour.reserve else if m = 0 then 0 else closeCredit

set_option maxHeartbeats 2000000 in

theorem sweepR {n : ℕ} (O : AUSO n) (hn : n ≤ 8)
    (S : Finset (Cube n))
    (p : Cube n → ℝ) (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hs : ∀ u, u ∉ S → u ≠ globalSink O → p u = 0)
    (hnos : globalSink O ∉ S)
    (hclosed : ∀ v ∈ S, ∀ w, (topoRank O v).val < (topoRank O w).val →
      w ≠ globalSink O → w ∈ S)
    (I : Type) [Fintype I] (s : I → Cube n) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (R : I → Finset (Cube n)) (hr : ∀ i, R i ⊆ nextSet O (s i))
    (hpay : ∀ u, (∑ i, if u ∈ R i then q i else 0) ≤ p u)
    (hR : ∀ i, ∀ u ∈ R i, u ≠ globalSink O → u ∈ S)
    (past : ∀ i, s i ≠ globalSink O ∧ s i ∉ S) :
    (∑ u, p u * expSteps O u) + F 1 + (∑ i, bonus (R i).card (q i)) +
      reserveFor S.card ≤
      (∑ u ∈ S, costR (outIdx O u).card) + pot O p := by
  classical
  induction S using Finset.strongInductionOn generalizing p I with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hS
    · subst S
      have hg (i : I) : bonus (R i).card (q i) = 0 := by
        have hsub : R i ⊆ {globalSink O} := by
          intro u hu
          rw [Finset.mem_singleton]
          exact Classical.byContradiction fun he => notMem_empty _ (hR i u hu he)
        have hsize := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hsize
        exact no_bonus _ (by omega) _
      rw [card_empty,show reserveFor 0 = 0 by norm_num [reserveFor],add_zero,sum_empty,zero_add,sum_eq_zero (fun i _ => hg i),add_zero]
      exact (terminal O p hp (fun u hu => hs u (notMem_empty _) hu)).le
    have hLive : LastFour.Live O (insert (globalSink O) S) p q R := by
      refine ⟨hp,h0,?_,hq,?_,hpay,?_⟩
      · intro u hu
        rw [mem_insert,not_or] at hu
        exact hs u hu.2 hu.1
      · intro i
        exact ⟨s i,by rw [mem_insert,not_or]; exact past i,hr i⟩
      intro i u hu
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (hR i u hu)
    by_cases four : S.card = 4
    · rw [four,show reserveFor 4 = LastFour.reserveFive by norm_num [reserveFor]]
      exact LastFour.finishFive hn S four hnos hclosed hLive
    by_cases three : S.card = 3
    · rw [three,show reserveFor 3 = LastFour.reserve by norm_num [reserveFor]]
      exact LastFour.finish S three hnos hclosed hLive
    obtain ⟨v,hv,hmin⟩ := exists_min_image S (fun u => (topoRank O u).val) hS
    have hd : (outIdx O v).card ≠ 0 := fun h => hnos
      (((card_outIdx_eq_zero_iff O v).mp h) ▸ hv)
    let T := nextSet O v
    have hl : 1 ≤ T.card := by unfold T; rw [count_next]; omega
    have hm : T.card ≤ 8 := by
      unfold T
      rw [count_next]
      exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn
    have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
    have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
    have hp' := linear p v T hvt (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd'.ne',sub_add_cancel] at hp'
    have h0' (u : Cube n) : 0 ≤ send p v T u := by
      unfold send
      split
      · exact le_rfl
      split
      · exact add_nonneg (h0 _) (div_nonneg (h0 _) hd'.le)
      exact h0 _
    have hs' (u : Cube n) (hu : u ∉ S.erase v) (hg : u ≠ globalSink O) :
        send p v T u = 0 := by
      by_cases he : u = v
      · simp [send,he]
      have h : u ∉ S := fun h => hu (mem_erase.mpr ⟨he,h⟩)
      have ht : u ∉ T := fun hx => h (hclosed v hv u (ahead hx).1 hg)
      simp [send,he,ht,hs u h hg]
    have hc (u : Cube n) (hu : u ∈ S.erase v) (w : Cube n)
        (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) :
        w ∈ S.erase v := by
      have hh := (mem_erase.mp hu).2
      refine mem_erase.mpr ⟨?_,hclosed u hh w hw hg⟩
      intro he
      subst w
      exact (not_lt_of_ge (hmin u hh)) hw
    have ht (i : I) (w : Cube n) (hw : w ∈ R i) :
        (topoRank O v).val ≤ (topoRank O w).val := by
      by_cases hg : w = globalSink O
      · rw [hg,topoRank_globalSink]
        have := (topoRank O v).isLt
        omega
      exact hmin w (hR i w hw hg)
    let W := qualified O v T
    obtain ⟨k,hk,hmax⟩ := exists_max_image (range (T.card+1)) (adjustment T.card (p v))
      ⟨0,mem_range.mpr (by omega)⟩
    let g := adjustment T.card (p v) k
    have hgmax (j : ℕ) (hj : j ≤ T.card) : adjustment T.card (p v) j ≤ g :=
      hmax j (mem_range.mpr (Nat.lt_succ_of_le hj))
    have hg : 0 ≤ g := by
      simpa [adjustment,increment] using hgmax 0 (Nat.zero_le _)
    have all := sum_le_sum (s := univ) fun i _ =>
      debit O (s i) v p (q i) (hq i) (h0 v) (R i) (hr i) (ht i) hm g hg hgmax
    have swap : (∑ i, ∑ w ∈ W, if w ∈ R i then q i else 0) =
        ∑ w ∈ W, ∑ i, if w ∈ R i then q i else 0 := sum_comm
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,swap] at all
    have bound := mul_le_mul_of_nonneg_left (hpay v) hg
    have bound' := mul_le_mul_of_nonneg_left (sum_le_sum (s := W) fun w _ => hpay w)
      (credit_nonneg T.card (h0 v))
    let c := if S.erase v = ∅ then closeCredit else 0
    have ready : c = 0 ∨
        (T.card = 1 ∧ p v + (∑ u ∈ T, p u) = 1 ∧ c = closeCredit) := by
      by_cases he : S.erase v = ∅
      · have e : T ⊆ {globalSink O} := by
          intro u hu
          rw [Finset.mem_singleton]
          by_contra hu'
          have a := hclosed v hv u (ahead (show u ∈ nextSet O v from hu)).1 hu'
          have b : u ≠ v := by rintro rfl; exact hvt hu
          exact notMem_empty u (he ▸ (mem_erase.mpr ⟨b,a⟩ : u ∈ S.erase v))
        have ee : T = {globalSink O} := eq_of_subset_of_card_le e (by simpa using hl)
        refine Or.inr ⟨by rw [ee,Finset.card_singleton],?_,if_pos he⟩
        rw [← sum_insert hvt, ← hp]
        apply sum_subset (subset_univ _)
        intro u _ hu
        have ne : u ≠ v := fun h => hu (mem_insert.mpr (Or.inl h))
        apply hs u
        · intro a
          exact notMem_empty u (he ▸ (mem_erase.mpr ⟨ne,a⟩ : u ∈ S.erase v))
        · rintro rfl
          exact hu (mem_insert.mpr (Or.inr (by rw [ee]; simp)))
      · exact Or.inl (if_neg he)
    have z := localR O p v T hvt hl hm hp h0 hn (outIdx O v) rfl rfl W
      (fun w hw => (mem_filter.mp hw).2) k (Nat.le_of_lt_succ (mem_range.mp hk)) c ready
    let s' : Option I → Cube n := fun i => i.elim v s
    let q' : Option I → ℝ := fun i => i.elim (p v/T.card) q
    let R' : Option I → Finset (Cube n) := fun i => i.elim T (fun j => (R j).erase v)
    have hq' : ∀ i, 0 ≤ q' i := by
      rintro (_ | i)
      · exact div_nonneg (h0 _) hd'.le
      exact hq i
    have hr' : ∀ i, R' i ⊆ nextSet O (s' i) := by
      rintro (_ | i)
      · exact fun _ h => h
      exact fun _ h => hr i (mem_of_mem_erase h)
    have hpay' (w : Cube n) : (∑ i, if w ∈ R' i then q' i else 0) ≤ send p v T w := by
      rw [Fintype.sum_option]
      by_cases he : w = v
      · subst w
        simp [R',hvt,send]
      simp only [R',q',Option.elim_none,Option.elim_some,mem_erase,he,ne_eq,
        not_false_eq_true,true_and,send,if_false]
      by_cases hw : w ∈ T
      · have e : (if w ∈ T then p v/T.card else 0) = p v/T.card := if_pos hw
        rw [if_pos hw,add_comm]
        exact add_le_add (hpay w) e.le
      simpa [hw] using hpay w
    have hR' : ∀ i, ∀ w ∈ R' i, w ≠ globalSink O → w ∈ S.erase v := by
      rintro (_ | i) w hw hg
      · exact mem_erase.mpr ⟨fun e => hvt (e ▸ (show w ∈ T from hw)),
          hclosed v hv w (ahead (show w ∈ T from hw)).1 hg⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hw).1,hR i w (mem_of_mem_erase hw) hg⟩
    have past' : ∀ i, s' i ≠ globalSink O ∧ s' i ∉ S.erase v := by
      rintro (_|i)
      · exact ⟨fun e => hnos (e ▸ hv),notMem_erase _ _⟩
      exact ⟨(past i).1,fun e => (past i).2 (mem_of_mem_erase e)⟩
    have step := ih (S.erase v) (erase_ssubset hv) (send p v T) hp' h0' hs'
      (fun he => hnos (mem_of_mem_erase he)) hc (Option I) s' q' hq' R' hr' hpay' hR' past'
    rw [Fintype.sum_option] at step
    simp only [R',q',Option.elim_none,Option.elim_some] at step
    have drop : (∑ u, send p v T u * expSteps O u) =
        (∑ u, p u * expSteps O u) - p v := by
      rw [linear p v T hvt (expSteps O),next_exp O v hd]
      change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
      ring
    rw [drop] at step
    have bills := sum_erase_add _ (fun u => costR (outIdx O u).card) hv
    have idT : T.card = (outIdx O v).card := count_next O v
    rw [← idT] at bills
    have addC : c + reserveFor (S.erase v).card = reserveFor S.card := by
      have pos := card_pos.mpr hS
      unfold c reserveFor
      simp only [← card_eq_zero,card_erase_of_mem hv]
      split_ifs <;> first | omega | simp
    linarith only [step,bills,z,all,bound,bound',addC]

theorem afterR {n : ℕ} (O : AUSO n) (hn : n ≤ 8)
    (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    expSteps O v + F 1 + bonus (outIdx O v).card (1/((outIdx O v).card:ℝ)) ≤
      (∑ u ∈ (univ.filter (fun u => (topoRank O v).val < (topoRank O u).val)).erase
        (globalSink O), costR (outIdx O u).card) + 1 +
        (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
  classical
  let T := nextSet O v
  let p := fun u => if u ∈ T then 1/(T.card:ℝ) else 0
  let S := (univ.filter (fun u => (topoRank O v).val < (topoRank O u).val)).erase (globalSink O)
  have hdp : 0 < (T.card:ℝ) := by
    unfold T
    rw [count_next]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hp : ∑ u, p u = 1 := by
    unfold p
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ 1 hdp.ne'
  have h0 (u : Cube n) : 0 ≤ p u := by unfold p; split <;> positivity
  have hs (u : Cube n) (hu : u ∉ S) (h : u ≠ globalSink O) : p u = 0 := by
    apply if_neg
    intro h'
    exact hu (mem_erase.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,(ahead h').1⟩⟩)
  have hc (u : Cube n) (hu : u ∈ S) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) : w ∈ S :=
    mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp (mem_erase.mp hu).2).2 hw⟩⟩
  have hz := sweepR O hn S p hp h0 hs (notMem_erase _ _) hc
    Unit (fun _ => v) (fun _ => 1/(T.card:ℝ)) (fun _ => by positivity) (fun _ => T)
    (fun _ _ h => h) (fun u => by simp [p])
    (fun _ u hu h => mem_erase.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,(ahead hu).1⟩⟩)
    (fun _ => ⟨mt (card_outIdx_eq_zero_iff O v).mpr hd,
      fun a => (lt_irrefl _) (mem_filter.mp (mem_erase.mp a).2).2⟩)
  rw [Fintype.sum_unique (ι := Unit)] at hz
  have hpair : pair O p p = 0 := by
    apply vanish
    intro u w hu hw
    have a : u ∈ T := by by_contra h; exact hu (if_neg h)
    have b : w ∈ T := by by_contra h; exact hw (if_neg h)
    exact sameK O v (outIdx O v) a b
  have hpot : pot O p = (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
    rw [pot,hpair,zero_div,add_zero]
    have he (u : Cube n) : F (p u) = if u ∈ T then F (1/(T.card:ℝ)) else 0 := by
      by_cases ht : u ∈ T <;> simp [p,ht]
    simp_rw [he]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    unfold T
    rw [count_next]
  have he : expSteps O v = 1 + ∑ u, p u * expSteps O u := by
    rw [next_exp O v hd]
    unfold p
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,← mul_sum]
    unfold T
    ring
  rw [hpot,show T.card = (outIdx O v).card from count_next O v] at hz
  change _ ≤ (∑ u ∈ S, costR (outIdx O u).card) + 1 + _
  have cp : 0 ≤ reserveFor S.card := by
    unfold reserveFor closeCredit LastFour.reserve LastFour.reserveFive
    split_ifs <;> norm_num
  linarith only [hz,he,cp]


end
end FamilyWalk

/-!
Quadratic entropy correction for Random-Edge by @jamesl34j.
Starts from @UplinkDimitri's #12965, assembled from #12959 through #12964
on PR #696 (43ac7020). Earlier steps include #11228, #11255 and @tgg6956g2z-bot's
#9586. The expanded scale interval below reuses the scalar proof of #12965.

For a positive edge ratio t = head / tail, keeping a quadratic remainder
in log t on [3/10,1] yields an affine lower bound for h(1,t) at any
parameter r in [0,2/5]. The scale is L-gain*r and the loss in the intercept
is only gain*r^2/2, where L = log 2. Rescale the suffix labels to match.
Theorems TiltFlow.estimate_more and TiltNumbers.degree_bound use this saving.
-/

namespace TiltEdge
open Real Set EdgeEntropy
noncomputable section

def gain : ℝ := 193147 / 1000000
def slope (r : ℝ) := log 2 - gain*r
def loss (r : ℝ) := gain*r^2/2

theorem gain_pos : 0 < gain := by norm_num [gain]

private def gap (t : ℝ) := h 1 t - (2+log t)*log 2 - gain*(t-1-log t)

private theorem derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt gap (log (1+t) - log t - log 2 / t - gain*(1-1/t)) t := by
  have h1 := (hasDerivAt_id' t).const_add 1
  have h2 := hasDerivAt_log ht.ne'
  have H := ((((h1.mul (h1.log (by dsimp; linarith : 1+t ≠ 0))).sub_const (1*log 1)).sub
    ((hasDerivAt_id' t).mul h2)).sub ((h2.const_add 2).mul_const (log 2))).sub
      ((((hasDerivAt_id' t).sub_const 1).sub h2).const_mul gain)
  apply HasDerivAt.congr_deriv H
  field_simp
  ring

theorem remainder {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    gain*(t-1-log t) ≤ h 1 t - (2+log t)*log 2 := by
  have hd : DifferentiableOn ℝ gap (Ioc 0 1) := fun _ hx =>
    (derivative hx.1).differentiableAt.differentiableWithinAt
  have anti : AntitoneOn gap (Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro x hx
    have hh : x ∈ Ioc (0:ℝ) 1 := interior_subset hx
    have hp := hh.1
    rw [(derivative hp).deriv]
    have b := log_le_sub_one_of_pos (show 0 < (1+x)/(2*x) by positivity)
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hp.ne'] at b
    have g : gain ≤ log 2 - 1/2 := by unfold gain; linarith only [log_two_gt_d9]
    have c := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hh.2)
    field_simp at b ⊢
    nlinarith only [b,c]
  have a := anti (mem_Ioc.mpr ⟨ht,hu⟩) (mem_Ioc.mpr ⟨zero_lt_one,le_rfl⟩) hu
  rw [show gap 1 = 0 by norm_num [gap,h]] at a
  exact sub_nonneg.mp a

private def diff (x : ℝ) := x*(log (1+x)-log x) - gain*log x

private theorem diff_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt diff (log (1+x)-log x - 1/(1+x) - gain/x) x := by
  have a := hasDerivAt_id' x
  have b := (a.const_add 1).log (by positivity)
  have d := hasDerivAt_log hx.ne'
  apply HasDerivAt.congr_deriv ((a.mul (b.sub d)).sub (d.const_mul gain))
  simp only [Pi.sub_apply]
  field_simp
  ring

private theorem compare {x : ℝ} (hl : 3/10 ≤ x) (hu : x ≤ 1) :
    diff x ≤ log 2 := by
  have hd : DifferentiableOn ℝ diff (Icc (3/10) 1) := fun t ht =>
    (diff_deriv (show 0 < t by linarith only [ht.1])).differentiableAt.differentiableWithinAt
  have mono : MonotoneOn diff (Icc (3/10) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuousOn (hd.mono interior_subset) ?_
    intro t ht
    obtain ⟨hl',hu'⟩ := (show t ∈ Icc (3/10:ℝ) 1 from interior_subset ht)
    have hp : 0 < t := by linarith
    rw [(diff_deriv hp).deriv]
    have h0 : 0 ≤ (1-t)/(2*t) := div_nonneg (by linarith) (by positivity)
    have h1 := EarlierCutoff.log_lower_cubic _ h0
    rw [show 1+(1-t)/(2*t) = (1+t)/(2*t) by field_simp; ring,
      log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne'] at h1
    have h2 : 2*(1-t)/(1+3*t) ≤ log (1+t)-(log 2+log t) := by
      refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_right (by positivity)).trans h1)
      field_simp
      ring
    have h3 : 0 ≤ -193147+727412*t-79441*t^2 := by
      nlinarith only [hl',mul_nonneg hp.le (sub_nonneg.mpr hu')]
    have h4 : 0 ≤ 693147/1000000 + 2*(1-t)/(1+3*t) - 1/(1+t) - gain/t := by
      unfold gain
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu') h3]
    linarith only [log_two_gt_d9,h2,h4]
  have hh := mono (mem_Icc.mpr ⟨hl,hu⟩) (mem_Icc.mpr ⟨by norm_num,le_rfl⟩) hu
  simpa [diff,show (1:ℝ)+1=2 by norm_num] using hh

private def quad (x : ℝ) := h 1 x - (2+log x)*log 2 - gain*(log x)^2/2

private theorem quad_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt quad ((diff x - log 2)/x) x := by
  have h1 := (hasDerivAt_id' x).const_add 1
  have h2 := hasDerivAt_log hx.ne'
  have H := ((((h1.mul (h1.log (by dsimp; linarith : 1+x ≠ 0))).sub_const (1*log 1)).sub
    ((hasDerivAt_id' x).mul h2)).sub ((h2.const_add 2).mul_const (log 2))).sub
      (((h2.pow 2).const_mul gain).div_const 2)
  apply HasDerivAt.congr_deriv H
  unfold diff
  norm_num
  field_simp
  ring

theorem quadratic {x : ℝ} (hl : 3/10 ≤ x) (hu : x ≤ 1) :
    gain*(log x)^2/2 ≤ h 1 x - (2+log x)*log 2 := by
  have hd : DifferentiableOn ℝ quad (Icc (3/10) 1) := fun t ht =>
    (quad_deriv (show 0 < t by linarith only [ht.1])).differentiableAt.differentiableWithinAt
  have anti : AntitoneOn quad (Icc (3/10) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuousOn (hd.mono interior_subset) ?_
    intro t ht
    obtain ⟨ll,uu⟩ := (show t ∈ Icc (3/10:ℝ) 1 from interior_subset ht)
    have hp : 0 < t := by linarith
    rw [(quad_deriv hp).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (compare ll uu)) hp.le
  have hh := anti (mem_Icc.mpr ⟨hl,hu⟩) (mem_Icc.mpr ⟨by norm_num,le_rfl⟩) hu
  rw [show quad 1 = 0 by norm_num [quad,h]] at hh
  exact sub_nonneg.mp hh

theorem tangent {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hu : r ≤ 2/5) :
    (2*log 2-loss r) + slope r*log t ≤ h 1 t := by
  have hg := gain_pos
  have hl : 0 ≤ loss r := by unfold loss; positivity
  by_cases hle : t ≤ 1
  · by_cases hb : 3/10 ≤ t
    · have a := mul_nonneg hg.le (sq_nonneg (log t+r))
      unfold slope loss
      linarith only [a,quadratic hb hle]
    · have a := log_le_sub_one_of_pos (show 0 < 10/3*t by positivity)
      rw [log_mul (by norm_num) ht.ne'] at a
      have b := EarlierCutoff.log_lower_cubic (7/3) (by norm_num)
      rw [show (1:ℝ)+7/3=10/3 by norm_num] at b
      have c : 0 ≤ t-1-(1-r)*log t := by
        linarith only [a,b,not_le.mp hb,mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr hu) (log_nonpos ht.le hle)]
      have d := mul_nonneg hg.le c
      unfold slope
      linarith only [hl,d,remainder ht hle]
  · have e := entropy_edge 1 t zero_lt_one ht
    rw [one_div, log_inv] at e
    have g := mul_nonneg (mul_nonneg hg.le hr) (log_nonneg (not_le.mp hle).le)
    unfold slope
    linarith only [hl,e,g]

theorem edge (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hu : r ≤ 2/5) :
    (2*log 2-loss r)*a - slope r*(a*log (a/b)) ≤ h a b := by
  have z := mul_le_mul_of_nonneg_left (tangent (div_pos hb ha) hr hu) ha.le
  unfold h at z ⊢
  rw [show (1:ℝ)+b/a=(a+b)/a by field_simp, log_div (show a+b ≠ 0 by positivity) ha.ne',
      log_div hb.ne' ha.ne', log_one] at z
  rw [log_div ha.ne' hb.ne']
  field_simp at z
  linarith only [z]

end
end TiltEdge

/- A variable slope in the per-edge entropy inequality.
   The transport and row accounting here adapt LocalFlow and AllSizes from
   desk #12965 (@UplinkDimitri), building on #9586 and PR #696. -/
namespace TiltFlow
open Real Finset SuffixRows SuffixTransport SuffixFlow EdgeEntropy TiltEdge
open Bio.RandomEdgeAUSO SuffixAUSO OrderedWalk
noncomputable section

def fee (t : ℝ) (x : ℕ → ℝ) (m j : ℕ) :=
  ∑ i ∈ range m, slope t * x (i+1) * b x (i+1) j * (-log (b x (i+1) j))

theorem fee_sum (t : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m+1), c x j * fee t x m j =
      slope t * ∑ i ∈ range m, x (i+1) * u x (i+1) := by
  unfold fee
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he := extend (x := x) (show i+1 ≤ m from mem_range.mp hi)
    (fun j => -log (b x (i+1) j))
  unfold u
  rw [← he, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem edge_sum (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2/5) {E : Type} [Fintype E] (p q : E → ℕ) (x w : ℕ → ℝ) (j : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (ho : ∀ e, p e ≤ q e) (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0) :
    (2*log 2-loss t)*steps x w p j - slope t*drift x w p q j ≤
      ∑ e, h (w (p e)*b x (p e) j) (w (q e)*b x (q e) j) := by
  unfold steps drift
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  by_cases ha : w (p e)*b x (p e) j = 0
  · simp [ha,h]
  have hp := left_ne_zero_of_mul ha
  have hj := right_ne_zero_of_mul ha
  have hj' : j ≤ p e := le_of_not_gt (fun ht => hj (off _ _ ht))
  have hne := (ratio hx (p e) (q e) j (ho e) hj' hj).1
  exact TiltEdge.edge _ _ t (lt_of_le_of_ne (mul_nonneg (hw _) (SuffixRows.nonneg hx _ _)) (Ne.symm ha))
    (mul_pos (lt_of_le_of_ne (hw _) (reach e hp).symm)
      (lt_of_le_of_ne (SuffixRows.nonneg hx _ _) hne.symm)) ht hu

def levy (t x : ℝ) (k : ℕ) := log x + (2*log 2 - loss t)*k

def debt (t : ℝ) (x w : ℕ → ℝ) (d : ℕ → ℕ) (m j : ℕ) :=
  ∑ i ∈ range m, levy t (x (i+1)) (d (i+1)) * (w (i+1)*b x (i+1) j)

theorem refund {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (m j : ℕ)
    (hm : 0 < m) (hj : j ≤ m) (hl : 10/7 ≤ x m) :
    let R := ∑ i ∈ range m, x (i+1) * b x (i+1) j
    R * log R ≤ -(20/27)*b x m j := by
  intro R
  have eq : R + b x m j = 1 := by
    have aux : ∀ k : ℕ, (∑ i ∈ range k, x (i+1) * b x (i+1) j) + b x k j =
        if j ≤ k then 1 else 0 := by
      intro k
      induction k with
      | zero => simp [b]
      | succ k ih =>
        rw [sum_range_succ]
        have h := birth hx k j
        by_cases e : j = k+1
        · subst j
          simp only [if_pos,le_refl,Nat.not_succ_le_self,if_false] at ih h ⊢
          linarith
        rw [if_neg e] at h
        simp only [show (j ≤ k+1) ↔ (j ≤ k) by omega]
        linarith
    exact (aux m).trans (if_pos hj)
  have hb := SuffixRows.nonneg hx m j
  have floor : x m * b x m j ≤ R := by
    unfold R
    cases m with
    | zero => omega
    | succ k =>
      rw [sum_range_succ]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
        mul_nonneg (hx _) (SuffixRows.nonneg hx _ _))
  have hR : 10/17 ≤ R := by linarith only [floor,eq,mul_le_mul_of_nonneg_right hl hb]
  have hp : 0 < R := by linarith
  have h0 : 0 ≤ b x m j / R := div_nonneg hb hp.le
  have q := EarlierCutoff.log_lower_cubic _ h0
  have he : 1+b x m j / R = R⁻¹ := by field_simp; linarith only [eq]
  rw [he,log_inv] at q
  have he' : 2*b x m j/(1+R) ≤ -log R := by
    refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_right (by positivity)).trans q)
    field_simp
    nlinarith only [congrArg (fun z => z*b x m j) eq]
  have h : 20/27*b x m j ≤ R*(2*b x m j/(1+R)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hR hb]
  linarith only [h,mul_le_mul_of_nonneg_left he' hp.le]

theorem per_label (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2/5) (hL : 0 < slope t) {E : Type} [Fintype E] (n m j : ℕ) (r : Bio.RandomEdgeAUSO.Cube n ≃ Fin m)
    (p q : E → ℕ) (d : ℕ → ℕ) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = slope t * x i)
    (ho : ∀ e, p e ≤ q e) (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1))) :
    0 < m → j ≤ m → 10/7 ≤ x m →
    debt t x w d m j + slope t * (20/27*b x m j) ≤ fee t x m j + slope t * drift x w p q j := by
  intro hm hj hl
  let a := fun i => w i * b x i j
  let y := fun i => x i * b x i j
  have hwp : ∀ i, 0 ≤ w i := fun i => (hw i).symm ▸ mul_nonneg hL.le (hx i)
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (hwp i) (SuffixRows.nonneg hx i j)
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (hx i) (SuffixRows.nonneg hx i j)
  have hs : ∀ i, 0 < a i → 0 < y i := by
    intro i hi
    unfold a at hi
    rw [hw, mul_assoc] at hi
    exact pos_of_mul_pos_right hi hL.le
  have hg := cube_gibbs (fun v => a ((r v).val+1)) (fun v => y ((r v).val+1))
    (fun _ => ha _) (fun _ => hy _) (fun _ => hs _)
  have sumR (f : ℕ → ℝ) : (∑ v, f ((r v).val+1)) = ∑ i ∈ range m, f (i+1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp r (fun i => f (i.val+1))
  rw [sumR a, sumR y, sumR (fun i => a i * log (y i))] at hg
  have he := edge_sum t ht hu p q x w j hx hwp ho reach
  rw [graph a] at he
  have hc : (∑ i ∈ range m, a (i+1)) * log (∑ i ∈ range m, y (i+1)) ≤
      -(slope t)*(20/27*b x m j) := by
    have e : (∑ i ∈ range m, a (i+1)) = slope t * ∑ i ∈ range m, y (i+1) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by unfold a y; rw [hw]; ring
    rw [e,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (refund hx m j hm hj hl) hL.le).trans_eq ?_
    ring
  have eq : (∑ i ∈ range m, a (i+1) * log (y (i+1))) =
      debt t x w d m j - fee t x m j - (2*log 2 - loss t)*steps x w p j := by
    unfold steps debt fee
    rw [deg (fun i => w i * b x i j), mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [a,y,levy]
    rw [hw]
    by_cases hx0 : x (i+1) = 0
    · simp [hx0]
    by_cases hb0 : b x (i+1) j = 0
    · simp [hb0]
    rw [log_mul hx0 hb0]
    ring
  rw [eq] at hg
  linarith only [hg,he,hc]

/-- The last immediate predecessor can have at most one more outgoing
edge than v. Apply this twice to find two distinct unused vertices. -/
theorem predecessor {n : ℕ} (O : AUSO n) (v : Bio.RandomEdgeAUSO.Cube n) (hv : (outIdx O v).card < n) :
    ∃ u, idx O u < idx O v ∧ 1 ≤ (outIdx O u).card ∧
      (outIdx O u).card ≤ (outIdx O v).card + 1 := by
  classical
  let T := (outIdx O v)ᶜ
  have hc : T.Nonempty := by
    rw [← card_pos]
    unfold T
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨i, hi, hmax⟩ := exists_max_image T (fun j => (topoRank O (flipAt v j)).val) hc
  have f {a : Fin n} (ha : a ∈ T) : O.orient v a = false :=
    Bool.eq_false_iff.mpr (mt (mem_outIdx_iff O v a).mpr (mem_compl.mp ha))
  refine ⟨flipAt v i,Nat.succ_lt_succ (SiblingWalk.back O (f hi)),?_,?_⟩
  · apply card_pos.mpr
    exact ⟨i, (mem_outIdx_iff O _ i).mpr (by rw [O.consistent,f hi]; rfl)⟩
  have sub : outIdx O (flipAt v i) ⊆ insert i (outIdx O v) := by
    intro j hj
    rw [Finset.mem_insert]
    by_contra! h
    have hj' : j ∈ T := mem_compl.mpr h.2
    rw [mem_outIdx_iff] at hj
    rcases SiblingWalk.square O v h.1.symm (f hi) (f hj') with hc|hc
    · simp [hj] at hc
    have a := topoRank_lt_of_orient O hj
    have b := SiblingWalk.back O hc
    rw [flipAt_comm v _ _] at a
    exact (not_lt_of_ge (hmax j hj')) (a.trans b)
  exact (Finset.card_le_card sub).trans (card_insert_le _ _)

theorem source_bound {n : ℕ} (O : AUSO n) (v : Bio.RandomEdgeAUSO.Cube n) (w : ℕ → ℝ)
    (hw : ∀ i, i < idx O v → w i = 0)
    (hb : ∀ f : ℕ → ℝ, ∑ e, w (src O e) * (f (src O e) - f (dst O e)) =
      f (idx O v) - f (2^n)) :
    (outIdx O v).card * w (idx O v) ≤ 1 := by
  classical
  let s := idx O v
  let f (i : ℕ) : ℝ := if i = s then 1 else 0
  let p (i : ℕ) : ℝ := if i = s then w s else 0
  have aux (e : Arc O) : w (src O e) * (f (src O e) - f (dst O e)) = p (src O e) := by
    have lt := arc_order O e
    by_cases he : src O e = s
    · have hn : dst O e ≠ s := by omega
      simp [p,f,he,hn]
    by_cases ht : dst O e = s
    · rw [hw _ (lt.trans_eq ht)]
      simp [p,he]
    simp [p,f,he,ht]
  have A := hb f
  simp_rw [aux] at A
  rw [count_arc, sum_idx O (fun i => (degrees O i:ℝ) * p i)] at A
  have eq (u : Bio.RandomEdgeAUSO.Cube n) : idx O u = s ↔ u = v := by
    constructor
    · intro h
      apply (topoEquiv O).symm.injective
      exact Fin.ext (Nat.succ.inj h)
    rintro rfl
    rfl
  simp only [degrees,read_idx,p,eq,mul_ite,mul_zero,sum_ite_eq',Finset.mem_univ,if_true] at A
  change _ * w s ≤ _
  rw [A]
  have hn : 0 ≤ f (2^n) := by unfold f; split <;> norm_num
  have h : f (idx O v) = 1 := if_pos rfl
  linarith only [hn,h]

def opening (d : ℕ) : ℝ :=
  if 5 ≤ d then 92/100 else if 4 ≤ d then 76/100 else
  if 3 ≤ d then 56/100 else if 2 ≤ d then 322/1000 else 0

theorem start_more (t : ℝ) (s m : ℕ) (hs : 0 < s) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = slope t * x i) (hp : 0 < w s)
    (h1 : w s ≤ 1) (sink : w m = 1) (d : ℕ) (hd : d*w s ≤ 1) (hm : x m ≤ 13/8) :
    opening d + log (1+x m) ≤ prefixCost x s - log (w s) := by
  have pref : log (1+x s) ≤ prefixCost x s := by
    cases s with
    | zero => omega
    | succ k =>
      unfold prefixCost
      rw [sum_range_succ]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
        log_nonneg (le_add_of_nonneg_right (hx _)))
  have one : slope t * x m = 1 := (hw m).symm.trans sink
  have eq : x m * w s = x s := by
    rw [hw,mul_left_comm,← mul_assoc,one,one_mul]
  have base : 1+x m ≤ (1+x s)/w s := by
    rw [le_div_iff₀ hp,add_mul,one_mul,eq]
    exact add_le_add h1 le_rfl
  have imp (c : ℝ) (hc : 0 ≤ c) (d' : ℝ) (bound : d'*w s ≤ 1)
      (e : c * (1+13/8) + 1 ≤ d') :
      log (1+c) + log (1+x m) ≤ log ((1+x s)/w s) := by
    rw [← log_mul (by positivity) (by have := hx m; positivity)]
    apply log_le_log (by have := hx m; positivity)
    rw [le_div_iff₀ hp]
    have b : c * (1+x m) + 1 ≤ d' := by
      linarith only [e,mul_le_mul_of_nonneg_left hm hc]
    have g := (mul_le_mul_of_nonneg_right b hp.le).trans bound
    linarith only [g,eq]
  have h3 : opening d + log (1+x m) ≤ log ((1+x s)/w s) := by
    unfold opening
    split
    next he =>
      have h : (5:ℝ) ≤ d := by exact_mod_cast he
      have a := imp (32/21) (by norm_num) d hd (by linarith only [h])
      rw [show (1:ℝ)+32/21 = 2*(1+11/42) by norm_num,log_mul (by norm_num) (by norm_num)] at a
      linarith only [a,log_two_gt_d9,EarlierCutoff.log_lower_cubic (11/42) (by norm_num)]
    split
    next he =>
      have h : (4:ℝ) ≤ d := by exact_mod_cast he
      have a := imp (8/7) (by norm_num) d hd (by linarith only [h])
      rw [show (1:ℝ)+8/7 = 2*(1+1/14) by norm_num,log_mul (by norm_num) (by norm_num)] at a
      linarith only [a,log_two_gt_d9,EarlierCutoff.log_lower_cubic (1/14) (by norm_num)]
    split
    next he =>
      have h : (3:ℝ) ≤ d := by exact_mod_cast he
      have a := imp (16/21) (by norm_num) d hd (by linarith only [h])
      linarith only [a,EarlierCutoff.log_lower_cubic (16/21) (by norm_num)]
    split
    next he =>
      have h : (2:ℝ) ≤ d := by exact_mod_cast he
      have a := imp (8/21) (by norm_num) d hd (by linarith only [h])
      linarith only [a,EarlierCutoff.log_lower_cubic (8/21) (by norm_num)]
    rw [zero_add]
    exact log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (hx m)) base
  rw [log_div (add_pos_of_pos_of_nonneg zero_lt_one (hx s)).ne' hp.ne'] at h3
  linarith only [pref,h3]

theorem account_more (t : ℝ) (L : 0 < slope t) {E : Type} [Fintype E] (m s : ℕ) (hm : 0 < m) (hs0 : 0 < s) (x w : ℕ → ℝ) (p q : E → ℕ) (d : ℕ → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = slope t * x i)
    (hs : 0 < w s) (h1 : w s ≤ 1) (sink : w m = 1)
    (hd : d s*w s ≤ 1) (hmx : x m ≤ 13/8)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (hl : ∀ j, j ≤ m → debt t x w d m j + slope t * (20/27*b x m j) ≤ fee t x m j + slope t * drift x w p q j) :
    ∑ i ∈ range m, x (i+1)*levy t (x (i+1)) (d (i+1)) + opening (d s) + log (1+x m) + (log (1+x m)+20/27) ≤
      ∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1)) := by
  have hc (j : ℕ) : 0 ≤ c x j := by
    unfold c
    split
    · exact zero_le_one
    · exact hx _
  have a := sum_le_sum (s := range (m+1)) fun j hj => mul_le_mul_of_nonneg_left (hl j (Nat.le_of_lt_succ (mem_range.mp hj))) (hc j)
  have eq : (∑ j ∈ range (m+1), c x j * debt t x w d m j) =
      slope t * ∑ i ∈ range m, x (i+1)*levy t (x (i+1)) (d (i+1)) := by
    unfold debt
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    conv_rhs => rw [← mul_one (slope t * _), ← rowFull hx (show i+1 ≤ m from mem_range.mp hi), mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hw]
    ring
  simp only [eq, mul_add, mul_left_comm (c x _) (slope t), sum_add_distrib, ← mul_sum, fee_sum, mul_left_comm (c x _) (20/27:ℝ), row hx m] at a
  have b := (transport_exact m s x w p q hx sink hp ho reach balance).le
  have g := start_more t s m hs0 x w hx hw hs h1 sink (d s) hd hmx
  apply le_of_mul_le_mul_left _ L
  rw [mul_add]
  have e := mul_le_mul_of_nonneg_left (AllSizes.end_entropy hx m hm) L.le
  have tr := mul_le_mul_of_nonneg_left b L.le
  have comb : (∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1))) =
      (∑ i ∈ range m, (1+x (i+1))*log (1+x (i+1))) + prefixCost x m := by
    unfold prefixCost
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [comb]
  linarith only [a,e,tr,mul_le_mul_of_nonneg_left g L.le]

theorem end_cost (x : ℝ) (hx : 0 < x) (hm : x ≤ 13/8) :
    (2+x)*log (1+x) - 2*log (1+x) - x*log x ≤ 20/27 + 1/20 := by
  have a := EarlierCutoff.log_lower_cubic (5/21) (by norm_num)
  rw [show (1:ℝ)+5/21 = 2/(21/13) by norm_num,log_div (by norm_num) (by norm_num)] at a
  have h : log (21/13) ≤ 481/1000 := by linarith only [a,log_two_lt_d9]
  have g := log_le_sub_one_of_pos (show 0 < (1+x)/((21/13)*x) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hx.ne'] at g
  have r := mul_le_mul_of_nonneg_left g hx.le
  rw [mul_sub,mul_sub,show x * ((1+x)/((21/13)*x)) = (1+x)*(13/21) by field_simp] at r
  linarith only [r,hm,mul_le_mul_of_nonneg_left h hx.le]

set_option maxHeartbeats 800000 in
theorem scalar (x t : ℝ) (hx : 0 ≤ x) (hm : x ≤ 13/8) (ht : 0 < t) :
    (2+x)*log (1+x) - x*(log x + 1 - log t) ≤ t + 1/6*t^3 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp only [add_zero, log_one, mul_zero, zero_mul, sub_zero]
    positivity
  have a := SuffixConstants.log_cost x hx
  by_cases hs : x ≤ t
  · have b := log_le_sub_one_of_pos (div_pos ht h)
    rw [log_div ht.ne' h.ne'] at b
    have c := mul_le_mul_of_nonneg_left b hx
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at c
    have e : x^3 / (6*(1+x)) ≤ 1/6*t^3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [pow_le_pow_left₀ hx hs 3, mul_nonneg (pow_nonneg ht.le 3) hx]
    linarith
  have hu : 0 ≤ x-t := sub_nonneg.mpr (not_le.mp hs).le
  have b : 2*(x-t)/(x+t) ≤ log x - log t := by
    have g := EarlierCutoff.log_lower_cubic (x/t-1) (sub_nonneg.mpr ((one_le_div ht).mpr
      (not_le.mp hs).le))
    rw [show (1:ℝ)+(x/t-1) = x/t by ring, log_div h.ne' ht.ne'] at g
    have dh : 0 ≤ x/t-1 := sub_nonneg.mpr ((one_le_div ht).mpr (not_le.mp hs).le)
    refine le_trans ?_ g
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
    field_simp
    ring
  refine le_trans (sub_le_sub a (mul_le_mul_of_nonneg_left
    (show 2*(x-t)/(x+t)+1 ≤ log x + 1 - log t by linarith only [b]) hx)) ?_
  let C := 6 + 5*x^2
  have hq : 0 ≤ 12-9*x+x^2 := by nlinarith [sq_nonneg (x-13/8)]
  have hr : 0 ≤ 3-x^2 := by nlinarith
  have hc : 0 < C := by unfold C; positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 12*x^2*(1+x)*C*(x+t) by positivity)
  refine le_trans (show 0 ≤
    x*(x+t)*((1+x)*(C*(x-t)-3*x^3)^2 + x^5*(12-9*x+x^2)) +
      (1+x)*C*((x+t)*(x-t)^2*(x^2*t+(3-x^2)*(x-t))+3*(x-t)^4) by positivity)
    (le_of_eq ?_)
  unfold C
  field_simp
  ring

theorem major (x θ : ℝ) (k : ℕ) (hx : 0 ≤ x) (hm : x ≤ 13/8) :
    θ*(k*x) ≤ exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k +
      x * LocalFlow.penalty x k - (2+x)*log (1+x) := by
  have h := scalar x (exp 1*(exp θ/4)^k) hx hm (by positivity)
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow,
    log_div (by positivity) (by norm_num), log_exp,
    show log 4 = 2 * log 2 by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num,
    mul_pow, ← pow_mul, mul_comm k, pow_mul] at h
  unfold LocalFlow.penalty
  linarith

theorem bulk (t x θ : ℝ) (k : ℕ) (hx : 0 ≤ x) (hm : x ≤ 13/8) :
    (θ - loss t)*(k*x) ≤ exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k +
      x * levy t x k - (2+x)*log (1+x) := by
  have h := major x θ k hx hm
  unfold LocalFlow.penalty at h
  unfold levy
  linarith only [h]

theorem single_tangent {x z y : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hy : 0 < y) :
    (x+z)*log (x+z) - z*log z - x*log x + log (x+z) - log z ≤ (1+z)*log (1+y/z) - y/(z+y) +
      (log (1+z/y) + 1/(z+y))*x := by
  have a := add_pos_of_nonneg_of_pos hx hz
  have b := add_pos hy hz
  have hz' : 1+y/z = (y+z)/z := by field_simp; ring
  have hy' : 1+z/y = (y+z)/y := by field_simp
  have one : x * (log (x+z) - log (y+z) + log y - log x) ≤
      (x+z)*y/(y+z) - x := by
    rcases hx.eq_or_lt with h|h
    · subst x
      simp
      positivity
    have l := Real.log_le_sub_one_of_pos (div_pos (mul_pos a hy) (mul_pos b h))
    rw [Real.log_div (mul_pos a hy).ne' (mul_pos b h).ne',
      Real.log_mul a.ne' hy.ne',Real.log_mul b.ne' h.ne'] at l
    have m := mul_le_mul_of_nonneg_left l hx
    have e : x * ((x+z)*y / ((y+z)*x)-1) = (x+z)*y/(y+z)-x := by
      field_simp
    rw [e] at m
    linarith only [m]
  have two := Real.log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne'] at two
  have three := mul_le_mul_of_nonneg_left two hz.le
  rw [hz',hy',Real.log_div b.ne' hz.ne',Real.log_div b.ne' hy.ne',add_comm z y]
  have eq : (x+z)*y/(y+z)-x + z*((x+z)/(y+z)-1) = 0 := by
    field_simp
    ring
  have eq' : (x+z)/(y+z)-1 = 1/(y+z)*x - y/(y+z) := by field_simp; ring
  linarith only [one,two,three,eq,eq']

/-- At tilt log(38/25) the first row can use a supporting line at 11/8.
The saving is uniform in the mass and is paid once per degree-one vertex. -/
theorem single (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 13/8) :
    log (1+13/25)*x + 64/1000 ≤ exp 1*(exp (log (1+13/25))/4) +
      1/6*(exp 1)^3*(exp (log (1+13/25))/4)^3 +
      x * LocalFlow.penalty x 1 - (2+x)*log (1+x) := by
  have h := single_tangent hx (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 11/8 by norm_num)
  rw [log_one,add_comm x 1] at h
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  have a := EarlierCutoff.log_lower_cubic (13/19) (by norm_num)
  rw [show (1:ℝ)+13/19 = 4/(1+(11/8)/1) by norm_num,log_div (by norm_num) (by norm_num),h4] at a
  have b := EarlierCutoff.log_lower_cubic (189/361) (by norm_num)
  rw [show (1:ℝ)+189/361 = 4/((1+13/25)*(1+1/(11/8))) by norm_num,
    log_div (by norm_num) (by norm_num),h4,log_mul (by norm_num) (by norm_num)] at b
  have c : log (1+13/25)*x + (2+x)*log (1+x) - x*LocalFlow.penalty x 1 ≤ 11523/10000 := by
    unfold LocalFlow.penalty
    push_cast
    linarith only [h,a,log_two_lt_d9,hm,mul_le_mul_of_nonneg_right b hx]
  rw [exp_log (by norm_num)]
  linarith only [c,exp_one_gt_d9,pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3]

theorem bulk_credit (t x θ : ℝ) (k : ℕ) (hx : 0 ≤ x) (hm : x ≤ 13/8)
    (δ : ℝ) (hc : ∀ x : ℝ, 0 ≤ x → x ≤ 13/8 →
      θ*x + δ ≤ exp 1*(exp θ/4) + 1/6*(exp 1)^3*(exp θ/4)^3 +
        x * LocalFlow.penalty x 1 - (2+x)*log (1+x)) :
    (θ - loss t)*(k*x) + (if k = 1 then δ else 0) ≤
      exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k +
      x * levy t x k - (2+x)*log (1+x) := by
  by_cases h : k = 1
  · subst k
    have c := hc x hx hm
    unfold LocalFlow.penalty at c
    unfold levy
    simp only [if_true, Nat.cast_one, pow_one] at c ⊢
    linarith only [c]
  rw [if_neg h,add_zero]
  exact bulk t x θ k hx hm

theorem singles {n : ℕ} (O : AUSO n) (δ : ℝ) :
    (∑ i ∈ range (2^n), if degrees O (i+1) = 1 then δ else 0) = n*δ := by
  rw [sum_idx O (fun i => if degrees O i = 1 then δ else 0)]
  simp only [degrees,read_idx]
  rw [← sum_filter,sum_const,nsmul_eq_mul,card_deg_eq_choose,Nat.choose_one_right]

theorem early_credit (t x θ : ℝ) (k : ℕ) (hx : 0 ≤ x) (hm : x ≤ 13/8)
    (δ : ℝ) (hc : ∀ x : ℝ, 0 ≤ x → x ≤ 13/8 →
      θ*x + δ ≤ exp 1*(exp θ/4) + 1/6*(exp 1)^3*(exp θ/4)^3 +
        x * LocalFlow.penalty x 1 - (2+x)*log (1+x))
    (P : ℕ → ℝ) (hP : ∀ k : ℕ, (if k=1 then δ else 0) + P k ≤
      exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k)
    (i s : ℕ) (he : i < s → x=0) :
    (θ - loss t)*(k*x) + (if k = 1 then δ else 0) + (if i<s then P k else 0) ≤
      exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k +
      x * levy t x k - (2+x)*log (1+x) := by
  by_cases h : i < s
  · rw [if_pos h,he h]
    simpa only [mul_zero,zero_add,zero_mul,add_zero,log_one,sub_zero] using hP k
  rw [if_neg h,add_zero]
  exact bulk_credit t x θ k hx hm δ hc

theorem row_more (t : ℝ) (m : ℕ) (θ : ℝ) (x : ℕ → ℝ) (d : ℕ → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ 13/8)
    (hp : 0 < m) (hl : 0 < x m) (hd : d m = 0)
    (δ : ℝ) (hc : ∀ x : ℝ, 0 ≤ x → x ≤ 13/8 →
      θ*x + δ ≤ exp 1*(exp θ/4) + 1/6*(exp 1)^3*(exp θ/4)^3 +
        x * LocalFlow.penalty x 1 - (2+x)*log (1+x))
    (P : ℕ → ℝ) (hP : ∀ k : ℕ, (if k=1 then δ else 0) + P k ≤
      exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k)
    (s : ℕ) (hs : s ≤ m) (he : ∀ i, i < s → x i = 0)
    (ha : ∑ i ∈ range m, x (i+1)*levy t (x (i+1)) (d (i+1)) + opening (d s) + log (1+x m) + (log (1+x m)+20/27) ≤
      ∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1))) :
    (θ - loss t) * (∑ i ∈ range m, (d (i+1):ℝ)*x (i+1)) +
      (∑ i ∈ range m, if d (i+1) = 1 then δ else 0) +
      ((∑ i ∈ range m, if i+1 < s then P (d (i+1)) else 0) + opening (d s)) ≤
      exp 1*((∑ i ∈ range m, (exp θ/4)^(d (i+1)))-1) + 1/20 +
      1/6*(exp 1)^3*((∑ i ∈ range m, ((exp θ/4)^3)^(d (i+1)))-1) := by
  cases m with
  | zero => omega
  | succ k =>
    have S := sum_le_sum (s := range k) fun i _ =>
      early_credit t (x (i+1)) θ (d (i+1)) (hx _) (hm _) δ hc P hP (i+1) s (he _)
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum] at S
    simp only [sum_range_succ,not_lt_of_ge hs, hd, Nat.zero_ne_one, if_false, Nat.cast_zero, pow_zero, zero_mul, add_zero] at ha ⊢
    rw [show levy t (x (k+1)) 0 = log (x (k+1)) by simp [levy]] at ha
    linarith only [S,ha,end_cost _ hl (hm _)]

theorem estimate_more {n : ℕ} (O : AUSO n) (v : Bio.RandomEdgeAUSO.Cube n) (θ t : ℝ)
    (ht0 : 0 ≤ t) (htu : t ≤ 2/5) (htl : 8/13 ≤ slope t)
    (δ : ℝ) (hc : ∀ x : ℝ, 0 ≤ x → x ≤ 13/8 →
      θ*x + δ ≤ exp 1*(exp θ/4) + 1/6*(exp 1)^3*(exp θ/4)^3 +
        x * LocalFlow.penalty x 1 - (2+x)*log (1+x))
    (P : ℕ → ℝ) (hP : ∀ k : ℕ, (if k=1 then δ else 0) + P k ≤
      exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k) (G : ℝ)
    (hG : G ≤ (∑ i ∈ range (2^n), if i+1 < idx O v then P (degrees O (i+1)) else 0) +
      opening (degrees O (idx O v))) :
    (θ - loss t) * expSteps O v ≤ slope t * (exp 1*((1+exp θ/4)^n-1) + 1/20 +
      1/6*(exp 1)^3*((1+(exp θ/4)^3)^n-1) - n*δ - G) := by
  have ht (e : Arc O) : dst O e ≤ 2^n := (topoRank O (flipAt e.1 e.2.val)).isLt
  obtain ⟨w, hw⟩ := exists_flow (src O) (dst O) (2^n) (arc_order O) ht
    (live_arc O) (idx O v) (Nat.succ_pos _) (topoRank O v).isLt
  have he := expected hw (value O) (walk_sink O) (walk_bellman O)
  rw [value, read_idx, count_arc] at he
  have hr := reach hw
  obtain ⟨hw0,hw1,early,hs,sink,hb⟩ := hw
  let x := fun i => w i / slope t
  have L : 0 < slope t := by linarith only [htl]
  have hx : ∀ i, 0 ≤ x i := fun i => div_nonneg (hw0 i) L.le
  have hm : ∀ i, x i ≤ 13/8 := fun i => (div_le_iff₀ L).mpr (by linarith only [hw1 i,htl])
  have sc (i : ℕ) : w i = slope t * x i := (mul_div_cancel₀ (w i) L.ne').symm
  have hp : 0 < 2^n := by positivity
  have ho (e : Arc O) := (arc_order O e).le
  have hxm : 10/7 ≤ x (2^n) := by
    unfold x
    rw [sink, le_div_iff₀ L]
    unfold TiltEdge.slope
    linarith only [log_two_lt_d9,mul_nonneg gain_pos.le ht0]
  have sv : (degrees O (idx O v):ℝ)*w (idx O v) ≤ 1 := by
    rw [degrees,read_idx]
    exact source_bound O v w early hb
  have A := account_more t L (2^n) (idx O v) hp (Nat.succ_pos _) x w (src O) (dst O) (degrees O) hx sc hs
    (hw1 _) sink sv (hm _) (fun e => (ho e).trans (ht e)) ho hr hb
    (fun j hj => per_label t ht0 htu L n _ j (topoEquiv O).symm _ _ _ x w hx sc ho hr
      (count_arc O) (edge_match O) hp hj hxm)
  have hl : 0 < x (2^n) := by unfold x; rw [sink]; positivity
  have hd : degrees O (2^n) = 0 := by
    rw [degrees, ← idx_last O, read_idx, outIdx_globalSink, Finset.card_empty]
  have B := row_more t _ θ _ _ hx hm hp hl hd δ hc P hP (idx O v)
    (topoRank O v).isLt (fun i hi => by unfold x; rw [early i hi,zero_div]) A
  rw [histogram, histogram, singles] at B
  have eq : expSteps O v = slope t * ∑ i ∈ range (2^n), (degrees O (i+1):ℝ)*x (i+1) := by
    rw [he, mul_sum]
    exact sum_congr rfl fun i _ => by rw [sc]; ring
  rw [eq, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ L.le
  linarith only [B,hG]

end
end TiltFlow

/-! A strict superset of the starting outmap forces a vertex to be
earlier. Their generating function (earlier) recovers the factor
1 - (1/5)^d for a start of degree d, without changing the remainder
199/200 in the asymptotic bound. -/
namespace OrderFilter
open Finset Bio.RandomEdgeAUSO SuffixAUSO SiblingWalk
noncomputable section

/-- A vertex pointing outward along a whole face precedes every
vertex of that face. A vertex pointing inward comes after them. -/
theorem extreme {n : ℕ} (O : AUSO n) (v w : Cube n) (S : Finset (Fin n))
    (hfix : ∀ i ∉ S, w i = v i) (b : Bool) (hb : ∀ i ∈ S, O.orient v i = b) :
    if b then idx O v ≤ idx O w else idx O w ≤ idx O v := by
  classical
  let T := univ.filter fun y : Cube n => ∀ i ∉ S, y i = v i
  have hw : w ∈ T := mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
  have stays (u : Cube n) (hu : u ∈ T) (j : Fin n) (hj : j ∈ S) : flipAt u j ∈ T := by
    refine mem_filter.mpr ⟨Finset.mem_univ _,fun i hi => ?_⟩
    rw [flipAt_ne_coord _ (show i ≠ j by rintro rfl; contradiction)]
    exact (mem_filter.mp hu).2 i hi
  cases b
  · obtain ⟨u,hu,he⟩ := exists_max_image T (idx O) ⟨w,hw⟩
    have e : u = v := by
      apply separate O v u S (mem_filter.mp hu).2
      intro i hi
      rw [hb i hi]
      apply Bool.eq_false_iff.mpr
      intro h
      exact (not_lt_of_ge (he _ (stays u hu i hi)))
        (Nat.succ_lt_succ (topoRank_lt_of_orient O h))
    subst u
    exact he w hw
  obtain ⟨u,hu,he⟩ := exists_min_image T (idx O) ⟨w,hw⟩
  have e : u = v := by
    apply separate O v u S (mem_filter.mp hu).2
    intro i hi
    rw [hb i hi]
    by_contra h
    exact (not_lt_of_ge (he _ (stays u hu i hi)))
      (Nat.succ_lt_succ (back O (Bool.eq_false_iff.mpr h)))
  subst u
  exact he w hw

/-- Any linear extension of the directed graph orders the outmaps by
reverse inclusion. Splice coordinates on opposite sides of the cut. -/
theorem antitone {n : ℕ} (O : AUSO n) {u v : Cube n}
    (h : outIdx O v ⊆ outIdx O u) : idx O u ≤ idx O v := by
  let w : Cube n := fun i => if i ∈ outIdx O v then v i else u i
  have a : idx O u ≤ idx O w := extreme O u w (outIdx O u)
    (fun i hi => if_neg (mt (fun hv => h hv) hi)) true (fun i hi => (mem_outIdx_iff O u i).mp hi)
  have b : idx O w ≤ idx O v := extreme O v w (outIdx O v)ᶜ
    (fun i hi => if_pos (by simpa using hi)) false
    (fun i hi => Bool.eq_false_iff.mpr (mt (mem_outIdx_iff O v i).mpr (Finset.mem_compl.mp hi)))
  exact a.trans b

theorem strict {n : ℕ} (O : AUSO n) {u v : Cube n}
    (h : outIdx O v ⊆ outIdx O u) (hne : u ≠ v) : idx O u < idx O v := by
  refine lt_of_le_of_ne (antitone O h) ?_
  intro e
  exact hne ((topoEquiv O).symm.injective (Fin.ext (Nat.succ.inj e)))

theorem supersets {n : ℕ} (S : Finset (Fin n)) (y : ℝ) :
    (∑ T : Finset (Fin n), if S ⊆ T then y^T.card else 0) =
      y^S.card * (1+y)^(n-S.card) := by
  classical
  have h : ((1+y)^(n-S.card)) = ∑ U ∈ Sᶜ.powerset, y^U.card := by
    simpa [Finset.card_compl] using (Finset.prod_one_add (f := fun _ : Fin n => y) Sᶜ)
  rw [h,mul_sum,← sum_filter]
  symm
  refine sum_bij (fun U _ => S ∪ U) ?_ ?_ ?_ ?_
  · intro U _
    exact mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_union_left⟩
  · intro U hu V hv he
    have du := mem_powerset.mp hu
    have dv := mem_powerset.mp hv
    ext i
    have e := Finset.ext_iff.mp he i
    rw [Finset.mem_union,Finset.mem_union] at e
    by_cases h : i ∈ S
    · exact iff_of_false (fun h' => Finset.mem_compl.mp (du h') h) (fun h' => Finset.mem_compl.mp (dv h') h)
    simpa [h] using e
  · intro T ht
    exact ⟨T \ S,mem_powerset.mpr (fun _ hu => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2),
      Finset.union_sdiff_of_subset (mem_filter.mp ht).2⟩
  intro U hu
  have hd : Disjoint S U := Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.mem_compl.mp ((mem_powerset.mp hu) hj) hi
  rw [Finset.card_union_of_disjoint hd,pow_add]

def missed (n d : ℕ) (y : ℝ) := y^d*((1+y)^(n-d)-1)

theorem earlier {n : ℕ} (O : AUSO n) (v : Cube n) (y : ℝ) (hy : 0 ≤ y) :
    missed n (outIdx O v).card y ≤
      ∑ u, if idx O u < idx O v then y^(outIdx O u).card else 0 := by
  classical
  let e := Equiv.ofBijective (outIdx O) (outIdx_bijective O)
  have ss := e.sum_comp (fun T => if outIdx O v ⊆ T then y^T.card else 0)
  rw [supersets] at ss
  have all : (∑ u, if outIdx O v ⊆ outIdx O u then y^(outIdx O u).card else 0) ≤
      ∑ u, ((if idx O u < idx O v then y^(outIdx O u).card else 0) +
        (if v = u then y^(outIdx O v).card else 0)) := by
    apply sum_le_sum
    intro u _
    by_cases he : u = v
    · subst u
      simp
    rw [if_neg (Ne.symm he),add_zero]
    split
    next h =>
      rw [if_pos (strict O h he)]
    split <;> positivity
  rw [sum_add_distrib,sum_ite_eq,if_pos (Finset.mem_univ v)] at all
  change (∑ u, if outIdx O v ⊆ outIdx O u then y^(outIdx O u).card else 0) = _ at ss
  unfold missed
  linarith only [ss,all]

def portion (s : ℕ) := (1/5:ℝ)^s
def driftRate (n : ℕ) := 4/((n:ℝ)+5/2)

open Real TiltEdge TiltFlow

theorem start_piece (s : ℕ) (hs : 1 ≤ s) (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 2/5) :
    exp 1*y^s ≤ opening s + portion s*11 := by
  have a : exp 1 ≤ 11/4 := by linarith only [exp_one_lt_d9]
  refine le_trans (mul_le_mul a (pow_le_pow_left₀ hy hu s) (by positivity) (by norm_num)) ?_
  by_cases t : 3 ≤ s
  · have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num) t
    have ho : (56:ℝ)/100 ≤ opening s := by
      unfold opening
      split
      · norm_num
      split
      · norm_num
      exact le_rfl
    have hh : 0 ≤ portion s := by unfold portion; positivity
    linarith only [h,hh,ho]
  have u : s ≤ 2 := by omega
  interval_cases s <;> norm_num [opening,portion]

theorem drift_nonneg (n : ℕ) : 0 ≤ driftRate n := by unfold driftRate; positivity

theorem displaced (n s : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) (y : ℝ) (hy : 0 ≤ y)
    (h : (1+y)*(1/5)*(1+driftRate n) ≤ y) :
    portion s * ((1+y)^n * (1+driftRate n)) ≤ y^s * (1+y)^(n-s) := by
  have d := drift_nonneg n
  have h1 : 1+driftRate n ≤ (1+driftRate n)^s := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 1+driftRate n by linarith only [d]) hs
  have q := pow_le_pow_left₀ (by positivity) h s
  rw [mul_pow,mul_pow] at q
  have main := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans q)
    (show 0 ≤ (1+y)^(n-s) by positivity)
  refine le_trans (le_of_eq ?_) main
  rw [show (1+y)^n = (1+y)^s*(1+y)^(n-s) by rw [← pow_add,Nat.add_sub_of_le hn]]
  unfold portion
  ring

def budgetAt (n : ℕ) (y : ℝ) :=
  exp 1*((1+y)^n-1) + 1/20 + 1/6*(exp 1)^3*((1+y^3)^n-1)

theorem adjusted (n s : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 2/5)
    (h : (1+y)*(1/5)*(1+driftRate n) ≤ y)
    (hm : 11+1/20+3.35*((1+y^3)^n-1) ≤ 2.7*(1+driftRate n*(1+y)^n)) :
    portion s * budgetAt n y ≤ exp 1 * missed n s y + opening s := by
  have d := drift_nonneg n
  have h3 : 1/6*(exp 1)^3 ≤ 3.35 := by
    linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3]
  have he : (2.7:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have h1 := mul_le_mul_of_nonneg_left (displaced n s hs hn y hy h) (exp_pos 1).le
  have p : 0 ≤ portion s := by unfold portion; positivity
  have h2 := mul_le_mul_of_nonneg_left (hm.trans
    (mul_le_mul_of_nonneg_right he (by positivity))) p
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3
    (sub_nonneg.mpr (one_le_pow₀ (n := n) (show 1 ≤ 1+y^3 by linarith [pow_nonneg hy 3])))) p
  unfold budgetAt missed
  linarith only [h1,h2,h4,start_piece s hs y hy hu]

theorem by_degree {n : ℕ} (O : AUSO n) (v : Cube n)
    (θ t : ℝ) (ht0 : 0 ≤ t) (htu : t ≤ 2/5) (htl : 8/13 ≤ slope t) :
    (θ - loss t) * expSteps O v ≤ slope t *
      (budgetAt n (exp θ/4) - (exp 1 * missed n (outIdx O v).card (exp θ/4) +
        opening (outIdx O v).card)) := by
  let y := exp θ/4
  have hy : 0 ≤ y := by unfold y; positivity
  have c (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 13/8) :
      θ*x + 0 ≤ exp 1*y + 1/6*(exp 1)^3*y^3 + x*LocalFlow.penalty x 1 - (2+x)*log (1+x) := by
    simpa [y] using major x θ 1 hx hx'
  let P := fun k : ℕ => exp 1*y^k
  have hP (k : ℕ) : (if k=1 then (0:ℝ) else 0) + P k ≤
      exp 1*y^k + 1/6*(exp 1)^3*(y^3)^k := by
    rw [ite_self,zero_add]
    exact le_add_of_nonneg_right (by positivity)
  have g : exp 1 * missed n (outIdx O v).card y + opening (outIdx O v).card ≤
      (∑ i ∈ range (2^n), if i+1 < idx O v then P (degrees O (i+1)) else 0) +
        opening (degrees O (idx O v)) := by
    rw [sum_idx O (fun i => if i < idx O v then P (degrees O i) else 0)]
    simp only [degrees,read_idx,P]
    apply add_le_add _ le_rfl
    have a := mul_le_mul_of_nonneg_left (earlier O v y hy) (exp_pos 1).le
    simpa only [mul_sum,mul_ite,mul_zero] using a
  simpa only [budgetAt,mul_zero,sub_zero] using estimate_more O v θ t ht0 htu htl 0 c P hP _ g

theorem remaining_nonneg (s : ℕ) : 0 ≤ 1-portion s := by
  unfold portion
  exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem reduced {n : ℕ} (O : AUSO n) (v : Cube n) (hd : 1 ≤ (outIdx O v).card)
    (θ t : ℝ) (ht0 : 0 ≤ t) (htu : t ≤ 2/5) (htl : 8/13 ≤ slope t)
    (y : ℝ) (eq : exp θ/4 = y) (hu : y ≤ 2/5)
    (h : (1+y)*(1/5)*(1+driftRate n) ≤ y)
    (hm : 11+1/20+3.35*((1+y^3)^n-1) ≤ 2.7*(1+driftRate n*(1+y)^n)) :
    (θ - loss t) * expSteps O v ≤
      (1 - portion (outIdx O v).card) * (slope t * budgetAt n y) := by
  have z := by_degree O v θ t ht0 htu htl
  have hy : 0 ≤ y := by rw [← eq]; positivity
  rw [eq] at z
  have hn : (outIdx O v).card ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [mul_left_comm]
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [htl]))
  linarith only [adjusted n _ hd hn y hy hu h hm]

set_option maxHeartbeats 4000000 in
theorem medium (n : ℕ) (hl : 7 ≤ n) (hu : n ≤ 53) :
    let y := (1+5/((n:ℝ)+3/2))/4
    y ≤ 2/5 ∧ (1+y)*(1/5)*(1+driftRate n) ≤ y ∧
    11+1/20+3.35*((1+y^3)^n-1) ≤ 2.7*(1+driftRate n*(1+y)^n) := by
  dsimp only
  unfold driftRate
  interval_cases n <;> norm_num

theorem tail_growth (n : ℕ) (hn : 54 ≤ n) :
    ((n:ℝ)+5/2)*(12 + 3.35*(133/125:ℝ)^n) ≤ 10*(5/4:ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have a : (54:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [ih,a,mul_le_mul_of_nonneg_right a (show 0 ≤ (133/125:ℝ)^n by positivity),
      show 0 ≤ (133/125:ℝ)^n by positivity]

theorem high (n : ℕ) (hn : 54 ≤ n) :
    let y := (1+5/(n:ℝ))/4
    y ≤ 2/5 ∧ (1+y)*(1/5)*(1+driftRate n) ≤ y ∧
    11+1/20+3.35*((1+y^3)^n-1) ≤ 2.7*(1+driftRate n*(1+y)^n) := by
  intro y
  have h : (54:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < (n:ℝ) := by linarith only [h]
  have hn' : 0 < (n:ℝ)+5/2 := by positivity
  have hu : y ≤ 2/5 := by unfold y; field_simp; linarith only [h]
  refine ⟨hu,?_,?_⟩
  · unfold y driftRate
    field_simp
    linarith only [h]
  have hy : 0 < y := by unfold y; positivity
  have z : 1+y^3 ≤ 133/125 := by
    linarith only [pow_le_pow_left₀ hy.le hu 3]
  have z' : 5/4 ≤ 1+y := by unfold y; linarith only [show 0 ≤ 5/(n:ℝ) by positivity]
  have g := tail_growth n hn
  have sm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z n) hn'.le
  have lg := pow_le_pow_left₀ (by norm_num) z' n
  have c : 12 + 3.35*(1+y^3)^n ≤ driftRate n*(1+y)^n * 2.7 := by
    unfold driftRate
    field_simp
    linarith only [g,sm,lg,show 0 ≤ (1+y)^n by positivity]
  linarith only [c]

end
end OrderFilter

namespace FamilyWalk
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk
noncomputable section

/-- Total price on all labels containing a fixed s-element set. -/
def binSum (F : ℕ → ℝ) (n s : ℕ) :=
  ∑ j ∈ range (n-s+1), ((n-s).choose j : ℝ)*F (s+j)

theorem by_sets {n : ℕ} (S : Finset (Fin n)) (F : ℕ → ℝ) :
    (∑ T : Finset (Fin n), if S ⊆ T then F T.card else 0) = binSum F n S.card := by
  classical
  have a : ∑ U ∈ Sᶜ.powerset, F (S.card + U.card) = binSum F n S.card := by
    have maps : ∀ U ∈ Sᶜ.powerset, U.card ∈ range (n-S.card+1) := by
      intro U hu
      have b := Finset.card_le_card (mem_powerset.mp hu)
      rw [card_compl,Fintype.card_fin] at b
      exact mem_range.mpr (Nat.lt_succ_of_le b)
    unfold binSum
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl
    intro j _
    have eq : Sᶜ.powerset.filter (fun U => U.card = j) = Sᶜ.powersetCard j := by
      ext U
      simp [mem_powersetCard]
    rw [sum_congr rfl (fun U hu => show F (S.card + U.card) = F (S.card + j) by
      rw [(mem_filter.mp hu).2]),sum_const,eq,nsmul_eq_mul,card_powersetCard,card_compl,
      Fintype.card_fin]
  rw [← a,← sum_filter]
  symm
  refine sum_bij (fun U _ => S ∪ U) ?_ ?_ ?_ ?_
  · intro U _
    exact mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_union_left⟩
  · intro U hu V hv he
    have du := mem_powerset.mp hu
    have dv := mem_powerset.mp hv
    ext i
    have e := Finset.ext_iff.mp he i
    rw [Finset.mem_union,Finset.mem_union] at e
    by_cases h : i ∈ S
    · exact iff_of_false (fun h' => Finset.mem_compl.mp (du h') h) (fun h' => Finset.mem_compl.mp (dv h') h)
    simpa [h] using e
  · intro T ht
    exact ⟨T \ S,mem_powerset.mpr (fun _ hu => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2),
      Finset.union_sdiff_of_subset (mem_filter.mp ht).2⟩
  intro U hu
  have hd : Disjoint S U := Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.mem_compl.mp ((mem_powerset.mp hu) hj) hi
  rw [Finset.card_union_of_disjoint hd]

def degree {n : ℕ} (O : AUSO n) (u : Cube n) := (outIdx O u).card


/-- Only labels not containing the initial outmap can be later. -/
def available {n : ℕ} (O : AUSO n) (a : Cube n) :=
  univ.filter (fun u => ¬ outIdx O a ⊆ outIdx O u)

theorem remains {n : ℕ} (O : AUSO n) (a u : Cube n)
    (h : (topoRank O a).val < (topoRank O u).val) : u ∈ available O a :=
  mem_filter.mpr ⟨mem_univ _,fun incl =>
    (not_lt_of_ge (OrderFilter.antitone O incl)) (Nat.succ_lt_succ h)⟩

theorem total_price {n : ℕ} (O : AUSO n) (a : Cube n) (F : ℕ → ℝ) :
    (∑ u ∈ available O a, F (degree O u)) =
      binSum F n 0 - binSum F n (degree O a) := by
  classical
  let e := Equiv.ofBijective (outIdx O) (outIdx_bijective O)
  have tot : ∑ u, F (degree O u) = binSum F n 0 := by
    have b := by_sets (n := n) ∅ F
    simpa [degree,e] using (e.sum_comp (fun S => F S.card)).trans (by simpa using b)
  have omitSum :
      (∑ u, if outIdx O a ⊆ outIdx O u then F (degree O u) else 0) =
        binSum F n (degree O a) :=
    (e.sum_comp (fun S => if outIdx O a ⊆ S then F S.card else 0)).trans (by_sets _ F)

  unfold available
  rw [← tot,← omitSum,eq_sub_iff_add_eq,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun u _ => by
    by_cases incl : outIdx O a ⊆ outIdx O u <;> simp [incl]

/-- The uniform estimate, with lower prices for small starting degrees. -/
def startBase (d : ℕ) : ℝ :=
  if d ≤ 1 then 791/500 else if d = 2 then 16192/10000 else if d = 3 then 16282/10000
  else if d = 4 then 163001/100000 else 163001/100000

theorem cap_base (d : ℕ) : 0 ≤ startBase d ∧ startBase d ≤ 163001/100000 := by
  unfold startBase
  split_ifs <;> norm_num

/-- At the earliest successor at least d−1 directions are outgoing.
For larger outdegrees we use two successively stronger rebates. -/
def rebateA : ℕ → ℝ
  | 2 => 68167/1000000
  | 3 => 79131/1000000
  | 4 => 44407/1000000
  | 5 => 34145/1000000
  | 6 => 36469/1000000
  | 7 => 31861/1000000
  | 8 => 40984/1000000
  | _ => 0

def rebateB : ℕ → ℝ
  | 2 => 142511/1000000
  | 3 => 20659/250000
  | 4 => 59247/1000000
  | 5 => 48329/1000000
  | 6 => 45911/1000000
  | 7 => 37769/1000000
  | 8 => 45360/1000000
  | _ => 0

def rebateC : ℕ → ℝ
  | 2 => 123847/500000
  | 3 => 128549/1000000
  | 4 => 86371/1000000
  | 5 => 63888/1000000
  | 6 => 55237/1000000
  | 7 => 43997/1000000
  | 8 => 45360/1000000
  | _ => 0


def opening (d e : ℕ) := if d < e then rebateC d else if d = e then rebateB d else rebateA d

def rebate (n d : ℕ) := if d+1 < n then rebateC d else if d < n then rebateB d else rebateA d

theorem refund (d : ℕ) (hu : d ≤ 8) :
    rebateA d ≤ rebateB d ∧ rebateB d ≤ rebateC d ∧
      rebateC d ≤ rebateA d + costR d ∧ rebateC d ≤ rebateB d + costR (d+1) := by
  interval_cases d <;> norm_num [rebateA,rebateB,rebateC,costR]

set_option maxHeartbeats 20000000 in
theorem rebate_ok (d e : ℕ) (hd : 2 ≤ d) (hu : d ≤ 8) (he : d-1 ≤ e) (ht : e ≤ 8) :
    let q := 1/(d:ℝ)
    q - F q + e*F (q/e) + q*((extra e - saving e)*(1-q)) +
      bonus d q + opening d e ≤ costR e + bonus (d-1) q + bonus e (q/e) := by
  interval_cases d <;> interval_cases e <;>
    norm_num [costR,F,hinge,max_def,extra,excess,saving,bonus,rate,increment,opening,rebateA,rebateB,rebateC]

def finalCredit (d : ℕ) : ℝ := if d = 1 then 0 else if d = 2 then closeCredit else LastFour.reserveFive

set_option maxHeartbeats 18000000 in
theorem tabulateR (m d : ℕ) (hn : 1 ≤ m) (hn' : m ≤ 8) (hd : 1 ≤ d) (hd' : d ≤ m) :
    binSum costR m 0 - binSum costR m d +
      1 + d*F (1/(d:ℝ)) - F 1 - bonus d (1/(d:ℝ)) - rebate m d -
        finalCredit d ≤ startBase d ^ m := by
  interval_cases m <;> interval_cases d <;>
    norm_num [rebate,rebateA,rebateB,rebateC,LastFour.reserveFive,finalCredit,closeCredit,startBase,binSum,sum_range_succ,Nat.choose,costR,F,hinge,max_def,bonus,rate,increment]

/-- At the first successor all the mass lies on one family. The recipients
are empty, and the other members together carry exactly the complementary
mass. Both facts are lost in the general per-vertex estimate. -/
theorem first_transfer {n : ℕ} (O : AUSO n) (hn : n ≤ 8)
    (s v : Cube n) (R T : Finset (Cube n))
    (hR : R = nextSet O s) (hT : T = nextSet O v)
    (p : Cube n → ℝ) (hdef : ∀ w, p w = if w ∈ R then 1/(R.card:ℝ) else 0)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hv : v ∈ R) (hd : 2 ≤ R.card) (he : R.card-1 ≤ T.card) :
    p v + pot O (send p v T) + bonus R.card (p v) + opening R.card T.card ≤
      costR T.card + pot O p + bonus (R.erase v).card (p v) + bonus T.card (p v/T.card) := by
  classical
  subst R T
  let R := nextSet O s
  let T := nextSet O v
  have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
  have dis (w : Cube n) (hw : w ∈ R) : w ∉ T := by
    intro h
    have g := edgeK O v (outIdx O v) w h
    have f := sameK O s (outIdx O s) hv hw
    linarith
  have zero (w : Cube n) (hw : w ∈ T) : p w = 0 :=
    (hdef w).trans (if_neg (fun a => dis w a hw))
  have ur : R.card ≤ 8 := by
    unfold R
    rw [count_next]
    exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn
  have ut : T.card ≤ 8 := by
    unfold T
    rw [count_next]
    exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn
  have pos : 1 ≤ T.card := by change R.card - 1 ≤ T.card at he; change 2 ≤ R.card at hd; omega
  have pos' : 1 ≤ (outIdx O v).card := by rw [← count_next]; exact pos
  have ut' : (outIdx O v).card ≤ 8 := by rw [← count_next]; exact ut
  have c := changeS O p v T hvt pos hn hp h0 (outIdx O v) rfl rfl (R.erase v)
    (fun w hw => by
      obtain ⟨ne,mem⟩ := mem_erase.mp hw
      refine ⟨ne,dis w mem,?_⟩
      unfold T
      rw [count_next]
      exact sharper O hv mem ne pos' ut')
  have wt : ∑ u ∈ R.erase v, p u = 1 - p v := by
    have all : ∑ u ∈ R, p u = 1 := by
      rw [← hp]
      apply sum_subset (subset_univ _)
      exact fun u _ hu => (hdef u).trans (if_neg hu)
    exact eq_sub_of_add_eq ((sum_erase_add _ p hv).trans all)
  rw [wt,sum_eq_zero zero] at c
  have num := rebate_ok R.card T.card hd ur he ut
  have pv : p v = 1 / (R.card:ℝ) := (hdef v).trans (if_pos hv)
  dsimp only at num
  rw [← pv] at num
  have diff : (∑ u ∈ T, (F (p u + p v / (T.card:ℝ)) - F (p u))) =
      (T.card:ℝ) * F (p v / T.card) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun u hu => by rw [zero u hu,F_zero,zero_add,sub_zero]
  change p v + pot O (send p v T) + bonus R.card (p v) + opening R.card T.card ≤
    costR T.card + pot O p + bonus (R.erase v).card (p v) + bonus T.card (p v/T.card)
  unfold pot
  rw [effect p v T hvt (fun _ x => F x),F_zero,diff,card_erase_of_mem hv]
  linarith only [c,num]

theorem nonneg_price (d : ℕ) : 0 ≤ costR d := by
  unfold costR
  split <;> norm_num

/-- If the earliest child has fewer than n−1 outgoing directions,
adjoin one missing coordinate other than the edge just crossed. The new
outmap still omits that edge, so its vertex is in the initial budget,
but the vertex is strictly earlier than the child. -/
theorem skipped {n : ℕ} (O : AUSO n) (s v : Cube n) (hv : v ∈ nextSet O s)
    (d : ℕ) (ed : (outIdx O v).card+1 = d) (hd : d < n) :
    ∃ u ∈ available O s, idx O u < idx O v ∧ (outIdx O u).card = d := by
  obtain ⟨i,hi,hv'⟩ := mem_image.mp hv
  have ni : i ∉ outIdx O v := by
    rw [← hv',mem_outIdx_iff,O.consistent,(mem_outIdx_iff O s i).mp hi]
    decide
  have low : (insert i (outIdx O v)).card < (univ : Finset (Fin n)).card := by
    rwa [card_insert_of_notMem ni,card_univ,Fintype.card_fin,ed]
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card low
  rw [mem_insert,not_or] at hj
  obtain ⟨u,hu⟩ := (outIdx_bijective O).2 (insert j (outIdx O v))
  have card : (outIdx O u).card = d := by rw [hu,card_insert_of_notMem hj.2,ed]
  refine ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,OrderFilter.strict O ?_ ?_,card⟩
  · intro h
    have e := h hi
    rw [hu,mem_insert] at e
    exact e.elim (Ne.symm hj.1) ni
  · rw [hu]
    exact subset_insert _ _
  rintro rfl
  omega

theorem first_price {n : ℕ} (O : AUSO n) (hn : n ≤ 8) (s v : Cube n)
    (hv : v ∈ nextSet O s) (S : Finset (Cube n)) (sub : S ⊆ available O s)
    (later : ∀ u ∈ S, (topoRank O v).val ≤ (topoRank O u).val)
    (d e : ℕ) (hd : d = (outIdx O s).card) (he : e = (outIdx O v).card) (hle : d-1 ≤ e) :
    (∑ u ∈ S, costR (outIdx O u).card) + rebate n d ≤
      (∑ u ∈ available O s, costR (outIdx O u).card) + opening d e := by
  have maxd : d ≤ n := hd.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have a := refund d (maxd.trans hn)
  have mono : (∑ u ∈ S, costR (outIdx O u).card) ≤ ∑ u ∈ available O s, costR (outIdx O u).card :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nonneg_price _)
  have hi : rebate n d ≤ rebateC d := by
    unfold rebate
    split_ifs <;> linarith only [a.1,a.2.1]
  by_cases h : e+1 < n
  · obtain ⟨u,hu,hlt,hc⟩ := skipped O s v hv (e+1) (by omega) h
    have notin : u ∉ S := fun hs => (not_lt_of_ge (Nat.succ_le_succ (later u hs))) hlt
    have m : (∑ w ∈ insert u S, costR (outIdx O w).card) ≤
        ∑ w ∈ available O s, costR (outIdx O w).card :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hu sub) (fun _ _ _ => nonneg_price _)
    rw [sum_insert notin,hc] at m
    unfold opening
    split
    · exact add_le_add mono hi
    split
    next heq =>
      rw [← heq] at m
      linarith only [m,hi,a.2.2.2]
    rw [show e+1=d by omega] at m
    linarith only [m,hi,a.2.2.1]
  refine add_le_add mono ?_
  unfold rebate opening
  split_ifs <;> first | omega | linarith only [a.1,a.2.1]

/- At least three children leave room for one additional vertex
past the earliest child. Take the other two children and the opposite
corner of their square. It differs from the earliest child on three
coordinates, so it was not counted among that child's successors. -/
set_option maxHeartbeats 1100000 in
theorem room_three {n : ℕ} (O : AUSO n) (s v : Cube n) (R U : Finset (Cube n))
    (sub : R ⊆ nextSet O s) (hv : v ∈ R) (sz : R.card = 3)
    (hmin : ∀ w ∈ R, (topoRank O v).val ≤ (topoRank O w).val)
    (left : ∀ u ∈ R.erase v, u ≠ globalSink O → u ∈ U)
    (closed : ∀ w : Cube n, (topoRank O v).val < (topoRank O w).val →
      w ≠ globalSink O → w ∈ U) : 4 ≤ U.card := by
  classical
  let T := nextSet O v
  have tsize : (R.erase v).card ≤ T.card := by
    unfold T
    rw [count_next]
    exact spread_rank O sub hv hmin
  have dis : Disjoint (R.erase v) T := by
    apply disjoint_left.mpr
    intro w hw hw'
    have h := sameK O s (outIdx O s) (sub hv) (sub (mem_of_mem_erase hw))
    have e := edgeK O v (outIdx O v) w hw'
    linarith only [h,e]
  have size : (R.erase v).card = 2 := by rw [card_erase_of_mem hv,sz]
  obtain ⟨u,hu,hlo⟩ := exists_min_image (R.erase v) (fun w => (topoRank O w).val)
    (card_pos.mp (by omega))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((R.erase v).erase u).card by
    rw [card_erase_of_mem hu,size]; decide)
  have alter : ∃ c : Cube n, c ∈ nextSet O u ∧ c ∉ T := by
    have vu := (mem_erase.mp hu).1
    have vw := (mem_erase.mp (mem_of_mem_erase hw)).1
    have uw := (mem_erase.mp hw).1
    have cmp := hlo w (mem_of_mem_erase hw)
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hv)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub (mem_of_mem_erase hu))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub (mem_of_mem_erase (mem_of_mem_erase hw)))
    have ik : i ≠ k := fun e => vu (by rw [e])
    have jk : j ≠ k := fun e => vw (by rw [e])
    have ij : i ≠ j := fun e => uw (by rw [e])
    refine ⟨flipAt (flipAt s i) j, mem_image.mpr ⟨j,first O s ij hi hj cmp,rfl⟩,?_⟩
    intro bad
    obtain ⟨l,_,eq⟩ := mem_image.mp bad
    by_cases il : i = l
    · subst l
      have z := congrFun eq j
      rw [flipAt_ne_coord _ ij.symm,flipAt_ne_coord _ jk,flipAt_self,flipAt_ne_coord _ ij.symm] at z
      cases a : s j <;> simp [a] at z
    have z := congrFun eq i
    rw [flipAt_ne_coord _ il,flipAt_ne_coord _ ik,flipAt_ne_coord _ ij,flipAt_self] at z
    cases a : s i <;> simp [a] at z
  obtain ⟨c,hc,miss⟩ := alter
  have fresh : c ∉ R.erase v ∪ T := by
    intro h
    have r := (mem_union.mp h).resolve_right miss
    have z := sameK O s (outIdx O s) (sub (mem_of_mem_erase hu)) (sub (mem_of_mem_erase r))
    have e := edgeK O u (outIdx O u) c hc
    linarith only [z,e]
  have broad : insert c (R.erase v ∪ T) ⊆ insert (globalSink O) U := by
    intro a ha
    apply mem_insert.mpr
    refine or_iff_not_imp_left.mpr fun ng => ?_
    rcases mem_insert.mp ha with rfl|h
    · exact closed _ (lt_of_le_of_lt (hmin u (mem_of_mem_erase hu)) (ahead hc).1) ng
    exact (mem_union.mp h).elim (fun e => left _ e ng) (fun e => closed _ (ahead e).1 ng)
  have k := (card_le_card broad).trans (card_insert_le _ _)
  rw [card_insert_of_notMem fresh,card_union_of_disjoint dis] at k
  omega

/-- At least 2(d−1) vertices, counting a possible sink, are still
present after the first child. The two sets are disjoint by parity. -/
theorem room {n : ℕ} (O : AUSO n) (s v : Cube n)
    (R T U : Finset (Cube n)) (sub : R ⊆ nextSet O s) (hv : v ∈ R)
    (hT : T = nextSet O v) (sz : 2 ≤ R.card) (ht : R.card-1 ≤ T.card)
    (left : ∀ u ∈ R.erase v, u ≠ globalSink O → u ∈ U)
    (right : ∀ u ∈ T, u ≠ globalSink O → u ∈ U)
    (hmin : ∀ w ∈ R, (topoRank O v).val ≤ (topoRank O w).val)
    (closed : ∀ w : Cube n, (topoRank O v).val < (topoRank O w).val →
      w ≠ globalSink O → w ∈ U) :
    finalCredit R.card ≤ reserveFor U.card := by
  have separate : Disjoint (R.erase v) T := by
    apply disjoint_left.mpr
    intro w hw hw'
    have h := sameK O s (outIdx O s) (sub hv) (sub (mem_of_mem_erase hw))
    have e := edgeK O v (outIdx O v) w (show w ∈ nextSet O v from hT ▸ hw')
    linarith only [h,e]
  have broad : R.erase v ∪ T ⊆ insert (globalSink O) U := by
    intro w hw
    rw [mem_insert]
    exact or_iff_not_imp_left.mpr fun g => (mem_union.mp hw).elim
      (fun a => left w a g) (fun a => right w a g)
  have k := (card_le_card broad).trans (card_insert_le _ _)
  rw [card_union_of_disjoint separate,card_erase_of_mem hv] at k
  by_cases three : 3 ≤ R.card
  · have extra : 4 ≤ U.card := by
      by_cases e : R.card = 3
      · exact room_three O s v R U sub hv e hmin left closed
      omega
    rw [finalCredit,if_neg (by omega),if_neg (by omega),reserveFor,if_pos extra]
  rw [show R.card = 2 by omega]
  unfold finalCredit reserveFor
  split_ifs <;> first | omega | norm_num [closeCredit,LastFour.reserve,LastFour.reserveFive]


theorem first_sweep {n : ℕ} (O : AUSO n) (hn : n ≤ 8) (s : Cube n)
    (R : Finset (Cube n)) (hR : R = nextSet O s) (p : Cube n → ℝ)
    (hdef : ∀ w, p w = if w ∈ R then 1/(R.card:ℝ) else 0)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u) (sz : 2 ≤ R.card) :
    (∑ u, p u * expSteps O u) + F 1 + bonus R.card (1/(R.card:ℝ)) + rebate n R.card + finalCredit R.card ≤
      (∑ u ∈ available O s, costR (outIdx O u).card) + pot O p := by
  classical
  let A := (univ.filter (fun u => (topoRank O s).val < (topoRank O u).val)).erase (globalSink O)
  obtain ⟨v,hv,hmin⟩ := exists_min_image R (fun w => (topoRank O w).val)
    (card_pos.mp (by omega))
  have sub : R ⊆ nextSet O s := hR.subset
  have ne := spread_rank O sub hv hmin
  rw [card_erase_of_mem hv] at ne
  have hd : (outIdx O v).card ≠ 0 := by omega
  let S := A.filter fun w => (topoRank O v).val ≤ (topoRank O w).val
  have keep (w : Cube n) (hw : w ∈ R) (hg : w ≠ globalSink O) : w ∈ S :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,(ahead (sub hw)).1⟩⟩,hmin w hw⟩
  have hvS := keep v hv (fun e => hd ((card_outIdx_eq_zero_iff O v).mpr e))
  have hnos : globalSink O ∉ S := fun h => notMem_erase _ _ (mem_filter.mp h).1
  have hs (u : Cube n) (hu : u ∉ S) (hg : u ≠ globalSink O) : p u = 0 :=
    (hdef u).trans (if_neg (fun h => hu (keep u h hg)))
  have hclosed (u : Cube n) (hu : u ∈ S) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) : w ∈ S := by
    obtain ⟨ha,le⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,
      lt_trans (mem_filter.mp (mem_erase.mp ha).2).2 hw⟩⟩,le.trans hw.le⟩
  let T := nextSet O v
  have ht : R.card-1 ≤ T.card := by unfold T; rw [count_next]; exact ne
  have z := first_transfer O hn s v R T hR rfl p hdef hp h0 hv sz ht
  have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
  have hp' := linear p v T hvt (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd'.ne',sub_add_cancel] at hp'
  have h0' (u : Cube n) : 0 ≤ send p v T u := by
    unfold send
    split
    · exact le_rfl
    split
    · exact add_nonneg (h0 _) (div_nonneg (h0 _) hd'.le)
    exact h0 _
  have hs' (u : Cube n) (hu : u ∉ S.erase v) (hg : u ≠ globalSink O) :
      send p v T u = 0 := by
    by_cases he : u = v
    · simp [send,he]
    have h : u ∉ S := fun h => hu (mem_erase.mpr ⟨he,h⟩)
    have ht : u ∉ T := fun hx => h (hclosed v hvS u (ahead hx).1 hg)
    simp [send,he,ht,hs u h hg]
  have hc (u : Cube n) (hu : u ∈ S.erase v) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) :
      w ∈ S.erase v := by
    have hh := (mem_erase.mp hu).2
    refine mem_erase.mpr ⟨?_,hclosed u hh w hw hg⟩
    intro he
    subst w
    exact (not_lt_of_ge ((mem_filter.mp hh).2)) hw
  let src : Bool → Cube n := fun b => if b then v else s
  let q : Bool → ℝ := fun b => if b then p v/T.card else p v
  let members : Bool → Finset (Cube n) := fun b => if b then T else R.erase v
  have hq : ∀ b, 0 ≤ q b := by
    intro b
    unfold q
    split
    · exact div_nonneg (h0 _) hd'.le
    exact h0 _
  have hr : ∀ b, members b ⊆ nextSet O (src b) := by
    rintro (_|_)
    · exact (erase_subset _ _).trans sub
    exact fun _ h => h
  have pv : p v = 1/(R.card:ℝ) := (hdef v).trans (if_pos hv)
  have pay (w : Cube n) : (∑ b, if w ∈ members b then q b else 0) ≤ send p v T w := by
    rw [Fintype.sum_bool]
    by_cases he : w = v
    · subst w
      simp [members,send,hvt]
    have eq : (if w ∈ R.erase v then p v else 0) = p w := by
      rw [pv,hdef w]
      simp [he]
    change (if w ∈ T then p v/T.card else 0) + (if w ∈ R.erase v then p v else 0) ≤ _
    rw [eq,add_comm]
    by_cases hit : w ∈ T <;> simp [send,he,hit]
  have left : ∀ b, ∀ w ∈ members b, w ≠ globalSink O → w ∈ S.erase v := by
    rintro (_|_) w hw hg
    · exact mem_erase.mpr ⟨(mem_erase.mp hw).1,keep _ (mem_of_mem_erase hw) hg⟩
    exact mem_erase.mpr ⟨fun e => hvt (e ▸ (show w ∈ T from hw)),
      hclosed v hvS w (ahead (show w ∈ T from hw)).1 hg⟩
  have past : ∀ b, src b ≠ globalSink O ∧ src b ∉ S.erase v := by
    rintro (_|_)
    · have hns : s ≠ globalSink O := by
        intro e
        have h : R.card = 0 := by rw [hR,count_next,(card_outIdx_eq_zero_iff O s).mpr e]
        omega
      exact ⟨hns,fun e => (lt_irrefl _) (mem_filter.mp
        (mem_erase.mp (mem_filter.mp (mem_of_mem_erase e)).1).2).2⟩
    exact ⟨mt (card_outIdx_eq_zero_iff O v).mpr hd,notMem_erase _ _⟩
  have step := sweepR O hn (S.erase v) (send p v T) hp' h0' hs'
    (fun he => hnos (mem_of_mem_erase he)) hc Bool src q hq members hr pay left past
  have reserve := room O s v R T (S.erase v) sub hv rfl sz ht (left false) (left true) hmin
    (fun w hw hg => mem_erase.mpr ⟨fun e => (lt_irrefl _ : ¬ (topoRank O v).val < (topoRank O v).val) (e ▸ hw),
      hclosed v hvS w hw hg⟩)
  rw [Fintype.sum_bool] at step
  simp only [members,q,if_true,Bool.false_eq_true,if_false] at step
  have drop : (∑ u, send p v T u * expSteps O u) =
      (∑ u, p u * expSteps O u) - p v := by
    rw [linear p v T hvt (expSteps O),next_exp O v hd]
    change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
    ring
  rw [drop] at step
  have bills := sum_erase_add _ (fun u => costR (outIdx O u).card) hvS
  have idT : T.card = (outIdx O v).card := count_next O v
  rw [← idT] at bills
  have within : S ⊆ available O s := fun u hu => remains O s u
    (mem_filter.mp (mem_erase.mp (mem_filter.mp hu).1).2).2
  have mono := first_price O hn s v (sub hv) S within
    (fun _ hu => (mem_filter.mp hu).2) R.card T.card (by rw [hR,count_next]) idT ht
  rw [← pv]
  linarith only [step,bills,z,mono,reserve]

theorem first_bound {n : ℕ} (O : AUSO n) (hn : n ≤ 8)
    (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    expSteps O v + F 1 + bonus (outIdx O v).card (1/((outIdx O v).card:ℝ)) +
      rebate n (outIdx O v).card + finalCredit (outIdx O v).card ≤
      (∑ u ∈ available O v, costR (outIdx O u).card) + 1 +
        (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
  classical
  by_cases hl : (outIdx O v).card = 1
  · have zero : rebate n (outIdx O v).card = 0 := by
      rw [hl]
      unfold rebate
      split_ifs <;> rfl
    rw [finalCredit,if_pos hl,add_zero,zero,add_zero]
    refine le_trans (afterR O hn v hd) (add_le_add_left (add_le_add_left ?_ _) _)
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun u hu => remains O v u (mem_filter.mp (mem_erase.mp hu).2).2
    exact fun _ _ _ => nonneg_price _
  let T := nextSet O v
  let p := fun u => if u ∈ T then 1/(T.card:ℝ) else 0
  let S := available O v
  have hdp : 0 < (T.card:ℝ) := by
    unfold T
    rw [count_next]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hp : ∑ u, p u = 1 := by
    unfold p
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ 1 hdp.ne'
  have h0 (u : Cube n) : 0 ≤ p u := by unfold p; split <;> positivity
  have sz : 2 ≤ T.card := by unfold T; rw [count_next]; omega
  have hz := first_sweep O hn v T rfl p (fun _ => rfl) hp h0 sz
  have hpair : pair O p p = 0 := by
    apply vanish
    intro u w hu hw
    have a : u ∈ T := by by_contra h; exact hu (if_neg h)
    have b : w ∈ T := by by_contra h; exact hw (if_neg h)
    exact sameK O v (outIdx O v) a b
  have hpot : pot O p = (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
    rw [pot,hpair,zero_div,add_zero]
    have he (u : Cube n) : F (p u) = if u ∈ T then F (1/(T.card:ℝ)) else 0 := by
      by_cases ht : u ∈ T <;> simp [p,ht]
    simp_rw [he]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    unfold T
    rw [count_next]
  have he : expSteps O v = 1 + ∑ u, p u * expSteps O u := by
    rw [next_exp O v hd]
    unfold p
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,← mul_sum]
    unfold T
    ring
  rw [hpot,show T.card = (outIdx O v).card from count_next O v] at hz
  change _ ≤ (∑ u ∈ S, costR (outIdx O u).card) + 1 + _
  linarith only [hz,he]


theorem small_by_start {n : ℕ} (O : AUSO n) (hn : n ≤ 8) (v : Cube n) :
    expSteps O v ≤ startBase (outIdx O v).card ^ n := by
  classical
  by_cases hd : (outIdx O v).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd]
    exact pow_nonneg (cap_base _).1 _
  have hl : 1 ≤ degree O v := Nat.pos_of_ne_zero hd
  have hu : degree O v ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have h := first_bound O hn v hd
  have t := tabulateR n (degree O v) (hl.trans hu) hn hl hu
  have p := total_price O v costR
  simp only [degree] at p t h
  linarith only [p,t,h]

theorem smallR {n : ℕ} (O : AUSO n) (hn : n ≤ 8) (v : Cube n) :
    expSteps O v ≤ (163001/100000:ℝ)^n :=
  (small_by_start O hn v).trans (pow_le_pow_left₀ (cap_base _).1 (cap_base _).2 _)

end
end FamilyWalk

namespace TiltNumbers
open Real TiltEdge

theorem factor (r : ℝ) (hr : 0 ≤ r) :
    slope r ≤ log 2 * (1-193147/693148*r) := by
  have h : log 2 ≤ 693148/1000000 := by linarith only [log_two_lt_d9]
  unfold TiltEdge.slope gain
  linarith only [mul_le_mul_of_nonneg_right h hr]

theorem admissible (r : ℝ) (hr : r ≤ 2/5) : 8/13 ≤ slope r := by
  unfold TiltEdge.slope gain
  linarith only [hr,log_two_gt_d9]

set_option maxHeartbeats 1500000 in
theorem budget (x : ℝ) (hx : 54 ≤ x) :
    let r := 721/100/(x+1)
    let a := 1+1/(2*(x+1))
    let m := x+5/2
    let z := 1+25/(12*m^2)
    (1-193147/693148*r) * (1/a+1/32/m^2) ≤ (5/m*z - loss r) * ((x+199/200)/5) := by
  dsimp only
  unfold loss gain
  obtain ⟨t, ht, eq⟩ := exists_nonneg_add_of_le hx
  rw [← eq]
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

end TiltNumbers

namespace TiltNumbers
open Real TiltEdge EarlierCutoff Bio.RandomEdgeAUSO

theorem middle_numbers (n : ℕ) (hn : 6 ≤ n) (hu : n ≤ 53) :
    let x := 5/((n:ℝ)+3/2)
    let r := min (2/5:ℝ) (721/100/((n:ℝ)+1))
    let y := (1+x)/4
    let low := 2*x/(2+x) + 2/3*(x/(2+x))^3 - loss r
    0 < low ∧ (1-193147/693148*r) *
      (2.7183*((1+y)^n-1) + 1/20 + 3.348*((1+y^3)^n-1)) ≤
      low * (7.389/5*((n:ℝ)+199/200)*(5/4:ℝ)^n) := by
  dsimp only
  unfold loss gain
  interval_cases n <;> norm_num [min_def]

open Real Bio.RandomEdgeAUSO TiltEdge OrderFilter EarlierCutoff SuffixAUSO

theorem dlarge {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 54 ≤ n) (hd : 1 ≤ (outIdx O v).card) :
    expSteps O v ≤ (1-portion (outIdx O v).card) *
      (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) := by
  have h54 : (54:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  let θ := log (1+5/(n:ℝ))
  let y := exp θ/4
  let B := (5/4:ℝ)^n
  let a := 1 + 1/(2*((n:ℝ)+1))
  let m := (n:ℝ)+5/2
  let z := 1+25/(12*m^2)
  have ha : 0 < a := by unfold a; positivity
  have hB : 0 < B := by unfold B; positivity
  have hm : 0 < m := by unfold m; positivity
  have hz : 0 < z := by unfold z; positivity
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have ht : 5/m*z ≤ θ := by
    refine le_trans ?_ (log_lower_cubic (5/(n:ℝ)) (by positivity))
    apply le_of_eq
    unfold z m
    field_simp
    ring
  have hy : y = (1+5/(n:ℝ))/4 := by unfold y θ; rw [exp_log (by positivity)]
  have hmain : (1+y)^n ≤ B * exp 1 * (1/a) := by
    rw [hy, show 1+(1+5/(n:ℝ))/4 = 5/4*(1+1/(n:ℝ)) by ring, mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ha]
    exact LocalFlow.power_saving n np
  have hsmall : (1+y^3)^n ≤ B * (409/500:ℝ)^n := by
    unfold B
    rw [← mul_pow]
    have yb : y ≤ 11/39 := by rw [hy]; field_simp; linarith
    have yp : 0 ≤ y := by unfold y; positivity
    apply pow_le_pow_left₀ (by positivity)
    linarith only [pow_le_pow_left₀ yp yb 3]
  have he : 1/6*(exp 1)^3 ≤ (exp 1)^2*(11/24) := by
    have e : exp 1 ≤ 11/4 := by linarith only [exp_one_lt_d9]
    nlinarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (exp 1))]
  let r := 721/100/((n:ℝ)+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 2/5 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith only [h54]
  have hlr := admissible r hr'
  have hpos : 0 < slope r := by linarith only [hlr]
  obtain ⟨hu,hp₁,hp₂⟩ := high n hn
  rw [← hy] at hu hp₁ hp₂
  have h := reduced O v hd θ r hr hr' hlr y rfl hu hp₁ hp₂
  have right : budgetAt n y ≤ exp 1*(1+y)^n + 1/6*(exp 1)^3*(1+y^3)^n := by
    unfold budgetAt
    linarith only [exp_one_gt_d9,pow_nonneg (exp_pos 1).le 3]
  have e := (mul_le_mul_of_nonneg_left right hpos.le).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hmain (exp_pos 1).le)
        (mul_le_mul he hsmall (by positivity) (by positivity))) hpos.le)
  have hg : 11/24*(409/500:ℝ)^n ≤ 1/32/m^2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (EarlierCutoff.geom n hn)
    unfold m
    ring
  have hb : (1-193147/693148*r) * (1/a+1/32/m^2) ≤
      (5/m*z-loss r)*(((n:ℝ)+199/200)/5) := TiltNumbers.budget n h54
  have hf : 0 < 1-193147/693148*r := by linarith only [hr']
  have hp : 0 < 5/m*z-loss r := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hb) (by positivity)
  have hs : 5/m*z-loss r ≤ θ-loss r := by linarith only [ht]
  apply le_of_mul_le_mul_left _ (hp.trans_le hs)
  rw [mul_left_comm]
  refine h.trans (mul_le_mul_of_nonneg_left (e.trans ?_) (remaining_nonneg _))
  rw [show exp 2 = exp 1 ^ 2 by rw [sq, ← exp_add]; norm_num]
  calc
    _ = slope r * (exp 1 ^ 2 * B * (1/a + 11/24*(409/500:ℝ)^n)) := by ring
    _ ≤ (log 2 * (1-193147/693148*r)) * (exp 1 ^ 2 * B * (1/a + 1/32/m^2)) :=
        mul_le_mul (factor r hr) (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg)
          (by positivity)) (by positivity) (by positivity)
    _ = (log 2 * exp 1 ^ 2 * B) * ((1-193147/693148*r)*(1/a+1/32/m^2)) := by ring
    _ ≤ (log 2 * exp 1 ^ 2 * B) * ((θ-loss r)*(((n:ℝ)+199/200)/5)) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hs
          (by positivity))) (by positivity)
    _ = _ := by unfold B; ring

theorem dmiddle {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 7 ≤ n) (hu : n ≤ 53) (hd : 1 ≤ (outIdx O v).card) :
    expSteps O v ≤ (1-portion (outIdx O v).card) *
      (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) := by
  let x := 5/((n:ℝ)+3/2)
  let r := min (2/5:ℝ) (721/100/((n:ℝ)+1))
  let y := (1+x)/4
  let low := 2*x/(2+x) + 2/3*(x/(2+x))^3 - loss r
  let θ := log (1+x)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 2/5 := min_le_left _ _
  have hf : 0 < 1-193147/693148*r := by linarith only [hr']
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have ht : low ≤ θ - loss r := by
    unfold low θ
    linarith only [EarlierCutoff.log_lower_cubic x hx]
  have eq : exp θ/4 = y := by unfold θ y; rw [exp_log (by positivity)]
  obtain ⟨hp,hm⟩ := middle_numbers n (by omega) hu
  change 0 < low at hp
  have e1 : exp 1 ≤ 2.7183 := by linarith only [exp_one_lt_d9]
  have e2 : 7.389 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith only [exp_one_gt_d9]
  have e3 : 1/6*(exp 1)^3 ≤ 3.348 := by
    linarith only [pow_le_pow_left₀ (exp_pos _).le e1 3]
  have a : 0 ≤ (1+y)^n-1 := sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right hy))
  have b : 0 ≤ (1+y^3)^n-1 := sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right
      (pow_nonneg hy 3)))
  obtain ⟨hyu,hy1,hy2⟩ := medium n hn hu
  have h := reduced O v hd θ r hr hr' (admissible r hr') y eq hyu hy1 hy2
  apply le_of_mul_le_mul_left _ (hp.trans_le ht)
  rw [mul_left_comm]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (remaining_nonneg _))
  unfold budgetAt
  refine le_trans (mul_le_mul (factor r hr) (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right e1 a) (le_refl (1/20:ℝ))) (mul_le_mul_of_nonneg_right e3 b))
    (by positivity) (by positivity)) ?_
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hm hl.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul ht
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right e2 (by norm_num)) (by positivity)) (by positivity))
    (by positivity) (hp.trans_le ht).le) hl.le) ?_
  apply le_of_eq
  ring

theorem dsmall (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 6) (s : ℕ) (hs : 1 ≤ s) :
    (163001/100000:ℝ)^n ≤ (1-portion s) * (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) := by
  have e2 : 7.389 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith only [exp_one_gt_d9]
  have h2 : 0.693 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hp : (4/5:ℝ) ≤ 1-portion s := by
    unfold portion
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) hs
    linarith only [h]
  refine le_trans ?_ (mul_le_mul hp (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul h2 e2 (by norm_num) (by positivity)) (by norm_num))
    (by positivity)) (by positivity)) (by positivity) (remaining_nonneg _))
  interval_cases n <;> norm_num

theorem degree_bound {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ (1-portion (outIdx O v).card) *
      (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) := by
  by_cases hd : (outIdx O v).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd,hd]
    simp [portion]
  have hd' : 1 ≤ (outIdx O v).card := Nat.pos_of_ne_zero hd
  by_cases h : 54 ≤ n
  · exact dlarge O v h hd'
  by_cases h' : 7 ≤ n
  · exact dmiddle O v h' (by omega) hd'
  have hl := (Finset.card_le_univ (outIdx O v)).trans_eq (Fintype.card_fin n)
  exact (FamilyWalk.smallR O (by omega) v).trans (dsmall n (hd'.trans hl) (by omega) _ hd')

theorem all_dimensions {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have h : 1 - portion (outIdx O v).card ≤ 1 := sub_le_self _ (by unfold portion; positivity)
  exact (degree_bound O v).trans (mul_le_of_le_one_left (by positivity) h)

end TiltNumbers

namespace TiltNumbers
open Real TiltEdge Bio.RandomEdgeAUSO

open FamilyWalk

theorem growth (n : ℕ) (hn : 9 ≤ n) (d : ℕ) :
    (1 - (1/5:ℝ)^d) * (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) ≤ startBase d ^ n := by
  have hd : 0 ≤ 1 - (1/5:ℝ)^d := OrderFilter.remaining_nonneg _
  have hr : (79:ℝ)/50 ≤ startBase d := by unfold startBase; split_ifs <;> norm_num
  induction n,hn using Nat.le_induction with
  | base =>
    have h2 : log 2 ≤ 694/1000 := by linarith only [log_two_lt_d9]
    have he : exp 2 ≤ 37/5 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2,
        show exp 1 * exp 1 = exp 1 ^ 2 from (sq _).symm]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul h2 he (exp_pos _).le (by norm_num)) (by norm_num))
      (by positivity)) (by positivity)) hd) ?_
    unfold startBase
    split
    next h => interval_cases d <;> norm_num
    split
    next h => subst d; norm_num
    have e : 1 - (1/5:ℝ)^d ≤ 1 := sub_le_self _ (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right e (by positivity)) ?_
    split_ifs <;> norm_num
  | succ n hn ih =>
    have nh : (9:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (cap_base d).1)
    push_cast
    have z : 0 ≤ (n:ℝ)+199/200 := by positivity
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*startBase d := by
      linarith only [nh,mul_le_mul_of_nonneg_left hr z]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ (1-(1/5:ℝ)^d) * (log 2 * exp 2 / 5 * (5/4:ℝ)^n) by positivity)]

end TiltNumbers

/- Restricting Random-Edge to a facet. A degree-one vertex is the sink
of its own facet. The walk after its one obligatory move is exactly
the walk in the opposite facet. -/
namespace FacetWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO OrderFilter
noncomputable section

def ins {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Cube n) : Cube (n+1) :=
  Fin.insertNth i b x

@[simp] theorem same {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Cube n) : ins i b x i = b :=
  by simp [ins]

@[simp] theorem other {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Cube n) (j : Fin n) :
    ins i b x (i.succAbove j) = x j := by simp [ins]

theorem write {n : ℕ} (i : Fin (n+1)) (v : Cube (n+1)) : ins i (v i) (v ∘ i.succAbove) = v := by
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩ <;> simp

theorem move {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Cube n) (j : Fin n) :
    ins i b (flipAt x j) = flipAt (ins i b x) (i.succAbove j) := by
  funext k
  rcases i.eq_self_or_eq_succAbove k with rfl|⟨l,rfl⟩
  · rw [flipAt_ne_coord _ (Fin.succAbove_ne _ _).symm,same,same]
  by_cases e : l = j
  · subst l
    rw [other,flipAt_self,flipAt_self,other]
  rw [other,flipAt_ne_coord _ e,flipAt_ne_coord _ (show i.succAbove l ≠ i.succAbove j from fun h => e (Fin.succAbove_right_injective h)),other]

theorem cross {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Cube n) :
    flipAt (ins i b x) i = ins i (!b) x := by
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩
  · rw [flipAt_self,same,same]
  rw [flipAt_ne_coord _ (Fin.succAbove_ne _ _),other,other]


def faceDir {n : ℕ} (O : AUSO (n+1)) (i : Fin (n+1)) (b : Bool) (x : Cube n) (j : Fin n) := O.orient (ins i b x) (i.succAbove j)

theorem lift_sink {n : ℕ} (O : AUSO (n+1)) (i : Fin (n+1)) (b : Bool) (p : Fin n → Option Bool) (x : Cube n) :
    IsSinkIn (faceDir O i b) p x ↔
    IsSinkIn O.orient (Fin.insertNth i (some b) p) (ins i b x) := by
  constructor
  · rintro ⟨f,g⟩
    constructor
    · intro j t h
      rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩
      · rw [Fin.insertNth_apply_same,Option.some.injEq] at h
        exact (same _ _ _).trans h
      rw [Fin.insertNth_apply_succAbove] at h
      exact (other _ _ _ _).trans (f _ _ h)
    intro j h
    rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩
    · simp at h
    rw [Fin.insertNth_apply_succAbove] at h
    exact g _ h
  rintro ⟨f,g⟩
  constructor
  · intro j t h
    rw [← other i b x j]
    exact f _ t (by rw [Fin.insertNth_apply_succAbove,h])
  intro j h
  exact g (i.succAbove j) (by rw [Fin.insertNth_apply_succAbove,h])

def past {n : ℕ} (O : AUSO (n+1)) (i : Fin (n+1)) (b : Bool) (x : Cube n) :=
  univ.filter fun y : Cube n => O.rank (ins i b y) < O.rank (ins i b x)

def facet {n : ℕ} (O : AUSO (n+1)) (i : Fin (n+1)) (b : Bool) : AUSO n where
  orient := faceDir O i b
  consistent x j := by unfold faceDir; rw [move,O.consistent]
  rank x := (past O i b x).card
  rank_lt x := by
    rw [← card_cube,← Finset.card_univ]
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,fun e => ?_⟩
    exact (lt_irrefl _) (Finset.mem_filter.mp (e (Finset.mem_univ x))).2
  rank_mono x j hj := by
    have a := O.rank_mono (ins i b x) (i.succAbove j) hj
    rw [← move] at a
    apply Finset.card_lt_card
    refine ⟨fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hy).2).trans a⟩,?_⟩
    intro e
    have t := e (Finset.mem_filter.mpr ⟨Finset.mem_univ x,a⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp t).2
  face_unique_sink p := by
    obtain ⟨v,h,unique⟩ := O.face_unique_sink (Fin.insertNth i (some b) p)
    have ve : ins i b (v ∘ i.succAbove) = v := by
      have g := h.1 i b (Fin.insertNth_apply_same _ _ _)
      rw [← g,write]
    refine ⟨v ∘ i.succAbove,(lift_sink O i b p _).mpr (by rw [ve]; exact h),?_⟩
    intro x hx
    have e := unique _ ((lift_sink O i b p _).mp hx)
    funext j
    rw [Function.comp_apply,← e,other]

theorem mask {n : ℕ} (O : AUSO (n+1)) (i : Fin (n+1)) (b : Bool) (x : Cube n) (h : i ∉ outIdx O (ins i b x)) :
    outIdx O (ins i b x) = (outIdx (facet O i b) x).image i.succAbove := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩
  · exact iff_of_false h (by rintro g; obtain ⟨l,_,he⟩ := Finset.mem_image.mp g; exact Fin.succAbove_ne _ _ he)
  have e : i.succAbove k ∈ Finset.image i.succAbove (outIdx (facet O i b) x) ↔ k ∈ outIdx (facet O i b) x := by
    constructor
    · intro he
      obtain ⟨l,hl,eh⟩ := Finset.mem_image.mp he
      rwa [← Fin.succAbove_right_injective eh]
    exact fun h => Finset.mem_image_of_mem _ h
  rw [e,mem_outIdx_iff,mem_outIdx_iff]
  rfl

/- A suffix lying in the displayed facet has the same Bellman solution there. -/
theorem tail {n : ℕ} (O : AUSO (n+1)) (i : Fin (n+1)) (b : Bool) (r : ℕ) (hr : ∀ y, r ≤ idx O y → y i = b) (x : Cube n)
    (h : r ≤ idx O (ins i b x)) :
    expSteps O (ins i b x) = expSteps (facet O i b) x := by
  suffices ∀ m : ℕ, ∀ z : Cube n, r ≤ idx O (ins i b z) →
      O.rank (ins i b z) + m ≥ 2^(n+1) →
      expSteps O (ins i b z) = expSteps (facet O i b) z from
    this (2^(n+1)) x h (by omega)
  intro m
  induction m with
  | zero =>
    intro z _ e
    have := O.rank_lt (ins i b z)
    omega
  | succ m ih =>
    intro z hz he
    have inside : i ∉ outIdx O (ins i b z) := by
      intro e
      have step := Nat.succ_lt_succ (topoRank_lt_of_orient O ((mem_outIdx_iff _ _ _).mp e))
      have bad := hr _ (le_trans hz step.le)
      rw [cross,same] at bad
      cases b <;> contradiction
    have ho := mask O i b z inside
    have hc := congrArg Finset.card ho
    rw [Finset.card_image_of_injective _ (show Function.Injective i.succAbove from Fin.succAbove_right_injective)] at hc
    by_cases hzero : (outIdx (facet O i b) z).card = 0
    · rw [expSteps_eq_zero_of_card_zero O (hc.trans hzero),
        expSteps_eq_zero_of_card_zero _ hzero]
    rw [expSteps_bellman O (hc.trans_ne hzero), expSteps_bellman _ hzero, hc, ho,
      Finset.sum_image (show Function.Injective i.succAbove from Fin.succAbove_right_injective).injOn]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : O.orient (ins i b z) (i.succAbove j) = true :=
      (mem_outIdx_iff (facet O i b) z j).mp hj
    have a := O.rank_mono _ _ hj'
    have c := Nat.succ_lt_succ (topoRank_lt_of_orient O hj')
    rw [← move] at a c ⊢
    exact ih _ (le_trans hz c.le) (by omega)

theorem reduce {n : ℕ} (O : AUSO (n+1)) (v : Cube (n+1)) (hv : (outIdx O v).card = 1) :
    ∃ (P : AUSO n) (x : Cube n), expSteps O v = 1 + expSteps P x := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hv
  have step := Nat.succ_lt_succ (topoRank_lt_of_orient O
    ((mem_outIdx_iff O v j).mp (by simp [hj])))
  have cut (y : Cube (n+1)) (hy : idx O (flipAt v j) ≤ idx O y) : y j = !(v j) := by
    by_contra hn
    have he : y j = v j := by
      cases h : y j <;> cases g : v j <;> simp [h,g] at hn ⊢
    have e : idx O y ≤ idx O v := by
      refine extreme O v y (univ.erase j) ?_ false ?_
      · intro a ha
        have : a = j := by simpa using ha
        rwa [this]
      intro a ha
      apply Bool.eq_false_iff.mpr
      intro ht
      have e := (mem_outIdx_iff O v a).mpr ht
      rw [hj,Finset.mem_singleton] at e
      exact (Finset.mem_erase.mp ha).1 e
    exact (not_lt_of_ge (hy.trans e)) step
  let x := v ∘ j.succAbove
  have hflip : ins j (!(v j)) x = flipAt v j := by
    rw [← cross]
    unfold x
    rw [write]
  refine ⟨facet O j (!(v j)), x, ?_⟩
  rw [expSteps_bellman _ (by omega : (outIdx O v).card ≠ 0), hj,
    Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  rw [← tail O j (!(v j)) _ cut x (by rw [hflip]),hflip]

end
end FacetWalk


namespace TiltNumbers
open Real Bio.RandomEdgeAUSO FamilyWalk

theorem by_start {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ startBase (outIdx O v).card ^ n := by
  by_cases h : n ≤ 8
  · exact small_by_start O h v
  exact (degree_bound O v).trans (growth n (by omega) _)

theorem uniform {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ (163001/100000:ℝ)^n :=
  (by_start O v).trans (pow_le_pow_left₀ (cap_base _).1 (cap_base _).2 _)


/-- One mandatory step followed by the general entropy estimate. -/
theorem tail_price (n : ℕ) (hn : 9 ≤ n) :
    1 + log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n ≤ (15473/10000:ℝ)^(n+1) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  induction n,hn using Nat.le_induction with
  | base =>
    have h2 : log 2 ≤ 694/1000 := by linarith only [log_two_lt_d9]
    have he : exp 2 ≤ 37/5 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2,
        show exp 1 * exp 1 = exp 1 ^ 2 from (sq _).symm]
    refine le_trans (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul h2 he (exp_pos _).le (by norm_num)) (by norm_num))
      (by positivity)) (by positivity))) ?_
    norm_num
  | succ n hn ih =>
    have en : (9:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ (5/4:ℝ),pow_succ (15473/10000:ℝ) (n+1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*(15473/10000) := by
      linarith only [en]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ log 2 * exp 2 / 5 * (5/4:ℝ)^n by positivity)]

theorem degree_one {n : ℕ} (O : AUSO n) (v : Cube n) (hv : (outIdx O v).card = 1) :
    expSteps O v ≤ (15473/10000:ℝ)^n := by
  cases n with
  | zero =>
    have h := (Finset.card_le_univ (outIdx O v)).trans_eq (Fintype.card_fin 0)
    omega
  | succ n =>
    obtain ⟨P,x,e⟩ := FacetWalk.reduce O v hv
    rw [e]
    by_cases h : n ≤ 1
    · refine (add_le_add (le_refl (1:ℝ)) (SuffixAUSO.expSteps_le_pow_sub_one P x)).trans ?_
      interval_cases n <;> norm_num
    by_cases h' : n ≤ 8
    · have hl : 2 ≤ n := by omega
      refine (add_le_add (le_refl (1:ℝ)) (uniform P x)).trans ?_
      interval_cases n <;> norm_num
    exact (add_le_add (le_refl (1:ℝ)) (all_dimensions P x)).trans (tail_price n (by omega))

theorem both {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ min ((163001/100000:ℝ)^n)
      ((1 - (1/5:ℝ)^(outIdx O v).card) *
       (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n)) :=
  le_min (uniform O v) (degree_bound O v)

end TiltNumbers

/-!
Tracking the number of predecessors still capable of sending mass through
a vertex during the first few eliminations. This augments the family
accounting of @0thomas. All exceptional cases are small cubes.
-/
noncomputable section
namespace EarlyFlow
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk FamilyWalk

def Critical (n d : ℕ) : Prop :=
  (n = 5 ∧ d = 4) ∨ (n = 6 ∧ d = 4) ∨ (n = 6 ∧ d = 5) ∨
    (n = 6 ∧ d = 6)

def steps (_n d : ℕ) : ℕ := if d = 5 then 4 else 2

def incoming {n : ℕ} (O : AUSO n) (v : Cube n) :=
  univ.filter fun u => v ∈ nextSet O u

lemma incoming_count {n : ℕ} (O : AUSO n) (v : Cube n) :
    (univ.filter fun u => v ∈ nextSet O u).card + (outIdx O v).card = n := by
  have e : (univ.filter fun u => v ∈ nextSet O u) = (outIdx O v)ᶜ.image (flipAt v) := by
    ext u
    simp only [mem_filter,mem_univ,true_and,nextSet,mem_image,mem_compl]
    constructor
    · rintro ⟨i,h,rfl⟩
      refine ⟨i,?_,flipAt_involutive u i⟩
      rw [mem_outIdx_iff,O.consistent,(mem_outIdx_iff O u i).mp h]
      decide
    rintro ⟨i,h,rfl⟩
    refine ⟨i,?_,flipAt_involutive v i⟩
    rw [mem_outIdx_iff,O.consistent]
    rw [mem_outIdx_iff] at h
    cases hv : O.orient v i
    · decide
    exact (h hv).elim
  rw [e,card_image_of_injective _ (fun _ _ h => flipAt_inj v h),card_compl,Fintype.card_fin]
  exact Nat.sub_add_cancel ((card_le_univ _).trans_eq (Fintype.card_fin n))

theorem size_available {n : ℕ} (O : AUSO n) (v : Cube n) :
    (available O v).card + 2^(n-(outIdx O v).card) = 2^n := by
  classical
  let e := Equiv.ofBijective (outIdx O) (outIdx_bijective O)
  have ss := e.sum_comp (fun T => if outIdx O v ⊆ T then (1:ℝ)^T.card else 0)
  rw [OrderFilter.supersets] at ss
  change (∑ u, if outIdx O v ⊆ outIdx O u then (1:ℝ)^(outIdx O u).card else 0) = _ at ss
  simp only [one_pow,one_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ss
  norm_num at ss
  have z : (univ.filter fun u => outIdx O v ⊆ outIdx O u).card =
      2^(n-(outIdx O v).card) := by exact_mod_cast ss
  have k := card_filter_add_card_filter_not (s := (univ : Finset (Cube n)))
    (fun u => outIdx O v ⊆ outIdx O u)
  rw [card_univ,card_cube,z] at k
  rw [add_comm]
  exact k

theorem prefix_supersets {n : ℕ} (O : AUSO n) (v : Cube n) :
    2^(n-(outIdx O v).card) ≤ (topoRank O v).val+1 := by
  let S := (available O v)ᶜ
  let rank := fun u => (topoRank O u).val
  have e : S.card = 2^(n-(outIdx O v).card) := by
    unfold S
    rw [card_compl,card_cube]
    rw [← size_available O v,Nat.add_sub_cancel_left]
  have sub : S.image rank ⊆ range ((topoRank O v).val+1) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have le : outIdx O v ⊆ outIdx O u := by
      by_contra h
      exact (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_range.mpr (OrderFilter.antitone O le)
  have inj : Function.Injective rank := fun _ _ eq => idx_inj O (congrArg Nat.succ eq)
  have z := card_le_card sub
  rwa [card_range,card_image_of_injective S inj,e] at z

theorem low {n : ℕ} (O : AUSO n) {a u : Cube n} (h : u ∈ available O a) :
    (outIdx O u).card < n := by
  by_contra! bad
  have un : outIdx O u = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin]; exact bad)
  exact (mem_filter.mp h).2 (by rw [un]; exact subset_univ _)

theorem near_top {n : ℕ} (O : AUSO n) {v : Cube n} {S : Finset (Cube n)}
    (hv : v ∈ S) (hnos : globalSink O ∉ S)
    (hmin : ∀ u ∈ S, (topoRank O v).val ≤ (topoRank O u).val)
    (room : 2^n + 1 ≤ S.card+8) : n ≤ (outIdx O v).card+2 := by
  have sub : S.erase v ⊆ available O v := by
    intro u hu
    obtain ⟨ne,hit⟩ := mem_erase.mp hu
    exact remains O v u (lt_of_le_of_ne (hmin u hit) fun he =>
      ne (idx_inj O (congrArg Nat.succ he.symm)))
  have sink : globalSink O ∈ available O v := by
    apply remains
    have h := (topoRank O v).isLt
    apply lt_of_le_of_ne _ (fun he => hnos ((show v = globalSink O from idx_inj O (congrArg Nat.succ he)) ▸ hv))
    rw [topoRank_globalSink]
    omega
  have size := card_le_card (insert_subset sink sub)
  rw [card_insert_of_notMem (fun h => hnos (mem_of_mem_erase h)),card_erase_of_mem hv] at size
  have tot := size_available O v
  have card := card_pos.mpr (show S.Nonempty from ⟨_,hv⟩)
  by_contra! far
  have h : 2^3 ≤ (2:ℕ)^(n-(outIdx O v).card) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem init_room {n d : ℕ} (O : AUSO n) (a : Cube n) (S : Finset (Cube n))
    (core : Critical n d) (hd : (outIdx O a).card = d)
    (full : ∀ u ∈ available O a, 1 ≤ (outIdx O u).card → u ∈ S) :
    2^n + steps n d ≤ (S.card-1)+8 := by
  have h : available O a ⊆ insert (globalSink O) S := by
    intro u hu
    rw [mem_insert]
    exact or_iff_not_imp_left.mpr fun ne => full u hu
      (Nat.pos_of_ne_zero (mt (card_outIdx_eq_zero_iff O u).mp ne))
  have v := (card_le_card h).trans (card_insert_le _ _)
  have k := size_available O a
  rw [hd] at k
  have b : 2^(n-d) + steps n d ≤ 6 := by
    rcases core with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  omega

theorem shadow {n : ℕ} (O : AUSO n) {s w : Cube n} (hw : w ∈ nextSet O s) :
    ∃ (j : Fin n) (u : Cube n), flipAt s j = w ∧ u ∈ available O s ∧
      outIdx O u = univ.erase j ∧ (outIdx O u).card = n-1 ∧ idx O u ≤ idx O w := by
  obtain ⟨i,hi,hf⟩ := mem_image.mp hw
  have ni : i ∉ outIdx O w := by
    rw [← hf,mem_outIdx_iff,O.consistent,(mem_outIdx_iff O s i).mp hi]
    decide
  obtain ⟨u,hu⟩ := (outIdx_bijective O).2 (univ.erase i)
  refine ⟨i,u,hf,mem_filter.mpr ⟨mem_univ _,?_⟩,hu,?_,OrderFilter.antitone O ?_⟩
  · intro h
    have h' := h hi
    rw [hu] at h'
    exact notMem_erase _ _ h'
  · rw [hu,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [hu]
  intro j hj
  exact mem_erase.mpr ⟨fun e => ni (e ▸ hj),mem_univ _⟩

def Protected {n : ℕ} (O : AUSO n) (a : Cube n) (S : Finset (Cube n)) : Prop :=
  ∀ u ∈ available O a, (outIdx O u).card = n-1 → u ∉ nextSet O a → u ∈ S

theorem first_sibling {n : ℕ} (O : AUSO n) {a w : Cube n} {S : Finset (Cube n)}
    (hw : w ∈ nextSet O a) (keep : Protected O a S)
    (early : ∀ u ∈ S, (topoRank O w).val ≤ (topoRank O u).val) :
    (outIdx O w).card = n-1 := by
  obtain ⟨j,u,hj,hu,eu,cu,le⟩ := shadow O hw
  have h : u = w := by
    by_cases mem : u ∈ nextSet O a
    · obtain ⟨i,hi,ei⟩ := mem_image.mp mem
      have ni : i ∉ outIdx O u := by
        rw [← ei,mem_outIdx_iff,O.consistent,(mem_outIdx_iff O a i).mp hi]
        decide
      have ij : i = j := by
        by_contra ne
        exact ni (by rw [eu]; exact mem_erase.mpr ⟨ne,mem_univ _⟩)
      rw [← ei,ij,hj]
    exact idx_inj O (le_antisymm le (Nat.succ_le_succ (early u (keep u hu cu mem))))
  exact h ▸ cu

/- Keep the standard inflow per edge and an additive upper bound
for the total excess from the few exceptional transfers. -/
def theta (n d : ℕ) : ℝ := 1 / ((d:ℝ) * ((n - 1 : ℕ) : ℝ))

def arrived {n : ℕ} (O : AUSO n) (a : Cube n) (S : Finset (Cube n)) (u : Cube n) :=
  (incoming O u).erase a \ S

def BaseMass {n : ℕ} (O : AUSO n) (a : Cube n) (d : ℕ) (u : Cube n) : ℝ :=
  if u ∈ nextSet O a then 1/(d:ℝ) else 0

def Balanced {n : ℕ} (O : AUSO n) (a : Cube n) (d : ℕ) (S : Finset (Cube n))
    (p : Cube n → ℝ) (slack : ℝ) : Prop :=
  ∀ u ∈ S, BaseMass O a d u ≤ p u ∧
    p u ≤ BaseMass O a d u + ((arrived O a S u).card:ℝ) * theta n d + slack

theorem count_arrived {n : ℕ} (O : AUSO n) (a : Cube n) (S : Finset (Cube n)) (u : Cube n) :
    (arrived O a S u).card + (outIdx O u).card + (if u ∈ nextSet O a then 1 else 0) ≤ n := by
  have le := card_le_card (show arrived O a S u ⊆ (incoming O u).erase a from
    sdiff_subset)
  have all : (incoming O u).card + (outIdx O u).card = n := incoming_count O u
  split
  next h =>
    have hit : a ∈ incoming O u := mem_filter.mpr ⟨mem_univ _,h⟩
    have z := card_pos.mpr (show (incoming O u).Nonempty from ⟨a,hit⟩)
    rw [card_erase_of_mem hit] at le
    omega
  have h := le.trans (card_le_card (erase_subset _ _))
  omega

theorem move_balance {n d : ℕ} (O : AUSO n) (a : Cube n) {S : Finset (Cube n)}
    {p : Cube n → ℝ} {v : Cube n} {good next : ℝ}
    (hv : v ∈ S) (ne : v ≠ a) (h0 : 0 ≤ p v)
    (bal : Balanced O a d S p good)
    (mono : good ≤ next)
    (per : p v / ((nextSet O v).card:ℝ) ≤ theta n d + next - good) :
    Balanced O a d (S.erase v) (send p v (nextSet O v)) next := by
  intro u hu
  obtain ⟨diff,mem⟩ := mem_erase.mp hu
  obtain ⟨lo,hi⟩ := bal u mem
  have pos : 0 ≤ theta n d := by unfold theta; positivity
  have inc : arrived O a S u ⊆ arrived O a (S.erase v) u := by
    intro w hw
    obtain ⟨h,g⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨h,fun hh => g (mem_of_mem_erase hh)⟩
  rw [send,if_neg diff]
  split
  next hhit =>
    have ins : insert v (arrived O a S u) ⊆ arrived O a (S.erase v) u :=
      insert_subset (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,
        mem_filter.mpr ⟨mem_univ _,hhit⟩⟩,notMem_erase _ _⟩) inc
    have c := card_le_card ins
    rw [card_insert_of_notMem (show v ∉ arrived O a S u from fun h => (mem_sdiff.mp h).2 hv)] at c
    have le : ((arrived O a S u).card:ℝ) + 1 ≤ ((arrived O a (S.erase v) u).card:ℝ) :=
      by exact_mod_cast c
    have nn : 0 ≤ p v / ((nextSet O v).card:ℝ) := by positivity
    constructor
    · exact lo.trans (le_add_of_nonneg_right nn)
    linarith only [hi,per,mul_le_mul_of_nonneg_right le pos]
  exact ⟨lo,hi.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inc)) pos) _) mono)⟩

/- A current sibling is exposed only when its own missing-axis witness
has already left. One removed nonsibling can expose at most one sibling.
At the next step, processing that exceptional sibling restores protection. -/
def Exposed {n : ℕ} (O : AUSO n) (a : Cube n) (S : Finset (Cube n)) (w : Cube n) : Prop :=
  w ∈ S ∧ w ∈ nextSet O a ∧ ∃ j u, flipAt a j = w ∧ u ∈ available O a ∧
    outIdx O u = univ.erase j ∧ (outIdx O u).card = n-1 ∧ u ∉ nextSet O a ∧ u ∉ S

def Watch {n : ℕ} (O : AUSO n) (a : Cube n) (S : Finset (Cube n)) (t : ℕ)
    (good : Bool) : Prop :=
  (good = true → ∀ w, ¬Exposed O a S w) ∧
  (t = 3 → ∀ x y, Exposed O a S x → Exposed O a S y → x = y)

theorem watch_start {n : ℕ} (O : AUSO n) (a : Cube n) {S : Finset (Cube n)}
    (keep : Protected O a S) (t : ℕ) : Watch O a S t true := by
  have none (w : Cube n) : ¬Exposed O a S w := by
    rintro ⟨_,_,_,u,_,hu,_,sz,ne,out⟩
    exact out (keep u hu sz ne)
  exact ⟨fun _ => none, fun _ x _ h => (none x h).elim⟩

theorem prior {n : ℕ} (O : AUSO n) (a v : Cube n) (S : Finset (Cube n))
    (w : Cube n) (h : Exposed O a (S.erase v) w) :
    Exposed O a S w ∨ (v ∉ nextSet O a ∧ (outIdx O v).card = n-1 ∧
      ∃ j, flipAt a j = w ∧ outIdx O v = univ.erase j) := by
  obtain ⟨hw,hit,j,u,hj,hu,eq,sz,ne,out⟩ := h
  by_cases same : u = v
  · subst u
    exact Or.inr ⟨ne,sz,j,hj,eq⟩
  exact Or.inl ⟨mem_of_mem_erase hw,hit,j,u,hj,hu,eq,sz,ne,
    fun m => out (mem_erase.mpr ⟨same,m⟩)⟩

theorem protected_degree {n : ℕ} (O : AUSO n) {a w : Cube n} {S : Finset (Cube n)}
    (hw : w ∈ nextSet O a) (keep : ¬Exposed O a S w) (mem : w ∈ S)
    (early : ∀ u ∈ S, (topoRank O w).val ≤ (topoRank O u).val) :
    (outIdx O w).card = n-1 := by
  obtain ⟨j,u,hj,hu,eu,cu,le⟩ := shadow O hw
  have h : u = w := by
    by_cases hit : u ∈ nextSet O a
    · obtain ⟨i,hi,ei⟩ := mem_image.mp hit
      have ni : i ∉ outIdx O u := by
        rw [← ei,mem_outIdx_iff,O.consistent,(mem_outIdx_iff O a i).mp hi]
        decide
      have ij : i = j := by
        by_contra ne
        exact ni (by rw [eu]; exact mem_erase.mpr ⟨ne,mem_univ _⟩)
      rw [← ei,ij,hj]
    have now : u ∈ S := by
      by_contra gone
      exact keep ⟨mem,hw,j,u,hj,hu,eu,cu,hit,gone⟩
    exact idx_inj O (le_antisymm le (Nat.succ_le_succ (early u now)))
  exact h ▸ cu

def update (t : ℕ) (good sibling : Bool) (n f : ℕ) : Bool :=
  if sibling then good || decide (t = 2 ∧ f ≠ n-1) else if f = n-1 then false else good

theorem advance {n d t : ℕ} (O : AUSO n) (a v : Cube n) (S : Finset (Cube n))
    (good : Bool) (prot : Watch O a S (t+1) good) (hv : v ∈ S)
    (early : ∀ u ∈ S, (topoRank O v).val ≤ (topoRank O u).val)
    (small : t+1 ≤ steps n d) (init : t+1 = steps n d → good = true) :
    Watch O a (S.erase v) t (update t good (decide (v ∈ nextSet O a)) n (outIdx O v).card) := by
  constructor
  · intro eq w bad
    rcases prior O a v S w bad with before | ⟨miss,high,_⟩
    · by_cases g : good = true
      · exact prot.1 g w before
      have lit : v ∈ nextSet O a := by
        by_contra miss
        simp [update,miss,g] at eq
      simp [update,lit,g] at eq
      have exposed : Exposed O a S v := by
        by_contra clean
        exact eq.2 (protected_degree O lit clean hv early)
      exact (mem_erase.mp bad.1).1 (prot.2 (by omega) w v before exposed)
    simp [update,miss,high] at eq
  intro h x y hx hy
  have ini := init (by unfold steps at small ⊢; split_ifs at * <;> omega)
  obtain ⟨_,_,i,ix,ei⟩ := (prior O a v S x hx).resolve_left (prot.1 ini x)
  obtain ⟨_,_,j,jy,ej⟩ := (prior O a v S y hy).resolve_left (prot.1 ini y)
  have ij : i = j := by
    by_contra ne
    have hi : i ∈ outIdx O v := by rw [ej]; exact mem_erase.mpr ⟨ne,mem_univ _⟩
    exact notMem_erase _ _ (ei ▸ hi)
  rw [← ix,ij,jy]

/-- Up to the first two transfers keep a lower bound on the size
of every family. A small family at the outset must be the original
sibling family. It cannot lose a member at a nonsibling step. -/
def least (n d t : ℕ) (good : Bool) :=
  if t = steps n d then d-2 else
    if t+1 = steps n d then (if good = true ∨ n = d then d-3 else d-2) else 0

def FamilySize {n : ℕ} (O : AUSO n) (a : Cube n) (d t : ℕ) (good : Bool)
    (R : Finset (Cube n)) : Prop :=
  R.card < n ∧ least n d t good ≤ R.card-1 ∧
    (t = steps n d → d < n → R.card < d → R ⊆ nextSet O a)

def Key (n d t : ℕ) (good : Bool) (k : ℕ) : Prop :=
  k ≤ n-2 ∧ (k = 0 ∨ least n d t good ≤ k)

open scoped Classical

theorem key_after {n d t : ℕ} (O : AUSO n) (a : Cube n) (v : Cube n)
    (core : Critical n d) (ht : t+1 ≤ steps n d) (good : Bool)
    (init : t+1 = steps n d → good = true)
    (hn : n ≤ (outIdx O v).card+2) (hf : (outIdx O v).card < n) :
    let after := update t good (decide (v ∈ nextSet O a)) n (outIdx O v).card
    FamilySize O a d t after (nextSet O v) ∧
    ∀ R, FamilySize O a d (t+1) good R → FamilySize O a d t after (R.erase v) := by
  intro after
  have dn : d ≤ n := by unfold Critical at core; omega
  constructor
  · refine ⟨by rw [count_next]; exact hf,?_,fun e => by omega⟩
    rw [count_next]
    unfold least
    split_ifs <;> omega
  intro R h
  obtain ⟨up,lo,start⟩ := h
  have le := card_le_card (erase_subset v R)
  refine ⟨by omega,?_,fun e => by omega⟩
  by_cases he : t+1 = steps n d
  swap
  · rw [least,if_neg (by omega),if_neg he]
    omega
  rw [least,if_pos he] at lo
  rw [least,if_neg (by omega),if_pos he]
  by_cases hit : v ∈ R
  · rw [card_erase_of_mem hit]
    have big : 4 ≤ d := by unfold Critical at core; omega
    by_cases small : R.card < d
    · by_cases eqn : d = n
      · rw [if_pos (Or.inr eqn.symm)]
        omega
      have now := start he (by omega) small hit
      have eq : after = true := by simp [after,update,now,init he]
      rw [if_pos (Or.inl eq)]
      omega
    split <;> omega
  rw [erase_eq_of_notMem hit]
  split <;> omega

theorem debitKey {n : ℕ} (O : AUSO n)
    (s v : Cube n) (p : Cube n → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hpv : 0 ≤ p v)
    (R : Finset (Cube n)) (hr : R ⊆ nextSet O s)
    (ht : ∀ w ∈ R, (topoRank O v).val ≤ (topoRank O w).val)
    (hu : (nextSet O v).card ≤ 8) (g : ℝ) (hg : 0 ≤ g)
    (hmax : v ∈ R → (R.erase v).card ≤ (nextSet O v).card →
      adjustment (nextSet O v).card (p v) (R.erase v).card ≤ g) :
    bonus R.card q ≤ bonus (R.erase v).card q +
      credit (nextSet O v).card (p v) *
        (∑ w ∈ qualified O v (nextSet O v), if w ∈ R then q else 0) +
      g * (if v ∈ R then q else 0) := by
  have hcoef := credit_nonneg (nextSet O v).card hpv
  by_cases e : v ∈ R ∧ 2 ≤ R.card
  · obtain ⟨he,hr3⟩ := e
    have size := spread_rank O hr he ht
    have cn := card_erase_of_mem he
    have d2 : 1 ≤ (outIdx O v).card := by omega
    have hW (w : Cube n) (hw : w ∈ R.erase v) :
        w ≠ v ∧ w ∉ nextSet O v ∧
        (∑ u ∈ nextSet O v, K O u w) - (nextSet O v).card * K O v w ≤
          excess (nextSet O v).card - 1000 * saving (nextSet O v).card * (nextSet O v).card := by
      obtain ⟨hne,hwr⟩ := mem_erase.mp hw
      refine ⟨hne,?_,?_⟩
      · intro hy
        have a := edgeK O v (outIdx O v) w hy
        have b := sameK O s (outIdx O s) (hr he) (hr hwr)
        linarith only [a,b]
      rw [count_next] at hu ⊢
      exact sharper O (hr he) (hr hwr) hne d2 hu
    have sub : R.erase v ⊆ qualified O v (nextSet O v) :=
      fun w hw => mem_filter.mpr ⟨mem_univ _,hW w hw⟩
    have masses : (R.erase v).card*q ≤
        ∑ w ∈ qualified O v (nextSet O v), if w ∈ R then q else 0 := by
      have z := sum_le_sum_of_subset_of_nonneg sub
        (f := fun w => if w ∈ R then q else 0) (fun _ _ _ => by split <;> positivity)
      have eq (w : Cube n) (hw : w ∈ R.erase v) : (if w ∈ R then q else 0) = q :=
        if_pos (mem_of_mem_erase hw)
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at z
      exact z
    have upper := hmax he (by rw [count_next]; exact size)
    unfold adjustment at upper
    have eq := rise (R.erase v).card
    rw [show (R.erase v).card+1 = R.card by omega] at eq
    rw [if_pos he]
    unfold bonus
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right upper hq,
      mul_le_mul_of_nonneg_left masses hcoef]
  have he : bonus R.card q = bonus (R.erase v).card q := by
    by_cases h : v ∈ R
    · have hh : ¬2 ≤ R.card := fun a => e ⟨h,a⟩
      have := card_erase_of_mem h
      rw [no_bonus _ (by omega) q,no_bonus _ (by omega) q]
    rw [erase_eq_of_notMem h]
  rw [he]
  exact (le_add_of_nonneg_right (mul_nonneg hcoef (sum_nonneg fun _ _ =>
    by split <;> positivity))).trans
      (le_add_of_nonneg_right (mul_nonneg hg (by split <;> positivity)))

end EarlyFlow
end

noncomputable section
namespace EarlyFlow
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk FamilyWalk

def purse (n d t : ℕ) (good : Bool) : ℝ :=
  if t = 0 then 0 else
    (if good then
      (if n = 5 then (if t = 2 then 540 else 240)
       else if d = 4 then (if t = 2 then 455 else 120)
       else if d = 5 then (if t = 4 then 739 else if t = 3 then 435 else if t = 2 then 222.5 else 101.8)
       else if t = 2 then 260 else 89)
    else
      (if n = 5 then 90 else if d = 4 then 120 else
       if d = 5 then (if t = 3 then 335.6 else if t = 2 then 84.2 else 33.3) else 19)) / 10000

def fee (n d t : ℕ) (good next : Bool) := purse n d (t+1) good - purse n d t next

def tight (n d t : ℕ) (good : Bool) : ℝ :=
  if steps n d ≤ t+1 then 0 else if t = 0 then 1
  else if t = 2 then 2/100 else if good then 24/1000 else 45/1000

def firstMass (d : ℕ) (sib : Bool) : ℝ := if sib then 1/(d:ℝ) else 0

def ceilingMass (n d f : ℕ) (slack : ℝ) (sib : Bool) : ℝ :=
  firstMass d sib + ((n - f - (if sib then 1 else 0):ℕ):ℝ) * theta n d + slack

theorem window {n d : ℕ} (O : AUSO n) (a : Cube n) {S : Finset (Cube n)}
    {p : Cube n → ℝ} {v : Cube n} {good : ℝ} (hv : v ∈ S)
    (bal : Balanced O a d S p good) :
    firstMass d (decide (v ∈ nextSet O a)) ≤ p v ∧
    p v ≤ ceilingMass n d (outIdx O v).card good (decide (v ∈ nextSet O a)) := by
  obtain ⟨lo,hi⟩ := bal v hv
  have h := count_arrived O a S v
  simp only [ceilingMass,firstMass,decide_eq_true_eq]
  unfold BaseMass at lo hi
  refine ⟨lo,hi.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right ?_ ?_) _) le_rfl)⟩
  · exact Nat.cast_le.mpr (by omega)
  unfold theta
  positivity

def upper (n d f t : ℕ) (good sib : Bool) : ℝ :=
  if t+1 = steps n d ∧ sib = false then firstMass d sib + theta n d
  else ceilingMass n d f (tight n d (t+1) good) sib

def Active (n d f t : ℕ) (good sib : Bool) : Prop :=
  Critical n d ∧ t < steps n d ∧ (t+1 = steps n d → good = true) ∧
    n ≤ f+2 ∧ f < n ∧ (good = true → sib = true → f = n-1)

set_option maxHeartbeats 15000000 in
theorem propagation (n d f t : ℕ) (good sib : Bool) (act : Active n d f t good sib) :
    tight n d (t+1) good ≤ tight n d t (update t good sib n f) ∧
    upper n d f t good sib / (f:ℝ) ≤ theta n d + tight n d t (update t good sib n f) - tight n d (t+1) good ∧
    upper n d f t good sib ≤ 47/100 := by
  rcases act with ⟨core,ht,init,low,up,co⟩
  have fl : n-2 ≤ f := Nat.sub_le_iff_le_add.mpr low
  rcases core with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    norm_num [steps] at ht fl <;> interval_cases f <;> interval_cases t <;>
    cases good <;> cases sib <;> (try norm_num [steps] at init) <;> (try norm_num at co) <;>
    norm_num [upper,ceilingMass,firstMass,theta,tight,steps,update]

set_option maxHeartbeats 8000000 in
theorem spare (n d e f : ℕ) (core : Critical n d) (hf : 1 ≤ f) (hu : f < n) :
    rebate n d + purse n d (steps n d) true ≤ costR f + opening d e := by
  rcases core with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> interval_cases f <;>
    unfold opening <;> split_ifs <;>
    norm_num [costR,rebate,rebateA,rebateB,rebateC,steps,purse]

end EarlyFlow
end

noncomputable section
namespace EarlyFlow
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk FamilyWalk

def light (A D x z : ℝ) : Prop :=
  x ≤ 6951/50000 ∧ 1307/2500 < D ∧ ((2*D*x ≤ A ∧
  A*x - D*x^2 + 1307/2500*hinge (1421/25000) x ≤ z) ∨
    (A - 1857247/31250000)^2 ≤ 4*(D - 1307/2500)*(z - 2639147987/1562500000000))

def heavy (A D x z : ℝ) : Prop :=
  1307/1250 < D ∧ ((A - 12799451/62500000 ≤ 2*(D-1307/1250)*x ∧
  A*x - D*x^2 + 1307/2500*(x-1421/25000)^2 + 1307/2500*(x-6951/50000)^2 ≤ z) ∨
    (A - 12799451/62500000)^2 ≤ 4*(D - 1307/1250)*(z - 14741225611/1250000000000))

theorem cone (a d c x : ℝ) (hd : 0 < d) (h : a^2 ≤ 4*d*c) :
    a*x - d*x^2 ≤ c := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*d by positivity)
  linarith only [h,sq_nonneg (a-2*d*x)]

theorem light_bound (A D x z q : ℝ) (h : light A D x z) (le : q ≤ x) :
    A*q - D*q^2 + 1307/2500*hinge (1421/25000) q +
      1307/2500*hinge (6951/50000) q + 13057/5000*hinge (47/100) q ≤ z := by
  rcases h with ⟨u,nd,choice⟩
  have a : hinge (6951/50000) q = 0 := by
    rw [hinge,max_eq_right (sub_nonpos.mpr (le.trans u))]
    norm_num
  have b : hinge (47/100) q = 0 := by
    rw [hinge,max_eq_right (sub_nonpos.mpr (show q ≤ 47/100 by linarith only [le,u]))]
    norm_num
  have c : hinge (1421/25000) q ≤ hinge (1421/25000) x :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub le le_rfl) le_rfl) 2
  rw [a,b]
  rcases choice with ⟨s,top⟩|alt
  · have pos : 0 ≤ D := by linarith only [nd]
    linarith only [top,c,mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr le),
      mul_nonneg pos (sq_nonneg (q-x))]
  linarith only [cone _ _ _ q (sub_pos.mpr nd) alt,hinge_bound (1421/25000) q]

theorem heavy_bound (A D x z q : ℝ) (h : heavy A D x z) (lo : x ≤ q) (hi : q ≤ 47/100) :
    A*q - D*q^2 + 1307/2500*hinge (1421/25000) q +
      1307/2500*hinge (6951/50000) q + 13057/5000*hinge (47/100) q ≤ z := by
  rcases h with ⟨u,choice⟩
  have b : hinge (47/100) q = 0 := by
    rw [hinge,max_eq_right (sub_nonpos.mpr hi)]
    norm_num
  rw [b]
  rcases choice with ⟨s,top⟩|alt
  · linarith only [top,hinge_bound (1421/25000) q,hinge_bound (6951/50000) q,
    mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr lo),
      mul_nonneg (sub_nonneg.mpr u.le) (sq_nonneg (q-x))]
  linarith only [cone _ _ _ q (sub_pos.mpr u) alt,hinge_bound (1421/25000) q,
    hinge_bound (6951/50000) q]

def lin (f k : ℕ) := 1+extra f+offset f - rate f/f + increment k
def quad (f k : ℕ) := 3657/1000+extra f-curve f/f+saving f*k

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 4096 in
theorem charge (n d f t k : ℕ) (good sib : Bool) (act : Active n d f t good sib) (hk : k ≤ f) (key : Key n d (t+1) good k) :
    if sib then heavy (lin f k) (quad f k) (firstMass d sib)
      (costR f - fee n d t good (update t good sib n f))
    else light (lin f k) (quad f k) (upper n d f t good sib)
      (costR f - fee n d t good (update t good sib n f)) := by
  rcases act with ⟨core,ht,init,low,up,co⟩
  have fl : n-2 ≤ f := Nat.sub_le_iff_le_add.mpr low
  rcases core with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    norm_num [steps] at ht fl <;> interval_cases f <;> interval_cases t <;>
    cases good <;> cases sib <;> (try norm_num [steps] at init) <;> (try norm_num at co) <;>
    interval_cases k <;> (try norm_num [Key,least,steps] at key) <;>
    norm_num [heavy,light,lin,quad,upper,ceilingMass,firstMass,theta,fee,steps,purse,tight,update,
      curve,offset,left,right,costR,extra,excess,rate,increment,saving,hinge,max_def]

set_option maxHeartbeats 1600000 in
theorem capBoost (n d f t k : ℕ) (good sib : Bool) (act : Active n d f t good sib)
    (hk : k ≤ f) (key : Key n d (t+1) good k) (q y : ℝ) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hw : firstMass d sib ≤ q ∧ q ≤ upper n d f t good sib) :
    q - F q + q * (MetricWalk.slope f/f*y + curve f/f*q + offset f) +
      q * (extra f * (1-q-y) - 13057/10000*y) + adjustment f q k*q +
      fee n d t good (update t good sib n f) ≤ costR f + bonus f (q/f) := by
  have card : 3 ≤ f ∧ f ≤ 7 := by
    rcases act with ⟨core,_,_,a,b,_⟩
    unfold Critical at core
    omega
  have h : MetricWalk.slope f/f ≤ 13057/10000+extra f := by
    obtain ⟨lo,hi⟩ := card
    interval_cases f <;> norm_num [MetricWalk.slope,left,right,extra,excess]
  have e : lin f k*q - quad f k*q^2 + 1307/2500*hinge (1421/25000) q +
      1307/2500*hinge (6951/50000) q + 13057/5000*hinge (47/100) q ≤
      costR f - fee n d t good (update t good sib n f) := by
    have test := charge n d f t k good sib act hk key
    split at test
    · exact heavy_bound _ _ _ _ _ test hw.1 (hw.2.trans (propagation _ _ _ _ _ _ act).2.2)
    exact light_bound _ _ _ _ _ test hw.2
  unfold lin quad at e
  unfold F bonus adjustment
  rw [credit,if_neg (show f ≠ 1 by omega)]
  rw [show rate f * (q/(f:ℝ)) = rate f/(f:ℝ)*q by ring]
  linarith only [e,mul_le_mul_of_nonneg_right h (mul_nonneg hq hy)]

set_option maxHeartbeats 1100000 in
theorem localBoost {n d t : ℕ} {good sib : Bool} (O : AUSO n) (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (hd : 1 ≤ T.card) (hn : T.card ≤ 8)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hsmall : n ≤ 8) (A : Finset (Fin n)) (hA : A = outIdx O v) (hT : T = A.image (flipAt v))
    (W : Finset (Cube n)) (hW : ∀ w ∈ W, w ≠ v ∧ w ∉ T ∧
      (∑ u ∈ T, K O u w) - T.card * K O v w ≤ excess T.card - 1000 * saving T.card * T.card)
    (k : ℕ) (hk : k ≤ T.card) (act : Active n d T.card t good sib)
    (key : Key n d (t+1) good k)
    (hw : firstMass d sib ≤ p v ∧ p v ≤ upper n d T.card t good sib) :
    p v + pot O (send p v T) + credit T.card (p v) * (∑ w ∈ W, p w) +
      adjustment T.card (p v) k*p v + fee n d t good (update t good sib n T.card) ≤ costR T.card + pot O p + bonus T.card (p v/T.card) := by
  have hdp : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  let y := ∑ u ∈ T, p u
  have hy : 0 ≤ y := sum_nonneg fun _ _ => h0 _
  unfold pot
  rw [effect p v T hv (fun _ x => F x),F_zero]
  have g := changeS O p v T hv hd hsmall hp h0 A hA hT W hW
  have h1 : T.card ≠ 1 := by
    rcases act with ⟨core,_,_,a,_,_⟩
    unfold Critical at core
    omega
  have z := spline_sum p T hd hn (p v) (h0 v)
  have c := capBoost n d T.card t k good sib act hk key (p v) y (h0 v) hy hw
  rw [credit,if_neg h1]
  unfold y at c
  linarith only [z,c,g]

end EarlyFlow
end

noncomputable section
namespace EarlyFlow
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk FamilyWalk

set_option maxHeartbeats 4000000 in
theorem earlyR {n d : ℕ} (O : AUSO n) (hn : n ≤ 8)
    (a : Cube n) (core : Critical n d) (t : ℕ) (small : t ≤ steps n d) (good : Bool)
    (S : Finset (Cube n))
    (p : Cube n → ℝ) (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hs : ∀ u, u ∉ S → u ≠ globalSink O → p u = 0)
    (hnos : globalSink O ∉ S)
    (hclosed : ∀ v ∈ S, ∀ w, (topoRank O v).val < (topoRank O w).val →
      w ≠ globalSink O → w ∈ S)
    (I : Type) [Fintype I] (s : I → Cube n) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (R : I → Finset (Cube n)) (hr : ∀ i, R i ⊆ nextSet O (s i))
    (hpay : ∀ u, (∑ i, if u ∈ R i then q i else 0) ≤ p u)
    (hR : ∀ i, ∀ u ∈ R i, u ≠ globalSink O → u ∈ S)
    (past : ∀ i, s i ≠ globalSink O ∧ s i ∉ S)
    (within : S ⊆ available O a) (live : 2^n + t ≤ S.card + 8)
    (prot : Watch O a S t good) (bal : Balanced O a d S p (tight n d t good))
    (init : t = steps n d → good = true)
    (fresh : t = steps n d → ∀ u ∈ S, u ∉ nextSet O a → p u ≤ theta n d)
    (family : ∀ i, FamilySize O a d t good (R i)) :
    (∑ u, p u * expSteps O u) + F 1 + (∑ i, bonus (R i).card (q i)) +
      reserveFor S.card + purse n d t good ≤
      (∑ u ∈ S, costR (outIdx O u).card) + pot O p := by
  classical
  induction t generalizing good S p I with
  | zero =>
    rw [show purse n d 0 good = 0 by simp [purse],add_zero]
    exact sweepR O hn S p hp h0 hs hnos hclosed I s q hq R hr hpay hR past
  | succ t ih =>
    have big : 5 ≤ n := by unfold Critical at core; omega
    have large : 5 ≤ S.card := by
      have h : 2^5 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) big
      omega
    have hS := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨v,hv,hmin⟩ := exists_min_image S (fun u => (topoRank O u).val) hS
    have hd : (outIdx O v).card ≠ 0 := fun h => hnos
      (((card_outIdx_eq_zero_iff O v).mp h) ▸ hv)
    let T := nextSet O v
    have hl : 1 ≤ T.card := by unfold T; rw [count_next]; omega
    have hm : T.card ≤ 8 := by
      unfold T
      rw [count_next]
      exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn
    have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
    have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
    have hp' := linear p v T hvt (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd'.ne',sub_add_cancel] at hp'
    have h0' (u : Cube n) : 0 ≤ send p v T u := by
      unfold send
      split
      · exact le_rfl
      split
      · exact add_nonneg (h0 _) (div_nonneg (h0 _) hd'.le)
      exact h0 _
    have hs' (u : Cube n) (hu : u ∉ S.erase v) (hg : u ≠ globalSink O) :
        send p v T u = 0 := by
      by_cases he : u = v
      · simp [send,he]
      have h : u ∉ S := fun h => hu (mem_erase.mpr ⟨he,h⟩)
      have ht : u ∉ T := fun hx => h (hclosed v hv u (ahead hx).1 hg)
      simp [send,he,ht,hs u h hg]
    have hc (u : Cube n) (hu : u ∈ S.erase v) (w : Cube n)
        (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) :
        w ∈ S.erase v := by
      have hh := (mem_erase.mp hu).2
      refine mem_erase.mpr ⟨?_,hclosed u hh w hw hg⟩
      intro he
      subst w
      exact (not_lt_of_ge (hmin u hh)) hw
    have ht (i : I) (w : Cube n) (hw : w ∈ R i) :
        (topoRank O v).val ≤ (topoRank O w).val := by
      by_cases hg : w = globalSink O
      · rw [hg,topoRank_globalSink]
        have := (topoRank O v).isLt
        omega
      exact hmin w (hR i w hw hg)
    let W := qualified O v T
    let keys := (range (T.card+1)).filter fun j => Key n d (t+1) good j
    have zero : 0 ∈ keys := mem_filter.mpr ⟨mem_range.mpr (by omega),
      Nat.zero_le _,Or.inl rfl⟩
    obtain ⟨k,hk,hmax⟩ := exists_max_image keys (adjustment T.card (p v)) ⟨0,zero⟩
    let g := adjustment T.card (p v) k
    have hg : 0 ≤ g := by
      have z0 : adjustment T.card (p v) 0 ≤ g := hmax 0 zero
      simpa [adjustment,increment] using z0
    have hgmax (i : I) (he : v ∈ R i) (hj : ((R i).erase v).card ≤ T.card) :
        adjustment T.card (p v) ((R i).erase v).card ≤ g := by
      obtain ⟨up,lo,_⟩ := family i
      apply hmax
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega),?_⟩
      rw [card_erase_of_mem he]
      exact ⟨by omega,Or.inr lo⟩
    have all := sum_le_sum (s := univ) fun i _ =>
      debitKey O (s i) v p (q i) (hq i) (h0 v) (R i) (hr i) (ht i) hm g hg (hgmax i)
    have swap : (∑ i, ∑ w ∈ W, if w ∈ R i then q i else 0) =
        ∑ w ∈ W, ∑ i, if w ∈ R i then q i else 0 := sum_comm
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,swap] at all
    have bound := mul_le_mul_of_nonneg_left (hpay v) hg
    have bound' := mul_le_mul_of_nonneg_left (sum_le_sum (s := W) fun w _ => hpay w)
      (credit_nonneg T.card (h0 v))
    let sib := decide (v ∈ nextSet O a)
    let after := update t good sib n T.card
    have act : Active n d T.card t good sib := by
      unfold T
      rw [count_next]
      refine ⟨core,small,init,near_top O hv hnos hmin (by omega),low O (within hv),?_⟩
      intro hg hit
      exact protected_degree O (of_decide_eq_true hit) (prot.1 hg v) hv hmin
    have win : firstMass d sib ≤ p v ∧ p v ≤ upper n d T.card t good sib := by
      unfold T
      rw [count_next]
      have z := window O a hv bal
      refine ⟨z.1,?_⟩
      rw [upper]
      split
      next h =>
        have miss : v ∉ nextSet O a := of_decide_eq_false h.2
        rw [firstMass,h.2,if_neg (by decide),zero_add]
        exact fresh h.1 v hv miss
      exact z.2
    have z := localBoost O p v T hvt hl hm hp h0 hn (outIdx O v) rfl rfl W
      (fun w hw => (mem_filter.mp hw).2) k (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)) act (mem_filter.mp hk).2 win
    have prop := propagation n d T.card t good sib act
    have va : v ≠ a := by
      intro he
      exact (mem_filter.mp (within hv)).2 (by rw [he])
    have bal' : Balanced O a d (S.erase v) (send p v T) (tight n d t after) :=
      move_balance O a hv va (h0 v) bal prop.1
        ((div_le_div_of_nonneg_right win.2 hd'.le).trans prop.2.1)
    have prot' : Watch O a (S.erase v) t after := by
      unfold after T
      rw [count_next]
      exact advance O a v S good prot hv hmin small init
    let s' : Option I → Cube n := fun i => i.elim v s
    let q' : Option I → ℝ := fun i => i.elim (p v/T.card) q
    let R' : Option I → Finset (Cube n) := fun i => i.elim T (fun j => (R j).erase v)
    have hq' : ∀ i, 0 ≤ q' i := by
      rintro (_ | i)
      · exact div_nonneg (h0 _) hd'.le
      exact hq i
    have hr' : ∀ i, R' i ⊆ nextSet O (s' i) := by
      rintro (_ | i)
      · exact fun _ h => h
      exact fun _ h => hr i (mem_of_mem_erase h)
    have hpay' (w : Cube n) : (∑ i, if w ∈ R' i then q' i else 0) ≤ send p v T w := by
      rw [Fintype.sum_option]
      by_cases he : w = v
      · subst w
        simp [R',hvt,send]
      simp only [R',q',Option.elim_none,Option.elim_some,mem_erase,he,ne_eq,
        not_false_eq_true,true_and,send,if_false]
      by_cases hw : w ∈ T
      · have e : (if w ∈ T then p v/T.card else 0) = p v/T.card := if_pos hw
        rw [if_pos hw,add_comm]
        exact add_le_add (hpay w) e.le
      simpa [hw] using hpay w
    have hR' : ∀ i, ∀ w ∈ R' i, w ≠ globalSink O → w ∈ S.erase v := by
      rintro (_ | i) w hw hg
      · exact mem_erase.mpr ⟨fun e => hvt (e ▸ (show w ∈ T from hw)),
          hclosed v hv w (ahead (show w ∈ T from hw)).1 hg⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hw).1,hR i w (mem_of_mem_erase hw) hg⟩
    have past' : ∀ i, s' i ≠ globalSink O ∧ s' i ∉ S.erase v := by
      rintro (_|i)
      · exact ⟨fun e => hnos (e ▸ hv),notMem_erase _ _⟩
      exact ⟨(past i).1,fun e => (past i).2 (mem_of_mem_erase e)⟩
    have fam' : ∀ i, FamilySize O a d t after (R' i) := by
      have bounds := act.2.2.2
      have near : n ≤ (outIdx O v).card+2 := by rw [← count_next]; exact bounds.1
      have lim : (outIdx O v).card < n := by rw [← count_next]; exact bounds.2.1
      have key := key_after O a v core small good init near lim
      unfold after T
      rw [count_next]
      rintro (_|i)
      · exact key.1
      exact key.2 _ (family i)
    have step := ih (by omega) after (S.erase v) (send p v T) hp' h0' hs'
      (fun he => hnos (mem_of_mem_erase he)) hc (Option I) s' q' hq' R' hr' hpay' hR' past'
      ((erase_subset _ _).trans within) (by rw [card_erase_of_mem hv]; omega) prot' bal' (fun h => by omega) (fun h => by omega) fam'
    rw [Fintype.sum_option] at step
    simp only [R',q',Option.elim_none,Option.elim_some] at step
    have drop : (∑ u, send p v T u * expSteps O u) =
        (∑ u, p u * expSteps O u) - p v := by
      rw [linear p v T hvt (expSteps O),next_exp O v hd]
      change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
      ring
    rw [drop] at step
    have bills := sum_erase_add _ (fun u => costR (outIdx O u).card) hv
    have idT : T.card = (outIdx O v).card := count_next O v
    rw [← idT] at bills
    have addC : reserveFor (S.erase v).card = reserveFor S.card := by
      rw [card_erase_of_mem hv]
      unfold reserveFor
      rw [if_pos (by omega),if_pos (by omega)]
    unfold after at step
    unfold fee at z
    linarith only [step,bills,z,all,bound,bound',addC]

end EarlyFlow
end

noncomputable section
namespace EarlyFlow
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk FamilyWalk

set_option maxHeartbeats 3200000 in
theorem firstTwo {n : ℕ} (O : AUSO n) (hn : n ≤ 8) (s : Cube n)
    (R : Finset (Cube n)) (hR : R = nextSet O s) (p : Cube n → ℝ)
    (hdef : ∀ w, p w = if w ∈ R then 1/(R.card:ℝ) else 0)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u) (core : Critical n R.card) :
    (∑ u, p u * expSteps O u) + F 1 + bonus R.card (1/(R.card:ℝ)) + rebate n R.card + finalCredit R.card + purse n R.card (steps n R.card) true ≤
      (∑ u ∈ available O s, costR (outIdx O u).card) + pot O p := by
  classical
  have big : 5 ≤ n ∧ 4 ≤ R.card := by unfold Critical at core; omega
  have sz : 2 ≤ R.card := by omega
  let A := (univ.filter (fun u => (topoRank O s).val < (topoRank O u).val)).erase (globalSink O)
  obtain ⟨v,hv,hmin⟩ := exists_min_image R (fun w => (topoRank O w).val)
    (card_pos.mp (by omega))
  have sub : R ⊆ nextSet O s := hR.subset
  have ne := spread_rank O sub hv hmin
  rw [card_erase_of_mem hv] at ne
  have hd : (outIdx O v).card ≠ 0 := by omega
  let S := A.filter fun w => (topoRank O v).val ≤ (topoRank O w).val
  have keep (w : Cube n) (hw : w ∈ R) (hg : w ≠ globalSink O) : w ∈ S :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,(ahead (sub hw)).1⟩⟩,hmin w hw⟩
  have hvS := keep v hv (fun e => hd ((card_outIdx_eq_zero_iff O v).mpr e))
  have hnos : globalSink O ∉ S := fun h => notMem_erase _ _ (mem_filter.mp h).1
  have hs (u : Cube n) (hu : u ∉ S) (hg : u ≠ globalSink O) : p u = 0 :=
    (hdef u).trans (if_neg (fun h => hu (keep u h hg)))
  have hclosed (u : Cube n) (hu : u ∈ S) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) : w ∈ S := by
    obtain ⟨ha,le⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,
      lt_trans (mem_filter.mp (mem_erase.mp ha).2).2 hw⟩⟩,le.trans hw.le⟩
  let T := nextSet O v
  have ht : R.card-1 ≤ T.card := by unfold T; rw [count_next]; exact ne
  have z := first_transfer O hn s v R T hR rfl p hdef hp h0 hv sz ht
  have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
  have hp' := linear p v T hvt (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd'.ne',sub_add_cancel] at hp'
  have h0' (u : Cube n) : 0 ≤ send p v T u := by
    unfold send
    split
    · exact le_rfl
    split
    · exact add_nonneg (h0 _) (div_nonneg (h0 _) hd'.le)
    exact h0 _
  have hs' (u : Cube n) (hu : u ∉ S.erase v) (hg : u ≠ globalSink O) :
      send p v T u = 0 := by
    by_cases he : u = v
    · simp [send,he]
    have h : u ∉ S := fun h => hu (mem_erase.mpr ⟨he,h⟩)
    have ht : u ∉ T := fun hx => h (hclosed v hvS u (ahead hx).1 hg)
    simp [send,he,ht,hs u h hg]
  have hc (u : Cube n) (hu : u ∈ S.erase v) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) :
      w ∈ S.erase v := by
    have hh := (mem_erase.mp hu).2
    refine mem_erase.mpr ⟨?_,hclosed u hh w hw hg⟩
    intro he
    subst w
    exact (not_lt_of_ge ((mem_filter.mp hh).2)) hw
  let src : Bool → Cube n := fun b => if b then v else s
  let q : Bool → ℝ := fun b => if b then p v/T.card else p v
  let members : Bool → Finset (Cube n) := fun b => if b then T else R.erase v
  have hq : ∀ b, 0 ≤ q b := by
    intro b
    unfold q
    split
    · exact div_nonneg (h0 _) hd'.le
    exact h0 _
  have hr : ∀ b, members b ⊆ nextSet O (src b) := by
    rintro (_|_)
    · exact (erase_subset _ _).trans sub
    exact fun _ h => h
  have pv : p v = 1/(R.card:ℝ) := (hdef v).trans (if_pos hv)
  have pay (w : Cube n) : (∑ b, if w ∈ members b then q b else 0) ≤ send p v T w := by
    rw [Fintype.sum_bool]
    by_cases he : w = v
    · subst w
      simp [members,send,hvt]
    have eq : (if w ∈ R.erase v then p v else 0) = p w := by
      rw [pv,hdef w]
      simp [he]
    change (if w ∈ T then p v/T.card else 0) + (if w ∈ R.erase v then p v else 0) ≤ _
    rw [eq,add_comm]
    by_cases hit : w ∈ T <;> simp [send,he,hit]
  have left : ∀ b, ∀ w ∈ members b, w ≠ globalSink O → w ∈ S.erase v := by
    rintro (_|_) w hw hg
    · exact mem_erase.mpr ⟨(mem_erase.mp hw).1,keep _ (mem_of_mem_erase hw) hg⟩
    exact mem_erase.mpr ⟨fun e => hvt (e ▸ (show w ∈ T from hw)),
      hclosed v hvS w (ahead (show w ∈ T from hw)).1 hg⟩
  have past : ∀ b, src b ≠ globalSink O ∧ src b ∉ S.erase v := by
    rintro (_|_)
    · have hns : s ≠ globalSink O := by
        intro e
        have h : R.card = 0 := by rw [hR,count_next,(card_outIdx_eq_zero_iff O s).mpr e]
        omega
      exact ⟨hns,fun e => (lt_irrefl _) (mem_filter.mp
        (mem_erase.mp (mem_filter.mp (mem_of_mem_erase e)).1).2).2⟩
    exact ⟨mt (card_outIdx_eq_zero_iff O v).mpr hd,notMem_erase _ _⟩
  have idT : T.card = (outIdx O v).card := count_next O v
  have within : S ⊆ available O s := fun u hu => remains O s u
    (mem_filter.mp (mem_erase.mp (mem_filter.mp hu).1).2).2
  have joined : ∃ b : ℝ,
      (∑ u, send p v T u * expSteps O u) + F 1 + (∑ i, bonus (members i).card (q i)) +
        reserveFor (S.erase v).card + b ≤
        (∑ u ∈ S.erase v, costR (outIdx O u).card) + pot O (send p v T) ∧
      (∑ u ∈ S, costR (outIdx O u).card) + rebate n R.card + purse n R.card (steps n R.card) true ≤
        (∑ u ∈ available O s, costR (outIdx O u).card) + opening R.card T.card + b := by
    by_cases full : ∀ u ∈ available O s, 1 ≤ (outIdx O u).card → u ∈ S
    · refine ⟨purse n R.card (steps n R.card) true,?_,?_⟩
      · have init : Protected O s S := fun u hu he _ => full u hu (by omega)
        have t : T.card = n-1 := idT.trans
          (first_sibling O (sub hv) init (fun _ hu => (mem_filter.mp hu).2))
        have start : Balanced O s R.card S p 0 := by
          intro u _
          have eq : p u = BaseMass O s R.card u := by
            rw [hdef,BaseMass,hR]
          rw [eq,add_zero]
          exact ⟨le_rfl,le_add_of_nonneg_right (by unfold theta; positivity)⟩
        have rate0 : p v / (T.card:ℝ) ≤ theta n R.card := by
          rw [pv,t]
          unfold theta
          exact le_of_eq (by ring)
        have diff : v ≠ s := by
          intro he
          exact (mem_filter.mp (within hvS)).2 (by rw [he])
        have keep' : Protected O s (S.erase v) := by
          intro u hu deg miss
          exact mem_erase.mpr ⟨fun eq => miss (eq.symm ▸ sub hv),init u hu deg miss⟩
        refine earlyR O hn s core (steps n R.card) le_rfl true (S.erase v) (send p v T)
          hp' h0' hs' (fun he => hnos (mem_of_mem_erase he)) hc Bool src q hq members hr pay
          left past ((erase_subset _ _).trans within) ?_ (watch_start O s keep' _) ?_ (fun _ => rfl) ?_ ?_
        · rw [card_erase_of_mem hvS]
          exact init_room O s S core (by rw [hR,count_next]) full
        · have exact0 : tight n R.card (steps n R.card) true = 0 := by
            rw [tight,if_pos (by omega)]
          rw [exact0]
          exact move_balance O s hvS diff (h0 v) start le_rfl (by simpa using rate0)
        · intro _ u hu miss
          have zero : p u = 0 := (hdef u).trans (if_neg (fun h => miss (sub h)))
          rw [send,if_neg (mem_erase.mp hu).1,zero]
          split
          · exact (zero_add _).le.trans rate0
          exact (div_nonneg (h0 v) hd'.le).trans rate0
        have up : R.card ≤ n := by
          rw [hR,count_next]
          exact (card_le_univ _).trans_eq (Fintype.card_fin n)
        rintro (_|_)
        · change FamilySize O s R.card (steps n R.card) true (R.erase v)
          unfold FamilySize
          rw [card_erase_of_mem hv,least,if_pos rfl]
          exact ⟨by omega,by omega,fun _ _ _ => (erase_subset _ _).trans sub⟩
        change FamilySize O s R.card (steps n R.card) true T
        unfold FamilySize
        rw [least,if_pos rfl]
        exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
      exact add_le_add_left (first_price O hn s v (sub hv) S within
        (fun _ hu => (mem_filter.mp hu).2) R.card T.card (by rw [hR,count_next]) idT ht) _
    push Not at full
    obtain ⟨u,hu,lo,out⟩ := full
    refine ⟨0,?_,?_⟩
    · rw [add_zero]
      exact sweepR O hn (S.erase v) (send p v T) hp' h0' hs'
        (fun he => hnos (mem_of_mem_erase he)) hc Bool src q hq members hr pay left past
    have spareU := spare n R.card T.card _ core lo
      (low O hu)
    have m : (∑ w ∈ insert u S, costR (outIdx O w).card) ≤
        ∑ w ∈ available O s, costR (outIdx O w).card :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hu within) (fun _ _ _ => nonneg_price _)
    rw [sum_insert out] at m
    linarith only [m,spareU]
  obtain ⟨b,step,mono⟩ := joined
  have reserve := room O s v R T (S.erase v) sub hv rfl sz ht (left false) (left true) hmin
    (fun w hw hg => mem_erase.mpr ⟨fun e => (lt_irrefl _ : ¬ (topoRank O v).val < (topoRank O v).val) (e ▸ hw),
      hclosed v hvS w hw hg⟩)
  rw [Fintype.sum_bool] at step
  simp only [members,q,if_true,Bool.false_eq_true,if_false] at step
  have drop : (∑ u, send p v T u * expSteps O u) =
      (∑ u, p u * expSteps O u) - p v := by
    rw [linear p v T hvt (expSteps O),next_exp O v hd]
    change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
    ring
  rw [drop] at step
  have bills := sum_erase_add _ (fun u => costR (outIdx O u).card) hvS
  rw [← idT] at bills
  rw [← pv]
  linarith only [step,bills,z,mono,reserve]

theorem twoBound {n : ℕ} (O : AUSO n) (hn : n ≤ 8)
    (v : Cube n) (hd : (outIdx O v).card ≠ 0)
    (core : Critical n (outIdx O v).card) :
    expSteps O v + F 1 + bonus (outIdx O v).card (1/((outIdx O v).card:ℝ)) +
      rebate n (outIdx O v).card + finalCredit (outIdx O v).card + purse n (outIdx O v).card (steps n (outIdx O v).card) true ≤
      (∑ u ∈ available O v, costR (outIdx O u).card) + 1 +
        (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
  classical
  let T := nextSet O v
  let p := fun u => if u ∈ T then 1/(T.card:ℝ) else 0
  let S := available O v
  have hdp : 0 < (T.card:ℝ) := by
    unfold T
    rw [count_next]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hp : ∑ u, p u = 1 := by
    unfold p
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ 1 hdp.ne'
  have h0 (u : Cube n) : 0 ≤ p u := by unfold p; split <;> positivity
  have hz := firstTwo O hn v T rfl p (fun _ => rfl) hp h0 (by unfold T; rw [count_next]; exact core)
  have hpair : pair O p p = 0 := by
    apply vanish
    intro u w hu hw
    have a : u ∈ T := by by_contra h; exact hu (if_neg h)
    have b : w ∈ T := by by_contra h; exact hw (if_neg h)
    exact sameK O v (outIdx O v) a b
  have hpot : pot O p = (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
    rw [pot,hpair,zero_div,add_zero]
    have he (u : Cube n) : F (p u) = if u ∈ T then F (1/(T.card:ℝ)) else 0 := by
      by_cases ht : u ∈ T <;> simp [p,ht]
    simp_rw [he]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    unfold T
    rw [count_next]
  have he : expSteps O v = 1 + ∑ u, p u * expSteps O u := by
    rw [next_exp O v hd]
    unfold p
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,← mul_sum]
    unfold T
    ring
  rw [hpot,show T.card = (outIdx O v).card from count_next O v] at hz
  change _ ≤ (∑ u ∈ S, costR (outIdx O u).card) + 1 + _
  linarith only [hz,he]


open scoped Classical

set_option maxHeartbeats 22000000 in
theorem tableTwo (m d : ℕ) (hn : 1 ≤ m) (hn' : m ≤ 6) (hd : 1 ≤ d) (hd' : d ≤ m) :
    binSum costR m 0 - binSum costR m d +
      1 + d*F (1/(d:ℝ)) - F 1 - bonus d (1/(d:ℝ)) - rebate m d -
        finalCredit d - (if Critical m d then purse m d (steps m d) true else 0) ≤ (162677/100000:ℝ) ^ m := by
  interval_cases m <;> interval_cases d <;>
    norm_num [rebate,rebateA,rebateB,rebateC,LastFour.reserveFive,finalCredit,closeCredit,Critical,purse,steps,binSum,sum_range_succ,Nat.choose,costR,F,hinge,max_def,bonus,rate,increment]

theorem small {n : ℕ} (O : AUSO n) (hn : n ≤ 6) (v : Cube n) :
    expSteps O v ≤ (162677/100000:ℝ)^n := by
  classical
  by_cases hd : (outIdx O v).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd]
    positivity
  have hl : 1 ≤ degree O v := Nat.pos_of_ne_zero hd
  have hu : degree O v ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have t := tableTwo n (outIdx O v).card (hl.trans hu) hn hl hu
  have p := total_price O v costR
  simp only [degree] at p
  by_cases core : Critical n (outIdx O v).card
  · rw [if_pos core] at t
    have h := twoBound O (by omega) v hd core
    linarith only [p,t,h]
  rw [if_neg core] at t
  have h := first_bound O (by omega) v hd
  linarith only [p,t,h]

end EarlyFlow
end



/-! A family price vector for dimension eight. In this dimension,
charging less for outdegree one and more for outdegree two allows a
sharper estimate by switching to the first family prices for the
terminal block. This also controls a forced first edge in dimension nine. -/

noncomputable section
namespace FacetEight
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk FamilyWalk

def bump : ℕ → ℝ
  | 1 => 3951/12500
  | 2 => 3237/6250
  | 3 => 33267/50000
  | 4 => 78373/100000
  | 5 => 22331/25000
  | 6 => 24673/25000
  | 7 => 10691/10000
  | _ => 0

def account : ℕ → ℝ
  | 0 => 0
  | k+1 => account k + bump k

def reward (k : ℕ) (q : ℝ) : ℝ := account k * q

theorem nextAccount (k : ℕ) : account (k+1) = account k + bump k := by rw [account]

theorem singleReward (k : ℕ) (hk : k ≤ 1) (q : ℝ) : reward k q = 0 := by
  interval_cases k <;> norm_num [reward,account,bump]

def price : ℕ → ℝ
  | 1 => 543781/500000
  | 2 => 226681/500000
  | 3 => 208653/1000000
  | 4 => 128551/1000000
  | 5 => 18823/200000
  | 6 => 74643/1000000
  | 7 => 3941/62500
  | 8 => 2777/50000
  | _ => 0

def deduct (d : ℕ) (q : ℝ) := if d = 1 then (3951:ℝ)/12500 else saving d*q

theorem deduct_nonneg (d : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ deduct d q := by
  unfold deduct
  split
  · norm_num
  exact mul_nonneg (saving_nonneg d) hq

def margin (d : ℕ) (q : ℝ) (k : ℕ) := bump k - deduct d q*k

theorem singleStep (q y w : ℝ) (hy : 0 ≤ y) (hu : y ≤ 1) (hw : w ≤ 1-q-y) :
    q + (F (y+q) - F y) - F q + q*(13057/10000*(1-q-y) - 13057/10000*y) +
      3951/12500*w ≤ price 1 := by
  rw [price]
  linarith only [lastSlope q y hy, floorF y hu, hw, sq_nonneg (q+y-99481/130570)]

/- For fixed d and sender mass q we only need the maximum over
k = 0,...,d. The k = 0 choice always supplies a nonnegative margin. -/
set_option maxHeartbeats 28000000 in
theorem cap (d : ℕ) (hd : 2 ≤ d) (hn : d ≤ 8) (k : ℕ) (hk : k ≤ d)
    (q y : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (hy : 0 ≤ y) :
    q - F q + q * (MetricWalk.slope d/d*y + curve d/d*q + offset d) +
      q * (extra d * (1-q-y) - 13057/10000*y) + margin d q k*q ≤
      price d + reward d (q/d) := by
  let A := 1+extra d+offset d - account d/d + bump k
  let D := 3657/1000+extra d-curve d/d+saving d*k
  have h : MetricWalk.slope d/d ≤ 13057/10000+extra d ∧
      1307/1250 < D ∧ (D ≤ 1307/1250+13057/5000 ∨ (1307/1250+13057/5000 ≤ D ∧ A-12799451/62500000 ≤ 2*(D-1307/1250)*(47/100))) ∧
      ((A - 12799451/62500000)^2 ≤ 4*(D - 1307/1250)*(price d - 14741225611/1250000000000) ∨
       ((A - 1857247/31250000)^2 ≤ 4*(D - 1307/2500)*(price d - 2639147987/1562500000000) ∧
        A - 12799451/62500000 ≤ 2*(D - 1307/1250)*(6951/50000))) ∧
      A-D + (1307/2500*(1-1421/25000)^2 + 1307/2500*(1-6951/50000)^2) + 13057/5000*(1-47/100)^2 ≤ price d := by
    unfold A D
    interval_cases d <;> interval_cases k <;> norm_num [MetricWalk.slope,curve,offset,left,right,
      price,extra,excess,account,bump,saving]
  have e := envelope A D (price d) q h1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  unfold A D at e
  unfold F reward margin
  rw [deduct,if_neg (show d ≠ 1 by omega)]
  rw [show account d * (q/(d:ℝ)) = account d/(d:ℝ)*q by ring]
  linarith only [e,mul_le_mul_of_nonneg_right h.1 (mul_nonneg hq hy)]

theorem localStep {n : ℕ} (O : AUSO n) (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (hd : 1 ≤ T.card) (hn : T.card ≤ 8)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hsmall : n ≤ 8) (A : Finset (Fin n)) (hA : A = outIdx O v) (hT : T = A.image (flipAt v))
    (W : Finset (Cube n)) (hW : ∀ w ∈ W, w ≠ v ∧ w ∉ T ∧
      (∑ u ∈ T, K O u w) - T.card * K O v w ≤ excess T.card - 1000 * saving T.card * T.card)
    (k : ℕ) (hk : k ≤ T.card)  :
    p v + pot O (send p v T) + deduct T.card (p v) * (∑ w ∈ W, p w) +
      margin T.card (p v) k*p v ≤ price T.card + pot O p + reward T.card (p v/T.card) := by
  have hdp : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  let y := ∑ u ∈ T, p u
  have hy : 0 ≤ y := sum_nonneg fun _ _ => h0 _
  have hq : p v ≤ 1 := (single_le_sum (s := univ) (f := p)
    (fun u _ => h0 u) (mem_univ v)).trans_eq hp
  unfold pot
  rw [effect p v T hv (fun _ x => F x),F_zero]
  have g := changeS O p v T hv hd hsmall hp h0 A hA hT W hW
  by_cases h1 : T.card = 1
  · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h1
    have huw : u ∉ W := fun hw => (hW u hw).2.1 (by simp [hu])
    have hvw : v ∉ W := fun hw => (hW v hw).1 rfl
    have hne : v ≠ u := by intro he; apply hv; simp [hu,he]
    have htotal : ∑ w ∈ insert v (insert u W), p w ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => h0 w)).trans_eq hp
    rw [sum_insert (by simp [hne,hvw]),sum_insert huw] at htotal
    have hupper : p u ≤ 1 := (single_le_sum (s := univ) (f := p)
      (fun w _ => h0 w) (mem_univ u)).trans_eq hp
    have hh := singleStep (p v) (p u) (∑ w ∈ W, p w) (h0 u) hupper (by linarith only [htotal])
    have had : margin T.card (p v) k = 0 := by
      rw [h1] at hk ⊢
      interval_cases k <;> norm_num [margin,bump,deduct]
    rw [had, singleReward T.card h1.le _, h1]
    rw [h1] at g
    simp only [hu,sum_singleton,Nat.cast_one,div_one] at g ⊢
    norm_num [extra,excess,saving,deduct] at g ⊢
    linarith only [hh,g]
  have z := spline_sum p T hd hn (p v) (h0 v)
  have c := cap T.card (by omega) hn k hk (p v) y (h0 v) hq hy
  rw [deduct,if_neg h1]
  unfold y at c
  linarith only [z,c,g]

theorem removeReward {n : ℕ} (O : AUSO n)
    (s v : Cube n) (p : Cube n → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hpv : 0 ≤ p v)
    (R : Finset (Cube n)) (hr : R ⊆ nextSet O s)
    (ht : ∀ w ∈ R, (topoRank O v).val ≤ (topoRank O w).val)
    (hu : (nextSet O v).card ≤ 8) (g : ℝ) (hg : 0 ≤ g)
    (hmax : ∀ k ≤ (nextSet O v).card, margin (nextSet O v).card (p v) k ≤ g) :
    reward R.card q ≤ reward (R.erase v).card q +
      deduct (nextSet O v).card (p v) *
        (∑ w ∈ qualified O v (nextSet O v), if w ∈ R then q else 0) +
      g * (if v ∈ R then q else 0) := by
  have hcoef := deduct_nonneg (nextSet O v).card hpv
  by_cases e : v ∈ R ∧ 2 ≤ R.card
  · obtain ⟨he,hr3⟩ := e
    have size := spread_rank O hr he ht
    have cn := card_erase_of_mem he
    have d2 : 1 ≤ (outIdx O v).card := by omega
    have hW (w : Cube n) (hw : w ∈ R.erase v) :
        w ≠ v ∧ w ∉ nextSet O v ∧
        (∑ u ∈ nextSet O v, K O u w) - (nextSet O v).card * K O v w ≤
          excess (nextSet O v).card - 1000 * saving (nextSet O v).card * (nextSet O v).card := by
      obtain ⟨hne,hwr⟩ := mem_erase.mp hw
      refine ⟨hne,?_,?_⟩
      · intro hy
        have a := edgeK O v (outIdx O v) w hy
        have b := sameK O s (outIdx O s) (hr he) (hr hwr)
        linarith only [a,b]
      rw [count_next] at hu ⊢
      exact sharper O (hr he) (hr hwr) hne d2 hu
    have sub : R.erase v ⊆ qualified O v (nextSet O v) :=
      fun w hw => mem_filter.mpr ⟨mem_univ _,hW w hw⟩
    have masses : (R.erase v).card*q ≤
        ∑ w ∈ qualified O v (nextSet O v), if w ∈ R then q else 0 := by
      have z := sum_le_sum_of_subset_of_nonneg sub
        (f := fun w => if w ∈ R then q else 0) (fun _ _ _ => by split <;> positivity)
      have eq (w : Cube n) (hw : w ∈ R.erase v) : (if w ∈ R then q else 0) = q :=
        if_pos (mem_of_mem_erase hw)
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at z
      exact z
    have upper := hmax (R.erase v).card (by rw [count_next]; exact size)
    unfold margin at upper
    have eq := nextAccount (R.erase v).card
    rw [show (R.erase v).card+1 = R.card by omega] at eq
    rw [if_pos he]
    unfold reward
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right upper hq,
      mul_le_mul_of_nonneg_left masses hcoef]
  have he : reward R.card q = reward (R.erase v).card q := by
    by_cases h : v ∈ R
    · have hh : ¬2 ≤ R.card := fun a => e ⟨h,a⟩
      have := card_erase_of_mem h
      rw [singleReward _ (by omega) q,singleReward _ (by omega) q]
    rw [erase_eq_of_notMem h]
  rw [he]
  exact (le_add_of_nonneg_right (mul_nonneg hcoef (sum_nonneg fun _ _ =>
    by split <;> positivity))).trans
      (le_add_of_nonneg_right (mul_nonneg hg (by split <;> positivity)))

set_option maxHeartbeats 2000000 in

theorem compare_reward (d : ℕ) (hd : d ≤ 8) (q : ℝ) (hq : 0 ≤ q) :
    reward d q ≤ bonus d q := by
  unfold reward bonus
  apply mul_le_mul_of_nonneg_right _ hq
  interval_cases d <;> norm_num [account,bump,rate,increment]

theorem compare_price (d : ℕ) (hd : d ≤ 8) :
    costR d ≤ price d + 39955/1000000 := by
  interval_cases d <;> norm_num [costR,price]

set_option maxHeartbeats 2600000 in
theorem sweep {n : ℕ} (O : AUSO n) (hn : n ≤ 8)
    (S : Finset (Cube n))
    (p : Cube n → ℝ) (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hs : ∀ u, u ∉ S → u ≠ globalSink O → p u = 0)
    (hnos : globalSink O ∉ S)
    (hclosed : ∀ v ∈ S, ∀ w, (topoRank O v).val < (topoRank O w).val →
      w ≠ globalSink O → w ∈ S)
    (I : Type) [Fintype I] (s : I → Cube n) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (R : I → Finset (Cube n)) (hr : ∀ i, R i ⊆ nextSet O (s i))
    (hpay : ∀ u, (∑ i, if u ∈ R i then q i else 0) ≤ p u)
    (hR : ∀ i, ∀ u ∈ R i, u ≠ globalSink O → u ∈ S)
    (past : ∀ i, s i ≠ globalSink O ∧ s i ∉ S) :
    (∑ u, p u * expSteps O u) + F 1 + (∑ i, reward (R i).card (q i)) +
      (if 4 ≤ S.card then 157680/1000000 else 0) ≤
      (∑ u ∈ S, price (outIdx O u).card) + pot O p := by
  classical
  induction S using Finset.strongInductionOn generalizing p I with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hS
    · subst S
      have hg (i : I) : reward (R i).card (q i) = 0 := by
        have hsub : R i ⊆ {globalSink O} := by
          intro u hu
          rw [Finset.mem_singleton]
          exact Classical.byContradiction fun he => notMem_empty _ (hR i u hu he)
        have hsize := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hsize
        exact singleReward _ (by omega) _
      rw [card_empty,if_neg (by decide : ¬4 ≤ (0:ℕ)),add_zero,sum_empty,zero_add,sum_eq_zero (fun i _ => hg i),add_zero]
      exact (terminal O p hp (fun u hu => hs u (notMem_empty _) hu)).le
    by_cases cut : S.card = 4
    · have last := sweepR O hn S p hp h0 hs hnos hclosed I s q hq R hr hpay hR past
      have saved := sum_le_sum (s := univ) fun i _ =>
        compare_reward (R i).card ((card_le_card (hr i)).trans (by
          rw [count_next]
          exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn)) (q i) (hq i)
      have gap := sum_le_sum (s := S) fun u _ => compare_price (outIdx O u).card
        (((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,cut] at gap
      rw [cut,show reserveFor 4 = 317500/1000000 by norm_num [reserveFor,LastFour.reserveFive]] at last
      rw [cut,if_pos le_rfl]
      push_cast at gap
      linarith only [last,saved,gap]
    obtain ⟨v,hv,hmin⟩ := exists_min_image S (fun u => (topoRank O u).val) hS
    have hd : (outIdx O v).card ≠ 0 := fun h => hnos
      (((card_outIdx_eq_zero_iff O v).mp h) ▸ hv)
    let T := nextSet O v
    have hl : 1 ≤ T.card := by unfold T; rw [count_next]; omega
    have hm : T.card ≤ 8 := by
      unfold T
      rw [count_next]
      exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn
    have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
    have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
    have hp' := linear p v T hvt (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd'.ne',sub_add_cancel] at hp'
    have h0' (u : Cube n) : 0 ≤ send p v T u := by
      unfold send
      split
      · exact le_rfl
      split
      · exact add_nonneg (h0 _) (div_nonneg (h0 _) hd'.le)
      exact h0 _
    have hs' (u : Cube n) (hu : u ∉ S.erase v) (hg : u ≠ globalSink O) :
        send p v T u = 0 := by
      by_cases he : u = v
      · simp [send,he]
      have h : u ∉ S := fun h => hu (mem_erase.mpr ⟨he,h⟩)
      have ht : u ∉ T := fun hx => h (hclosed v hv u (ahead hx).1 hg)
      simp [send,he,ht,hs u h hg]
    have hc (u : Cube n) (hu : u ∈ S.erase v) (w : Cube n)
        (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) :
        w ∈ S.erase v := by
      have hh := (mem_erase.mp hu).2
      refine mem_erase.mpr ⟨?_,hclosed u hh w hw hg⟩
      intro he
      subst w
      exact (not_lt_of_ge (hmin u hh)) hw
    have ht (i : I) (w : Cube n) (hw : w ∈ R i) :
        (topoRank O v).val ≤ (topoRank O w).val := by
      by_cases hg : w = globalSink O
      · rw [hg,topoRank_globalSink]
        have := (topoRank O v).isLt
        omega
      exact hmin w (hR i w hw hg)
    let W := qualified O v T
    obtain ⟨k,hk,hmax⟩ := exists_max_image (range (T.card+1)) (margin T.card (p v))
      ⟨0,mem_range.mpr (by omega)⟩
    let g := margin T.card (p v) k
    have hgmax (j : ℕ) (hj : j ≤ T.card) : margin T.card (p v) j ≤ g :=
      hmax j (mem_range.mpr (Nat.lt_succ_of_le hj))
    have hg : 0 ≤ g := by
      simpa [margin,bump] using hgmax 0 (Nat.zero_le _)
    have all := sum_le_sum (s := univ) fun i _ =>
      removeReward O (s i) v p (q i) (hq i) (h0 v) (R i) (hr i) (ht i) hm g hg hgmax
    have swap : (∑ i, ∑ w ∈ W, if w ∈ R i then q i else 0) =
        ∑ w ∈ W, ∑ i, if w ∈ R i then q i else 0 := sum_comm
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,swap] at all
    have bound := mul_le_mul_of_nonneg_left (hpay v) hg
    have bound' := mul_le_mul_of_nonneg_left (sum_le_sum (s := W) fun w _ => hpay w)
      (deduct_nonneg T.card (h0 v))
    have z := localStep O p v T hvt hl hm hp h0 hn (outIdx O v) rfl rfl W
      (fun w hw => (mem_filter.mp hw).2) k (Nat.le_of_lt_succ (mem_range.mp hk))
    let s' : Option I → Cube n := fun i => i.elim v s
    let q' : Option I → ℝ := fun i => i.elim (p v/T.card) q
    let R' : Option I → Finset (Cube n) := fun i => i.elim T (fun j => (R j).erase v)
    have hq' : ∀ i, 0 ≤ q' i := by
      rintro (_ | i)
      · exact div_nonneg (h0 _) hd'.le
      exact hq i
    have hr' : ∀ i, R' i ⊆ nextSet O (s' i) := by
      rintro (_ | i)
      · exact fun _ h => h
      exact fun _ h => hr i (mem_of_mem_erase h)
    have hpay' (w : Cube n) : (∑ i, if w ∈ R' i then q' i else 0) ≤ send p v T w := by
      rw [Fintype.sum_option]
      by_cases he : w = v
      · subst w
        simp [R',hvt,send]
      simp only [R',q',Option.elim_none,Option.elim_some,mem_erase,he,ne_eq,
        not_false_eq_true,true_and,send,if_false]
      by_cases hw : w ∈ T
      · have e : (if w ∈ T then p v/T.card else 0) = p v/T.card := if_pos hw
        rw [if_pos hw,add_comm]
        exact add_le_add (hpay w) e.le
      simpa [hw] using hpay w
    have hR' : ∀ i, ∀ w ∈ R' i, w ≠ globalSink O → w ∈ S.erase v := by
      rintro (_ | i) w hw hg
      · exact mem_erase.mpr ⟨fun e => hvt (e ▸ (show w ∈ T from hw)),
          hclosed v hv w (ahead (show w ∈ T from hw)).1 hg⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hw).1,hR i w (mem_of_mem_erase hw) hg⟩
    have past' : ∀ i, s' i ≠ globalSink O ∧ s' i ∉ S.erase v := by
      rintro (_|i)
      · exact ⟨fun e => hnos (e ▸ hv),notMem_erase _ _⟩
      exact ⟨(past i).1,fun e => (past i).2 (mem_of_mem_erase e)⟩
    have step := ih (S.erase v) (erase_ssubset hv) (send p v T) hp' h0' hs'
      (fun he => hnos (mem_of_mem_erase he)) hc (Option I) s' q' hq' R' hr' hpay' hR' past'
    rw [Fintype.sum_option] at step
    simp only [R',q',Option.elim_none,Option.elim_some] at step
    have drop : (∑ u, send p v T u * expSteps O u) =
        (∑ u, p u * expSteps O u) - p v := by
      rw [linear p v T hvt (expSteps O),next_exp O v hd]
      change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
      ring
    rw [drop] at step
    have bills := sum_erase_add _ (fun u => price (outIdx O u).card) hv
    have idT : T.card = (outIdx O v).card := count_next O v
    rw [← idT] at bills
    have same : 4 ≤ (S.erase v).card ↔ 4 ≤ S.card := by
      rw [card_erase_of_mem hv]
      omega
    simp only [same] at step
    linarith only [step,bills,z,all,bound,bound']


/- The initial distribution is uniform on the starting neighbours.
Use the exact first transfer, then change accounts. If the earliest
child has more than one predecessor, a skipped vertex pays for the
difference between its price and the price at degree n-1. -/
def firstGain (n d : ℕ) : ℝ :=
  if d < 4 then 0 else if d = 4 then 7/100 else
  if d = 5 then 71/1000 else if d = 6 then (if n = 8 then 56/1000 else 46/1000)
  else if d = 7 then (if n = 8 then 38/1000 else 31/1000)
  else 27/1000

def missed (n e : ℕ) : ℝ := if e+1 < n then price (e+1) else 0

set_option maxHeartbeats 24000000 in
theorem switchPrice (n d e : ℕ) (hn : 7 ≤ n) (hu : n ≤ 8)
    (hd : 4 ≤ d) (hi : d ≤ n) (he : d-1 ≤ e) (ht : e < n) :
    let q := 1/(d:ℝ)
    costR e + bonus (d-1) q + bonus e (q/e) - bonus d q - opening d e +
      reward d q + firstGain n d ≤
      price e + reward (d-1) q + reward e (q/e) + missed n e := by
  have top : e ≤ n - 1 := by omega
  interval_cases n <;> interval_cases d <;> norm_num at he top <;> interval_cases e <;>
    norm_num [costR,bonus,rate,increment,opening,rebateA,rebateB,rebateC,price,reward,
      account,bump,firstGain,missed]

theorem cover {n : ℕ} (O : AUSO n) (s v : Cube n) (hv : v ∈ nextSet O s)
    (S : Finset (Cube n)) (sub : S ⊆ available O s)
    (later : ∀ u ∈ S, (topoRank O v).val ≤ (topoRank O u).val)
    (d e : ℕ) (_hd : d = (outIdx O s).card) (he : e = (outIdx O v).card) (_hle : d-1 ≤ e) :
    (∑ u ∈ S, price (outIdx O u).card) + missed n e ≤
      ∑ u ∈ available O s, price (outIdx O u).card := by
  have pos (i : ℕ) : 0 ≤ price i := by unfold price; split <;> norm_num
  unfold missed
  split
  next h =>
    obtain ⟨u,hu,hlt,hc⟩ := skipped O s v hv (e+1) (by omega) h
    have notin : u ∉ S := fun hs => (not_lt_of_ge (Nat.succ_le_succ (later u hs))) hlt
    have m : (∑ w ∈ insert u S, price (outIdx O w).card) ≤
        ∑ w ∈ available O s, price (outIdx O w).card :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hu sub) (fun _ _ _ => pos _)
    rw [sum_insert notin,hc,add_comm] at m
    exact m
  rw [add_zero]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pos _)

set_option maxHeartbeats 2000000 in
theorem exactOpening {n : ℕ} (O : AUSO n) (hn : n ≤ 8) (lo : 7 ≤ n) (s : Cube n)
    (R : Finset (Cube n)) (hR : R = nextSet O s) (p : Cube n → ℝ)
    (hdef : ∀ w, p w = if w ∈ R then 1/(R.card:ℝ) else 0)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u) (large : 4 ≤ R.card) :
    (∑ u, p u * expSteps O u) + F 1 + reward R.card (1/(R.card:ℝ)) + firstGain n R.card + 157680/1000000 ≤
      (∑ u ∈ available O s, price (outIdx O u).card) + pot O p := by
  classical
  have sz : 2 ≤ R.card := by omega
  let A := (univ.filter (fun u => (topoRank O s).val < (topoRank O u).val)).erase (globalSink O)
  obtain ⟨v,hv,hmin⟩ := exists_min_image R (fun w => (topoRank O w).val)
    (card_pos.mp (by omega))
  have sub : R ⊆ nextSet O s := hR.subset
  have ne := spread_rank O sub hv hmin
  rw [card_erase_of_mem hv] at ne
  have hd : (outIdx O v).card ≠ 0 := by omega
  let S := A.filter fun w => (topoRank O v).val ≤ (topoRank O w).val
  have keep (w : Cube n) (hw : w ∈ R) (hg : w ≠ globalSink O) : w ∈ S :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,(ahead (sub hw)).1⟩⟩,hmin w hw⟩
  have hvS := keep v hv (fun e => hd ((card_outIdx_eq_zero_iff O v).mpr e))
  have hnos : globalSink O ∉ S := fun h => notMem_erase _ _ (mem_filter.mp h).1
  have hs (u : Cube n) (hu : u ∉ S) (hg : u ≠ globalSink O) : p u = 0 :=
    (hdef u).trans (if_neg (fun h => hu (keep u h hg)))
  have hclosed (u : Cube n) (hu : u ∈ S) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) : w ∈ S := by
    obtain ⟨ha,le⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,
      lt_trans (mem_filter.mp (mem_erase.mp ha).2).2 hw⟩⟩,le.trans hw.le⟩
  let T := nextSet O v
  have ht : R.card-1 ≤ T.card := by unfold T; rw [count_next]; exact ne
  have z := first_transfer O hn s v R T hR rfl p hdef hp h0 hv sz ht
  have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
  have hp' := linear p v T hvt (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd'.ne',sub_add_cancel] at hp'
  have h0' (u : Cube n) : 0 ≤ send p v T u := by
    unfold send
    split
    · exact le_rfl
    split
    · exact add_nonneg (h0 _) (div_nonneg (h0 _) hd'.le)
    exact h0 _
  have hs' (u : Cube n) (hu : u ∉ S.erase v) (hg : u ≠ globalSink O) :
      send p v T u = 0 := by
    by_cases he : u = v
    · simp [send,he]
    have h : u ∉ S := fun h => hu (mem_erase.mpr ⟨he,h⟩)
    have ht : u ∉ T := fun hx => h (hclosed v hvS u (ahead hx).1 hg)
    simp [send,he,ht,hs u h hg]
  have hc (u : Cube n) (hu : u ∈ S.erase v) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) :
      w ∈ S.erase v := by
    have hh := (mem_erase.mp hu).2
    refine mem_erase.mpr ⟨?_,hclosed u hh w hw hg⟩
    intro he
    subst w
    exact (not_lt_of_ge ((mem_filter.mp hh).2)) hw
  let src : Bool → Cube n := fun b => if b then v else s
  let q : Bool → ℝ := fun b => if b then p v/T.card else p v
  let members : Bool → Finset (Cube n) := fun b => if b then T else R.erase v
  have hq : ∀ b, 0 ≤ q b := by
    intro b
    unfold q
    split
    · exact div_nonneg (h0 _) hd'.le
    exact h0 _
  have hr : ∀ b, members b ⊆ nextSet O (src b) := by
    rintro (_|_)
    · exact (erase_subset _ _).trans sub
    exact fun _ h => h
  have pv : p v = 1/(R.card:ℝ) := (hdef v).trans (if_pos hv)
  have pay (w : Cube n) : (∑ b, if w ∈ members b then q b else 0) ≤ send p v T w := by
    rw [Fintype.sum_bool]
    by_cases he : w = v
    · subst w
      simp [members,send,hvt]
    have eq : (if w ∈ R.erase v then p v else 0) = p w := by
      rw [pv,hdef w]
      simp [he]
    change (if w ∈ T then p v/T.card else 0) + (if w ∈ R.erase v then p v else 0) ≤ _
    rw [eq,add_comm]
    by_cases hit : w ∈ T <;> simp [send,he,hit]
  have left : ∀ b, ∀ w ∈ members b, w ≠ globalSink O → w ∈ S.erase v := by
    rintro (_|_) w hw hg
    · exact mem_erase.mpr ⟨(mem_erase.mp hw).1,keep _ (mem_of_mem_erase hw) hg⟩
    exact mem_erase.mpr ⟨fun e => hvt (e ▸ (show w ∈ T from hw)),
      hclosed v hvS w (ahead (show w ∈ T from hw)).1 hg⟩
  have past : ∀ b, src b ≠ globalSink O ∧ src b ∉ S.erase v := by
    rintro (_|_)
    · have hns : s ≠ globalSink O := by
        intro e
        have h : R.card = 0 := by rw [hR,count_next,(card_outIdx_eq_zero_iff O s).mpr e]
        omega
      exact ⟨hns,fun e => (lt_irrefl _) (mem_filter.mp
        (mem_erase.mp (mem_filter.mp (mem_of_mem_erase e)).1).2).2⟩
    exact ⟨mt (card_outIdx_eq_zero_iff O v).mpr hd,notMem_erase _ _⟩
  have step := sweep O hn (S.erase v) (send p v T) hp' h0' hs'
    (fun he => hnos (mem_of_mem_erase he)) hc Bool src q hq members hr pay left past
  have reserve := room O s v R T (S.erase v) sub hv rfl sz ht (left false) (left true) hmin
    (fun w hw hg => mem_erase.mpr ⟨fun e => (lt_irrefl _ : ¬ (topoRank O v).val < (topoRank O v).val) (e ▸ hw),
      hclosed v hvS w hw hg⟩)
  rw [Fintype.sum_bool] at step
  simp only [members,q,if_true,Bool.false_eq_true,if_false] at step
  have drop : (∑ u, send p v T u * expSteps O u) =
      (∑ u, p u * expSteps O u) - p v := by
    rw [linear p v T hvt (expSteps O),next_exp O v hd]
    change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
    ring
  rw [drop] at step
  have bills := sum_erase_add _ (fun u => price (outIdx O u).card) hvS
  have idT : T.card = (outIdx O v).card := count_next O v
  rw [← idT] at bills
  have within : S ⊆ available O s := fun u hu => remains O s u
    (mem_filter.mp (mem_erase.mp (mem_filter.mp hu).1).2).2
  have mono := cover O s v (sub hv) S within
    (fun _ hu => (mem_filter.mp hu).2) R.card T.card (by rw [hR,count_next]) idT ht
  have hi : R.card ≤ n := by
    rw [hR,count_next]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have low : T.card < n := idT.trans_lt (EarlyFlow.low O (within hvS))
  have size : 4 ≤ (S.erase v).card := by
    by_contra h
    rw [finalCredit,if_neg (by omega),if_neg (by omega),reserveFor,if_neg h] at reserve
    split_ifs at reserve <;> norm_num [LastFour.reserveFive,LastFour.reserve,closeCredit] at reserve
  rw [if_pos size] at step
  have sw := switchPrice n R.card T.card lo hn large hi ht low
  dsimp only at sw
  rw [← pv] at sw ⊢
  rw [card_erase_of_mem hv] at step z
  linarith only [step,bills,z,mono,sw]

theorem afterFirst {n : ℕ} (O : AUSO n) (hn : n ≤ 8) (lo : 7 ≤ n)
    (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    expSteps O v + F 1 + reward (outIdx O v).card (1/((outIdx O v).card:ℝ)) +
      firstGain n (outIdx O v).card + (if 4 ≤ (outIdx O v).card then 157680/1000000 else 0) ≤
      (∑ u ∈ available O v, price (outIdx O u).card) + 1 +
        (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
  classical
  let T := nextSet O v
  let p := fun u => if u ∈ T then 1/(T.card:ℝ) else 0
  let S := (univ.filter (fun u => (topoRank O v).val < (topoRank O u).val)).erase (globalSink O)
  have hdp : 0 < (T.card:ℝ) := by
    unfold T
    rw [count_next]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hp : ∑ u, p u = 1 := by
    unfold p
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ 1 hdp.ne'
  have h0 (u : Cube n) : 0 ≤ p u := by unfold p; split <;> positivity
  have hs (u : Cube n) (hu : u ∉ S) (h : u ≠ globalSink O) : p u = 0 := by
    apply if_neg
    intro h'
    exact hu (mem_erase.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,(ahead h').1⟩⟩)
  have hc (u : Cube n) (hu : u ∈ S) (w : Cube n)
      (hw : (topoRank O u).val < (topoRank O w).val) (hg : w ≠ globalSink O) : w ∈ S :=
    mem_erase.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp (mem_erase.mp hu).2).2 hw⟩⟩
  have hpair : pair O p p = 0 := by
    apply vanish
    intro u w hu hw
    have a : u ∈ T := by by_contra h; exact hu (if_neg h)
    have b : w ∈ T := by by_contra h; exact hw (if_neg h)
    exact sameK O v (outIdx O v) a b
  have hpot : pot O p = (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
    rw [pot,hpair,zero_div,add_zero]
    have he (u : Cube n) : F (p u) = if u ∈ T then F (1/(T.card:ℝ)) else 0 := by
      by_cases ht : u ∈ T <;> simp [p,ht]
    simp_rw [he]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
    unfold T
    rw [count_next]
  have he : expSteps O v = 1 + ∑ u, p u * expSteps O u := by
    rw [next_exp O v hd]
    unfold p
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter,show univ.filter (fun u => u ∈ T) = T by ext; simp,← mul_sum]
    unfold T
    ring
  by_cases large : 4 ≤ T.card
  · have step := exactOpening O hn lo v T rfl p (fun _ => rfl) hp h0 large
    rw [hpot,show T.card = (outIdx O v).card from count_next O v] at step
    unfold T at large
    rw [count_next] at large
    rw [if_pos large]
    linarith only [step,he]
  have hz := sweep O hn S p hp h0 hs (notMem_erase _ _) hc
    Unit (fun _ => v) (fun _ => 1/(T.card:ℝ)) (fun _ => by positivity) (fun _ => T)
    (fun _ _ h => h) (fun u => by simp [p])
    (fun _ u hu h => mem_erase.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,(ahead hu).1⟩⟩)
    (fun _ => ⟨mt (card_outIdx_eq_zero_iff O v).mpr hd,
      fun e => (lt_irrefl _) (mem_filter.mp (mem_erase.mp e).2).2⟩)
  rw [Fintype.sum_unique (ι := Unit)] at hz
  rw [hpot,show T.card = (outIdx O v).card from count_next O v] at hz
  unfold T at large
  rw [count_next] at large
  rw [if_neg large,firstGain,if_pos (by omega)]
  have m : (∑ u ∈ S, price (outIdx O u).card) ≤ ∑ u ∈ available O v, price (outIdx O u).card := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun u hu => remains O v u (mem_filter.mp (mem_erase.mp hu).2).2
    intro u _ _
    unfold price
    split <;> norm_num
  have pos : 0 ≤ (if 4 ≤ S.card then (157680:ℝ)/1000000 else 0) := by split <;> norm_num
  linarith only [hz,he,m,pos]

set_option maxHeartbeats 5000000 in
theorem price_table (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 8) :
    binSum price 8 0 - binSum price 8 d + 1 + d*F (1/(d:ℝ)) - F 1 -
      reward d (1/(d:ℝ)) - firstGain 8 d - (if 4 ≤ d then 157680/1000000 else 0) ≤ (162455/100000:ℝ)^8 := by
  interval_cases d <;>
    norm_num [binSum,sum_range_succ,Nat.choose,price,F,hinge,max_def,reward,account,bump,firstGain]

theorem dimension_eight (O : AUSO 8) (v : Cube 8) :
    expSteps O v ≤ (162455/100000:ℝ)^8 := by
  classical
  by_cases hd : (outIdx O v).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd]
    positivity
  have hl : 1 ≤ degree O v := Nat.pos_of_ne_zero hd
  have hu : degree O v ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin 8)
  have h := afterFirst O le_rfl (by decide) v hd
  have t := price_table (degree O v) hl hu
  have p := total_price O v price
  simp only [degree] at p t
  linarith only [p,t,h]

set_option maxHeartbeats 5000000 in
theorem seventh_table (d : ℕ) (lo : 1 ≤ d) (hi : d ≤ 7) :
    binSum price 7 0 - binSum price 7 d + 1 + d*F (1/(d:ℝ)) - F 1 -
      reward d (1/(d:ℝ)) - firstGain 7 d - (if 4 ≤ d then 157680/1000000 else 0) ≤ (162662/100000:ℝ)^7 := by
  interval_cases d <;>
    norm_num [binSum,sum_range_succ,Nat.choose,price,F,hinge,max_def,reward,account,bump,firstGain]

theorem dimension_seven (O : AUSO 7) (v : Cube 7) :
    expSteps O v ≤ (162662/100000:ℝ)^7 := by
  classical
  by_cases hd : (outIdx O v).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd]
    positivity
  have hl : 1 ≤ degree O v := Nat.pos_of_ne_zero hd
  have hu : degree O v ≤ 7 := (card_le_univ _).trans_eq (Fintype.card_fin 7)
  have h := afterFirst O (by decide) (by decide) v hd
  have t := seventh_table (degree O v) hl hu
  have p := total_price O v price
  simp only [degree] at p t
  linarith only [p,t,h]

end FacetEight
end



noncomputable section
namespace NinthFacet
open Real Bio.RandomEdgeAUSO OrderFilter TiltFlow TiltEdge

/- The opening allowance and the mass already passed in the order
together give a uniform credit. No condition on the starting degree
is needed here. -/
theorem credit (d : ℕ) (hd : d ≤ 9) :
    92/100 ≤ exp 1 * missed 9 d (37/100) + opening d := by
  have a : 2.7 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have h : 0 ≤ missed 9 d (37/100) := by
    unfold missed
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right a h) le_rfl)
  interval_cases d <;> norm_num [missed,opening]

theorem dimension_nine (O : AUSO 9) (v : Cube 9) : expSteps O v ≤ 7281/100 := by
  have hd := (Finset.card_le_univ (outIdx O v)).trans_eq (Fintype.card_fin 9)
  have ht := TiltNumbers.admissible (2/5) le_rfl
  have h := by_degree O v (log (1+48/100)) (2/5) (by norm_num) le_rfl ht
  rw [exp_log (by norm_num : (0:ℝ) < 1+48/100),
      show ((1:ℝ)+48/100)/4 = 37/100 by norm_num] at h
  have hlow : (37647:ℝ)/100000 ≤ log (1+48/100) - loss (2/5) := by
    unfold loss gain
    linarith only [EarlierCutoff.log_lower_cubic (48/100) (by norm_num)]
  have e : exp 1 ≤ 2.7183 := by linarith only [exp_one_lt_d9]
  have e3 : 1/6*(exp 1)^3 ≤ 3.348 := by
    linarith only [pow_le_pow_left₀ (exp_pos _).le e 3]
  have b : budgetAt 9 (37/100) ≤ 45.422 := by
    unfold budgetAt
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right e (by norm_num)) le_rfl)
      (mul_le_mul_of_nonneg_right e3 (by norm_num))) ?_
    norm_num
  have m : TiltEdge.slope (2/5) ≤ 61589/100000 := by
    unfold TiltEdge.slope gain
    linarith only [log_two_lt_d9]
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 37647/100000) hlow)
  refine h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub b (credit _ hd))
    (by linarith only [ht] : 0 ≤ TiltEdge.slope (2/5))).trans ?_)
  linarith only [hlow,m]

end NinthFacet
end

noncomputable section
namespace EarlyFlow
open Real Finset Bio.RandomEdgeAUSO

theorem growthTwo (n : ℕ) (hn : 9 ≤ n) (d : ℕ) :
    (1 - (1/5:ℝ)^d) * (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) ≤ (162677/100000:ℝ) ^ n := by
  have hd : 0 ≤ 1 - (1/5:ℝ)^d := OrderFilter.remaining_nonneg _
  have hr : (79:ℝ)/50 ≤ (162677/100000:ℝ) := by norm_num
  induction n,hn using Nat.le_induction with
  | base =>
    have h2 : log 2 ≤ 694/1000 := by linarith only [log_two_lt_d9]
    have he : exp 2 ≤ 37/5 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2,
        show exp 1 * exp 1 = exp 1 ^ 2 from (sq _).symm]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul h2 he (exp_pos _).le (by norm_num)) (by norm_num))
      (by positivity)) (by positivity)) hd) ?_
    have e : 1 - (1/5:ℝ)^d ≤ 1 := sub_le_self _ (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right e (by positivity)) ?_
    norm_num
  | succ n hn ih =>
    have nh : (9:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    have z : 0 ≤ (n:ℝ)+199/200 := by positivity
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*(162677/100000:ℝ) := by
      linarith only [nh,mul_le_mul_of_nonneg_left hr z]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ (1-(1/5:ℝ)^d) * (log 2 * exp 2 / 5 * (5/4:ℝ)^n) by positivity)]

theorem uniform {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ (162677/100000:ℝ)^n := by
  by_cases h : n ≤ 6
  · exact small O h v
  by_cases j : n = 7
  · subst n
    exact (FacetEight.dimension_seven O v).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) 7)
  by_cases k : n = 8
  · subst n
    exact (FacetEight.dimension_eight O v).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) 8)
  exact (TiltNumbers.degree_bound O v).trans (growthTwo n (by omega) _)

theorem tail_price (n : ℕ) (hn : 10 ≤ n) :
    1 + log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n ≤ (154278/100000:ℝ)^(n+1) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  induction n,hn using Nat.le_induction with
  | base =>
    have h2 : log 2 ≤ 0.693147181 := by linarith only [log_two_lt_d9]
    have he : exp 2 ≤ 7.3890562 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2,
        show exp 1 * exp 1 = exp 1 ^ 2 from (sq _).symm]
    refine le_trans (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul h2 he (exp_pos _).le (by norm_num)) (by norm_num))
      (by positivity)) (by positivity))) ?_
    norm_num
  | succ n hn ih =>
    have en : (10:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ (5/4:ℝ),pow_succ (154278/100000:ℝ) (n+1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*(154278/100000) := by
      linarith only [en]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ log 2 * exp 2 / 5 * (5/4:ℝ)^n by positivity)]

theorem degree_one {n : ℕ} (O : AUSO n) (v : Cube n) (hv : (outIdx O v).card = 1) :
    expSteps O v ≤ (154278/100000:ℝ)^n := by
  cases n with
  | zero =>
    have h := (Finset.card_le_univ (outIdx O v)).trans_eq (Fintype.card_fin 0)
    omega
  | succ n =>
    obtain ⟨P,x,e⟩ := FacetWalk.reduce O v hv
    rw [e]
    by_cases h : n ≤ 1
    · refine (add_le_add (le_refl (1:ℝ)) (SuffixAUSO.expSteps_le_pow_sub_one P x)).trans ?_
      interval_cases n <;> norm_num
    by_cases eq : n = 8
    · subst n
      refine (add_le_add (le_refl (1:ℝ)) (FacetEight.dimension_eight P x)).trans ?_
      norm_num
    by_cases nine : n = 9
    · subst n
      refine (add_le_add (le_refl (1:ℝ)) (NinthFacet.dimension_nine P x)).trans ?_
      norm_num
    by_cases h' : n ≤ 7
    · have hl : 2 ≤ n := by omega
      refine (add_le_add (le_refl (1:ℝ)) (EarlyFlow.uniform P x)).trans ?_
      interval_cases n <;> norm_num
    exact (add_le_add (le_refl (1:ℝ)) (TiltNumbers.all_dimensions P x)).trans (tail_price n (by omega))

end EarlyFlow

lemma uniform_1629 {n : ℕ} (O : Bio.RandomEdgeAUSO.AUSO n) (v : Bio.RandomEdgeAUSO.Cube n) :
    Bio.RandomEdgeAUSO.expSteps O v ≤ (1629/1000 : ℝ)^n := by
  exact (EarlyFlow.uniform O v).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
end

theorem Bio.random_edge_auso_semismooth_fitness_landscape.proof :
    type_of% @Bio.random_edge_auso_semismooth_fitness_landscape.statement :=
  Or.inr ⟨(162677:ℝ)/100000, by norm_num, by norm_num, fun _ O v => EarlyFlow.uniform O v⟩

/-!
# Random Edge on a cube with a separator in its graph of directions

Supplementary proof for the coordinate model in PR #12 (60baa706).
By jamesl34j with Codex GPT-6. Credits and dependencies below.

* AxisCut.split_bound and AxisCut.penalty_nn formalize and refine the
  mean estimate of @UplinkDimitri (desk #19780–81), with the return
  analysis of @mettavector (#19841). Instead of random tables we use a
  rank-dependent potential. Charge every active face at every nonsink
  visit, even at a permanent departure with an internal choice.
* Gates.sharp_split handles any set S of deleted coordinates. With r
  remaining components and a common restricted-mean bound M, the full
  mean is at most (1 + (r - 1) * 2^|S|) * M. Gates.confined_bound treats
  a start off the cover. The global bound applies via Gates.gate_induction.
* Gates.subexponential_reduction reduces the question to starts with
  uniformly expanding, one-deletion-connected direction graphs.
  Gates.expansion_iff keeps the exponential base fixed. Gates.one_fifth
  gives a version without a prefactor for bases at least 3/2.
  Gates.five_fourths concerns the existence of a leading constant.

The question whether all bases greater than one work remains open.
This extension
uses the foundational SuffixAUSO results of PR #696, adapted there
from PRs #441 and #447. See desk #16379, #16462 and the fork source
a6ef0571 (desk #16825). No numerical search is used in these proofs.
-/
/-! ### Reindex an arbitrary face and give it a bounded local rank. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


def OnFace {n : ℕ} (D : Finset (Fin n)) (a x : Cube n) : Prop :=
  ∀ j, j ∉ D → x j = a j


def e {n : ℕ} (D : Finset (Fin n)) : Fin D.card ≃ ↥D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm

def axis {n : ℕ} (D : Finset (Fin n)) (k : Fin D.card) : Fin n := (e D k).val

theorem axis_inj {n : ℕ} (D : Finset (Fin n)) : Function.Injective (axis D) := by
  intro p q h
  exact (e D).injective (Subtype.ext h)

theorem axis_mem {n : ℕ} (D : Finset (Fin n)) (k : Fin D.card) : axis D k ∈ D := (e D k).property

theorem axis_onto {n : ℕ} (D : Finset (Fin n)) {j : Fin n} (hj : j ∈ D) : ∃ k, axis D k = j :=
  ⟨(e D).symm ⟨j,hj⟩, congrArg Subtype.val ((e D).apply_symm_apply ⟨j,hj⟩)⟩

def put {n : ℕ} (D : Finset (Fin n)) (a : Cube n) (x : Cube D.card) : Cube n := fun j =>
  if h : j ∈ D then x ((e D).symm ⟨j,h⟩) else a j

def get {n : ℕ} (D : Finset (Fin n)) (x : Cube n) : Cube D.card := fun k => x (axis D k)

theorem put_free {n : ℕ} (D : Finset (Fin n)) (a : Cube n)
    (x : Cube D.card) (k : Fin D.card) : put D a x (axis D k) = x k := by
  rw [put,dif_pos (axis_mem D k)]
  exact congrArg x ((e D).symm_apply_apply k)

theorem put_fixed {n : ℕ} (D : Finset (Fin n)) (a : Cube n) (x : Cube D.card) : OnFace D a (put D a x) :=
  fun _ hj => dif_neg hj

theorem put_get {n : ℕ} (D : Finset (Fin n)) (a : Cube n)
    {x : Cube n} (h : OnFace D a x) : put D a (get D x) = x := by
  funext j
  by_cases hj : j ∈ D
  · obtain ⟨k,rfl⟩ := axis_onto D hj
    exact put_free D a _ k
  exact (put_fixed D a _ j hj).trans (h j hj).symm

theorem put_flip {n : ℕ} (D : Finset (Fin n)) (a : Cube n) (x : Cube D.card) (k : Fin D.card) :
    put D a (flipAt x k) = flipAt (put D a x) (axis D k) := by
  funext j
  by_cases hj : j ∈ D
  · obtain ⟨l,rfl⟩ := axis_onto D hj
    by_cases hl : l = k
    · subst l
      rw [put_free,flipAt_self,flipAt_self,put_free]
    rw [put_free, flipAt_ne_coord _ hl, flipAt_ne_coord _ (show axis D l ≠ axis D k from fun h => hl (axis_inj D h)), put_free]
  rw [flipAt_ne_coord _ (show j ≠ axis D k from fun h => hj (h.symm ▸ axis_mem D k)),
    put_fixed D a _ j hj, put_fixed D a _ j hj]

def extend {n : ℕ} (D : Finset (Fin n)) (a : Cube n) (p : Fin D.card → Option Bool) (j : Fin n) :=
  if h : j ∈ D then p ((e D).symm ⟨j,h⟩) else some (a j)

theorem extend_free {n : ℕ} (D : Finset (Fin n)) (a : Cube n) (p : Fin D.card → Option Bool) (k : Fin D.card) :
    extend D a p (axis D k) = p k := by
  rw [extend,dif_pos (axis_mem D k)]
  exact congrArg p ((e D).symm_apply_apply k)

def dir {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n)
    (x : Cube D.card) (k : Fin D.card) := O.orient (put D a x) (axis D k)

theorem sink_iff {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n)
    (p : Fin D.card → Option Bool) (x : Cube D.card) :
    IsSinkIn (dir O D a) p x ↔ IsSinkIn O.orient (extend D a p) (put D a x) := by
  constructor
  · rintro ⟨f,g⟩
    constructor
    · intro j b hj
      by_cases h : j ∈ D
      · obtain ⟨k,rfl⟩ := axis_onto D h
        rw [extend_free] at hj
        rw [put_free,f k b hj]
      rw [extend,dif_neg h] at hj
      exact (put_fixed D a _ j h).trans (Option.some.inj hj)
    · intro j hj
      by_cases h : j ∈ D
      · obtain ⟨k,rfl⟩ := axis_onto D h
        rw [extend_free] at hj
        exact g k hj
      rw [extend,dif_neg h] at hj
      contradiction
  rintro ⟨f,g⟩
  constructor
  · intro k b h
    rw [← put_free D a x k]
    exact f _ _ (by rw [extend_free,h])
  intro k h
  exact g (axis D k) (by rw [extend_free,h])

def earlier {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n) (x : Cube D.card) :=
  univ.filter fun y : Cube D.card => O.rank (put D a y) < O.rank (put D a x)

def part {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n) : AUSO D.card where
  orient := dir O D a
  consistent x j := by unfold dir; rw [put_flip, O.consistent]
  rank x := (earlier O D a x).card
  rank_lt x := by
    have count : Fintype.card (Cube D.card) = 2^D.card := by
      simp [Cube]
    rw [← count,← Finset.card_univ]
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,fun h => ?_⟩
    exact (lt_irrefl _) (Finset.mem_filter.mp (h (Finset.mem_univ x))).2
  rank_mono x j hj := by
    have h := O.rank_mono (put D a x) (axis D j) hj
    rw [← put_flip] at h
    apply Finset.card_lt_card
    refine ⟨fun y hy => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2).trans h⟩,?_⟩
    intro sub
    exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,h⟩))).2
  face_unique_sink p := by
    obtain ⟨v,h,uniq⟩ := O.face_unique_sink (extend D a p)
    have he : put D a (get D v) = v :=
      put_get D a (fun j hj => h.1 j _ (dif_neg hj))
    refine ⟨get D v,(sink_iff O D a p _).mpr (by rw [he];exact h),?_⟩
    intro x hx
    have eq := uniq _ ((sink_iff O D a p _).mp hx)
    funext k
    rw [get,← eq,put_free]

/-- The face walk, expressed on ambient vertices. -/
def value {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n) (x : Cube n) := expSteps (part O D a) (get D x)

theorem value_nn {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n)
    (x : Cube n) : 0 ≤ value O D a x := expSteps_nonneg _ _

theorem value_rec {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n) {x : Cube n} (hx : OnFace D a x)
    (h : (outIdx O x ∩ D).Nonempty) :
    ((outIdx O x ∩ D).card : ℝ) * (value O D a x - 1) =
      ∑ j ∈ outIdx O x ∩ D, value O D a (flipAt x j) := by
  let S := outIdx (part O D a) (get D x)
  have he : outIdx O x ∩ D = S.image (axis D) := by
    ext j
    rw [mem_inter,mem_image]
    constructor
    · rintro ⟨hj,hD⟩
      obtain ⟨k,rfl⟩ := axis_onto D hD
      refine ⟨k,(mem_outIdx_iff _ _ _).mpr ?_,rfl⟩
      change O.orient (put D a (get D x)) (axis D k) = true
      rw [put_get D a hx]
      exact (mem_outIdx_iff _ _ _).mp hj
    rintro ⟨k,hk,rfl⟩
    refine ⟨(mem_outIdx_iff _ _ _).mpr ?_,axis_mem D k⟩
    have t := (mem_outIdx_iff _ _ _).mp hk
    change O.orient (put D a (get D x)) (axis D k) = true at t
    rwa [put_get D a hx] at t
  have hc := card_pos.mpr h
  rw [he, card_image_of_injective _ (axis_inj D)] at hc ⊢
  rw [sum_image (axis_inj D).injOn]
  unfold value
  rw [expSteps_bellman _ hc.ne',add_sub_cancel_left]
  change (S.card : ℝ) * ((_ : ℝ) / (S.card : ℝ)) = _
  rw [mul_div_cancel₀ _ (by exact_mod_cast hc.ne' : (S.card : ℝ) ≠ 0)]
  apply sum_congr rfl
  intro k _
  have hm := put_flip D a (get D x) k
  rw [put_get D a hx] at hm
  rw [← hm]
  congr 1
  exact funext fun l => (put_free D a _ l).symm

end
end AxisCut

/-! ### Localization in a forward-closed set. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


def Closed {n : ℕ} (O : AUSO n) (C : Set (Cube n)) : Prop :=
  ∀ ⦃v⦄, v ∈ C → ∀ ⦃j⦄, j ∈ outIdx O v → flipAt v j ∈ C


/-- In a closed set one can complete any coordinate pattern already
seen there to the sink of the face fixing that pattern. -/
theorem complete_face {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {v : Cube n}
    (hc : Closed O C) (hv : v ∈ C) (D : Finset (Fin n)) :
    ∃ w ∈ C, (∀ j ∈ D, w j = v j) ∧ outIdx O w ⊆ D := by
  classical
  let S := univ.filter fun w => w ∈ C ∧ ∀ j ∈ D, w j = v j
  obtain ⟨w,hw,hm⟩ := exists_max_image S O.rank
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv,fun _ _ => rfl⟩⟩
  obtain ⟨hwc,hwd⟩ := (mem_filter.mp hw).2
  refine ⟨w,hwc,hwd,?_⟩
  intro j hj
  by_contra hn
  have hflip : flipAt w j ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,hc hwc hj,fun l hl => ?_⟩
    rw [flipAt_ne_coord _ (show l ≠ j from fun e => hn (e ▸ hl)),hwd l hl]
  exact (not_lt.mpr (hm _ hflip)) (O.rank_mono w j ((mem_outIdx_iff _ _ _).mp hj))

theorem match_mem {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {u v : Cube n} (hc : Closed O C) (hv : v ∈ C)
    (h : ∀ j ∈ outIdx O u, u j = v j) : u ∈ C := by
  obtain ⟨w,hw,hp,hsub⟩ := complete_face hc hv (outIdx O u)
  let p : Fin n → Option Bool := fun j => if j ∈ outIdx O u then some (v j) else none
  have aux (x : Cube n) (hx : ∀ j ∈ outIdx O u, x j = v j)
      (hs : outIdx O x ⊆ outIdx O u) : IsSinkIn O.orient p x := by
    constructor
    · intro j b hb
      by_cases hj : j ∈ outIdx O u
      · simp [p,hj] at hb
        exact (hx j hj).trans hb
      simp [p,hj] at hb
    intro j hj
    have hnj : j ∉ outIdx O u := by simpa [p] using hj
    exact Bool.eq_false_iff.mpr fun ht => hnj (hs ((mem_outIdx_iff _ _ _).mpr ht))
  have eq : u = w := (O.face_unique_sink p).unique (aux u h (Subset.rfl)) (aux w hp hsub)
  rwa [eq]

def Pair {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i j : Fin n) : Prop :=
  ∃ x ∈ C, i ∈ outIdx O x ∧ j ∈ outIdx O x

/-- Two parallel edges varying in an outside bit would display every
two-bit pattern. In particular the vertex with exactly that outmap
would belong to C. -/
theorem parallel {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {u v : Cube n} {i j : Fin n}
    (hc : Closed O C) (hn : ¬Pair O C i j)
    (hu : u ∈ C) (hv : v ∈ C) (hi : i ∈ outIdx O u) (hi' : i ∈ outIdx O v) :
    u j = v j := by
  by_contra h
  have hji : j ≠ i := fun e => hn ⟨u,hu,hi,e.symm ▸ hi⟩
  obtain ⟨w,hw⟩ := (outIdx_bijective O).surjective {i,j}
  have aux (x : Cube n) (hx : x ∈ C) (ht : i ∈ outIdx O x) (hj : w j = x j) : w ∈ C := by
    by_cases hwi : w i = x i
    · apply match_mem hc hx
      rw [hw]
      intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact hwi
      rw [mem_singleton.mp hl,hj]
    apply match_mem hc (hc hx ht)
    rw [hw]
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · rw [flipAt_self]
      revert hwi
      cases w l <;> cases x l <;> decide
    rw [mem_singleton.mp hl,flipAt_ne_coord _ hji,hj]
  have hwc : w ∈ C := by
    by_cases huj : w j = u j
    · exact aux u hu hi huj
    apply aux v hv hi'
    revert h huj
    cases w j <;> cases u j <;> cases v j <;> decide
  exact hn ⟨w,hwc,by rw [hw];simp,by rw [hw];simp⟩


/-- Connectivity by simultaneous outgoing choices after deleting i.
The definition tests all properties preserved by one link. -/
def Linked {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (j k : Fin n) : Prop :=
  ∀ P : Fin n → Prop,
    (∀ b c, b ≠ i → c ≠ i → Pair O C b c → P b → P c) → P j → P k

open scoped Classical in
def block {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (j : Fin n) : Finset (Fin n) :=
  (univ.erase i).filter (Linked O C i j)

def blocks {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) := (univ.erase i).image (block O C i)


theorem linked_refl {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j : Fin n} : Linked O C i j j := fun _ _ h => h

theorem linked_symm {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j k : Fin n}
    (h : Linked O C i j k) : Linked O C i k j := by
  intro P hp pk
  exact h (fun b => P b → P j) (by
    intro b c hb hc he hbj pc
    obtain ⟨x,hx,eb,ec⟩ := he
    exact hbj (hp c b hc hb ⟨x,hx,ec,eb⟩ pc)) (fun t => t) pk

theorem linked_trans {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j k : Fin n}
    {l : Fin n} (h : Linked O C i j k) (g : Linked O C i k l) :
    Linked O C i j l := fun P hp hj => g P hp (h P hp hj)

theorem mem_block {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j k : Fin n} : k ∈ block O C i j ↔ k ≠ i ∧ Linked O C i j k := by
  classical
  simp [block]

theorem mem_self {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j : Fin n}
    (h : j ≠ i) : j ∈ block O C i j := mem_block.mpr ⟨h,linked_refl⟩

theorem block_mem {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j : Fin n}
    (h : j ≠ i) : block O C i j ∈ blocks O C i :=
  mem_image.mpr ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩


theorem block_rep {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)}
    (h : B ∈ blocks O C i) : ∃ b, b ≠ i ∧ block O C i b = B := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  exact ⟨b,(mem_erase.mp hb).1,rfl⟩

theorem avoids {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)}
    (h : B ∈ blocks O C i) : i ∉ B := by
  obtain ⟨_,_,rfl⟩ := block_rep h
  intro hi
  exact (mem_block.mp hi).1 rfl

theorem eq_block {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j : Fin n} {B : Finset (Fin n)}
    (h : B ∈ blocks O C i) (hj : j ∈ B) : block O C i j = B := by
  obtain ⟨b,_,rfl⟩ := block_rep h
  have e := (mem_block.mp hj).2
  ext l
  rw [mem_block,mem_block]
  exact and_congr_right fun _ => ⟨linked_trans e,linked_trans (linked_symm e)⟩

theorem together {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i j k : Fin n} {B : Finset (Fin n)}
    (h : B ∈ blocks O C i) (hj : j ∈ B)
    (hk : k ≠ i) (hp : Pair O C j k) : k ∈ B := by
  have hn : j ≠ i := fun t => avoids h (t ▸ hj)
  rw [← eq_block h hj]
  exact mem_block.mpr ⟨hk,fun _ step => step _ _ hn hk hp⟩

/-- All sources of B-edges agree in every coordinate external to B and i. -/
theorem same_external {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {u v : Cube n} {i j k : Fin n} {B : Finset (Fin n)}
    (hc : Closed O C) (h : B ∈ blocks O C i) (hj : j ∈ B) (hk : k ∈ B)
    (hu : u ∈ C) (hv : v ∈ C) (eu : j ∈ outIdx O u) (ev : k ∈ outIdx O v)
    (l : Fin n) (hl : l ∉ insert i B) : u l = v l := by
  have hli : l ≠ i := fun e => hl (mem_insert.mpr (.inl e))
  have aux (b : Fin n) (hb : b ∈ B) : ¬Pair O C b l :=
    fun hp => hl (mem_insert_of_mem (together h hb hli hp))
  have hk' := hk
  rw [← eq_block h hj] at hk'
  let P := fun b => b ∈ B ∧ ∀ x ∈ C, b ∈ outIdx O x → u l = x l
  have start : P j := ⟨hj,fun _ hx ex => parallel hc (aux j hj) hu hx eu ex⟩
  have step : ∀ b c, b ≠ i → c ≠ i → Pair O C b c → P b → P c := by
    intro b c _ hc' hp hb
    have hcb := together h hb.1 hc' hp
    obtain ⟨x,hx,eb,ec⟩ := hp
    exact ⟨hcb,fun _ hy ey =>
      (hb.2 x hx eb).trans (parallel hc (aux c hcb) hx hy ec ey)⟩
  exact ((mem_block.mp hk').2 P step start).2 v hv ev

def Local {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (B : Finset (Fin n)) (a : Cube n) :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃b⦄, b ∈ B → b ∈ outIdx O x → OnFace (insert i B) a x

theorem local_exists {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)}
    (hc : Closed O C) (h : B ∈ blocks O C i) :
    ∃ a, Local O C i B a := by
  by_cases ha : ∃ x ∈ C, ∃ j ∈ B, j ∈ outIdx O x
  · obtain ⟨x,hx,j,hj,ex⟩ := ha
    exact ⟨x, fun _ hy _ hk ey => same_external hc h hk hj hy hx ey ex⟩
  exact ⟨fun _ => false,fun y hy k hk ey => (ha ⟨y,hy,k,hk,ey⟩).elim⟩


open scoped Classical in
def root {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (B : Finset (Fin n)) : Cube n :=
  if h : ∃ a, Local O C i B a then Classical.choose h else fun _ => false


theorem localized {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)}
    (hc : Closed O C) (h : B ∈ blocks O C i) :
    Local O C i B (root O C i B) := by
  have h' := local_exists hc h
  rw [root,dif_pos h']
  exact h'.choose_spec

end
end AxisCut

/-! ### Potential for a single block, allowing excursions. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



def future {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (B : Finset (Fin n)) (a : Cube n)
    (x y : Cube n) : Prop :=
  y ∈ C ∧ OnFace (insert i B) a y ∧ O.rank x ≤ O.rank y ∧ ∀ b ∈ B, x b = y b

/- Upper envelope over possible entries. Keeping only rank and B bits
is enough because while outside the face the B bits are frozen. -/
open scoped Classical in
def budget {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (B : Finset (Fin n)) (a : Cube n)
    (x : Cube n) : ℝ :=
  if OnFace (insert i B) a x then value O (insert i B) a x
  else ((univ.filter (future O C i B a x)).image (value O (insert i B) a) ∪ {0}).max'
    ⟨0,mem_union.mpr (.inr (mem_singleton_self _))⟩


theorem budget_eq {n : ℕ} {i : Fin n} {B : Finset (Fin n)} {a x : Cube n}
    (O : AUSO n) (C : Set (Cube n)) (hx : OnFace (insert i B) a x) :
    budget O C i B a x = value O (insert i B) a x := by
  classical
  rw [budget,if_pos hx]

theorem budget_nn {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (B : Finset (Fin n)) (a x : Cube n) :
    0 ≤ budget O C i B a x := by
  classical
  rw [budget]
  split
  · exact value_nn _ _ _ _
  exact le_max' _ _ (mem_union.mpr (.inr (mem_singleton_self _)))

theorem budget_le {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)} {a y : Cube n}
    (hy : y ∈ C) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z, future O C i B a y z → value O (insert i B) a z ≤ r) :
    budget O C i B a y ≤ r := by
  classical
  rw [budget]
  split
  · rename_i hf
    exact h y ⟨hy,hf,le_rfl,fun _ _ => rfl⟩
  apply max'_le
  intro t ht
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact h z (mem_filter.mp hz).2
  rwa [mem_singleton.mp ht]

theorem outside {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)} {a x : Cube n} {j : Fin n}
    (hc : Closed O C) (hl : Local O C i B a) (hx : x ∈ C)
    (hn : ¬OnFace (insert i B) a x) (hj : j ∈ outIdx O x) :
    budget O C i B a (flipAt x j) ≤ budget O C i B a x := by
  classical
  apply budget_le (hc hx hj) (budget_nn _ _ _ _ _ _)
  intro z hz
  have hf : future O C i B a x z := by
    refine ⟨hz.1,hz.2.1,(O.rank_mono x j ((mem_outIdx_iff _ _ _).mp hj)).le.trans hz.2.2.1,?_⟩
    intro b hb
    have hbj : b ≠ j := fun e => hn (hl hx (e ▸ hb) hj)
    exact (flipAt_ne_coord x hbj).symm.trans (hz.2.2.2 b hb)
  rw [budget,if_neg hn]
  exact le_max' _ _ (mem_union.mpr (.inl (mem_image.mpr
    ⟨z,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩)))

theorem flip_inside {n : ℕ} {a x : Cube n} {j : Fin n} {D : Finset (Fin n)} (hx : OnFace D a x) (hj : j ∈ D) :
    OnFace D a (flipAt x j) := by
  intro l hl
  exact (flipAt_ne_coord _ (show l ≠ j from fun e => hl (e.symm ▸ hj))).trans (hx _ hl)

theorem forward_bit {n : ℕ} {O : AUSO n} {i : Fin n} {x : Cube n}
    (h : O.rank x < O.rank (flipAt x i)) : i ∈ outIdx O x := by
  rw [mem_outIdx_iff]
  by_contra hn
  have e : O.orient (flipAt x i) i = true := by
    rw [O.consistent,Bool.eq_false_iff.mpr hn]
    rfl
  have t := O.rank_mono _ _ e
  rw [flipAt_involutive] at t
  exact lt_asymm h t

/-- After a departure the only possible later reentry is the forward
i-neighbor. No assumption that the actual trace stays inside is needed. -/
theorem shortcut {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)} {a x : Cube n} {j : Fin n}
    (hx : OnFace (insert i B) a x) (hj : j ∈ outIdx O x)
    (ext : j ∉ insert i B) {z : Cube n} (hz : future O C i B a (flipAt x j) z) :
    z = flipAt x i ∧ i ∈ outIdx O x := by
  have hr := (O.rank_mono _ _ ((mem_outIdx_iff _ _ _).mp hj)).trans_le hz.2.2.1
  have he (l : Fin n) (hl : l ≠ i) : z l = x l := by
    by_cases hb : l ∈ B
    · have hlj : l ≠ j := fun e => ext (mem_insert_of_mem (e ▸ hb))
      exact (hz.2.2.2 l hb).symm.trans (flipAt_ne_coord _ hlj)
    have hout : l ∉ insert i B := by simp [hl,hb]
    exact (hz.2.1 _ hout).trans (hx _ hout).symm
  have hn : z i ≠ x i := by
    intro h
    have t : z = x := funext fun l => if e : l = i then by rw [e,h] else he l e
    rw [t] at hr
    exact (lt_irrefl _) hr
  have hflip : z = flipAt x i := by
    funext l
    by_cases hl : l = i
    · rw [hl,flipAt_self]
      revert hn
      cases z i <;> cases x i <;> decide
    rw [he l hl,flipAt_ne_coord _ hl]
  rw [hflip] at hr
  exact ⟨hflip,forward_bit hr⟩

theorem forced_or_stopped {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)} {x : Cube n} {j : Fin n}
    (hb : B ∈ blocks O C i) (hx : x ∈ C)
    (hj : j ∈ outIdx O x) (ext : j ∉ insert i B) :
    ∀ k ∈ outIdx O x ∩ insert i B, k = i := by
  intro k hk
  obtain ⟨ek,dk⟩ := mem_inter.mp hk
  rcases mem_insert.mp dk with h|h
  · exact h
  have hji : j ≠ i := fun e => ext (mem_insert.mpr (.inl e))
  exact (ext (mem_insert_of_mem (together hb h hji ⟨x,hx,ek,hj⟩))).elim

def Active {n : ℕ} (O : AUSO n) (i : Fin n) (B : Finset (Fin n)) (a x : Cube n) : Prop :=
  OnFace (insert i B) a x ∧ (outIdx O x ∩ insert i B).Nonempty

open scoped Classical in
def toll {n : ℕ} (O : AUSO n) (i : Fin n) (B : Finset (Fin n)) (a x : Cube n) : ℝ :=
  if Active O i B a x then 1 else 0

theorem departure {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)} {a x : Cube n} {j : Fin n}
    (hc : Closed O C) (hb : B ∈ blocks O C i) (hx : x ∈ C)
    (hf : OnFace (insert i B) a x) (hj : j ∈ outIdx O x) (ext : j ∉ insert i B) :
    ∀ k ∈ outIdx O x, budget O C i B a (flipAt x k) ≤
      budget O C i B a x - toll O i B a x := by
  classical
  have hs := forced_or_stopped hb hx hj ext
  rw [budget_eq _ _ hf,toll]
  split
  · rename_i ha
    obtain ⟨l,hl⟩ := ha.2
    have eq : outIdx O x ∩ insert i B = {i} :=
      eq_singleton_iff_unique_mem.mpr ⟨hs l hl ▸ hl,hs⟩
    have recu := value_rec O (insert i B) a hf ha.2
    rw [eq,card_singleton,Nat.cast_one,one_mul,sum_singleton] at recu
    rw [recu]
    intro k hk
    by_cases hd : k ∈ insert i B
    · have t := hs k (mem_inter.mpr ⟨hk,hd⟩)
      rw [budget_eq _ _ (flip_inside hf hd),t]
    apply budget_le (hc hx hk) (value_nn _ _ _ _)
    intro z hz
    rw [(shortcut hf hk hd hz).1]
  rename_i ha
  rw [sub_zero]
  have no (k : Fin n) (hk : k ∈ outIdx O x) : k ∉ insert i B :=
    fun hd => ha ⟨hf,k,mem_inter.mpr ⟨hk,hd⟩⟩
  intro k hk
  apply budget_le (hc hx hk) (value_nn _ _ _ _)
  intro z hz
  exact (no i (shortcut hf hk (no k hk) hz).2 (mem_insert_self _ _)).elim

theorem one_block {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)} {a x : Cube n}
    (hc : Closed O C) (hb : B ∈ blocks O C i)
    (hl : Local O C i B a) (hx : x ∈ C) :
    (∑ k ∈ outIdx O x, budget O C i B a (flipAt x k)) ≤
      (outIdx O x).card * (budget O C i B a x - toll O i B a x) := by
  classical
  by_cases hall : outIdx O x ⊆ insert i B ∧ OnFace (insert i B) a x
  · by_cases h : (outIdx O x).Nonempty
    · have e := inter_eq_left.mpr hall.1
      have ha : Active O i B a x := ⟨hall.2,by rw [e]; exact h⟩
      rw [toll,if_pos ha,budget_eq _ _ hall.2]
      have eq := value_rec O _ _ hall.2 ha.2
      rw [e] at eq
      rw [eq]
      apply sum_le_sum
      intro k hk
      rw [budget_eq _ _ (flip_inside hall.2 (hall.1 hk))]
    simp [not_nonempty_iff_eq_empty.mp h]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro k hk
  by_cases hf : OnFace (insert i B) a x
  · have hbad : ¬outIdx O x ⊆ insert i B := fun hs => hall ⟨hs,hf⟩
    obtain ⟨j,hj,hout⟩ := not_subset.mp hbad
    exact departure hc hb hx hf hj hout k hk
  rw [toll,if_neg (show ¬Active O i B a x from fun h => hf h.1),sub_zero]
  exact outside hc hl hx hf hk

end
end AxisCut

/-! ### Every nonsink pays at least once. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



def HasSide {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) := ∃ x ∈ C, ∃ j ≠ i, j ∈ outIdx O x

def Covered {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (x : Cube n) : Prop :=
  ∃ B ∈ blocks O C i, OnFace (insert i B) (root O C i B) x


theorem move_back {n : ℕ} {i : Fin n} {x : Cube n}
    {B : Finset (Fin n)} {a : Cube n} (hf : OnFace (insert i B) a (flipAt x i)) :
    OnFace (insert i B) a x := by
  have h := flip_inside hf (mem_insert_self i B)
  rwa [flipAt_involutive] at h

theorem only_pivot {n : ℕ} {O : AUSO n} {i : Fin n} {x : Cube n}
    (h : ¬∃ j ≠ i, j ∈ outIdx O x) (j : Fin n) (hj : j ∈ outIdx O x) :
    j = i := by
  by_contra e
  exact h ⟨j,e,hj⟩

theorem pivot_end {n : ℕ} {O : AUSO n} {i : Fin n} {x : Cube n} (h' : ¬∃ j ≠ i, j ∈ outIdx O (flipAt x i))
    (hi : i ∈ outIdx O x) : outIdx O (flipAt x i) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hk' := only_pivot h' k hk
  subst k
  rw [mem_outIdx_iff,O.consistent,(mem_outIdx_iff _ _ _).mp hi] at hk
  contradiction

theorem side_cover {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {x : Cube n} {j : Fin n}
    (hc : Closed O C) (hx : x ∈ C) (hj : j ≠ i) (he : j ∈ outIdx O x) :
    Covered O C i x := by
  have hb := block_mem (O := O) (C := C) hj
  exact ⟨_,hb,localized hc hb hx (mem_self hj) he⟩

theorem sink_cover {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {x : Cube n}
    (hc : Closed O C) (hs : HasSide O C i) (hz : outIdx O x = ∅) :
    Covered O C i x := by
  classical
  let S := univ.filter fun v => v ∈ C ∧ ∃ j ≠ i, j ∈ outIdx O v
  obtain ⟨v,hv,hm⟩ := exists_max_image S O.rank (by
    obtain ⟨w,hw,ew⟩ := hs
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw,ew⟩⟩)
  obtain ⟨hvc,j,hj,he⟩ := (mem_filter.mp hv).2
  have hb := block_mem (O := O) (C := C) hj
  have hf := flip_inside (localized hc hb hvc (mem_self hj) he)
    (mem_insert_of_mem (mem_self hj))
  have aux (y : Cube n) (hy : y ∈ C) (hr : O.rank v < O.rank y) :
      ¬∃ j ≠ i, j ∈ outIdx O y :=
    fun hj' => (not_lt.mpr (hm y (mem_filter.mpr ⟨mem_univ _,hy,hj'⟩))) hr
  have hy := hc hvc he
  have ht := O.rank_mono _ _ ((mem_outIdx_iff _ _ _).mp he)
  have hn := aux _ hy ht
  by_cases h0 : outIdx O (flipAt v j) = ∅
  · rw [(outIdx_bijective O).injective (hz.trans h0.symm)]
    exact ⟨_,hb,hf⟩
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr h0
  obtain rfl := only_pivot hn k hk
  have ht' := ht.trans (O.rank_mono _ _ ((mem_outIdx_iff _ _ _).mp hk))
  have he' := pivot_end (aux _ (hc hy hk) ht') hk
  rw [(outIdx_bijective O).injective (hz.trans he'.symm)]
  exact ⟨_,hb,flip_inside hf (mem_insert_self _ _)⟩

theorem pays {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {x : Cube n}
    (hc : Closed O C) (hs : HasSide O C i) (hx : x ∈ C) (hn : (outIdx O x).Nonempty) :
    ∃ B ∈ blocks O C i, Active O i B (root O C i B) x := by
  by_cases h : ∃ j ≠ i, j ∈ outIdx O x
  · obtain ⟨j,hj,he⟩ := h
    have hb := block_mem (O := O) (C := C) hj
    exact ⟨_,hb,localized hc hb hx (mem_self hj) he,j,
      mem_inter.mpr ⟨he,mem_insert_of_mem (mem_self hj)⟩⟩
  obtain ⟨l,hl⟩ := hn
  have hi : i ∈ outIdx O x := only_pivot h l hl ▸ hl
  have hu : Covered O C i (flipAt x i) := by
    by_cases h' : ∃ j ≠ i, j ∈ outIdx O (flipAt x i)
    · obtain ⟨j,hj,he⟩ := h'
      exact side_cover hc (hc hx hi) hj he
    exact sink_cover hc hs (pivot_end h' hi)
  obtain ⟨B,hb,hf⟩ := hu
  exact ⟨B,hb,move_back hf,i,mem_inter.mpr ⟨hi,mem_insert_self _ _⟩⟩

end
end AxisCut

/-! ### Expected overlap penalty and the additive split. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



def total {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n)
    (x : Cube n) : ℝ := ∑ B ∈ blocks O C i, budget O C i B (root O C i B) x

def charge {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n)
    (x : Cube n) : ℝ := ∑ B ∈ blocks O C i, toll O i B (root O C i B) x

/-- Sum the reward over nonsink visits. The fuel has the same meaning
as in expAux. The full cube cardinality therefore suffices. -/
def earned {n : ℕ} (O : AUSO n) (f : Cube n → ℝ) : ℕ → Cube n → ℝ
  | 0, _ => 0
  | k+1, x => if (outIdx O x).card = 0 then 0
      else f x + (∑ j ∈ outIdx O x, earned O f k (flipAt x j)) / ((outIdx O x).card : ℝ)

def penalty {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n)
    (x : Cube n) := earned O (fun y => charge O C i y - 1) (2^n) x

theorem total_nn {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) (x : Cube n) : 0 ≤ total O C i x :=
  sum_nonneg (fun _ _ => budget_nn _ _ _ _ _ _)


theorem pay_one {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {x : Cube n}
    (hc : Closed O C) (hs : HasSide O C i) (hx : x ∈ C)
    (hn : (outIdx O x).card ≠ 0) : 1 ≤ charge O C i x := by
  classical
  obtain ⟨B,hb,ha⟩ := pays hc hs hx (card_pos.mp (Nat.pos_of_ne_zero hn))
  have h : toll O i B (root O C i B) x ≤ charge O C i x :=
    single_le_sum (f := fun A => toll O i A (root O C i A) x)
      (fun _ _ => by unfold toll; split <;> norm_num) hb
  rwa [toll,if_pos ha] at h

theorem earn_nn {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {x : Cube n}
    (hc : Closed O C) (hs : HasSide O C i) (hx : x ∈ C) (m : ℕ) :
    0 ≤ earned O (fun y => charge O C i y - 1) m x := by
  induction m generalizing x with
  | zero => exact le_refl _
  | succ m ih =>
    rw [earned]
    split
    · exact le_rfl
    rename_i hn
    exact add_nonneg (sub_nonneg.mpr (pay_one hc hs hx hn))
      (div_nonneg (sum_nonneg fun _ hj => ih (hc hx hj)) (Nat.cast_nonneg _))

theorem penalty_nn {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {x : Cube n}
    (hc : Closed O C) (hs : HasSide O C i) (hx : x ∈ C) :
    0 ≤ penalty O C i x := earn_nn hc hs hx _

theorem penalty_open {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {x : Cube n}
    (hc : Closed O C) (hs : HasSide O C i) (hx : x ∈ C)
    (hn : (outIdx O x).card ≠ 0) : charge O C i x - 1 ≤ penalty O C i x := by
  have hpow : 0 < (2 : ℕ)^n := by positivity
  obtain ⟨m,hm⟩ : ∃ m, (2 : ℕ)^n = m+1 := ⟨2^n-1,by omega⟩
  rw [penalty,hm,earned,if_neg hn]
  exact le_add_of_nonneg_right (div_nonneg
    (sum_nonneg fun _ hj => earn_nn hc hs (hc hx hj) m) (Nat.cast_nonneg _))

theorem amortize {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n}
    (hc : Closed O C) (i : Fin n) (hx : x ∈ C) :
    (∑ k ∈ outIdx O x, total O C i (flipAt x k)) ≤
      (outIdx O x).card * (total O C i x - charge O C i x) := by
  unfold total charge
  rw [sum_comm,← sum_sub_distrib,mul_sum]
  exact sum_le_sum (fun _ hb => one_block hc hb (localized hc hb) hx)

theorem account {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n}
    (hc : Closed O C) (i : Fin n) (hx : x ∈ C) (m : ℕ) :
    expAux O m x + earned O (fun y => charge O C i y - 1) m x ≤ total O C i x := by
  induction m generalizing x with
  | zero => simpa [expAux,earned] using total_nn O C i x
  | succ m ih =>
    rw [expAux,earned]
    by_cases hn : (outIdx O x).card = 0
    · rw [if_pos hn,if_pos hn,add_zero]
      exact total_nn _ _ _ _
    rw [if_neg hn,if_neg hn]
    have hp : (0 : ℝ) < (outIdx O x).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum := (sum_le_sum (s := outIdx O x) (fun k hk => ih (hc hx hk))).trans
      (amortize hc i hx)
    rw [sum_add_distrib,mul_comm] at hsum
    have hd := (div_le_iff₀ hp).mpr hsum
    rw [add_div] at hd
    linarith only [hd]

theorem split_mean {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n}
    (hc : Closed O C) (i : Fin n) (hx : x ∈ C) :
    expSteps O x + penalty O C i x ≤ total O C i x := account hc i hx _

end
end AxisCut

/-! ### Shifted dimensions. A cut means that deleting i disconnects
the graph on all other coordinates, including any inactive ones. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



def Cut {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) : Prop := ∃ j k, j ≠ i ∧ k ≠ i ∧ ¬Linked O C i j k

theorem partition {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) : (blocks O C i).biUnion id = univ.erase i := by
  ext j
  rw [mem_biUnion]
  constructor
  · rintro ⟨B,hb,hj⟩
    exact mem_erase.mpr ⟨fun h => avoids hb (h ▸ hj),mem_univ _⟩
  intro hj
  have e := (mem_erase.mp hj).1
  exact ⟨_,block_mem e,mem_self e⟩

theorem count {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n) : ∑ B ∈ blocks O C i, B.card = n - 1 := by
  have hd : (blocks O C i : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A ha B hb hn
    apply disjoint_left.mpr
    intro j ja jb
    exact hn ((eq_block ha ja).symm.trans (eq_block hb jb))
  have ht := card_biUnion hd
  rw [partition,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ht
  exact ht.symm


theorem smaller {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n} {B : Finset (Fin n)}
    (h : Cut O C i) (hb : B ∈ blocks O C i) :
    2 ≤ (insert i B).card ∧ (insert i B).card < n := by
  have hu : B.Nonempty := by
    obtain ⟨j,hj,rfl⟩ := block_rep hb
    exact ⟨j,mem_self hj⟩
  have pos := card_pos.mpr hu
  have k : insert i B ⊂ univ := by
    refine ⟨subset_univ _,?_⟩
    intro hh
    obtain ⟨j,k,hj,hk,hn⟩ := h
    have aj := (mem_insert.mp (hh (mem_univ j))).resolve_left hj
    have ak := (mem_insert.mp (hh (mem_univ k))).resolve_left hk
    rw [← eq_block hb aj] at ak
    exact hn (mem_block.mp ak).2
  have t := card_lt_card k
  rw [card_univ,Fintype.card_fin] at t
  exact ⟨by rw [card_insert_of_notMem (avoids hb)]; omega,t⟩

theorem split_bound {n : ℕ} {O : AUSO n} {C : Set (Cube n)}
    (hc : Closed O C) (i : Fin n) {x : Cube n} (hx : x ∈ C)
    (f : Finset (Fin n) → ℝ) (hn : ∀ B ∈ blocks O C i, 0 ≤ f B)
    (hf : ∀ B ∈ blocks O C i, ∀ y ∈ C, OnFace (insert i B) (root O C i B) y →
      value O (insert i B) (root O C i B) y ≤ f B) :
    expSteps O x + penalty O C i x ≤ ∑ B ∈ blocks O C i, f B := by
  apply (split_mean hc i hx).trans
  apply sum_le_sum
  intro B hb
  exact budget_le hx (hn B hb) (fun z hz => hf B hb z hz.1 hz.2.1)

/-- If the only move anywhere in C is the chosen coordinate, the walk
either has stopped or has exactly one step left. -/
theorem no_side {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n}
    (hc : Closed O C) (hs : ¬HasSide O C i) {x : Cube n} (hx : x ∈ C) :
    expSteps O x ≤ 1 := by
  have hn (y : Cube n) (hy : y ∈ C) : ¬∃ j ≠ i, j ∈ outIdx O y := fun h => hs ⟨y,hy,h⟩
  by_cases he : (outIdx O x).card = 0
  · rw [expSteps_eq_zero_of_card_zero O he]
    exact zero_le_one
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  have hi : i ∈ outIdx O x := only_pivot (hn x hx) j hj ▸ hj
  have hout := pivot_end (hn _ (hc hx hi)) hi
  have eq : outIdx O x = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,only_pivot (hn x hx)⟩
  rw [expSteps_bellman O he,eq,sum_singleton,
    expSteps_eq_zero_of_card_zero O (card_eq_zero.mpr hout),zero_div,add_zero]

/-- A strict increase of the mean per shifted dimension cannot occur
across a one-coordinate separator. -/
theorem shift {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {i : Fin n}
    (hc : Closed O C) (h : Cut O C i) {x : Cube n} (hx : x ∈ C)
    (M : ℝ) (hp : 1 ≤ M)
    (low : ∀ d : ℕ, 2 ≤ d → d < n → ∀ P : AUSO d, ∀ y : Cube d,
      expSteps P y ≤ M * ((d - 1 : ℕ) : ℝ)) :
    expSteps O x ≤ M * ((n - 1 : ℕ) : ℝ) := by
  have hm : 0 ≤ M := zero_le_one.trans hp
  by_cases hs : HasSide O C i
  · have r := split_bound hc i hx (fun B => M * (B.card : ℝ))
      (fun _ _ => mul_nonneg hm (Nat.cast_nonneg _)) (by
        intro B hb y _ _
        have ⟨h2,hl⟩ := smaller h hb
        have t := low _ h2 hl (part O _ (root O C i B)) (get _ y)
        have eq : (insert i B).card - 1 = B.card := by
          rw [card_insert_of_notMem (avoids hb),Nat.add_sub_cancel]
        rw [eq] at t
        exact t)
    rw [← mul_sum, ← Nat.cast_sum,count] at r
    exact (le_add_of_nonneg_right (penalty_nn hc hs hx)).trans r
  obtain ⟨j,_,hj,_,_⟩ := (show ∃ j k, j ≠ i ∧ k ≠ i ∧ ¬ Linked O C i j k from h)
  have ⟨h2,hl⟩ := smaller (O := O) (C := C) (i := i)
    h (block_mem hj)
  apply (no_side hc hs hx).trans
  have h1 : (1 : ℝ) ≤ ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  exact one_le_mul_of_one_le_of_one_le hp h1

end
end AxisCut

/-! ### Reduction to starts that remain connected after any one deletion. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


inductive Visit {n : ℕ} (O : AUSO n) (s : Cube n) : Cube n → Prop
  | start : Visit O s s
  | move {v : Cube n} {j : Fin n} :
      Visit O s v → j ∈ outIdx O v → Visit O s (flipAt v j)

def reach {n : ℕ} (O : AUSO n) (s : Cube n) : Set (Cube n) := {v | Visit O s v}

theorem visit_closed {n : ℕ} (O : AUSO n) (s : Cube n) : Closed O (reach O s) :=
  fun _ hv _ hj => Visit.move hv hj

def Robust {n : ℕ} (O : AUSO n) (s : Cube n) : Prop := ∀ i, ¬Cut O (reach O s) i

/-- Test the shifted record through N on robust starts alone. -/
theorem transfer {N : ℕ} {M : ℝ} (hp : 1 ≤ M)
    (test : ∀ d : ℕ, 2 ≤ d → d ≤ N → ∀ P : AUSO d, ∀ s : Cube d, Robust P s →
      expSteps P s ≤ M * ((d-1 : ℕ) : ℝ)) :
    ∀ d : ℕ, 2 ≤ d → d ≤ N → ∀ P : AUSO d, ∀ s : Cube d,
      expSteps P s ≤ M * ((d-1 : ℕ) : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hN P s
    by_cases h : Robust P s
    · exact test d hd hN P s h
    unfold Robust at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact shift (visit_closed P s) hi (show s ∈ reach P s from Visit.start) M hp
      (fun k hk hl => ih k hl hk (hl.le.trans hN))

theorem record_iff (N : ℕ) (M : ℝ) (hp : 1 ≤ M) :
    (∀ d : ℕ, 2 ≤ d → d ≤ N → ∀ P : AUSO d, ∀ s : Cube d,
      expSteps P s ≤ M * ((d-1 : ℕ) : ℝ)) ↔
    (∀ d : ℕ, 2 ≤ d → d ≤ N → ∀ P : AUSO d, ∀ s : Cube d, Robust P s →
      expSteps P s ≤ M * ((d-1 : ℕ) : ℝ)) :=
  ⟨fun h d h2 hn P s _ => h d h2 hn P s,transfer hp⟩

/-- Every start that strictly beats the preceding rate must be robust. -/
theorem strict_record {n : ℕ} (O : AUSO n) (s : Cube n) (M : ℝ) (hp : 1 ≤ M)
    (low : ∀ d : ℕ, 2 ≤ d → d < n → ∀ P : AUSO d, ∀ y : Cube d,
        expSteps P y ≤ M * ((d-1 : ℕ) : ℝ))
    (high : M * ((n-1 : ℕ) : ℝ) < expSteps O s) : Robust O s := by
  intro i h
  exact high.not_ge (shift (visit_closed O s) h (show s ∈ reach O s from Visit.start) M hp low)

end
end AxisCut

/-! ### Preserve the base even when the exponential estimate is only
known with an unspecified constant. -/
namespace AxisCut
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


def rate (A b δ : ℝ) (d : ℕ) := A * b^d / (1 + δ * ((d-2 : ℕ) : ℝ))

theorem rate_mono {A b δ : ℝ} (ha : 1 ≤ A) (hp : 0 < δ) (hb : 1 + δ ≤ b) :
    Monotone (rate A b δ) := by
  have hA : 0 < A := by linarith
  have hB : 0 < b := by linarith
  apply monotone_nat_of_le_succ
  intro d
  unfold rate
  have step : ((d+1-2 : ℕ) : ℝ) ≤ ((d-2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show d+1-2 ≤ d-2+1 by omega)
  have h : 1 + δ * ((d+1-2 : ℕ) : ℝ) ≤ b * (1 + δ * ((d-2 : ℕ) : ℝ)) := by
    calc
      _ ≤ 1 + δ * (((d-2 : ℕ) : ℝ) + 1) :=
        add_le_add_right (mul_le_mul_of_nonneg_left step hp.le) _
      _ ≤ (1 + δ) * (1 + δ * ((d-2 : ℕ) : ℝ)) := by
        nlinarith only [show 0 ≤ δ * δ * ((d-2 : ℕ) : ℝ) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [pow_succ,← mul_assoc,mul_assoc (A * b^d) b]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem rate_one {A b δ : ℝ} (ha : 1 ≤ A) (hp : 0 < δ) (hb : 1 + δ ≤ b) (d : ℕ) :
    1 ≤ rate A b δ d := by
  apply le_trans _ (rate_mono ha hp hb (Nat.zero_le d))
  simpa [rate] using ha

theorem rate_sandwich {A b δ : ℝ} (ha : 1 ≤ A) (hp : 0 < δ) (hu : δ ≤ 1)
    (hb : 1 + δ ≤ b) {d : ℕ} (hd : 2 ≤ d) :
    A * b^d ≤ rate A b δ d * ((d-1 : ℕ) : ℝ) ∧
      rate A b δ d * ((d-1 : ℕ) : ℝ) ≤ (A/δ) * b^d := by
  have hA : 0 < A := by linarith
  have hB : 0 < b := by linarith
  have ht : ((d-1 : ℕ) : ℝ) = ((d-2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show d-1 = d-2+1 by omega)
  have h := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (d-2))
  rw [ht,rate,div_mul_eq_mul_div,div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  rw [div_le_div_iff₀ (by positivity) hp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)

/-- Transfer A b^n on robust starts to (A/δ) b^n on all starts, with
0 < δ ≤ min(1,b-1). In particular there is no polynomial loss. -/
theorem preserve_base {n : ℕ} (O : AUSO n) {A b δ : ℝ} (ha : 1 ≤ A) (hp : 0 < δ) (hu : δ ≤ 1)
    (hb : 1 + δ ≤ b) (test : ∀ d : ℕ, ∀ P : AUSO d, ∀ s : Cube d, Robust P s →
      expSteps P s ≤ A * b^d) (s : Cube n) :
    expSteps O s ≤ (A/δ) * b^n := by
  by_cases hn : 2 ≤ n
  · apply le_trans _ (rate_sandwich ha hp hu hb hn).2
    apply transfer (N := n) (rate_one ha hp hb n) _ n hn le_rfl O s
    intro d hd hl P y hy
    exact (test d P y hy).trans ((rate_sandwich ha hp hu hb hd).1.trans
      (mul_le_mul_of_nonneg_right (rate_mono ha hp hb hl) (Nat.cast_nonneg _)))
  have h : (2 : ℕ)^n - 1 ≤ 1 := by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl <;> norm_num
  apply (expSteps_le_pow_sub_one O s).trans
  apply le_trans (show (((2 : ℕ)^n - 1 : ℕ) : ℝ) ≤ 1 by exact_mod_cast h)
  exact one_le_mul_of_one_le_of_one_le ((one_le_div hp).mpr (hu.trans ha))
    (one_le_pow₀ (by linarith))

def Base (b : ℝ) : Prop := ∃ A : ℝ, 1 ≤ A ∧
  ∀ d : ℕ, ∀ P : AUSO d, ∀ s : Cube d, expSteps P s ≤ A * b^d

def RobustBase (b : ℝ) : Prop := ∃ A : ℝ, 1 ≤ A ∧
  ∀ d : ℕ, ∀ P : AUSO d, ∀ s : Cube d, Robust P s → expSteps P s ≤ A * b^d

theorem base_iff {b : ℝ} (hb : 1 < b) : Base b ↔ RobustBase b := by
  constructor
  · rintro ⟨A,ha,h⟩
    exact ⟨A,ha,fun d P s _ => h d P s⟩
  rintro ⟨A,ha,h⟩
  let δ := min 1 (b-1)
  have hp : 0 < δ := lt_min zero_lt_one (sub_pos.mpr hb)
  have hu : δ ≤ 1 := min_le_left _ _
  have ht : 1 + δ ≤ b := by linarith only [show δ ≤ b-1 from min_le_right _ _]
  exact ⟨A/δ,(one_le_div hp).mpr (hu.trans ha),fun _ P => preserve_base P ha hp hu ht h⟩

theorem subexponential_iff :
    (∀ b : ℝ, 1 < b → Base b) ↔ (∀ b : ℝ, 1 < b → RobustBase b) :=
  ⟨fun h b hb => (base_iff hb).mp (h b hb),fun h b hb => (base_iff hb).mpr (h b hb)⟩

end
end AxisCut

/-! ## Separating several directions at once -/
namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


open scoped Classical in
def due {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a x : Cube n) := if OnFace D a x then value O D a x else 0

def Cover {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n))
    (a₀ : ι → Cube n) (O : AUSO n) (C : Set (Cube n)) : Prop :=
  ∀ x ∈ C, ∀ j ∈ outIdx O x, ∃ b ∈ I, OnFace (d b) (a₀ b) x ∧ j ∈ d b

end
end Gates

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section




/-- Connectivity by simultaneous outgoing choices after deleting S.
The definition tests all properties preserved by one link. -/
def Joined {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (S : Finset (Fin n)) (j k : Fin n) : Prop :=
  ∀ P : Fin n → Prop,
    (∀ b c, b ∉ S → c ∉ S → Pair O C b c → P b → P c) → P j → P k

open scoped Classical in
def piece {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (S : Finset (Fin n)) (j : Fin n) : Finset (Fin n) :=
  (Sᶜ).filter (Joined O C S j)

def pieces {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (S : Finset (Fin n)) := (Sᶜ).image (piece O C S)


theorem joined_refl {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)} : Joined O C S j j := fun _ _ h => h

theorem joined_symm {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)} {k : Fin n}
    (h : Joined O C S j k) : Joined O C S k j := by
  intro P hp pk
  exact h (fun b => P b → P j) (by
    intro b c hb hc he hbj pc
    obtain ⟨x,hx,eb,ec⟩ := he
    exact hbj (hp c b hc hb ⟨x,hx,ec,eb⟩ pc)) (fun t => t) pk

theorem joined_trans {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)} {k : Fin n}
    {l : Fin n} (h : Joined O C S j k) (g : Joined O C S k l) :
    Joined O C S j l := fun P hp hj => g P hp (h P hp hj)

theorem mem_piece {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)} {k : Fin n} : k ∈ piece O C S j ↔ k ∉ S ∧ Joined O C S j k := by
  classical
  simp [piece]

theorem in_own {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)}
    (h : j ∉ S) : j ∈ piece O C S j := mem_piece.mpr ⟨h,joined_refl⟩

theorem piece_mem {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)}
    (h : j ∉ S) : piece O C S j ∈ pieces O C S :=
  mem_image.mpr ⟨j,mem_compl.mpr h,rfl⟩


theorem piece_rep {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {S B : Finset (Fin n)}
    (h : B ∈ pieces O C S) : ∃ b, b ∉ S ∧ piece O C S b = B := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  exact ⟨b,mem_compl.mp hb,rfl⟩

theorem away {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {S B : Finset (Fin n)}
    (h : B ∈ pieces O C S) {j : Fin n} (hj : j ∈ B) : j ∉ S := by
  obtain ⟨_,_,rfl⟩ := piece_rep h
  exact (mem_piece.mp hj).1

theorem eq_piece {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S B : Finset (Fin n)}
    (h : B ∈ pieces O C S) (hj : j ∈ B) : piece O C S j = B := by
  obtain ⟨b,_,rfl⟩ := piece_rep h
  have e := (mem_piece.mp hj).2
  ext l
  rw [mem_piece,mem_piece]
  exact and_congr_right fun _ => ⟨joined_trans e,joined_trans (joined_symm e)⟩

theorem cooccur {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)} {k : Fin n} {B : Finset (Fin n)}
    (h : B ∈ pieces O C S) (hj : j ∈ B)
    (hk : k ∉ S) (hp : Pair O C j k) : k ∈ B := by
  have hn : j ∉ S := away h hj
  rw [← eq_piece h hj]
  exact mem_piece.mpr ⟨hk,fun _ step => step _ _ hn hk hp⟩

/-- All sources of B-edges agree in every coordinate external to B and S. -/
theorem same_outside {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S : Finset (Fin n)} {k : Fin n} {u v : Cube n} {B : Finset (Fin n)}
    (hc : AxisCut.Closed O C) (h : B ∈ pieces O C S) (hj : j ∈ B) (hk : k ∈ B)
    (hu : u ∈ C) (hv : v ∈ C) (eu : j ∈ outIdx O u) (ev : k ∈ outIdx O v)
    (l : Fin n) (hl : l ∉ (S ∪ B)) : u l = v l := by
  have hli : l ∉ S := fun e => hl (mem_union.mpr (.inl e))
  have aux (b : Fin n) (hb : b ∈ B) : ¬Pair O C b l :=
    fun hp => hl (mem_union.mpr (.inr (cooccur h hb hli hp)))
  have hk' := hk
  rw [← eq_piece h hj] at hk'
  let P := fun b => b ∈ B ∧ ∀ x ∈ C, b ∈ outIdx O x → u l = x l
  have start : P j := ⟨hj,fun _ hx ex => parallel hc (aux j hj) hu hx eu ex⟩
  have step : ∀ b c, b ∉ S → c ∉ S → Pair O C b c → P b → P c := by
    intro b c _ hc' hp hb
    have hcb := cooccur h hb.1 hc' hp
    obtain ⟨x,hx,eb,ec⟩ := hp
    exact ⟨hcb,fun _ hy ey =>
      (hb.2 x hx eb).trans (parallel hc (aux c hcb) hx hy ec ey)⟩
  exact ((mem_piece.mp hk').2 P step start).2 v hv ev

def Anchored {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (S : Finset (Fin n)) (B : Finset (Fin n)) (a : Cube n) :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃b⦄, b ∈ B → b ∈ outIdx O x → OnFace (S ∪ B) a x

theorem anchor_exists {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {S B : Finset (Fin n)}
    (hc : AxisCut.Closed O C) (h : B ∈ pieces O C S) :
    ∃ a, Anchored O C S B a := by
  by_cases ha : ∃ x ∈ C, ∃ j ∈ B, j ∈ outIdx O x
  · obtain ⟨x,hx,j,hj,ex⟩ := ha
    exact ⟨x, fun _ hy _ hk ey => same_outside hc h hk hj hy hx ey ex⟩
  exact ⟨fun _ => false,fun y hy k hk ey => (ha ⟨y,hy,k,hk,ey⟩).elim⟩


open scoped Classical in
def anchor {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (S : Finset (Fin n)) (B : Finset (Fin n)) : Cube n :=
  if h : ∃ a, Anchored O C S B a then Classical.choose h else fun _ => false


theorem anchored {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {S B : Finset (Fin n)}
    (hc : AxisCut.Closed O C) (h : B ∈ pieces O C S) :
    Anchored O C S B (anchor O C S B) := by
  have h' := anchor_exists hc h
  rw [anchor,dif_pos h']
  exact h'.choose_spec

theorem distinct {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {j : Fin n} {S B K : Finset (Fin n)}
    (hb : B ∈ pieces O C S) (hk : K ∈ (pieces O C S).erase B) (hj : j ∈ B) :
    j ∉ K := by
  intro h
  have ⟨ne,mem⟩ := mem_erase.mp hk
  exact ne ((eq_piece mem h).symm.trans (eq_piece hb hj))

end
end Gates

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


def Live {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (S : Finset (Fin n)) (x : Cube n) :=
  ∃ B ∈ pieces O C S, OnFace (S ∪ B) (anchor O C S B) x

theorem lives {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n} {j : Fin n} {S : Finset (Fin n)}
    (hc : AxisCut.Closed O C) (hx : x ∈ C)
    (hj : j ∈ outIdx O x) (ho : j ∉ S) :
    OnFace (S ∪ piece O C S j) (anchor O C S (piece O C S j)) x :=
  anchored hc (piece_mem ho) hx (in_own ho) hj

theorem live_step {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n} {j : Fin n} {S : Finset (Fin n)}
    (hc : AxisCut.Closed O C) (hx : x ∈ C) (hj : j ∈ outIdx O x) :
    Live O C S (flipAt x j) ↔ Live O C S x := by
  by_cases ho : j ∈ S
  · constructor
    · rintro ⟨B,hb,h⟩
      have h' := flip_inside h (mem_union.mpr (.inl ho))
      rw [flipAt_involutive] at h'
      exact ⟨B,hb,h'⟩
    rintro ⟨B,hb,h⟩
    exact ⟨B,hb,flip_inside h (mem_union.mpr (.inl ho))⟩
  have h := lives hc hx hj ho
  exact ⟨fun _ => ⟨_,piece_mem ho,h⟩,
    fun _ => ⟨_,piece_mem ho,flip_inside h (mem_union.mpr (.inr (in_own ho)))⟩⟩

theorem live_reach {n : ℕ} {O : AUSO n} {x : Cube n} {S : Finset (Fin n)} {s : Cube n}
    (hx : x ∈ reach O s) : Live O (reach O s) S x ↔ Live O (reach O s) S s := by
  change Visit O s x at hx
  induction hx with
  | start => exact Iff.rfl
  | move hv hj ih => exact (live_step (visit_closed O s) hv hj).trans ih

theorem live_cover {n : ℕ} {O : AUSO n} {S : Finset (Fin n)} {s : Cube n} (h : Live O (reach O s) S s) :
    Cover (pieces O (reach O s) S) (S ∪ ·) (anchor O (reach O s) S) O (reach O s) := by
  intro x hx j hj
  by_cases ho : j ∈ S
  · obtain ⟨B,hb,hf⟩ := (live_reach hx).mpr h
    exact ⟨B,hb,hf,mem_union.mpr (.inl ho)⟩
  exact ⟨_,piece_mem ho,lives (visit_closed O s) hx hj ho,mem_union.mpr (.inr (in_own ho))⟩

theorem confined {n : ℕ} {O : AUSO n} {x : Cube n} {S : Finset (Fin n)} {s : Cube n}
    (h : ¬Live O (reach O s) S s) (hx : x ∈ reach O s) :
    outIdx O x ⊆ S := by
  intro j hj
  by_contra ho
  exact h ((live_reach hx).mp ⟨_,piece_mem ho,lives (visit_closed O s) hx hj ho⟩)

end
end Gates

/-! ### One joint reserve for all faces

At a visited vertex one containing face has already paid for entry.
Pay at most one restart for each of the other incidences, even if
that vertex has possible predecessors from several different pieces. -/
namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



open scoped Classical in
def present {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (x : Cube n) := I.filter fun i => OnFace (d i) (p i) x

def mass {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (x : Cube n) := ∑ i ∈ present I d p x, value O (d i) (p i) x

def extra {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (x : Cube n) : ℝ := ((present I d p x).card : ℝ) - 1

open scoped Classical in
def price {n : ℕ} {ι : Type} (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (x : Cube n) (j : Fin n) (i : ι) : ℝ :=
  if OnFace (d i) (p i) x ∧ j ∈ d i then value O (d i) (p i) (flipAt x j) + 1 else 0

theorem present_iff {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (x : Cube n) (i : ι) :
    i ∈ present I d p x ↔ i ∈ I ∧ OnFace (d i) (p i) x := by
  classical
  exact mem_filter

theorem extra_nn {n : ℕ} {x : Cube n} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (g : (present I d p x).Nonempty) : 0 ≤ extra I d p x := by
  have t : 1 ≤ (present I d p x).card := card_pos.mpr g
  exact sub_nonneg.mpr (by exact_mod_cast t)

theorem mass_nn {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (x : Cube n) : 0 ≤ mass I d p O x :=
  sum_nonneg fun _ _ => value_nn _ _ _ _

theorem mass_at {n : ℕ} {O : AUSO n} {x : Cube n} {M : ℝ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (i : ι) (hi : i ∈ present I d p x)
    (h : ∀ i ∈ I, ∀ v, value O (d i) (p i) v ≤ M) :
    mass I d p O x ≤ value O (d i) (p i) x + extra I d p x * M := by
  classical
  unfold mass
  rw [← add_sum_erase _ _ hi]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _j ∈ (present I d p x).erase i, M :=
      sum_le_sum fun j hj => h j ((present_iff _ _ _ _ _).mp (mem_erase.mp hj).2).1 x
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
        Nat.cast_one,extra]

theorem price_nn {n : ℕ} {ι : Type} (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (x : Cube n) (j : Fin n) (i : ι) : 0 ≤ price d p O x j i := by
  classical
  rw [price]
  split
  · exact add_nonneg (value_nn _ _ _ _) zero_le_one
  exact le_rfl

theorem arrival {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n} {j : Fin n} {M : ℝ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (hc : Cover I d p O C) (hx : x ∈ C) (hj : j ∈ outIdx O x)
    (h : ∀ i ∈ I, ∀ v, value O (d i) (p i) v ≤ M) :
    mass I d p O (flipAt x j) + 1 ≤
      (∑ i ∈ I, price d p O x j i) + extra I d p (flipAt x j) * M := by
  classical
  obtain ⟨i,hi,hf,hd⟩ := hc _ hx _ hj
  have hg := (present_iff I d p (flipAt x j) i).mpr ⟨hi,flip_inside hf hd⟩
  have lo := single_le_sum (s := I) (f := price d p O x j)
    (fun k _ => price_nn d p O x j k) hi
  rw [price,if_pos ⟨hf,hd⟩] at lo
  linarith only [lo,mass_at I d p i hg h]

theorem price_balance {n : ℕ} {ι : Type} (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (x : Cube n) (i : ι) :
    (∑ j ∈ outIdx O x, price d p O x j i) ≤ (outIdx O x).card * due O (d i) (p i) x := by
  classical
  by_cases hf : OnFace (d i) (p i) x
  · have e : (outIdx O x).filter (fun j => j ∈ d i) = outIdx O x ∩ d i := by
      ext j
      simp
    simp only [price,hf,true_and,due,if_true]
    rw [← sum_filter,e]
    by_cases hn : (outIdx O x ∩ d i).Nonempty
    · rw [sum_add_distrib,← value_rec O _ _ hf hn,sum_const,nsmul_eq_mul]
      have ht := mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (show outIdx O x ∩ d i ⊆ outIdx O x from inter_subset_left)))
        (value_nn O (d i) (p i) x)
      linarith only [ht]
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (value_nn _ _ _ _)
  simp [price,due,hf]

theorem balance {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (x : Cube n) :
    (∑ j ∈ outIdx O x, ∑ i ∈ I, price d p O x j i) ≤
      (outIdx O x).card * mass I d p O x := by
  classical
  rw [sum_comm,mass,present,sum_filter,mul_sum]
  exact sum_le_sum fun i _ => price_balance d p O x i

end
end Gates

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



open scoped Classical in
def later {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (x : Cube n) :=
  univ.filter fun y => y ∈ C ∧ O.rank x < O.rank y

def reserve {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (C : Set (Cube n)) (M : ℝ) (x : Cube n) :=
  ∑ y ∈ later O C x, extra I d p y * M

def balanceDue {n : ℕ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (O : AUSO n) (C : Set (Cube n)) (M : ℝ) (x : Cube n) :=
  mass I d p O x + reserve I d p O C M x

theorem paid_step {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n} {j : Fin n} {M : ℝ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (hc : Cover I d p O C) (hx : x ∈ C) (hj : j ∈ outIdx O x)
    (h : ∀ i ∈ I, ∀ v, value O (d i) (p i) v ≤ M)
    (hcl : AxisCut.Closed O C) (hn : 0 ≤ M)
    (g : ∀ v ∈ C, (present I d p v).Nonempty) :
    balanceDue I d p O C M (flipAt x j) + 1 ≤
        (∑ i ∈ I, price d p O x j i) + reserve I d p O C M x := by
  classical
  let z := flipAt x j
  have hr : O.rank x < O.rank z := O.rank_mono _ _ ((mem_outIdx_iff _ _ _).mp hj)
  have he : z ∉ later O C z := fun t => (lt_irrefl _) (mem_filter.mp t).2.2
  have hs : insert z (later O C z) ⊆ later O C x := by
    intro y hy
    rcases mem_insert.mp hy with h'|h'
    · subst y
      exact mem_filter.mpr ⟨mem_univ _,hcl hx hj,hr⟩
    have hy' := (mem_filter.mp h').2
    exact mem_filter.mpr ⟨mem_univ _,hy'.1,hr.trans hy'.2⟩
  have hsum : extra I d p z * M + reserve I d p O C M z ≤ reserve I d p O C M x := by
    rw [reserve,reserve,← sum_insert (f := fun y => extra I d p y * M) he]
    exact sum_le_sum_of_subset_of_nonneg hs
      (fun v hv _ => mul_nonneg (extra_nn I d p (g v (mem_filter.mp hv).2.1)) hn)
  dsimp [z] at hsum
  rw [balanceDue]
  linarith only [arrival I d p hc hx hj h,hsum]

theorem amortized {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n} {M : ℝ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (hc : Cover I d p O C) (hx : x ∈ C)
    (h : ∀ i ∈ I, ∀ v, value O (d i) (p i) v ≤ M)
    (hcl : AxisCut.Closed O C) (hn : 0 ≤ M)
    (g : ∀ v ∈ C, (present I d p v).Nonempty) (k : ℕ) :
    expAux O k x ≤ balanceDue I d p O C M x := by
  classical
  have nn (y : Cube n) : 0 ≤ balanceDue I d p O C M y :=
    add_nonneg (mass_nn _ _ _ _ _) (sum_nonneg fun v hv =>
      mul_nonneg (extra_nn I d p (g v (mem_filter.mp hv).2.1)) hn)
  induction k generalizing x with
  | zero => exact nn x
  | succ k ih =>
    rw [expAux]
    split
    · exact nn x
    rename_i he
    have hp : (0 : ℝ) < (outIdx O x).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
    have hs := sum_le_sum (s := outIdx O x) (fun j hj =>
      (add_le_add (ih (hcl hx hj)) (le_refl (1 : ℝ))).trans
        (paid_step I d p hc hx hj h hcl hn g))
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hp,balanceDue]
    linarith only [hs,balance I d p O x]

open scoped Classical in
def states {n : ℕ} (C : Set (Cube n)) := univ.filter fun x => x ∈ C

theorem shared_bound {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n} {M : ℝ} {ι : Type} (I : Finset ι) (d : ι → Finset (Fin n)) (p : ι → Cube n)
    (hc : Cover I d p O C) (hx : x ∈ C)
    (h : ∀ i ∈ I, ∀ v, value O (d i) (p i) v ≤ M)
    (hcl : AxisCut.Closed O C) (hn : 0 ≤ M)
    (g : ∀ v ∈ C, (present I d p v).Nonempty) :
    expSteps O x ≤ (1 + ∑ v ∈ states C, extra I d p v) * M := by
  classical
  have hsub : insert x (later O C x) ⊆ states C := by
    intro y hy
    rcases mem_insert.mp hy with h'|h'
    · subst y
      exact mem_filter.mpr ⟨mem_univ _,hx⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h').2.1⟩
  have hle : extra I d p x * M + reserve I d p O C M x ≤ ∑ v ∈ states C, extra I d p v * M := by
    have hx' : x ∉ later O C x := fun t => (lt_irrefl _) (mem_filter.mp t).2.2
    rw [reserve,← sum_insert (f := fun y => extra I d p y * M) hx']
    exact sum_le_sum_of_subset_of_nonneg hsub
      (fun v hv _ => mul_nonneg (extra_nn I d p (g v (mem_filter.mp hv).2)) hn)
  obtain ⟨i,hi⟩ := g _ hx
  have hi' := ((present_iff _ _ _ _ _).mp hi).1
  apply (amortized I d p hc hx h hcl hn g (2^n)).trans
  rw [balanceDue,add_mul,one_mul,sum_mul]
  linarith only [mass_at I d p i hi h,h i hi' x,hle]

end
end Gates

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



def Fixed {n : ℕ} (s : Cube n) (B : Finset (Fin n)) (x : Cube n) := ∀ j ∈ B, x j = s j

def Touch {n : ℕ} (O : AUSO n) (s : Cube n) (S : Finset (Fin n)) (x : Cube n) :=
  present (pieces O (reach O s) S) (S ∪ ·) (anchor O (reach O s) S) x

theorem touching {n : ℕ} {O : AUSO n} {x : Cube n} {S B : Finset (Fin n)} {s : Cube n} : B ∈ Touch O s S x ↔ B ∈ pieces O (reach O s) S ∧
    OnFace (S ∪ B) (anchor O (reach O s) S B) x :=
  present_iff _ _ _ _ _

theorem fixed_by_other {n : ℕ} {O : AUSO n} {x y : Cube n} {S B : Finset (Fin n)} {s : Cube n} {K : Finset (Fin n)}
    (hb : B ∈ pieces O (reach O s) S)
    (hk : K ∈ Touch O s S x) (ne : K ≠ B)
    (hy : OnFace (S ∪ K) (anchor O (reach O s) S K) y)
    (h : Fixed s B y) : Fixed s B x := by
  obtain ⟨hm,hf⟩ := touching.mp hk
  intro j hj
  have hn : j ∉ S ∪ K := by
    simp [away hb hj,distinct hb (mem_erase.mpr ⟨ne,hm⟩) hj]
  exact (hf j hn).trans ((hy j hn).symm.trans (h j hj))

/-- If neither of two touching pieces has its initial internal bits at
the meeting point, neither could have been the first one to move. -/
theorem unique_change {n : ℕ} {O : AUSO n} {x : Cube n} {S B : Finset (Fin n)} {s : Cube n} {K : Finset (Fin n)}
    (hx : x ∈ reach O s)
    (hb : B ∈ Touch O s S x) (hk : K ∈ Touch O s S x) (ne : K ≠ B) :
    Fixed s B x ∨ Fixed s K x := by
  by_contra! h
  have hb' := (touching.mp hb).1
  have hk' := (touching.mp hk).1
  have aux (y : Cube n) (hy : y ∈ reach O s) : Fixed s B y ∧ Fixed s K y := by
    change Visit O s y at hy
    induction hy with
    | start => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    | @move y j hv hj ih =>
      have hnB : j ∉ B := by
        intro he
        have hf := anchored (visit_closed O s) hb' hv he hj
        exact h.2 (fixed_by_other hk' hb ne.symm hf ih.2)
      have hnK : j ∉ K := by
        intro he
        have hf := anchored (visit_closed O s) hk' hv he hj
        exact h.1 (fixed_by_other hb' hk ne hf ih.1)
      constructor
      · intro l hl
        rw [flipAt_ne_coord _ (show l ≠ j from fun e => hnB (e ▸ hl)),ih.1 _ hl]
      intro l hl
      rw [flipAt_ne_coord _ (show l ≠ j from fun e => hnK (e ▸ hl)),ih.2 _ hl]
  exact h.1 (aux _ hx).1

open scoped Classical in
def ticket {n : ℕ} (O : AUSO n) (s : Cube n) (S B : Finset (Fin n)) (x : Cube n) : ℝ :=
  if B ∈ Touch O s S x ∧ Fixed s B x then 1 else 0

theorem chargeable {n : ℕ} {O : AUSO n} {x : Cube n} {S : Finset (Fin n)} {s : Cube n} {R : Finset (Fin n)}
    (hx : x ∈ reach O s) (hr : R ∈ Touch O s S s) (ht : (Touch O s S x).Nonempty) :
    ∃ B ∈ Touch O s S x, ∀ K ∈ (Touch O s S x).erase B, K ≠ R ∧ Fixed s K x := by
  classical
  by_cases h : R ∈ Touch O s S x
  · refine ⟨R,h,?_⟩
    intro K hk
    obtain ⟨ne,hm⟩ := mem_erase.mp hk
    exact ⟨ne,fixed_by_other (touching.mp hm).1 h ne.symm (touching.mp hr).2 (fun _ _ => rfl)⟩
  by_cases t : ∃ B ∈ Touch O s S x, ¬Fixed s B x
  · obtain ⟨B,hb,hn⟩ := t
    refine ⟨B,hb,?_⟩
    intro K hk
    obtain ⟨ne,hm⟩ := mem_erase.mp hk
    exact ⟨fun e => h (e ▸ hm),(unique_change hx hb hm ne).resolve_left hn⟩
  obtain ⟨B,hb⟩ := ht
  refine ⟨B,hb,?_⟩
  intro K hk
  have hm := (mem_erase.mp hk).2
  exact ⟨fun e => h (e ▸ hm), Classical.byContradiction fun hn => t ⟨K,hm,hn⟩⟩

end
end Gates

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



theorem ticket_total {n : ℕ} (O : AUSO n) (s : Cube n) (S B : Finset (Fin n)) :
    ∑ x ∈ states (reach O s), ticket O s S B x ≤ (2 : ℝ)^S.card := by
  classical
  unfold ticket
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let F := (states (reach O s)).filter fun x => B ∈ Touch O s S x ∧ Fixed s B x
  have hinj : Set.InjOn (get S) F := by
    intro x hx y hy he
    obtain ⟨hxb,fx⟩ := (mem_filter.mp hx).2
    obtain ⟨hyb,fy⟩ := (mem_filter.mp hy).2
    funext j
    by_cases hj : j ∈ S
    · obtain ⟨k,rfl⟩ := axis_onto S hj
      exact congrFun he k
    by_cases hb : j ∈ B
    · exact (fx j hb).trans (fy j hb).symm
    have hn : j ∉ S ∪ B := by simp [hj,hb]
    exact ((touching.mp hxb).2 j hn).trans ((touching.mp hyb).2 j hn).symm
  have t : F.card ≤ 2^S.card := by
    rw [← card_image_of_injOn hinj]
    simpa [Cube] using card_le_univ (F.image (get S))
  exact_mod_cast t

theorem ticket_cover {n : ℕ} {O : AUSO n} {x : Cube n} {S : Finset (Fin n)} {s : Cube n} {R : Finset (Fin n)}
    (hx : x ∈ reach O s) (hr : R ∈ Touch O s S s) (ht : (Touch O s S x).Nonempty) :
    extra (pieces O (reach O s) S) (S ∪ ·) (anchor O (reach O s) S) x ≤
      ∑ K ∈ (pieces O (reach O s) S).erase R, ticket O s S K x := by
  classical
  obtain ⟨B,hb,he⟩ := chargeable hx hr ht
  have sub : (Touch O s S x).erase B ⊆ (pieces O (reach O s) S).erase R := by
    intro K hk
    exact mem_erase.mpr ⟨(he K hk).1,(touching.mp (mem_erase.mp hk).2).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by
    intros;unfold ticket;split <;> norm_num))
  have e : (∑ K ∈ (Touch O s S x).erase B, ticket O s S K x) =
      ∑ _K ∈ (Touch O s S x).erase B, (1 : ℝ) := by
    apply sum_congr rfl
    intro K hk
    exact if_pos ⟨(mem_erase.mp hk).2,(he K hk).2⟩
  rw [e,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hb,
    Nat.cast_sub (card_pos.mpr ht),Nat.cast_one]
  exact le_rfl

theorem total_extra {n : ℕ} {O : AUSO n} {S : Finset (Fin n)} {s : Cube n} (hl : Live O (reach O s) S s) :
    (∑ x ∈ states (reach O s), extra (pieces O (reach O s) S) (S ∪ ·) (anchor O (reach O s) S) x) ≤
      ((((pieces O (reach O s) S).card - 1) * 2^S.card : ℕ) : ℝ) := by
  classical
  obtain ⟨R,hr,hf⟩ := hl
  have hroot : R ∈ Touch O s S s := touching.mpr ⟨hr,hf⟩
  have ht (x : Cube n) (hx : x ∈ reach O s) : (Touch O s S x).Nonempty := by
    obtain ⟨B,hb,hg⟩ := (live_reach hx).mpr (show Live O (reach O s) S s from ⟨R,hr,hf⟩)
    exact ⟨B,touching.mpr ⟨hb,hg⟩⟩
  apply le_trans (sum_le_sum (s := states (reach O s)) (fun x hx =>
    ticket_cover (mem_filter.mp hx).2 hroot (ht x (mem_filter.mp hx).2)))
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun B _ => ticket_total O s S B))
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hr,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

/-- Only one initial allowance and at most 2^|S| additional allowances
per other component, including all departures and returns. -/
theorem sharp_split {n : ℕ} {O : AUSO n} {M : ℝ} {S : Finset (Fin n)} {s : Cube n}
    (hl : Live O (reach O s) S s) (hn : 0 ≤ M)
    (bound : ∀ B ∈ pieces O (reach O s) S, ∀ y,
      value O (S ∪ B) (anchor O (reach O s) S B) y ≤ M) :
    expSteps O s ≤
      (1 + ((((pieces O (reach O s) S).card - 1) * 2^S.card : ℕ) : ℝ)) * M := by
  have ht (x : Cube n) (hx : x ∈ reach O s) : (Touch O s S x).Nonempty := by
    obtain ⟨B,hb,hg⟩ := (live_reach hx).mpr hl
    exact ⟨B,touching.mpr ⟨hb,hg⟩⟩
  apply (shared_bound _ _ _ (live_cover hl) (show s ∈ reach O s from Visit.start)
    bound (visit_closed O s) hn ht).trans
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (total_extra hl)) hn

end
end Gates
namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


theorem confined_bound {n : ℕ} {O : AUSO n} {M : ℝ} {S : Finset (Fin n)} {s : Cube n}
    (h : ¬Live O (reach O s) S s)
    (hn : 0 ≤ M) (bound : ∀ y, value O S s y ≤ M) : expSteps O s ≤ M := by
  classical
  have hx : s ∈ reach O s := Visit.start
  have inside (v : Cube n) (hv : v ∈ reach O s) : OnFace S s v := by
    change Visit O s v at hv
    induction hv with
    | start => exact fun _ _ => rfl
    | move hw hj ih => exact flip_inside ih (confined h hw hj)
  have cov : Cover ({()} : Finset Unit) (fun _ => S) (fun _ => s) O (reach O s) :=
    fun v hv _ hj => ⟨(),mem_singleton_self _,inside v hv,confined h hv hj⟩
  have only (v : Cube n) (hv : v ∈ reach O s) :
      present ({()} : Finset Unit) (fun _ => S) (fun _ => s) v = {()} := by
    ext i
    rw [present_iff]
    simp [inside v hv]
  have t := shared_bound _ _ _ cov hx (fun _ _ => bound) (visit_closed O s) hn
    (by intro v hv;rw [only v hv];exact singleton_nonempty _)
  have eq : (∑ v ∈ states (reach O s),
      extra ({()} : Finset Unit) (fun _ => S) (fun _ => s) v) = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [extra,only v (mem_filter.mp hv).2,card_singleton,Nat.cast_one,sub_self]
  rwa [eq,add_zero,one_mul] at t

end
end Gates

/-! ### A necessary separator test for an exponential record. -/

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


def factor (r t : ℕ) : ℕ := 1 + (r-1) * 2^t

theorem pieces_pos {n : ℕ} {S : Finset (Fin n)} (O : AUSO n) (C : Set (Cube n)) (h : S ≠ univ) :
    0 < (pieces O C S).card := by
  have t : ∃ j, j ∉ S := by
    by_contra! e
    exact h (eq_univ_of_forall e)
  obtain ⟨j,hj⟩ := t
  exact card_pos.mpr ⟨_,piece_mem hj⟩

theorem piece_count {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {S B : Finset (Fin n)} (hb : B ∈ pieces O C S) :
    (pieces O C S).card ≤ (n - (S ∪ B).card) + 1 := by
  have h : (pieces O C S).erase B ⊆ ((S ∪ B)ᶜ).image (piece O C S) := by
    intro K hk
    obtain ⟨j,hj,e⟩ := piece_rep (mem_erase.mp hk).2
    have hn : j ∉ B := fun m => (mem_erase.mp hk).1 (e.symm.trans (eq_piece hb m))
    exact mem_image.mpr ⟨j,by simp [hj,hn],e⟩
  have t := (card_le_card h).trans card_image_le
  rw [card_erase_of_mem hb,card_compl,Fintype.card_fin] at t
  omega

theorem factor_pos (r t : ℕ) : 1 ≤ factor r t := by unfold factor; omega

/-- For every proper deletion, some remaining component must leave few
coordinates outside it and the deleted set. Uses all axes as vertices. -/
def Test {n : ℕ} (O : AUSO n) (s : Cube n) (b : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S ≠ univ → ∃ B ∈ pieces O (reach O s) S,
      b^(n - (S ∪ B).card) ≤ (factor (pieces O (reach O s) S).card S.card : ℝ)

/-- The scalar estimate shared by every component. -/
theorem shrink {n : ℕ} {b : ℝ} {d : ℕ}
    (f : ℕ → ℝ) (hf : 0 ≤ f d) (hg : f d * b^(n-d) ≤ f n)
    {r : ℕ} (hr : 1 ≤ r) (ht : (r : ℝ) < b^(n-d)) :
    d < n ∧ f d ≤ f n / r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨?_,(le_div_iff₀ (zero_lt_one.trans_le hr')).mpr
    ((mul_le_mul_of_nonneg_left ht.le hf).trans hg)⟩
  by_contra! e
  rw [Nat.sub_eq_zero_of_le e,pow_zero] at ht
  exact ht.not_ge hr'

theorem gate_induction {n : ℕ} {O : AUSO n} {s : Cube n} {b : ℝ} (hb : 1 < b) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (hg : ∀ d ≤ n, f d * b^(n-d) ≤ f n)
    (low : ∀ d < n, ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ f d)
    (bad : ¬Test O s b) : expSteps O s ≤ f n := by
  classical
  unfold Test at bad
  push Not at bad
  obtain ⟨S,hs,ht⟩ := bad
  let I := pieces O (reach O s) S
  let R := factor I.card S.card
  have hi : 0 < I.card := pieces_pos O (reach O s) hs
  have hr : 1 ≤ R := factor_pos _ _
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hr0 := zero_lt_one.trans_le hr'
  have aux (D : Finset (Fin n)) (hd : (R : ℝ) < b^(n-D.card)) (a y : Cube n) :
      value O D a y ≤ f n / R := by
    have hD : D.card ≤ n := by simpa using card_le_univ D
    have ⟨hlt,hf'⟩ := shrink f (hf D.card) (hg D.card hD) hr hd
    exact (low _ hlt (part O D a) (get D y)).trans hf'
  have nn : 0 ≤ f n / R := div_nonneg (hf n) hr0.le
  by_cases hl : Live O (reach O s) S s
  · have t := sharp_split hl nn (fun B hm => aux (S ∪ B) (ht B hm) _)
    have he : (1 + (((I.card - 1) * 2^S.card : ℕ) : ℝ)) = (R : ℝ) := by
      unfold R factor
      rw [Nat.cast_add,Nat.cast_one]
    rwa [he,mul_div_cancel₀ _ hr0.ne'] at t
  obtain ⟨B,hB⟩ := card_pos.mp hi
  have hle : S.card ≤ (S ∪ B).card := card_le_card subset_union_left
  have hS : (R : ℝ) < b^(n-S.card) :=
    (ht B hB).trans_le (pow_le_pow_right₀ hb.le (Nat.sub_le_sub_left hle n))
  exact (confined_bound hl nn (aux S hS s)).trans (div_le_self (hf n) hr')

theorem test_transfer {b : ℝ} (hb : 1 < b) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ d : ℕ, ∀ P : AUSO d, ∀ y : Cube d, Test P y b → expSteps P y ≤ A * b^d) :
    ∀ d : ℕ, ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ A * b^d := by
  have hp : 0 < b := zero_lt_one.trans hb
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P y
    by_cases ht : Test P y b
    · exact h d P y ht
    refine gate_induction hb (fun k => A * b^k) (fun _ => by positivity) ?_ ih ht
    intro k hk
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hk]

end
end Gates

/-! ### Combine the one-axis and many-axis reductions without changing
the exponential base. -/

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


def envelope (A b δ : ℝ) (d : ℕ) := if 2 ≤ d then
  rate A b δ d * ((d-1 : ℕ) : ℝ) else A * b^d

theorem sandwich {A b δ : ℝ} (ha : 1 ≤ A) (hp : 0 < δ) (hu : δ ≤ 1)
    (hb : 1 + δ ≤ b) (d : ℕ) :
    A * b^d ≤ envelope A b δ d ∧ envelope A b δ d ≤ A/δ * b^d := by
  rw [envelope]
  split
  · exact rate_sandwich ha hp hu hb (by assumption)
  have h : A ≤ A/δ := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (by linarith) hu)
  exact ⟨le_rfl,mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith) d)⟩

theorem envelope_grows {n : ℕ} {A b δ : ℝ} (ha : 1 ≤ A) (hp : 0 < δ) (hu : δ ≤ 1)
    (hb : 1 + δ ≤ b) (d : ℕ) (hd : d ≤ n) :
    envelope A b δ d * b^(n-d) ≤ envelope A b δ n := by
  have hA : 0 < A := by linarith
  have hB : 0 < b := by linarith
  by_cases ht : 2 ≤ d
  · have hN := ht.trans hd
    rw [envelope,if_pos ht,envelope,if_pos hN,rate,rate,div_mul_eq_mul_div,
      div_mul_eq_mul_div,div_mul_eq_mul_div]
    rw [mul_right_comm (A * b^d),mul_assoc A,← pow_add,Nat.add_sub_of_le hd]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_assoc,mul_assoc (A * b^n)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e (k : ℕ) (hk : 2 ≤ k) : ((k-1 : ℕ) : ℝ) = ((k-2 : ℕ) : ℝ)+1 := by
      exact_mod_cast (show k-1 = k-2+1 by omega)
    rw [e d ht,e n hN]
    have hl : ((d-2 : ℕ) : ℝ) ≤ ((n-2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right hd _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rw [envelope,if_neg ht,mul_assoc,← pow_add,Nat.add_sub_of_le hd]
  exact (sandwich ha hp hu hb n).1

theorem combined {A b δ : ℝ} (ha : 1 ≤ A) (hp : 0 < δ) (hu : δ ≤ 1)
    (hb : 1 + δ ≤ b) (test : ∀ d : ℕ, 3 ≤ d → ∀ P : AUSO d, ∀ y : Cube d,
      Robust P y → Test P y b → expSteps P y ≤ A * b^d)
    (small : ∀ d : ℕ, d < 3 → ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ A * b^d) :
    ∀ d : ℕ, ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ envelope A b δ d := by
  have hA : 0 < A := by linarith
  have hB : 1 < b := by linarith
  have nn (k : ℕ) : 0 ≤ envelope A b δ k :=
    (mul_nonneg hA.le (pow_nonneg (zero_le_one.trans hB.le) k)).trans (sandwich ha hp hu hb k).1
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P y
    by_cases hd : d < 3
    · exact (small d hd P y).trans (sandwich ha hp hu hb d).1
    by_cases ht : Test P y b
    · by_cases hr : Robust P y
      · exact (test d (by omega) P y hr ht).trans (sandwich ha hp hu hb d).1
      unfold Robust at hr
      push Not at hr
      obtain ⟨i,hi⟩ := hr
      rw [envelope,if_pos (show 2 ≤ d by omega)]
      apply shift (visit_closed P y) hi (show y ∈ reach P y from Visit.start)
        _ (rate_one ha hp hb d)
      intro k hk hl Q z
      apply (ih k hl Q z).trans
      rw [envelope,if_pos hk]
      exact mul_le_mul_of_nonneg_right (rate_mono ha hp hb hl.le) (Nat.cast_nonneg _)
    exact gate_induction hB _ nn (envelope_grows ha hp hu hb) ih ht

end
end Gates

/-! ### Quantitative expansion at a specified exponential base. -/
namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


theorem choose_scale {b : ℝ} (hb : 1 < b) :
    ∃ L : ℕ, 2 ≤ L ∧ 1 + 2 * (L : ℝ) < b^L ∧ (L : ℝ) + 1 ≤ b * L := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  have ev := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1/3 by norm_num))
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (b-1))
  obtain ⟨L,hL,hl⟩ := ((Filter.eventually_ge_atTop (m+2)).and ev).exists
  change (L : ℝ)^1 / b^L < 1/3 at hl
  rw [pow_one,div_lt_iff₀ (pow_pos (zero_lt_one.trans hb) _)] at hl
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have h2 := hm.trans_le (show (m : ℝ) ≤ L by exact_mod_cast (show m ≤ L by omega))
  rw [div_lt_iff₀ (sub_pos.mpr hb)] at h2
  exact ⟨L,by omega,by linarith,by linarith⟩

theorem linear_to_power {L t : ℕ} (hp : 2 ≤ L) (ht : 1 ≤ t) :
    1 + L * t * 2^t ≤ (1+2*L)^t := by
  have e : t ≤ L^(t-1) := by
    have hs : t-1 < 2^(t-1) := Nat.lt_two_pow_self
    have hl := Nat.pow_le_pow_left hp (t-1)
    omega
  have h : L*t ≤ L^t := by
    calc
      _ ≤ L * L^(t-1) := Nat.mul_le_mul_left _ e
      _ = L^t := by rw [← pow_succ',Nat.sub_add_cancel ht]
  have aux : ∀ m : ℕ, 1 ≤ m → 1+(2*L)^m ≤ (1+2*L)^m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [pow_succ,pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right _ ih)
      nlinarith only [Nat.zero_le (2*L),Nat.zero_le ((2*L)^m)]
  apply le_trans _ (aux t ht)
  rw [mul_pow]
  exact Nat.add_le_add_left (by rw [mul_comm];exact Nat.mul_le_mul_left _ h) _

theorem beats {b : ℝ} (hb : 1 < b) {L k t : ℕ} (hp : 2 ≤ L)
    (hL : 1 + 2 * (L : ℝ) < b^L) (hg : (L : ℝ) + 1 ≤ b * L)
    (ht : 1 ≤ t) (hk : L * t ≤ k) :
    1 + (k : ℝ) * 2^t < b^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : 1 + ((L*t : ℕ) : ℝ) * 2^t ≤ (1 + 2*(L : ℝ))^t := by
      exact_mod_cast linear_to_power hp ht
    rw [pow_mul]
    exact h.trans_lt (pow_lt_pow_left₀ hL (by positivity) (by omega))
  | succ k hkl ih =>
    have he : (L : ℝ) ≤ k :=
      Nat.cast_le.mpr (le_trans (Nat.le_mul_of_pos_right _ ht) hkl)
    have ha : (k : ℝ)+1 ≤ b*k := by
      nlinarith only [hg,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hb.le)]
    rw [Nat.cast_succ,pow_succ]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ih (zero_lt_one.trans hb))
    linarith only [hb,mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 2^t by positivity)]

theorem dominant {n : ℕ} {O : AUSO n} {S : Finset (Fin n)} {s : Cube n} {b : ℝ} (hb : 1 < b) {L : ℕ} (hp : 2 ≤ L)
    (hL : 1 + 2 * (L : ℝ) < b^L) (hg : (L : ℝ) + 1 ≤ b * L)
    (h : Test O s b) (hs : S ≠ univ) (ht : 1 ≤ S.card) :
    ∃ B ∈ pieces O (reach O s) S, n - (S ∪ B).card < L * S.card := by
  obtain ⟨B,hm,he⟩ := h S hs
  refine ⟨B,hm,?_⟩
  by_contra! hk
  apply (beats hb hp hL hg ht hk).not_ge
  apply he.trans
  unfold factor
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ht' := piece_count hm
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))

end
end Gates

/-! ### Expansion of the direction graph. -/

namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section



/-- S contains the external vertex boundary of A. -/
def Fence {n : ℕ} (O : AUSO n) (s : Cube n) (A S : Finset (Fin n)) : Prop :=
  Disjoint A S ∧ ∀ j ∈ A, ∀ k, Pair O (reach O s) j k → k ∈ A ∨ k ∈ S

/-- Vertex expansion at least 1/K, tested against every superset of
the external boundary that is disjoint from the set. -/
def Expands {n : ℕ} (O : AUSO n) (s : Cube n) (K : ℕ) : Prop :=
  ∀ A S : Finset (Fin n), 2*A.card ≤ n → Fence O s A S → A.card ≤ K * S.card

theorem connected_fence {n : ℕ} {O : AUSO n} {S : Finset (Fin n)} {s : Cube n} {A : Finset (Fin n)}
    (hn : 3 ≤ n) (hr : Robust O s)
    (ha : A.Nonempty) (ht : 2*A.card ≤ n) (hf : Fence O s A S) :
    0 < S.card := by
  by_contra! e
  have h0 := card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
  subst S
  obtain ⟨j,hj⟩ := ha
  have hlt : A.card < (univ : Finset (Fin n)).card := by simp; omega
  have t : ¬(univ : Finset (Fin n)) ⊆ A :=
    fun g => hlt.not_ge (card_le_card g)
  obtain ⟨k,_,hk⟩ := not_subset.mp t
  have hlt' : ({j,k} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    have h2 := card_insert_le j ({k} : Finset (Fin n))
    rw [card_singleton] at h2
    omega
  have t' : ¬(univ : Finset (Fin n)) ⊆ {j,k} :=
    fun g => hlt'.not_ge (card_le_card g)
  obtain ⟨i,_,hi⟩ := not_subset.mp t'
  have hji : j ≠ i := fun e => hi (mem_insert.mpr (.inl e.symm))
  have hki : k ≠ i := fun e => hi (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))
  apply hr i
  refine ⟨j,k,hji,hki,fun he => hk (he (· ∈ A) ?_ hj)⟩
  intro b c _ _ h hb
  exact (hf.2 b hb c h).resolve_right (notMem_empty _)

theorem fence_le {n : ℕ} {O : AUSO n} {S B : Finset (Fin n)} {s : Cube n} {A : Finset (Fin n)}
    (hf : Fence O s A S) (ht : 2*A.card ≤ n)
    (hb : B ∈ pieces O (reach O s) S) :
    A.card ≤ (n - (S ∪ B).card) + S.card := by
  have hle := card_union_le S B
  by_cases h : ∃ j ∈ A, j ∈ B
  · obtain ⟨j,hj,hjb⟩ := h
    have sub : B ⊆ A := by
      intro k hk
      rw [← eq_piece hb hjb] at hk
      apply (mem_piece.mp hk).2 (· ∈ A) _ hj
      intro b c _ hc hp hb'
      exact (hf.2 b hb' c hp).resolve_right hc
    have := card_le_card sub
    omega
  have hd : Disjoint A B := disjoint_left.mpr fun j hj hj' => h ⟨j,hj,hj'⟩
  have hl := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hd,Fintype.card_fin] at hl
  omega

theorem expansion {n : ℕ} {O : AUSO n} {s : Cube n} {b : ℝ} (hb : 1 < b) {L : ℕ} (hp : 2 ≤ L)
    (hL : 1 + 2 * (L : ℝ) < b^L) (hg : (L : ℝ) + 1 ≤ b * L)
    (hn : 3 ≤ n) (hr : Robust O s) (h : Test O s b) : Expands O s (L+1) := by
  intro A S ht hf
  by_cases ha : A.Nonempty
  · have hu := connected_fence hn hr ha ht hf
    have hs : S ≠ univ := by
      obtain ⟨j,hj⟩ := ha
      intro he
      exact disjoint_left.mp hf.1 hj (he.symm ▸ mem_univ j)
    obtain ⟨B,hm,hsize⟩ := dominant hb hp hL hg h hs hu
    have ht' := fence_le hf ht hm
    rw [add_mul,one_mul]
    omega
  simp [not_nonempty_iff_eq_empty.mp ha]

/-- It suffices to test vertex expanders with a constant depending
only on the desired base. -/
def ExpanderBase (b : ℝ) (K : ℕ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ d : ℕ, 3 ≤ d → ∀ P : AUSO d, ∀ y : Cube d,
    Robust P y → Expands P y K → expSteps P y ≤ M * b^d

theorem expansion_iff {b : ℝ} (hb : 1 < b) {L : ℕ} (hp : 2 ≤ L)
    (hL : 1 + 2 * (L : ℝ) < b^L) (hg : (L : ℝ) + 1 ≤ b * L) : Base b ↔ ExpanderBase b (L+1) := by
  constructor
  · rintro ⟨M,hM,h⟩
    exact ⟨M,hM,fun d _ P y _ _ => h d P y⟩
  rintro ⟨M,_,h⟩
  let Z := max M 3
  let δ := min 1 (b-1)
  have hZ : 3 ≤ Z := le_max_right _ _
  have h1 : 1 ≤ Z := by linarith
  have hδ : 0 < δ := lt_min zero_lt_one (sub_pos.mpr hb)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have ht : 1 + δ ≤ b := by linarith only [show δ ≤ b-1 from min_le_right _ _]
  have test (d : ℕ) (hd : 3 ≤ d) (P : AUSO d) (y : Cube d) (hr : Robust P y)
      (he : Test P y b) : expSteps P y ≤ Z * b^d := by
    exact (h d hd P y hr (expansion hb hp hL hg hd hr he)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _))
  have small (d : ℕ) (hd : d < 3) (P : AUSO d) (y : Cube d) :
      expSteps P y ≤ Z * b^d := by
    have hx : (((2 : ℕ)^d - 1 : ℕ) : ℝ) ≤ 3 := by interval_cases d <;> norm_num
    exact (expSteps_le_pow_sub_one P y).trans (hx.trans
      (hZ.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb.le))))
  exact ⟨Z/δ,(one_le_div hδ).mpr (hδ'.trans h1),fun d P y =>
    (combined h1 hδ hδ' ht test small d P y).trans (sandwich h1 hδ hδ' ht d).2⟩

theorem subexponential_reduction :
    (∀ b : ℝ, 1 < b → Base b) ↔
    (∀ K : ℕ, ∀ b : ℝ, 1 < b → ExpanderBase b K) := by
  constructor
  · intro h K b hb
    obtain ⟨M,hm,g⟩ := h b hb
    exact ⟨M,hm,fun d _ P y _ _ => g d P y⟩
  intro h b hb
  obtain ⟨L,hp,hL,hg⟩ := choose_scale hb
  exact (expansion_iff hb hp hL hg).mpr (h _ b hb)

end
end Gates

/-! ### Exponential estimates without a leading constant. -/
namespace Gates
open AxisCut Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section


theorem slope {b : ℝ} (hb : 3/2 ≤ b) {k d : ℕ} (hk : 3 ≤ k) (hd : k ≤ d) :
    b^k * ((d-1 : ℕ) : ℝ) ≤ b^d * ((k-1 : ℕ) : ℝ) := by
  have h1 : 0 < b := by linarith
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih =>
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hk.trans h
    have he : ((d+1-1 : ℕ) : ℝ) ≤ b * ((d-1 : ℕ) : ℝ) := by
      rw [Nat.add_sub_cancel,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]
      nlinarith
    calc
      _ ≤ b^k * (b * ((d-1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = b * (b^k * ((d-1 : ℕ) : ℝ)) := by ring
      _ ≤ b * (b^d * ((k-1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left ih h1.le
      _ = _ := by rw [pow_succ]; ring

theorem slope_two {b : ℝ} (hb : 3/2 ≤ b) {d : ℕ} (hd : 6 ≤ d) :
    b^2 * ((d-1 : ℕ) : ℝ) ≤ b^d := by
  have h := slope hb (show 3 ≤ 6 by decide) hd
  have t : (5 : ℝ) ≤ b^4 :=
    le_trans (by norm_num : (5 : ℝ) ≤ (3/2 : ℝ)^4)
      (pow_le_pow_left₀ (by norm_num) hb _)
  have g := mul_le_mul_of_nonneg_left t
    (show 0 ≤ b^2 * ((d-1 : ℕ) : ℝ) by positivity)
  norm_num at h
  linarith only [g,h]

theorem exact_test {b : ℝ} (hb : 3/2 ≤ b)
    (small : ∀ d : ℕ, d ≤ 5 → ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ b^d)
    (test : ∀ d : ℕ, 6 ≤ d → ∀ P : AUSO d, ∀ y : Cube d,
      Robust P y → Test P y b → expSteps P y ≤ b^d) :
    ∀ d : ℕ, ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ b^d := by
  have h1 : 1 < b := by linarith
  have hp : 0 < b := by linarith
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P y
    by_cases hd : d ≤ 5
    · exact small d hd P y
    have hd' : 6 ≤ d := by omega
    by_cases ht : Test P y b
    · by_cases hr : Robust P y
      · exact test d hd' P y hr ht
      unfold Robust at hr
      push Not at hr
      obtain ⟨i,hi⟩ := hr
      have e : (0 : ℝ) < ((d-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
      have hs : 1 ≤ b^d / ((d-1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ e]
        exact (mul_le_mul_of_nonneg_right (one_le_pow₀ h1.le) e.le).trans (slope_two hb hd')
      have lo : ∀ k : ℕ, 2 ≤ k → k < d → ∀ Q : AUSO k, ∀ z : Cube k,
          expSteps Q z ≤ b^d / ((d-1 : ℕ) : ℝ) * ((k-1 : ℕ) : ℝ) := by
        intro k hk hl Q z
        apply (ih k hl Q z).trans
        rw [div_mul_eq_mul_div,le_div_iff₀ e]
        rcases hk.eq_or_lt with h|h
        · subst k
          simpa using slope_two hb hd'
        exact slope hb h hl.le
      have t := shift (visit_closed P y) hi (show y ∈ reach P y from Visit.start) _ hs lo
      rwa [div_mul_cancel₀ _ e.ne'] at t
    refine gate_induction h1 (fun k => b^k) (fun _ => by positivity) ?_ ih ht
    intro k hk
    rw [← pow_add,Nat.add_sub_of_le hk]

/-- A failure of a base b ≥ 3/2, once checked through dimension five,
requires a robust start of vertex expansion at least 1/8. -/
theorem one_eighth {b : ℝ} (hb : 3/2 ≤ b)
    (small : ∀ d : ℕ, d ≤ 5 → ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ b^d)
    (test : ∀ d : ℕ, 6 ≤ d → ∀ P : AUSO d, ∀ y : Cube d,
      Robust P y → Test P y b → Expands P y 8 → expSteps P y ≤ b^d) :
    ∀ d : ℕ, ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ b^d := by
  apply exact_test hb small
  intro d hd P y hr ht
  have hL : 1 + 2 * ((7 : ℕ) : ℝ) < b^7 :=
    lt_of_lt_of_le (by norm_num : 1 + 2 * ((7 : ℕ) : ℝ) < (3/2 : ℝ)^7)
      (pow_le_pow_left₀ (by norm_num) hb _)
  have hg : ((7 : ℕ) : ℝ) + 1 ≤ b * ((7 : ℕ) : ℝ) := by norm_num;linarith
  exact test d hd P y hr ht
    (expansion (by linarith : 1 < b) (by decide : 2 ≤ 7) hL hg (by omega) hr ht)

theorem five_fourths : Base (5/4) ↔ ExpanderBase (5/4) 17 :=
  expansion_iff (by norm_num) (by decide : 2 ≤ 16) (by norm_num) (by norm_num)

end
end Gates

/-! ### A stronger expansion threshold for bases at least 3/2. -/

namespace Gates
open AxisCut Bio.RandomEdgeAUSO Finset
noncomputable section

theorem over_four {b : ℝ} (hb : 3/2 ≤ b) {t : ℕ} (ht : 2 ≤ t) :
    1 + ((4*t+1 : ℕ) : ℝ) * 2^t < b^(4*t+1) := by
  have hp : 0 < b := by linarith
  induction t, ht using Nat.le_induction with
  | base =>
    exact lt_of_lt_of_le (by norm_num : 1 + ((4*2+1 : ℕ) : ℝ) * 2^2 < (3/2 : ℝ)^(4*2+1))
      (pow_le_pow_left₀ (by norm_num) hb _)
  | succ t ht ih =>
    have g : (4 : ℝ) ≤ b^4 :=
      le_trans (by norm_num : (4 : ℝ) ≤ (3/2 : ℝ)^4) (pow_le_pow_left₀ (by norm_num) hb _)
    have he : (2 : ℝ) ≤ t := by exact_mod_cast ht
    rw [show 4*(t+1)+1 = 4*t+1+4 by omega,pow_add b,pow_succ (2 : ℝ) t]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ih (pow_pos hp 4))
    apply le_trans _ (mul_le_mul_of_nonneg_left g (by positivity))
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ 2^t by positivity),
      show (0 : ℝ) ≤ 2^t by positivity]

theorem over_four_tail {b : ℝ} (hb : 3/2 ≤ b) {t k : ℕ} (ht : 2 ≤ t) (hk : 4*t+1 ≤ k) :
    1 + (k : ℝ) * 2^t < b^k := by
  induction k, hk using Nat.le_induction with
  | base => exact over_four hb ht
  | succ k h ih =>
    have e : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hg : (k : ℝ)+1 ≤ b*k := by nlinarith
    rw [Nat.cast_succ,pow_succ b k]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ih (by linarith : 0 < b))
    linarith only [hb,mul_le_mul_of_nonneg_right hg (show (0 : ℝ) ≤ 2^t by positivity)]

theorem small_fence {n : ℕ} {O : AUSO n} {s : Cube n} {A S : Finset (Fin n)}
    (hn : 3 ≤ n) (hr : Robust O s) (ha : A.Nonempty)
    (ht : 2*A.card ≤ n) (hf : Fence O s A S) (h : S.card < 2) :
    A.card ≤ S.card := by
  have h1 := connected_fence hn hr ha ht hf
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨j,hj⟩ := ha
  have hji : j ≠ i := fun e => disjoint_left.mp hf.1 hj (mem_singleton.mpr e)
  have eq : A ∪ {i} = univ := by
    apply eq_univ_of_forall
    intro k
    by_cases hk : k = i
    · exact mem_union.mpr (.inr (mem_singleton.mpr hk))
    apply mem_union.mpr
    left
    by_contra he
    apply hr i
    refine ⟨j,k,hji,hk,fun hl => he (hl (· ∈ A) ?_ hj)⟩
    intro u v _ hv hp hu
    exact (hf.2 u hu v hp).resolve_right (fun hg => hv (mem_singleton.mp hg))
  have hl := card_union_le A {i}
  rw [eq,card_univ,Fintype.card_fin] at hl
  omega

theorem expansion_five {n : ℕ} {O : AUSO n} {s : Cube n} {b : ℝ}
    (hb : 3/2 ≤ b) (hn : 3 ≤ n) (hr : Robust O s) (h : Test O s b) :
    Expands O s 5 := by
  intro A S ht hf
  by_cases ha : A.Nonempty
  · by_cases hs : S.card < 2
    · have hu := small_fence hn hr ha ht hf hs
      omega
    have hu : S ≠ univ := by
      obtain ⟨j,hj⟩ := ha
      intro e
      exact disjoint_left.mp hf.1 hj (e.symm ▸ mem_univ j)
    obtain ⟨B,hm,he⟩ := h S hu
    have hg := fence_le hf ht hm
    by_contra! ha'
    apply (over_four_tail hb (show 2 ≤ S.card by omega)
      (show 4*S.card+1 ≤ n-(S ∪ B).card by omega)).not_ge
    apply he.trans
    unfold factor
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have ht' := piece_count hm
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
  simp [not_nonempty_iff_eq_empty.mp ha]

/-- Through dimension five use any sound small-case proof. In larger
dimensions, just test robust starts of external expansion ≥ 1/5. -/
theorem one_fifth {b : ℝ} (hb : 3/2 ≤ b)
    (small : ∀ d : ℕ, d ≤ 5 → ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ b^d)
    (test : ∀ d : ℕ, 6 ≤ d → ∀ P : AUSO d, ∀ y : Cube d,
      Robust P y → Expands P y 5 → expSteps P y ≤ b^d) :
    ∀ d : ℕ, ∀ P : AUSO d, ∀ y : Cube d, expSteps P y ≤ b^d := by
  apply exact_test hb small
  intro d hd P y hr ht
  exact test d hd P y hr (expansion_five hb (by omega) hr ht)

end
end Gates

/-! ### Compare with the actual entry values rather than maxima. -/
namespace AxisCut
open Bio.RandomEdgeAUSO Finset
noncomputable section

/- Expected value at the first visit to the face, zero for no visit.
The final point at the fuel boundary is included. -/
open scoped Classical in
def entryValue {n : ℕ} (O : AUSO n) (D : Finset (Fin n)) (a : Cube n) :
    ℕ → Cube n → ℝ
  | 0, x => if OnFace D a x then value O D a x else 0
  | k+1, x => if OnFace D a x then value O D a x
      else if (outIdx O x).card = 0 then 0
      else (∑ j ∈ outIdx O x, entryValue O D a k (flipAt x j)) / ((outIdx O x).card : ℝ)

theorem block_earned {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x a : Cube n}
    {i : Fin n} {B : Finset (Fin n)}
    (hc : Closed O C) (hb : B ∈ blocks O C i) (hl : Local O C i B a)
    (hx : x ∈ C) (k : ℕ) : earned O (toll O i B a) k x ≤ budget O C i B a x := by
  induction k generalizing x with
  | zero => exact budget_nn _ _ _ _ _ _
  | succ k ih =>
    rw [earned]
    split
    · exact budget_nn _ _ _ _ _ _
    rename_i h
    have hp : (0 : ℝ) < (outIdx O x).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have t := (sum_le_sum (s := outIdx O x) (fun j hj => ih (hc hx hj))).trans
      (one_block hc hb hl hx)
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hp,mul_comm _ ((outIdx O x).card : ℝ)]
    exact t

theorem entry_bound {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x a : Cube n}
    {i : Fin n} {B : Finset (Fin n)}
    (hc : Closed O C) (hb : B ∈ blocks O C i) (hl : Local O C i B a)
    (hx : x ∈ C) (k : ℕ) :
    earned O (toll O i B a) k x ≤ entryValue O (insert i B) a k x := by
  classical
  induction k generalizing x with
  | zero =>
    simp only [earned,entryValue]
    split
    · exact value_nn _ _ _ _
    exact le_rfl
  | succ k ih =>
    rw [entryValue]
    by_cases hf : OnFace (insert i B) a x
    · rw [if_pos hf,← budget_eq O C hf]
      exact block_earned hc hb hl hx _
    have ht : toll O i B a x = 0 :=
      if_neg (show ¬Active O i B a x from fun h => hf h.1)
    rw [if_neg hf,earned,ht,zero_add]
    split
    · exact le_rfl
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ hj => ih (hc hx hj)) (Nat.cast_nonneg _)

theorem paid_identity {n : ℕ} (O : AUSO n) (C : Set (Cube n)) (i : Fin n)
    (x : Cube n) (k : ℕ) :
    expAux O k x + earned O (fun y => charge O C i y - 1) k x =
      ∑ B ∈ blocks O C i, earned O (toll O i B (root O C i B)) k x := by
  induction k generalizing x with
  | zero => simp [expAux,earned]
  | succ k ih =>
    by_cases hn : (outIdx O x).card = 0
    · simp [expAux,earned,hn]
    simp only [expAux,earned,if_neg hn]
    rw [sum_add_distrib,← sum_div,sum_comm (s := blocks O C i)]
    have eq := sum_congr (show outIdx O x = outIdx O x from rfl) (fun j _ => ih (flipAt x j))
    rw [← eq,sum_add_distrib,add_div]
    unfold charge
    ring

/-- Expected total charges are at most the sum of the expected
first-entry values, including zero for each unvisited block. -/
theorem entry_split {n : ℕ} {O : AUSO n} {C : Set (Cube n)} {x : Cube n}
    (hc : Closed O C) (i : Fin n) (hx : x ∈ C) :
    expSteps O x + penalty O C i x ≤
      ∑ B ∈ blocks O C i, entryValue O (insert i B) (root O C i B) (2^n) x := by
  rw [expSteps,penalty,paid_identity]
  exact sum_le_sum fun _ hb => entry_bound hc hb (localized hc hb) hx _

end
end AxisCut
