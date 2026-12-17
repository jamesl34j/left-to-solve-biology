import Mathlib
import Statements.«random-edge-auso-semismooth-fitness-landscape»

-- Adapted from PR #441 by @DataCraftsmanAU (builds on #12 by @ChaloupeMusic).
-- Uses the AUSO core and shear inequalities. The strict suffix estimate and
-- deduction for the start and its incoming neighbors are new here.
-- Rechecked the finite inequalities for n <= 5 at the improved base 1769163/1000000.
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

/-! ## Section 2: Regime 1 (`n ≤ 15`) — Bipartite 2-Norm Exponential Potential -/

lemma bipartite_step_sq {A B a : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B) (ha : 0 ≤ a) :
    (A + a * B) ^ 2 + B ^ 2 ≤
      (a / 2 + Real.sqrt (1 + a ^ 2 / 4)) ^ 2 * (A ^ 2 + B ^ 2) := by
  set s := Real.sqrt (1 + a ^ 2 / 4)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + a ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hsp : 0 < s + a / 2 := by nlinarith [hs_sq]
  have hident :
      (s + a / 2) * ((a / 2 + s) ^ 2 * (A ^ 2 + B ^ 2) - ((A + a * B) ^ 2 + B ^ 2)) =
      a * ((s + a / 2) * A - B) ^ 2 := by
    have hs3 : s ^ 3 = s * (1 + a ^ 2 / 4) := by
      calc s ^ 3 = s * s ^ 2 := by ring
        _ = s * (1 + a ^ 2 / 4) := by rw [hs_sq]
    ring_nf
    rw [hs3, hs_sq]
    ring
  have hnonneg : 0 ≤ a * ((s + a / 2) * A - B) ^ 2 := by positivity
  nlinarith

lemma bipartite_step_sq_swap {A B a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) :
    A ^ 2 + (B + a * A) ^ 2 ≤
      (a / 2 + Real.sqrt (1 + a ^ 2 / 4)) ^ 2 * (A ^ 2 + B ^ 2) := by
  have h := bipartite_step_sq hB hA ha
  linarith

lemma exp_bellman_le {n : ℕ} (O : AUSO n) {v : Cube n} {lam : ℝ}
    (hne : (outIdx O v).card ≠ 0) :
    Real.exp (lam * expSteps O v) ≤
      (Real.exp lam / ((outIdx O v).card : ℝ)) *
        ∑ i ∈ outIdx O v, Real.exp (lam * expSteps O (flipAt v i)) := by
  have hcard_pos : (0 : ℝ) < ((outIdx O v).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  rw [expSteps_bellman O hne, mul_add, mul_one, Real.exp_add]
  have hw_nonneg : ∀ i ∈ outIdx O v, (0 : ℝ) ≤ 1 / ((outIdx O v).card : ℝ) :=
    fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ outIdx O v, (1 / ((outIdx O v).card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
  have hjensen := convexOn_exp.map_sum_le hw_nonneg hw_sum
    (fun i _ => Set.mem_univ (lam * expSteps O (flipAt v i)))
  have harg :
      lam * ((∑ i ∈ outIdx O v, expSteps O (flipAt v i)) / ((outIdx O v).card : ℝ)) =
      ∑ i ∈ outIdx O v, (1 / ((outIdx O v).card : ℝ)) * (lam * expSteps O (flipAt v i)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [harg]
  have hstep :
      Real.exp (∑ i ∈ outIdx O v, (1 / ((outIdx O v).card : ℝ)) * (lam * expSteps O (flipAt v i))) ≤
      (1 / ((outIdx O v).card : ℝ)) * ∑ i ∈ outIdx O v, Real.exp (lam * expSteps O (flipAt v i)) := by
    calc Real.exp (∑ i ∈ outIdx O v, (1 / ((outIdx O v).card : ℝ)) * (lam * expSteps O (flipAt v i)))
        ≤ ∑ i ∈ outIdx O v, (1 / ((outIdx O v).card : ℝ)) * Real.exp (lam * expSteps O (flipAt v i)) := by
          simpa [smul_eq_mul] using hjensen
      _ = (1 / ((outIdx O v).card : ℝ)) * ∑ i ∈ outIdx O v, Real.exp (lam * expSteps O (flipAt v i)) := by
          rw [Finset.mul_sum]
  calc Real.exp lam * Real.exp (∑ i ∈ outIdx O v,
          (1 / ((outIdx O v).card : ℝ)) * (lam * expSteps O (flipAt v i)))
      ≤ Real.exp lam * ((1 / ((outIdx O v).card : ℝ)) *
          ∑ i ∈ outIdx O v, Real.exp (lam * expSteps O (flipAt v i))) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
    _ = (Real.exp lam / ((outIdx O v).card : ℝ)) *
          ∑ i ∈ outIdx O v, Real.exp (lam * expSteps O (flipAt v i)) := by ring

noncomputable def bipFactor (lam : ℝ) (d : ℕ) : ℝ :=
  Real.exp lam / (2 * (d : ℝ)) + Real.sqrt (1 + (Real.exp lam / (2 * (d : ℝ))) ^ 2)

lemma bipFactor_pos (lam : ℝ) (d : ℕ) : 0 < bipFactor lam d := by
  unfold bipFactor
  have h1 : 0 ≤ Real.exp lam / (2 * (d : ℝ)) := by positivity
  have h2 : 0 < Real.sqrt (1 + (Real.exp lam / (2 * (d : ℝ))) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith

lemma log_bipFactor_mono {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) :
    Real.log (x + Real.sqrt (1 + x ^ 2)) ≤ Real.log (y + Real.sqrt (1 + y ^ 2)) := by
  apply Real.log_le_log
  · have : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  · have : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + y ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith

lemma log_asinh_le_of_taylor {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h1 : x ≤ ∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℝ))
    (h2 : 1 + x ^ 2 ≤ ((∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℝ)) - x) ^ 2) :
    Real.log (x + Real.sqrt (1 + x ^ 2)) ≤ u := by
  have hpos : 0 < x + Real.sqrt (1 + x ^ 2) := by
    have : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  rw [Real.log_le_iff_le_exp hpos]
  have hsum_le : ∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu 9
  have hsqrt : Real.sqrt (1 + x ^ 2) ≤ (∑ j ∈ Finset.range 9, u ^ j / (j.factorial : ℝ)) - x := by
    rw [Real.sqrt_le_left (by linarith)]
    exact h2
  linarith
end SuffixAUSO

namespace SuffixAUSO
open Bio.RandomEdgeAUSO Finset Real

lemma prefix_bound {n : ℕ} (O : AUSO n) (v0 : Cube n)
    (hd : (outIdx O v0).card ≠ 0) {lam : ℝ} (_hlam : 0 < lam) :
    lam * expSteps O v0 ≤ lam - log ((outIdx O v0).card : ℝ) +
      ∑ v ∈ (univ.filter (fun v : Cube n => (topoRank O v0).val < (topoRank O v).val)).erase (globalSink O),
        log (bipFactor lam (outIdx O v).card) := by
  classical
  let topSet : ℕ → Finset (Cube n) := fun m =>
    Finset.univ.filter (fun v : Cube n => 2 ^ n - m ≤ (topoRank O v : ℕ))
  let S_part : Bool → ℕ → ℝ := fun b m =>
    ∑ v ∈ (topSet m).filter (fun v => parity v = b), Real.exp (lam * expSteps O v)
  have hS_nn : ∀ b m, 0 ≤ S_part b m := fun b m =>
    Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)
  let prodFac : ℕ → ℝ := fun m =>
    ∏ v ∈ (topSet m).erase (globalSink O), bipFactor lam (outIdx O v).card
  have hinv : ∀ m, 1 ≤ m → m ≤ 2 ^ n →
      (S_part false m) ^ 2 + (S_part true m) ^ 2 ≤ (prodFac m) ^ 2 := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        -- m + 1 = 1: topSet 1 = {globalSink O}
        have htop1 : topSet 1 = {globalSink O} := by
          ext v
          simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hv
            have hlt := (topoRank O v).isLt
            have heq : (topoRank O v : ℕ) = (topoRank O (globalSink O) : ℕ) := by
              rw [topoRank_globalSink]; omega
            exact (topoEquiv O).symm.injective (Fin.ext heq)
          · rintro rfl; rw [topoRank_globalSink]
        have hprod1 : prodFac 1 = 1 := by simp [prodFac, htop1]
        have hgs0 : Real.exp (lam * expSteps O (globalSink O)) = 1 := by
          rw [expSteps_eq_zero_of_card_zero O ((card_outIdx_eq_zero_iff O _).mpr rfl),
              mul_zero, Real.exp_zero]
        rw [hprod1]
        cases hp : parity (globalSink O)
        · have hf : (topSet 1).filter (fun v => parity v = false) = {globalSink O} := by
            rw [htop1]; ext v
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
          have ht : (topSet 1).filter (fun v => parity v = true) = ∅ := by
            rw [htop1]; ext v
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, h2⟩; rw [hp] at h2; cases h2
          simp [S_part, hf, ht, hgs0]
        · have hf : (topSet 1).filter (fun v => parity v = false) = ∅ := by
            rw [htop1]; ext v
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, h2⟩; rw [hp] at h2; cases h2
          have ht : (topSet 1).filter (fun v => parity v = true) = {globalSink O} := by
            rw [htop1]; ext v
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
          simp [S_part, hf, ht, hgs0]
      · have hm_ge : 1 ≤ m := by omega
        have hm_lt : m < 2 ^ n := by omega
        have hih := ih hm_ge (le_of_lt hm_lt)
        let u : Cube n := topoEquiv O ⟨2 ^ n - 1 - m, by omega⟩
        have hu_rank : (topoRank O u : ℕ) = 2 ^ n - 1 - m := by
          simp [u, topoRank]
        have hu_not_mem : u ∉ topSet m := by
          simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hu_rank]; omega
        have hu_ne_sink : u ≠ globalSink O := by
          intro h
          have := congrArg (fun x => (topoRank O x : ℕ)) h
          rw [hu_rank, topoRank_globalSink] at this
          omega
        have htop_succ : topSet (m + 1) = insert u (topSet m) := by
          ext v
          simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hv
            by_cases heq : (topoRank O v : ℕ) = 2 ^ n - 1 - m
            · left
              exact (topoEquiv O).symm.injective
                (Fin.ext (by change (topoRank O v : ℕ) = (topoRank O u : ℕ); rw [heq, hu_rank]))
            · right; omega
          · rintro (rfl | hv)
            · rw [hu_rank]; omega
            · omega
        have hd_ne : (outIdx O u).card ≠ 0 :=
          fun h0 => hu_ne_sink ((card_outIdx_eq_zero_iff O u).mp h0)
        have hd_pos : (0 : ℝ) < ((outIdx O u).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd_ne)
        -- Out-neighbors of u lie in topSet m with opposite parity
        have hsum_opp :
            ∑ i ∈ outIdx O u, Real.exp (lam * expSteps O (flipAt u i)) ≤
            S_part (!(parity u)) m := by
          have himg : (outIdx O u).image (flipAt u) ⊆
              (topSet m).filter (fun w => parity w = !(parity u)) := by
            intro w hw
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
            simp only [Finset.mem_filter, topSet, Finset.mem_univ, true_and]
            refine ⟨?_, parity_flipAt u i⟩
            have hlt := topoRank_lt_of_orient O ((mem_outIdx_iff O u i).mp hi)
            rw [hu_rank] at hlt
            omega
          calc ∑ i ∈ outIdx O u, Real.exp (lam * expSteps O (flipAt u i))
              = ∑ w ∈ (outIdx O u).image (flipAt u), Real.exp (lam * expSteps O w) := by
                rw [Finset.sum_image (fun i _ j _ h => flipAt_inj u h)]
            _ ≤ S_part (!(parity u)) m :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Real.exp_nonneg _)
        set a : ℝ := Real.exp lam / ((outIdx O u).card : ℝ)
        have ha_nn : 0 ≤ a := div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
        have hu_exp : Real.exp (lam * expSteps O u) ≤ a * S_part (!(parity u)) m :=
          (exp_bellman_le O hd_ne).trans (mul_le_mul_of_nonneg_left hsum_opp ha_nn)
        have ha_half : a / 2 = Real.exp lam / (2 * ((outIdx O u).card : ℝ)) := by
          simp only [a]; ring
        have hfac_eq : a / 2 + Real.sqrt (1 + a ^ 2 / 4) = bipFactor lam (outIdx O u).card := by
          unfold bipFactor
          rw [← ha_half]
          congr 2; ring
        have hprod_succ : prodFac (m + 1) = bipFactor lam (outIdx O u).card * prodFac m := by
          simp only [prodFac, htop_succ, Finset.erase_insert_of_ne hu_ne_sink]
          rw [Finset.prod_insert (by intro h; exact hu_not_mem (Finset.mem_of_mem_erase h))]
        have hS_same : S_part (parity u) (m + 1) =
            Real.exp (lam * expSteps O u) + S_part (parity u) m := by
          simp only [S_part, htop_succ, Finset.filter_insert, ↓reduceIte]
          rw [Finset.sum_insert (by intro h; exact hu_not_mem (Finset.mem_filter.mp h).1)]
        have hS_other : S_part (!(parity u)) (m + 1) = S_part (!(parity u)) m := by
          have hne_p : parity u ≠ !(parity u) := by cases parity u <;> decide
          simp only [S_part, htop_succ, Finset.filter_insert, hne_p, ↓reduceIte]
        rw [hprod_succ, mul_pow]
        cases hp : parity u
        · rw [hp] at hS_same hS_other hu_exp
          simp only [Bool.not_false] at hS_other hu_exp
          rw [hS_same, hS_other]
          have h1 : (Real.exp (lam * expSteps O u) + S_part false m) ^ 2 + (S_part true m) ^ 2 ≤
              (S_part false m + a * S_part true m) ^ 2 + (S_part true m) ^ 2 := by
            nlinarith [hS_nn false m, Real.exp_nonneg (lam * expSteps O u)]
          have h2 := bipartite_step_sq (hS_nn false m) (hS_nn true m) ha_nn
          rw [hfac_eq] at h2
          calc (Real.exp (lam * expSteps O u) + S_part false m) ^ 2 + (S_part true m) ^ 2
              ≤ (S_part false m + a * S_part true m) ^ 2 + (S_part true m) ^ 2 := h1
            _ ≤ (bipFactor lam (outIdx O u).card) ^ 2 *
                  ((S_part false m) ^ 2 + (S_part true m) ^ 2) := h2
            _ ≤ (bipFactor lam (outIdx O u).card) ^ 2 * (prodFac m) ^ 2 :=
                mul_le_mul_of_nonneg_left hih (sq_nonneg _)
        · rw [hp] at hS_same hS_other hu_exp
          simp only [Bool.not_true] at hS_other hu_exp
          rw [hS_same, hS_other]
          have h1 : (S_part false m) ^ 2 + (Real.exp (lam * expSteps O u) + S_part true m) ^ 2 ≤
              (S_part false m) ^ 2 + (S_part true m + a * S_part false m) ^ 2 := by
            nlinarith [hS_nn true m, Real.exp_nonneg (lam * expSteps O u)]
          have h2 := bipartite_step_sq_swap (hS_nn false m) (hS_nn true m) ha_nn
          rw [hfac_eq] at h2
          calc (S_part false m) ^ 2 + (Real.exp (lam * expSteps O u) + S_part true m) ^ 2
              ≤ (S_part false m) ^ 2 + (S_part true m + a * S_part false m) ^ 2 := h1
            _ ≤ (bipFactor lam (outIdx O u).card) ^ 2 *
                  ((S_part false m) ^ 2 + (S_part true m) ^ 2) := h2
            _ ≤ (bipFactor lam (outIdx O u).card) ^ 2 * (prodFac m) ^ 2 :=
                mul_le_mul_of_nonneg_left hih (sq_nonneg _)
  let m := 2^n-1-(topoRank O v0).val
  have hlt := (topoRank O v0).isLt
  have hne : v0 ≠ globalSink O := fun h => hd ((card_outIdx_eq_zero_iff O v0).mpr h)
  have hneq : (topoRank O v0).val ≠ (topoRank O (globalSink O)).val :=
    fun he => hne ((topoEquiv O).symm.injective (Fin.ext he))
  rw [topoRank_globalSink] at hneq
  have hm : 1 ≤ m := by unfold m; omega
  have hnorm := hinv m hm (by unfold m; omega)
  have hu_rank : (topoRank O v0).val = 2^n-1-m := by unfold m; omega
  have hd_ne := hd
  have hsum_opp :
      ∑ i ∈ outIdx O v0, Real.exp (lam * expSteps O (flipAt v0 i)) ≤
      S_part (!(parity v0)) m := by
    have himg : (outIdx O v0).image (flipAt v0) ⊆
        (topSet m).filter (fun w => parity w = !(parity v0)) := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_filter, topSet, Finset.mem_univ, true_and]
      refine ⟨?_, parity_flipAt v0 i⟩
      have hlt := topoRank_lt_of_orient O ((mem_outIdx_iff O v0 i).mp hi)
      rw [hu_rank] at hlt
      omega
    calc ∑ i ∈ outIdx O v0, Real.exp (lam * expSteps O (flipAt v0 i))
        = ∑ w ∈ (outIdx O v0).image (flipAt v0), Real.exp (lam * expSteps O w) := by
          rw [Finset.sum_image (fun i _ j _ h => flipAt_inj v0 h)]
      _ ≤ S_part (!(parity v0)) m :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Real.exp_nonneg _)
  set a : ℝ := Real.exp lam / ((outIdx O v0).card : ℝ)
  have ha_nn : 0 ≤ a := div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hu_exp : Real.exp (lam * expSteps O v0) ≤ a * S_part (!(parity v0)) m :=
    (exp_bellman_le O hd_ne).trans (mul_le_mul_of_nonneg_left hsum_opp ha_nn)

  have hp : 0 < prodFac m := Finset.prod_pos (fun v _ => bipFactor_pos lam _)
  have hle : S_part (!(parity v0)) m ≤ prodFac m := by
    cases parity v0 <;> simp only [Bool.not_true, Bool.not_false] <;>
      nlinarith [sq_nonneg (S_part true m), sq_nonneg (S_part false m)]
  have hdp : 0 < ((outIdx O v0).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hlog := Real.log_le_log (Real.exp_pos _) (hu_exp.trans (mul_le_mul_of_nonneg_left hle ha_nn))
  rw [Real.log_exp, Real.log_mul (div_ne_zero (Real.exp_pos lam).ne' hdp.ne') hp.ne'] at hlog
  rw [Real.log_div (Real.exp_pos _).ne' hdp.ne', Real.log_exp] at hlog
  have he : topSet m = univ.filter (fun v : Cube n => (topoRank O v0).val < (topoRank O v).val) := by
    ext v
    simp only [topSet,mem_filter,mem_univ,true_and]
    unfold m
    omega
  unfold prodFac at hlog
  rw [he, Real.log_prod (fun v _ => (bipFactor_pos lam (outIdx O v).card).ne')] at hlog
  exact hlog

noncomputable def price : ℕ → ℝ
  | 1 => 119595/100000
  | 2 => 69399/100000
  | 3 => 48184/100000
  | 4 => 36722/100000
  | 5 => 29608/100000
  | 6 => 24781/100000
  | _ => 0

noncomputable def floorLog : ℕ → ℝ
  | 2 => 6931/10000
  | 3 => 10986/10000
  | 4 => 13862/10000
  | 5 => 16094/10000
  | 6 => 17917/10000
  | _ => 0

noncomputable def taylorHi (x : ℝ) :=
    (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) +
      |x| ^ 10 * ((10 + 1 : ℕ) / ((10 : ℕ).factorial * 10 : ℝ))

lemma exp_upper_sharp (x : ℝ) (hx : |x/2| ≤ 1) :
    exp x ≤ taylorHi (x/2)^2 := by
  have h : exp (x/2) ≤ taylorHi (x/2) := by
    have hb := Real.exp_bound hx (n := 10) (by omega)
    unfold taylorHi
    linarith [(abs_sub_le_iff.mp hb).1]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le h 2
  rw [sq (exp _), ← exp_add, add_halves] at hh
  exact hh

lemma exp_sharp : exp (11/10) ≤ 300417/100000 := by
  refine (exp_upper_sharp _ (by norm_num)).trans ?_
  norm_num [taylorHi, Finset.sum_range_succ,Nat.factorial]

lemma floor_le (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 6) :
    floorLog d ≤ log (d:ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  refine (exp_upper_sharp _ ?_).trans ?_
  · interval_cases d <;> norm_num [floorLog]
  · interval_cases d <;> norm_num [floorLog,taylorHi, Finset.sum_range_succ,Nat.factorial]

lemma price_le (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 6) :
    log (bipFactor (11/10) d) ≤ price d := by
  have hle : exp (11/10) / (2 * (d : ℝ)) ≤ (300417/100000:ℝ)/(2*d) :=
    div_le_div_of_nonneg_right exp_sharp (by positivity)
  refine (log_bipFactor_mono hle (by positivity)).trans ?_
  apply log_asinh_le_of_taylor (by positivity)
  all_goals interval_cases d <;> norm_num [price,Finset.sum_range_succ,Nat.factorial]

lemma price_mono (d n : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) (hn' : n ≤ 6) :
    0 ≤ price n ∧ price n ≤ price d := by
  interval_cases n <;> interval_cases d <;> norm_num [price]

set_option maxHeartbeats 1000000 in
lemma small_numbers (n d : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) (hd : 1 ≤ d) (hd' : d ≤ n) :
    (11/10:ℝ) - floorLog d +
      (∑ i ∈ Icc 1 n, (n.choose i : ℝ)*price i) -
      (price d + ((n-d:ℕ):ℝ)*price n) ≤ (11/10)*(1769163/1000000:ℝ)^n := by
  interval_cases n <;> interval_cases d <;>
    norm_num [Finset.sum_Icc_succ_top, Nat.choose, price, floorLog]

end SuffixAUSO


namespace SuffixAUSO
open Bio.RandomEdgeAUSO Finset Real

lemma sharp_small {n : ℕ} (hn5 : n ≤ 5) (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ (1769163/1000000:ℝ)^n := by
  classical
  have hn : n ≤ 6 := by omega
  by_cases h2 : n ≤ 2
  · have htriv := expSteps_le_pow_sub_one O v
    interval_cases n <;> norm_num at htriv ⊢ <;> linarith
  by_cases hd : (outIdx O v).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd]
    positivity
  let d := fun u => (outIdx O u).card
  let F := (univ : Finset (Cube n)).erase (globalSink O)
  let A := (univ.filter (fun u => (topoRank O v).val < (topoRank O u).val)).erase (globalSink O)
  let B := (outIdx O v)ᶜ.image (flipAt v)
  let P := fun u => price (d u)
  have hd1 : 1 ≤ d v := Nat.pos_of_ne_zero hd
  have hdn (u : Cube n) : d u ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have sub : A ⊆ F := fun u hu => mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_univ _⟩
  have hf (u : Cube n) (hu : u ∈ F) : 1 ≤ d u := Nat.pos_of_ne_zero fun he =>
    (mem_erase.mp hu).1 ((card_outIdx_eq_zero_iff O u).mp he)
  have hdis : insert v B ⊆ F \ A := by
    intro u hu
    have hr : (topoRank O u).val ≤ (topoRank O v).val ∧ u ≠ globalSink O := by
      rcases mem_insert.mp hu with eq | hb
      · subst u
        exact ⟨le_rfl,fun he => hd ((card_outIdx_eq_zero_iff O v).mpr he)⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        have hot : O.orient (flipAt v i) i = true := by
          rw [O.consistent]
          have hnt := mt (mem_outIdx_iff O v i).mpr (mem_compl.mp hi)
          cases ht : O.orient v i <;> simp_all only [Bool.not_false,not_true_eq_false]
        have hs := topoRank_lt_of_orient O hot
        rw [flipAt_involutive] at hs
        refine ⟨hs.le, ?_⟩
        intro hg
        rw [hg,topoRank_globalSink] at hs
        have hv := (topoRank O v).isLt
        omega
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hr.2,mem_univ _⟩,
      fun h => (not_lt_of_ge hr.1) (mem_filter.mp (mem_erase.mp h).2).2⟩
  have hv : v ∉ B := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact flipAt_ne v i hi
  have hbcard : B.card = n - d v := by
    unfold B
    rw [card_image_of_injective _ (fun _ _ h => flipAt_inj v h), card_compl, Fintype.card_fin]
  have hsaved : price (d v) + ((n-d v:ℕ):ℝ) * price n ≤ ∑ u ∈ F \ A, P u := by
    have hB : ∑ _u ∈ B, price n ≤ ∑ u ∈ B, P u := by
      apply sum_le_sum
      intro u hu
      exact (price_mono _ _ (hf u (mem_sdiff.mp (hdis (mem_insert_of_mem hu))).1)
        (hdn u) hn).2
    rw [sum_const,hbcard,nsmul_eq_mul] at hB
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := P) hdis ?_)
    · rw [sum_insert hv]
      exact add_le_add le_rfl hB
    · intro u hu _
      have hd' := hf u (mem_sdiff.mp hu).1
      exact (price_mono _ _ hd' le_rfl ((hdn u).trans hn)).1
  have group : ∑ u ∈ F, P u = ∑ i ∈ Icc 1 n, (n.choose i:ℝ)*price i := by
    have maps : ∀ u ∈ F, d u ∈ Icc 1 n := fun u hu => mem_Icc.mpr ⟨hf u hu, hdn u⟩
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl
    intro i hi
    have he : F.filter (fun u => d u = i) = univ.filter (fun u => d u = i) := by
      ext u
      simp only [F,mem_filter,mem_erase,mem_univ,and_true,true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_,h⟩
        intro hs
        have hzero : d u = 0 := (card_outIdx_eq_zero_iff O u).mpr hs
        have := (mem_Icc.mp hi).1
        omega
    unfold P
    rw [sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2]),sum_const,he,nsmul_eq_mul]
    rw [show (univ.filter (fun u => d u = i)).card = n.choose i from card_deg_eq_choose O i]
  have htop : ∑ u ∈ A, log (bipFactor (11/10) (d u)) ≤ ∑ u ∈ A, P u :=
    sum_le_sum fun u hu => price_le (d u) (hf u (sub hu)) ((hdn u).trans hn)
  have main : (11/10:ℝ)*expSteps O v ≤ 11/10 - log (d v:ℝ) +
      ∑ u ∈ A, log (bipFactor (11/10) (d u)) := prefix_bound O v hd (by norm_num)
  have total := sum_sdiff sub (f := P)
  have calcN := small_numbers n (d v) (by omega) hn5 hd1 (hdn v)
  have hlog := floor_le (d v) hd1 ((hdn v).trans hn)
  linarith only [hsaved, group, htop, main, total, calcN, hlog]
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

theorem capacity {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (n j : ℕ) :
    ∑ i ∈ range n, x (i+1) * b x (i+1) j ≤ 1 := by
  have aux : ∀ m : ℕ, (∑ i ∈ range m, x (i+1) * b x (i+1) j) + b x m j =
      if j ≤ m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [b]
    | succ m ih =>
      rw [sum_range_succ]
      have h := birth hx m j
      by_cases e : j = m+1
      · subst j
        simp only [if_pos, le_refl, Nat.not_succ_le_self, if_false] at ih h ⊢
        linarith
      · rw [if_neg e] at h
        simp only [show (j ≤ m+1) ↔ (j ≤ m) by omega]
        linarith
  have h := aux n
  have hn := nonneg hx n j
  split at h <;> linarith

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

theorem entropy_sum {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    ∑ i ∈ range n, x (i+1) * u x (i+1) ≤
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
  exact (le_add_of_nonneg_right (hu n)).trans_eq (eq n)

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

open Finset Real

namespace SuffixPacking
noncomputable section


theorem log_cap (R L Z : ℝ) (hR : 0 ≤ R) (hr : R ≤ L) (hz : 0 < Z) :
    R * log Z ≤ (L / exp 1) * Z := by
  have he := exp_pos (1 : ℝ)
  have h := log_le_sub_one_of_pos (div_pos hz he)
  rw [log_div hz.ne' he.ne', log_exp] at h
  calc
    _ ≤ R * (Z / exp 1) := mul_le_mul_of_nonneg_left (by linarith) hR
    _ ≤ L * (Z / exp 1) := mul_le_mul_of_nonneg_right hr (div_pos hz he).le
    _ = _ := by ring

theorem pack {I J : Type} [Fintype I] [Fintype J] (c R : J → ℝ) (b : I → J → ℝ) (z : I → ℝ) (L : ℝ)
    (hc : ∀ j, 0 ≤ c j) (hr : ∀ j, 0 ≤ R j) (hcap : ∀ j, R j ≤ L)
    (hz : ∀ j, 0 < ∑ i, b i j * z i)
    (rows : ∀ i, ∑ j, c j * b i j = 1) :
    ∑ j, c j * (R j * log (∑ i, b i j * z i)) ≤ (L / exp 1) * ∑ i, z i := by
  have htotal : ∑ j, c j * (∑ i, b i j * z i) = ∑ i, z i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp_rw [← mul_assoc, ← sum_mul, rows, one_mul]
  calc
    _ ≤ ∑ j, c j * ((L / exp 1) * ∑ i, b i j * z i) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (log_cap _ _ _ (hr j) (hcap j) (hz j)) (hc j)
    _ = (L / exp 1) * (∑ j, c j * ∑ i, b i j * z i) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = _ := by rw [htotal]

theorem combine {I J : Type} [Fintype I] [Fintype J] (c R D H U A T : J → ℝ) (b : I → J → ℝ) (z : I → ℝ) (L t : ℝ)
    (hc : ∀ j, 0 ≤ c j) (hr : ∀ j, 0 ≤ R j) (hcap : ∀ j, R j ≤ L)
    (hz : ∀ j, 0 < ∑ i, b i j * z i)
    (rows : ∀ i, ∑ j, c j * b i j = 1)
    (edge : ∀ j, (2*T j - D j)*L ≤ H j)
    (cube : ∀ j, H j ≤ R j * log (∑ i, b i j * z i) + U j + 2*L*T j - A j - t*T j)
    (cost : ∑ j, c j * (U j + L * D j - A j) ≤ 0) :
    t * (∑ j, c j * T j) ≤ (L / exp 1) * ∑ i, z i := by
  have hh : ∀ j, t * (c j * T j) ≤ c j * (R j * log (∑ i, b i j * z i)) +
      c j * (U j + L * D j - A j) := by
    intro j
    rw [← mul_add, mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (by linarith only [edge j, cube j]) (hc j)
  have hs := sum_le_sum (s := univ) fun j _ => hh j
  rw [← mul_sum, sum_add_distrib] at hs
  exact hs.trans ((add_le_of_nonpos_right cost).trans (pack c R b z L hc hr hcap hz rows))

/-- Coefficient of a cut in the reference-weight cost, expressed as a
    telescoping column with one extra term at the cut. -/
theorem column (x B : ℕ → ℝ) (a m : ℕ)
    (start : B a = 1) (pos : ∀ i, 0 ≤ B i)
    (step : ∀ i, B (i+1) * (1 + x (i+1)) = B i) :
    ∑ k ∈ range m, x (a+k+1) * B (a+k+1) ≤ 1 := by
  have eq : ∀ n : ℕ, (∑ k ∈ range n, x (a+k+1) * B (a+k+1)) + B (a+n) = 1 := by
    intro n
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      linarith only [ih, step (a+n)]
  linarith only [eq m, pos (a+m)]

end
end SuffixPacking

open Real Finset
namespace CostRefinement

/-- Integration of the outdegree polynomial by matching derivatives. -/
theorem primitive (n m : ℕ) (d : ℕ → ℕ)
    (hist : ∀ t : ℝ, ∑ i ∈ range m, t^(d (i+1)) = (1+t)^n)
    (t : ℝ) :
    ∑ i ∈ range m, t^(d (i+1)+1) / ((d (i+1):ℝ)+1) =
      ((1+t)^(n+1)-1) / ((n:ℝ)+1) := by
  let F := fun x : ℝ => (∑ i ∈ range m, x^(d (i+1)+1) / ((d (i+1):ℝ)+1)) -
    (1+x)^(n+1) / ((n:ℝ)+1)
  have H (x : ℝ) : HasDerivAt F 0 x := by
    have aux (k : ℕ) : HasDerivAt (fun y : ℝ => y^(k+1) / ((k:ℝ)+1)) (x^k) x := by
      apply HasDerivAt.congr_deriv (((hasDerivAt_id' x).pow (k+1)).div_const ((k:ℝ)+1))
      push_cast
      simp only [mul_one]
      field_simp
    have au : HasDerivAt (fun y : ℝ => (1+y)^(n+1) / ((n:ℝ)+1)) ((1+x)^n) x := by
      apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).const_add 1).pow (n+1)).div_const ((n:ℝ)+1))
      push_cast
      simp only [mul_one]
      field_simp
    have h := (HasDerivAt.fun_sum (u := range m) (fun i _ => aux (d (i+1)))).sub au
    rw [hist, sub_self] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun x => (H x).differentiableAt)
    (fun x => (H x).deriv) t 0
  simp [F] at h
  rw [sub_div, one_div]
  linarith only [h]

/-- The flow leaving a vertex is at most the total flow across its cut. -/
theorem capacity {E : Type} [Fintype E] (m s : ℕ) (w : ℕ → ℝ) (p q : E → ℕ)
    (d : ℕ → ℕ) (hw : ∀ i, 0 ≤ w i) (ho : ∀ e, p e < q e)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) = ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (i : ℕ) (hi : i ∈ range m) : d (i+1) * w (i+1) ≤ 1 := by
  let f := fun a : ℕ => if a ≤ i+1 then (1:ℝ) else 0
  let g := fun a : ℕ => if a = i+1 then w a else 0
  have h : ∑ e, g (p e) ≤ 1 := by
    refine le_trans ?_ ((balance f).trans_le ?_)
    · apply sum_le_sum
      intro e _
      have he := ho e
      by_cases hp : p e = i+1
      · simp [f,g,hp,show ¬q e ≤ i+1 by omega]
      simp only [g,if_neg hp]
      apply mul_nonneg (hw _)
      unfold f
      split_ifs <;> first | norm_num1; done | omega
    · unfold f
      split_ifs <;> norm_num
  rw [deg] at h
  simpa [g,hi] using h
end CostRefinement

namespace SuffixConstants
noncomputable def degreeCost (k : ℕ) := min (13/6:ℝ) (2+log (1+1/(2*((k:ℝ)+1))))
theorem better (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hm : x ≤ 3/2)
    (hk : k*x ≤ (3/2:ℝ))
    (he : (2+x)*log (1+x) ≤ 2*x + x^3/(6*(1+x))) :
    (2+x)*log (1+x) ≤ (2+log (1+1/(2*((k:ℝ)+1))))*x := by
  have hl : 1/(2*(k:ℝ)+3) ≤ log (1+1/(2*((k:ℝ)+1))) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    apply le_of_eq
    field_simp
    ring
  refine he.trans ?_
  rw [add_mul]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hx)
  have ha : x^2*(2*(k:ℝ)+3) ≤ 6*(1+x) := by
    nlinarith only [mul_le_mul_of_nonneg_right hk hx, mul_le_mul_of_nonneg_right hm hx, hm]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ha hx]
end SuffixConstants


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

theorem local_cost (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 3/2) :
    (2+x)*log (1+x) ≤ (13/6)*x := by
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
  have h2 : x^2 ≤ 1+x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hm)]
  have h3 : x^3 ≤ x*(1+x) := by nlinarith [mul_le_mul_of_nonneg_left h2 hx]
  have hp : 0 < 1+x := by positivity
  apply le_of_mul_le_mul_left _ hp
  field_simp at he
  nlinarith only [he,h3]

private theorem half : exp (1/2) ≤ 33/20 := by
  have hs : exp (1/2)^2 = exp 1 := by
    rw [sq, ← exp_add]
    norm_num
  nlinarith only [hs, exp_one_lt_d9]

private theorem seven : exp (7/6) ≤ 33/10 := by
  have h := exp_bound_div_one_sub_of_interval
    (show (0:ℝ) ≤ 1/6 by norm_num) (by norm_num)
  rw [show (7:ℝ)/6 = 1 + 1/6 by norm_num, exp_add]
  have hh : exp (1/6) ≤ 6/5 := by norm_num at h; linarith
  exact (mul_le_mul exp_one_lt_d9.le hh (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem tail (n : ℕ) (hn : 7 ≤ n) (T : ℝ)
    (hp : (1/2)*T ≤ (log 2 / exp 1) * (exp (13/6) * (1+exp (1/2)/4)^n)) :
    T ≤ (1769163/1000000:ℝ)^n := by
  have fac : (log 2 / exp 1) * exp (13/6) ≤ 231/100 := by
    rw [show (13:ℝ)/6 = 1 + 7/6 by norm_num, exp_add,
      ← mul_assoc, div_mul_cancel₀ _ (exp_pos 1).ne']
    have hl : log 2 ≤ 7/10 := by linarith only [log_two_lt_d9]
    exact (mul_le_mul hl seven (exp_pos _).le (by norm_num)).trans (by norm_num)
  have b : 1+exp (1/2)/4 ≤ 113/80 := by linarith only [half]
  have geo : (231/100:ℝ)*(113/80)^n ≤ (1/2)*(1769163/1000000)^n := by
    clear hp
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
  rw [← mul_assoc] at hp
  have hh := (hp.trans (mul_le_mul fac (pow_le_pow_left₀ (by positivity) b n)
    (by positivity) (by norm_num))).trans geo
  linarith only [hh]

theorem aggregate_cost (d : ℕ → ℕ) (x : ℕ → ℝ) (n : ℕ) (hx : ∀ i, 0 ≤ x i)
    (hm : ∀ i, x i ≤ 3/2) (hd : ∀ i ∈ range n, (d (i+1):ℝ)*x (i+1) ≤ 3/2) (U D A : ℝ)
    (hU : U ≤ log 2 * ∑ i ∈ range n, (1+x (i+1)) * log (1+x (i+1)))
    (hD : D ≤ ∑ i ∈ range n, log (1+x (i+1)))
    (hA : A = log 2 * ∑ i ∈ range n, degreeCost (d (i+1))*x (i+1)) :
    U + log 2 * D - A ≤ 0 := by
  have hp : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [hA, sub_nonpos]
  refine (add_le_add hU (mul_le_mul_of_nonneg_left hD hp)).trans ?_
  rw [← mul_add, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hp
  apply sum_le_sum
  intro i hi
  rw [← add_one_mul, show (1+x (i+1)) + 1 = 2+x (i+1) by ring]
  unfold degreeCost
  rw [min_mul_of_nonneg _ _ (hx _)]
  exact le_min (local_cost _ (hx _) (hm _))
    (better _ _ (hx _) (hm _) (hd i hi) (log_cost _ (hx _)))

end
end SuffixConstants

namespace SuffixBridge
open Finset Real SuffixConstants SuffixRows SuffixPacking
noncomputable section

theorem scaled (w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ 1) :
    0 ≤ w / log 2 ∧ w / log 2 ≤ 3/2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  exact ⟨div_nonneg hw h.le, (div_le_iff₀ h).mpr (by linarith only [h1,log_two_gt_d9])⟩

/-- Conditional large-dimension bound. The edge and cube hypotheses are
per-label entropy inequalities. hD, hU and hA specify the cost accounting. -/
theorem large {I J : Type} [Fintype I] [Fintype J] (m : ℕ) (θ Z : ℝ) (d : ℕ → ℕ)
    (c R D H U A T : J → ℝ) (b : I → J → ℝ) (z : I → ℝ)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ 3/2)
    (hd : ∀ i ∈ range m, (d (i+1):ℝ)*x (i+1) ≤ 3/2)
    (hc : ∀ j, 0 ≤ c j) (hr : ∀ j, 0 ≤ R j) (hcap : ∀ j, R j ≤ log 2)
    (hz : ∀ j, 0 < ∑ i, b i j * z i)
    (rows : ∀ i, ∑ j, c j * b i j = 1)
    (edge : ∀ j, (2*T j - D j)*log 2 ≤ H j)
    (cube : ∀ j, H j ≤ R j * log (∑ i, b i j * z i) + U j +
        2*log 2*T j - A j - θ*T j)
    (hU : ∑ j, c j * U j = log 2 * ∑ i ∈ range m, x (i+1) * u x (i+1))
    (hD : ∑ j, c j * D j ≤ prefixCost x m)
    (hA : ∑ j, c j * A j = log 2 * ∑ i ∈ range m, degreeCost (d (i+1))*x (i+1))
    (total : ∑ i, z i = Z) :
    θ * (∑ j, c j * T j) ≤ (log 2 / exp 1) * (Z) := by
  have hU' := hU.trans_le (mul_le_mul_of_nonneg_left (entropy_sum hx m)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have hcost := aggregate_cost d x m hx hm hd _ _ _ hU' hD hA
  rw [← total]
  apply combine c R D H U A T b z (log 2) θ hc hr hcap hz rows edge cube
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have hh : ∑ j, c j * (log 2 * D j) = log 2 * ∑ j, c j * D j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [hh]
  exact hcost

end
end SuffixBridge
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

theorem transport {E : Type} [Fintype E] (m s : ℕ) (x w : ℕ → ℝ) (p q : E → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hw : 0 < w s) (h1 : w s ≤ 1) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m) :
    ∑ j ∈ range (m+1), c x j * drift x w p q j ≤ prefixCost x m := by
  rw [transport_exact m s x w p q hx sink hp ho reach balance]
  have hs : 0 ≤ prefixCost x s :=
    sum_nonneg fun i _ => log_nonneg (le_add_of_nonneg_right (hx _))
  linarith only [hs, log_nonpos hw.le h1]

def charge (x : ℕ → ℝ) (m j : ℕ) :=
  ∑ i ∈ range m, log 2 * x (i+1) * b x (i+1) j * (-log (b x (i+1) j))

theorem charge_sum (x : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m+1), c x j * charge x m j =
      log 2 * ∑ i ∈ range m, x (i+1) * u x (i+1) := by
  unfold charge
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

end
end SuffixTransport

namespace SuffixFlow
open Finset Real SuffixRows SuffixTransport SuffixConstants
noncomputable section


def mass (x w : ℕ → ℝ) (m j : ℕ) :=
  ∑ i ∈ range m, w (i+1) * b x (i+1) j

def steps {E : Type} [Fintype E] (x w : ℕ → ℝ) (p : E → ℕ) (j : ℕ) :=
  ∑ e, w (p e) * b x (p e) j

theorem step_sum {E : Type} [Fintype E] (m : ℕ) (x w : ℕ → ℝ) (p : E → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ e, p e ≤ m) :
    ∑ j ∈ range (m+1), c x j * steps x w p j = ∑ e, w (p e) := by
  unfold steps
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp_rw [mul_left_comm (c x _) (w (p e)), ← mul_sum, rowFull hx (hp e), mul_one]

def weightedCost (d : ℕ → ℕ) (x w : ℕ → ℝ) (m j : ℕ) :=
  ∑ i ∈ range m, degreeCost (d (i+1)) * (w (i+1) * b x (i+1) j)

theorem mass_sum (d : ℕ → ℕ) (m : ℕ) (x w : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ i, w i = log 2 * x i) :
    ∑ j ∈ range (m+1), c x j * weightedCost d x w m j =
    log 2 * ∑ i ∈ range m, degreeCost (d (i+1))*x (i+1) := by
  unfold weightedCost
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h := rowFull hx (show i+1 ≤ m from mem_range.mp hi)
  calc
    _ = log 2 * (degreeCost (d (i+1))*x (i+1)) * ∑ j ∈ range (m+1), c x j * b x (i+1) j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hw (i+1)]
      ring
    _ = _ := by rw [h, mul_one]

theorem reduce {E : Type} [Fintype E] (m s : ℕ) (θ Z : ℝ) (d : ℕ → ℕ)
    (x w : ℕ → ℝ) (p q : E → ℕ) (z : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ 3/2)
    (hd : ∀ i ∈ range m, (d (i+1):ℝ)*x (i+1) ≤ 3/2)
    (hw : ∀ i, w i = log 2 * x i) (hs : 0 < w s) (h1 : w s ≤ 1) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (hz : ∀ j : Fin (m+1), 0 < ∑ i : Fin m, b x (i.val+1) j.val * z i)
    (total : ∑ i, z i = Z)
    (entropy : ∀ j : Fin (m+1),
      (2*steps x w p j.val - drift x w p q j.val)*log 2 ≤
      mass x w m j.val * log (∑ i : Fin m, b x (i.val+1) j.val * z i)
      + charge x m j.val + 2*log 2*steps x w p j.val -
      weightedCost d x w m j.val - θ*steps x w p j.val) :
    θ * ((∑ e, w (p e))) ≤ (log 2 / exp 1) * (Z) := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [← step_sum m x w p hx hp, ← Fin.sum_univ_eq_sum_range]
  refine SuffixBridge.large m θ Z d
    (fun j : Fin (m+1) => c x j.val) (fun j => mass x w m j.val)
    (fun j => drift x w p q j.val)
    (fun j => (2*steps x w p j.val - drift x w p q j.val)*log 2)
    (fun j => charge x m j.val) (fun j => weightedCost d x w m j.val)
    (fun j => steps x w p j.val) (fun (i : Fin m) j => b x (i.val+1) j.val)
    z x hx hm hd ?_ ?_ ?_ hz ?_ (fun _ => le_rfl) entropy ?_ ?_ ?_ total
  · intro j
    unfold c
    split
    · exact zero_le_one
    · exact hx _
  · intro j
    unfold mass
    exact sum_nonneg fun i _ => mul_nonneg ((hw _).symm ▸ mul_nonneg hl (hx (i+1))) (nonneg hx _ _)
  · intro j
    unfold mass
    simp_rw [hw, mul_assoc, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (capacity hx m j.val) hl).trans_eq (mul_one _)
  · intro i
    rw [Fin.sum_univ_eq_sum_range (fun j => c x j * b x (i.val+1) j)]
    exact rowFull hx i.isLt
  · rw [Fin.sum_univ_eq_sum_range (fun j => c x j * charge x m j)]
    exact charge_sum x m
  · rw [Fin.sum_univ_eq_sum_range (fun j => c x j * drift x w p q j)]
    exact transport m s x w p q hx hs h1 sink hp ho reach balance
  · rw [Fin.sum_univ_eq_sum_range (fun j => c x j * (weightedCost d x w m j))]
    exact mass_sum d m x w hx hw

end
end SuffixFlow


-- Source: Left to Solve desk note #7388 by @tgg6956g2z-bot
open Real Set

namespace EdgeEntropy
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



namespace FlowCube
open Real Finset SuffixRows SuffixFlow SuffixTransport EdgeEntropy
noncomputable section

def z (θ : ℝ) (d : ℕ → ℕ) (i : ℕ) := exp (SuffixConstants.degreeCost (d i)) * (exp θ/4)^(d i)

theorem zpos (θ : ℝ) (d : ℕ → ℕ) (i : ℕ) : 0 < z θ d i := by
  unfold z
  positivity

theorem logz (θ : ℝ) (d : ℕ → ℕ) (i : ℕ) :
    log (z θ d i) = SuffixConstants.degreeCost (d i) + (θ-2*log 2)*d i := by
  have hf : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  unfold z
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow, log_div (by positivity)
    (by positivity), log_exp, hf]
  ring

theorem edge_lower {E : Type} [Fintype E] (p q : E → ℕ) (x w : ℕ → ℝ) (j : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (ho : ∀ e, p e ≤ q e) (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0) :
    (2*steps x w p j - drift x w p q j)*log 2 ≤
      ∑ e, h (w (p e)*b x (p e) j) (w (q e)*b x (q e) j) := by
  unfold steps drift
  rw [mul_sum, ← sum_sub_distrib, sum_mul]
  apply sum_le_sum
  intro e _
  by_cases ha : w (p e)*b x (p e) j = 0
  · simp [ha,h]
  have hp := left_ne_zero_of_mul ha
  have hj := right_ne_zero_of_mul ha
  have hj' : j ≤ p e := le_of_not_gt (fun ht => hj (off _ _ ht))
  have hne := (ratio hx (p e) (q e) j (ho e) hj' hj).1
  exact entropy_edge _ _ (lt_of_le_of_ne (mul_nonneg (hw _) (SuffixRows.nonneg hx _ _)) (Ne.symm ha))
    (mul_pos (lt_of_le_of_ne (hw _) (reach e hp).symm)
      (lt_of_le_of_ne (SuffixRows.nonneg hx _ _) hne.symm))

theorem reference_sum (θ : ℝ) {E : Type} [Fintype E] (p : E → ℕ) (d : ℕ → ℕ) (m j : ℕ) (x w : ℕ → ℝ)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (hw : ∀ i, w i = log 2 * x i) :
    (∑ i ∈ range m, w (i+1) * b x (i+1) j * log (b x (i+1) j * z θ d (i+1))) =
      -charge x m j + weightedCost d x w m j + (θ-2*log 2)*steps x w p j := by
  unfold steps weightedCost charge
  rw [deg (fun i => w i * b x i j), ← sum_neg_distrib, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases he : b x (i+1) j = 0
  · simp [he]
  rw [log_mul he (zpos θ _ _).ne', logz, hw]
  ring

theorem entropy_upper (θ : ℝ) {E : Type} [Fintype E] (n m j : ℕ) (r : Cube n ≃ Fin m)
    (p q : E → ℕ) (d : ℕ → ℕ) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = log 2 * x i)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1))) :
    (∑ e, h (w (p e)*b x (p e) j) (w (q e)*b x (q e) j)) ≤
      mass x w m j * log (∑ i : Fin m, b x (i.val+1) j * z θ d (i.val+1))
      + charge x m j + 2*log 2*steps x w p j -
      weightedCost d x w m j - θ*steps x w p j := by
  let a := fun i => w i * b x i j
  let y := fun i => b x i j * z θ d i
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    unfold a
    rw [hw]
    exact mul_nonneg (mul_nonneg (log_nonneg (by norm_num)) (hx i)) (SuffixRows.nonneg hx i j)
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (SuffixRows.nonneg hx i j) (zpos θ d i).le
  have hs : ∀ i, 0 < a i → 0 < y i := by
    intro i hi
    exact mul_pos (lt_of_le_of_ne (SuffixRows.nonneg hx i j)
      (right_ne_zero_of_mul hi.ne').symm) (zpos θ d i)
  have hg := cube_gibbs (fun v => a ((r v).val+1)) (fun v => y ((r v).val+1))
    (fun _ => ha _) (fun _ => hy _) (fun _ => hs _)
  have sumR (f : ℕ → ℝ) : (∑ v, f ((r v).val+1)) = ∑ i ∈ range m, f (i+1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp r (fun i => f (i.val+1))
  rw [sumR a, sumR y, sumR (fun i => a i * log (y i))] at hg
  rw [graph a, Fin.sum_univ_eq_sum_range (fun i => b x (i+1) j * z θ d (i+1))]
  refine hg.trans ?_
  dsimp only [a,y]
  rw [reference_sum θ p d m j x w deg hw]
  unfold mass
  linarith only

theorem ordered {E : Type} [Fintype E] (n m s : ℕ) (θ : ℝ) (r : Cube n ≃ Fin m)
    (w : ℕ → ℝ) (p q : E → ℕ) (d : ℕ → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hs : 0 < w s) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e < q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1)))
 :
    θ * ((∑ e, w (p e))) ≤ (log 2 / exp 1) * (∑ i ∈ range m, FlowCube.z θ d (i+1)) := by
  let x := fun i => w i / log 2
  have hx : ∀ i, 0 ≤ x i := fun i => (SuffixBridge.scaled _ (hw i) (hw1 i)).1
  have hm : ∀ i, x i ≤ 3/2 := fun i => (SuffixBridge.scaled _ (hw i) (hw1 i)).2
  have hscale : ∀ i, w i = log 2 * x i := fun i =>
    (mul_div_cancel₀ (w i) (log_pos (by norm_num : (1:ℝ)<2)).ne').symm
  have hlast : ∀ i j : ℕ, j ≤ i → 0 < b x i j := by
    intro i
    induction i with
    | zero =>
      intro j hj
      have hj' : j = 0 := by omega
      simp [b,hj']
    | succ i ih =>
      intro j hj
      rw [b]
      apply div_pos _ (positiveDen hx _)
      split
      · exact zero_lt_one
      · exact ih j (by omega)
  have hmp : 0 < m := by
    have h := (r (fun _ => false)).isLt
    omega
  have hd (i : ℕ) (hi : i ∈ range m) : (d (i+1):ℝ)*x (i+1) ≤ 3/2 := by
    have h := CostRefinement.capacity m s w p q d hw ho balance deg i hi
    unfold x
    rw [← mul_div_assoc]
    exact (SuffixBridge.scaled _ (mul_nonneg (by positivity) (hw _)) h).2
  refine SuffixFlow.reduce m s θ _ d x w p q (fun i => z θ d (i.val+1)) hx hm hd hscale
    hs (hw1 s) sink hp (fun e => (ho e).le) reach balance ?_ ?_ ?_
  · intro j
    let i : Fin m := ⟨m-1,by omega⟩
    have hi : i.val+1 = m := Nat.sub_add_cancel hmp
    refine sum_pos' (fun t _ => mul_nonneg (SuffixRows.nonneg hx _ _) (zpos θ _ _).le)
      ⟨i,mem_univ i,?_⟩
    rw [hi]
    exact mul_pos (hlast _ _ (Nat.le_of_lt_succ j.isLt)) (zpos θ _ _)
  · rw [Fin.sum_univ_eq_sum_range (fun i => z θ d (i+1))]

  · intro j
    exact (edge_lower p q x w j.val hx hw (fun e => (ho e).le) reach).trans
      (entropy_upper θ n m j.val r p q d x w hx hscale deg graph)

end
end FlowCube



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

namespace OrderedWalk
open Finset Real EdgeEntropy

/-- The large-dimension bound in terms of the graph and Bellman equation.
    Vertices are indexed by 1 through m, in topological order. -/
theorem upper {E : Type} [Fintype E] (n m s : ℕ) (θ : ℝ)
    (r : Cube n ≃ Fin m) (p q : E → ℕ) (d : ℕ → ℕ)
    (order : ∀ e, p e < q e) (endpt : ∀ e, q e ≤ m)
    (live : ∀ i, 1 ≤ i → i < m → (out p i).Nonempty)
    (hs : 1 ≤ s) (hm : s ≤ m)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1)))

    (F : ℕ → ℝ) (sink : F m = 0)
    (bellman : ∀ i : ℕ, ∑ e ∈ out p i, (F i - F (q e) - 1) = 0) :
    θ * (F s) ≤ (log 2 / exp 1) * (∑ i ∈ range m, FlowCube.z θ d (i+1)) := by
  obtain ⟨w, hw⟩ := exists_flow p q m order endpt live s hs hm
  rw [expected hw F sink bellman]
  exact FlowCube.ordered n m s θ r w p q d hw.1 hw.2.1 hw.2.2.2.1 hw.2.2.2.2.1
    (fun e => (order e).le.trans (endpt e)) order
    (reach hw) hw.2.2.2.2.2 deg graph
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

open Real in
theorem weighted {n : ℕ} (O : AUSO n) (v : Cube n) (θ : ℝ) :
    θ * (expSteps O v) ≤ (log 2 / exp 1) * (∑ i ∈ range (2^n), FlowCube.z θ (degrees O) (i+1)) := by
  have h := OrderedWalk.upper n (2^n) (idx O v) θ (topoEquiv O).symm
    (src O) (dst O) (degrees O) (arc_order O)
    (fun e => (topoRank O (flipAt e.1 e.2.val)).isLt) (live_arc O)
    (Nat.succ_pos _) (topoRank O v).isLt
    (count_arc O) (edge_match O)
    (value O) (walk_sink O) (walk_bellman O)
  simpa only [value, read_idx] using h



open Real in
theorem tilted {n : ℕ} (O : AUSO n) (v : Cube n) (θ : ℝ) :
    θ * expSteps O v ≤ (log 2 / exp 1) * (exp (13/6) * (1+exp θ/4)^n) := by
  refine (weighted O v θ).trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (log_nonneg (by norm_num)) (exp_pos _).le))
  rw [← histogram O, mul_sum]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (min_le_left _ _)) (by positivity)

open Real in
theorem refined_prefactor {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 0 < n) :
    expSteps O v ≤ log 2 * exp 2 / 5 * (n+15/2) * (5/4:ℝ)^n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let θ := log (1+5/(n:ℝ))
  let y := exp θ / 4
  have hy : 0 < y := by unfold y; positivity
  have ht : 5/((n:ℝ)+5) ≤ θ := by
    unfold θ
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    apply le_of_eq
    field_simp
    ring
  have ht' : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have hp : (1+y)^n ≤ (5/4:ℝ)^n * exp 1 := by
    unfold y θ
    rw [exp_log (by positivity), show 1+ (1+5/(n:ℝ))/4 = (5/4)*(1/(n:ℝ)+1) by ring, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(n:ℝ))) n
    rwa [← exp_nat_mul, mul_one_div_cancel hn'.ne'] at h
  let d := degrees O
  have hsum : (∑ i ∈ range (2^n), FlowCube.z θ d (i+1)) ≤
      exp 2 * ((1+y)^n * (1 + 5/(2*((n:ℝ)+5)))) := by
    calc
      _ ≤ ∑ i ∈ range (2^n), exp 2 * (y^(d (i+1)) +
          (1/(2*y)) * (y^(d (i+1)+1) / ((d (i+1):ℝ)+1))) := by
        apply sum_le_sum
        intro i _
        unfold FlowCube.z SuffixConstants.degreeCost
        refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (min_le_right _ _)) (by positivity : 0 ≤ y^(d (i+1)))).trans_eq ?_
        rw [exp_add, exp_log (by positivity), pow_succ]
        field_simp
      _ = exp 2 * ((1+y)^n + (1/(2*y)) * (((1+y)^(n+1)-1) / ((n:ℝ)+1))) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, CostRefinement.primitive n _ d (histogram O), show ∑ i ∈ range (2^n), y^(d (i+1)) = (1+y)^n from histogram O y]
      _ ≤ exp 2 * ((1+y)^n + (1/(2*y)) * ((1+y)^(n+1) / ((n:ℝ)+1))) := by
        gcongr
        exact sub_le_self _ zero_le_one
      _ = _ := by
        rw [pow_succ, show 1/(2*y)*((1+y)^n*(1+y)/((n:ℝ)+1)) =
            (1+y)^n * (5/(2*((n:ℝ)+5))) by
              unfold y θ
              rw [exp_log (by positivity)]
              field_simp
              ring]
        ring
  have hl : 0 < log 2 := log_pos (by norm_num)
  apply le_of_mul_le_mul_left _ ht'
  refine (weighted O v θ).trans ?_
  calc
    _ ≤ (log 2 / exp 1) * (exp 2 * ((1+y)^n * (1+5/(2*((n:ℝ)+5))))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (log 2 / exp 1) * (exp 2 * (((5/4:ℝ)^n * exp 1) * (1+5/(2*((n:ℝ)+5))))) := by gcongr
    _ = 5/((n:ℝ)+5) * (log 2 * exp 2 / 5 * (n+15/2) * (5/4:ℝ)^n) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

theorem overlap_bound {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 7 ≤ n) :
    expSteps O v ≤ (1769163/1000000:ℝ)^n :=
  SuffixConstants.tail n hn _ (tilted O v (1/2))

open Real in
theorem linear_prefactor {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 0 < n) :
    expSteps O v ≤ log 2 * exp (13/6) / 5 * (n+5) * (5/4:ℝ)^n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let θ := log (1+5/(n:ℝ))
  have ht : 5/((n:ℝ)+5) ≤ θ := by
    unfold θ
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    apply le_of_eq
    field_simp
    ring
  have ht' : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have hp : (1+exp θ/4)^n ≤ (5/4:ℝ)^n * exp 1 := by
    unfold θ
    rw [exp_log (by positivity), show 1+ (1+5/(n:ℝ))/4 = (5/4)*(1/(n:ℝ)+1) by ring, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(n:ℝ))) n
    rwa [← exp_nat_mul, mul_one_div_cancel hn'.ne'] at h
  apply le_of_mul_le_mul_left _ ht'
  refine (tilted O v θ).trans ?_
  have hl : 0 < log 2 := log_pos (by norm_num)
  calc
    _ ≤ (log 2 / exp 1) * (exp (13/6) * ((5/4:ℝ)^n * exp 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = 5/((n:ℝ)+5) * (log 2 * exp (13/6) / 5 * (n+5) * (5/4:ℝ)^n) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)


end
end SuffixAUSO

/-!
Uniform refinement of the Random-Edge upper bound. Builds on the proof
from PR #696 by @jamesl34j, LocalFlow from #9586 by @tgg6956g2z-bot,
and #11228 and #11255 by @UplinkDimitri. Statement from #12.
Keep both endpoints in the entropy accounting, and tighten the
geometric remainder for large dimensions. The integral cases 1 to 53
use a cubic lower bound on the logarithm and exact rational arithmetic.
-/
namespace LocalFlow
open Real Finset SuffixRows SuffixTransport SuffixFlow EdgeEntropy FlowCube
open Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

def penalty (x : ℝ) (k : ℕ) := log x + 2 * log 2 * k

def bill (x w : ℕ → ℝ) (d : ℕ → ℕ) (m j : ℕ) :=
  ∑ i ∈ range m, penalty (x (i+1)) (d (i+1)) * (w (i+1)*b x (i+1) j)

theorem per_label {E : Type} [Fintype E] (n m j : ℕ) (r : Bio.RandomEdgeAUSO.Cube n ≃ Fin m)
    (p q : E → ℕ) (d : ℕ → ℕ) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = log 2 * x i)
    (ho : ∀ e, p e ≤ q e) (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1))) :
    bill x w d m j ≤ charge x m j + log 2 * drift x w p q j := by
  let a := fun i => w i * b x i j
  let y := fun i => x i * b x i j
  have hwp : ∀ i, 0 ≤ w i := fun i => (hw i).symm ▸ mul_nonneg (log_nonneg (by norm_num)) (hx i)
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (hwp i) (SuffixRows.nonneg hx i j)
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (hx i) (SuffixRows.nonneg hx i j)
  have hs : ∀ i, 0 < a i → 0 < y i := by
    intro i hi
    unfold a at hi
    rw [hw, mul_assoc] at hi
    exact pos_of_mul_pos_right hi (log_nonneg (by norm_num))
  have hg := cube_gibbs (fun v => a ((r v).val+1)) (fun v => y ((r v).val+1))
    (fun _ => ha _) (fun _ => hy _) (fun _ => hs _)
  have sumR (f : ℕ → ℝ) : (∑ v, f ((r v).val+1)) = ∑ i ∈ range m, f (i+1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp r (fun i => f (i.val+1))
  rw [sumR a, sumR y, sumR (fun i => a i * log (y i))] at hg
  have he := edge_lower p q x w j hx hwp ho reach
  rw [graph a] at he
  have hc := mul_nonpos_of_nonneg_of_nonpos
    (sum_nonneg (s := range m) fun i _ => ha (i+1))
    (log_nonpos (sum_nonneg (s := range m) fun i _ => hy (i+1)) (capacity hx m j))
  have eq : (∑ i ∈ range m, a (i+1) * log (y (i+1))) =
      bill x w d m j - charge x m j - 2*log 2*steps x w p j := by
    unfold steps bill charge
    rw [deg (fun i => w i * b x i j), mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [a,y,penalty]
    rw [hw]
    by_cases hx0 : x (i+1) = 0
    · simp [hx0]
    by_cases hb0 : b x (i+1) j = 0
    · simp [hb0]
    rw [log_mul hx0 hb0]
    ring
  rw [eq] at hg
  linarith only [hg,he,hc]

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

theorem end_cost (x : ℝ) (hx : 0 < x) (hm : x ≤ 3/2) :
    (2+x)*log (1+x) - log (1+x) - x*log x ≤ 7/4 := by
  have h := log_le_sub_one_of_pos (show 0 < (1+x)/2 by positivity)
  have g := log_le_sub_one_of_pos (show 0 < (1+x)/(2*x) by positivity)
  rw [log_div (by positivity) (by norm_num)] at h
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hx.ne'] at g
  have r := mul_le_mul_of_nonneg_left g hx.le
  rw [mul_sub, mul_sub, show x * ((1+x)/(2*x)) = (1+x)/2 by field_simp] at r
  have hl : log 2 ≤ 7/10 := by linarith only [log_two_lt_d9]
  linarith only [h,r,hm, mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+x by positivity)]

theorem start (s : ℕ) (hs : 0 < s) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : w s = log 2 * x s) (hp : 0 < w s) (h1 : w s ≤ 1) :
    7/8 ≤ prefixCost x s - log (w s) := by
  have pref : log (1+x s) ≤ prefixCost x s := by
    cases s with
    | zero => omega
    | succ k =>
      unfold prefixCost
      rw [sum_range_succ]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
        log_nonneg (le_add_of_nonneg_right (hx _)))
  have h2 : (17:ℝ)/7 ≤ (1+x s)/w s := by
    rw [le_div_iff₀ hp]
    have hxw : w s ≤ 7/10*x s := hw.trans_le
      (mul_le_mul_of_nonneg_right (by linarith only [log_two_lt_d9]) (hx _))
    linarith only [h1,hxw]
  have h3 := log_le_log (by norm_num) h2
  rw [log_div (add_pos_of_pos_of_nonneg zero_lt_one (hx s)).ne' hp.ne'] at h3
  have h4 := EarlierCutoff.log_lower_cubic (10/7) (by norm_num)
  norm_num at h4
  linarith only [pref,h3,h4]

theorem account {E : Type} [Fintype E] (m s : ℕ) (hm : 0 < m) (hs0 : 0 < s) (x w : ℕ → ℝ) (p q : E → ℕ) (d : ℕ → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = log 2 * x i)
    (hs : 0 < w s) (h1 : w s ≤ 1) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (hl : ∀ j, bill x w d m j ≤ charge x m j + log 2 * drift x w p q j) :
    ∑ i ∈ range m, x (i+1)*penalty (x (i+1)) (d (i+1)) + log (1+x m) + 7/8 ≤
      ∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1)) := by
  have L := log_pos (show (1:ℝ)<2 by norm_num)
  have hc (j : ℕ) : 0 ≤ c x j := by
    unfold c
    split
    · exact zero_le_one
    · exact hx _
  have a := sum_le_sum (s := range (m+1)) fun j _ => mul_le_mul_of_nonneg_left (hl j) (hc j)
  have eq : (∑ j ∈ range (m+1), c x j * bill x w d m j) =
      log 2 * ∑ i ∈ range m, x (i+1)*penalty (x (i+1)) (d (i+1)) := by
    unfold bill
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    conv_rhs => rw [← mul_one (log 2 * _), ← rowFull hx (show i+1 ≤ m from mem_range.mp hi), mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hw]
    ring
  simp only [eq, mul_add, mul_left_comm (c x _) (log 2), sum_add_distrib, ← mul_sum, charge_sum] at a
  have b := (transport_exact m s x w p q hx sink hp ho reach balance).le
  have g := start s hs0 x w hx (hw s) hs h1
  apply le_of_mul_le_mul_left _ L
  rw [mul_add]
  have e := mul_le_mul_of_nonneg_left (end_entropy hx m hm) L.le
  have t := mul_le_mul_of_nonneg_left b L.le
  have comb : (∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1))) =
      (∑ i ∈ range m, (1+x (i+1))*log (1+x (i+1))) + prefixCost x m := by
    unfold prefixCost
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [comb]
  linarith only [a,e,t,mul_le_mul_of_nonneg_left g L.le]

set_option maxHeartbeats 800000 in
theorem scalar (x t : ℝ) (hx : 0 ≤ x) (hm : x ≤ 3/2) (ht : 0 < t) :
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
  have hq : 0 ≤ 12-9*x+x^2 := by nlinarith [sq_nonneg (x-3/2)]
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

theorem bulk (x θ : ℝ) (k : ℕ) (hx : 0 ≤ x) (hm : x ≤ 3/2) :
    θ*(k*x) ≤ exp 1*(exp θ/4)^k + 1/6*(exp 1)^3*((exp θ/4)^3)^k +
      x * penalty x k - (2+x)*log (1+x) := by
  have h := AllSizes.scalar x (exp 1*(exp θ/4)^k) hx hm (by positivity)
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow,
    log_div (by positivity) (by norm_num), log_exp,
    show log 4 = 2 * log 2 by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num,
    mul_pow, ← pow_mul, mul_comm k, pow_mul] at h
  unfold penalty
  linarith

theorem row_bound (m : ℕ) (θ : ℝ) (x : ℕ → ℝ) (d : ℕ → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ 3/2)
    (hp : 0 < m) (hl : 0 < x m) (hd : d m = 0)
    (ha : ∑ i ∈ range m, x (i+1)*penalty (x (i+1)) (d (i+1)) + log (1+x m) + 7/8 ≤
      ∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1))) :
    θ * (∑ i ∈ range m, (d (i+1):ℝ)*x (i+1)) ≤
      exp 1*((∑ i ∈ range m, (exp θ/4)^(d (i+1)))-1) + 7/8 +
      1/6*(exp 1)^3*((∑ i ∈ range m, ((exp θ/4)^3)^(d (i+1)))-1) := by
  cases m with
  | zero => omega
  | succ k =>
    have S := sum_le_sum (s := range k) fun i _ =>
      bulk (x (i+1)) θ (d (i+1)) (hx _) (hm _)
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum] at S
    simp only [sum_range_succ, hd, Nat.cast_zero, pow_zero, zero_mul, add_zero] at ha ⊢
    rw [show penalty (x (k+1)) 0 = log (x (k+1)) by simp [penalty]] at ha
    linarith only [S,ha,end_cost _ hl (hm _)]

theorem estimate {n : ℕ} (O : AUSO n) (v : Cube n) (θ : ℝ) :
    θ * expSteps O v ≤ log 2 * (exp 1*((1+exp θ/4)^n-1) + 7/8 +
      1/6*(exp 1)^3*((1+(exp θ/4)^3)^n-1)) := by
  have ht (e : Arc O) : dst O e ≤ 2^n := (topoRank O (flipAt e.1 e.2.val)).isLt
  obtain ⟨w, hw⟩ := exists_flow (src O) (dst O) (2^n) (arc_order O) ht
    (live_arc O) (idx O v) (Nat.succ_pos _) (topoRank O v).isLt
  have he := expected hw (value O) (walk_sink O) (walk_bellman O)
  rw [value, read_idx, count_arc] at he
  have hr := reach hw
  obtain ⟨hw0,hw1,_,hs,sink,hb⟩ := hw
  let x := fun i => w i / log 2
  have hx : ∀ i, 0 ≤ x i := fun i => (SuffixBridge.scaled _ (hw0 i) (hw1 i)).1
  have hm : ∀ i, x i ≤ 3/2 := fun i => (SuffixBridge.scaled _ (hw0 i) (hw1 i)).2
  have L := log_pos (by norm_num : (1:ℝ) < 2)
  have sc (i : ℕ) : w i = log 2 * x i := (mul_div_cancel₀ (w i) L.ne').symm
  have hp : 0 < 2^n := by positivity
  have ho (e : Arc O) := (arc_order O e).le
  have A := account (2^n) (idx O v) hp (Nat.succ_pos _) x w (src O) (dst O) (degrees O) hx sc hs
    (hw1 _) sink (fun e => (ho e).trans (ht e)) ho hr hb
    (fun j => per_label n _ j (topoEquiv O).symm _ _ _ x w hx sc ho hr
      (count_arc O) (edge_match O))
  have hl : 0 < x (2^n) := by unfold x; rw [sink]; positivity
  have hd : degrees O (2^n) = 0 := by
    rw [degrees, ← idx_last O, read_idx, outIdx_globalSink, Finset.card_empty]
  have B := row_bound _ θ _ _ hx hm hp hl hd A
  rw [histogram, histogram] at B
  have eq : expSteps O v = log 2 * ∑ i ∈ range (2^n), (degrees O (i+1):ℝ)*x (i+1) := by
    rw [he, mul_sum]
    exact sum_congr rfl fun i _ => by rw [sc]; ring
  rw [eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left B L.le


theorem relaxed {n : ℕ} (O : AUSO n) (v : Cube n) (θ : ℝ) :
    θ * expSteps O v ≤ log 2 *
      (exp 1*(1+exp θ/4)^n + 1/6*(exp 1)^3*(1+(exp θ/4)^3)^n) := by
  refine (estimate O v θ).trans (mul_le_mul_of_nonneg_left ?_ (log_nonneg (by norm_num)))
  linarith only [exp_one_gt_d9, pow_nonneg (exp_pos 1).le 3]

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

theorem budget (n : ℕ) (hn : 54 ≤ n) :
    ((n:ℝ)+5/2) * (1/(1+1/(2*(n+1:ℝ))) + 11/24*(409/500:ℝ)^n) ≤
      (1+25/(12*((n:ℝ)+5/2)^2)) * ((n:ℝ)+2-5/(2*((n:ℝ)+2))) := by
  have h : (54:ℝ) ≤ n := by exact_mod_cast hn
  have g := geom n hn
  rw [mul_add]
  refine (add_le_add (le_refl _) (show ((n:ℝ)+5/2)*(11/24*(409/500:ℝ)^n) ≤
    (1/32) / ((n:ℝ)+5/2) from ?_)).trans ?_
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) g
    ring
  · obtain ⟨t, ht, eq⟩ := exists_nonneg_add_of_le h
    rw [← eq]
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

theorem factor_pos (n : ℕ) :
    0 < (n:ℝ)+2-5/(2*((n:ℝ)+2)) := by
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem large_bound {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 54 ≤ n) :
    expSteps O v ≤ log 2 * exp 2 / 5 * ((n:ℝ)+2-5/(2*((n:ℝ)+2))) * (5/4:ℝ)^n := by
  have h54 : (54:ℝ) ≤ n := by exact_mod_cast hn
  have hf := factor_pos n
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
  have h := (AllSizes.relaxed O v θ).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hmain (exp_pos 1).le)
      (mul_le_mul he hsmall (by positivity) (by positivity))) hl.le)
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) ht)
  refine h.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  have hb : m * (1/a + 11/24*(409/500:ℝ)^n) ≤ z * ((n:ℝ)+2-5/(2*((n:ℝ)+2))) := budget n hn
  rw [show exp 2 = exp 1 ^ 2 by rw [sq, ← exp_add]; norm_num]
  calc
    _ = (log 2 * exp 1 ^ 2 * B / m) * (m * (1/a + 11/24*(409/500:ℝ)^n)) := by
      field_simp
    _ ≤ (log 2 * exp 1 ^ 2 * B / m) * (z * ((n:ℝ)+2-5/(2*((n:ℝ)+2)))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by unfold B; field_simp
end EarlierCutoff

namespace AllSizes
open Real Bio.RandomEdgeAUSO

set_option maxHeartbeats 6500000 in
theorem finite_bound (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 53) :
    let θ := log (1+5/((n:ℝ)+2))
    let y := exp θ/4
    exp 1*((1+y)^n-1) + 7/8 + 1/6*(exp 1)^3*((1+y^3)^n-1) ≤
      θ * (exp 2/5 * ((n:ℝ)+2-5/(2*((n:ℝ)+2))) * (5/4:ℝ)^n) := by
  intro θ y
  have hf := EarlierCutoff.factor_pos n
  let x := 5/((n:ℝ)+2)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : y = (1+x)/4 := by unfold y θ x; rw [exp_log (by positivity)]
  have e1 : exp 1 ≤ 2.7183 := by linarith only [exp_one_lt_d9]
  have e2 : 7.389 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith only [exp_one_gt_d9]
  have e3 : 1/6*(exp 1)^3 ≤ 3.348 := by
    linarith only [pow_le_pow_left₀ (exp_pos _).le e1 3]
  rw [hy]
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right e1 (sub_nonneg.mpr (one_le_pow₀
      (le_add_of_nonneg_right (by positivity : 0 ≤ (1+x)/4))))) le_rfl)
    (mul_le_mul_of_nonneg_right e3 (sub_nonneg.mpr (one_le_pow₀
      (le_add_of_nonneg_right (by positivity : 0 ≤ ((1+x)/4)^3)))))) ?_
  refine le_trans ?_ (mul_le_mul (EarlierCutoff.log_lower_cubic x hx)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right e2 (by norm_num)) (by positivity)) (by positivity))
    (by positivity) (log_nonneg (le_add_of_nonneg_right hx)))
  unfold x
  interval_cases n <;> norm_num

theorem corrected {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ log 2 * exp 2 / 5 * ((n:ℝ)+2-5/(2*((n:ℝ)+2))) * (5/4:ℝ)^n := by
  by_cases h : 54 ≤ n
  · exact EarlierCutoff.large_bound O v h
  by_cases hn : n = 0
  · subst n
    have H := SuffixAUSO.expSteps_le_pow_sub_one O v
    norm_num at H
    exact H.trans (by have hp := log_pos (by norm_num : (1:ℝ) < 2); have hf := EarlierCutoff.factor_pos 0; positivity)
  let θ := log (1+5/((n:ℝ)+2))
  have ht : 0 < θ := log_pos (lt_add_of_pos_right _ (by positivity))
  apply le_of_mul_le_mul_left _ ht
  exact (estimate O v θ).trans ((mul_le_mul_of_nonneg_left
    (finite_bound n (by omega) (by omega)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans_eq
    (by unfold θ; ring))

theorem uniform {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ (1769163/1000000:ℝ)^n := by
  by_cases h : n ≤ 5
  · exact SuffixAUSO.sharp_small h O v
  by_cases h' : 7 ≤ n
  · exact SuffixAUSO.overlap_bound O v h'
  have hn : n = 6 := by omega
  subst n
  refine (AllSizes.corrected O v).trans ?_
  have a : log 2 ≤ 7/10 := by linarith only [log_two_lt_d9]
  have b : exp 2 ≤ 37/5 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith only [exp_one_lt_d9,exp_pos 1]
  have c := mul_le_mul a b (exp_pos _).le (by norm_num)
  norm_num
  linarith only [c]

theorem both {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ min ((1769163/1000000:ℝ)^n)
      (log 2 * exp 2 / 5 * ((n:ℝ)+2-5/(2*((n:ℝ)+2))) * (5/4:ℝ)^n) :=
  le_min (AllSizes.uniform O v) (AllSizes.corrected O v)

end AllSizes

/-!
Quadratic entropy correction for Random-Edge by @jamesl34j.
Starts from @UplinkDimitri's #12965, assembled from #12959 through #12964
on PR #696 (43ac7020). Earlier steps include #11228, #11255 and @tgg6956g2z-bot's
#9586. The expanded scale interval below reuses the scalar proof of #12965.

For a positive edge ratio t = head / tail, keeping a quadratic remainder
in log t on [3/10,1] yields an affine lower bound for h(1,t) at any
parameter r in [0,2/5]. The scale is L-gain*r and the loss in the intercept
is only gain*r^2/2, where L = log 2. Rescale the suffix labels to match.
Theorems TiltFlow.estimate and TiltNumbers.all_dimensions use this saving.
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
open Real Finset SuffixRows SuffixTransport SuffixFlow EdgeEntropy FlowCube TiltEdge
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

theorem per_label (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2/5) (hL : 0 < slope t) {E : Type} [Fintype E] (n m j : ℕ) (r : Bio.RandomEdgeAUSO.Cube n ≃ Fin m)
    (p q : E → ℕ) (d : ℕ → ℕ) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = slope t * x i)
    (ho : ∀ e, p e ≤ q e) (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1))) :
    debt t x w d m j ≤ fee t x m j + slope t * drift x w p q j := by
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
  have hc := mul_nonpos_of_nonneg_of_nonpos
    (sum_nonneg (s := range m) fun i _ => ha (i+1))
    (log_nonpos (sum_nonneg (s := range m) fun i _ => hy (i+1)) (capacity hx m j))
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

theorem start (t : ℝ) (ht : 0 ≤ t) (s : ℕ) (hs : 0 < s) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : w s = slope t * x s) (hp : 0 < w s) (h1 : w s ≤ 1) :
    7/8 ≤ prefixCost x s - log (w s) := by
  have pref : log (1+x s) ≤ prefixCost x s := by
    cases s with
    | zero => omega
    | succ k =>
      unfold prefixCost
      rw [sum_range_succ]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
        log_nonneg (le_add_of_nonneg_right (hx _)))
  have h2 : (17:ℝ)/7 ≤ (1+x s)/w s := by
    rw [le_div_iff₀ hp]
    have hxw : w s ≤ 7/10*x s := hw.trans_le
      (mul_le_mul_of_nonneg_right (by unfold TiltEdge.slope; linarith only [log_two_lt_d9, mul_nonneg gain_pos.le ht]) (hx _))
    linarith only [h1,hxw]
  have h3 := log_le_log (by norm_num) h2
  rw [log_div (add_pos_of_pos_of_nonneg zero_lt_one (hx s)).ne' hp.ne'] at h3
  have h4 := EarlierCutoff.log_lower_cubic (10/7) (by norm_num)
  norm_num at h4
  linarith only [pref,h3,h4]

theorem account (t : ℝ) (ht : 0 ≤ t) (L : 0 < slope t) {E : Type} [Fintype E] (m s : ℕ) (hm : 0 < m) (hs0 : 0 < s) (x w : ℕ → ℝ) (p q : E → ℕ) (d : ℕ → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = slope t * x i)
    (hs : 0 < w s) (h1 : w s ≤ 1) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (hl : ∀ j, debt t x w d m j ≤ fee t x m j + slope t * drift x w p q j) :
    ∑ i ∈ range m, x (i+1)*levy t (x (i+1)) (d (i+1)) + log (1+x m) + 7/8 ≤
      ∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1)) := by
  have hc (j : ℕ) : 0 ≤ c x j := by
    unfold c
    split
    · exact zero_le_one
    · exact hx _
  have a := sum_le_sum (s := range (m+1)) fun j _ => mul_le_mul_of_nonneg_left (hl j) (hc j)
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
  simp only [eq, mul_add, mul_left_comm (c x _) (slope t), sum_add_distrib, ← mul_sum, fee_sum] at a
  have b := (transport_exact m s x w p q hx sink hp ho reach balance).le
  have g := start t ht s hs0 x w hx (hw s) hs h1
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
    (2+x)*log (1+x) - log (1+x) - x*log x ≤ 91/50 := by
  have h := log_le_sub_one_of_pos (show 0 < (1+x)/2 by positivity)
  have g := log_le_sub_one_of_pos (show 0 < (1+x)/(2*x) by positivity)
  rw [log_div (by positivity) (by norm_num)] at h
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hx.ne'] at g
  have r := mul_le_mul_of_nonneg_left g hx.le
  rw [mul_sub, mul_sub, show x * ((1+x)/(2*x)) = (1+x)/2 by field_simp] at r
  have hl : log 2 ≤ 6932/10000 := by linarith only [log_two_lt_d9]
  linarith only [h,r,hm, mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+x by positivity)]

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

theorem row_bound (t : ℝ) (m : ℕ) (θ : ℝ) (x : ℕ → ℝ) (d : ℕ → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ 13/8)
    (hp : 0 < m) (hl : 0 < x m) (hd : d m = 0)
    (ha : ∑ i ∈ range m, x (i+1)*levy t (x (i+1)) (d (i+1)) + log (1+x m) + 7/8 ≤
      ∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1))) :
    (θ - loss t) * (∑ i ∈ range m, (d (i+1):ℝ)*x (i+1)) ≤
      exp 1*((∑ i ∈ range m, (exp θ/4)^(d (i+1)))-1) + 189/200 +
      1/6*(exp 1)^3*((∑ i ∈ range m, ((exp θ/4)^3)^(d (i+1)))-1) := by
  cases m with
  | zero => omega
  | succ k =>
    have S := sum_le_sum (s := range k) fun i _ =>
      bulk t (x (i+1)) θ (d (i+1)) (hx _) (hm _)
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum] at S
    simp only [sum_range_succ, hd, Nat.cast_zero, pow_zero, zero_mul, add_zero] at ha ⊢
    rw [show levy t (x (k+1)) 0 = log (x (k+1)) by simp [levy]] at ha
    linarith only [S,ha,end_cost _ hl (hm _)]

theorem estimate {n : ℕ} (O : AUSO n) (v : Bio.RandomEdgeAUSO.Cube n) (θ t : ℝ)
    (ht0 : 0 ≤ t) (htu : t ≤ 2/5) (htl : 8/13 ≤ slope t) :
    (θ - loss t) * expSteps O v ≤ slope t * (exp 1*((1+exp θ/4)^n-1) + 189/200 +
      1/6*(exp 1)^3*((1+(exp θ/4)^3)^n-1)) := by
  have ht (e : Arc O) : dst O e ≤ 2^n := (topoRank O (flipAt e.1 e.2.val)).isLt
  obtain ⟨w, hw⟩ := exists_flow (src O) (dst O) (2^n) (arc_order O) ht
    (live_arc O) (idx O v) (Nat.succ_pos _) (topoRank O v).isLt
  have he := expected hw (value O) (walk_sink O) (walk_bellman O)
  rw [value, read_idx, count_arc] at he
  have hr := reach hw
  obtain ⟨hw0,hw1,_,hs,sink,hb⟩ := hw
  let x := fun i => w i / slope t
  have L : 0 < slope t := by linarith only [htl]
  have hx : ∀ i, 0 ≤ x i := fun i => div_nonneg (hw0 i) L.le
  have hm : ∀ i, x i ≤ 13/8 := fun i => (div_le_iff₀ L).mpr (by linarith only [hw1 i,htl])
  have sc (i : ℕ) : w i = slope t * x i := (mul_div_cancel₀ (w i) L.ne').symm
  have hp : 0 < 2^n := by positivity
  have ho (e : Arc O) := (arc_order O e).le
  have A := account t ht0 L (2^n) (idx O v) hp (Nat.succ_pos _) x w (src O) (dst O) (degrees O) hx sc hs
    (hw1 _) sink (fun e => (ho e).trans (ht e)) ho hr hb
    (fun j => per_label t ht0 htu L n _ j (topoEquiv O).symm _ _ _ x w hx sc ho hr
      (count_arc O) (edge_match O))
  have hl : 0 < x (2^n) := by unfold x; rw [sink]; positivity
  have hd : degrees O (2^n) = 0 := by
    rw [degrees, ← idx_last O, read_idx, outIdx_globalSink, Finset.card_empty]
  have B := row_bound t _ θ _ _ hx hm hp hl hd A
  rw [histogram, histogram] at B
  have eq : expSteps O v = slope t * ∑ i ∈ range (2^n), (degrees O (i+1):ℝ)*x (i+1) := by
    rw [he, mul_sum]
    exact sum_congr rfl fun i _ => by rw [sc]; ring
  rw [eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left B L.le


theorem relaxed {n : ℕ} (O : AUSO n) (v : Bio.RandomEdgeAUSO.Cube n) (θ t : ℝ)
    (ht0 : 0 ≤ t) (htu : t ≤ 2/5) (htl : 8/13 ≤ slope t) :
    (θ - loss t) * expSteps O v ≤ slope t *
      (exp 1*(1+exp θ/4)^n + 1/6*(exp 1)^3*(1+(exp θ/4)^3)^n) := by
  refine (estimate O v θ t ht0 htu htl).trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [htl]))
  linarith only [exp_one_gt_d9, pow_nonneg (exp_pos 1).le 3]

end
end TiltFlow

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


theorem large_bound {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 54 ≤ n) :
    expSteps O v ≤ log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n := by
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
  have h := (TiltFlow.relaxed O v θ r hr hr' hlr).trans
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
  refine h.trans ?_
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

end TiltNumbers

namespace TiltNumbers
open Real TiltEdge Bio.RandomEdgeAUSO

set_option maxHeartbeats 12500000 in
theorem middle_numbers (n : ℕ) (hn : 6 ≤ n) (hu : n ≤ 53) :
    let x := 5/((n:ℝ)+3/2)
    let r := min (2/5:ℝ) (721/100/((n:ℝ)+1))
    let y := (1+x)/4
    let low := 2*x/(2+x) + 2/3*(x/(2+x))^3 - loss r
    0 < low ∧ (1-193147/693148*r) *
      (2.7183*((1+y)^n-1) + 189/200 + 3.348*((1+y^3)^n-1)) ≤
      low * (7.389/5*((n:ℝ)+199/200)*(5/4:ℝ)^n) := by
  dsimp only
  unfold loss gain
  interval_cases n <;> norm_num [min_def]

theorem middle_bound {n : ℕ} (O : AUSO n) (v : Cube n) (hn : 6 ≤ n) (hu : n ≤ 53) :
    expSteps O v ≤ log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n := by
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
  obtain ⟨hp,hm⟩ := middle_numbers n hn hu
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
  have h := TiltFlow.estimate O v θ r hr hr' (admissible r hr')
  rw [eq] at h
  apply le_of_mul_le_mul_left _ (hp.trans_le ht)
  refine h.trans ?_
  refine le_trans (mul_le_mul (factor r hr) (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right e1 a) (le_refl (189/200:ℝ))) (mul_le_mul_of_nonneg_right e3 b))
    (by positivity) (by positivity)) ?_
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hm hl.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul ht
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right e2 (by norm_num)) (by positivity)) (by positivity))
    (by positivity) (hp.trans_le ht).le) hl.le) ?_
  apply le_of_eq
  ring

theorem small_numbers (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 5) :
    (1769163/1000000:ℝ)^n ≤ log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n := by
  have e2 : 7.389 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith only [exp_one_gt_d9]
  have h2 : 0.693 ≤ log 2 := by linarith only [log_two_gt_d9]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul h2 e2 (by norm_num) (by positivity)) (by norm_num))
    (by positivity)) (by positivity))
  interval_cases n <;> norm_num

theorem all_dimensions {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n := by
  by_cases h : 54 ≤ n
  · exact large_bound O v h
  by_cases h' : 6 ≤ n
  · exact middle_bound O v h' (by omega)
  by_cases h0 : n = 0
  · subst n
    have a := SuffixAUSO.expSteps_le_pow_sub_one O v
    norm_num at a
    have l := log_pos (by norm_num : (1:ℝ) < 2)
    exact a.trans (by positivity)
  exact (AllSizes.uniform O v).trans (small_numbers n (by omega) (by omega))

end TiltNumbers


namespace TiltNumbers
open Real Bio.RandomEdgeAUSO

theorem both {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ min ((1769163/1000000:ℝ)^n)
      (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) :=
  le_min (AllSizes.uniform O v) (TiltNumbers.all_dimensions O v)

end TiltNumbers

theorem Bio.random_edge_auso_semismooth_fitness_landscape.proof :
    type_of% @Bio.random_edge_auso_semismooth_fitness_landscape.statement :=
  Or.inr ⟨(1769163:ℝ)/1000000, by norm_num, by norm_num,
    fun _ O v => (TiltNumbers.both O v).trans (min_le_left _ _)⟩
