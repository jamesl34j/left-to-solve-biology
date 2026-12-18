import Mathlib
import Statements.«random-edge-auso-semismooth-fitness-landscape»

/-!
Random-Edge upper bound by @jamesl34j. See TiltNumbers.both at the end.
The AUSO core below is adapted from @DataCraftsmanAU (#441, #447), for
@ChaloupeMusic's definitions in #12. The small-dimension argument uses
a spline potential with adjacency and parity terms. The larger dimensions
use the suffix entropy method with a quadratic remainder and the unused mass
of each label at the sink.

The suffix method builds on #690 and #696, @tgg6956g2z-bot's entropy
and local estimates (#7388, #7391, #9586), and @UplinkDimitri's transport
identity, scalar and finite estimates (#11228, #11255, #12965). The latter
were reconstructed from notes #12959 through #12964. The quadratic
entropy refinement and two-knot estimate are by @jamesl34j.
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
/-! A two-knot spline with the adjacency and parity terms of #696 at 8471458.
The distance and spline idea comes from @darbybailey (#13139, 682cf893).
Each squared hinge has an increment bounded below by an affine function
of the mass already at a recipient (inc). Two degree-dependent slopes
allow the recipient mass term to be dropped. The sender cost is bounded
by completing a square and using a chord on the final interval (envelope).
This gives rational charges without subdivision or a prefix search. -/
namespace SplineWalk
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

def F (x : ℝ) := 49/16*x^2 - 3/5*hinge (1/4) x - 84/25*hinge (13/24) x

@[simp] theorem F_zero : F 0 = 0 := by norm_num [F,hinge,max_def]

def cost : ℕ → ℝ
  | 1 => 102131/100000
  | 2 => 53106/100000
  | 3 => 27273/100000
  | 4 => 18906/100000
  | 5 => 17892/100000
  | 6 => 17287/100000
  | _ => 0

def left : ℕ → ℝ
  | 1 => 39/50
  | 2 => 35/48
  | _ => 0

def right : ℕ → ℝ
  | 1 => 641/1680
  | _ => 0

def extra (d : ℝ) := max (7/16) (7/4*(min d 2 / d)-7/16)

def slope (d : ℕ) := 49/8 - 6/5*left d - 168/25*right d
def curve (d : ℕ) :=
  49/16 - 3/5*(2*left d-(left d)^2) - 84/25*(2*right d-(right d)^2)
def offset (d : ℕ) := 6/5*left d*(1/4) + 168/25*right d*(13/24)

theorem recipient (d : ℕ) (hd : 1 ≤ d) (hn : d ≤ 6)
    (x a : ℝ) (ha : 0 ≤ a) :
    F (x+a) - F x ≤ slope d*a*x + (curve d*a^2 + offset d*a) := by
  have h : 0 ≤ left d ∧ left d ≤ 1 ∧ 0 ≤ right d ∧ right d ≤ 1 := by
    interval_cases d <;> norm_num [left,right]
  have e := inc (1/4) x a (left d) ha h.1 h.2.1
  have g := inc (13/24) x a (right d) ha h.2.2.1 h.2.2.2
  unfold F slope curve offset
  linarith only [e,g]

theorem spline_sum {n : ℕ} (p : Cube n → ℝ) (T : Finset (Cube n))
    (hd : 1 ≤ T.card) (hn : T.card ≤ 6) (q : ℝ) (hq : 0 ≤ q) :
    (∑ u ∈ T, (F (p u + q/(T.card:ℝ))-F (p u))) ≤
      q * (slope T.card/T.card*(∑ u ∈ T, p u) + curve T.card/T.card*q + offset T.card) := by
  have hp : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  refine (sum_le_sum (s := T) fun u _ =>
    recipient T.card hd hn (p u) (q/T.card) (div_nonneg hq hp.le)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  field_simp
  ring

/-- A concave quadratic on the first piece, then a convex quadratic up to 1.
Bounding the first hinge by a full square lets these two tests cover all q. -/
theorem envelope (A D C q : ℝ) (hq : q ≤ 1)
    (hd : 3/5 < D) (hu : D ≤ 3/5+84/25)
    (mid : (A - 3/10)^2 ≤ 4*(D - 3/5)*(C - 3/80))
    (last : A-D + 3/5*(1-1/4)^2 + 84/25*(1-13/24)^2 ≤ C) :
    A*q-D*q^2 + 3/5*hinge (1/4) q + 84/25*hinge (13/24) q ≤ C := by
  have low (x : ℝ) : A*x-D*x^2 + 3/5*(x-1/4)^2 ≤ C := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(D-3/5) by linarith only [hd])
    linarith only [mid,sq_nonneg (2*(D-3/5)*x-(A-3/10))]
  have ht : hinge (1/4) q ≤ (q-1/4)^2 := by
    unfold hinge
    rw [max_def]
    split
    · simp [sq_nonneg]
    · exact le_rfl
  rcases le_total q (13/24) with h|h
  · have e : hinge (13/24) q = 0 := by
      unfold hinge
      rw [max_eq_right (sub_nonpos.mpr h)]
      norm_num
    rw [e]
    linarith only [low q,ht]
  have e : hinge (13/24) q = (q-13/24)^2 := by
    unfold hinge
    rw [max_eq_left (sub_nonneg.mpr h)]
  rw [e]
  have z := mul_nonneg (sub_nonneg.mpr hu)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq))
  linarith only [ht,z,mul_le_mul_of_nonneg_right (low (13/24)) (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_right last (sub_nonneg.mpr h)]

set_option maxHeartbeats 1200000 in
theorem cap (d : ℕ) (hd : 1 ≤ d) (hn : d ≤ 6)
    (q y : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (hy : 0 ≤ y) :
    q - F q + q * (slope d/d*y + curve d/d*q + offset d) +
      q * (extra d * (1-q-y) - 21/16*y) ≤ cost d := by
  let A := 1+extra d+offset d
  let D := 49/16+extra d-curve d/d
  have h : slope d/d ≤ 21/16+extra d ∧
      3/5 < D ∧ D ≤ 3/5+84/25 ∧
      (A - 3/10)^2 ≤ 4*(D - 3/5)*(cost d - 3/80) ∧
      A-D + 3/5*(1-1/4)^2 + 84/25*(1-13/24)^2 ≤ cost d := by
    unfold A D
    interval_cases d <;> norm_num [slope,curve,offset,left,right,cost,extra,min_def,max_def]
  have e := envelope A D (cost d) q h1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  unfold A D at e
  unfold F
  linarith only [e,mul_le_mul_of_nonneg_right h.1 (mul_nonneg hq hy)]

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

def side {n : ℕ} (p : Cube n → ℝ) (b : Bool) :=
  ∑ u, if parity u = b then p u else 0

theorem sides {n : ℕ} (p : Cube n → ℝ) (b : Bool) :
    side p b + side p (!b) = ∑ u, p u := by
  unfold side
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases b <;> cases parity i <;> simp

theorem spread {n : ℕ} (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (hd : 0 < (T.card:ℝ)) (hp : ∑ u, p u = 1)
    (hT : ∀ u ∈ T, parity u = !(parity v)) :
    (∑ u, send p v T u) = 1 ∧
    side (send p v T) (parity v) = side p (parity v)-p v ∧
    side (send p v T) (!(parity v)) = side p (!(parity v))+p v := by
  have tot := linear p v T hv (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,hp,div_mul_cancel₀ _ hd.ne',sub_add_cancel] at tot
  have s : side (send p v T) (parity v) = side p (parity v) - p v := by
    unfold side
    rw [effect p v T hv (fun u x => if parity u = parity v then x else 0)]
    rw [sum_eq_zero (s := T)]
    · simp [sub_eq_add_neg]
    intro u hu
    have g : parity u ≠ parity v := by rw [hT u hu]; cases parity v <;> decide
    simp [g]
  refine ⟨tot,s,?_⟩
  linarith only [sides (send p v T) (parity v),sides p (parity v),s,tot,hp]


/- Two distinct vertices of a cube have at most two common neighbors.
Look at a coordinate on which they differ. Each common neighbor is
obtained by flipping that coordinate from one of the two ends. -/
def Near {n : ℕ} (u v : Cube n) : Prop := ∃ i, flipAt u i = v

theorem rev {n : ℕ} {u v : Cube n} (h : Near u v) : Near v u := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,flipAt_involutive u i⟩

theorem different {n : ℕ} {u v : Cube n} (h : Near u v) : parity v ≠ parity u := by
  obtain ⟨i,rfl⟩ := h
  rw [parity_flipAt]
  cases parity u <;> decide

open Classical in
def K {n : ℕ} (u v : Cube n) : ℝ := if Near u v then 1 else 0

theorem symmK {n : ℕ} (u v : Cube n) : K u v = K v u := by
  unfold K
  by_cases h : Near u v
  · rw [if_pos h,if_pos (rev h)]
  · rw [if_neg h,if_neg (mt rev h)]

theorem zeroK {n : ℕ} {u v : Cube n} (h : parity u = parity v) : K u v = 0 :=
  if_neg (fun e => different e h.symm)

theorem common {n : ℕ} (T : Finset (Cube n)) (v w : Cube n)
    (hT : ∀ u ∈ T, Near v u) (hw : w ≠ v) :
    ∑ u ∈ T, K u w ≤ min (T.card:ℝ) 2 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ v i := by
    by_contra! h
    exact hw (funext h)
  let S := T.filter (fun u => Near u w)
  have hs : S ⊆ {flipAt w i, flipAt v i} := by
    intro u hu
    obtain ⟨h,e⟩ := mem_filter.mp hu
    obtain ⟨j,hj⟩ := hT u h
    obtain ⟨k,hk⟩ := rev e
    by_cases a : i = j
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (a.symm ▸ hj.symm)))
    by_cases b : i = k
    · exact mem_insert.mpr (Or.inl (b.symm ▸ hk.symm))
    have eq := congrFun (hk.trans hj.symm) i
    simp [flipAt,a,b] at eq
    exact (hi eq).elim
  have small : S.card ≤ 2 := (Finset.card_le_card hs).trans (by
    refine (card_insert_le _ _).trans ?_
    simp)
  have sub : S.card ≤ T.card := card_le_card (filter_subset _ _)
  unfold K
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact le_min (by exact_mod_cast sub) (by exact_mod_cast small)

def weight {n : ℕ} (p : Cube n → ℝ) (v : Cube n) := ∑ u, p u * K v u

def pair {n : ℕ} (p r : Cube n → ℝ) := ∑ u, p u * weight r u

theorem pair_comm {n : ℕ} (p r : Cube n → ℝ) : pair p r = pair r p := by
  unfold pair weight
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symmK]; ring

theorem vanish {n : ℕ} {p : Cube n → ℝ}
    (h : ∀ u w, p u ≠ 0 → p w ≠ 0 → parity u = parity w) : pair p p = 0 := by
  apply sum_eq_zero
  intro u _
  by_cases hu : p u = 0
  · simp [hu]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun w _ => ?_)
  by_cases hw : p w = 0
  · simp [hw]
  rw [zeroK (h u w hu hw),mul_zero]

def pot {n : ℕ} (p : Cube n → ℝ) := (∑ u, F (p u)) + 7/8 * pair p p -
    7/16 * side p true * side p false

theorem pot_eq {n : ℕ} (p : Cube n → ℝ) (b : Bool) :
    pot p = (∑ u, F (p u)) + 7/8 * pair p p - 7/16 * side p b * side p (!b) := by
  cases b <;> simp [pot]; ring

theorem level {n : ℕ} {u v w : Cube n} (hu : Near v u) (hw : Near v w) :
    parity u = parity w := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hw
  rw [parity_flipAt,parity_flipAt]

theorem neighbor_sum {n : ℕ} (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (h0 : ∀ u, 0 ≤ p u)
    (hT : ∀ u ∈ T, Near v u) :
    ∑ u ∈ T, weight p u ≤ (T.card:ℝ)*p v +
      min (T.card:ℝ) 2 * (side p (parity v) - p v) := by
  let m := min (T.card:ℝ) 2
  have h (w : Cube n) : p w * (∑ u ∈ T, K u w) ≤
      (if w = v then (T.card:ℝ)*p w else 0) +
      m * ((if parity w = parity v then p w else 0) - (if w = v then p w else 0)) := by
    by_cases hw : w = v
    · subst w
      have he : ∑ u ∈ T, K u v = (T.card:ℝ) := by
        rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun u hu => show K u v = 1 from if_pos (rev (hT u hu)))]
        simp
      simp [he,mul_comm]
    by_cases ht : parity w = parity v
    swap
    · have he : ∑ u ∈ T, K u w = 0 := by
        apply sum_eq_zero
        intro u hu
        have hu' := different (hT u hu)
        apply zeroK
        revert hu' ht
        cases parity u <;> cases parity w <;> cases parity v <;> decide
      simp [he,hw,ht]
    simp only [if_neg hw,if_pos ht,sub_zero,zero_add]
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (common T v w hT hw) (h0 w)
  unfold weight
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (sum_le_sum (s := univ) fun w _ => h w).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_ite_eq',sum_ite_eq']
  simp [side,m]


theorem change_pair {n : ℕ} (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (hd : 0 < (T.card:ℝ)) (h0 : ∀ u, 0 ≤ p u)
    (hT : ∀ u ∈ T, Near v u) :
    pair (send p v T) (send p v T) ≤ pair p p +
      2 * p v * (min (T.card:ℝ) 2 / T.card * (side p (parity v) - p v) -
        ∑ u ∈ T, p u) := by
  have hK (u : Cube n) (hu : u ∈ T) : K v u = 1 := if_pos (hT u hu)
  have lo : (∑ u ∈ T, p u) ≤ weight p v := by
    have eq : (∑ u ∈ T, p u) = ∑ u ∈ T, p u * K v u :=
      sum_congr rfl fun i hi => by rw [hK i hi,mul_one]
    rw [eq]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro u _ _
    exact mul_nonneg (h0 _) (by unfold K; split <;> norm_num)
  have add (r : Cube n → ℝ) : pair (send p v T) r =
      pair p r - p v * weight r v + p v / (T.card:ℝ) * ∑ u ∈ T, weight r u :=
    linear p v T hv (weight r)
  have src : weight (send p v T) v = weight p v + p v := by
    unfold weight
    rw [linear p v T hv (K v),zeroK (u := v) rfl, mul_zero,sub_zero,
      sum_congr rfl hK,sum_const,nsmul_eq_mul,mul_one,div_mul_cancel₀ _ hd.ne']
  have dst (u : Cube n) (hu : u ∈ T) : weight (send p v T) u = weight p u - p v := by
    unfold weight
    rw [linear p v T hv (K u),symmK u v,hK u hu,mul_one,
      sum_eq_zero (s := T) (fun i hi => zeroK (level (hT u hu) (hT i hi))),mul_zero,add_zero]
  have hsum : (∑ u ∈ T, weight (send p v T) u) =
      (∑ u ∈ T, weight p u) - T.card * p v := by
    rw [sum_congr rfl dst,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [add,pair_comm p (send p v T),add,src,hsum]
  have h := mul_le_mul_of_nonneg_left (neighbor_sum p v T h0 hT)
    (div_nonneg (h0 v) hd.le)
  have eq : p v / (T.card:ℝ) * (T.card * p v) = p v * p v := by field_simp
  simp only [div_eq_mul_inv] at h eq ⊢
  linarith only [h,eq,mul_le_mul_of_nonneg_left lo (h0 v)]


theorem local_cost {n : ℕ} (p : Cube n → ℝ) (v : Cube n) (T : Finset (Cube n))
    (hv : v ∉ T) (hd : 1 ≤ T.card) (hn : T.card ≤ 6)
    (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hT : ∀ u ∈ T, Near v u) :
    p v + pot (send p v T) ≤ cost T.card + pot p := by
  have hdp : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  let y := ∑ u ∈ T, p u
  have hy : 0 ≤ y := sum_nonneg fun _ _ => h0 _
  have hq : p v ≤ 1 := (single_le_sum (s := univ) (f := p)
    (fun u _ => h0 u) (mem_univ v)).trans_eq hp
  have hc (u : Cube n) (hu : u ∈ T) : parity u = !(parity v) := by
    obtain ⟨i,rfl⟩ := hT u hu
    exact parity_flipAt _ _
  obtain ⟨_,a,b⟩ := spread p v T hv hdp hp hc
  have hm := (sides p (parity v)).trans hp
  have hs : p v ≤ side p (parity v) := by
    unfold side
    rw [← sum_filter]
    exact single_le_sum (fun u _ => h0 u) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hyb : y ≤ side p (!(parity v)) := by
    unfold side
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro u hu; exact mem_filter.mpr ⟨mem_univ _,hc u hu⟩
    · exact fun u _ _ => h0 u
  have e1 : 7/16 ≤ extra T.card := le_max_left _ _
  have e2 : 7/4*(min (T.card:ℝ) 2 / T.card)-7/16 ≤ extra T.card := le_max_right _ _
  have save : (7/4*(min (T.card:ℝ) 2 / T.card)-7/16)*(side p (parity v)-p v) +
      7/16*(side p (!(parity v))-y) ≤ extra T.card*(1-p v-y) := by
    refine (add_le_add (mul_le_mul_of_nonneg_right e2 (sub_nonneg.mpr hs))
      (mul_le_mul_of_nonneg_right e1 (sub_nonneg.mpr hyb))).trans_eq ?_
    rw [← mul_add]
    congr 1
    linarith only [hm]
  rw [pot_eq _ (parity v), pot_eq p (parity v),a,b,effect p v T hv (fun _ x => F x)]
  rw [F_zero]
  have z := spline_sum p T hd hn (p v) (h0 v)
  have c := cap T.card hd hn (p v) y (h0 v) hq hy
  have g := change_pair p v T hv hdp h0 hT
  unfold y at save c
  linarith only [z,c,g,mul_le_mul_of_nonneg_left save (h0 v)]

end
end SplineWalk

namespace SplineWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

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
    (∑ u, p u * expSteps O u) + F 1 = pot p := by
  have hsum (g : Cube n → ℝ → ℝ) (h : ∀ u, g u 0 = 0) :
      (∑ u, g u (p u)) = g (globalSink O) (p (globalSink O)) :=
    sum_eq_single (globalSink O) (fun u _ hu => by rw [hs u hu,h]) (by simp)
  have h1 : p (globalSink O) = 1 := (hsum (fun _ x => x) (by simp)).symm.trans hp
  have he := expSteps_eq_zero_of_card_zero O
    ((card_outIdx_eq_zero_iff O (globalSink O)).mpr rfl)
  have hpair : pair p p = 0 := by
    apply vanish
    intro u w hu hw
    have a : u = globalSink O := by by_contra h; exact hu (hs _ h)
    have b : w = globalSink O := by by_contra h; exact hw (hs _ h)
    rw [a,b]
  have hside (b : Bool) : side p b = if parity (globalSink O) = b then (1:ℝ) else 0 := by
    unfold side
    rw [hsum (fun u x => if parity u = b then x else 0) (by simp),h1]
  unfold pot
  rw [hsum (fun u x => x * expSteps O u) (by simp),hsum (fun _ x => F x) (by simp),
    h1,he,hpair,hside,hside]
  cases parity (globalSink O) <;> simp

theorem sweep {n : ℕ} (O : AUSO n) (hn : n ≤ 6) (S : Finset (Cube n))
    (p : Cube n → ℝ) (hp : ∑ u, p u = 1) (h0 : ∀ u, 0 ≤ p u)
    (hs : ∀ u, u ∉ S → u ≠ globalSink O → p u = 0)
    (hnos : globalSink O ∉ S)
    (hclosed : ∀ v ∈ S, ∀ w, (topoRank O v).val < (topoRank O w).val →
      w ≠ globalSink O → w ∈ S) :
    (∑ u, p u * expSteps O u) + F 1 ≤
      (∑ u ∈ S, cost (outIdx O u).card) + pot p := by
  classical
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hS
    · subst S
      rw [sum_empty,zero_add]
      exact (terminal O p hp (fun u hu => hs u (notMem_empty _) hu)).le
    obtain ⟨v,hv,hmin⟩ := exists_min_image S (fun u => (topoRank O u).val) hS
    have hd : (outIdx O v).card ≠ 0 := fun h => hnos
      (((card_outIdx_eq_zero_iff O v).mp h) ▸ hv)
    let T := nextSet O v
    have hl : 1 ≤ T.card := by unfold T; rw [count_next]; omega
    have hm : T.card ≤ 6 := by
      unfold T
      rw [count_next]
      exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans hn
    have hd' : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
    have hvt : v ∉ T := fun h => (lt_irrefl _) (ahead h).1
    have hT (u : Cube n) (hu : u ∈ T) : Near v u := by
      obtain ⟨i,_,hi⟩ := mem_image.mp hu
      exact ⟨i,hi⟩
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
    have step := ih (S.erase v) (erase_ssubset hv) (send p v T) hp' h0' hs'
      (fun he => hnos (mem_of_mem_erase he)) hc
    have z := local_cost p v T hvt hl hm hp h0 hT
    rw [show T.card = (outIdx O v).card from count_next O v] at z
    have drop : (∑ u, send p v T u * expSteps O u) =
        (∑ u, p u * expSteps O u) - p v := by
      rw [linear p v T hvt (expSteps O),next_exp O v hd]
      change _ - p v * (1+(∑ u ∈ T, expSteps O u)/(T.card:ℝ)) + _ = _
      ring
    rw [drop] at step
    have bills := sum_erase_add _ (fun u => cost (outIdx O u).card) hv
    linarith only [step,bills,z]

end
end SplineWalk

namespace SplineWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

theorem after_start {n : ℕ} (O : AUSO n) (hn : n ≤ 6)
    (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    expSteps O v + F 1 ≤
      (∑ u ∈ (univ.filter (fun u => (topoRank O v).val < (topoRank O u).val)).erase
        (globalSink O), cost (outIdx O u).card) + 1 +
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
  have hz := sweep O hn S p hp h0 hs (notMem_erase _ _) hc
  have hpair : pair p p = 0 := by
    apply vanish
    intro u w hu hw
    have a : u ∈ T := by by_contra h; exact hu (if_neg h)
    have b : w ∈ T := by by_contra h; exact hw (if_neg h)
    rw [(ahead a).2,(ahead b).2]
  have hside : side p (parity v) = 0 := by
    apply sum_eq_zero
    intro u _
    by_cases ht : u ∈ T
    · have g : parity u ≠ parity v := by rw [(ahead ht).2]; cases parity v <;> decide
      simp [g]
    simp [p,ht]
  have hpot : pot p = (outIdx O v).card * F (1/((outIdx O v).card:ℝ)) := by
    rw [pot_eq p (parity v),hpair,hside,mul_zero,mul_zero,zero_mul,add_zero,sub_zero]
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
  rw [hpot] at hz
  change _ ≤ (∑ u ∈ S, cost (outIdx O u).card) + 1 + _
  linarith only [hz,he]

theorem cost_mono (d n : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) (hn' : n ≤ 6) :
    0 ≤ cost n ∧ cost n ≤ cost d := by
  interval_cases n <;> interval_cases d <;> norm_num [cost]

set_option maxHeartbeats 1400000 in
theorem tabulate (n d : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 6) (hd : 1 ≤ d) (hd' : d ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (n.choose i:ℝ)*cost i) - (cost d + ((n-d:ℕ):ℝ)*cost n) +
      1 + d*F (1/(d:ℝ)) - F 1 ≤ (27/16:ℝ)^n := by
  interval_cases n <;> interval_cases d <;>
    norm_num [Finset.sum_Icc_succ_top, Nat.choose, cost, F, hinge, max_def]

theorem small {n : ℕ} (O : AUSO n) (hn : n ≤ 6) (v : Cube n) :
    expSteps O v ≤ (27/16:ℝ)^n := by
  classical
  by_cases hd : (outIdx O v).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd]
    positivity
  let d := fun u => (outIdx O u).card
  let N := (univ : Finset (Cube n)).erase (globalSink O)
  let A := (univ.filter (fun u => (topoRank O v).val < (topoRank O u).val)).erase (globalSink O)
  let B := (outIdx O v)ᶜ.image (flipAt v)
  let P := fun u => cost (d u)
  have hd1 : 1 ≤ d v := Nat.pos_of_ne_zero hd
  have hdn (u : Cube n) : d u ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have sub : A ⊆ N := fun u hu => mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_univ _⟩
  have hf (u : Cube n) (hu : u ∈ N) : 1 ≤ d u := Nat.pos_of_ne_zero fun he =>
    (mem_erase.mp hu).1 ((card_outIdx_eq_zero_iff O u).mp he)
  have hdis : insert v B ⊆ N \ A := by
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
  have hsaved : cost (d v) + ((n-d v:ℕ):ℝ) * cost n ≤ ∑ u ∈ N \ A, P u := by
    have hB : ∑ _u ∈ B, cost n ≤ ∑ u ∈ B, P u := by
      apply sum_le_sum
      intro u hu
      exact (cost_mono _ _ (hf u (mem_sdiff.mp (hdis (mem_insert_of_mem hu))).1)
        (hdn u) hn).2
    rw [sum_const,hbcard,nsmul_eq_mul] at hB
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := P) hdis ?_)
    · rw [sum_insert hv]
      exact add_le_add le_rfl hB
    · intro u hu _
      have hd' := hf u (mem_sdiff.mp hu).1
      exact (cost_mono _ _ hd' le_rfl ((hdn u).trans hn)).1
  have group : ∑ u ∈ N, P u = ∑ i ∈ Finset.Icc 1 n, (n.choose i:ℝ)*cost i := by
    have maps : ∀ u ∈ N, d u ∈ Finset.Icc 1 n := fun u hu => mem_Icc.mpr ⟨hf u hu, hdn u⟩
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl
    intro i hi
    have he : N.filter (fun u => d u = i) = univ.filter (fun u => d u = i) := by
      ext u
      simp only [N,mem_filter,mem_erase,Finset.mem_univ,and_true,true_and]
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
  have total := sum_sdiff sub (f := P)
  have step : expSteps O v + F 1 ≤ (∑ u ∈ A, P u) + 1 + d v * F (1/(d v:ℝ)) :=
    after_start O hn v hd
  have t := tabulate n (d v) (hd1.trans (hdn v)) hn hd1 (hdn v)
  linarith only [total,step,t,group,hsaved]

end
end SplineWalk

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
    (hl : ∀ j, j ≤ m → debt t x w d m j + slope t * (20/27*b x m j) ≤ fee t x m j + slope t * drift x w p q j) :
    ∑ i ∈ range m, x (i+1)*levy t (x (i+1)) (d (i+1)) + log (1+x m) + (7/8+20/27) ≤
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
    (ha : ∑ i ∈ range m, x (i+1)*levy t (x (i+1)) (d (i+1)) + log (1+x m) + (7/8+20/27) ≤
      ∑ i ∈ range m, (2+x (i+1))*log (1+x (i+1))) :
    (θ - loss t) * (∑ i ∈ range m, (d (i+1):ℝ)*x (i+1)) ≤
      exp 1*((∑ i ∈ range m, (exp θ/4)^(d (i+1)))-1) + 21/100 +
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
    (θ - loss t) * expSteps O v ≤ slope t * (exp 1*((1+exp θ/4)^n-1) + 21/100 +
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
  have hxm : 10/7 ≤ x (2^n) := by
    unfold x
    rw [sink, le_div_iff₀ L]
    unfold TiltEdge.slope
    linarith only [log_two_lt_d9,mul_nonneg gain_pos.le ht0]
  have A := account t ht0 L (2^n) (idx O v) hp (Nat.succ_pos _) x w (src O) (dst O) (degrees O) hx sc hs
    (hw1 _) sink (fun e => (ho e).trans (ht e)) ho hr hb
    (fun j hj => per_label t ht0 htu L n _ j (topoEquiv O).symm _ _ _ x w hx sc ho hr
      (count_arc O) (edge_match O) hp hj hxm)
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
      (2.7183*((1+y)^n-1) + 21/100 + 3.348*((1+y^3)^n-1)) ≤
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
    (mul_le_mul_of_nonneg_right e1 a) (le_refl (21/100:ℝ))) (mul_le_mul_of_nonneg_right e3 b))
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
    (27/16:ℝ)^n ≤ log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n := by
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
  exact (SplineWalk.small O (by omega) v).trans (small_numbers n (by omega) (by omega))

end TiltNumbers

namespace TiltNumbers
open Real TiltEdge Bio.RandomEdgeAUSO

theorem seven (O : AUSO 7) (v : Cube 7) : expSteps O v ≤ (27/16:ℝ)^7 := by
  let θ := log (1+4/7)
  let r : ℝ := 2/5
  have sl := admissible r le_rfl
  have hp : 0 < slope r := by linarith only [sl]
  have hu : slope r ≤ 0.61589 := by
    unfold TiltEdge.slope r gain
    linarith only [log_two_lt_d9]
  have ht : 436/1000 ≤ θ-loss r := by
    have z := EarlierCutoff.log_lower_cubic (4/7) (by norm_num)
    unfold θ loss gain r
    linarith only [z]
  have h := TiltFlow.estimate O v θ r (by unfold r; norm_num) le_rfl sl
  rw [show exp θ = (1:ℝ)+4/7 by unfold θ; rw [exp_log (by norm_num)]] at h
  have e1 : exp 1 ≤ 2.7183 := by linarith only [exp_one_lt_d9]
  have e3 : 1/6*(exp 1)^3 ≤ 3.348 := by
    linarith only [pow_le_pow_left₀ (exp_pos _).le e1 3]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 436/1000 by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_right ht (SuffixAUSO.expSteps_nonneg O v)) (h.trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right e1 (by norm_num)) (le_refl _))
    (mul_le_mul_of_nonneg_right e3 (by norm_num))) hp.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hu (by norm_num)) ?_
  norm_num

theorem growth (n : ℕ) (hn : 8 ≤ n) :
    log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n ≤ (27/16:ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h2 : log 2 ≤ 7/10 := by linarith only [log_two_lt_d9]
    have he : exp 2 ≤ 37/5 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2,
        show exp 1 * exp 1 = exp 1 ^ 2 from (sq _).symm]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul h2 he (exp_pos _).le (by norm_num)) (by norm_num))
      (by positivity)) (by positivity)) ?_
    norm_num
  | succ n hn ih =>
    have nh : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*(27/16) := by
      linarith only [nh]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ log 2 * exp 2 / 5 * (5/4:ℝ)^n by positivity)]

end TiltNumbers

namespace TiltNumbers
open Real Bio.RandomEdgeAUSO

theorem uniform {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ (27/16:ℝ)^n := by
  by_cases h : n ≤ 6
  · exact SplineWalk.small O h v
  by_cases h7 : n = 7
  · subst n
    exact seven O v
  exact (all_dimensions O v).trans (growth n (by omega))

theorem both {n : ℕ} (O : AUSO n) (v : Cube n) :
    expSteps O v ≤ min ((27/16:ℝ)^n)
      (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n) :=
  le_min (uniform O v) (all_dimensions O v)

end TiltNumbers

theorem Bio.random_edge_auso_semismooth_fitness_landscape.proof :
    type_of% @Bio.random_edge_auso_semismooth_fitness_landscape.statement :=
  Or.inr ⟨(27:ℝ)/16, by norm_num, by norm_num,
    fun _ O v => (TiltNumbers.both O v).trans (min_le_left _ _)⟩
