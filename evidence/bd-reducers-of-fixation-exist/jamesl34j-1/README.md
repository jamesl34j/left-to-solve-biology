# A labelled-state certificate for the four-site Bd diamond

This is supplementary verification of the graph in [PR 164](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/164) by mt211211, also treated in [PR 288](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/288) by bigdegenenergy. Credit for the earlier weighted existence example goes to sobrien032 in [PR 17](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/17). The contribution here is a separate formal derivation from the finite-horizon process and an explicit linear certificate on all labelled states. No priority claim is made.

## Graph and probabilities

Label the vertices 0, 1, 2, 3. Give each edge between {0,1} and {2,3} weight 1 and the edge {2,3} weight 6. There are no other edges. The graph is connected, with degrees 2, 2, 8, 8. A state S is the subset of mutant vertices. Write T(S) for total fitness and f_i for r on S and 1 off S. Copying i to j has probability

    (f_i / T(S)) (w_ij / d_i).

Let F_n(S) be the probability of all mutants after n updates. Its initial value is the full-state indicator. Each step averages the previous values over all ordered pairs, including unchanged outcomes. The full and empty states are absorbing, so F_n increases to the probability F of ever reaching full. The finite sums pass to the limit. For each transient S we thus have

    R_S = sum_{i,j} f_i (8/d_i) w_ij (F(S) - F(copy(S,i,j))) = 0.

No uniqueness or almost-sure absorption assumption is needed. In particular, one can verify the average without assuming equal values at symmetry-related states.

## Certificate

Use polynomials in ascending coefficient order.

    P = [0, 0, 0, 8020, 31384, 53748, 27712, 9856]
    D = [9856, 37568, 104168, 109848, 109848, 104168, 37568, 9856]

The multipliers in the code give a linear combination of all 14 residuals equal to D times the sum of the four single-mutant values minus 4P, after substituting F(empty)=0 and F(full)=1. Hence uniform fixation is P/D. With M = 1+r+r^2+r^3, the well-mixed probability away from 1 is r^3/M. The identity

    r^3 D - M P = 1836 r^3 (r-1)^2 (1+r) (1+7r^2)

gives strict suppression for every positive real r other than 1, with equality at 1 where P/D = 1/4. All denominators are positive on this domain.

The Python check reconstructs the scaled transition matrix from the weights. Each component of the linear combination has degree at most seven because each multiplier has degree at most six and each matrix entry is affine. Exact agreement at eight distinct values proves every coefficient identity. The program also checks the gap by convolution and the Bernstein coefficients of the remaining cubic and its reciprocal on the unit interval. Finally it solves 41 labelled systems independently over the rationals, including 20 seeded random reciprocal pairs. The interval [1,1] encodes the affirmative answer. All operations on the certificate are exact and the sampling provides an additional cross-check only.

## Lean verification

The Lean proof below is the additional result. To replay, save the contents of the single Lean block as `Diamond.lean` in a checkout with the biology repository's Lean and Mathlib v4.33.1 and run

    lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Diamond.lean

Inspect `graph`, `copy_bit`, `hit_bd`, and `uniform` for the model. See `absorb`, `hitMono`, `hitBound`, `limit`, and `harmonic` for the eventual probability. Theorems `row1` through `row14` expand the labelled chain, and `identity` checks the dual certificate by polynomial normalization. The conclusion is `uniform_reducer`. The axiom reports should list only propext, Classical.choice and Quot.sound. This formal verification is separate from the automatic Python evidence check. The standard-library Python program should take well under a minute on one core.

```lean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Independent labelled-state check of the weighted diamond from
Left to Solve Biology PRs 164 and 288. -/
namespace Diamond
open Finset Filter Topology
noncomputable section

abbrev V := Fin 4
abbrev State := Bool × Bool × Bool × Bool
@[simp] theorem atTwo {α : Type} (a b c d : α) : ![a,b,c,d] (2 : Fin 4) = c := rfl
@[simp] theorem atThree {α : Type} (a b c d : α) : ![a,b,c,d] (3 : Fin 4) = d := rfl
def empty : State := (false,false,false,false)
def full : State := (true,true,true,true)
def bit (s : State) : V → Bool := ![s.1,s.2.1,s.2.2.1,s.2.2.2]
def put (s : State) (b : Bool) : V → State :=
  ![(b,s.2.1,s.2.2.1,s.2.2.2),(s.1,b,s.2.2.1,s.2.2.2),
    (s.1,s.2.1,b,s.2.2.2),(s.1,s.2.1,s.2.2.1,b)]
def copy (s : State) (i j : V) := put s (bit s i) j
theorem copy_bit (s : State) (i j k : V) :
    bit (copy s i j) k = if k = j then bit s i else bit s k := by
  fin_cases j <;> fin_cases k <;> rfl

def weight : V → V → ℝ :=
  ![![0,0,1,1],![0,0,1,1],![1,1,0,6],![1,1,6,0]]
def scale : V → ℝ := ![4,4,1,1]
def deg (i : V) := ∑ j, weight i j

theorem graph (i j : V) :
    weight i i = 0 ∧ weight i j = weight j i ∧
    (weight i j = 0 ∨ weight i j = 1 ∨ weight i j = 6) ∧
    (i = j ∨ 0 < weight i j ∨ (0 < weight i 2 ∧ 0 < weight 2 j)) := by
  fin_cases i <;> fin_cases j <;> norm_num [weight]

theorem degrees (i : V) : 0 < scale i ∧ 0 < deg i ∧ scale i * deg i = 8 := by
  fin_cases i <;> norm_num [deg, Fin.sum_univ_four, weight, scale]

def fit (r : ℝ) (s : State) (i : V) := if bit s i then r else 1
def rate (r : ℝ) (s : State) (i j : V) := fit r s i * (scale i * weight i j)
def total (r : ℝ) (s : State) := ∑ i, ∑ j, rate r s i j
def step (r : ℝ) (s : State) (f : State → ℝ) :=
  (∑ i, ∑ j, rate r s i j * f (copy s i j)) / total r s

variable {r : ℝ}
theorem total_eq (r : ℝ) (s : State) : total r s = (∑ i, fit r s i) * 8 := by
  unfold total rate
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, ← mul_sum, show ∑ j, weight i j = deg i from rfl, (degrees i).2.2]

theorem posFit (hr : 0 < r) (s : State) : 0 < ∑ i, fit r s i := by
  apply sum_pos _ univ_nonempty
  intro i _
  unfold fit
  split <;> positivity

theorem posTotal (hr : 0 < r) (s : State) : 0 < total r s := by
  rw [total_eq]
  exact mul_pos (posFit hr s) (by norm_num)

theorem bd (hr : 0 < r) (s : State) (i j : V) :
    rate r s i j / total r s = (fit r s i / ∑ k, fit r s k) * (weight i j / deg i) := by
  have hp := posFit hr s
  obtain ⟨hs, hd, he⟩ := degrees i
  rw [total_eq, ← he]
  unfold rate
  field_simp

theorem stepMono (hr : 0 < r) (s : State) {f g : State → ℝ} (h : ∀ t, f t ≤ g t) :
    step r s f ≤ step r s g := by
  apply div_le_div_of_nonneg_right _ (posTotal hr s).le
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) ?_
  have hw : 0 ≤ weight i j := by
    rcases (graph i j).2.2.1 with h'|h'|h' <;> rw [h'] <;> norm_num
  have hs := (degrees i).1
  unfold rate fit
  split <;> positivity

theorem stepConst (hr : 0 < r) (s : State) (c : ℝ) : step r s (fun _ => c) = c := by
  unfold step
  simp only [← sum_mul]
  exact (div_eq_iff (posTotal hr s).ne').2 (mul_comm _ _)

def hit (r : ℝ) : ℕ → State → ℝ
  | 0, s => if s = full then 1 else 0
  | n+1, s => step r s (hit r n)

/-- The actual Bd recurrence with both sampling probabilities explicit. -/
theorem hit_bd (hr : 0 < r) (n : ℕ) (s : State) :
    hit r (n+1) s = ∑ i, ∑ j,
      (fit r s i / ∑ k, fit r s k) * (weight i j / deg i) * hit r n (copy s i j) := by
  change step r s (hit r n) = _
  unfold step
  simp_rw [← bd hr, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]

theorem absorb (hr : 0 < r) (s : State) (h : ∀ i j, copy s i j = s) (n : ℕ) :
    hit r n s = hit r 0 s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step r s (hit r n) = _
    rw [← stepConst hr s (hit r 0 s)]
    simp only [step, h, ih]

theorem hitMono (hr : 0 < r) (s : State) : Monotone (fun n => hit r n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    by_cases h : s = full
    · subst s
      exact (absorb hr full (by intro i j; fin_cases i <;> fin_cases j <;> rfl) 1).ge
    · change hit r 0 s ≤ step r s (hit r 0)
      rw [show hit r 0 s = 0 by simp [hit, h], ← stepConst hr s 0]
      apply stepMono hr
      intro t
      simp only [hit]
      split <;> norm_num
  | succ n ih => exact stepMono hr s ih

theorem hitBound (hr : 0 < r) (n : ℕ) (s : State) : hit r n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [hit]; split <;> norm_num
  | succ n ih =>
    rw [hit, ← stepConst hr s 1]
    exact stepMono hr s ih

/-- Full is absorbing, so being full at time n means having hit full by time n.
The supremum of these probabilities is the eventual hitting probability. -/
def prob (r : ℝ) (s : State) := ⨆ n, hit r n s
theorem limit (hr : 0 < r) (s : State) :
    Tendsto (fun n => hit r n s) atTop (𝓝 (prob r s)) :=
  tendsto_atTop_ciSup (hitMono hr s) ⟨1, by rintro _ ⟨n,rfl⟩; exact hitBound hr n s⟩

theorem harmonic (hr : 0 < r) (s : State) :
    ∑ i, ∑ j, rate r s i j * (prob r s - prob r (copy s i j)) = 0 := by
  have h : step r s (prob r) = prob r s := by
    apply tendsto_nhds_unique _ ((limit hr s).comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun n => step r s (hit r n)) atTop _
    unfold step
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact (limit hr _).const_mul _
  unfold step at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  exact sub_eq_zero.mpr ((mul_comm _ _).trans ((div_eq_iff (posTotal hr s).ne').mp h).symm)

theorem boundary (hr : 0 < r) : prob r empty = 0 ∧ prob r full = 1 := by
  have he := absorb hr empty (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  have hf := absorb hr full (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  constructor
  · unfold prob
    simp only [he, ciSup_const]
    rfl
  · unfold prob
    simp only [hf, ciSup_const]
    rfl

end
end Diamond

namespace Diamond
noncomputable section
open Finset

def num (r : ℝ) := 8020*r^3 + 31384*r^4 + 53748*r^5 + 27712*r^6 + 9856*r^7
def den (r : ℝ) := 9856 + 37568*r + 104168*r^2 + 109848*r^3 + 109848*r^4 + 104168*r^5 + 37568*r^6 + 9856*r^7
def mixDen (r : ℝ) := 1 + r + r^2 + r^3
def avg (f : State → ℝ) :=
  (f (true,false,false,false) + f (false,true,false,false) +
   f (false,false,true,false) + f (false,false,false,true)) / 4

/-- The four labelled initial states generated by placing one mutant uniformly. -/
theorem uniform (f : State → ℝ) :
    (∑ i : V, f (put empty true i)) / 4 = avg f := by
  rw [Fin.sum_univ_four]
  rfl

def residual (r : ℝ) (f : State → ℝ) (s : State) :=
  ∑ i, ∑ j, rate r s i j * (f s - f (copy s i j))

theorem row1 (r : ℝ) (f : State → ℝ) :
    residual r f (true,false,false,false) =
      4*r * (f (true,false,false,false) - f (true,false,true,false)) +
      4*r * (f (true,false,false,false) - f (true,false,false,true)) +
      1 * (f (true,false,false,false) - f (false,false,false,false)) +
      1 * (f (true,false,false,false) - f (false,false,false,false)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row2 (r : ℝ) (f : State → ℝ) :
    residual r f (false,true,false,false) =
      4*r * (f (false,true,false,false) - f (false,true,true,false)) +
      4*r * (f (false,true,false,false) - f (false,true,false,true)) +
      1 * (f (false,true,false,false) - f (false,false,false,false)) +
      1 * (f (false,true,false,false) - f (false,false,false,false)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row3 (r : ℝ) (f : State → ℝ) :
    residual r f (true,true,false,false) =
      4*r * (f (true,true,false,false) - f (true,true,true,false)) +
      4*r * (f (true,true,false,false) - f (true,true,false,true)) +
      4*r * (f (true,true,false,false) - f (true,true,true,false)) +
      4*r * (f (true,true,false,false) - f (true,true,false,true)) +
      1 * (f (true,true,false,false) - f (false,true,false,false)) +
      1 * (f (true,true,false,false) - f (true,false,false,false)) +
      1 * (f (true,true,false,false) - f (false,true,false,false)) +
      1 * (f (true,true,false,false) - f (true,false,false,false)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row4 (r : ℝ) (f : State → ℝ) :
    residual r f (false,false,true,false) =
      4 * (f (false,false,true,false) - f (false,false,false,false)) +
      4 * (f (false,false,true,false) - f (false,false,false,false)) +
      1*r * (f (false,false,true,false) - f (true,false,true,false)) +
      1*r * (f (false,false,true,false) - f (false,true,true,false)) +
      6*r * (f (false,false,true,false) - f (false,false,true,true)) +
      6 * (f (false,false,true,false) - f (false,false,false,false)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row5 (r : ℝ) (f : State → ℝ) :
    residual r f (true,false,true,false) =
      4*r * (f (true,false,true,false) - f (true,false,true,true)) +
      4 * (f (true,false,true,false) - f (true,false,false,false)) +
      1*r * (f (true,false,true,false) - f (true,true,true,false)) +
      6*r * (f (true,false,true,false) - f (true,false,true,true)) +
      1 * (f (true,false,true,false) - f (false,false,true,false)) +
      6 * (f (true,false,true,false) - f (true,false,false,false)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row6 (r : ℝ) (f : State → ℝ) :
    residual r f (false,true,true,false) =
      4 * (f (false,true,true,false) - f (false,true,false,false)) +
      4*r * (f (false,true,true,false) - f (false,true,true,true)) +
      1*r * (f (false,true,true,false) - f (true,true,true,false)) +
      6*r * (f (false,true,true,false) - f (false,true,true,true)) +
      1 * (f (false,true,true,false) - f (false,false,true,false)) +
      6 * (f (false,true,true,false) - f (false,true,false,false)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row7 (r : ℝ) (f : State → ℝ) :
    residual r f (true,true,true,false) =
      4*r * (f (true,true,true,false) - f (true,true,true,true)) +
      4*r * (f (true,true,true,false) - f (true,true,true,true)) +
      6*r * (f (true,true,true,false) - f (true,true,true,true)) +
      1 * (f (true,true,true,false) - f (false,true,true,false)) +
      1 * (f (true,true,true,false) - f (true,false,true,false)) +
      6 * (f (true,true,true,false) - f (true,true,false,false)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row8 (r : ℝ) (f : State → ℝ) :
    residual r f (false,false,false,true) =
      4 * (f (false,false,false,true) - f (false,false,false,false)) +
      4 * (f (false,false,false,true) - f (false,false,false,false)) +
      6 * (f (false,false,false,true) - f (false,false,false,false)) +
      1*r * (f (false,false,false,true) - f (true,false,false,true)) +
      1*r * (f (false,false,false,true) - f (false,true,false,true)) +
      6*r * (f (false,false,false,true) - f (false,false,true,true)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row9 (r : ℝ) (f : State → ℝ) :
    residual r f (true,false,false,true) =
      4*r * (f (true,false,false,true) - f (true,false,true,true)) +
      4 * (f (true,false,false,true) - f (true,false,false,false)) +
      1 * (f (true,false,false,true) - f (false,false,false,true)) +
      6 * (f (true,false,false,true) - f (true,false,false,false)) +
      1*r * (f (true,false,false,true) - f (true,true,false,true)) +
      6*r * (f (true,false,false,true) - f (true,false,true,true)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row10 (r : ℝ) (f : State → ℝ) :
    residual r f (false,true,false,true) =
      4 * (f (false,true,false,true) - f (false,true,false,false)) +
      4*r * (f (false,true,false,true) - f (false,true,true,true)) +
      1 * (f (false,true,false,true) - f (false,false,false,true)) +
      6 * (f (false,true,false,true) - f (false,true,false,false)) +
      1*r * (f (false,true,false,true) - f (true,true,false,true)) +
      6*r * (f (false,true,false,true) - f (false,true,true,true)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row11 (r : ℝ) (f : State → ℝ) :
    residual r f (true,true,false,true) =
      4*r * (f (true,true,false,true) - f (true,true,true,true)) +
      4*r * (f (true,true,false,true) - f (true,true,true,true)) +
      1 * (f (true,true,false,true) - f (false,true,false,true)) +
      1 * (f (true,true,false,true) - f (true,false,false,true)) +
      6 * (f (true,true,false,true) - f (true,true,false,false)) +
      6*r * (f (true,true,false,true) - f (true,true,true,true)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row12 (r : ℝ) (f : State → ℝ) :
    residual r f (false,false,true,true) =
      4 * (f (false,false,true,true) - f (false,false,false,true)) +
      4 * (f (false,false,true,true) - f (false,false,true,false)) +
      4 * (f (false,false,true,true) - f (false,false,false,true)) +
      4 * (f (false,false,true,true) - f (false,false,true,false)) +
      1*r * (f (false,false,true,true) - f (true,false,true,true)) +
      1*r * (f (false,false,true,true) - f (false,true,true,true)) +
      1*r * (f (false,false,true,true) - f (true,false,true,true)) +
      1*r * (f (false,false,true,true) - f (false,true,true,true)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]
  ring

theorem row13 (r : ℝ) (f : State → ℝ) :
    residual r f (true,false,true,true) =
      4 * (f (true,false,true,true) - f (true,false,false,true)) +
      4 * (f (true,false,true,true) - f (true,false,true,false)) +
      1*r * (f (true,false,true,true) - f (true,true,true,true)) +
      1*r * (f (true,false,true,true) - f (true,true,true,true)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]

theorem row14 (r : ℝ) (f : State → ℝ) :
    residual r f (false,true,true,true) =
      4 * (f (false,true,true,true) - f (false,true,false,true)) +
      4 * (f (false,true,true,true) - f (false,true,true,false)) +
      1*r * (f (false,true,true,true) - f (true,true,true,true)) +
      1*r * (f (false,true,true,true) - f (true,true,true,true)) := by
  norm_num [residual, Fin.sum_univ_four, rate, fit, scale, weight, copy, put, bit]

/- The same multiplier can be used on several rows. Each row was checked on
its own and no equality of unknowns under graph automorphisms is assumed. -/
set_option maxHeartbeats 16000000 in
theorem identity (r : ℝ) (f : State → ℝ) (he : f empty = 0) (hf : f full = 1)
    (h : ∀ s, residual r f s = 0) : avg f * den r = num r := by
  unfold empty at he
  unfold full at hf
  have e1 := (row1 r f).symm.trans (h (true,false,false,false))
  have e2 := (row2 r f).symm.trans (h (false,true,false,false))
  have e3 := (row3 r f).symm.trans (h (true,true,false,false))
  have e4 := (row4 r f).symm.trans (h (false,false,true,false))
  have e5 := (row5 r f).symm.trans (h (true,false,true,false))
  have e6 := (row6 r f).symm.trans (h (false,true,true,false))
  have e7 := (row7 r f).symm.trans (h (true,true,true,false))
  have e8 := (row8 r f).symm.trans (h (false,false,false,true))
  have e9 := (row9 r f).symm.trans (h (true,false,false,true))
  have e10 := (row10 r f).symm.trans (h (false,true,false,true))
  have e11 := (row11 r f).symm.trans (h (true,true,false,true))
  have e12 := (row12 r f).symm.trans (h (false,false,true,true))
  have e13 := (row13 r f).symm.trans (h (true,false,true,true))
  have e14 := (row14 r f).symm.trans (h (false,true,true,true))
  simp only [he,hf] at *
  unfold avg den num
  linear_combination
    ((4928 + 17632*r + 48868*r^2 + 38968*r^3 + 25369*r^4 + 5788*r^5 + 1232*r^6) / 4) * (e1 + e2) +
    ((1392*r^2 + 1116*r^3 + 567*r^4 + 60*r^5) / 4) * (e3) +
    ((704 + 2848*r + 7900*r^2 + 8980*r^3 + 7585*r^4 + 6376*r^5 + 1232*r^6) / 4) * (e4 + e8) +
    ((1856*r + 6592*r^2 + 17840*r^3 + 12575*r^4 + 5512*r^5 + 560*r^6) / 4) * (e5 + e6 + e9 + e10) +
    ((464*r^2 + 2228*r^3 + 1677*r^4 + 776*r^5 + 80*r^6) / 4) * (e7 + e11) +
    ((528*r + 2004*r^2 + 5424*r^3 + 5379*r^4 + 4344*r^5 + 3696*r^6) / 4) * (e12) +
    ((4772*r^2 + 15788*r^3 + 42009*r^4 + 22280*r^5 + 9296*r^6) / 4) * (e13 + e14)

theorem den_pos {r : ℝ} (hr : 0 < r) : 0 < den r := by
  unfold den
  positivity

theorem exact_prob {r : ℝ} (hr : 0 < r) :
    avg (prob r) = num r / den r := by
  apply (eq_div_iff (den_pos hr).ne').mpr
  exact identity r (prob r) (boundary hr).1 (boundary hr).2 (harmonic hr)

theorem neutral : avg (prob 1) = 1/4 := by
  rw [exact_prob (by norm_num : (0 : ℝ) < 1)]
  norm_num [num, den]

theorem gap {r : ℝ} (hr : 0 < r) :
    r^3 / mixDen r - avg (prob r) =
      1836 * r^3 * (r-1)^2 * (1+r) * (1+7*r^2) / (mixDen r * den r) := by
  have hm : 0 < mixDen r := by unfold mixDen; positivity
  have hd := den_pos hr
  rw [exact_prob hr, div_sub_div _ _ hm.ne' hd.ne']
  congr 1
  unfold mixDen num den
  ring

theorem moran {r : ℝ} (hr : 0 < r) (hn : r ≠ 1) :
    (1 - r⁻¹) / (1 - (r⁻¹)^4) = r^3 / mixDen r := by
  have hm : 0 < mixDen r := by unfold mixDen; positivity
  have he : 1 - (r⁻¹)^4 = (r-1) * mixDen r / r^4 := by
    unfold mixDen
    field_simp
    ring
  rw [he]
  have h := sub_ne_zero.mpr hn
  field_simp

theorem reducer {r : ℝ} (hr : 0 < r) (hn : r ≠ 1) :
    avg (prob r) < (1 - r⁻¹) / (1 - (r⁻¹)^4) := by
  rw [moran hr hn, ← sub_pos, gap hr]
  have hs : 0 < (r-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have hd := den_pos hr
  have hm : 0 < mixDen r := by unfold mixDen; positivity
  positivity

theorem uniform_reducer {r : ℝ} (hr : 0 < r) (hn : r ≠ 1) :
    (∑ i : V, prob r (put empty true i)) / 4 < (1 - r⁻¹) / (1 - (r⁻¹)^4) := by
  rw [uniform]
  exact reducer hr hn

end
end Diamond

#print axioms Diamond.copy_bit
#print axioms Diamond.hit_bd
#print axioms Diamond.uniform_reducer
#print axioms Diamond.graph
#print axioms Diamond.bd
#print axioms Diamond.exact_prob
#print axioms Diamond.neutral
#print axioms Diamond.gap
#print axioms Diamond.reducer
```
