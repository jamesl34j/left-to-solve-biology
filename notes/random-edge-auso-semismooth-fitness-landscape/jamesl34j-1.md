# Random-Edge upper bounds from overlapping suffixes

This research note gives an argument for the all-dimension bound (177/100)^n and an asymptotic upper bound with leading term (e² ln 2 / 5) n (5/4)^n. The problem of subexponential growth remains open.

The two Lean files below prove supporting identities and a conditional packing theorem. The links from the walk to the hypotheses, the analytic bounds on constants and the final estimates are mathematical arguments here. This is a standalone note for maintainer review. It does not claim a checked proof of the full statement.

The walk is the one in PR #12. This builds on PRs #441 and #447 and desk notes #7384, #7385, #7388, #7391, #7402, #7812, #8846, #9121, #9134 and #9162.

## Random-Edge via overlapping suffixes

For an acyclic unique-sink orientation of the n-cube, let T be the expected number of steps from any fixed start. Write L = ln 2. For every t > 0,

    T <= L/(e t) sum_{d=0}^n binom(n,d) exp(A_d) (exp(t)/4)^d,
    A_d = (2+y_d) ln(1+y_d)/y_d,   y_d = 1/(L max(d,1)).

In particular T <= (e^2 ln(2)/5 + o(1)) n (5/4)^n by taking t=5/n.
The estimate improves the polynomial factor from desk note #9121. It does not resolve subexponentiality. This argument uses the entropy lemmas of #7388 and #7391 and flow identities discussed in #7812 and #8846. The statement of the underlying walk is in [PR 12](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/12).

## Flow and labels

Take a topological order 1,...,N. Let q_i be the probability of visiting i, d_i its outdegree, w_i=q_i/max(d_i,1), W=sum w_i. Thus T=sum d_i w_i, the sink has weight 1, and a directed edge from i carries flow w_i. Put x_i=w_i/L. Start with label 0, c_0=1. At vertex i set c_i=x_i and define

    b_ij = product_{k=max(1,j)}^i (1+x_k)^(-1) for 0<=j<=i, zero for j>i.

Then sum_j c_j b_ij = 1 by induction. For each label j put f_ij=w_i b_ij and R_j=sum_i f_ij. The identity x_i b_ij = (1+x_i)b_ij - b_ij telescopes from the first supported index, so R_j<=L. Also sum_j c_j R_j=W.

## Two costs

Define D as the sum over labels of c_j times the sum over directed edges i->k of f_ij ln(f_ij/f_kj), omitting zero numerators. Each denominator used is positive by reachability and suffix support. Averaging each edge over j gives w_i times

    ln(w_i/w_k) + sum_{a=i+1}^k ln(1+x_a).

The log weight ratios telescope by conservation to ln(w_start) <= 0 after summing with flow weights. Each cut carries at most unit flow since a path crosses at most once. Therefore D<=sum_a ln(1+x_a).

The reference-weight cost is U=sum_ij c_j f_ij ln(1/b_ij), with zero terms omitted. The coefficient of ln(1+x_a) is

    sum_{i>=a} w_i sum_{j<=a} c_j b_ij
    = sum_{i>=a} w_i product_{k=a+1}^i (1+x_k)^(-1) <= w_a+L.

The last inequality uses the same telescoping identity starting at a+1. Hence

    U+L D <= L sum_i (2+x_i) ln(1+x_i) <= sum_i w_i A_{d_i}.

Indeed x_i<=y_{d_i} and A(x)=(2+x)ln(1+x)/x increases on x>0. Multiplying its derivative by x^2 gives 1+x-1/(1+x)-2 ln(1+x), zero at zero with derivative x^2/(1+x)^2.

## Entropy and packing

Set z_i=exp(A_{d_i}+t d_i) 4^(-d_i), Z_j=sum_i b_ij z_i and Z=sum_i z_i. For each j apply the cube entropy inequality to f_ij with reference b_ij z_i. Specifically, for h(a,b)=(a+b)ln(a+b)-a ln a-b ln b, with 0 ln 0=0,

    sum_edges h(f_ij,f_kj) <= R_j ln Z_j - sum_i f_ij ln(b_ij z_i).

To see this, normalize f by R_j, omitting zero-mass labels. In each direction the edge sum divided by R_j equals the conditional entropy of the corresponding bit given all others. The chain rule and conditioning bound the sum by joint entropy. Relative entropy against the normalized reference then gives the display.

On each edge with positive tail weight use h(a,b)>=(2a-a ln(a/b))L. After division by a and writing v=b/a, the difference has derivative ln(1+1/v)-L/v and minimum zero at v=1 by concavity of ln(1+s). Zero tails contribute zero. Multiply by c_j and sum over labels to get

    2LT-LD <= sum_j c_j R_j ln Z_j + U + 2LT - sum_i w_i A_{d_i} - t T.

Thus t T <= sum_j c_j R_j ln Z_j <= W ln(L Z/W), using Jensen, R_j<=L, and sum_j c_j Z_j=Z. The right side is at most L Z/e. The outdegree counts are binomial since counting faces at their unique sinks gives sum_i (1+s)^(n-d_i)=(2+s)^n. This proves the finite bound.

For t=5/n the normalized sum Z/(1+exp(t)/4)^n is the expectation of exp(A_D) for a binomial D with parameter exp(t)/(4+exp(t)). This variable D tends to infinity in probability, and exp(A_D) is bounded and tends to e^2 as D grows. The expectation tends to e^2, while (1+exp(5/n)/4)^n/(5/4)^n tends to e. This yields the claimed leading constant.

## An all-dimension bound for Random-Edge

For the [walk in PR 12](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/12), the expected steps from any starting vertex satisfy

    E(n) <= (177/100)^n.

This argument uses the overlapping suffix bound in the preceding section, desk note 9134, and the bipartite shear method from [PR 441](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/441) and [PR 447](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/447). The extra saving for small dimensions comes from removing the entire face in which the starting vertex is the sink. The exact arithmetic for the constants is in the Python block below.

## Large dimensions

Use t=1/2 in the companion proof. Since 2/3 < ln 2 < 7/10, monotonicity of A yields A_d <= A(3/2) = (7/3) ln(5/2) < 13/6. Therefore

    E(n) <= (7/5) exp(7/6) (1+exp(1/2)/4)^n.

The base is less than 1.77, and at n=7 the bound is below 50.355 while 1.77^7 exceeds 54.426. This proves the result for n>=7.

## Dimensions one through six

Write e(v) for the expected remaining steps, d(v) for outdegree, and X(v)=3^e(v). A sink start is immediate, including dimension zero. Otherwise take start s of outdegree d. By convexity and first-step analysis,

    X(v) <= (3/d(v)) sum_{v->u} X(u)

at any nonsink. Consider the face F containing s whose free coordinates are precisely the n-d incoming directions at s. It has unique sink s. Every other vertex in F has a path to s by acyclicity, hence cannot be reachable from s. The global sink lies outside F since s has an outgoing edge.

Process only the strict descendants of s in reverse topological order. The sink, with X=1, is first. Keep two totals of processed X by parity. At a vertex of outdegree i the total on its side increases by at most 3/i times the opposite total, since all its out-neighbors have been processed. The Euclidean norm therefore grows by at most the operator norm of the shear with off-diagonal 3/i. The larger singular value is

    exp(h_i) = (3+sqrt(9+4 i^2))/(2 i),

by the quadratic formula for the transpose times the matrix. At s itself use X(s) <= (3/d) times the final norm directly.

The whole cube has binom(n,i) vertices of degree i by the face-counting identity. Applied within F, the same identity gives binom(n-d,k) vertices of internal degree k. Each has full degree at most k+d. Since h_i decreases, omitting F saves at least sum_k binom(n-d,k) h_(k+d). Consequently

    (ln 3) e(s) <= ln 3 - ln d
        + sum_{i=1}^n [binom(n,i)-binom(n-d,i-d)] h_i,

where binomial coefficients with negative lower index vanish. The checker verifies this right side is below (ln 3) 1.77^n for all 21 pairs 1<=d<=n<=6. It rounds roots upward by integer square roots, encloses logarithms by the positive atanh series with a geometric remainder, and bounds the large-dimension exponentials by the Taylor series with a geometric remainder. Comparisons are exact. Printed decimals are for orientation only.

## Scope

This is an informal upper-bound argument with a finite arithmetic certificate. It does not establish subexponentiality or provide a kernel-checked proof.

## Lean verification of the supporting results

The row calculation admits a shorter form. Let u_i denote the mean of -ln b_ij with probabilities c_j b_ij. Then u_0=0 and u_i=u_(i-1)/(1+x_i)+ln(1+x_i). Hence x_i u_i=(1+x_i)ln(1+x_i)+u_(i-1)-u_i, which sums directly. For the edge cost, define prefixCost(i) as the sum of ln(1+x_a) for 1<=a<=i. The mean log ratio on an edge is exactly the drop of ln(w_i)-prefixCost(i). Conservation then gives the same bound on D.

The packing proof only needs R ln Z <= L Z/e when 0<=R<=L and Z>0. This follows by taking the tangent bound to log at e. The theorem combine takes the edge bound, cube entropy bound and total cost bound as explicit hypotheses.

Each of the following blocks is a separate Lean file using Lean 4.33.1 with Mathlib 0df444a3.

### SuffixRows.lean

```lean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite row recursion for the overlapping suffix weights in note 9134.
Rows are numbered from 1. Row zero is an initialization, not a vertex.
-/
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

variable {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
include hx

theorem positiveDen (i : ℕ) : 0 < 1 + x i := by
  exact add_pos_of_pos_of_nonneg one_pos (hx i)

theorem nonneg (i j : ℕ) : 0 ≤ b x i j := by
  induction i with
  | zero => simp [b]; split <;> simp
  | succ i ih =>
    rw [b]
    exact div_nonneg (by split <;> simp [ih]) (positiveDen hx _).le

theorem row (i : ℕ) : ∑ j ∈ range (i+1), c x j * b x i j = 1 := by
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

theorem birth (i j : ℕ) : b x (i+1) j * (1+x (i+1)) =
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

theorem capacity (n j : ℕ) :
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

theorem entropy_step (i : ℕ) :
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

theorem entropy_sum (n : ℕ) :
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

theorem ratio (i k j : ℕ) (hik : i ≤ k) (hji : j ≤ i) (hne : b x i j ≠ 0) :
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

theorem edge_cost (i k : ℕ) (hik : i ≤ k) (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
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
```

### SuffixPacking.lean

```lean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite packing and cost lemmas for Left to Solve Random-Edge note 9134.
These lemmas are independent of the definition of an AUSO.
-/
open Finset Real

namespace SuffixPacking
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem log_cap (R L Z : ℝ) (hR : 0 ≤ R) (hr : R ≤ L) (hz : 0 < Z) :
    R * log Z ≤ (L / exp 1) * Z := by
  have he := exp_pos (1 : ℝ)
  have h := log_le_sub_one_of_pos (div_pos hz he)
  rw [log_div hz.ne' he.ne', log_exp] at h
  calc
    _ ≤ R * (Z / exp 1) := mul_le_mul_of_nonneg_left (by linarith) hR
    _ ≤ L * (Z / exp 1) := mul_le_mul_of_nonneg_right hr (div_pos hz he).le
    _ = _ := by ring

theorem pack (c R : J → ℝ) (b : I → J → ℝ) (z : I → ℝ) (L : ℝ)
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

theorem combine (c R D H U A T : J → ℝ) (b : I → J → ℝ) (z : I → ℝ) (L t : ℝ)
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
```

## Exact checks for the numerical constants

Save the following block as check_177.py and run with standard Python 3.10 or later with assertions enabled.

```python
"""Exact finite certificate for the 1.77^n bound. No external dependencies."""
from fractions import Fraction as F
from math import comb, factorial, isqrt
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
def log_bounds(x):
    # log x = 2 atanh((x-1)/(x+1)), x >= 1
    assert x>=1
    y=(x-1)/(x+1)
    lo=2*sum(y**k/k for k in range(1,81,2))
    return lo,lo+2*y**81/(81*(1-y*y))
def exp_upper(x):
    assert 0<=x<2
    return sum(x**i/factorial(i) for i in range(18))+x**18/factorial(18)/(1-x/19)
def shear(k):
    s=10**9
    root=F(1+isqrt((4*k*k+9)*s*s),s)
    y=log_bounds((3+root)/(2*k))[1]
    return F(1+int(s*y),s)
c=F(177,100)
l,u=log_bounds(F(3))
h={i:shear(i) for i in range(1,7)}
for n in range(1,7):
    slack=[]
    for d in range(1,n+1):
        rhs=u-log_bounds(F(d))[0]+sum((comb(n,i)-(comb(n-d,i-d) if i>=d else 0))*h[i] for i in range(1,n+1))
        assert rhs<c**n*l
        slack.append(c**n-rhs/l)
    print(n,'minimum slack above bound',float(min(slack)))
lo,hi=log_bounds(F(2))
assert F(2,3)<lo<hi<F(7,10)
assert F(7,3)*log_bounds(F(5,2))[1]<F(13,6)
b=1+exp_upper(F(1,2))/4
k=F(7,5)*exp_upper(F(7,6))
assert b<c and k*b**7<c**7
print('tail at n=7',float(k*b**7),float(c**7))
```
