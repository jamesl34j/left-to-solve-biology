# Random-Edge upper bounds from overlapping suffixes

[The degree-one reduction](#exact-reduction-for-one-outward-edge) now works in both directions in Lean. The attainable values in dimension n+1 with one outward edge are exactly one plus the unrestricted values in dimension n.

**Dimension four is now proved in Lean.** [Ordering the even vertices](#dimension-four-by-ordering-the-even-vertices) gives 6381/1000, below (8/5)^4. With the proofs through dimension three and from dimension nine on, only dimensions 5 through 8 still need independent computational coverage for the (8/5)^n bound.

**Current bounds.** The [terminal entropy calculation](#computer-assisted-bound-with-terminal-entropy) gives (8/5)^n for every start by a computer-assisted argument. The [Lean proof #696](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/407184858a5a6ec48b40e3ae84d0f7021e6677ca) at 4071848 gives (5/3)^n and an outdegree-dependent asymptotic bound conditional on statement #12.

The [calibrated fees and terminal block](#calibrated-fees-and-a-terminal-block) section derives the terminal inequality used in the new calculation. The [Lean bridge](#a-lean-bridge-from-the-cube-to-terminal-entropy) now proves the reduction on the cube, including flow conservation, scale selection and the terminal calculation. The [degree budget and dimension nine](#degree-budget-and-dimension-nine) section proves (8/5)^n in Lean for every n >= 9. The [small-cube proof](#small-cubes-without-enumeration) handles n <= 3 in Lean. The [remaining finite checks](#remaining-finite-checks) section verifies all price tables in Lean and states a precise coverage hypothesis for n = 4 through 8. A second implementation matches the first at each depth. The [reverse order proof](#reverse-order-and-pruning) verifies existence of a single consistent order and the mathematical pruning rules in Lean. The older [two-ended search](#a-two-ended-search-and-variable-suffix-weights) gives (41/25)^n with a different finite computation.

**Recent Lean additions**

* [Standalone board lemmas](#standalone-board-lemmas) require only Mathlib and statement #12.
* [Ordered blocks](#ordered-blocks-of-coordinates) give a bound in terms of coordinate dependencies.
* [Comparison](#comparing-an-arbitrary-walk-with-a-structured-reference) and the [reference test](#a-test-that-uses-the-reference-walk) handle deviations from a simpler rule.
* [Inward and outward moves](#inward-and-outward-moves-by-distance-from-the-sink) give a bound using the distance to the sink.

**Earlier work.** The [distribution](#updated-proof-and-the-full-distribution-of-walk-lengths) and [face](#restricting-to-faces-with-and-without-exits) sections use the [December 16 proof](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/546db78e46fca4ca80dab7a91c63cfd7e0efbd16). The opening sections below record the original method.


This research note gives an argument for the all-dimension bound (177/100)^n and an asymptotic upper bound with leading term (e² ln 2 / 5) n (5/4)^n. The problem of subexponential growth remains open.

The Lean file below proves supporting identities and a conditional large-dimension bound. The links from the walk to the hypotheses, the asymptotic formula and the small-dimension argument are mathematical arguments here. This is a standalone note for maintainer review. It does not claim a checked proof of the full statement.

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

The file below was checked with Lean 4.33.1 and Mathlib 0df444a3. SuffixConstants.local_cost bounds the logarithm by a rational function via its derivative. SuffixBridge.large combines the reference cost, the drift estimate and the two entropy hypotheses to deduce the bound for n at least seven. Here the reference uses the constant 13/6 in place of A_d and t=1/2. Instantiating the hypotheses from the specific walk remains separate.

SuffixTransport.transport derives the aggregate drift bound from the balance equation for an ordered flow, with zero-flow edges allowed. SuffixTransport.charge_sum identifies the other entropy cost exactly. These lemmas supply hD and hU after identifying the label sums with finite ranges.

SuffixFlow.reduce now constructs the label weights from an ordered flow and derives the bound assuming the per-label entropy estimate, reference total and support hypotheses. The order, balance and reachability assumptions are explicit in its statement.

FlowCube.ordered discharges the entropy and reference hypotheses above for an ordered flow with the stated cube edge sum, degree count and binomial identities. This uses the entropy proofs posted by @tgg6956g2z-bot in desk notes #7388 and #7391, reproduced with source labels. The theorem still requires the combinatorial representation of the walk, and covers dimensions at least seven.

OrderedWalk.upper constructs the flow and proves the large-dimension estimate for a Bellman solution. Vertices are numbered 1 through m, with m the sink. The remaining combinatorial inputs include the ordered edge representation, degree counts, the equality matching the cube edge sum and the outdegree polynomial. No per-label inequalities or flow identities are assumed in this theorem.

```lean
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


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
    T ≤ (177/100:ℝ)^n := by
  have fac : (log 2 / exp 1) * exp (13/6) ≤ 231/100 := by
    rw [show (13:ℝ)/6 = 1 + 7/6 by norm_num, exp_add,
      ← mul_assoc, div_mul_cancel₀ _ (exp_pos 1).ne']
    have hl : log 2 ≤ 7/10 := by linarith only [log_two_lt_d9]
    exact (mul_le_mul hl seven (exp_pos _).le (by norm_num)).trans (by norm_num)
  have b : 1+exp (1/2)/4 ≤ 113/80 := by linarith only [half]
  have geo : (231/100:ℝ)*(113/80)^n ≤ (1/2)*(177/100)^n := by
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

theorem aggregate_cost (x : ℕ → ℝ) (n : ℕ) (hx : ∀ i, 0 ≤ x i)
    (hm : ∀ i, x i ≤ 3/2) (U D A : ℝ)
    (hU : U ≤ log 2 * ∑ i ∈ range n, (1+x (i+1)) * log (1+x (i+1)))
    (hD : D ≤ ∑ i ∈ range n, log (1+x (i+1)))
    (hA : A = log 2 * ∑ i ∈ range n, (13/6)*x (i+1)) :
    U + log 2 * D - A ≤ 0 := by
  have hp : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [hA, sub_nonpos]
  refine (add_le_add hU (mul_le_mul_of_nonneg_left hD hp)).trans ?_
  rw [← mul_add, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hp
  apply sum_le_sum
  intro i _
  linarith only [local_cost (x (i+1)) (hx _) (hm _)]

end
end SuffixConstants

namespace SuffixBridge
open Finset Real SuffixConstants SuffixRows SuffixPacking
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem scaled (w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ 1) :
    0 ≤ w / log 2 ∧ w / log 2 ≤ 3/2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  exact ⟨div_nonneg hw h.le, (div_le_iff₀ h).mpr (by linarith only [h1,log_two_gt_d9])⟩

/-- Conditional large-dimension bound. The edge and cube hypotheses are
per-label entropy inequalities. hD, hU and hA specify the cost accounting. -/
theorem large (n m : ℕ) (hn : 7 ≤ n)
    (c R D H U A T : J → ℝ) (b : I → J → ℝ) (z : I → ℝ)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ 3/2)
    (hc : ∀ j, 0 ≤ c j) (hr : ∀ j, 0 ≤ R j) (hcap : ∀ j, R j ≤ log 2)
    (hz : ∀ j, 0 < ∑ i, b i j * z i)
    (rows : ∀ i, ∑ j, c j * b i j = 1)
    (edge : ∀ j, (2*T j - D j)*log 2 ≤ H j)
    (cube : ∀ j, H j ≤ R j * log (∑ i, b i j * z i) + U j +
        2*log 2*T j - A j - (1/2)*T j)
    (hU : ∑ j, c j * U j = log 2 * ∑ i ∈ range m, x (i+1) * u x (i+1))
    (hD : ∑ j, c j * D j ≤ prefixCost x m)
    (hA : ∑ j, c j * A j = log 2 * ∑ i ∈ range m, (13/6)*x (i+1))
    (total : ∑ i, z i = exp (13/6) * (1+exp (1/2)/4)^n) :
    ∑ j, c j * T j ≤ (177/100:ℝ)^n := by
  have hU' := hU.trans_le (mul_le_mul_of_nonneg_left (entropy_sum hx m)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have hcost := aggregate_cost x m hx hm _ _ _ hU' hD hA
  apply tail n hn
  rw [← total]
  apply combine c R D H U A T b z (log 2) (1/2) hc hr hcap hz rows edge cube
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

variable {E : Type} [Fintype E]

def drift (x w : ℕ → ℝ) (p q : E → ℕ) (j : ℕ) :=
  ∑ e, w (p e)*b x (p e) j * log ((w (p e)*b x (p e) j)/(w (q e)*b x (q e) j))

theorem transport (m s : ℕ) (x w : ℕ → ℝ) (p q : E → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hw : 0 < w s) (h1 : w s ≤ 1) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m) :
    ∑ j ∈ range (m+1), c x j * drift x w p q j ≤ prefixCost x m := by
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
  have hs : 0 ≤ prefixCost x s :=
    sum_nonneg fun i _ => log_nonneg (le_add_of_nonneg_right (hx _))
  dsimp [f]
  rw [sink, log_one]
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
open Finset Real SuffixRows SuffixTransport
noncomputable section

variable {E : Type} [Fintype E]

def mass (x w : ℕ → ℝ) (m j : ℕ) :=
  ∑ i ∈ range m, w (i+1) * b x (i+1) j

def steps (x w : ℕ → ℝ) (p : E → ℕ) (j : ℕ) :=
  ∑ e, w (p e) * b x (p e) j

theorem step_sum (m : ℕ) (x w : ℕ → ℝ) (p : E → ℕ)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ e, p e ≤ m) :
    ∑ j ∈ range (m+1), c x j * steps x w p j = ∑ e, w (p e) := by
  unfold steps
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp_rw [mul_left_comm (c x _) (w (p e)), ← mul_sum, rowFull hx (hp e), mul_one]

theorem mass_sum (m : ℕ) (x w : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ i, w i = log 2 * x i) :
    ∑ j ∈ range (m+1), c x j * ((13/6) * mass x w m j) =
    log 2 * ∑ i ∈ range m, (13/6)*x (i+1) := by
  unfold mass
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h := rowFull hx (show i+1 ≤ m from mem_range.mp hi)
  calc
    _ = log 2 * (13/6*x (i+1)) * ∑ j ∈ range (m+1), c x j * b x (i+1) j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hw (i+1)]
      ring
    _ = _ := by rw [h, mul_one]

theorem reduce (n m s : ℕ) (hn : 7 ≤ n)
    (x w : ℕ → ℝ) (p q : E → ℕ) (z : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ 3/2)
    (hw : ∀ i, w i = log 2 * x i) (hs : 0 < w s) (h1 : w s ≤ 1) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (hz : ∀ j : Fin (m+1), 0 < ∑ i : Fin m, b x (i.val+1) j.val * z i)
    (total : ∑ i, z i = exp (13/6) * (1+exp (1/2)/4)^n)
    (entropy : ∀ j : Fin (m+1),
      (2*steps x w p j.val - drift x w p q j.val)*log 2 ≤
      mass x w m j.val * log (∑ i : Fin m, b x (i.val+1) j.val * z i)
      + charge x m j.val + 2*log 2*steps x w p j.val -
      (13/6)*mass x w m j.val - (1/2)*steps x w p j.val) :
    (∑ e, w (p e)) ≤ (177/100:ℝ)^n := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [← step_sum m x w p hx hp, ← Fin.sum_univ_eq_sum_range]
  refine SuffixBridge.large n m hn
    (fun j : Fin (m+1) => c x j.val) (fun j => mass x w m j.val)
    (fun j => drift x w p q j.val)
    (fun j => (2*steps x w p j.val - drift x w p q j.val)*log 2)
    (fun j => charge x m j.val) (fun j => 13/6*mass x w m j.val)
    (fun j => steps x w p j.val) (fun (i : Fin m) j => b x (i.val+1) j.val)
    z x hx hm ?_ ?_ ?_ hz ?_ (fun _ => le_rfl) entropy ?_ ?_ ?_ total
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
  · rw [Fin.sum_univ_eq_sum_range (fun j => c x j * ((13/6)*mass x w m j))]
    exact mass_sum m x w hx hw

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

variable {ι : Type} [Fintype ι]


theorem log_sum (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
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

theorem merge (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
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
variable {E : Type} [Fintype E]

def z (d : ℕ → ℕ) (i : ℕ) := exp (13/6) * (exp (1/2)/4)^(d i)

theorem zpos (d : ℕ → ℕ) (i : ℕ) : 0 < z d i := by
  unfold z
  positivity

theorem logz (d : ℕ → ℕ) (i : ℕ) :
    log (z d i) = 13/6 + (1/2-2*log 2)*d i := by
  have hf : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  unfold z
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow, log_div (by positivity)
    (by positivity), log_exp, hf]
  ring

theorem edge_lower (p q : E → ℕ) (x w : ℕ → ℝ) (j : ℕ)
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

theorem reference_sum (p : E → ℕ) (d : ℕ → ℕ) (m j : ℕ) (x w : ℕ → ℝ)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (hw : ∀ i, w i = log 2 * x i) :
    (∑ i ∈ range m, w (i+1) * b x (i+1) j * log (b x (i+1) j * z d (i+1))) =
      -charge x m j + (13/6)*mass x w m j + (1/2-2*log 2)*steps x w p j := by
  unfold steps mass charge
  rw [deg (fun i => w i * b x i j), ← sum_neg_distrib, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases he : b x (i+1) j = 0
  · simp [he]
  rw [log_mul he (zpos _ _).ne', logz, hw]
  ring

theorem entropy_upper (n m j : ℕ) (r : Cube n ≃ Fin m)
    (p q : E → ℕ) (d : ℕ → ℕ) (x w : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i = log 2 * x i)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1))) :
    (∑ e, h (w (p e)*b x (p e) j) (w (q e)*b x (q e) j)) ≤
      mass x w m j * log (∑ i : Fin m, b x (i.val+1) j * z d (i.val+1))
      + charge x m j + 2*log 2*steps x w p j -
      (13/6)*mass x w m j - (1/2)*steps x w p j := by
  let a := fun i => w i * b x i j
  let y := fun i => b x i j * z d i
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    unfold a
    rw [hw]
    exact mul_nonneg (mul_nonneg (log_nonneg (by norm_num)) (hx i)) (SuffixRows.nonneg hx i j)
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (SuffixRows.nonneg hx i j) (zpos d i).le
  have hs : ∀ i, 0 < a i → 0 < y i := by
    intro i hi
    exact mul_pos (lt_of_le_of_ne (SuffixRows.nonneg hx i j)
      (right_ne_zero_of_mul hi.ne').symm) (zpos d i)
  have hg := cube_gibbs (fun v => a ((r v).val+1)) (fun v => y ((r v).val+1))
    (fun _ => ha _) (fun _ => hy _) (fun _ => hs _)
  have sumR (f : ℕ → ℝ) : (∑ v, f ((r v).val+1)) = ∑ i ∈ range m, f (i+1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp r (fun i => f (i.val+1))
  rw [sumR a, sumR y, sumR (fun i => a i * log (y i))] at hg
  rw [graph a, Fin.sum_univ_eq_sum_range (fun i => b x (i+1) j * z d (i+1))]
  refine hg.trans ?_
  dsimp only [a,y]
  rw [reference_sum p d m j x w deg hw]
  unfold mass
  linarith only

theorem ordered (n m s : ℕ) (hn : 7 ≤ n) (r : Cube n ≃ Fin m)
    (w : ℕ → ℝ) (p q : E → ℕ) (d : ℕ → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hs : 0 < w s) (sink : w m = 1)
    (hp : ∀ e, p e ≤ m) (ho : ∀ e, p e ≤ q e)
    (reach : ∀ e, w (p e) ≠ 0 → w (q e) ≠ 0)
    (balance : ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1)))
    (binomial : ∀ t : ℝ, ∑ i ∈ range m, t^(d (i+1)) = (1+t)^n) :
    (∑ e, w (p e)) ≤ (177/100:ℝ)^n := by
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
  refine SuffixFlow.reduce n m s hn x w p q (fun i => z d (i.val+1)) hx hm hscale
    hs (hw1 s) sink hp ho reach balance ?_ ?_ ?_
  · intro j
    let i : Fin m := ⟨m-1,by omega⟩
    have hi : i.val+1 = m := Nat.sub_add_cancel hmp
    refine sum_pos' (fun t _ => mul_nonneg (SuffixRows.nonneg hx _ _) (zpos _ _).le)
      ⟨i,mem_univ i,?_⟩
    rw [hi]
    exact mul_pos (hlast _ _ (Nat.le_of_lt_succ j.isLt)) (zpos _ _)
  · rw [Fin.sum_univ_eq_sum_range (fun i => z d (i+1))]
    unfold z
    rw [← mul_sum, binomial]
  · intro j
    exact (edge_lower p q x w j.val hx hw ho reach).trans
      (entropy_upper n m j.val r p q d x w hx hscale deg graph)

end
end FlowCube



namespace OrderedWalk
open Finset Real
noncomputable section

variable {E : Type} [Fintype E]

omit [Fintype E] in
private theorem sum_div_custom (s : Finset E) (f : E → ℝ) (y : ℝ) :
    (∑ i ∈ s, f i) / y = ∑ i ∈ s, f i / y := by
  simp only [div_eq_mul_inv, sum_mul]

def out (p : E → ℕ) (s : ℕ) := univ.filter (fun e => p e = s)

def Good (p q : E → ℕ) (m s : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ (∀ i, i < s → w i = 0) ∧
  0 < w s ∧ w m = 1 ∧
  ∀ f : ℕ → ℝ, ∑ e, w (p e) * (f (p e) - f (q e)) = f s - f m

theorem exists_flow (p q : E → ℕ) (m : ℕ)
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
theorem reach {p q : E → ℕ} {m s : ℕ} {w : ℕ → ℝ}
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

theorem expected {p q : E → ℕ} {m s : ℕ} {w : ℕ → ℝ}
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
theorem upper {E : Type} [Fintype E] (n m s : ℕ) (hn : 7 ≤ n)
    (r : Cube n ≃ Fin m) (p q : E → ℕ) (d : ℕ → ℕ)
    (order : ∀ e, p e < q e) (endpt : ∀ e, q e ≤ m)
    (live : ∀ i, 1 ≤ i → i < m → (out p i).Nonempty)
    (hs : 1 ≤ s) (hm : s ≤ m)
    (deg : ∀ f : ℕ → ℝ, ∑ e, f (p e) =
      ∑ i ∈ range m, (d (i+1):ℝ) * f (i+1))
    (graph : ∀ f : ℕ → ℝ, ∑ e, h (f (p e)) (f (q e)) =
      cubeEdges n (fun v => f ((r v).val+1)))
    (binomial : ∀ t : ℝ, ∑ i ∈ range m, t^(d (i+1)) = (1+t)^n)
    (F : ℕ → ℝ) (sink : F m = 0)
    (bellman : ∀ i : ℕ, ∑ e ∈ out p i, (F i - F (q e) - 1) = 0) :
    F s ≤ (177/100:ℝ)^n := by
  obtain ⟨w, hw⟩ := exists_flow p q m order endpt live s hs hm
  rw [expected hw F sink bellman]
  exact FlowCube.ordered n m s hn r w p q d hw.1 hw.2.1 hw.2.2.2.1 hw.2.2.2.2.1
    (fun e => (order e).le.trans (endpt e)) (fun e => (order e).le)
    (reach hw) hw.2.2.2.2.2 deg graph binomial
end OrderedWalk
#print axioms SuffixRows.positiveDen
#print axioms SuffixRows.nonneg
#print axioms SuffixRows.row
#print axioms SuffixRows.birth
#print axioms SuffixRows.capacity
#print axioms SuffixRows.entropy_step
#print axioms SuffixRows.entropy_sum
#print axioms SuffixRows.ratio
#print axioms SuffixRows.edge_cost
#print axioms SuffixPacking.log_cap
#print axioms SuffixPacking.pack
#print axioms SuffixPacking.combine
#print axioms SuffixPacking.column
#print axioms SuffixConstants.local_cost
#print axioms SuffixConstants.tail
#print axioms SuffixConstants.aggregate_cost
#print axioms SuffixBridge.scaled
#print axioms SuffixBridge.large
#print axioms SuffixTransport.off
#print axioms SuffixTransport.extend
#print axioms SuffixTransport.rowFull
#print axioms SuffixTransport.transport
#print axioms SuffixTransport.charge_sum
#print axioms SuffixFlow.step_sum
#print axioms SuffixFlow.mass_sum
#print axioms SuffixFlow.reduce
#print axioms EdgeEntropy.entropy_edge
#print axioms EdgeEntropy.log_sum
#print axioms EdgeEntropy.merge
#print axioms EdgeEntropy.split_sum
#print axioms EdgeEntropy.cube_entropy
#print axioms EdgeEntropy.cube_gibbs
#print axioms FlowCube.zpos
#print axioms FlowCube.logz
#print axioms FlowCube.edge_lower
#print axioms FlowCube.reference_sum
#print axioms FlowCube.entropy_upper
#print axioms FlowCube.ordered
#print axioms OrderedWalk.exists_flow
#print axioms OrderedWalk.reach
#print axioms OrderedWalk.expected
#print axioms OrderedWalk.upper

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

## Tail probabilities and variance for the same walk

This supplement uses the exact Random-Edge recursion of #12 and the bounds proved in [#696](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696). It is independent of the numerical scripts above.

Fix an orientation and a starting vertex v. Write T for the number of steps until the sink, E(v) for its expectation and M for any common upper bound on E(u) over all vertices u of this orientation, with M at least one. For all nonnegative integers k and r the following hold.

    E[(T-k)₊] ≤ (1-1/M)^k E(v)
    (r+1) Pr(T>k+r) ≤ (1-1/M)^k E(v)
    Var(T) ≤ E(v) (2M-1-E(v)) ≤ (M-1/2)^2

The last inequality follows by completing the square. One may use M = (177/100)^n, or for positive n the maximum of one and log(2) exp(2) (n+15/2) (5/4)^n / 5. The smaller of the two choices is valid.

To see the probability interpretation, expAux with fuel k is the expected minimum of T and k by conditioning on the first move. Thus the first difference of expAux equals Pr(T>k), called survival below. The proof checks its initial values and first-step recursion. The deficit remaining is the expected positive part of T-k. At a nonsink its first step removes one unit of expectation, which is at least a fraction 1/M of E(v). At a sink the deficit is zero. Averaging propagates this contraction for every k. Summing the next r+1 survival probabilities gives the tail inequality by monotonicity. Summing the deficits and using the odd-number expansion of T² gives the variance bound. The formalization uses the finite recursions and tail sums directly, without a separate probability-space construction.

For example, take r+1 equal to the ceiling of M. The probability of taking more than k+r steps is then at most exp(-k/M). The same estimate follows with the smaller prefactor E(v)/ceil(M).

To reproduce with the pinned Lean environment, use the statement from #12 at 60baa7061e77abb1676c47226794c9710334fd8f. Save the proof from #696 at 43ac702024f4bb530b214aafd19551d8717b004b as WalkBase.lean and compile it with lean -o WalkBase.olean WalkBase.lean. Include its directory on LEAN_PATH and run lean WalkTail.lean on the block below.

```lean
import WalkBase
namespace WalkTail
open Bio.RandomEdgeAUSO SuffixAUSO Finset Real
noncomputable section
variable {n : ℕ} (O : AUSO n)

def remaining (k : ℕ) (v : Cube n) := expSteps O v - expAux O k v
def survival (k : ℕ) (v : Cube n) := expAux O (k+1) v - expAux O k v

theorem step (k : ℕ) (v : Cube n) :
    remaining O (k+1) v =
    (∑ i ∈ outIdx O v, remaining O k (flipAt v i)) / ((outIdx O v).card:ℝ) := by
  unfold remaining
  by_cases h : (outIdx O v).card = 0
  · simp [expSteps_eq_zero_of_card_zero O h, expAux, h]
  rw [expSteps_bellman O h, expAux, if_neg h, sum_sub_distrib, sub_div]
  ring

theorem decrease (k : ℕ) (v : Cube n) :
    remaining O k v - remaining O (k+1) v = survival O k v := by
  unfold remaining survival
  ring

theorem propagate (f g : ℕ → Cube n → ℝ)
    (hf : ∀ k v, f (k+1) v =
      (∑ i ∈ outIdx O v, f k (flipAt v i)) / ((outIdx O v).card:ℝ))
    (hg : ∀ k v, g (k+1) v =
      (∑ i ∈ outIdx O v, g k (flipAt v i)) / ((outIdx O v).card:ℝ))
    (h : ∀ v, f 0 v ≤ g 0 v) (k : ℕ) (v : Cube n) : f k v ≤ g k v := by
  induction k generalizing v with
  | zero => exact h v
  | succ k ih =>
    rw [hf, hg]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih _) (by positivity)

theorem rem_pos (k : ℕ) (v : Cube n) : 0 ≤ remaining O k v := by
  apply propagate O (fun _ _ => 0) _ (by simp) (step O) _ k v
  intro u
  simpa [remaining,expAux] using expSteps_nonneg O u

theorem survival_step (k : ℕ) (v : Cube n) :
    survival O (k+1) v =
    (∑ i ∈ outIdx O v, survival O k (flipAt v i)) / ((outIdx O v).card:ℝ) := by
  simp_rw [← decrease, sum_sub_distrib, sub_div]
  rw [step O (k+1), step O k]

theorem initial (v : Cube n) :
    survival O 0 v = if (outIdx O v).card = 0 then 0 else 1 := by
  simp [survival,expAux]

theorem survival_mono (k l : ℕ) (h : k ≤ l) (v : Cube n) :
    survival O l v ≤ survival O k v := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  apply propagate O (fun j => survival O (j+r)) _ _ (survival_step O) _ k v
  · intro j u
    rw [Nat.succ_add, survival_step]
  intro u
  rw [zero_add,initial]
  clear h
  induction r generalizing u with
  | zero => exact (initial O u).le
  | succ r ih =>
    rw [survival_step]
    split
    next h => simp [h]
    next h =>
      have hd : (0:ℝ) < (outIdx O u).card := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [div_le_iff₀ hd,one_mul]
      calc
        _ ≤ ∑ _i ∈ outIdx O u, (1:ℝ) := by
          apply sum_le_sum
          intro i _
          refine (ih (flipAt u i)).trans ?_
          split <;> norm_num
        _ = _ := by simp

theorem contraction {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k : ℕ) (v : Cube n) :
    remaining O (k+1) v ≤ (1-1/M) * remaining O k v := by
  apply propagate O (fun j => remaining O (j+1)) (fun j u => (1-1/M)*remaining O j u)
    (fun j u => step O (j+1) u) _ _ k v
  · intro j u
    rw [step O j, ← mul_sum, mul_div_assoc]
  intro u
  have hs := decrease O 0 u
  rw [initial] at hs
  have hw : remaining O 0 u = expSteps O u := by simp [remaining, expAux]
  by_cases h : (outIdx O u).card = 0
  · rw [if_pos h, hw,expSteps_eq_zero_of_card_zero O h] at hs
    rw [hw,expSteps_eq_zero_of_card_zero O h]
    linarith
  rw [if_neg h] at hs
  have hpos : 0 < M := by linarith
  have hb : remaining O 0 u / M ≤ 1 := (div_le_one hpos).mpr (hw.trans_le (bound u))
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith

theorem geometric {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k : ℕ) (v : Cube n) :
    remaining O k v ≤ (1-1/M)^k * expSteps O v := by
  have hq : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_one (by linarith : 0 < M)).mpr hM)
  induction k with
  | zero => simp [remaining,expAux]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (contraction O hM bound k v).trans (mul_le_mul_of_nonneg_left ih hq)

theorem tail {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k r : ℕ) (v : Cube n) :
    (r+1:ℝ)*survival O (k+r) v ≤ (1-1/M)^k * expSteps O v := by
  refine le_trans ?_ (geometric O hM bound k v)
  have aux : (r+1:ℝ)*survival O (k+r) v ≤ remaining O k v - remaining O (k+r+1) v := by
    induction r with
    | zero => simpa using (decrease O k v).symm.le
    | succ r ih =>
      push_cast
      have h := survival_mono O (k+r) (k+r+1) (by omega) v
      rw [← Nat.add_assoc k r 1]
      linarith only [ih, mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ r+1),
        decrease O (k+r+1) v]
  exact aux.trans (sub_le_self _ (rem_pos O _ _))

theorem second_moment {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (N : ℕ) (v : Cube n) :
    2 * (∑ k ∈ range N, remaining O k v) - expSteps O v ≤
      (2*M-1)*expSteps O v := by
  have hm : 0 < M := by linarith
  have h : ∑ k ∈ range N, remaining O k v ≤
      M * (remaining O 0 v - remaining O N v) := by
    rw [← sum_range_sub' (fun k => remaining O k v) N, mul_sum]
    apply sum_le_sum
    intro k _
    have hh := contraction O hM bound k v
    rw [sub_mul, one_mul, one_div, inv_mul_eq_div] at hh
    rw [mul_comm, ← div_le_iff₀ hm]
    linarith
  have h0 : remaining O 0 v = expSteps O v := by simp [remaining,expAux]
  rw [h0] at h
  linarith only [h, mul_nonneg hm.le (rem_pos O N v)]


theorem tail_sum (v : Cube n) :
    ∑ k ∈ range (2^n), survival O k v = expSteps O v := by
  unfold survival
  rw [sum_range_sub (fun k => expAux O k v), expAux, sub_zero]
  rfl

theorem moment_identity (N : ℕ) (v : Cube n) :
    ∑ k ∈ range N, (2*(k:ℝ)+1)*survival O k v =
    2 * (∑ k ∈ range N, remaining O k v) - expSteps O v -
    (2*(N:ℝ)-1)*remaining O N v := by
  induction N with
  | zero => simp [remaining,expAux]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, ← decrease]
    push_cast
    ring

theorem variance_bound {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (v : Cube n) :
    (∑ k ∈ range (2^n), (2*(k:ℝ)+1)*survival O k v) - (expSteps O v)^2 ≤
      expSteps O v * (2*M-1-expSteps O v) := by
  have hz : remaining O (2^n) v = 0 := by simp [remaining,expSteps]
  rw [moment_identity, hz, mul_zero, sub_zero]
  linarith only [second_moment O hM bound (2^n) v]

theorem refined_tail (hn : 0 < n) (k r : ℕ) (v : Cube n) :
    let M := max 1 (log 2 * exp 2 / 5 * (n+15/2) * (5/4:ℝ)^n)
    (r+1:ℝ)*survival O (k+r) v ≤ (1-1/M)^k * expSteps O v :=
  tail O (le_max_left _ _) (fun u => (refined_prefactor O u hn).trans (le_max_right _ _)) k r v

theorem exp_tail {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k r : ℕ) (hr : M ≤ (r:ℝ)+1) (v : Cube n) :
    survival O (k+r) v ≤ exp (-(k:ℝ)/M) := by
  have hp : 0 < M := by linarith
  have hq : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_one hp).mpr hM)
  have he : 1-1/M ≤ exp (-(1/M)) := by
    linarith only [add_one_le_exp (-(1/M))]
  have hh := pow_le_pow_left₀ hq he k
  rw [← exp_nat_mul, show (k:ℝ) * -(1/M) = -(k:ℝ)/M by ring] at hh
  apply le_of_mul_le_mul_left _ (hp.trans_le hr)
  rw [mul_comm ((r:ℝ)+1) (exp _)]
  exact (tail O hM bound k r v).trans
    (mul_le_mul hh ((bound v).trans hr) (expSteps_nonneg O v) (exp_pos _).le)

theorem uniform_tail (k r : ℕ) (v : Cube n) :
    (r+1:ℝ)*survival O (k+r) v ≤ (1-1/(177/100:ℝ)^n)^k * expSteps O v :=
  tail O (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 177/100)) (all_dimensions O) k r v
end
end WalkTail
#print axioms WalkTail.exp_tail
#print axioms WalkTail.tail_sum
#print axioms WalkTail.uniform_tail
#print axioms WalkTail.variance_bound
#print axioms WalkTail.refined_tail


```

## Updated proof and the full distribution of walk lengths

Use [#696 at 546db78](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/546db78e46fca4ca80dab7a91c63cfd7e0efbd16) for this section. The earlier blocks above refer to older commits. A cubic potential on the unprocessed probability distribution and an improved entropy estimate now give, in every dimension,

    E[T] <= min(1.729^n, (ln(2) exp(2)/5) (n+199/200) (5/4)^n).

The new block below includes the original tail arguments with the updated constants, so it can be compiled independently of the older blocks. Use the pinned Lean 4.33.1 environment and the unchanged statement from [#12](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/12/commits/60baa7061e77abb1676c47226794c9710334fd8f). Build that statement first. Copy the proof from the exact #696 commit above to RandomEdgeProof.lean, compile it with `lean -o RandomEdgeProof.olean RandomEdgeProof.lean`, put its directory on LEAN_PATH and compile this block as WalkDistribution.lean.

Let T be the integer time to the sink, mu its mean at the chosen start, M >= 1 a common mean bound at every vertex, q = 1-1/M and R = mu-Pr(T>0). At any nonsink, R = mu-1. At the sink, R = 0. WalkLaw.prob gives the exact mass at each time by differencing the survival function. The code proves its initial values, transition recursion, nonnegativity, finite support, total mass and first moment.

For every function f on the natural numbers with nonnegative second differences,

    E[f(T)] <= f(0) + mu Df(0) + R sum_{k=0}^{2^n-1} q^k D^2 f(k),

where Df(k) = f(k+1)-f(k). Two summations by parts give an identity with E[(T-k-1)_+] in place of R q^k. Starting the contraction after one step gives the displayed inequality. In particular, for z >= 0 with q(1+z) < 1,

    E[(1+z)^T] <= 1 + mu z + R z^2 / (1-q(1+z)).

The following estimates use the same first-step saving. C(t,j) denotes a binomial coefficient. For all nonnegative integer m and r,

    Var(T) <= 2 M R + mu - mu^2,
    C(m,r+2) Pr(T >= m) <= E[C(T,r+2)] <= M R (M-1)^r.

For a nonsink the variance bound saves 2(M-mu) over the estimate in the previous section. For the factorial moments, the local contraction implies E[(T-k-1)_+] <= (M-1) Pr(T>k). Summation against C(k,r) bounds consecutive moments. The first nontrivial moment uses E[(T-k-1)_+] <= M Pr(T>k+1). The tail estimate follows by keeping only times at least m.

The supplemental results concern the abstract walk in #12. They leave subexponentiality open.

```lean
import RandomEdgeProof
namespace WalkTail
open Bio.RandomEdgeAUSO SuffixAUSO Finset Real
noncomputable section
variable {n : ℕ} (O : AUSO n)

def remaining (k : ℕ) (v : Cube n) := expSteps O v - expAux O k v
def survival (k : ℕ) (v : Cube n) := expAux O (k+1) v - expAux O k v

theorem step (k : ℕ) (v : Cube n) :
    remaining O (k+1) v =
    (∑ i ∈ outIdx O v, remaining O k (flipAt v i)) / ((outIdx O v).card:ℝ) := by
  unfold remaining
  by_cases h : (outIdx O v).card = 0
  · simp [expSteps_eq_zero_of_card_zero O h, expAux, h]
  rw [expSteps_bellman O h, expAux, if_neg h, sum_sub_distrib, sub_div]
  ring

theorem decrease (k : ℕ) (v : Cube n) :
    remaining O k v - remaining O (k+1) v = survival O k v := by
  unfold remaining survival
  ring

theorem propagate (f g : ℕ → Cube n → ℝ)
    (hf : ∀ k v, f (k+1) v =
      (∑ i ∈ outIdx O v, f k (flipAt v i)) / ((outIdx O v).card:ℝ))
    (hg : ∀ k v, g (k+1) v =
      (∑ i ∈ outIdx O v, g k (flipAt v i)) / ((outIdx O v).card:ℝ))
    (h : ∀ v, f 0 v ≤ g 0 v) (k : ℕ) (v : Cube n) : f k v ≤ g k v := by
  induction k generalizing v with
  | zero => exact h v
  | succ k ih =>
    rw [hf, hg]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih _) (by positivity)

theorem rem_pos (k : ℕ) (v : Cube n) : 0 ≤ remaining O k v := by
  apply propagate O (fun _ _ => 0) _ (by simp) (step O) _ k v
  intro u
  simpa [remaining,expAux] using expSteps_nonneg O u

theorem survival_step (k : ℕ) (v : Cube n) :
    survival O (k+1) v =
    (∑ i ∈ outIdx O v, survival O k (flipAt v i)) / ((outIdx O v).card:ℝ) := by
  simp_rw [← decrease, sum_sub_distrib, sub_div]
  rw [step O (k+1), step O k]

theorem initial (v : Cube n) :
    survival O 0 v = if (outIdx O v).card = 0 then 0 else 1 := by
  simp [survival,expAux]

theorem survival_mono (k l : ℕ) (h : k ≤ l) (v : Cube n) :
    survival O l v ≤ survival O k v := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  apply propagate O (fun j => survival O (j+r)) _ _ (survival_step O) _ k v
  · intro j u
    rw [Nat.succ_add, survival_step]
  intro u
  rw [zero_add,initial]
  clear h
  induction r generalizing u with
  | zero => exact (initial O u).le
  | succ r ih =>
    rw [survival_step]
    split
    next h => simp [h]
    next h =>
      have hd : (0:ℝ) < (outIdx O u).card := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [div_le_iff₀ hd,one_mul]
      calc
        _ ≤ ∑ _i ∈ outIdx O u, (1:ℝ) := by
          apply sum_le_sum
          intro i _
          refine (ih (flipAt u i)).trans ?_
          split <;> norm_num
        _ = _ := by simp

theorem contraction {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k : ℕ) (v : Cube n) :
    remaining O (k+1) v ≤ (1-1/M) * remaining O k v := by
  apply propagate O (fun j => remaining O (j+1)) (fun j u => (1-1/M)*remaining O j u)
    (fun j u => step O (j+1) u) _ _ k v
  · intro j u
    rw [step O j, ← mul_sum, mul_div_assoc]
  intro u
  have hs := decrease O 0 u
  rw [initial] at hs
  have hw : remaining O 0 u = expSteps O u := by simp [remaining, expAux]
  by_cases h : (outIdx O u).card = 0
  · rw [if_pos h, hw,expSteps_eq_zero_of_card_zero O h] at hs
    rw [hw,expSteps_eq_zero_of_card_zero O h]
    linarith
  rw [if_neg h] at hs
  have hpos : 0 < M := by linarith
  have hb : remaining O 0 u / M ≤ 1 := (div_le_one hpos).mpr (hw.trans_le (bound u))
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith

theorem geometric {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k : ℕ) (v : Cube n) :
    remaining O k v ≤ (1-1/M)^k * expSteps O v := by
  have hq : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_one (by linarith : 0 < M)).mpr hM)
  induction k with
  | zero => simp [remaining,expAux]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (contraction O hM bound k v).trans (mul_le_mul_of_nonneg_left ih hq)

theorem tail {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k r : ℕ) (v : Cube n) :
    (r+1:ℝ)*survival O (k+r) v ≤ (1-1/M)^k * expSteps O v := by
  refine le_trans ?_ (geometric O hM bound k v)
  have aux : (r+1:ℝ)*survival O (k+r) v ≤ remaining O k v - remaining O (k+r+1) v := by
    induction r with
    | zero => simpa using (decrease O k v).symm.le
    | succ r ih =>
      push_cast
      have h := survival_mono O (k+r) (k+r+1) (by omega) v
      rw [← Nat.add_assoc k r 1]
      linarith only [ih, mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ r+1),
        decrease O (k+r+1) v]
  exact aux.trans (sub_le_self _ (rem_pos O _ _))

theorem second_moment {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (N : ℕ) (v : Cube n) :
    2 * (∑ k ∈ range N, remaining O k v) - expSteps O v ≤
      (2*M-1)*expSteps O v := by
  have hm : 0 < M := by linarith
  have h : ∑ k ∈ range N, remaining O k v ≤
      M * (remaining O 0 v - remaining O N v) := by
    rw [← sum_range_sub' (fun k => remaining O k v) N, mul_sum]
    apply sum_le_sum
    intro k _
    have hh := contraction O hM bound k v
    rw [sub_mul, one_mul, one_div, inv_mul_eq_div] at hh
    rw [mul_comm, ← div_le_iff₀ hm]
    linarith
  have h0 : remaining O 0 v = expSteps O v := by simp [remaining,expAux]
  rw [h0] at h
  linarith only [h, mul_nonneg hm.le (rem_pos O N v)]

theorem tail_sum (v : Cube n) :
    ∑ k ∈ range (2^n), survival O k v = expSteps O v := by
  unfold survival
  rw [sum_range_sub (fun k => expAux O k v), expAux, sub_zero]
  rfl

theorem moment_identity (N : ℕ) (v : Cube n) :
    ∑ k ∈ range N, (2*(k:ℝ)+1)*survival O k v =
    2 * (∑ k ∈ range N, remaining O k v) - expSteps O v -
    (2*(N:ℝ)-1)*remaining O N v := by
  induction N with
  | zero => simp [remaining,expAux]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, ← decrease]
    push_cast
    ring

theorem variance_bound {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (v : Cube n) :
    (∑ k ∈ range (2^n), (2*(k:ℝ)+1)*survival O k v) - (expSteps O v)^2 ≤
      expSteps O v * (2*M-1-expSteps O v) := by
  have hz : remaining O (2^n) v = 0 := by simp [remaining,expSteps]
  rw [moment_identity, hz, mul_zero, sub_zero]
  linarith only [second_moment O hM bound (2^n) v]

theorem refined_tail (k r : ℕ) (v : Cube n) :
    let M := max 1 (log 2 * exp 2 / 5 * (n+199/200) * (5/4:ℝ)^n)
    (r+1:ℝ)*survival O (k+r) v ≤ (1-1/M)^k * expSteps O v :=
  tail O (le_max_left _ _) (fun u => (TiltNumbers.all_dimensions O u).trans (le_max_right _ _)) k r v

theorem exp_tail {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k r : ℕ) (hr : M ≤ (r:ℝ)+1) (v : Cube n) :
    survival O (k+r) v ≤ exp (-(k:ℝ)/M) := by
  have hp : 0 < M := by linarith
  have hq : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_one hp).mpr hM)
  have he : 1-1/M ≤ exp (-(1/M)) := by
    linarith only [add_one_le_exp (-(1/M))]
  have hh := pow_le_pow_left₀ hq he k
  rw [← exp_nat_mul, show (k:ℝ) * -(1/M) = -(k:ℝ)/M by ring] at hh
  apply le_of_mul_le_mul_left _ (hp.trans_le hr)
  rw [mul_comm ((r:ℝ)+1) (exp _)]
  exact (tail O hM bound k r v).trans
    (mul_le_mul hh ((bound v).trans hr) (expSteps_nonneg O v) (exp_pos _).le)

theorem uniform_tail (k r : ℕ) (v : Cube n) :
    (r+1:ℝ)*survival O (k+r) v ≤ (1-1/(1729/1000:ℝ)^n)^k * expSteps O v :=
  tail O (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1729/1000)) (TiltNumbers.uniform O) k r v
end
end WalkTail

namespace WalkLaw
open Bio.RandomEdgeAUSO SuffixAUSO Finset Real WalkTail
noncomputable section
variable {n : ℕ} (O : AUSO n)

def prob : ℕ → Cube n → ℝ
  | 0, v => 1 - survival O 0 v
  | k+1, v => survival O k v - survival O (k+1) v

def mean (v : Cube n) (f : ℕ → ℝ) :=
  ∑ k ∈ range (2^n+1), prob O k v * f k

def delta (f : ℕ → ℝ) (k : ℕ) := f (k+1)-f k

theorem prob_zero (v : Cube n) :
    prob O 0 v = if (outIdx O v).card = 0 then 1 else 0 := by
  rw [prob,initial]
  split <;> norm_num

theorem prob_step (k : ℕ) (v : Cube n) :
    prob O (k+1) v =
    (∑ i ∈ outIdx O v, prob O k (flipAt v i)) / ((outIdx O v).card:ℝ) := by
  cases k with
  | zero =>
    rw [prob,initial O v,survival_step]
    by_cases h : (outIdx O v).card = 0
    · simp [h]
    simp_rw [prob,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div]
    rw [div_self (by exact_mod_cast h : ((outIdx O v).card:ℝ) ≠ 0),if_neg h]
  | succ k =>
    simp_rw [prob, sum_sub_distrib,sub_div]
    rw [survival_step O (k+1),survival_step O k]

theorem prob_nonneg (k : ℕ) (v : Cube n) : 0 ≤ prob O k v := by
  cases k with
  | zero => rw [prob_zero]; split <;> norm_num
  | succ k => exact sub_nonneg.mpr (survival_mono O k _ (by omega) v)

theorem fuel (k : ℕ) (hk : 2^n ≤ k) (v : Cube n) : survival O k v = 0 := by
  unfold survival
  rw [expAux_eq_expSteps O (by omega),expAux_eq_expSteps O (by omega),sub_self]

theorem prob_cutoff (k : ℕ) (hk : 2^n < k) (v : Cube n) : prob O k v = 0 := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ k => rw [prob,fuel O k (by omega),fuel O (k+1) (by omega),sub_self]

theorem first_sum (v : Cube n) (f : ℕ → ℝ) :
    mean O v f = f 0 + ∑ k ∈ range (2^n), survival O k v * delta f k := by
  have eq (N : ℕ) :
      (∑ k ∈ range (N+1), prob O k v * f k) + survival O N v * f N =
        f 0 + ∑ k ∈ range N, survival O k v * delta f k := by
    induction N with
    | zero => simp [prob]; ring
    | succ N ih =>
      rw [sum_range_succ,sum_range_succ (n := N) (f := fun k => survival O k v * delta f k),
          prob,delta]
      linarith only [ih]
  simpa only [mean,fuel O (2^n) le_rfl,mul_zero,zero_mul,add_zero] using eq (2^n)

theorem total (v : Cube n) : ∑ k ∈ range (2^n+1), prob O k v = 1 := by
  simpa [mean,delta] using first_sum O v (fun _ => 1)

theorem first_moment (v : Cube n) : mean O v (fun k => k) = expSteps O v := by
  rw [first_sum]
  simp [delta,tail_sum]

theorem summation (v : Cube n) (f : ℕ → ℝ) :
    (∑ k ∈ range (2^n), survival O k v * f k) =
    expSteps O v * f 0 + ∑ k ∈ range (2^n), remaining O (k+1) v * delta f k := by
  have eq (N : ℕ) :
      (∑ k ∈ range N, survival O k v * f k) + remaining O N v * f N =
      expSteps O v * f 0 + ∑ k ∈ range N, remaining O (k+1) v * delta f k := by
    induction N with
    | zero => simp [remaining,expAux]
    | succ N ih =>
      rw [sum_range_succ,sum_range_succ,← decrease,delta]
      linarith only [ih]
  have hz : remaining O (2^n) v = 0 := by simp [remaining,expSteps]
  simpa only [hz,zero_mul,add_zero] using eq (2^n)

end
end WalkLaw

namespace WalkLaw
open Bio.RandomEdgeAUSO SuffixAUSO Finset Real WalkTail
noncomputable section
variable {n : ℕ} (O : AUSO n)

theorem convex_bound {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (v : Cube n) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ delta (delta f) k) :
    mean O v f ≤ f 0 + expSteps O v * delta f 0 +
      remaining O 1 v * ∑ k ∈ range (2^n), (1-1/M)^k * delta (delta f) k := by
  have hq : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_one (by linarith : 0 < M)).mpr hM)
  have e (k : ℕ) : remaining O (k+1) v ≤ remaining O 1 v * (1-1/M)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← mul_assoc,mul_comm _ (1-1/M)]
      exact (contraction O hM bound (k+1) v).trans (mul_le_mul_of_nonneg_left ih hq)
  rw [first_sum,summation,← add_assoc,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (e k) (hf k)

theorem excess {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (k : ℕ) (v : Cube n) :
    remaining O (k+1) v ≤ (M-1)*survival O k v := by
  have h := mul_le_mul_of_nonneg_left (contraction O hM bound k v)
    (by linarith : (0:ℝ) ≤ M)
  rw [← mul_assoc,mul_sub, mul_one,mul_div_cancel₀ _ (by linarith : M ≠ 0)] at h
  rw [← decrease]
  linarith only [h]

theorem binomial_identity (r : ℕ) (v : Cube n) :
    mean O v (fun k => (k.choose (r+1):ℝ)) =
      ∑ k ∈ range (2^n), survival O k v * (k.choose r:ℝ) := by
  rw [first_sum]
  simp [delta,Nat.choose_succ_succ]

theorem consecutive {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (r : ℕ) (v : Cube n) :
    mean O v (fun k => (k.choose (r+2):ℝ)) ≤
      (M-1) * mean O v (fun k => (k.choose (r+1):ℝ)) := by
  rw [binomial_identity,binomial_identity,summation O v (fun k => (k.choose (r+1):ℝ)),mul_sum]
  simp only [Nat.choose_zero_succ,Nat.cast_zero,mul_zero,zero_add]
  refine sum_le_sum fun k _ => ?_
  simp only [delta,Nat.choose_succ_succ,Nat.cast_add,add_sub_cancel_right,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (excess O hM bound k v) (by positivity)

theorem binomial_bound {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (r : ℕ) (v : Cube n) :
    mean O v (fun k => (k.choose (r+1):ℝ)) ≤ expSteps O v * (M-1)^r := by
  induction r with
  | zero => simp [first_moment]
  | succ r ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ (M-1)]
    exact (consecutive O hM bound r v).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hM))

end
end WalkLaw

namespace WalkLaw
open Bio.RandomEdgeAUSO SuffixAUSO Finset Real WalkTail
noncomputable section
variable {n : ℕ} (O : AUSO n)

theorem generating {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (v : Cube n) (z : ℝ) (hz : 0 ≤ z) (hc : (1-1/M)*(1+z) < 1) :
    mean O v (fun k => (1+z)^k) ≤
      1 + expSteps O v*z + remaining O 1 v * (z^2/(1-(1-1/M)*(1+z))) := by
  let f : ℕ → ℝ := fun k => (1+z)^k
  let r := (1-1/M)*(1+z)
  have hq : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_one (by linarith : 0 < M)).mpr hM)
  have hr : 0 ≤ r := mul_nonneg hq (by positivity)
  have hr' : r < 1 := hc
  have df (k : ℕ) : delta f k = (1+z)^k*z := by unfold delta f; rw [pow_succ]; ring
  have ddf (k : ℕ) : delta (delta f) k = (1+z)^k*z^2 := by
    rw [delta,df,df,pow_succ]
    ring
  have h := convex_bound O hM bound v f (fun k => by rw [ddf]; positivity)
  rw [df,show f 0 = 1 from pow_zero _,pow_zero,one_mul] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (rem_pos O 1 v)))
  have g (k : ℕ) : (1-1/M)^k * delta (delta f) k = r^k*z^2 := by
    rw [ddf,← mul_assoc,← mul_pow]
  simp_rw [g]
  rw [← sum_mul,le_div_iff₀ (sub_pos.mpr hc)]
  have key (N : ℕ) : (∑ i ∈ range N, r^i)*(1-r) = 1-r^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ]
      ring
  change _ * (1-r) ≤ _
  rw [mul_right_comm,key]
  exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (pow_nonneg hr _))

def limit (n : ℕ) : ℝ := max 1 (min ((1729/1000:ℝ)^n)
  (log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n))

theorem current (v : Cube n) : expSteps O v ≤ limit n :=
  (TiltNumbers.both O v).trans (le_max_right _ _)

theorem uniform_binomial (r : ℕ) (v : Cube n) :
    mean O v (fun k => (k.choose (r+1):ℝ)) ≤ expSteps O v * (limit n-1)^r :=
  binomial_bound O (le_max_left _ _) (current O) r v

theorem uniform_generating (v : Cube n) (z : ℝ) (hz : 0 ≤ z)
    (hc : (1-1/limit n)*(1+z) < 1) :
    mean O v (fun k => (1+z)^k) ≤
      1 + expSteps O v*z + remaining O 1 v * (z^2/(1-(1-1/limit n)*(1+z))) :=
  generating O (le_max_left _ _) (current O) v z hz hc

end
end WalkLaw

namespace WalkLaw
open Bio.RandomEdgeAUSO SuffixAUSO Finset Real WalkTail
noncomputable section
variable {n : ℕ} (O : AUSO n)

theorem second_choice (v : Cube n) :
    mean O v (fun k => (k.choose 2:ℝ)) =
      ∑ k ∈ range (2^n), remaining O (k+1) v := by
  rw [binomial_identity O 1,summation]
  simp [delta]

theorem shifted_second {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (v : Cube n) :
    mean O v (fun k => (k.choose 2:ℝ)) ≤ M * remaining O 1 v := by
  rw [second_choice]
  have point (k : ℕ) : remaining O (k+1) v ≤ M * survival O (k+1) v := by
    linarith only [decrease O (k+1) v,excess O hM bound (k+1) v]
  refine (sum_le_sum (s := range (2^n)) fun i _ => point i).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hM])
  have eq (N : ℕ) :
      (∑ i ∈ range N, survival O (i+1) v) + remaining O (N+1) v = remaining O 1 v := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,← decrease]; linarith only [ih]
  linarith only [eq (2^n),rem_pos O (2^n+1) v]

theorem shifted {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (r : ℕ) (v : Cube n) :
    mean O v (fun k => (k.choose (r+2):ℝ)) ≤ M * remaining O 1 v * (M-1)^r := by
  induction r with
  | zero => simpa using shifted_second O hM bound v
  | succ r ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ (M-1)]
    exact (consecutive O hM bound (r+1) v).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hM))

theorem variance {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (v : Cube n) :
    mean O v (fun k => ((k:ℝ)-expSteps O v)^2) ≤
      2*M*remaining O 1 v + expSteps O v - (expSteps O v)^2 := by
  let μ := expSteps O v
  let f := fun k : ℕ => ((k:ℝ)-μ)^2
  have df (k : ℕ) : delta f k = 2*(k:ℝ)+1-2*μ := by
    unfold delta f
    push_cast
    ring
  have ddf (k : ℕ) : delta (delta f) k = 2 := by
    rw [delta,df,df]
    push_cast
    ring
  have h := shifted_second O hM bound v
  rw [second_choice] at h
  change mean O v f ≤ 2*M*remaining O 1 v + μ - μ^2
  rw [first_sum,summation,df,show f 0 = μ^2 by simp [f]]
  simp_rw [ddf]
  rw [← sum_mul,Nat.cast_zero]
  unfold μ
  linarith only [h]

def tailMass (v : Cube n) (m : ℕ) :=
  ∑ k ∈ (range (2^n+1)).filter (fun k => m ≤ k), prob O k v

theorem at_least (m : ℕ) (v : Cube n) : tailMass O v (m+1) = survival O m v := by
  let f := fun k : ℕ => if m < k then (1:ℝ) else 0
  have eq : tailMass O v (m+1) = mean O v f := by
    unfold tailMass mean f
    rw [sum_filter]
    simp [mul_ite]
  have df (k : ℕ) : delta f k = if k=m then 1 else 0 := by
    unfold delta f
    split_ifs <;> first | omega | norm_num
  rw [eq,first_sum,show f 0 = 0 by simp [f]]
  simp_rw [df,mul_ite,mul_one,mul_zero]
  rw [zero_add,sum_ite_eq']
  split
  · rfl
  · next h => exact (fuel O m (le_of_not_gt (fun g => h (mem_range.mpr g))) v).symm

theorem binomial_tail {M : ℝ} (hM : 1 ≤ M) (bound : ∀ u, expSteps O u ≤ M)
    (m r : ℕ) (v : Cube n) :
    tailMass O v m * (m.choose (r+2):ℝ) ≤ M * remaining O 1 v * (M-1)^r := by
  refine le_trans ?_ (shifted O hM bound r v)
  unfold mean tailMass
  rw [sum_mul,sum_filter]
  refine sum_le_sum fun k _ => ?_
  split
  · next h =>
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.choose_le_choose (r+2) h)) (prob_nonneg O k v)
  · exact mul_nonneg (prob_nonneg O k v) (Nat.cast_nonneg _)

end
end WalkLaw

#print axioms WalkLaw.prob_zero
#print axioms WalkLaw.prob_step
#print axioms WalkLaw.prob_nonneg
#print axioms WalkLaw.prob_cutoff
#print axioms WalkLaw.total
#print axioms WalkLaw.first_moment
#print axioms WalkLaw.convex_bound
#print axioms WalkLaw.consecutive
#print axioms WalkLaw.binomial_bound
#print axioms WalkLaw.generating
#print axioms WalkLaw.uniform_binomial
#print axioms WalkLaw.uniform_generating
#print axioms WalkLaw.second_choice
#print axioms WalkLaw.shifted_second
#print axioms WalkLaw.shifted
#print axioms WalkLaw.variance
#print axioms WalkLaw.at_least
#print axioms WalkLaw.binomial_tail
```

## Restricting to faces, with and without exits

This addresses the face restriction task on the Random-Edge board. The code below imports the same RandomEdgeProof.lean from [#696 at 546db78](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/546db78e46fca4ca80dab7a91c63cfd7e0efbd16) as the previous section. Save it as FaceWalk.lean and check it separately.

For any injection of m coordinates into the n coordinates, fix all other bits to a background vector. The induced orientation is an AUSO in dimension m. Count how many face vertices have smaller ambient rank to obtain a rank strictly below 2^m. A partial assignment on the free coordinates extends to an ambient face by fixing the remaining coordinates. Its unique sink projects to the required unique sink. FaceWalk.face_by_set specializes this construction to a finite set of coordinates.

If no outgoing edge leaves the chosen face, the ambient and induced walks agree at every fuel value, and therefore have the same expected number of steps. Both bounds from TiltNumbers.both then apply with m in place of n.

Without closure, FaceWalk.internal counts only moves inside the face before the first exit, up to a fuel limit. An exit contributes zero and ends this count. The denominator still includes every ambient outgoing edge. At each vertex it is at least the number of internal outgoing edges. Induction gives FaceWalk.before_exit and the explicit dimension-m estimate FaceWalk.open_face_bound. This last estimate covers every fuel, including the full ambient horizon, and makes no assertion about time spent outside or after a return.

```lean
import RandomEdgeProof

/- Restriction to an arbitrary embedded face. The induced orientation needs no
closure assumption. Equality with the ambient walk requires no outgoing exits. -/
namespace FaceWalk
open Bio.RandomEdgeAUSO SuffixAUSO Finset
noncomputable section
variable {m n : ℕ} (e : Fin m ↪ Fin n) (b : Cube n)

def fill {α : Type} (base : Fin n → α) (x : Fin m → α) (j : Fin n) : α :=
  if h : ∃ i, e i = j then x h.choose else base j

theorem read {α : Type} (base : Fin n → α) (x : Fin m → α) (i : Fin m) :
    fill e base x (e i) = x i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [fill,dif_pos h,e.injective h.choose_spec]

theorem away {α : Type} (base : Fin n → α) (x : Fin m → α) (j : Fin n)
    (h : ¬ ∃ i, e i = j) : fill e base x j = base j := by
  rw [fill,dif_neg h]

theorem inj (x y : Cube m) (h : fill e b x = fill e b y) : x = y := by
  funext i
  rw [← read e b x i,← read e b y i,h]

theorem flip (x : Cube m) (i : Fin m) :
    fill e b (flipAt x i) = flipAt (fill e b x) (e i) := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := h
    by_cases hk : k = i
    · subst k; rw [read,flipAt_self,flipAt_self,read]
    rw [read,flipAt_ne_coord _ hk,flipAt_ne_coord _ (show e k ≠ e i from fun h => hk (e.injective h)),read]
  have he : j ≠ e i := fun h' => h ⟨i,h'.symm⟩
  rw [away _ _ _ _ h,flipAt_ne_coord _ he,away _ _ _ _ h]

def orient (O : AUSO n) (x : Cube m) (i : Fin m) := O.orient (fill e b x) (e i)

theorem induced (O : AUSO n) (p : Fin m → Option Bool) :
    ∃! x, IsSinkIn (orient e b O) p x := by
  let q := fill e (fun j => some (b j)) p
  have qe (i : Fin m) : q (e i) = p i := read e _ _ _
  obtain ⟨v,hv,uniq⟩ := O.face_unique_sink q
  let x : Cube m := fun i => v (e i)
  have eq : fill e b x = v := by
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      exact read e b x i
    rw [away _ _ _ _ h]
    exact (hv.1 j _ (away _ _ _ _ h)).symm
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i a ha
    exact hv.1 (e i) a ((qe i).trans ha)
  · intro i hi
    unfold orient
    rw [eq]
    exact hv.2 (e i) ((qe i).trans hi)
  · intro y hy
    apply inj e b
    rw [eq]
    apply uniq
    constructor
    · intro j a ha
      by_cases h : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := h
        rw [read]
        exact hy.1 i a ((qe i).symm.trans ha)
      rw [away _ _ _ _ h]
      exact Option.some.inj ((show q j = some (b j) from away _ _ _ _ h).symm.trans ha)
    · intro j hj
      by_cases h : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := h
        exact hy.2 i ((qe i).symm.trans hj)
      have h' : some (b j) = none := (show q j = some (b j) from away _ _ _ _ h).symm.trans hj
      contradiction

def prior (O : AUSO n) (x : Cube m) :=
  univ.filter (fun y : Cube m => O.rank (fill e b y) < O.rank (fill e b x))

def restrict (O : AUSO n) : AUSO m where
  orient := orient e b O
  consistent := by
    intro v i
    unfold orient
    rw [flip,O.consistent]
  rank := fun x => (prior e b O x).card
  rank_lt := by
    intro x
    rw [← card_cube m]
    apply card_lt_card
    refine ⟨subset_univ _,?_⟩
    intro h
    have u := (mem_filter.mp (h (mem_univ x))).2
    exact (lt_irrefl _) u
  rank_mono := by
    intro v i hi
    have lt : O.rank (fill e b v) < O.rank (fill e b (flipAt v i)) := by
      rw [flip]
      exact O.rank_mono _ _ hi
    apply card_lt_card
    constructor
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 lt⟩
    · intro h
      have u := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ v,lt⟩))).2
      exact (lt_irrefl _) u
  face_unique_sink := induced e b O

theorem face_restrict (O : AUSO n) :
    ∃ P : AUSO m, ∀ x i, P.orient x i = O.orient (fill e b x) (e i) :=
  ⟨restrict e b O,fun _ _ => rfl⟩

def Closed (O : AUSO n) : Prop :=
  ∀ x j, O.orient (fill e b x) j = true → ∃ i, e i = j

theorem outgoing (O : AUSO n) (h : Closed e b O) (x : Cube m) :
    outIdx O (fill e b x) = (outIdx (restrict e b O) x).image e := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,rfl⟩ := h x j ((mem_outIdx_iff O _ _).mp hj)
    exact mem_image.mpr ⟨i,(mem_outIdx_iff _ _ _).mpr ((mem_outIdx_iff O _ _).mp hj),rfl⟩
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_outIdx_iff O _ _).mpr ((mem_outIdx_iff (restrict e b O) x i).mp hi)

theorem fuel_eq (O : AUSO n) (h : Closed e b O) (k : ℕ) (x : Cube m) :
    expAux O k (fill e b x) = expAux (restrict e b O) k x := by
  induction k generalizing x with
  | zero => simp [expAux]
  | succ k ih =>
    rw [expAux,expAux,outgoing e b O h,card_image_of_injective _ e.injective,
      sum_image (fun _ _ _ _ he => e.injective he)]
    simp_rw [← flip,ih]

theorem steps_eq (O : AUSO n) (h : Closed e b O) (x : Cube m) :
    expSteps O (fill e b x) = expSteps (restrict e b O) x := by
  have a := fuel_eq e b O h (2^n+2^m) x
  rw [expAux_eq_expSteps O ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))),
    expAux_eq_expSteps (restrict e b O) ((Nat.sub_le _ _).trans
      ((Nat.sub_le _ _).trans (Nat.le_add_left _ _)))] at a
  exact a

theorem dimension_bound (O : AUSO n) (h : Closed e b O) (x : Cube m) :
    expSteps O (fill e b x) ≤ min ((1729/1000:ℝ)^m)
      (Real.log 2 * Real.exp 2 / 5 * ((m:ℝ)+199/200) * (5/4:ℝ)^m) := by
  rw [steps_eq e b O h]
  exact TiltNumbers.both _ _

def axes (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))

theorem coordinates (S : Finset (Fin n)) (j : Fin n) :
    (∃ i, axes S i = j) ↔ j ∈ S := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.equivFin.symm i).property
  · intro hj
    exact ⟨S.equivFin ⟨j,hj⟩, by simp [axes]⟩

theorem face_by_set (O : AUSO n) (S : Finset (Fin n)) :
    ∃ P : AUSO S.card,
      (∀ x i, P.orient x i = O.orient (fill (axes S) b x) (axes S i)) ∧
      (∀ x j, j ∉ S → fill (axes S) b x j = b j) ∧
      ((∀ x j, j ∉ S → O.orient (fill (axes S) b x) j = false) →
        ∀ x, expSteps O (fill (axes S) b x) = expSteps P x) := by
  refine ⟨restrict (axes S) b O,fun _ _ => rfl,?_,?_⟩
  · intro x j hj
    exact away _ _ _ _ (fun h => hj ((coordinates S j).mp h))
  · intro h
    apply steps_eq
    intro x j hj
    apply (coordinates S j).mpr
    by_contra he
    rw [h x j he] at hj
    contradiction

/-- Count internal moves before the first exit, or before the local sink if
it is visited first. The denominator counts all ambient choices. -/
def internal (O : AUSO n) : ℕ → Cube m → ℝ
  | 0, _ => 0
  | k+1, x =>
    (∑ i ∈ outIdx (restrict e b O) x, (1 + internal O k (flipAt x i))) /
      ((outIdx O (fill e b x)).card:ℝ)

theorem subdegree (O : AUSO n) (x : Cube m) :
    (outIdx (restrict e b O) x).card ≤ (outIdx O (fill e b x)).card := by
  have h : (outIdx (restrict e b O) x).image e ⊆ outIdx O (fill e b x) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_outIdx_iff O _ _).mpr ((mem_outIdx_iff (restrict e b O) x i).mp hi)
  have hz := card_le_card h
  rwa [card_image_of_injective _ e.injective] at hz

theorem before_exit (O : AUSO n) (k : ℕ) (x : Cube m) :
    internal e b O k x ≤ expSteps (restrict e b O) x := by
  induction k generalizing x with
  | zero => rw [internal]; exact expSteps_nonneg _ _
  | succ k ih =>
    let P := restrict e b O
    rw [internal]
    by_cases hd : (outIdx P x).card = 0
    · rw [show outIdx (restrict e b O) x = ∅ from card_eq_zero.mp hd,sum_empty,zero_div]
      exact expSteps_nonneg _ _
    have hp : (0:ℝ) < (outIdx P x).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hle : ((outIdx P x).card:ℝ) ≤ (outIdx O (fill e b x)).card :=
      Nat.cast_le.mpr (subdegree e b O x)
    have hnon : 0 ≤ ∑ i ∈ outIdx P x, (1 + expSteps P (flipAt x i)) :=
      sum_nonneg fun i _ => add_nonneg zero_le_one (expSteps_nonneg _ _)
    have a := sum_le_sum (s := outIdx P x) fun i _ =>
      add_le_add (le_refl (1:ℝ)) (ih (flipAt x i))
    refine le_trans (div_le_div_of_nonneg_right a (by positivity)) ?_
    refine le_trans (div_le_div_of_nonneg_left hnon hp hle) ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_div,div_self hp.ne']
    exact (expSteps_bellman P hd).ge

theorem open_face_bound (O : AUSO n) (k : ℕ) (x : Cube m) :
    internal e b O k x ≤ min ((1729/1000:ℝ)^m)
      (Real.log 2 * Real.exp 2 / 5 * ((m:ℝ)+199/200) * (5/4:ℝ)^m) :=
  (before_exit e b O k x).trans (TiltNumbers.both _ _)

end
end FaceWalk
#print axioms FaceWalk.face_restrict
#print axioms FaceWalk.fuel_eq
#print axioms FaceWalk.steps_eq
#print axioms FaceWalk.dimension_bound
#print axioms FaceWalk.face_by_set
#print axioms FaceWalk.before_exit
#print axioms FaceWalk.open_face_bound
```

## Standalone board lemmas

These are the three outstanding lemmas from @ChaloupeMusic's board plan for #12. Save the block as DeskWalk.lean. Only Mathlib and the statement from [#12 at 60baa70](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/12/commits/60baa7061e77abb1676c47226794c9710334fd8f) are needed. Each audit at the end uses only propext, Classical.choice and Quot.sound.

* DeskWalk.expAux_stable compares two arbitrary fuel values by induction on the first. Each permitted move strictly increases the rank, so both budgets stay sufficient.
* DeskWalk.expSteps_bellman uses one extra unit of fuel and unfolds just one step. These first two statements also follow from @DataCraftsmanAU's stronger rank bound in #441 and #447, used in #696.
* DeskWalk.face_orientation restricts to arbitrary free axes S. Outside S use the bits specified by p, defaulting to false if unspecified. A fresh rank counts earlier face vertices even if ambient ranks have ties. The resulting orientation agrees with the ambient orientation on every free axis. DeskWalk.face_restrict is the immediate existence statement requested by the board. This is a standalone adaptation of the preceding FaceWalk construction.

```lean
import Mathlib
import Statements.«random-edge-auso-semismooth-fitness-landscape»

namespace DeskWalk
open Bio.RandomEdgeAUSO Finset
noncomputable section
variable {n : ℕ} (O : AUSO n)

lemma expAux_stable : ∀ k v, 2^n - O.rank v ≤ k → expAux O k v = expSteps O v := by
  have stable (k : ℕ) : ∀ l v, 2^n - O.rank v ≤ k → 2^n - O.rank v ≤ l →
      expAux O k v = expAux O l v := by
    induction k with
    | zero =>
      intro l v hk
      have := O.rank_lt v
      omega
    | succ k ih =>
      intro l v hk hl
      have := O.rank_lt v
      cases l with
      | zero => omega
      | succ l =>
        simp only [expAux]
        split
        · rfl
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have h := O.rank_mono v i (Finset.mem_filter.mp hi).2
        exact ih l _ (by omega) (by omega)
  intro k v hk
  exact stable k (2^n) v hk (Nat.sub_le _ _)

lemma expSteps_bellman : ∀ v, (outIdx O v).card ≠ 0 →
    expSteps O v = 1 + (∑ i ∈ outIdx O v, expSteps O (flipAt v i)) / (outIdx O v).card := by
  intro v hv
  have h := expAux_stable O (2^n+1) v ((Nat.sub_le _ _).trans (Nat.le_succ _))
  rw [expAux,if_neg hv] at h
  exact h.symm

section
lemma flipAt_self {n : ℕ} (v : Cube n) (i : Fin n) :
    flipAt v i i = !(v i) := by
  simp [flipAt]

lemma flipAt_ne_coord {n : ℕ} (v : Cube n) {i j : Fin n} (h : j ≠ i) :
    flipAt v i j = v j := by
  simp [flipAt, h]

lemma card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

variable {m n : ℕ} (e : Fin m ↪ Fin n) (b : Cube n)

def fill {α : Type} (base : Fin n → α) (x : Fin m → α) (j : Fin n) : α :=
  if h : ∃ i, e i = j then x h.choose else base j

theorem read {α : Type} (base : Fin n → α) (x : Fin m → α) (i : Fin m) :
    fill e base x (e i) = x i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [fill,dif_pos h,e.injective h.choose_spec]

theorem away {α : Type} (base : Fin n → α) (x : Fin m → α) (j : Fin n)
    (h : ¬ ∃ i, e i = j) : fill e base x j = base j := by
  rw [fill,dif_neg h]

theorem inj (x y : Cube m) (h : fill e b x = fill e b y) : x = y := by
  funext i
  rw [← read e b x i,← read e b y i,h]

theorem flip (x : Cube m) (i : Fin m) :
    fill e b (flipAt x i) = flipAt (fill e b x) (e i) := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := h
    by_cases hk : k = i
    · subst k; rw [read,flipAt_self,flipAt_self,read]
    rw [read,flipAt_ne_coord _ hk,flipAt_ne_coord _ (show e k ≠ e i from fun h => hk (e.injective h)),read]
  have he : j ≠ e i := fun h' => h ⟨i,h'.symm⟩
  rw [away _ _ _ _ h,flipAt_ne_coord _ he,away _ _ _ _ h]

def orient (O : AUSO n) (x : Cube m) (i : Fin m) := O.orient (fill e b x) (e i)

theorem induced (O : AUSO n) (p : Fin m → Option Bool) :
    ∃! x, IsSinkIn (orient e b O) p x := by
  let q := fill e (fun j => some (b j)) p
  have qe (i : Fin m) : q (e i) = p i := read e _ _ _
  obtain ⟨v,hv,uniq⟩ := O.face_unique_sink q
  let x : Cube m := fun i => v (e i)
  have eq : fill e b x = v := by
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      exact read e b x i
    rw [away _ _ _ _ h]
    exact (hv.1 j _ (away _ _ _ _ h)).symm
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i a ha
    exact hv.1 (e i) a ((qe i).trans ha)
  · intro i hi
    unfold orient
    rw [eq]
    exact hv.2 (e i) ((qe i).trans hi)
  · intro y hy
    apply inj e b
    rw [eq]
    apply uniq
    constructor
    · intro j a ha
      by_cases h : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := h
        rw [read]
        exact hy.1 i a ((qe i).symm.trans ha)
      rw [away _ _ _ _ h]
      exact Option.some.inj ((show q j = some (b j) from away _ _ _ _ h).symm.trans ha)
    · intro j hj
      by_cases h : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := h
        exact hy.2 i ((qe i).symm.trans hj)
      have h' : some (b j) = none := (show q j = some (b j) from away _ _ _ _ h).symm.trans hj
      contradiction

def prior (O : AUSO n) (x : Cube m) :=
  univ.filter (fun y : Cube m => O.rank (fill e b y) < O.rank (fill e b x))

def restrict (O : AUSO n) : AUSO m where
  orient := orient e b O
  consistent := by
    intro v i
    unfold orient
    rw [flip,O.consistent]
  rank := fun x => (prior e b O x).card
  rank_lt := by
    intro x
    rw [← card_cube m]
    apply card_lt_card
    refine ⟨subset_univ _,?_⟩
    intro h
    have u := (mem_filter.mp (h (mem_univ x))).2
    exact (lt_irrefl _) u
  rank_mono := by
    intro v i hi
    have lt : O.rank (fill e b v) < O.rank (fill e b (flipAt v i)) := by
      rw [flip]
      exact O.rank_mono _ _ hi
    apply card_lt_card
    constructor
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 lt⟩
    · intro h
      have u := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ v,lt⟩))).2
      exact (lt_irrefl _) u
  face_unique_sink := induced e b O

def axes (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))

end

lemma face_orientation (p : Fin n → Option Bool) (S : Finset (Fin n)) :
    ∃ P : AUSO S.card, ∀ x i, P.orient x i =
      O.orient (fill (axes S) (fun j => (p j).getD false) x) (axes S i) :=
  ⟨restrict (axes S) (fun j => (p j).getD false) O, fun _ _ => rfl⟩

include O in
lemma face_restrict : ∀ (_p : Fin n → Option Bool) (S : Finset (Fin n)), ∃ _O' : AUSO S.card, True := by
  intro p S
  obtain ⟨P,_⟩ := face_orientation O p S
  exact ⟨P,trivial⟩

end
end DeskWalk

#print axioms DeskWalk.expAux_stable
#print axioms DeskWalk.expSteps_bellman
#print axioms DeskWalk.face_orientation
#print axioms DeskWalk.face_restrict
```

## Ordered blocks of coordinates

Here is a structural consequence of #696 for a restricted family of orientations. Save [#696 at 8471458](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/84714583ac2386a1e44bb27e586b811a654e4436) as RandomEdgeSigned.lean and the preceding standalone lemmas as DeskWalk.lean. Build both modules with the statement from #12. The following file is BlockWalk.lean.

Partition the coordinates into ordered blocks S. For each block let T be the union of all later blocks. Assume that changing only the bits in T never changes the outgoing flags on S. Dependencies within one block and dependencies on earlier blocks are allowed. This is a condition on edge directions alone.

Write L(m) for the minimum of 2^m - 1 and the two upper estimates of #696. Then BlockWalk.complete gives

    E <= sum over blocks S of (1 + |T|) L(|S|).

To see the main estimate, freeze the bits outside S at the beginning of the current stage. Evaluate the expected remaining time f of the induced S walk at the projected vertex. While S has d positive choices, the sum of the drops of f over all outgoing edges is d. Moves on T leave f unchanged. There are at most d + |T| <= (1 + |T|) d choices in total. Thus (1 + |T|) f pays for each move in conditional expectation until S stops. A strict-rank induction proves the inequality without a stopping-time assumption. Once S stops it stays stopped, so the induction continues on the remaining face.

If every block has size at most k, BlockWalk.width_bound gives E <= n(n+1)L(k)/2. For singleton blocks the sharper statement is E <= n(n+1)/2. In particular the width estimate implies subexponential growth for families admitting k=o(n), using L(k) <= 1.696^k. The proof gives no such decomposition for unrestricted AUSOs. For a single block the sum recovers L(n).

All six audits below used only the three standard axioms.

```lean
import RandomEdgeSigned
import DeskWalk

/- Random-Edge with ordered coordinate blocks. An edge direction in an earlier
block may depend on earlier coordinates and its own block but not later ones.
This hypothesis concerns the orientation, not its particular choice of rank. -/
namespace BlockWalk
open Bio.RandomEdgeAUSO Finset SuffixAUSO
open DeskWalk (axes fill restrict)
noncomputable section
variable {n : ℕ} (O : AUSO n)

theorem coordinates (S : Finset (Fin n)) (j : Fin n) :
    (∃ i, axes S i = j) ↔ j ∈ S := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.equivFin.symm i).property
  · intro hj
    exact ⟨S.equivFin ⟨j,hj⟩, by simp [axes]⟩

def Outside (T : Finset (Fin n)) (v u : Cube n) := ∀ j, j ∉ T → v j = u j

def Independent (S T : Finset (Fin n)) :=
  ∀ u w : Cube n, Outside T u w → ∀ i ∈ S, O.orient u i = O.orient w i

def project (S : Finset (Fin n)) (u : Cube n) : Cube S.card := fun i => u (axes S i)

theorem project_flip (S : Finset (Fin n)) (u : Cube n) (i : Fin S.card) :
    project S (flipAt u (axes S i)) = flipAt (project S u) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [project,flipAt_self]
  change flipAt u _ _ = _
  rw [flipAt_ne_coord _ (fun eq => h ((axes S).injective eq)),flipAt_ne_coord _ h]
  rfl

theorem project_other (S : Finset (Fin n)) (u : Cube n) (j : Fin n) (hj : j ∉ S) :
    project S (flipAt u j) = project S u := by
  funext i
  exact flipAt_ne_coord _ (fun h => hj ((coordinates S j).mp ⟨i,h⟩))

theorem projected (S T : Finset (Fin n)) (ha : Independent O S T)
    (v u : Cube n) (hu : Outside (S ∪ T) v u) :
    outIdx O u ∩ S =
      (outIdx (restrict (axes S) v O) (project S u)).image (axes S) := by
  let x := project S u
  let P := restrict (axes S) v O
  have he : Outside T (fill (axes S) v x) u := by
    intro j hj
    by_cases h : j ∈ S
    · obtain ⟨i,rfl⟩ := (coordinates S j).mpr h
      exact DeskWalk.read (axes S) _ _ i
    rw [DeskWalk.away _ _ _ _ (mt (coordinates S j).mp h)]
    exact hu j (by simp [h,hj])
  have hi (i : Fin S.card) : i ∈ outIdx P x ↔ axes S i ∈ outIdx O u := by
    rw [mem_outIdx_iff,mem_outIdx_iff]
    change O.orient (fill (axes S) v x) (axes S i) = true ↔ _
    rw [ha _ _ he _ ((coordinates S _).mp ⟨i,rfl⟩)]
  ext j
  constructor
  · intro hj
    obtain ⟨i,rfl⟩ := (coordinates S j).mpr (mem_inter.mp hj).2
    exact mem_image.mpr ⟨i,(hi i).mpr (mem_inter.mp hj).1,rfl⟩
  · intro hj
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    exact mem_inter.mpr ⟨(hi i).mp hi',(coordinates S _).mp ⟨i,rfl⟩⟩

theorem drift (u : Cube n) (hd : (outIdx O u).card ≠ 0) :
    (∑ j ∈ outIdx O u, (expSteps O u - expSteps O (flipAt u j))) =
      ((outIdx O u).card:ℝ) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,expSteps_bellman O hd]
  have h : (0:ℝ) < (outIdx O u).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  field_simp
  ring

theorem projected_drift (S T : Finset (Fin n)) (ha : Independent O S T)
    (v u : Cube n) (hu : Outside (S ∪ T) v u)
    (hd : (outIdx O u ∩ S).card ≠ 0) :
    let f := fun w => expSteps (restrict (axes S) v O) (project S w)
    (∑ j ∈ outIdx O u, (f u - f (flipAt u j))) = ((outIdx O u ∩ S).card:ℝ) := by
  intro f
  have eq := projected O S T ha v u hu
  have trunc : (∑ j ∈ outIdx O u ∩ S, (f u - f (flipAt u j))) =
      ∑ j ∈ outIdx O u, (f u - f (flipAt u j)) := by
    apply sum_subset inter_subset_left
    intro j hj h
    have h' : j ∉ S := fun g => h (mem_inter.mpr ⟨hj,g⟩)
    unfold f
    rw [project_other _ _ _ h',sub_self]
  rw [← trunc]
  rw [eq,card_image_of_injective _ (axes S).injective,
    sum_image (fun _ _ _ _ he => (axes S).injective he)]
  rw [eq,card_image_of_injective _ (axes S).injective] at hd
  unfold f
  simp_rw [project_flip]
  exact drift _ _ hd

theorem degree_bound (S T D : Finset (Fin n)) (h : D ⊆ S ∪ T)
    (hd : (D ∩ S).card ≠ 0) :
    (D.card:ℝ) ≤ ((T.card:ℝ)+1) * (D ∩ S).card := by
  have sub : D ⊆ (D ∩ S) ∪ T := by
    intro i hi
    exact mem_union.mpr ((mem_union.mp (h hi)).imp_left fun hs => mem_inter.mpr ⟨hi,hs⟩)
  have small := (Finset.card_le_card sub).trans (card_union_le _ _)
  have step := Nat.mul_le_mul_left T.card (show 1 ≤ (D ∩ S).card from Nat.pos_of_ne_zero hd)
  have r : D.card ≤ (T.card+1)*(D ∩ S).card := by rw [add_mul,one_mul]; omega
  exact_mod_cast r

def limit (m : ℕ) : ℝ := min (↑(2 ^ m - 1 : ℕ))
    (min ((1696/1000:ℝ)^m) (Real.log 2 * Real.exp 2 / 5 * ((m:ℝ)+199/200) * (5/4:ℝ)^m))

theorem bound {m : ℕ} (P : AUSO m) (x : Cube m) : expSteps P x ≤ limit m :=
  le_min (expSteps_le_pow_sub_one P x) (TiltNumbers.both P x)

/-- Start in a face with active axes S ∪ T and no exits. The directions in S
ignore T. Once S stops, only a T-walk remains. -/
theorem split_bound (S T : Finset (Fin n)) (ha : Independent O S T)
    (v : Cube n) (closed : ∀ u, Outside (S ∪ T) v u → outIdx O u ⊆ S ∪ T)
    (B : ℝ) (tail : ∀ u, Outside (S ∪ T) v u → (outIdx O u ∩ S).card = 0 →
      expSteps O u ≤ B) :
    expSteps O v ≤ ((T.card:ℝ)+1) * limit S.card + B := by
  let f := fun w => expSteps (restrict (axes S) v O) (project S w)
  let a : ℝ := T.card + 1
  have ha0 : 0 ≤ a := by unfold a; positivity
  have h : ∀ k : ℕ, ∀ u, 2^n - O.rank u = k → Outside (S ∪ T) v u →
      expSteps O u ≤ a * f u + B := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hk hu
      by_cases hd : (outIdx O u ∩ S).card = 0
      · have hf : 0 ≤ f u := expSteps_nonneg _ _
        exact (tail u hu hd).trans (le_add_of_nonneg_left (mul_nonneg ha0 hf))
      have hD : (outIdx O u).card ≠ 0 := by
        intro h
        rw [card_eq_zero.mp h,empty_inter,card_empty] at hd
        exact hd rfl
      have step (j : Fin n) (hj : j ∈ outIdx O u) :
          expSteps O (flipAt u j) ≤ a * f (flipAt u j) + B := by
        have mono := O.rank_mono u j ((mem_outIdx_iff O u j).mp hj)
        have top := O.rank_lt (flipAt u j)
        apply ih (2^n-O.rank (flipAt u j)) (by omega) _ rfl
        intro i hi
        have hij : i ≠ j := by rintro rfl; exact hi (closed u hu hj)
        rw [flipAt_ne_coord _ hij]
        exact hu i hi
      by_contra! bad
      have strict : (∑ j ∈ outIdx O u, a * (f u - f (flipAt u j))) <
          ∑ j ∈ outIdx O u, (expSteps O u - expSteps O (flipAt u j)) := by
        apply sum_lt_sum_of_nonempty (card_pos.mp (Nat.pos_of_ne_zero hD))
        intro j hj
        linarith only [bad,step j hj]
      have balance : (∑ j ∈ outIdx O u, (f u - f (flipAt u j))) =
          ((outIdx O u ∩ S).card:ℝ) := projected_drift O S T ha v u hu hd
      rw [← mul_sum,balance,drift O u hD] at strict
      exact (not_lt_of_ge (degree_bound S T _ (closed u hu) hd)) strict
  exact (h _ v rfl (fun _ _ => rfl)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (bound (restrict (axes S) v O) (project S v)) ha0) le_rfl)

def cover : List (Finset (Fin n)) → Finset (Fin n)
  | [] => ∅
  | S :: L => S ∪ cover L

def Ordered : List (Finset (Fin n)) → Prop
  | [] => True
  | S :: L => Disjoint S (cover L) ∧ Independent O S (cover L) ∧ Ordered L

def cost : List (Finset (Fin n)) → ℝ
  | [] => 0
  | S :: L => (((cover L).card:ℝ)+1) * limit S.card + cost L

theorem chain (L : List (Finset (Fin n))) (v : Cube n) (order : Ordered O L)
    (closed : ∀ u, Outside (cover L) v u → outIdx O u ⊆ cover L) :
    expSteps O v ≤ cost L := by
  induction L generalizing v with
  | nil =>
    have hv := closed v (fun _ _ => rfl)
    have hd : (outIdx O v).card = 0 :=
      card_eq_zero.mpr (Subset.antisymm hv (empty_subset _))
    rw [expSteps_eq_zero_of_card_zero O hd,cost]
  | cons S L ih =>
    rw [Ordered] at order
    obtain ⟨_,ha,ho⟩ := order
    rw [cover] at closed
    rw [cost]
    apply split_bound O S (cover L) ha v closed
    intro u hu hd
    apply ih u ho
    intro w hw j hj
    have h : Outside (S ∪ cover L) v w := by
      intro i hi
      exact (hu i hi).trans (hw i (fun he => hi (mem_union.mpr (Or.inr he))))
    rcases mem_union.mp (closed w h hj) with hs|ht
    · have e : O.orient u j = true := (ha u w hw j hs).trans ((mem_outIdx_iff O w j).mp hj)
      have he : j ∈ outIdx O u ∩ S := mem_inter.mpr ⟨(mem_outIdx_iff O u j).mpr e,hs⟩
      rw [card_eq_zero.mp hd] at he
      exact (notMem_empty _ he).elim
    · exact ht

theorem complete (L : List (Finset (Fin n))) (v : Cube n)
    (order : Ordered O L) (all : cover L = univ) :
    expSteps O v ≤ cost L :=
  chain O L v order (fun u _ => by rw [all]; exact subset_univ _)


theorem limit_nonneg (m : ℕ) : 0 ≤ limit m := by
  unfold limit
  have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact le_min (by positivity) (le_min (by positivity) (by positivity))

theorem limit_mono : Monotone limit := by
  intro m k h
  have hm : (m:ℝ) ≤ k := by exact_mod_cast h
  have he : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply min_le_min
  · exact Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) 1)
  apply min_le_min
  · exact pow_le_pow_right₀ (by norm_num) h
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (by positivity))
      (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)

def triangle (r : ℕ) : ℝ := (r:ℝ) * (r+1) / 2

theorem triangle_step (s t : ℕ) :
    ((t:ℝ)+1)*s + triangle t ≤ triangle (s+t) := by
  unfold triangle
  push_cast
  rcases s with _|s
  · norm_num
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem width_cost (L : List (Finset (Fin n))) (order : Ordered O L)
    (k : ℕ) (width : ∀ S ∈ L, S.card ≤ k) :
    cost L ≤ triangle (cover L).card * limit k := by
  induction L with
  | nil => simp [cost,cover,triangle]
  | cons S L ih =>
    rw [Ordered] at order
    obtain ⟨dis,_,ho⟩ := order
    have sub : ∀ U ∈ L, U.card ≤ k := fun U hU => width U (List.mem_cons_of_mem _ hU)
    have h : limit S.card ≤ S.card * limit k := by
      by_cases hs : S.card = 0
      · rw [hs, Nat.cast_zero,zero_mul]
        exact (min_le_left _ _).trans (by norm_num)
      have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast Nat.pos_of_ne_zero hs
      exact (limit_mono (width S (by simp))).trans (le_mul_of_one_le_left (limit_nonneg k) h1)
    rw [cost,cover,card_union_of_disjoint dis]
    refine (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) (ih ho sub)).trans ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (triangle_step _ _) (limit_nonneg _)

theorem width_bound (L : List (Finset (Fin n))) (v : Cube n)
    (order : Ordered O L) (all : cover L = univ)
    (k : ℕ) (width : ∀ S ∈ L, S.card ≤ k) :
    expSteps O v ≤ triangle n * limit k := by
  have b := width_cost O L order k width
  rw [all,card_univ,Fintype.card_fin] at b
  exact (complete O L v order all).trans b

theorem singleton_bound (L : List (Finset (Fin n))) (v : Cube n)
    (order : Ordered O L) (all : cover L = univ)
    (single : ∀ S ∈ L, S.card ≤ 1) :
    expSteps O v ≤ (n:ℝ)*(n+1)/2 := by
  have h1 : limit 1 ≤ 1 := by unfold limit; exact (min_le_left _ _).trans (by norm_num)
  exact (width_bound O L v order all 1 single).trans
    (mul_le_of_le_one_right (by unfold triangle; positivity) h1)

end
end BlockWalk
#print axioms BlockWalk.projected_drift
#print axioms BlockWalk.split_bound
#print axioms BlockWalk.chain
#print axioms BlockWalk.complete
#print axioms BlockWalk.width_bound
#print axioms BlockWalk.singleton_bound
```

## Comparing an arbitrary walk with a structured reference

Save the following as WalkCompare.lean and import the preceding BlockWalk module. All six audits passed locally. Here O and P are any two AUSOs on the same cube, with possibly different sinks.

Let p and q be their uniform outgoing transition vectors at v, using the zero vector at a sink. Write d(v) for the sum of positive parts of p(i)-q(i). At two nonsinks this is the total variation distance. At a nonsink of O that is a sink of P it is one. Let M bound the expected remaining time under P for every start. Suppose A is nonnegative and A(v) >= d(v) + A(w) along each edge v to w of O. Then

    E_O(v) <= E_P(v) + (M+1) A(v).

Indeed, if P has a move, replacing its transition probabilities by those of O raises the average of the P hitting times by at most M d(v). At a P sink a move under O costs at most M+1 including the step. Rank induction proves WalkCompare.compare. The proof only needs an upper bound on the discrepancy along paths.

For an explicit A, sum d(w) over vertices w of O rank at least the rank of v. Every move discards at least the current term. This argument also works with a unit charge at every vertex where the outgoing sets differ. In particular, if P has ordered singleton blocks and at most r such vertices remain in the rank suffix, WalkCompare.perturb_singletons gives

    E_O(v) + 1 <= (n(n+1)/2 + 1)(r+1).

WalkCompare.perturb_ordered gives the version for arbitrary block width and any valid A. The result needs a suitable reference for the estimate to improve on an unrestricted bound.

```lean
import BlockWalk

/- Compare the uniform transition rule to a reference orientation. The cost
can be bounded along forward paths, including when the two sinks differ. -/
namespace WalkCompare
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section
variable {n : ℕ} (O P : AUSO n)

def prob (v : Cube n) (i : Fin n) : ℝ :=
  if i ∈ outIdx O v then 1 / ((outIdx O v).card:ℝ) else 0

theorem prob_nonneg (v : Cube n) (i : Fin n) : 0 ≤ prob O v i := by
  unfold prob
  split <;> positivity

theorem average (v : Cube n) (g : Fin n → ℝ) :
    ∑ i, prob O v i * g i = (∑ i ∈ outIdx O v, g i) / ((outIdx O v).card:ℝ) := by
  unfold prob
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,show univ.filter (fun i => i ∈ outIdx O v) = outIdx O v by ext; simp,
    ← mul_sum]
  ring

theorem total (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    ∑ i, prob O v i = 1 := by
  have h := average O v (fun _ => 1)
  simpa [sum_const,nsmul_eq_mul,hd] using h

theorem recurse (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    expSteps O v = 1 + ∑ i, prob O v i * expSteps O (flipAt v i) := by
  rw [average]
  exact expSteps_bellman O hd

def discrepancy (v : Cube n) := ∑ i, max (prob O v i - prob P v i) 0

theorem nonneg (v : Cube n) : 0 ≤ discrepancy O P v :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem small (v : Cube n) (hd : (outIdx O v).card ≠ 0) : discrepancy O P v ≤ 1 := by
  refine le_trans ?_ (total O v hd).le
  apply sum_le_sum
  intro i _
  exact max_le (sub_le_self _ (prob_nonneg _ _ _)) (prob_nonneg _ _ _)

theorem zero (v : Cube n) (h : outIdx O v = outIdx P v) : discrepancy O P v = 0 := by
  simp [discrepancy,prob,h]

theorem local_compare (v : Cube n) (hd : (outIdx O v).card ≠ 0)
    (M : ℝ) (hP : ∀ w, expSteps P w ≤ M) :
    1 + ∑ i, prob O v i * expSteps P (flipAt v i) ≤
      expSteps P v + (M+1) * discrepancy O P v := by
  by_cases he : (outIdx P v).card = 0
  · have d : discrepancy O P v = 1 := by
      unfold discrepancy
      have hh (i : Fin n) : prob P v i = 0 := by simp [prob,he]
      simp_rw [hh,sub_zero,max_eq_left (prob_nonneg O v _)]
      exact total O v hd
    have g : ∑ i, prob O v i * expSteps P (flipAt v i) ≤ ∑ i, prob O v i * M :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP _) (prob_nonneg O v i)
    rw [← sum_mul,total O v hd] at g
    rw [d,expSteps_eq_zero_of_card_zero P he]
    linarith only [g]
  rw [recurse P v he]
  have aux : (∑ i, prob O v i * expSteps P (flipAt v i)) -
      (∑ i, prob P v i * expSteps P (flipAt v i)) ≤ M * discrepancy O P v := by
    unfold discrepancy
    rw [← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sub_mul,mul_comm M]
    exact mul_le_mul (le_max_left _ _) (hP _) (expSteps_nonneg _ _) (le_max_right _ _)
  linarith only [aux,nonneg O P v]


/-- A is a bound on total discrepancies along every remaining path.
It suffices to exhibit the displayed local inequalities. -/
def Budget (A : Cube n → ℝ) : Prop :=
  (∀ v, 0 ≤ A v) ∧ ∀ v, ∀ i ∈ outIdx O v, discrepancy O P v + A (flipAt v i) ≤ A v

theorem compare (M : ℝ) (hM : 0 ≤ M) (hP : ∀ w, expSteps P w ≤ M)
    (A : Cube n → ℝ) (hA : Budget O P A) (v : Cube n) :
    expSteps O v ≤ expSteps P v + (M+1) * A v := by
  suffices h : ∀ k : ℕ, ∀ u, 2^n - O.rank u = k →
      expSteps O u ≤ expSteps P u + (M+1) * A u from h _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu
    by_cases hd : (outIdx O u).card = 0
    · rw [expSteps_eq_zero_of_card_zero O hd]
      exact add_nonneg (expSteps_nonneg _ _) (mul_nonneg (by linarith only [hM]) (hA.1 _))
    let B := (M+1) * (A u - discrepancy O P u)
    have a (i : Fin n) : prob O u i * expSteps O (flipAt u i) ≤
        prob O u i * (expSteps P (flipAt u i) + B) := by
      by_cases hi : i ∈ outIdx O u
      · have inc := O.rank_mono u i ((mem_outIdx_iff O _ _).mp hi)
        have top := O.rank_lt (flipAt u i)
        have f := ih (2^n-O.rank (flipAt u i)) (by omega) _ rfl
        apply mul_le_mul_of_nonneg_left _ (prob_nonneg _ _ _)
        refine f.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by linarith only [hM])))
        linarith only [hA.2 u i hi]
      simp [prob,hi]
    have z := sum_le_sum (s := univ) fun i _ => a i
    simp_rw [mul_add] at z
    rw [sum_add_distrib,← sum_mul,total O u hd,one_mul] at z
    rw [recurse O u hd]
    unfold B at z
    linarith only [z,local_compare O P u hd M hP]

def future (v : Cube n) := univ.filter (fun w => O.rank v ≤ O.rank w)

theorem sum_budget (g : Cube n → ℝ) (hg : ∀ v, discrepancy O P v ≤ g v) :
    Budget O P (fun v => ∑ w ∈ future O v, g w) := by
  have h0 (v : Cube n) := (nonneg O P v).trans (hg v)
  constructor
  · exact fun _ => sum_nonneg fun i _ => h0 i
  intro v i hi
  have inc := O.rank_mono v i ((mem_outIdx_iff O _ _).mp hi)
  have sub : future O (flipAt v i) ⊆ (future O v).erase v := by
    intro w hw
    have e := (mem_filter.mp hw).2
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,(inc.le.trans e)⟩⟩
    intro h
    subst w
    exact (not_lt_of_ge e) inc
  have hv : v ∈ future O v := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  refine (add_le_add (hg v) (sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => h0 w))).trans_eq ?_
  rw [add_comm,sum_erase_add _ _ hv]

theorem total_bound (M : ℝ) (hM : 0 ≤ M) (hP : ∀ w, expSteps P w ≤ M) (v : Cube n) :
    expSteps O v ≤ expSteps P v + (M+1) * ∑ w ∈ future O v, discrepancy O P w :=
  compare O P M hM hP _ (sum_budget O P _ (fun _ => le_rfl)) v

theorem small_all (v : Cube n) : discrepancy O P v ≤ 1 := by
  by_cases h : (outIdx O v).card = 0
  · have e : prob O v = fun _ => 0 := by funext i; simp [prob,h]
    have z : discrepancy O P v = 0 := by
      apply sum_eq_zero
      intro i _
      rw [e]
      exact max_eq_right (sub_nonpos.mpr (prob_nonneg P v i))
    rw [z]
    exact zero_le_one
  exact small O P v h

def changed (v : Cube n) := (future O v).filter (fun w => outIdx O w ≠ outIdx P w)

theorem changed_bound (M : ℝ) (hM : 0 ≤ M) (hP : ∀ w, expSteps P w ≤ M) (v : Cube n) :
    expSteps O v ≤ expSteps P v + (M+1) * (changed O P v).card := by
  have est := total_bound O P M hM hP v
  refine est.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have count : ((changed O P v).card:ℝ) =
      ∑ w ∈ future O v, (if outIdx O w ≠ outIdx P w then (1:ℝ) else 0) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [count]
  apply sum_le_sum
  intro w _
  split
  · exact small_all O P w
  · rename_i h
    exact (zero O P w (not_ne_iff.mp h)).le

theorem perturb_ordered (L : List (Finset (Fin n))) (order : BlockWalk.Ordered P L)
    (all : BlockWalk.cover L = univ) (k : ℕ) (width : ∀ S ∈ L, S.card ≤ k)
    (A : Cube n → ℝ) (ha : Budget O P A) (v : Cube n) :
    expSteps O v + 1 ≤ (BlockWalk.triangle n * BlockWalk.limit k + 1) * (A v + 1) := by
  have hu := fun w => BlockWalk.width_bound P L w order all k width
  have h0 := (expSteps_nonneg P v).trans (hu v)
  linarith only [compare O P _ h0 hu A ha v,hu v]

theorem perturb_singletons (L : List (Finset (Fin n))) (order : BlockWalk.Ordered P L)
    (all : BlockWalk.cover L = univ) (single : ∀ S ∈ L, S.card ≤ 1) (v : Cube n) :
    expSteps O v + 1 ≤ ((n:ℝ)*(n+1)/2 + 1) * ((changed O P v).card + 1) := by
  have hu := fun w => BlockWalk.singleton_bound P L w order all single
  have h0 := (expSteps_nonneg P v).trans (hu v)
  linarith only [changed_bound O P _ h0 hu v,hu v]

end
end WalkCompare
#print axioms WalkCompare.local_compare
#print axioms WalkCompare.compare
#print axioms WalkCompare.total_bound
#print axioms WalkCompare.changed_bound
#print axioms WalkCompare.perturb_ordered
#print axioms WalkCompare.perturb_singletons
```

## A test that uses the reference walk

This continues WalkCompare. Save the Lean block as ReferenceWalk.lean. Keep the reference orientation P and the discrepancy d as above. Evaluate the finite recursion

    R(v) = d(v) + average over P-successors w of R(w),

taking an empty average as zero. In particular a discrepancy at the P sink counts. The expected total discrepancy under P, starting at v, equals R(v). The computation involves O only through its local direction flags.

If R(v) <= a < 1 for all vertices and E_P <= M everywhere, then

    E_O(v) <= E_P(v) + (M+1) R(v)/(1-a)
    E_O(v) + 1 <= (M+1)/(1-a).

To see this, replacing the P average of R by the O average adds at most a d(v). Thus R/(1-a) pays for d at every step under O in conditional expectation. WalkCompare.in_expectation gives the first bound via WalkCompare.by_reference. WalkCompare.test gives the second. A change at the P sink that makes it a nonsink forces R >= 1 there, so this test correctly fails in that case. The previous comparison theorem still applies.

For a small independent check I used the orientation that clears one set bit at a time as P. Exact rational enumeration of all 728 AUSOs in dimension three found 30 other orientations satisfying the strict test. Among these the largest maximum of R was 8/9. The example checker follows the Lean block and runs with Python 3.10 or later with assertions enabled.

```lean
import WalkCompare

/- A perturbation test using only averages along a reference walk. -/
namespace WalkCompare
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section
variable {n : ℕ} (O P : AUSO n)

def avg (v : Cube n) (f : Cube n → ℝ) :=
  ∑ i, prob O v i * f (flipAt v i)

theorem avg_compare (v : Cube n) (f : Cube n → ℝ) (a : ℝ)
    (hf : ∀ w, 0 ≤ f w) (ha : ∀ w, f w ≤ a) :
    avg O v f ≤ avg P v f + a * discrepancy O P v := by
  have z : avg O v f - avg P v f ≤ a * discrepancy O P v := by
    unfold avg discrepancy
    rw [← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sub_mul,mul_comm a]
    exact mul_le_mul (le_max_left _ _) (ha _) (hf _) (le_max_right _ _)
  linarith only [z]

theorem super_bound (f : Cube n → ℝ) (hf : ∀ w, 0 ≤ f w)
    (pay : ∀ w, (outIdx O w).card ≠ 0 → 1 + avg O w f ≤ f w) (v : Cube n) :
    expSteps O v ≤ f v := by
  suffices h : ∀ k : ℕ, ∀ u, 2^n - O.rank u = k → expSteps O u ≤ f u from h _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu
    by_cases hd : (outIdx O u).card = 0
    · rw [expSteps_eq_zero_of_card_zero O hd]
      exact hf _
    rw [recurse O u hd]
    refine le_trans (add_le_add le_rfl ?_) (pay u hd)
    unfold avg
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ outIdx O u
    · have inc := O.rank_mono u i ((mem_outIdx_iff O _ _).mp hi)
      have top := O.rank_lt (flipAt u i)
      exact mul_le_mul_of_nonneg_left (ih (2^n-O.rank (flipAt u i)) (by omega) _ rfl)
        (prob_nonneg _ _ _)
    simp [prob,hi]

/-- An average, rather than a bound for each possible next move, suffices. -/
theorem in_expectation (M : ℝ) (hM : 0 ≤ M) (hP : ∀ w, expSteps P w ≤ M)
    (A : Cube n → ℝ) (hA : ∀ w, 0 ≤ A w)
    (step : ∀ w, (outIdx O w).card ≠ 0 → discrepancy O P w + avg O w A ≤ A w)
    (v : Cube n) : expSteps O v ≤ expSteps P v + (M+1) * A v := by
  have c : 0 ≤ M+1 := by linarith
  apply super_bound O (fun u => expSteps P u + (M+1)*A u)
    (fun u => add_nonneg (expSteps_nonneg _ _) (mul_nonneg c (hA u))) _ v
  intro w hd
  have eq : avg O w (fun u => expSteps P u + (M+1)*A u) =
      avg O w (expSteps P) + (M+1)*avg O w A := by
    unfold avg
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have z : 1 + avg O w (expSteps P) ≤ expSteps P w + (M+1)*discrepancy O P w :=
    local_compare O P w hd M hP
  rw [eq]
  linarith only [z,mul_le_mul_of_nonneg_left (step w hd) c]

/-- If reference averages give a uniformly subunit expected discrepancy,
then a rescaling gives a bound under the perturbed walk. -/
theorem by_reference (M : ℝ) (hM : 0 ≤ M) (hP : ∀ w, expSteps P w ≤ M)
    (R : Cube n → ℝ) (hR : ∀ w, 0 ≤ R w)
    (step : ∀ w, discrepancy O P w + avg P w R ≤ R w)
    (a : ℝ) (ha : a < 1) (hu : ∀ w, R w ≤ a)
    (v : Cube n) : expSteps O v ≤ expSteps P v + (M+1)*(R v / (1-a)) := by
  have pos : 0 < 1-a := sub_pos.mpr ha
  apply in_expectation O P M hM hP (fun u => R u / (1-a))
    (fun u => div_nonneg (hR _) pos.le) _ v
  intro w _
  have eq : avg O w (fun u => R u / (1-a)) = avg O w R / (1-a) := by
    unfold avg
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [eq,← le_sub_iff_add_le,← sub_div,le_div_iff₀ pos]
  linarith only [step w,avg_compare O P w R a hR hu]

/-- Charge the local discrepancy on arrival, including the terminal vertex.
Here the transition probabilities always come from P. -/
def toll : ℕ → Cube n → ℝ
  | 0, _ => 0
  | k+1, v => discrepancy O P v + avg P v (toll k)

def reference (v : Cube n) := toll O P (2^n) v

theorem toll_nonneg (k : ℕ) (v : Cube n) : 0 ≤ toll O P k v := by
  induction k generalizing v with
  | zero => simp [toll]
  | succ k ih =>
    rw [toll]
    exact add_nonneg (nonneg _ _ _) (sum_nonneg fun i _ =>
      mul_nonneg (prob_nonneg _ _ i) (ih _))

theorem stable (k : ℕ) : ∀ v, 2^n - P.rank v ≤ k →
    toll O P (k+1) v = toll O P k v := by
  induction k with
  | zero =>
    intro v _
    have := P.rank_lt v
    omega
  | succ k ih =>
    intro v h
    rw [toll]
    conv_rhs => rw [toll]
    congr 1
    unfold avg
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ outIdx P v
    · have inc := P.rank_mono v i ((mem_outIdx_iff P _ _).mp hi)
      rw [ih _ (by omega)]
    simp [prob,hi]

theorem reference_eq (v : Cube n) :
    discrepancy O P v + avg P v (reference O P) = reference O P v := by
  have z := stable O P (2^n) v (Nat.sub_le _ _)
  rw [toll] at z
  exact z

theorem test (M : ℝ) (hM : 0 ≤ M) (hP : ∀ w, expSteps P w ≤ M)
    (a : ℝ) (ha : a < 1) (hu : ∀ w, reference O P w ≤ a)
    (v : Cube n) : expSteps O v + 1 ≤ (M+1) / (1-a) := by
  have b := by_reference O P M hM hP (reference O P) (toll_nonneg O P _)
    (fun w => (reference_eq O P w).le) a ha hu v
  have pos : 0 < 1-a := sub_pos.mpr ha
  have u := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hu v) pos.le)
    (show 0 ≤ M+1 by positivity)
  have ident : M + (M+1)*(a/(1-a)) + 1 = (M+1)/(1-a) := by field_simp; ring
  linarith only [u,b,hP v,ident]

end
end WalkCompare
#print axioms WalkCompare.avg_compare
#print axioms WalkCompare.super_bound
#print axioms WalkCompare.in_expectation
#print axioms WalkCompare.by_reference
#print axioms WalkCompare.reference_eq
#print axioms WalkCompare.test
```

~~~python
"""Exhaustive independent checks of the finite cube examples. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__: raise RuntimeError('assertions required')

def face_list(n):
    # Each coordinate is either free, fixed at zero, or fixed at one.
    for face in product((None, 0, 1), repeat=n):
        yield {v for v in range(1 << n)
               if all(b is None or b == ((v >> j) & 1)
                      for j, b in enumerate(face))}

def orientations(n):
    V = range(1 << n)
    faces = list(face_list(n))
    edges = [(v, v ^ (1 << i)) for v in V for i in range(n)
             if v < (v ^ (1 << i))]
    for mask in range(1 << len(edges)):
        out = [set() for _ in V]
        for j, (u, v) in enumerate(edges):
            if (mask >> j) & 1:
                u, v = v, u
            out[u].add(v)
        if not all(sum(not (out[u] & face) for u in face) == 1
                   for face in faces):
            continue
        # Remove a sink of the remaining graph. A cycle prevents completion.
        todo = set(V)
        reverse = []
        while todo:
            u = next((w for w in sorted(todo) if not (out[w] & todo)), None)
            if u is None:
                break
            todo.remove(u)
            reverse.append(u)
        if not todo:
            yield mask, out, reverse


def expectation(out, reverse, charges):
    values = {}
    for u in reverse:
        values[u] = charges[u]
        if out[u]:
            values[u] += sum(values[w] for w in out[u]) / len(out[u])
    return values

def verify(n):
    V = range(1 << n)
    reference = [{u ^ (1 << i) for i in range(n) if u & (1 << i)} for u in V]
    order = sorted(V, key=int.bit_count)
    P = expectation(reference, order, [Q(bool(r)) for r in reference])
    assert all(P[u] == u.bit_count() for u in V)
    total = hits = base = 0
    worst = Q(0)
    for mask, out, rev in orientations(n):
        E = expectation(out, rev, [Q(bool(r)) for r in out])
        total += 1
        assert max(E.values()) <= Q(1696,1000)**n
        delta = [Q(1)-Q(len(out[u] & reference[u]),max(len(out[u]),len(reference[u])))
                 if out[u] else Q(0) for u in V]
        assert all(0 <= d <= 1 for d in delta)
        actual = expectation(out, rev, delta)
        ref = expectation(reference, order, delta)
        a = max(ref.values())
        for v in V:
            budget = sum(delta[w] for w in V if rev.index(w) <= rev.index(v))
            assert actual[v] <= budget
            assert E[v] <= P[v] + (n+1)*actual[v]
            assert E[v] <= P[v] + (n+1)*budget
        if a < 1:
            if a: hits += 1
            else: base += 1
            worst = max(a,worst)
            for v in V:
                assert E[v] <= P[v] + (n+1)*ref[v]/(1-a)
                assert E[v]+1 <= (n+1)/(1-a)
    assert base == 1
    print("n",n,"AUSOs",total,"nonidentical with a < 1",hits,"largest a < 1",worst)

for n in range(4):
    verify(n)
print("PASS")
~~~

## A computer-assisted uniform estimate

**For independent review.** I obtain E <= 1.657^n for all starts in all dimensions. This section is an exact arithmetic and finite search argument. The Lean proof in [#696 at 8471458](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/84714583ac2386a1e44bb27e586b811a654e4436) certifies 1.696^n as well as the stronger large-n estimate in that PR. The smaller uniform base here has a separate verification route. It leaves subexponential growth open.

This section adapts [Darby Bailey's distance potential, desk #13139](https://github.com/darbybailey/left-to-solve-biology/blob/682cf893a0168a0fc5d4552d99e1d9ed4b342e22/notes/random-edge-auso-semismooth-fitness-landscape/darbybailey-1.md), with attribution and the same [CC BY-SA 4.0 license](https://creativecommons.org/licenses/by-sa/4.0/). I retain Bailey's spline, distance coefficients, charges, entropy method and tangent points. My changes include an independent exact maximization on each cell, a second implementation of the prefix traversal with a tighter stopping threshold, a deduction for all starts from the incoming face, and independent bounds for the logarithms. The source note credits prior work, including the definitions in #12 and the arguments of @DataCraftsmanAU, @tgg6956g2z-bot and @UplinkDimitri.

### Verification in dimensions two through six

Use F and K in section 2 of the linked note, with integer coefficients divided by 1000. Let q be the mass at a vertex with d outgoing edges. Let y be the mass already at its d recipients. With potential Phi equal to the sum of F on individual masses plus the sum of K(distance) times products over unordered pairs, the charge for this move is at most

    q - F(q) + d(F((y+q)/d) - F(y/d))
      - 1.365 q y + U[d] q (1-q-y)/(1000 d).

Indeed F' is concave, so increments for a fixed addition are concave and the recipient average bounds their sum. Recipients are pairwise at distance two, where K vanishes. All remaining neighbors of the sender have zero mass. For a nonrecipient at distance w >= 2, let h of the differing axes belong to the d outgoing axes. Its distances to recipients are w-1 in h cases and w+1 in d-h cases. The first program maximizes the resulting change over these two integers. This gives U[d].

The three families of break lines in the triangle q,y >= 0, q+y <= 1 lie on the grid of twentieths in q, y and q+y. On each of 400 triangles the charge is a quadratic. The program interpolates from the three vertices and three edge midpoints. It tests all vertices, maxima on the three edges and any negative-definite interior stationary point. A singular interior maximum extends to the boundary along a null direction. Rational arithmetic gives the same six ceilings in millionths as Bailey, and a point strictly above each ceiling minus one.

Sweep vertices in topological order. If W is reward earned, p the current distribution and R the sum of unprocessed charges in millionths, then the remaining certificate for the total reward is

    W + Phi(p) - F(1) + R / 1000000.

Both endpoint distributions have all mass on a single vertex. Counting faces by their unique sinks gives binomial(n,d) vertices of outdegree d, so R is initially known. A start not reached yet has certificate R / 1000000. The mask front starts empty, adds the unprocessed neighbors after each step and drops the processed vertex. After the source only these frontier vertices can come next. The second program keeps a start only while its certificate exceeds the target rounded down to millionths. It branches until every retained start is certified and no new start is needed. An attempted sink move aborts the check. Dimensions zero and one are immediate.

For completeness, the degree histogram follows by summing (1+z)^(n-d) over vertices and obtaining (2+z)^n. This holds in every face and also implies a unique source in every face. Acyclicity makes every vertex reachable from its face source and able to reach its face sink. Thus the entire incoming face of the next vertex, apart from itself, must already have been processed. Its outgoing face cannot meet the prefix.

Translate the source to zero. Among all coordinate permutations and topological orders, take the lexicographically first sequence in increasing Hamming weight with increasing binary code to break ties. Each next vertex after the source has an earlier neighbor, so it introduces at most one new coordinate. Swapping unused axes shows this must be the smallest unused coordinate. The variable used is the bitwise union of vertices already seen, hence a string of low ones. The permitted vertices have binary code below 2(used+1). Also, a smaller vertex cannot follow a larger one without an intervening or immediately preceding neighbor blocking its move to the front. Otherwise swapping past nonneighbors preserves the orientation and gives a smaller sequence. The mask blocked records the smaller vertices and clears them when a neighbor is processed. This leaves at least one representative for every orientation. Every start is considered on that order.

The integer denominator D begins at 20 and is multiplied by d on each positive transfer. The program stores the score 1000000 D^2 (W + Phi(p) - F(1)). The support mask controls which entries are read. The code checks depth <= 20, D < 10^14, positive masses, total mass and remaining budget. With the old denominator below 10^14, the next denominator is below 6 times 10^14 and the next reward numerator at most 21 times that. Distance dot products are bounded by 1489 D. The absolute spline sum before scaling is bounded by 8335 D^2 since each positive-part square is at most the corresponding mass square. The scaled comparisons are below 10^36 in magnitude. A signed 128-bit integer suffices. All mask shifts are at most 63.

At dimension six I get **364,349,110** prefix calls and **2,368,808,455** start updates. Maximum depth was 19, and the largest denominator was 31,457,280,000,000.

### Remaining dimensions

Use the entropy certificate (2) of Bailey's section 4. It applies to a nonterminal start of outdegree s. For clarity, with beta = t ln(1+1/t) and c = ln(1+t) + beta(1-ln t), take the same positive tangent points X_d. An upper fee for degree d is

    R_d = 2 ln(1+X_d) - X_d/(1+X_d)
        + max(0, ln(1+1/X_d) + 1/(1+X_d) - (c-theta)d)/(beta d).

The bound is beta/theta times the sum of the fees over nonsinks, minus beta/theta times ln(1+beta s). Unvisited vertices can be omitted since their scalar terms vanish. In particular the incoming face has dimension n-s. All of its vertices except the start precede the start. There are binomial(n-s,j) of face outdegree j, and their full degrees range from j through j+s. For each s I therefore remove the following amount from the sum of **upper** fees before applying the logarithmic deduction.

    sum over j = 1,...,n-s of binomial(n-s,j) min(R_j,...,R_(j+s)).

This is valid by discarding the upper charges assigned to these specific vertices. It requires no lower bound on the true scalar cost. The first program checks every s. Rational bounds for log use powers of two followed by the atanh series on [0,1/3], with a geometric majorant for the tail. The resulting upper bounds rounded up are 33.866498, 49.012903, 69.595695 and 97.413722 in dimensions seven through ten. The worst s at seven is four.

For n >= 11 set t = 1, theta = ln(8/5), X_d = 4(2/5)^d. The slope excess is at most ln(13/20)+5/13 < 0. The intercept is at most X_d by differentiation. Even dropping the start logarithm gives 4 ln(2) (7/5)^n / ln(8/5), below the target at 11 and hence thereafter. The code checks the two logarithmic comparisons.

### Replay

Save the blocks below as charges.py and prefixes.c. Run Python 3.10 or later with assertions enabled. Use a recent Clang or GCC with signed 128-bit support for the C program. Every check in that program is unconditional. The full dimension-six traversal can take several minutes.

    python3 -I charges.py
    clang -O3 -std=c11 prefixes.c -o prefixes
    ./prefixes

```python
"""Independent verification of Darby Bailey's rational charges and entropy tables.
Python 3.10+; use with assertions enabled. No third party modules."""
from fractions import Fraction as Q
from math import comb
if not __debug__: raise RuntimeError("assertions required")
rates = (0,1365,0,-620,-993,-1241,-1489)
C = (0,1024420,531281,265365,170755,137680,131557)
K = [(0,3618),(1,-516),(5,-571),(9,-467),(11,-2793),(12,-370)]
def f(x):
    return sum(a*max(0,x-Q(i,20))**2 for i,a in K)
def cost(d,q,y):
    return 1000*(1000*q-f(q)+d*(f((q+y)/d)-f(y/d))
        -1365*q*y+U[d]*q*(1-q-y)/d)
U=[0]
for d in range(1,7):
    # Weight w, of which h coordinates are among the d recipients' axes.
    U.append(max(h*(rates[w-1]-rates[w])+(d-h)*(rates[min(w+1,6)]-rates[w])
               for w in range(2,7) for h in range(max(0,w+d-6),min(d,w)+1)))
assert U[1:]==[1365,2730,2110,1492,1244,1488]

def extrema(fun):
    # a*s^2 + b*s*t + c*t^2 + e*s + g*t + z on s,t >= 0, s+t<=1
    z=fun(0,0); m=fun(1,0); n=fun(0,1)
    a=2*(m+z-2*fun(Q(1,2),0)); c=2*(n+z-2*fun(0,Q(1,2)))
    e=m-z-a; g=n-z-c
    b=4*fun(Q(1,2),Q(1,2))-2*(m+n)+a+c
    yield (0,0);yield (1,0);yield (0,1)
    def inner(a,b):
        if a<0 and 0<b<-2*a: yield -b/(2*a)
    for r in inner(a,e): yield r,0
    for r in inner(c,g): yield 0,r
    for r in inner(a-b+c,b-2*c+e-g): yield r,1-r
    det=4*a*c-b*b
    if det>0 and a<0:
        s=(b*g-2*c*e)/det;t=(b*e-2*a*g)/det
        if s>0 and t>0 and s+t<1: yield s,t
    # A singular stationary line, if present, reaches the boundary.
def cells(d):
    for i in range(21):
        for j in range(21-i):
            for k in (1,-1):
                if k==1 and i+j==20 or k==-1 and min(i,j)==0: continue
                def point(s,t): return (Q(i+k*s,20),Q(j+k*t,20))
                def fun(s,t): return cost(d,*point(s,t))
                yield max((fun(s,t),*point(s,t)) for s,t in extrema(fun))
for d in range(1,7):
    values=list(cells(d));assert len(values)==400
    value,q,y=max(values)
    assert C[d]-1<value<=C[d]
    print("degree",d,"max in millionths",value,"at",q,y,"excess budget",C[d]-value)

def logbounds(x):
    # Rational atanh series with explicit geometric remainder after 20 terms.
    def unit(v):
        a=(v-1)/(v+1)
        assert 0<=a<=Q(1,3)
        low=2*sum(a**i/i for i in range(1,40,2))
        return low,low+2*a**41/(41*(1-a*a))
    x=Q(x); assert x>0
    k=0
    while x>=2: x/=2;k+=1
    while x<1: x*=2;k-=1
    l,h=unit(x); L,H=unit(Q(2))
    return l+min(k*L,k*H),h+max(k*L,k*H)
def lo(x):return logbounds(x)[0]
def hi(x):return logbounds(x)[1]
def row(n,T,U,pts):
    t=Q(T,1000);theta=Q(U,1000)
    b=t*lo(1+1/t);B=t*hi(1+1/t)
    c=lo(1+t)+b*(1-hi(t))
    fees=[0]
    for d,num in enumerate(pts,1):
        x=Q(num,10**6)
        slope=hi(1+1/x)+1/(1+x)-d*(c-theta)
        fees.append(2*hi(1+x)-x/(1+x)+max(0,slope)/(b*d))
    assert len(fees)==n+1
    total=sum(comb(n,d)*fees[d] for d in range(1,n+1))
    # Stronger: omit every vertex of the incoming face except the start.
    def missing(s):
        a=n-s
        return sum(comb(a,j)*min(fees[j:j+s+1]) for j in range(1,a+1))
    def bound(s):
        return B*(total-lo(1+b*s)-missing(s))/theta
    worst=max((bound(s),s) for s in range(1,n+1))
    print("dimension",n,"worst",worst[1],"upper (millionths)",-(-10**6*worst[0]//1))
    assert worst[0]<Q(1657,1000)**n
    original=total
    if n==7:
        assert 6*min(fees[1:3])+lo(1+b)>hi(1+2*B)
        original-=lo(1+2*b)
    assert original*B/theta<Q(83,50)**n
    print("original upper (millionths)",-(-10**6*original*B/theta//1))
row(7,464,406,[1483959,462279,175382,69343,27647,11039,4409])
row(8,492,384,[1414075,431321,159322,61140,23633,9146,3540,1370])
row(9,520,362,[1351250,403767,145313,54176,20325,7633,2867,1077,404])
row(10,547,342,[1298570,380886,133901,48645,17770,6497,2376,869,318,116])
assert hi(Q(13,20))+Q(5,13)<0
assert 4*hi(2)<lo(Q(8,5))*(Q(1657,1000)*Q(5,7))**11
print("PASS")
```

```c
/* Independent prefix verifier for Darby Bailey, desk 13139, sections 2-3.
   Compile with clang -O3 -std=c11. No headers or external dependencies.
   All checks unconditional. Order vertices by weight then binary code. */
extern int printf(const char *, ...);
extern void exit(int);
extern int fflush(void *);
typedef unsigned long long Mask;
typedef long long I;
typedef __int128 Z;
#define VERIFY(cond) do {if(!(cond)){printf("FAILED line %d\n",__LINE__);exit(1);}}while(0)
#define B(i) (1ULL<<(i))
#define FORBIT(i,s) for(Mask i=(s); i; i&=i-1)
#define low(s) __builtin_ctzll(s)
static const int price[]={0,1024420,531281,265365,170755,137680,131557};
static const int coef[]={0,1365,0,-620,-993,-1241,-1489};
static const int knot[]={0,1,5,9,11,12};
static const int spline[]={3618,-516,-571,-467,-2793,-370};
static int dim,N,raw[64],rank[64],dist[64][64],axis[64][64];
static Mask nb[64],sub[64][64],allowed[64];
static I limit,calls[21],checks[21],largest;
static Z square(I x){return (Z)x*x;}
static Z F(I p,I den){
    Z a=0;
    for(int i=0;i<6;i++){
        I x=p-knot[i]*(den/20);
        if(x<=0) break;
        a+=spline[i]*square(x);
    }
    return a;
}
typedef struct {I p[64],den,reward; Mask support; Z score;} State;
static State pool[22][22];
/* On a positive move reconstruct all masses over a common denominator.
   Each unordered pair is charged exactly once, by rank of its second vertex. */
static void push(State *t,const State *s,int a,Mask out,int d){
    I q=(s->support&B(a))?s->p[a]:0;
    if(!q){*t=*s;return;}
    I D=s->den*d;
    VERIFY(D<100000000000000LL);
    if(D>largest)largest=D;
    t->den=D;t->reward=d*(s->reward+q);
    t->support=(s->support ^ B(a))|out;
    I mass=0;
    Z potential=-F(D,D);
    FORBIT(u,t->support){
        int i=low(u);
        I x=((s->support&B(i))?d*s->p[i]:0)+((out&B(i))?q:0);
        VERIFY(x>0 && x<=D);
        t->p[i]=x;mass+=x;
        I w=0;
        FORBIT(v,t->support & (B(i)-1)) w+=dist[i][low(v)]*t->p[low(v)];
        potential+=F(x,D)+(Z)x*w;
    }
    VERIFY(mass==D);

    t->score=1000000*(Z)D*t->reward+1000*potential;
}
static void walk(int h,Mask past,Mask front,Mask blocked,int used,I left,int count){
    VERIFY(h<=20);
    ++calls[h];
    if(h==15 && (calls[h]%50000000LL)==0){printf("depth15 %lld\n",calls[h]);fflush(0);}
    Mask possible=h ? (allowed[used] & front & ~blocked) : 1;
    FORBIT(z,possible){
        int a=low(z);
        Mask prev=nb[a]&past;
        if(h && !prev) continue;
        int inaxes=0;
        FORBIT(u,prev) inaxes|=axis[a][low(u)];
        if((sub[a][inaxes]&~past) || (sub[a][(N-1)^inaxes]&past)) continue;
        int d=dim-__builtin_popcount(inaxes);
        VERIFY(d>0 && left>=price[d]);
        I r=left-price[d];
        int live=0;
        Mask out=nb[a]^prev;
        for(int k=0;k<count+(left>limit);k++){
            State start={0};
            const State *src=&pool[h][k];
            if(k==count){
                start.p[a]=start.den=20;start.support=B(a);src=&start;
            }
            State *dst=&pool[h+1][live];
            push(dst,src,a,out,d);
            ++checks[h];
            live+=dst->score>(limit-r)*square(dst->den);
        }
        if(live || r>limit){
            int more=used|raw[a];
            VERIFY(!(more&(more+1)));
            walk(h+1,past|B(a),(front|out)&~B(a),(blocked|(B(a)-1))&~nb[a],more,r,live);
        }
    }
}
int main(void){
    for(dim=2;dim<=6;dim++){
        N=1<<dim;int cnt=0;
        I left=0; Z top=1000000,bot=1;
        for(int k=0;k<=dim;k++){
            if(k){top*=1657;bot*=1000;}
            for(int v=0;v<N;v++)if(__builtin_popcount(v)==k){
                left+=price[k];rank[v]=cnt;raw[cnt++]=v;
            }
        }
        limit=(I)(top/bot);
        for(int a=0;a<N;a++){
            nb[a]=allowed[a]=0;
            for(int b=0;b<N;b++){
                int flip=raw[a]^raw[b],w=__builtin_popcount(flip);
                dist[a][b]=coef[w];axis[a][b]=flip;
                if(w==1)nb[a]|=B(b);
                if(raw[b]<2*(a+1))allowed[a]|=B(b);
                sub[a][b]=0;
                for(int s=b;s;s=(s-1)&b)sub[a][b]|=B(rank[raw[a]^s]);
            }
        }

        for(int h=0;h<=20;h++)calls[h]=checks[h]=0;
        largest=0;
        walk(0,0,0,0,0,left,0);
        I total=0,tests=0;
        for(int h=0;h<=20;h++)if(calls[h]){
            printf("%d %d %lld %lld\n",dim,h,calls[h],checks[h]);
            total+=calls[h];tests+=checks[h];
        }
        printf("PASS n=%d limit=%lld calls=%lld tests=%lld maxD=%lld\n",dim,limit,total,tests,largest);fflush(0);
    }
    return 0;
}
```

## Inward and outward moves by distance from the sink

This section applies directly to the actual orientation, without requiring ordered blocks or a reference. Let k be the Hamming distance from the unique sink. Write a(v) and b(v) for the numbers of outgoing edges from v to distances k-1 and k+1. At a nonsink, a(v) >= 1 by applying the unique sink condition to the smallest face containing v and the global sink.

Choose numbers r(k) >= 1 so that b(v) <= r(k) a(v) for every vertex at distance k. For example, at each distance take the maximum of one and all the ratios b(v)/a(v) there. Then for an initial distance d,

    E <= sum_{j=1}^d (2(n-j)+1) product_{i=j}^n r(i)
      <= n^2 product_{i=1}^n r(i).

In particular E <= n^2 if at least half the outgoing edges at every nonsink decrease the distance. If only h layers have more outward than inward moves at any vertex and their ratios are bounded by B >= 1, the bound is n^2 B^h. This weights exceptional distances once each, regardless of how often a walk returns to them.

Let W(j) be the j-th summand, with W(n+1) = -1 by the same formula and the empty-product convention. For 1 <= j <= n the excess of W(j) over 1 + r(j)(1+W(j+1)) is

    r(j) (2 product_{i=j+1}^n r(i) - 1) - 1 >= 0.

Also 1+W(j+1) >= 0 in this range. Thus the sum of the potential drops over all a+b outgoing edges is at least a+b, since it equals a W(j) - b W(j+1). Rank induction now proves the bound. The unweighted sum of the first d coefficients is d(2n-d) <= n^2.

Save this as Distance.lean after building ReferenceWalk.lean. LayerWalk.near proves the existence of an inward move. LayerWalk.bound, LayerWalk.coarse and LayerWalk.majority give the estimates. The independent checker after the Lean block tests the potential and the actual hitting time on every AUSO through dimension three. Of 728 orientations at dimension three, 464 satisfy the majority condition with ties allowed.

```lean
import ReferenceWalk
namespace LayerWalk
open Bio.RandomEdgeAUSO Finset SuffixAUSO
noncomputable section
variable {n : ℕ} (O : AUSO n)

def diff (v : Cube n) := univ.filter (fun i => v i ≠ globalSink O i)
def dist (v : Cube n) := (diff O v).card
def inward (v : Cube n) := outIdx O v ∩ diff O v
def outward (v : Cube n) := outIdx O v \ diff O v

theorem near (v : Cube n) (hd : (outIdx O v).card ≠ 0) :
    (inward O v).Nonempty := by
  let s := globalSink O
  let p := fun i => if v i = s i then some (s i) else none
  have hs : IsSinkIn O.orient p s := by
    constructor
    · intro i b h
      unfold p at h
      split at h
      · exact Option.some.inj h
      contradiction
    · intro i _
      cases h : O.orient s i
      · rfl
      have e := (mem_outIdx_iff O s i).mpr h
      unfold s at e
      rw [outIdx_globalSink] at e
      contradiction
  by_contra hn
  have hv : IsSinkIn O.orient p v := by
    constructor
    · intro i b h
      unfold p at h
      split at h
      · rename_i he
        exact he.trans (Option.some.inj h)
      contradiction
    · intro i h
      cases e : O.orient v i
      · rfl
      have g : v i ≠ s i := by intro eq; simp [p,eq] at h
      exact (hn ⟨i,mem_inter.mpr ⟨(mem_outIdx_iff _ _ _).mpr e,
        mem_filter.mpr ⟨mem_univ _,g⟩⟩⟩).elim
  have eq := (O.face_unique_sink p).unique hv hs
  exact hd ((card_outIdx_eq_zero_iff O v).mpr eq)

theorem flip_in (v : Cube n) (i : Fin n) (hi : i ∈ diff O v) :
    dist O v = dist O (flipAt v i) + 1 := by
  have h : diff O (flipAt v i) = (diff O v).erase i := by
    ext j
    by_cases he : j = i
    · subst j
      have hj := (mem_filter.mp hi).2
      have e : (!v i) = globalSink O i := by
        revert hj
        cases v i <;> cases globalSink O i <;> decide
      simp [diff,flipAt_self,e]
    simp [diff,he,flipAt_ne_coord _ he]
  unfold dist
  rw [h,card_erase_add_one hi]

theorem flip_out (v : Cube n) (i : Fin n) (hi : i ∉ diff O v) :
    dist O (flipAt v i) = dist O v + 1 := by
  have h : v i = globalSink O i := by simpa [diff] using hi
  have g : i ∈ diff O (flipAt v i) := by simp [diff,flipAt_self,h]
  simpa [flipAt_involutive] using flip_in O (flipAt v i) i g

def weight (n : ℕ) (r : ℕ → ℝ) (k : ℕ) :=
  (2*((n:ℝ)-k)+1) * ∏ i ∈ Icc k n, r i

def value (n : ℕ) (r : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, weight n r (i+1)

theorem ratio_step (r : ℕ → ℝ) (hr : ∀ i, 1 ≤ r i) (k : ℕ) (hk : k ≤ n) :
    0 ≤ 1 + weight n r (k+1) ∧
    1 + r k * (1 + weight n r (k+1)) ≤ weight n r k := by
  let R := ∏ i ∈ Icc (k+1) n, r i
  have hp : 1 ≤ R := Finset.one_le_prod fun i _ => hr i
  have h : (∏ i ∈ Icc k n, r i) = r k * R := by
    rw [show Icc k n = insert k (Icc (k+1) n) by ext; simp; omega,prod_insert (by simp)]
  unfold weight
  rw [h]
  push_cast
  change 0 ≤ 1+(2*((n:ℝ)-((k:ℝ)+1))+1)*R ∧ _
  constructor
  · rcases hk.eq_or_lt with he|hl
    · subst k
      have e : R = 1 := by simp [R]
      rw [e]
      linarith
    have g : (k:ℝ)+1 ≤ n := by exact_mod_cast hl
    nlinarith only [g,hp,mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ R by linarith)]
  · have f := mul_le_mul_of_nonneg_left hp (show 0 ≤ r k by linarith [hr k])
    unfold R at hp f ⊢
    linarith only [f,hr k]

def Ratio (r : ℕ → ℝ) : Prop :=
  ∀ v, ((outward O v).card:ℝ) ≤ r (dist O v) * (inward O v).card

theorem small_dist (v : Cube n) : dist O v ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

theorem bound (r : ℕ → ℝ) (hr : ∀ i, 1 ≤ r i) (h : Ratio O r) (v : Cube n) :
    expSteps O v ≤ value n r (dist O v) := by
  let f := fun u => value n r (dist O u)
  apply WalkCompare.super_bound O f _ _ v
  · intro u
    apply sum_nonneg
    intro j hj
    have e : (j:ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hj).trans_le (small_dist O u)
    unfold weight
    push_cast
    exact mul_nonneg (by linarith) (prod_nonneg fun i _ => by linarith [hr i])
  intro u hd
  let k := dist O u
  have din (i : Fin n) (hi : i ∈ inward O u) :
      f u - f (flipAt u i) = weight n r k := by
    have eq := flip_in O u i (mem_inter.mp hi).2
    unfold f value k
    rw [eq,sum_range_succ]
    ring
  have dout (i : Fin n) (hi : i ∈ outward O u) :
      f u - f (flipAt u i) = -weight n r (k+1) := by
    have eq := flip_out O u i (mem_sdiff.mp hi).2
    unfold f value k
    rw [eq,sum_range_succ]
    ring
  have split : outward O u ∪ inward O u = outIdx O u := by
    unfold outward inward
    exact sdiff_union_inter _ _
  have dis : Disjoint (outward O u) (inward O u) := by
    exact disjoint_left.mpr fun i a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2
  have e := ratio_step r hr k (small_dist O u)
  have b := mul_le_mul_of_nonneg_right (h u) e.1
  have a := mul_le_mul_of_nonneg_right e.2 (Nat.cast_nonneg (inward O u).card)
  have price : ((outIdx O u).card:ℝ) ≤
      ∑ i ∈ outIdx O u, (f u - f (flipAt u i)) := by
    rw [← split,card_union_of_disjoint dis,sum_union dis,
      sum_congr rfl dout,sum_congr rfl din,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    unfold k at *
    linarith only [a,b]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at price
  have hp : (0:ℝ) < (outIdx O u).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  unfold WalkCompare.avg
  rw [WalkCompare.average,← le_sub_iff_add_le',div_le_iff₀ hp]
  linarith only [price]

theorem coarse (r : ℕ → ℝ) (hr : ∀ i, 1 ≤ r i) (h : Ratio O r) (v : Cube n) :
    expSteps O v ≤ (n:ℝ)^2 * ∏ i ∈ Icc 1 n, r i := by
  let C := ∏ i ∈ Icc 1 n, r i
  have hp : 1 ≤ C := Finset.one_le_prod fun i _ => hr i
  have est (j : ℕ) (hj : j ≤ n) : value n r j ≤ ((n:ℝ)^2 - ((n:ℝ)-j)^2)*C := by
    induction j with
    | zero => simp [value]
    | succ j ih =>
      have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      have e : (∏ i ∈ Icc (j+1) n, r i) ≤ C := by
        have sub : Icc (j+1) n ⊆ Icc 1 n := by intro i hi; simp at hi ⊢; omega
        exact Finset.prod_le_prod_of_subset_of_one_le sub (fun i _ => zero_le_one.trans (hr i)) (fun i _ _ => hr i)
      have a := ih (by omega)
      unfold value at a ⊢
      rw [sum_range_succ]
      unfold weight at a ⊢
      push_cast at a ⊢
      have b := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*((n:ℝ)-(j+1))+1 by linarith)
      linarith only [a,b]
  exact ((bound O r hr h v).trans (est _ (small_dist O v))).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (le_trans zero_le_one hp))

theorem majority (h : ∀ v, (outward O v).card ≤ (inward O v).card) (v : Cube n) :
    expSteps O v ≤ (n:ℝ)^2 := by
  have ratio : Ratio O (fun _ => 1) := by
    intro u
    rw [one_mul]
    exact_mod_cast h u
  simpa using coarse O (fun _ => 1) (fun _ => le_rfl) ratio v

theorem exceptional (H : Finset ℕ) (B : ℝ) (hB : 1 ≤ B)
    (bad : ∀ v, dist O v ∈ H → ((outward O v).card:ℝ) ≤ B*(inward O v).card)
    (good : ∀ v, dist O v ∉ H → (outward O v).card ≤ (inward O v).card)
    (v : Cube n) : expSteps O v ≤ (n:ℝ)^2 * B^H.card := by
  let r := fun i => if i ∈ H then B else (1:ℝ)
  have hr (i : ℕ) : 1 ≤ r i := by unfold r; split; exact hB; exact le_rfl
  have hh : Ratio O r := by
    intro u
    unfold r
    split
    · exact bad u (by assumption)
    · rename_i he
      rw [one_mul]
      exact_mod_cast good u he
  refine (coarse O r hr hh v).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold r
  rw [← prod_filter,prod_const]
  apply pow_le_pow_right₀ hB
  exact Finset.card_le_card (fun i hi => (mem_filter.mp hi).2)

end
end LayerWalk
#print axioms LayerWalk.near
#print axioms LayerWalk.ratio_step
#print axioms LayerWalk.bound
#print axioms LayerWalk.coarse
#print axioms LayerWalk.majority
#print axioms LayerWalk.exceptional
```

~~~python
"""Exhaustive independent checks of the finite cube examples. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__: raise RuntimeError('assertions required')

def face_list(n):
    # Each coordinate is either free, fixed at zero, or fixed at one.
    for face in product((None, 0, 1), repeat=n):
        yield {v for v in range(1 << n)
               if all(b is None or b == ((v >> j) & 1)
                      for j, b in enumerate(face))}

def orientations(n):
    V = range(1 << n)
    faces = list(face_list(n))
    edges = [(v, v ^ (1 << i)) for v in V for i in range(n)
             if v < (v ^ (1 << i))]
    for mask in range(1 << len(edges)):
        out = [set() for _ in V]
        for j, (u, v) in enumerate(edges):
            if (mask >> j) & 1:
                u, v = v, u
            out[u].add(v)
        if not all(sum(not (out[u] & face) for u in face) == 1
                   for face in faces):
            continue
        # Remove a sink of the remaining graph. A cycle prevents completion.
        todo = set(V)
        reverse = []
        while todo:
            u = next((w for w in sorted(todo) if not (out[w] & todo)), None)
            if u is None:
                break
            todo.remove(u)
            reverse.append(u)
        if not todo:
            yield mask, out, reverse


def expectation(out, reverse, charges):
    values = {}
    for u in reverse:
        values[u] = charges[u]
        if out[u]:
            values[u] += sum(values[w] for w in out[u]) / len(out[u])
    return values

def verify(n):
    total = majority = 0
    for mask,out,rev in orientations(n):
        sink, = [v for v,choices in enumerate(out) if not choices]
        E = expectation(out, rev, [Q(bool(r)) for r in out])
        r = [Q(1)]*(n+1)
        distance = [(v^sink).bit_count() for v in range(1<<n)]
        for v,edges in enumerate(out):
            d = distance[v]
            if d == 0: continue
            a = sum(distance[w] < d for w in edges)
            assert a >= 1
            r[d] = max(r[d],Q(len(edges)-a,a))
        R = Q(1)
        w = [Q(0)]*(n+2)
        w[n+1] = -1
        for j in range(n,0,-1):
            R *= r[j]
            w[j] = (2*(n-j)+1)*R
            assert w[j] >= 1 + r[j]*(1+w[j+1])
        U = [sum(w[:k+1]) for k in range(n+1)]
        for v,edges in enumerate(out):
            k = distance[v]
            assert E[v] <= U[k] <= k*(2*n-k)*R <= n*n*R
            assert sum(U[k]-U[distance[z]] for z in edges) >= len(edges)
        total += 1
        majority += (R == 1)
    print("n",n,"AUSOs",total,"inward majority or ties at all vertices",majority)
for n in range(4): verify(n)
print("PASS")
~~~

## A two-ended search and variable suffix weights

**Result for replication.** For an acyclic unique-sink orientation in dimension n, the expected number of Random-Edge moves from any vertex satisfies E <= (41/25)^n. This strengthens the earlier 1.643 estimate at 734f91e. The proof here uses exact arithmetic and finite searches. The [Lean submission](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/68b1673367b0455098e537aae6fe971e57555ae5) separately certifies the uniform base 421/250 and its asymptotic companion against the proposed statement in #12. Subexponentiality remains open.

I build on [Darby Bailey's note #13139](https://github.com/darbybailey/left-to-solve-biology/blob/682cf893a0168a0fc5d4552d99e1d9ed4b342e22/notes/random-edge-auso-semismooth-fitness-landscape/darbybailey-1.md) under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/), retaining that license and the credits in the earlier computer-assisted section. I use Bailey's spline, charges, forward pruning and entropy argument. New ingredients here are a reverse search with a uniform certificate on a probability simplex, variable weights in the suffix argument and an exact starting term.

### Matching the two searches

In dimensions zero through three, the Python program enumerates all edge orientations, checks every face and acyclicity, and solves the expectation recurrence exactly. There are 1, 2, 12 and 728 eligible orientations. The largest expectations are 0, 1, 2 and 15/4.

For n from four to six use the same charges C, potential Phi, single-site term F and distance coefficients K as in [the earlier estimate](#a-computer-assisted-uniform-estimate). The program below repeats the charge maximization. Let H be the unprocessed set, R(H) the sum of its charges in millionths, p a probability distribution there, and e_i the expectation starting at i. Seek a saving g in millionths valid for **every** p,

    sum_i p_i e_i <= (R(H) - g)/10^6 + Phi(p) - F(1).                 (A)

If this holds on a terminal segment, it holds on any preceding extension of that segment in topological order. Indeed a move of mass q drops the left side by q and drops the right side by at most q, by the one-step inequality.

| n | Saving g | Vertices reserved | Largest reverse segment tested |
|---|---:|---:|---:|
| 4 | 490000 | 8 | 8 |
| 5 | 750000 | 12 | 11 |
| 6 | 1420000 | 23 | 19 |

For any forward prefix with at least the reserved number of vertices left, order the remaining vertices backwards from the sink. Translation taking the sink to zero and any permutation of coordinates are allowed independently of the prefix. Choose the lexicographically first reverse sequence under the same ordering rule as for the forward search. This works because the remaining set is closed under outgoing edges. A nonsink has a neighbor earlier in reverse order. The same exchange of unused axes and swaps past nonneighbors apply within this set. Every earlier neighbor of the next vertex is an outgoing neighbor, and **all** outgoing neighbors are earlier. Thus its entire outgoing face except itself is present and none of the other vertices of its incoming face is present. These are necessary conditions, so allowing prefixes without a completion does no harm. The reverse recurrence uses precisely the earlier neighbors to compute the degree and expectation.

The reverse program grows each sequence until it certifies (A). Reaching the reservation limit without a certificate aborts the run. The forward program retains a start only while its previous upper bound in millionths exceeds floor(10^6 (41/25)^n) + g. The same rule with just R applies to starts still to come. The program checks that each attempted forward transfer leaves the reserved count available. By (A) every discarded start meets the target. This permits the two searches to use different coordinate orders.

### Certifying a whole simplex

Write a_i = R(H) - g - ceil(10^6 e_i). The program proves nonnegativity of

    L(p) = sum_i a_i p_i / 10^6 + Phi(p) - F(1).

A negative a_i fails this attempt. If all a_i >= 2810000 it succeeds immediately, since F(1)=2.0650725, F(x) >= F(1)x^2 on [0,1] by bounding each (x-t)_+ by (1-t)x, and the pair sum is at least -1.489/2.

For the other cases write

    Q(p) = 3618 sum_i p_i^2 + sum_{i<j} K(distance(i,j)) p_i p_j.

Then L - Q/1000 is concave, since the remaining nonlinear terms are negative multiples of squared positive parts. For a simplex with vertices v_i and barycentric weights b_i this gives

    L(sum_i b_i v_i) >= sum_i b_i L(v_i)
                        - sum_{i<j} b_i b_j Q(v_i - v_j)/1000.

It suffices that all vertex values are nonnegative and L(v_i)+L(v_j) >= Q(v_i-v_j)/1000 for all pairs. Expanding the linear part using sum b_i = 1 leaves at least sum_i b_i^2 L(v_i). Otherwise bisect one failing edge and require success on **both** resulting simplices. A negative midpoint, nonintegral midpoint or exhausted recursion budget fails the attempt and causes the reverse search to extend the segment.

The program uses coordinates scaled by UNIT = 2^15 and slack and pair differences scaled by 2 * 10^6 * UNIT^2. The array diff uses the quadratic midpoint identity

    4 Q((u+v)/2 - w) = 2 Q(u-w) + 2 Q(v-w) - Q(u-v).

The starting corners are unit vectors. Each new midpoint is evaluated directly. For h <= 24 the expectation denominator is at most 6^24 and the numerator at most 24 times that, so signed 128-bit arithmetic suffices including the millionth ceiling. The scaled slack and pair-update calculations fit signed 64-bit integers. In fact the charges sum to at most 24 times 1024420, the absolute spline coefficient sum is 8335, the pair coefficients are bounded by 1489, and each simplex point has nonnegative coordinates summing to UNIT. In the forward part the depth is at most 24 before a transfer. D < 8 times 10^14 is checked. A candidate denominator before that test is at most six times this bound. The reward numerator is at most 25 D and the distance dot products are bounded by 1489 D. The score comparison uses signed 128-bit integers, with each side below 10^38 in absolute value.

### Varying the suffix weights

For n >= 7 order the nonsinks topologically from 1 to m. All unreachable vertices can come first since no edge leads from a reachable vertex to an unreachable one. Let a be the nonsink start, s its outdegree and * the sink. A sink start is trivial. Write w_i for the flow on each edge out of i. Use Bailey's tangent, with the option of a distinct parameter at the start,

    beta_i = t_i ln(1 + 1/t_i),   c_i = ln(1+t_i) + beta_i (1 - ln t_i),
    x_i = w_i / beta_i.

Write beta, c for their common values away from a. Choose z_i > 0 satisfying z_i + x_i >= z_(i-1) for i > 1. Set U_1 = 1 and

    U_(i+1) = U_i z_i/(z_i+x_i),   p_i = U_i - U_(i+1),   p_* = U_(m+1).

These p form an auxiliary probability distribution. Put P_0 = 0 and P_i = (z_i + x_i)/U_i. For i > 1 we have P_(i-1) = z_(i-1)/U_i <= P_i. Use the suffix distribution starting at l, with masses p_j/U_l for j >= l and at the sink, weighted by (P_l - P_(l-1)) U_l. Its aggregate over suffixes has mass P_i p_i = x_i at nonsink i.

Write h(A,B) = (A+B) ln(A+B) - A ln A - B ln B with zero terms interpreted by continuity. By successively splitting the first item off each suffix, its entropy is the sum of h(p_i,U_(i+1))/U_l for i >= l. Thus the weighted sum of entropies is

    sum_i P_i h(p_i,U_(i+1)) = sum_i h(x_i,z_i).

On each suffix the entropy chain rule bounds entropy below by the sum of h over cube edges, by conditioning each bit on all other bits. On a directed edge i to j with positive masses A and B the tangent of h(1,exp u) at u = ln t_i gives

    h(A,B) >= A(c_i + beta_i ln(B/A)).

Every positive nonsink has only positive successors later in that suffix. Edges with zero tail contribute zero. Thus using f_i = ln p_i on positive vertices (arbitrary finite values elsewhere), the weighted sum is at least

    sum_i c_i d_i x_i + sum_edges w_i (f_j - f_i)
      = sum_i c_i d_i x_i + f_* - f_a.

Here f_* = -sum_i ln(1+x_i/z_i), and f_a = ln(X/(X+r)) with X = 1/(beta_a s) and r = z_a. Put B(x,z) = h(x,z) + ln(1+x/z). Since the start contributes one step, for theta > 0 we get

    (theta/beta)(E-1) <= h(X,r) + ln(X/r) - c_a/beta_a
        + sum_{i>a} [B(x_i,z_i) - (c-theta)d_i x_i].

### Allowing more weight at the start

Take r >= 1 and use z_i = 1 before the start. For i > a, choose a constant Z_i in (0,1] according to degree and use

    b_i = max(Z_i,1-x_i),    z_i = max(b_i,z_(i-1)-x_i).

This preserves monotonicity of P. The following inequality is why a start weight greater than one is useful. Write D(u) = (u+1) ln u - 2(u-1) and C(u) = D(max(1,u)). Since ln u - 1 + 1/u >= 0, D is increasing and C is nonnegative. Then

    B(x_i,z_i) + C(z_i) <= B(x_i,Z_i) + C(z_(i-1)).              (B)

Indeed B(x_i,b_i) <= B(x_i,Z_i) since the partial derivative in z is ln(1+x/z) - x/(z(z+x)) <= 0 for x+z <= 1. When z_i=b_i we are done. In the other case use

    B(x,z) = D(x+z) - D(z) + 2x - x ln x.

Now x_i+z_i = z_(i-1) >= x_i+b_i >= 1. The difference D(z_i)-D(b_i) covers C(z_i), since z_i >= b_i and b_i <= 1. This proves (B). Summing leaves just D(r) to pay at the start.

For fixed Z, the derivative of B(x,Z) in x is ln(1+Z/x) + 1/(Z+x), decreasing in x. The tangent at Y>0 and 0 <= x <= 1/(beta d) give the degree fee

    R_d = (1+Z) ln(1+Y/Z) - Y/(Z+Y)
        + max(0, ln(1+Z/Y) + 1/(Z+Y) - (c-theta)d)/(beta d).

The final bound is one plus beta/theta times

    sum_d binomial(n,d) R_d - R_s - missing(s)
      + h(X,r) + ln(X/r) + D(r) - c_a/beta_a.

Here missing(s) discards the other charges in the incoming face exactly as in the earlier estimate. For dimension seven take t=459/1000, theta=41/100 and the table of Z and Y in the script. Take r=11/5 for s>=3, otherwise 1. Only for s=3 take t_a=7/10 instead of t. The first term h(X,r)+ln(X/r) is increasing in X. The script therefore uses the upper endpoint of X, and a lower bound for c_a/beta_a. The largest certified result, with s=3, is 31.900484 after rounding up, below (41/25)^7 = 31.908540... .

In dimensions eight through eleven set Z=r=1, t_a=t, and absorb the initial one into the starting term as theta/beta. The resulting bounds rounded up are 48.280367, 68.757340, 96.403682 and 133.520969. From dimension twelve use the earlier 4 ln(2) (7/5)^n / ln(8/5) estimate, checked at twelve.

### Lean certificate for the reverse search

TerminalTile.full in the first block below proves that a binary tree of successful corner and pair tests suffices for the whole probability simplex. A leaf uses TerminalTile.certified. An internal node uses TerminalTile.bisect. If the weights at the two ends of an edge are b_i <= b_j, assign weight 2 b_i to their midpoint and b_j - b_i to j. This puts the same point in the child replacing i. The other order gives the other child. TerminalTile.midpoint proves the quadratic identity used to update the pair tests.

To match L above, take the linear coefficients a_i/10^6 and constant -F(1), diagonal matrix entries 3618/1000 and off-diagonal entries K(distance)/2000. Index the hinge losses by vertex and knot, using the five positive coefficient magnitudes divided by 1000. The theorem allows arbitrary finite index sets and real data. It checks the mathematical implication for a given tree. The C program implements the search and discards each tree after use. Its integer arithmetic, coverage of orientations and early shortcut remain separate checks.

### Lean identity for the mixture of suffixes

The third Lean block starts at the first reachable vertex. Thus arrays in SuffixMixture are zero-based, omit the unvisited prefix, and have one entry per reachable nonsink. The sink is represented by U at the endpoint. In that file P at i+1 denotes P for the item at i.

* SuffixMixture.probability and SuffixMixture.nonneg prove normalization of each suffix and nonnegativity of its mixture weight.
* SuffixMixture.aggregate proves that the sum of the weighted suffix probabilities of j is x_j.
* SuffixMixture.suffix_entropy identifies the entropy of one normalized suffix. SuffixMixture.normalize evaluates the weighted total minus the sink log probability.
* For a vertex j take the rate c_j d_j + beta_j sum_{j to k} (f_k - f_j). SuffixMixture.rates adds any such local entropy bounds. After the flow identity the resulting lower bound is the premise of SuffixMixture.estimate with Y = (theta/beta)(E-1), u = c_a/beta_a and a_i = (c-theta)d_i for the vertices after the start. The theorem then gives the finite fee estimate with D(r).

These are conditional identities about sequences. The application of the entropy inequality to the actual cube and the flow-conservation substitution in this argument are given above in prose. The 41/25 conclusion still requires the independent numerical and search checks.

### Replay and Lean scope

Save the five blocks below as TerminalTile.lean, SuffixCredit.lean, SuffixMixture.lean, arithmetic640.py and base640.c. The second standalone Lean file proves the scalar step (B), its telescoping sum, the supporting tangent and the combined table bound for arbitrary sequences. It uses Mathlib alone. The entropy argument connecting the cube to that estimate and both replay programs are separate from the Lean files. The full uniform 41/25 result is offered for independent replication.

Use Lean 4.33.1 with Mathlib 0df444a3 and the current directory on the Lean import path, Python 3.10+ with assertions enabled, and Clang with signed 128-bit integers. Require successful exits. At n = 6 I get 64,273,016 forward calls, 442,524,731 start updates, 247,017,786 reverse simplex tests and largest D = 1,966,080,000,000.

    lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false TerminalTile.lean
    lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o SuffixCredit.olean SuffixCredit.lean
    LEAN_PATH=. lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false SuffixMixture.lean
    python arithmetic640.py
    clang -O3 -std=c11 base640.c -o base640
    ./base640

I also rebuilt with Clang -O2 -ftrapv and obtained identical output to the -O3 run.

~~~lean
import Mathlib

/-! Certificate for a region in the reverse Random-Edge search.
A tile is the set of all weighted means of its listed corners. Matrix entries
can be signed and need not be symmetric. All computations in this file are real. -/
namespace TerminalTile
open Finset
noncomputable section

variable {I A H : Type} [Fintype I] [Fintype A] [Fintype H]

structure Weights (I : Type) [Fintype I] where
  w : I → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def avg (b : Weights I) (f : I → ℝ) := ∑ i, b.w i * f i

theorem const_avg (b : Weights I) (c : ℝ) : avg b (fun _ => c) = c := by
  rw [avg,← sum_mul,b.total,one_mul]

theorem avg_mono (b : Weights I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    avg b f ≤ avg b g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (b.pos i)

theorem avg_sub (b : Weights I) (f g : I → ℝ) :
    avg b (fun i => f i - g i) = avg b f - avg b g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_add (b : Weights I) (f g : I → ℝ) :
    avg b (fun i => f i + g i) = avg b f + avg b g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_scale (b : Weights I) (r : ℝ) (f : I → ℝ) :
    avg b (fun i => r * f i) = r * avg b f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem avg_sum (b : Weights I) (f : I → A → ℝ) :
    avg b (fun i => ∑ j, f i j) = ∑ j, avg b (fun i => f i j) := by
  unfold avg
  simp_rw [mul_sum]
  exact sum_comm

def center (b : Weights I) (v : I → A → ℝ) (a : A) := avg b (fun i => v i a)

def quad (M : A → A → ℝ) (x : A → ℝ) := ∑ a, ∑ c, M a c * (x a * x c)

theorem product_gap (b : Weights I) (f g : I → ℝ) :
    avg b (fun i => avg b (fun j => (f i-f j)*(g i-g j))) =
      2 * (avg b (fun i => f i*g i) - avg b f * avg b g) := by
  have he (i j : I) : (f i-f j)*(g i-g j) =
      f i*g i - f i*g j - g i*f j + f j*g j := by ring
  simp_rw [he,avg_add,avg_sub,const_avg,avg_scale]
  have h (c : ℝ) (u : I → ℝ) : avg b (fun i => u i * c) = c*avg b u := by
    simp_rw [mul_comm _ c]
    exact avg_scale b c u
  rw [h (avg b g) f,h (avg b f) g]
  ring

theorem quad_gap (b : Weights I) (M : A → A → ℝ) (v : I → A → ℝ) :
    avg b (fun i => avg b (fun j => quad M (v i - v j))) =
    2 * (avg b (fun i => quad M (v i)) - quad M (center b v)) := by
  unfold quad
  simp only [Pi.sub_apply,avg_sum,avg_scale]
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [product_gap b (fun i => v i a) (fun i => v i c)]
  unfold center
  ring

def hinge (x t : ℝ) := (max (x-t) 0)^2

theorem hinge_avg (b : Weights I) (f : I → ℝ) (t : ℝ) :
    hinge (avg b f) t ≤ avg b (fun i => hinge (f i) t) := by
  let m := max (avg b f-t) 0
  have hm : 0 ≤ m := le_max_right _ _
  have hl (i : I) : 2*m*(f i - t)-m^2 ≤ hinge (f i) t := by
    unfold hinge
    linarith only [sq_nonneg (max (f i-t) 0-m),
      mul_le_mul_of_nonneg_left (le_max_left (f i-t) 0) hm]
  have h := avg_mono b hl
  rw [avg_sub,avg_scale,avg_sub,const_avg,const_avg] at h
  refine le_trans ?_ h
  unfold m hinge
  rw [max_def]
  split <;> exact le_of_eq (by ring)

def linear (u p : A → ℝ) := ∑ a, u a * p a
def loss (c t : H → ℝ) (s : H → A) (p : A → ℝ) :=
  ∑ j, c j * hinge (p (s j)) (t j)

def L (M : A → A → ℝ) (u : A → ℝ) (k : ℝ)
    (c t : H → ℝ) (s : H → A) (p : A → ℝ) :=
  linear u p + k + quad M p - loss c t s p

theorem gap (b : Weights I) (v : I → A → ℝ)
    (M : A → A → ℝ) (u : A → ℝ) (k : ℝ)
    (c t : H → ℝ) (s : H → A) (hc : ∀ j, 0 ≤ c j) :
    2 * avg b (fun i => L M u k c t s (v i)) ≤
      2 * L M u k c t s (center b v) + avg b (fun i => avg b (fun j => quad M (v i - v j))) := by
  have a : avg b (fun i => linear u (v i)) = linear u (center b v) := by
    simp only [linear,avg_sum,avg_scale,center]
  have l : loss c t s (center b v) ≤ avg b (fun i => loss c t s (v i)) := by
    simp only [loss,center,avg_sum,avg_scale]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hinge_avg b (fun i => v i (s j)) (t j)) (hc j)
  unfold L
  rw [avg_sub,avg_add,avg_add,a,const_avg,quad_gap]
  linarith only [l]

theorem certified (v : I → A → ℝ) (M : A → A → ℝ) (u : A → ℝ) (k : ℝ)
    (c t : H → ℝ) (s : H → A) (hc : ∀ j, 0 ≤ c j)
    (vertices : ∀ i, 0 ≤ L M u k c t s (v i))
    (edges : ∀ i j, i ≠ j → quad M (v i - v j) ≤ L M u k c t s (v i) + L M u k c t s (v j))
    (b : Weights I) : 0 ≤ L M u k c t s (center b v) := by
  have h (i j : I) : quad M (v i - v j) ≤ L M u k c t s (v i) + L M u k c t s (v j) := by
    by_cases e : i = j
    · subst j
      rw [sub_self,show quad M 0 = 0 by simp [quad]]
      exact add_nonneg (vertices i) (vertices i)
    exact edges i j e
  have q := avg_mono b (fun i => avg_mono b (h i))
  simp only [avg_add,const_avg] at q
  linarith only [gap b v M u k c t s hc,q]

variable [DecidableEq I]

def split (v : I → A → ℝ) (i j : I) (q : I) (a : A) :=
  if q = i then (v i a + v j a)/2 else v q a

def shift (b : Weights I) (i j : I) (hne : i ≠ j) (hle : b.w i ≤ b.w j) : Weights I where
  w q := b.w q + (if q = i then b.w i else 0) - (if q = j then b.w i else 0)
  pos q := by
    by_cases h : q = j
    · subst q
      rw [if_neg (Ne.symm hne),if_pos rfl,add_zero]
      exact sub_nonneg.mpr hle
    rw [if_neg h,sub_zero]
    exact add_nonneg (b.pos _) (by split <;> simp [b.pos])
  total := by
    rw [sum_sub_distrib,sum_add_distrib,b.total,sum_ite_eq',sum_ite_eq']
    simp

omit [Fintype A] in
theorem preserve (v : I → A → ℝ) (b : Weights I) (i j : I) (hne : i ≠ j)
    (hle : b.w i ≤ b.w j) :
    center (shift b i j hne hle) (split v i j) = center b v := by
  funext a
  have eq (q : I) : (shift b i j hne hle).w q * split v i j q a =
      b.w q * v q a + (if q = i then b.w i * v j a else 0) -
        (if q = j then b.w i * v j a else 0) := by
    by_cases hi : q = i
    · subst q
      simp only [shift,split,if_pos,hne,if_false]
      ring
    by_cases hj : q = j
    · subst q
      simp only [shift,split,if_pos,hi,if_false]
      ring
    simp [shift,split,hi,hj]
  unfold center avg
  simp_rw [eq]
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp

def valid (v : I → A → ℝ) (P : (A → ℝ) → Prop) := ∀ b : Weights I, P (center b v)

omit [Fintype A] in
theorem bisect (v : I → A → ℝ) (P : (A → ℝ) → Prop) (i j : I) (hne : i ≠ j)
    (h1 : valid (split v i j) P) (h2 : valid (split v j i) P) : valid v P := by
  intro b
  rcases le_total (b.w i) (b.w j) with h|h
  · rw [← preserve v b i j hne h]
    exact h1 _
  rw [← preserve v b j i hne.symm h]
  exact h2 _

theorem whole [DecidableEq A] (P : (A → ℝ) → Prop)
    (h : valid (fun i a : A => if i = a then 1 else 0) P)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) : P p := by
  let b : Weights A := ⟨p,hp,ht⟩
  have eq : center b (fun i a : A => if i = a then 1 else 0) = p := by
    funext a
    simp [center,avg,b]
  exact eq ▸ h b

theorem midpoint (M : A → A → ℝ) (u v w : A → ℝ) :
    4 * quad M ((fun a => (u a + v a)/2) - w) =
    2 * (quad M (u-w) + quad M (v-w)) - quad M (u-v) := by
  simp only [quad, Pi.sub_apply, mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

inductive ProofTree (M : A → A → ℝ) (u : A → ℝ) (k : ℝ)
    (c t : H → ℝ) (s : H → A) : (I → A → ℝ) → Prop
  | leaf (v : I → A → ℝ)
      (vertices : ∀ i, 0 ≤ L M u k c t s (v i))
      (edges : ∀ i j, i ≠ j → quad M (v i - v j) ≤ L M u k c t s (v i) + L M u k c t s (v j)) :
      ProofTree M u k c t s v
  | branch (v : I → A → ℝ) (i j : I) (hne : i ≠ j)
      (left : ProofTree M u k c t s (split v i j))
      (right : ProofTree M u k c t s (split v j i)) :
      ProofTree M u k c t s v

theorem sound {M : A → A → ℝ} {u : A → ℝ} {k : ℝ}
    {c t : H → ℝ} {s : H → A} {v : I → A → ℝ}
    (hc : ∀ j, 0 ≤ c j) (tree : ProofTree M u k c t s v) :
    valid v (fun p => 0 ≤ L M u k c t s p) := by
  induction tree with
  | leaf v verts edges => exact certified v M u k c t s hc verts edges
  | branch v i j hne _ _ l r => exact bisect v _ i j hne l r

theorem full [DecidableEq A] {M : A → A → ℝ} {u : A → ℝ} {k : ℝ}
    {c t : H → ℝ} {s : H → A} (hc : ∀ j, 0 ≤ c j)
    (tree : ProofTree M u k c t s (fun i a : A => if i = a then 1 else 0))
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    0 ≤ L M u k c t s p :=
  whole _ (sound hc tree) p hp ht

end
end TerminalTile
#print axioms TerminalTile.certified
#print axioms TerminalTile.bisect
#print axioms TerminalTile.whole

#print axioms TerminalTile.midpoint
#print axioms TerminalTile.full
~~~

~~~lean
import Mathlib

/-! Scalar estimates for the variable suffix weights in the Random-Edge argument.
The cube entropy input and the rational table are separate. -/
namespace SuffixCredit
open Real Set Finset
noncomputable section

def D (r : ℝ) := (r + 1) * log r - 2 * (r - 1)

def B (x z : ℝ) := (x+z)*log (x+z) - z*log z - x*log x + log (x+z) - log z

def credit (r : ℝ) := D (max 1 r)

theorem identity (x z : ℝ) : B x z = D (x+z) - D z + 2*x - x*log x := by
  unfold B D
  ring

theorem derivD {t : ℝ} (ht : 0 < t) :
    HasDerivAt D (log t - 1 + 1/t) t := by
  unfold D
  convert (((hasDerivAt_id' t).add_const 1).mul (Real.hasDerivAt_log ht.ne')).sub
    (((hasDerivAt_id' t).sub_const 1).const_mul 2) using 1
  all_goals first | rfl | (field_simp; ring)

theorem growingD : MonotoneOn D (Ioi 0) := by
  have hd : DifferentiableOn ℝ D (Ioi 0) :=
    fun _ h => (derivD h).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hd.continuousOn
    (hd.mono interior_subset) ?_
  intro t ht
  have h : 0 < t := interior_subset ht
  rw [(derivD h).deriv]
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at a
  rw [one_div]
  linarith only [a]

@[simp] theorem D_one : D 1 = 0 := by simp [D]

theorem credit_nonneg (r : ℝ) : 0 ≤ credit r := by
  have h : 1 ≤ max 1 r := le_max_left _ _
  exact D_one ▸ growingD (show 1 ∈ Ioi (0:ℝ) by norm_num)
    (show max 1 r ∈ Ioi (0:ℝ) from lt_of_lt_of_le one_pos h) h

theorem below {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) : D b ≤ 0 := by
  simpa only [D_one] using growingD (mem_Ioi.mpr hb) (mem_Ioi.mpr one_pos) h1

theorem clamp {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    B x (max z (1-x)) ≤ B x z := by
  rcases le_total (1-x) z with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h,identity,identity]
  let g : ℝ → ℝ := fun t => D (x+t) - D t
  have dg (t : ℝ) (ht : t ∈ Icc z (1-x)) : HasDerivAt g
      ((log (x+t)-1+1/(x+t)) - (log t-1+1/t)) t := by
    have hp := lt_of_lt_of_le hz ht.1
    have a := (derivD (add_pos_of_nonneg_of_pos hx hp)).comp t
      ((hasDerivAt_id' t).const_add x)
    simp only [mul_one] at a
    exact a.sub (derivD hp)
  have hd : DifferentiableOn ℝ g (Icc z (1-x)) :=
    fun t ht => (dg t ht).differentiableAt.differentiableWithinAt
  have mono : AntitoneOn g (Icc z (1-x)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro t ht
    have he : t ∈ Icc z (1-x) := interior_subset ht
    have hp := lt_of_lt_of_le hz he.1
    have ht' := add_pos_of_nonneg_of_pos hx hp
    rw [(dg t he).deriv]
    have l := Real.log_le_sub_one_of_pos (div_pos ht' hp)
    rw [Real.log_div ht'.ne' hp.ne'] at l
    have a : (x+t)/t - 1 ≤ 1/t - 1/(x+t) := by
      field_simp
      linarith only [mul_nonneg hx (show 0 ≤ 1-(x+t) by linarith only [he.2])]
    linarith only [l,a]
  have a := mono (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold g at a
  linarith only [a]

def next (r x z : ℝ) := max (max z (1-x)) (r-x)

theorem step {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hu : z ≤ 1) (r : ℝ) :
    0 < next r x z ∧ r ≤ x + next r x z ∧
    B x (next r x z) + credit (next r x z) ≤ B x z + credit r := by
  let b := max z (1-x)
  have hb : 0 < b := lt_of_lt_of_le hz (le_max_left _ _)
  have h1 : b ≤ 1 := max_le hu (by linarith)
  have h2 : 1 ≤ x+b := by linarith only [show 1-x ≤ b from le_max_right _ _]
  have h3 : B x b ≤ B x z := clamp hx hz
  change 0 < max b (r-x) ∧ r ≤ x + max b (r-x) ∧
    B x (max b (r-x)) + credit (max b (r-x)) ≤ B x z + credit r
  rcases le_total (r-x) b with h|h
  · rw [max_eq_left h]
    have eq : credit b = 0 := by rw [credit,max_eq_left h1,D_one]
    rw [eq,add_zero]
    exact ⟨hb,by linarith only [h],h3.trans (le_add_of_nonneg_right (credit_nonneg r))⟩
  rw [max_eq_right h]
  have hp := lt_of_lt_of_le hb h
  have hr : 1 ≤ r := by linarith only [h,h2]
  refine ⟨hp,by linarith,?_⟩
  rw [identity,show x+(r-x)=r by ring,credit,credit,max_eq_right hr]
  rw [identity] at h3
  have a : 0 ≤ D (x+b) := by
    simpa only [D_one] using growingD (mem_Ioi.mpr one_pos)
      (mem_Ioi.mpr (lt_of_lt_of_le one_pos h2)) h2
  rcases le_total 1 (r-x) with e|e
  · rw [max_eq_right e]
    linarith only [a,h3,below hb h1]
  rw [max_eq_left e,D_one]
  linarith only [a,h3,growingD (mem_Ioi.mpr hb) (mem_Ioi.mpr hp) h]

def tail (x z : ℕ → ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => r
  | k+1 => next (tail x z r k) (x k) (z k)

theorem amortize (x z : ℕ → ℝ) (r : ℝ) (hx : ∀ k, 0 ≤ x k)
    (hz : ∀ k, 0 < z k) (hu : ∀ k, z k ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, B (x i) (tail x z r (i+1))) + credit (tail x z r n) ≤
      (∑ i ∈ range n, B (x i) (z i)) + credit r := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,tail]
    linarith only [ih,(step (hx n) (hz n) (hu n) (tail x z r n)).2.2]

theorem tangent {x z y : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hy : 0 < y) :
    B x z ≤ (1+z)*log (1+y/z) - y/(z+y) +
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
  rw [B,hz',hy',Real.log_div b.ne' hz.ne',Real.log_div b.ne' hy.ne',add_comm z y]
  have eq : (x+z)*y/(y+z)-x + z*((x+z)/(y+z)-1) = 0 := by
    field_simp
    ring
  have eq' : (x+z)/(y+z)-1 = 1/(y+z)*x - y/(y+z) := by field_simp; ring
  linarith only [one,two,three,eq,eq']

def fee (z y a m : ℝ) :=
  (1+z)*log (1+y/z) - y/(z+y) + max 0 (log (1+z/y) + 1/(z+y) - a) * m

theorem fee_bound {x z y a m : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hy : 0 < y)
    (hm : x ≤ m) : B x z - a*x ≤ fee z y a m := by
  let s := log (1+z/y) + 1/(z+y) - a
  have h : s * x ≤ max 0 s * m := (mul_le_mul_of_nonneg_right
    (le_max_right 0 s) hx).trans (mul_le_mul_of_nonneg_left hm (le_max_left 0 s))
  unfold s at h
  unfold fee
  linarith only [tangent hx hz hy,h]

theorem table (x z y a m : ℕ → ℝ) (r : ℝ) (hx : ∀ k, 0 ≤ x k)
    (hz : ∀ k, 0 < z k) (hu : ∀ k, z k ≤ 1)
    (hy : ∀ k, 0 < y k) (hm : ∀ k, x k ≤ m k) (n : ℕ) :
    (∑ i ∈ range n, (B (x i) (tail x z r (i+1)) - a i*x i)) ≤
      (∑ i ∈ range n, fee (z i) (y i) (a i) (m i)) + credit r := by
  have h := sum_le_sum (s := range n) fun i _ =>
    fee_bound (a := a i) (hx i) (hz i) (hy i) (hm i)
  rw [sum_sub_distrib] at h ⊢
  linarith only [h,amortize x z r hx hz hu n,credit_nonneg (tail x z r n)]

end
end SuffixCredit
#print axioms SuffixCredit.amortize
#print axioms SuffixCredit.table
~~~

~~~lean
import SuffixCredit

/-! Exact accounting for a mixture of suffix distributions. The inputs begin
at the starting vertex. Unreachable vertices can be put before it and omitted. -/
namespace SuffixMixture
open Real Finset SuffixCredit
noncomputable section

def h (x z : ℝ) := (x+z)*log (x+z) - x*log x - z*log z

def U (x z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => U x z i * z i / (x i + z i)

def p (x z : ℕ → ℝ) (i : ℕ) := U x z i * x i / (x i + z i)

def P (x z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (x i + z i) / U x z i

def delta (x z : ℕ → ℝ) (i : ℕ) := P x z (i+1) - P x z i

def mass (x z : ℕ → ℝ) (i : ℕ) := delta x z i * U x z i

def entropy (x z : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ range i, p x z j * log (p x z j)) + U x z i * log (U x z i)

def total (x z : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ range m, mass x z i * ((entropy x z i - entropy x z m) / U x z i)

structure Good (x z : ℕ → ℝ) : Prop where
  nx : ∀ i, 0 ≤ x i
  pz : ∀ i, 0 < z i
  chain : ∀ i, z i ≤ x (i+1) + z (i+1)

variable {x z : ℕ → ℝ}

theorem den (g : Good x z) (i : ℕ) : 0 < x i + z i :=
  add_pos_of_nonneg_of_pos (g.nx i) (g.pz i)

theorem survival (g : Good x z) (i : ℕ) : 0 < U x z i := by
  induction i with
  | zero => simp [U]
  | succ i ih => exact div_pos (mul_pos ih (g.pz i)) (den g i)

theorem unit (g : Good x z) (i : ℕ) : p x z i + U x z (i+1) = U x z i := by
  rw [p,U,← add_div,← mul_add,mul_div_cancel_right₀ _ (den g i).ne']

theorem probability (g : Good x z) (i m : ℕ) (hi : i ≤ m) :
    ((∑ j ∈ Ico i m, p x z j) + U x z m) / U x z i = 1 := by
  have a : (∑ j ∈ Ico i m, p x z j) + U x z m = U x z i := by
    induction m,hi using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm,add_assoc,unit g,ih]
  rw [a,div_self (survival g i).ne']

theorem residual (g : Good x z) (i : ℕ) :
    P x z (i+1) * U x z (i+1) = z i := by
  have hp := survival g i
  have hd := den g i
  rw [P,U]
  field_simp

theorem nonneg (g : Good x z) (i : ℕ) : 0 ≤ mass x z i := by
  rw [mass,delta,sub_mul,P,div_mul_cancel₀ _ (survival g i).ne']
  cases i with
  | zero => simpa [P] using (den g 0).le
  | succ i => rw [residual g]; exact sub_nonneg.mpr (g.chain i)

theorem aggregate (g : Good x z) (j : ℕ) :
    ∑ i ∈ range (j+1), mass x z i * (p x z j / U x z i) = x j := by
  have eq (i : ℕ) : mass x z i * (p x z j / U x z i) = delta x z i * p x z j := by
    rw [mass,mul_assoc,mul_div_cancel₀ _ (survival g i).ne']
  simp_rw [eq]
  rw [← sum_mul,delta_sum]
  have hp := survival g j
  have hd := den g j
  rw [P,p]
  field_simp
where
  delta_sum : ∑ i ∈ range (j+1), delta x z i = P x z (j+1) := by
    unfold delta
    rw [sum_range_sub,show P x z 0 = 0 by rfl,sub_zero]

theorem scale {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 0 < r) :
    h (r*a) (r*b) = r * h a b := by
  rcases ha.eq_or_lt with e|e
  · subst a; simp [h]
  rw [h,h,← mul_add,log_mul hr.ne' (add_pos e hb).ne',
    log_mul hr.ne' e.ne',log_mul hr.ne' hb.ne']
  ring

theorem increment (g : Good x z) (i : ℕ) :
    P x z (i+1) * (entropy x z i - entropy x z (i+1)) = h (x i) (z i) := by
  have hp := survival g i
  have hd := den g i
  have h1 : P x z (i+1) * p x z i = x i := by rw [P,p]; field_simp
  have hn : 0 ≤ p x z i := div_nonneg (mul_nonneg hp.le (g.nx i)) hd.le
  have e := scale hn (survival g (i+1)) (show 0 < P x z (i+1) from div_pos hd hp)
  rw [h1,residual g] at e
  rw [e]
  congr 1
  rw [entropy,entropy,sum_range_succ,h,unit g]
  ring

theorem mixture (g : Good x z) (m : ℕ) :
    total x z m = ∑ i ∈ range m, h (x i) (z i) := by
  let f := fun i => P x z i * (entropy x z i - entropy x z m)
  have eq (i : ℕ) : mass x z i * ((entropy x z i - entropy x z m)/U x z i) =
      h (x i) (z i) + (f (i+1) - f i) := by
    rw [mass,mul_assoc,mul_div_cancel₀ _ (survival g i).ne',delta,← increment g i]
    unfold f
    ring
  unfold total
  simp_rw [eq]
  rw [sum_add_distrib,sum_range_sub]
  simp [f,P]

theorem log_sink (g : Good x z) (m : ℕ) :
    -log (U x z m) = ∑ i ∈ range m, (log (x i + z i) - log (z i)) := by
  induction m with
  | zero => simp [U]
  | succ i ih =>
    rw [sum_range_succ,U,log_div (mul_pos (survival g i) (g.pz i)).ne' (den g i).ne',
      log_mul (survival g i).ne' (g.pz i).ne']
    linarith only [ih]

theorem normalize (g : Good x z) (m : ℕ) :
    total x z m - log (U x z m) = ∑ i ∈ range m, B (x i) (z i) := by
  rw [mixture g,sub_eq_add_neg,log_sink g,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold B h; ring

def cons (X : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => X
  | i+1 => x i

theorem feasible {X r : ℝ} (hX : 0 < X) (hr : 1 ≤ r)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 < z i) (hu : ∀ i, z i ≤ 1) :
    Good (cons X x) (tail x z r) where
  nx i := by
    cases i with
    | zero => exact hX.le
    | succ i => exact hx i
  pz i := by
    cases i with
    | zero => exact lt_of_lt_of_le one_pos hr
    | succ i => exact (step (hx i) (hz i) (hu i) (tail x z r i)).1
  chain i := (step (hx i) (hz i) (hu i) (tail x z r i)).2.1

/-- Y represents (theta/beta)(E-1); u is the cost of the start.
The remaining premise is the entropy lower bound for the actual flow. -/
theorem estimate {X r Y u : ℝ} (hX : 0 < X) (hr : 1 ≤ r)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 < z i) (hu : ∀ i, z i ≤ 1)
    (y a m : ℕ → ℝ) (hy : ∀ i, 0 < y i) (hm : ∀ i, x i ≤ m i)
    (n : ℕ)
    (entropy_lower : Y + u + (∑ i ∈ range n, a i*x i) +
        log (U (cons X x) (tail x z r) (n+1)) -
        log (p (cons X x) (tail x z r) 0) ≤ total (cons X x) (tail x z r) (n+1)) :
    Y ≤ (∑ i ∈ range n, fee (z i) (y i) (a i) (m i)) +
      D r + h X r + log (X/r) - u := by
  have g := feasible hX hr hx hz hu
  have f := normalize g (n+1)
  rw [sum_range_succ'] at f
  simp only [cons,tail_zero] at f
  have t := table x z y a m r hx hz hu hy hm n
  rw [sum_sub_distrib,credit,max_eq_right hr] at t
  have hr' : 0 < r := lt_of_lt_of_le one_pos hr
  have init : B X r + log (p (cons X x) (tail x z r) 0) = h X r + log (X/r) := by
    rw [p,U,cons,tail,one_mul,log_div hX.ne' (add_pos hX hr').ne',log_div hX.ne' hr'.ne']
    unfold h B
    ring
  linarith only [entropy_lower,f,t,init]
where
  tail_zero : tail x z r 0 = r := rfl

/-- Sum local lower bounds, allowing each vertex its own signed rate.
In the cube application the rate includes the outgoing log ratios. -/
theorem rates (g : Good x z) (m : ℕ) (rate : ℕ → ℝ)
    (local_bound : ∀ i ∈ range m, (∑ j ∈ range m,
      if i ≤ j then p x z j / U x z i * rate j else 0) ≤
        (entropy x z i - entropy x z m) / U x z i) :
    ∑ j ∈ range m, x j * rate j ≤ total x z m := by
  have h := sum_le_sum (s := range m) fun i hi =>
    mul_le_mul_of_nonneg_left (local_bound i hi) (nonneg g i)
  simp only [mul_sum,mul_ite,mul_zero] at h
  rw [sum_comm] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro j hj
  have hr : (range m).filter (fun i => i ≤ j) = range (j+1) := by
    ext i
    simp only [mem_filter,mem_range]
    have := mem_range.mp hj
    omega
  rw [← sum_filter,hr,← aggregate g j,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem suffix_entropy (g : Good x z) (m : ℕ) (i : ℕ) (hi : i ≤ m) :
    (entropy x z i - entropy x z m) / U x z i =
      (∑ j ∈ Ico i m, -(p x z j / U x z i)*log (p x z j / U x z i)) -
        (U x z m / U x z i)*log (U x z m / U x z i) := by
  have a := survival g i
  have b := survival g m
  have splitTerm (t : ℝ) : -(t/U x z i)*log (t/U x z i) =
      -(t*log t)/U x z i + t/U x z i*log (U x z i) := by
    by_cases hz : t = 0
    · simp [hz]
    rw [log_div hz a.ne']
    ring
  simp_rw [splitTerm]
  rw [sum_add_distrib,← sum_div,sum_neg_distrib,← sum_mul,← sum_div,log_div b.ne' a.ne']
  have h := (div_eq_one_iff_eq a.ne').mp (probability g i m hi)
  have hsum := sum_range_add_sum_Ico (fun j => p x z j * log (p x z j)) hi
  unfold entropy
  field_simp
  linarith only [hsum,congrArg (fun t => t*log (U x z i)) h]

end
end SuffixMixture
#print axioms SuffixMixture.probability
#print axioms SuffixMixture.nonneg
#print axioms SuffixMixture.aggregate
#print axioms SuffixMixture.normalize
#print axioms SuffixMixture.estimate

#print axioms SuffixMixture.rates
#print axioms SuffixMixture.suffix_entropy
~~~

~~~python
"""Check Bailey's rational charges and the variable-tail entropy estimate.
Python 3.10+; use with assertions enabled. No third party modules."""
from fractions import Fraction as Q
from math import comb
if not __debug__: raise RuntimeError("assertions required")
rates = (0,1365,0,-620,-993,-1241,-1489)
C = (0,1024420,531281,265365,170755,137680,131557)
K = [(0,3618),(1,-516),(5,-571),(9,-467),(11,-2793),(12,-370)]
def f(x):
    return sum(a*max(0,x-Q(i,20))**2 for i,a in K)
def cost(d,q,y):
    return 1000*(1000*q-f(q)+d*(f((q+y)/d)-f(y/d))
        -1365*q*y+U[d]*q*(1-q-y)/d)
U=[0]
for d in range(1,7):
    # Weight w, of which h coordinates are among the d recipients' axes.
    U.append(max(h*(rates[w-1]-rates[w])+(d-h)*(rates[min(w+1,6)]-rates[w])
               for w in range(2,7) for h in range(max(0,w+d-6),min(d,w)+1)))
assert U[1:]==[1365,2730,2110,1492,1244,1488]

def extrema(fun):
    # a*s^2 + b*s*t + c*t^2 + e*s + g*t + z on s,t >= 0, s+t<=1
    z=fun(0,0); m=fun(1,0); n=fun(0,1)
    a=2*(m+z-2*fun(Q(1,2),0)); c=2*(n+z-2*fun(0,Q(1,2)))
    e=m-z-a; g=n-z-c
    b=4*fun(Q(1,2),Q(1,2))-2*(m+n)+a+c
    yield (0,0);yield (1,0);yield (0,1)
    def inner(a,b):
        if a<0 and 0<b<-2*a: yield -b/(2*a)
    for r in inner(a,e): yield r,0
    for r in inner(c,g): yield 0,r
    for r in inner(a-b+c,b-2*c+e-g): yield r,1-r
    det=4*a*c-b*b
    if det>0 and a<0:
        s=(b*g-2*c*e)/det;t=(b*e-2*a*g)/det
        if s>0 and t>0 and s+t<1: yield s,t
    # A singular stationary line, if present, reaches the boundary.
def cells(d):
    for i in range(21):
        for j in range(21-i):
            for k in (1,-1):
                if k==1 and i+j==20 or k==-1 and min(i,j)==0: continue
                def point(s,t): return (Q(i+k*s,20),Q(j+k*t,20))
                def fun(s,t): return cost(d,*point(s,t))
                yield max((fun(s,t),*point(s,t)) for s,t in extrema(fun))
for d in range(1,7):
    values=list(cells(d));assert len(values)==400
    value,q,y=max(values)
    assert C[d]-1<value<=C[d]
    print("degree",d,"max in millionths",value,"at",q,y,"excess budget",C[d]-value)

def logbounds(x):
    # Rational atanh series with explicit geometric remainder after 20 terms.
    def unit(v):
        a=(v-1)/(v+1)
        assert 0<=a<=Q(1,3)
        low=2*sum(a**i/i for i in range(1,40,2))
        return low,low+2*a**41/(41*(1-a*a))
    x=Q(x); assert x>0
    k=0
    while x>=2: x/=2;k+=1
    while x<1: x*=2;k-=1
    l,h=unit(x); L,H=unit(Q(2))
    return l+min(k*L,k*H),h+max(k*L,k*H)
def lo(x):return logbounds(x)[0]
def hi(x):return logbounds(x)[1]
def row(n,T,U,pts,zs=None):
    t=Q(T,1000);theta=Q(U,1000)
    b=t*lo(1+1/t);B=t*hi(1+1/t)
    c=lo(1+t)+b*(1-hi(t))
    fees=[0]
    for d,num in enumerate(pts,1):
        x=Q(num,10**6)
        z=Q(zs[d-1],10**6) if zs else Q(1)
        assert 0<z<=1
        slope=hi(1+z/x)+1/(z+x)-d*(c-theta)
        fees.append((1+z)*hi(1+x/z)-x/(z+x)+max(0,slope)/(b*d))
    assert len(fees)==n+1
    total=sum(comb(n,d)*fees[d] for d in range(1,n+1))
    # Stronger: omit every vertex of the incoming face except the start.
    def missing(s):
        a=n-s
        return sum(comb(a,j)*min(fees[j:j+s+1]) for j in range(1,a+1))
    def bound(s):
        if n==7:
            # The first item can use a different edge tangent.
            t0=Q(7,10) if s==3 else t
            b0=t0*lo(1+1/t0); B0=t0*hi(1+1/t0)
            c0=lo(1+t0)+b0*(1-hi(t0))
            assert c0>0
            z=Q(11,5) if s>=3 else Q(1)
            xl=1/(B0*s); xu=1/(b0*s)
            # Upper bound on h(x,z) + log(x/z) + D(z).
            l0=(z+xu)*hi(1+xu/z)-xu*lo(xu/z)+hi(xu/z)
            start=l0+(1+z)*hi(z)-2*(z-1)-c0/B0
            value=total-fees[s]-missing(s)+start
            assert value>0
            bound=1+B*value/theta
            print("start degree",s,"upper (millionths)",-(-10**6*bound//1))
            return bound
        l=1/(B*s); u=1/(b*s)
        assert c>theta
        start=(2+u)*hi(1+u)-u*lo(u)-(c-theta)*s*l-lo(1+b*s)
        r=total-fees[s]-missing(s)+start
        assert r>0
        return B*r/theta
    worst=max((bound(s),s) for s in range(1,n+1))
    print("dimension",n,"worst",worst[1],"upper (millionths)",-(-10**6*worst[0]//1))
    assert worst[0]<Q(1640,1000)**n
row(7,459,410,[1285369,449584,176958,70862,28454,11431,4592],
    [593712,808137,916721,965405,985908,994306,997707])
row(8,492,384,[1414075,431321,159322,61140,23633,9146,3540,1370])
row(9,520,362,[1351250,403767,145313,54176,20325,7633,2867,1077,404])
row(10,547,342,[1298570,380886,133901,48645,17770,6497,2376,869,318,116])
row(11,570,325,[1257260,363099,125180,44512,15906,5688,2034,728,260,93,33])
assert hi(Q(13,20))+Q(5,13)<0
assert 4*hi(2)<lo(Q(8,5))*Q(1640,1400)**12
from itertools import product
from math import comb

if not __debug__: raise RuntimeError('assertions required')

def face_list(n):
    # Each coordinate is either free, fixed at zero, or fixed at one.
    for face in product((None, 0, 1), repeat=n):
        yield {v for v in range(1 << n)
               if all(b is None or b == ((v >> j) & 1)
                      for j, b in enumerate(face))}

def orientations(n):
    V = range(1 << n)
    faces = list(face_list(n))
    edges = [(v, v ^ (1 << i)) for v in V for i in range(n)
             if v < (v ^ (1 << i))]
    for mask in range(1 << len(edges)):
        out = [set() for _ in V]
        for j, (u, v) in enumerate(edges):
            if (mask >> j) & 1:
                u, v = v, u
            out[u].add(v)
        if not all(sum(not (out[u] & face) for u in face) == 1
                   for face in faces):
            continue
        # Remove a sink of the remaining graph. A cycle prevents completion.
        todo = set(V)
        reverse = []
        while todo:
            u = next((w for w in sorted(todo) if not (out[w] & todo)), None)
            if u is None:
                break
            todo.remove(u)
            reverse.append(u)
        if not todo:
            yield mask, out, reverse


def expectation(out, reverse, charges):
    values = {}
    for u in reverse:
        values[u] = charges[u]
        if out[u]:
            values[u] += sum(values[w] for w in out[u]) / len(out[u])
    return values

for n in range(4):
    vals=[max(expectation(out,rev,[Q(bool(r)) for r in out]).values())
          for _,out,rev in orientations(n)]
    assert len(vals)==[1,2,12,728][n]
    print("dimension",n,"orientations",len(vals),"worst",max(vals))
    assert max(vals)<=Q(1640,1000)**n
print("PASS")
~~~

~~~c
/* Forward verification. See accompanying reverse checks. */
static const int rebate[]={0,0,0,0,490000,750000,1420000};
static const int reserve[]={0,0,0,0,8,12,23};
extern int printf(const char *, ...);
extern void exit(int);
extern int fflush(void *);
typedef unsigned long long Mask;
typedef long long I;
typedef __int128 Z;
#define VERIFY(cond) do {if(!(cond)){printf("FAILED line %d\n",__LINE__);exit(1);}}while(0)
#define B(i) (1ULL<<(i))
#define FORBIT(i,s) for(Mask i=(s); i; i&=i-1)
#define low(s) __builtin_ctzll(s)
static const int price[]={0,1024420,531281,265365,170755,137680,131557};
static const int coef[]={0,1365,0,-620,-993,-1241,-1489};
static const int knot[]={0,1,5,9,11,12};
static const int spline[]={3618,-516,-571,-467,-2793,-370};
static int dim,N,raw[64],rank[64],dist[64][64],axis[64][64];
static Mask nb[64],sub[64][64],allowed[64];
static I limit,calls[25],checks[25],largest;
static Z square(I x){return (Z)x*x;}
static Z F(I p,I den){
    Z a=0;
    for(int i=0;i<6;i++){
        I x=p-knot[i]*(den/20);
        if(x<=0) break;
        a+=spline[i]*square(x);
    }
    return a;
}
typedef struct {I p[64],den,reward; Mask support; Z score;} State;
static State pool[26][26];
/* On a positive move reconstruct all masses over a common denominator.
   Each unordered pair is charged exactly once, by rank of its second vertex. */
static void push(State *t,const State *s,int a,Mask out,int d){
    I q=(s->support&B(a))?s->p[a]:0;
    if(!q){*t=*s;return;}
    I D=s->den*d;
    VERIFY(D<800000000000000LL);
    if(D>largest)largest=D;
    t->den=D;t->reward=d*(s->reward+q);
    t->support=(s->support ^ B(a))|out;
    I mass=0;
    Z potential=-F(D,D);
    FORBIT(u,t->support){
        int i=low(u);
        I x=((s->support&B(i))?d*s->p[i]:0)+((out&B(i))?q:0);
        VERIFY(x>0 && x<=D);
        t->p[i]=x;mass+=x;
        I w=0;
        FORBIT(v,t->support & (B(i)-1)) w+=dist[i][low(v)]*t->p[low(v)];
        potential+=F(x,D)+(Z)x*w;
    }
    VERIFY(mass==D);

    t->score=1000000*(Z)D*t->reward+1000*potential;
}
static void walk(int h,Mask past,Mask front,Mask blocked,int used,I left,int count){
    VERIFY(h<=24);
    ++calls[h];
    if(h==15 && (calls[h]%50000000LL)==0){printf("depth15 %lld\n",calls[h]);fflush(0);}
    Mask possible=h ? (allowed[used] & front & ~blocked) : 1;
    FORBIT(z,possible){
        int a=low(z);
        Mask prev=nb[a]&past;
        if(h && !prev) continue;
        int inaxes=0;
        FORBIT(u,prev) inaxes|=axis[a][low(u)];
        if((sub[a][inaxes]&~past) || (sub[a][(N-1)^inaxes]&past)) continue;
        int d=dim-__builtin_popcount(inaxes);
        VERIFY(d>0 && left>=price[d]);
        VERIFY(h+1+reserve[dim]<=N);
        I r=left-price[d];
        int live=0;
        Mask out=nb[a]^prev;
        for(int k=0;k<count+(left>limit);k++){
            State start={0};
            const State *src=&pool[h][k];
            if(k==count){
                start.p[a]=start.den=20;start.support=B(a);src=&start;
            }
            State *dst=&pool[h+1][live];
            push(dst,src,a,out,d);
            ++checks[h];
            live+=dst->score>(limit-r)*square(dst->den);
        }
        if(live || r>limit){
            int more=used|raw[a];
            VERIFY(!(more&(more+1)));
            walk(h+1,past|B(a),(front|out)&~B(a),(blocked|(B(a)-1))&~nb[a],more,r,live);
        }
    }
}
/* Verify the reserved suffix by working backwards from the sink. */
#define UNIT 32768LL
#define CAP 25000
#define RMAX 24
static int tail[RMAX],size;
static I pay[RMAX],nodes,backs[RMAX+1],accepted[RMAX+1],splits;
static Z steps[RMAX+1][RMAX];
typedef struct {I x[RMAX],slack;} Vertex;

static I slack(const Vertex *p){
    I val=-4130145*UNIT*UNIT;
    for(int i=0;i<size;i++){
        I x=p->x[i];
        if(!x)continue;
        val+=2*UNIT*x*pay[i]+2000*3618*x*x;
        for(int j=0;j<i;j++)val+=2000*dist[tail[i]][tail[j]]*x*p->x[j];
        for(int j=1;j<6;j++){
            I a=20*x-knot[j]*UNIT;
            if(a>0)val+=5*spline[j]*a*a;
        }
    }
    return val;
}
static I diff[RMAX][RMAX];
static Vertex corners[RMAX];
static int tile(int level){
    if(++nodes>CAP || level>240)return 0;
    I gap=0;
    int u=-1,v=-1;
    for(int i=0;i<size;i++)for(int j=0;j<i;j++){
        I delta=diff[i][j]-corners[i].slack-corners[j].slack;
        if(delta>gap){gap=delta;u=i;v=j;}
    }
    if(u<0)return 1;
    Vertex mid={0};
    for(int i=0;i<size;i++){
        I total=corners[u].x[i]+corners[v].x[i];
        if(total%2)return 0;
        mid.x[i]=total/2;
    }
    mid.slack=slack(&mid);
    if(mid.slack<0)return 0;
    for(int side=0;side<2;side++){
        int a=side?v:u;
        Vertex original=corners[a];
        I save[RMAX],uv=diff[u][v];
        corners[a]=mid;
        for(int b=0;b<size;b++)if(a!=b){
            save[b]=diff[a][b];
            I four=2*(diff[u][b]+diff[v][b])-uv;
            VERIFY(four%4==0);
            diff[a][b]=diff[b][a]=four/4;
        }
        if(!tile(level+1))return 0;
        for(int b=0;b<size;b++)if(a!=b)diff[a][b]=diff[b][a]=save[b];
        corners[a]=original;
    }
    return 1;
}

static int certified(int h,I cost,Z den){
    size=h;nodes=0;
    I smallest=3000000;
    for(int i=0;i<h;i++){
        pay[i]=cost-rebate[dim]-(I)((1000000*steps[h][i]+den-1)/den);
        if(pay[i]<0)return 0;
        if(pay[i]<smallest)smallest=pay[i];
    }
    if(smallest>=2810000)return 1;
    for(int i=0;i<h;i++){
        for(int j=0;j<h;j++)corners[i].x[j]=(i==j?UNIT:0);
        corners[i].slack=2*UNIT*UNIT*pay[i];
        for(int j=0;j<i;j++)
            diff[i][j]=diff[j][i]=2000*UNIT*UNIT*(7236-dist[tail[i]][tail[j]]);
    }
    return tile(0);
}
static void reverse(int h,Mask past,Mask front,Mask blocked,int used,I cost,Z den){
    ++backs[h];
    int ok=certified(h,cost,den);
    splits+=nodes;
    if(ok){++accepted[h];return;}
    if(h>=reserve[dim]){
        printf("incomplete suffix: ");
        for(int i=0;i<h;i++)printf("%d ",raw[tail[i]]);
        printf("\n");exit(1);
    }
    Mask possible=allowed[used]&front&~blocked;
    FORBIT(z,possible){
        int a=low(z);
        Mask prev=nb[a]&past;
        VERIFY(prev);
        int axes=0;
        FORBIT(u,prev)axes|=axis[a][low(u)];
        if((sub[a][axes]&~past)||(sub[a][(N-1)^axes]&past))continue;
        int d=__builtin_popcount(axes);
        tail[h]=a;Z next=d*den;
        steps[h+1][h]=next;
        for(int i=0;i<h;i++){
            steps[h+1][i]=steps[h][i]*d;
            if(prev&B(tail[i]))steps[h+1][h]+=steps[h][i];
        }
        int more=used|raw[a];
        VERIFY(!(more&(more+1)));
        reverse(h+1,past|B(a),(front|nb[a])&~(past|B(a)),(blocked|(B(a)-1))&~nb[a],more,cost+price[d],next);
    }
}
static void check_tail(void){
    VERIFY(reserve[dim]<=RMAX);
    for(int i=0;i<=RMAX;i++)backs[i]=accepted[i]=0;
    tail[0]=0;splits=0;
    reverse(1,1,nb[0],0,0,0,1);
    for(int i=1;i<=RMAX;i++)if(backs[i])
        printf("reverse n=%d k=%d %lld accepted=%lld\n",dim,i,backs[i],accepted[i]);
    printf("PASS reverse n=%d rebate=%d simplex tests=%lld\n",dim,rebate[dim],splits);fflush(0);
}

int main(void){
    for(dim=4;dim<=6;dim++){
        N=1<<dim;int cnt=0;
        I left=0; Z top=1000000,bot=1;
        for(int k=0;k<=dim;k++){
            if(k){top*=1640;bot*=1000;}
            for(int v=0;v<N;v++)if(__builtin_popcount(v)==k){
                left+=price[k];rank[v]=cnt;raw[cnt++]=v;
            }
        }
        limit=(I)(top/bot)+rebate[dim];
        for(int a=0;a<N;a++){
            nb[a]=allowed[a]=0;
            for(int b=0;b<N;b++){
                int flip=raw[a]^raw[b],w=__builtin_popcount(flip);
                dist[a][b]=coef[w];axis[a][b]=flip;
                if(w==1)nb[a]|=B(b);
                if(raw[b]<2*(a+1))allowed[a]|=B(b);
                sub[a][b]=0;
                for(int s=b;s;s=(s-1)&b)sub[a][b]|=B(rank[raw[a]^s]);
            }
        }

        for(int h=0;h<=24;h++)calls[h]=checks[h]=0;
        check_tail();
        largest=0;
        if(left>limit)walk(0,0,0,0,0,left,0);
        I total=0,tests=0;
        for(int h=0;h<=24;h++)if(calls[h]){
            printf("%d %d %lld %lld\n",dim,h,calls[h],checks[h]);
            total+=calls[h];tests+=checks[h];
        }
        printf("PASS n=%d cutoff=%lld calls=%lld tests=%lld maxD=%lld\n",dim,limit,total,tests,largest);fflush(0);
    }
    return 0;
}
~~~

## Calibrated fees and a terminal block

This section continues [the variable suffix argument](#varying-the-suffix-weights). It replaces a tangent table indexed by two numbers per degree with a single scalar condition. It also permits stopping the entropy calculation on entry into a terminal set. The Lean supplement below proves the calibrated price, the final scale bound and the terminal inequality. The application of entropy on the cube and any finite searches are separate from that supplement.

I use the entropy and transport work credited above, including [Darby Bailey's note, desk #13139](https://github.com/darbybailey/left-to-solve-biology/blob/682cf893a0168a0fc5d4552d99e1d9ed4b342e22/notes/random-edge-auso-semismooth-fitness-landscape/darbybailey-1.md) under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). I retain that license and the earlier credits. The calibration and the terminal block argument here are by @jamesl34j.

### The scalar calculation

For a positive parameter R define

    A(R) = log(1+1/R) + log(1+R)/R,
    Z(R) = R/((1+R) log(1+R)),     P(R) = log(1+R).

All logs are natural. Use B(x,z) and D(z) as in the preceding section. Then 0 < Z <= 1 and for x >= 0 and a >= A(R),

    B(x,Z) - a x <= P(R).

In the supporting tangent from SuffixCredit.tangent set Y = R Z. The coefficient of x becomes A(R) and the constant becomes P(R), since Z log(1+R) = R/(1+R). Equality holds at a = A(R) and x = Y. This gives a sharp scalar inequality without a cap on x.

Choose a multiplier L > 0 for expected steps and a common edge parameter t > 0 away from the start. Put beta = t log(1+1/t) and c = log(1+t) + beta (1-log t). For each positive outdegree d, choose R_d satisfying A(R_d) <= d(c-L beta). Charge an upper bound F_d on P(R_d). If t can vary, the best c-L beta occurs at t = exp(-L), by differentiating in t. Nearby rational choices suffice.

### Replacing the end of the walk

Order the reachable vertices topologically with the start first. Take a nonempty suffix J closed under outgoing edges. If the start is in J, use its expectation directly. Otherwise, for j in J let e_j be the exact expected length from j and let pi_j be the probability of first entering J at j. Give J arbitrary positive weights w_j with total W and put mu_j = w_j/W. Write

    delta(mu) = -sum_j mu_j log mu_j - sum_{edges ij inside J} h(mu_i,mu_j),
    h(a,b) = (a+b)log(a+b) - a log a - b log b.

Extend mu by zero to the full cube. Conditioning each coordinate on all the other coordinates gives delta >= 0 by the entropy chain rule.

Use the earlier suffix mixture on the m vertices before J with starting scale r >= 1 and starting parameter t_a. Use x_i = flow per outgoing edge divided by beta_i, and write X = x_1 = 1/(s beta_a) when the start has degree s. Set z_1 = r. For i > 1 set

    z_i = max(Z(R_{d_i}), 1-x_i, z_{i-1}-x_i).

Take U_1 = 1, U_{i+1} = U_i z_i/(z_i+x_i), p_i = U_i-U_{i+1} and p_j = U_{m+1} mu_j for j in J. With P_i' = (z_i+x_i)/U_i, P_0' = 0, weight the suffix from i by (P_i'-P_{i-1}') U_i. These weights are nonnegative because z_i + x_i >= z_{i-1}. The weighted entropies now sum to

    sum_{i<=m} h(x_i,z_i) + z_m H(mu).

Indeed P_m' U_{m+1} = z_m. Within J the edge entropy term is exactly z_m times the edge sum for mu. All edges from the prefix still use the earlier log tangent. The flow-weighted log increments telescope to

    sum_j pi_j log mu_j + log U_{m+1} - log p_1.

Since log p_1 - log U_{m+1} = log(X/r) + sum_{2<=i<=m} log(1+x_i/z_i), the initial term stays unchanged. Applying SuffixCredit.amortize and the calibrated bound gives

    L (E-1) <= start(s) + sum_{2<=i<=m} F_{d_i} + terminal,
    start(s) = h(X,r) + log(X/r) + D(r) - c_a/beta_a,
    terminal = sum_j pi_j (L e_j - log mu_j) + z_m delta(mu).

This uses E = 1 + sum_{2<=i<=m} d_i beta x_i + sum_j pi_j e_j. Choose w_j with log(w_j/U) >= L e_j for some common U > 0. Then for b >= z_m,

    terminal <= log(W/U) + b delta(mu),
    delta(mu) = log W - (sum_j w_j log w_j + sum_{ij in J} h(w_i,w_j))/W.

In particular the upper estimate holds simultaneously for every entry distribution. We always have z_m <= r. We can take b=1 if sum_{2<=i<=m} x_i >= r-1 by TerminalEntropy.final_scale.

### Lean supplement for the terminal inequality

Save the following block as TerminalEntropy.lean beside SuffixCredit.lean from the preceding section. Compile SuffixCredit to an olean first. The three audited theorems use only propext, Classical.choice and Quot.sound in Lean 4.33.1 with the pinned Mathlib.

~~~lean
import SuffixCredit

/- The variable suffix weights of SuffixCredit can use one fee per outdegree.
   The final block admits arbitrary positive weights with a one-sided
   check against its conditional expected lengths. -/
namespace TerminalEntropy
open Real Finset SuffixCredit
noncomputable section

def scale (r : ℝ) := r / (1+r) / log (1+r)
def price (r : ℝ) := log (1+r)
def charge (r : ℝ) := log (1+1/r) + log (1+r)/r

theorem scale_bounds {r : ℝ} (hr : 0 < r) : 0 < scale r ∧ scale r ≤ 1 := by
  have hl := log_pos (show (1:ℝ) < 1+r by linarith)
  unfold scale
  refine ⟨by positivity, (div_le_one hl).mpr ?_⟩
  have a := log_le_sub_one_of_pos (show 0 < (1+r)⁻¹ by positivity)
  rw [log_inv] at a
  have h : r/(1+r) = 1-(1+r)⁻¹ := by field_simp; ring
  linarith only [a,h]

theorem calibrated {r a x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (ha : charge r ≤ a) :
    B x (scale r) - a*x ≤ price r := by
  let z := scale r
  have hz : 0 < z := (scale_bounds hr).1
  have hz' : z * log (1+r) = r/(1+r) :=
    div_mul_cancel₀ _ (log_pos (show (1:ℝ) < 1+r by linarith)).ne'
  have h := tangent hx hz (mul_pos hr hz)
  rw [show r*z/z = r from mul_div_cancel_right₀ _ hz.ne',
      show z/(r*z) = 1/r by field_simp,
      show r*z/(z+r*z) = r/(1+r) by field_simp,
      show 1/(z+r*z) = log (1+r)/r by
        have e : (z+r*z)*log (1+r) = r := by
          have c := (eq_div_iff (show 1+r ≠ 0 by positivity)).mp hz'
          linarith only [c]
        field_simp
        linarith only [e]] at h
  unfold charge at ha
  change B x z - a*x ≤ log (1+r)
  linarith only [h,hz',mul_le_mul_of_nonneg_right ha hx]

theorem sum_price (x r a : ℕ → ℝ) (u : ℝ) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, 0 < r i) (ha : ∀ i, charge (r i) ≤ a i) (m : ℕ) :
    (∑ i ∈ range m, (B (x i) (tail x (fun j => scale (r j)) u (i+1)) - a i*x i))
      ≤ (∑ i ∈ range m, price (r i)) + credit u := by
  have h := sum_le_sum (s := range m) fun i _ => calibrated (hr i) (hx i) (ha i)
  have c := amortize x (fun j => scale (r j)) u hx
    (fun i => (scale_bounds (hr i)).1) (fun i => (scale_bounds (hr i)).2) m
  rw [sum_sub_distrib] at h ⊢
  linarith only [h,c,credit_nonneg (tail x (fun j => scale (r j)) u m)]

theorem final_scale (x z : ℕ → ℝ) (u : ℝ) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, z i ≤ 1)
    (m : ℕ) :
    tail x z u m ≤ max 1 (u - ∑ i ∈ range m, x i) := by
  induction m with
  | zero => simp [tail]
  | succ k ih =>
    rw [tail,SuffixCredit.next,sum_range_succ]
    refine max_le (max_le ((hz k).trans (le_max_left _ _))
      ((sub_le_self _ (hx k)).trans (le_max_left _ _))) ?_
    rcases le_max_iff.mp ih with h|h
    · exact ((sub_le_self _ (hx k)).trans h).trans (le_max_left _ _)
    rw [← sub_sub]
    exact (sub_le_sub h le_rfl).trans (le_max_right _ _)

def h (p q : ℝ) := (p+q)*log (p+q) - p*log p - q*log q

variable {V A : Type} [Fintype V] [Fintype A]

def deficit (s t : A → V) (p : V → ℝ) :=
  -(∑ i, p i*log (p i)) - ∑ a, h (p (s a)) (p (t a))

def value (s t : A → V) (w : V → ℝ) :=
  (∑ i, w i*log (w i)) + ∑ a, h (w (s a)) (w (t a))

theorem divide {p q W : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < W) :
    h (p/W) (q/W) = h p q / W := by
  unfold h
  rw [← add_div,log_div (by positivity) hw.ne',log_div hp.ne' hw.ne',log_div hq.ne' hw.ne']
  ring

theorem normalize (s t : A → V) (w : V → ℝ) {W : ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = W) (hp : 0 < W) :
    deficit s t (fun i => w i / W) = log W - value s t w / W := by
  have a (i : V) : w i / W * log (w i / W) = (w i*log (w i) - w i*log W)/W := by
    rw [log_div (hw i).ne' hp.ne']
    ring
  unfold deficit value
  simp_rw [a,divide (hw _) (hw _) hp]
  rw [← sum_div,← sum_div,sum_sub_distrib,← sum_mul,hs]
  field_simp
  ring

/-- A verifier only needs a lower bound on each log weight, an upper
bound for the final scale and a lower bound on the unnormalized value. -/
theorem terminal (s t : A → V) (w e p : V → ℝ) {W U L z b H G : ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = W) (hp : 0 < W)
    (hL : ∀ i, L*e i ≤ log (w i) - log U)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hd : 0 ≤ deficit s t (fun i => w i/W)) (hz : z ≤ b) (hb : 0 ≤ b)
    (hH : H ≤ value s t w)
    (hg : log W - log U + b*(log W-H/W) ≤ G) :
    (∑ i, p i*(L*e i-log (w i/W))) + z*deficit s t (fun i => w i/W) ≤ G := by
  have bound (i : V) : p i*(L*e i-log (w i/W)) ≤ p i*(log W-log U) := by
    rw [log_div (hw i).ne' hp.ne']
    exact mul_le_mul_of_nonneg_left (by linarith only [hL i]) (h0 i)
  have first := sum_le_sum (s := univ) fun i _ => bound i
  rw [← sum_mul,h1,one_mul] at first
  have second := mul_le_mul_of_nonneg_right hz hd
  have r : deficit s t (fun i => w i/W) ≤ log W-H/W := by
    rw [normalize s t w hw hs hp]
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_right hH hp.le)
  exact (add_le_add first (second.trans (mul_le_mul_of_nonneg_left r hb))).trans hg

end
end TerminalEntropy
#print axioms TerminalEntropy.sum_price
#print axioms TerminalEntropy.final_scale
#print axioms TerminalEntropy.terminal
~~~

## Computer-assisted bound with terminal entropy

**Result for independent verification.** For every acyclic unique-sink orientation of the n-cube and every start, the expected Random-Edge walk length E is at most (8/5)^n. This improves the previous computer-assisted (41/25)^n estimate in [the two-ended search](#a-two-ended-search-and-variable-suffix-weights). The calculation uses the [calibrated fees and terminal inequality](#calibrated-fees-and-a-terminal-block) above. This is a mathematical argument with finite computer checks. The [separate Lean submission](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/97ca49d780530c7925b7c9d797ff14b89ab0f3e1) at 97ca49d proves (1677/1000)^n with an asymptotic companion against #12. The new estimate does not settle subexponentiality.

I retain the attribution and CC BY-SA 4.0 license in the preceding sections, including [Darby Bailey's entropy method, desk #13139](https://github.com/darbybailey/left-to-solve-biology/blob/682cf893a0168a0fc5d4552d99e1d9ed4b342e22/notes/random-edge-auso-semismooth-fitness-landscape/darbybailey-1.md). For dimension four, [@joshbuva's #1067](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1067) reports the exact value 1207/216. The present calculation checks the required upper bound independently. The other small dimensions, the degree counts and the conditions on a partial order use the arguments credited earlier in this note.

### How the estimates fit

Write T = (8/5)^n. The first program checks dimensions zero through three by enumeration and computes all table entries used below by rational inequalities. The second program checks dimension four by a complete reverse search and dimensions five through eight by certifying terminal blocks. Dimensions nine through thirteen need only the table.

For n from 5 through 13, consider a nonsink start of degree s. Let F_d be the calibrated charges, rounded **up** to millionths. Set F_0 = 0. The outmap bijection gives exactly binomial(n,d) vertices of degree d. The incoming face of dimension n-s has the start as its unique sink. Every other vertex of that face precedes the start and cannot be reached. Its degree j within the face is at most its full degree, which is at most j+s. Thus in addition to F_s the following amount can be omitted from the total price,

    M_s = sum_{j=1}^{n-s} binomial(n-s,j) min_{j<=i<=j+s} F_i.

Here and below charges and savings are real numbers, with integers in the code standing for millionths. Suppose the terminal set J satisfies

    max_{j in J} e_j <= T,
    log(W/U) + b delta(mu) <= sum_{j in J} F_{d_j} - g.           (1)

If the start lies in J use the first test. Otherwise the terminal inequality above gives

    E <= 1 + (sum_d binomial(n,d) F_d - F_s - M_s - g + start(s))/L.

For n >= 9 take J to be the sink alone with W = U and g = 0. The first program checks the right side for every s using log enclosures from the atanh series. It uses the increasing dependence of h(X,r)+log(X/r) on X. In the higher rows, from n = 14 on, use the earlier 4 log(2) (7/5)^n / log(8/5) estimate. The two final scalar checks certify the tangent condition and the comparison at n = 14, after which the ratio decreases.

| n | L | g | Upper bound in the prefix case, rounded up | Reverse nodes | Longest block |
|---|---:|---:|---:|---:|---:|
| 4 | — | — | 5.587963 | 110710 | 16 |
| 5 | 0.68 | 2.410 | 10.480827 | 6085675 | 22 |
| 6 | 0.75 | 3.447 | 16.774177 | 177887469 | 25 |
| 7 | 0.75 | 3.815 | 26.839716 | 2257642222 | 30 |
| 8 | 0.70 | 2.630 | 42.945856 | 2487535 | 20 |

The column for n = 4 gives the direct bound. For n from 5 through 8 use a contradiction assumption E > T. Throughout these rows beta <= 0.56 and 1 <= r <= 9/4. If 1 + 0.70 n + max e_j < T, then the expected number of steps after the first step and before entering J is greater than 0.70 n. That number is at most n beta times the sum of x_i over the same part of the prefix. Consequently this sum exceeds 5/4 and we can use b = 1 in (1). Otherwise use b = 9/4. For safety the tests use T rounded down and the e_j rounded up.

### Why the traversal covers every walk

Restrict to the reachable set, which is closed under outgoing edges and contains the sink. For the full enumeration at n = 4 one can use the entire cube. Translate the sink to zero. Among reverse topological orders and all coordinate permutations take the lexicographically first sequence of triples

    (full outdegree, Hamming weight, binary vertex label).

The second program enumerates an initial part of each such sequence. Each new vertex has at least one neighbor already listed, since every nonsink has an outgoing edge. Its neighbors already listed are exactly its outgoing neighbors. This gives its full outdegree d and all the information to compute its expectation from one plus the average of their expectations.

The following pruning rules are necessary.

* At most one new coordinate can occur, by adjacency to the earlier set. If it does, use the lowest unused bit. Interchanging unused coordinates preserves all earlier triples and gives a smaller label otherwise. The mask of used coordinates therefore always consists of consecutive low bits.
* The entire face on the d outgoing axes, except the new vertex, must be present. This vertex is the unique source of that face, so every vertex in it is reachable from it. No other vertex on the incoming face can be present, since it would have a path to the new vertex. These source and sink facts follow from the face outmap bijection and acyclicity.
* A vertex can be moved earlier in the order past a consecutive sequence of nonneighbors. If any of those vertices has a larger triple, inserting the candidate immediately before it shortens the sequence lexicographically. The key in the program preserves the triple order. The test stops at the first neighbor encountered while scanning backward.

The frontier contains every unlisted neighbor of the listed vertices. Every visited node passes the peak test, even if the price test fails. Thus if the canonical reverse order exhausts the reachable set before a stopping certificate, the peak test already bounds the start. If this has not happened the canonical order always supplies an eligible next vertex. Hitting the depth limit without a certificate fails the whole run. No completion test on other partial sequences is required.

### Arithmetic and replay

The expectation numerators use denominator 10^9 and the average recurrence rounds up. For n = 4 the program checks every expectation against 6.5536 and records a maximum upper endpoint of 5.587962963. In the other rows each exponential is just a hint for a positive integer w_i. The actual certificate is

    log(w_i) - log(U) >= L e_i,     U = 2^20.

At the sink take w_i = U. Every other hint must pass an integer check against the upper approximation of e_i. The edges contributing to H below are counted once when their later endpoint in reverse order is added.

The fixed-point scale is S = 10^10. The function lower(x) returns an integer l with l <= S log x <= l + ERR for integer x >= U in the program. To see this, first consider unitlog(p,q) with 1 <= p/q <= 2. Use z=(p-q)/(p+q) <= 1/3. Sum 2 z^j/j at odd j through 35, rounding down the scaled powers and summands. Each power error is less than two units. Initially it is less than one, and the next error is bounded by 1 + 2/9 + 2/9 by expanding the multiplication by z squared. Each summand loses at most five units and the omitted series costs less than one unit. An allowance of 100 units per log suffices. Split x into 2^k and a mantissa in [1,2). Round the latter down on a grid of width 1/2^17, losing at most this width in log. Since k <= 62, ERR = 6401 + floor(S/2^17) covers these errors and the repeated log 2 terms.

The accumulator H is a lower bound, scaled by S, on sum w_i log w_i plus the internal sum of h(w_i,w_j). In every pair use lower on the sum of the weights and upper endpoints on the two subtracted terms. The test enough multiplies (1) by 4 times 10^6 S W to clear denominators, using the upper endpoint of log W and the lower endpoint of log U.

The program checks bounds on hints before conversion. Each weight is at most 2.1 times 10^17 and at most 33 can be present. Totals fit signed 64 bits. The expectation numerator never exceeds 33 times 10^9 and a vertex has at most eight neighbors. The pair, series and certificate products use signed 128 bits. For one explicit bound, all scaled log endpoints are below 45 S. A pair term used in H is between minus twice ERR times the sum of its weights and S log(2) times that sum. The sum of those weights across pairs is at most 8 W. Therefore H lies between zero and 51 S W, since each weight is at least U. Each side of the final comparison has absolute value below 10^38, using W <= 33 times 2.1 times 10^17 and all charges below 1.14 per vertex.

Save the three blocks below in one directory. Use Python 3.10 or later with assertions enabled, and a compiler supporting signed 128-bit integers. Do not use fast-math. On systems with math functions in the default runtime omit -lm. Require zero exit status from every run. The commands assume UTF-8 logs.

    python -I termTables.py > termTables.log
    clang -O3 -std=c11 strict160.c -o strict160 -lm
    ./strict160 > strict160.log
    python -I audit160.py

The last program checks table transfer, log grid endpoints and an independently written traversal through nine vertices in dimensions 5 through 8. It directly recomputes the Shannon entropy expression on stopped nodes there. In dimension 4 it runs to completion with exact expectations and finds 1207/216. This is supplementary. The full traversal in dimensions 5 through 8 is the C program. Neither traversal is a kernel proof.

#### termTables.py

~~~python
"""Build the finite tables using only rational comparisons and integer arithmetic."""
from math import comb
from fractions import Fraction as Q
if not __debug__: raise RuntimeError('run with assertions')
def logbounds(x):
    # Rational atanh series with explicit geometric remainder after 20 terms.
    def unit(v):
        a=(v-1)/(v+1)
        assert 0<=a<=Q(1,3)
        low=2*sum(a**i/i for i in range(1,40,2))
        return low,low+2*a**41/(41*(1-a*a))
    x=Q(x); assert x>0
    k=0
    while x>=2: x/=2;k+=1
    while x<1: x*=2;k-=1
    l,h=unit(x); L,H=unit(Q(2))
    return l+min(k*L,k*H),h+max(k*L,k*H)
def lo(x):return logbounds(x)[0]
def hi(x):return logbounds(x)[1]

def ceil(x):return -(-x//1)
def fees(n,L):
    # t is shared on the prefix, except at the start.
    lam=Q(L,1000); t=Q({680:507,750:472,700:497}[L],1000)
    assert 1-hi(t)-lam>0
    beta=t*lo(1+1/t)
    assert t*hi(1+1/t)<=Q(56,100)
    a=lo(1+t)+beta*(1-hi(t)-lam)
    out=[0]
    for d in range(1,n+1):
        l,h=0,3*10**10
        def fits(m):
            r=Q(m,10**10)
            return hi(1+1/r)+hi(1+r)/r<=a*d
        while l+1<h:
            m=(l+h)//2
            if fits(m):h=m
            else:l=m
        assert fits(h)
        out.append(ceil(10**6*hi(1+Q(h,10**10))))
    return out
def price(s):
    t=Q([0,575,925,725,600,500][min(5,s)],1000)
    r=[0,Q(1),Q(2),Q(11,5),Q(9,4)][min(4,s)]
    b=t*lo(1+1/t);B=t*hi(1+1/t)
    c=lo(1+t)+b*(1-hi(t))
    X=Q(ceil(10**9/(s*b)),10**9)
    assert c>0
    return ((r+X)*hi(1+X/r)-X*lo(X/r)+hi(X/r)
            +(1+r)*hi(r)-2*(r-1)-c/B)
def row(n,L,g):
    lam=Q(L,1000);F=fees(n,L)
    total=sum(comb(n,d)*F[d] for d in range(1,n+1))
    def bound(s):
        missing=sum(comb(n-s,j)*min(F[j:j+s+1]) for j in range(1,n-s+1))
        return 1+(Q(total-F[s]-missing-g,10**6)+price(s))/lam
    upper,s=max((bound(s),s) for s in range(1,n+1))
    T=Q(8,5)**n
    print(n,L,g,int(T*10**6),F,'worst',s,'upper',ceil(10**6*upper),flush=True)
    assert upper<T
row(5,680,2410000)
row(6,750,3447000)
row(7,750,3815000)
row(8,700,2630000)
for n in range(9,14):row(n,700,0)
assert hi(Q(13,20))+Q(5,13)<0
assert 4*hi(2)<lo(Q(8,5))*Q(8,7)**14
from itertools import product
from math import comb

if not __debug__: raise RuntimeError('assertions required')

def face_list(n):
    # Each coordinate is either free, fixed at zero, or fixed at one.
    for face in product((None, 0, 1), repeat=n):
        yield {v for v in range(1 << n)
               if all(b is None or b == ((v >> j) & 1)
                      for j, b in enumerate(face))}

def orientations(n):
    V = range(1 << n)
    faces = list(face_list(n))
    edges = [(v, v ^ (1 << i)) for v in V for i in range(n)
             if v < (v ^ (1 << i))]
    for mask in range(1 << len(edges)):
        out = [set() for _ in V]
        for j, (u, v) in enumerate(edges):
            if (mask >> j) & 1:
                u, v = v, u
            out[u].add(v)
        if not all(sum(not (out[u] & face) for u in face) == 1
                   for face in faces):
            continue
        # Remove a sink of the remaining graph. A cycle prevents completion.
        todo = set(V)
        reverse = []
        while todo:
            u = next((w for w in sorted(todo) if not (out[w] & todo)), None)
            if u is None:
                break
            todo.remove(u)
            reverse.append(u)
        if not todo:
            yield mask, out, reverse


def expectation(out, reverse, charges):
    values = {}
    for u in reverse:
        values[u] = charges[u]
        if out[u]:
            values[u] += sum(values[w] for w in out[u]) / len(out[u])
    return values

for n in range(4):
    vals=[max(expectation(out,rev,[Q(bool(r)) for r in out]).values())
          for _,out,rev in orientations(n)]
    assert len(vals)==[1,2,12,728][n]
    print("dimension",n,"orientations",len(vals),"worst",max(vals))
    assert max(vals)<=Q(8,5)**n
print("PASS")
~~~

#### strict160.c

~~~c
/* Terminal suffix certificate. Clang -O3 -std=c11 terminal.c -lm
   No fast-math. exp supplies candidates, checked with integer inequalities. */
extern int printf(const char *, ...);
extern int fflush(void *);
extern void exit(int);
extern double exp(double);
#define CHECK(c) do{if(!(c)){printf("failed at line %d\n",__LINE__);exit(1);}}while(0)
typedef long long I;
typedef unsigned long long Mask;
typedef __int128 Z;
#define B(i) (1ULL<<((i)&63))
#define S 10000000000LL
#define UNIT 1048576LL
#define GRID 17
#define M (1<<GRID)
#define ACC 1000000000LL
#define LIM 34
#define NN 256
#define CH 4

static I table[M],ln2;
static I unitlog(I p,I q){
    I z=S*(p-q)/(p+q),v=0,a=z;
    for(int j=1;j<36;j+=2){
        v+=2*a/j;
        a=(Z)a*z*z/((Z)S*S);
    }
    return v;
}
static I lower(I x){
    CHECK(x>=UNIT);
    int k=63-__builtin_clzll(x);
    return k*ln2+table[(x>>(k-GRID))-M];
}
#define ERR (6401+S/M)
static I w[NN],e[NN],lw[NN],rootlog;
static int n,N,L,price[9],need,threshold;
static int raw[NN],ord[NN],used[NN],v[LIM],key[LIM];
static Mask adj[NN][CH];
static I calls[LIM],done[LIM],total,largest;
static int enough(I fee,I W,Z H,I peak){
    CHECK(peak < 1000LL*threshold);
    /* z_m <= 1 when E > threshold/10^6 and peak + 1 + .70 n is small.
       Otherwise use z_m <= 9/4. */
    int b=(peak+ACC+700000000LL*n<1000LL*threshold)?4:9;
    I hi=lower(W)+ERR;
    return (Z)4*(fee-need)*S*W >=
        1000000*((Z)4*(hi-rootlog)*W+b*((Z)hi*W-H));
}
static void visit(int h,int axes,const Mask front[CH],I fee,I W,Z H,I peak){
    calls[h]++;total++;
    if(total%100000000==0){printf("progress n=%d calls=%lld\n",n,total);fflush(0);}
    if(n==4){
        if(peak>largest)largest=peak;
        CHECK(peak<=6553600000LL);
        if(h==16){done[h]++;return;}
    }else if(enough(fee,W,H,peak)){done[h]++;return;}
    CHECK(h<LIM-1);
    for(int k=0;k<(N+63)/64;k++){
        for(Mask can=front[k];can;can&=can-1){
            int i=64*k+__builtin_ctzll(can),a=raw[i];
            if(a>=2*(axes+1))continue;
            int b=0;I sum=0;
            for(int j=1;j<N;j*=2)if(used[a^j]){b|=j;sum+=e[a^j];}
            int d=__builtin_popcount(b);
            CHECK(d);
            if((1<<d)>h+1)continue;
            int ok=1;
            key[h]=d*NN+i;
            for(int j=h-1;j>=1 && __builtin_popcount(v[j]^a)!=1;j--)
                if(key[h]<key[j]){ok=0;break;}
            if(!ok)continue;
            for(int x=b;x;x=(x-1)&b)if(!used[a^x]){ok=0;break;}
            if(!ok)continue;
            for(int j=0;j<h;j++)if(!((v[j]^a)&b)){ok=0;break;}
            if(!ok)continue;

            e[a]=ACC+(sum+d-1)/d;
            Z inc=0;
            if(n>4){
                double hint=UNIT*1.00004*exp((double)(L*e[a])/(1000.0*ACC));
                CHECK(hint>0 && hint<2.0e17);
                w[a]=(I)hint+1;
                CHECK(w[a]<=210000000000000000LL);
                lw[a]=lower(w[a]);
                CHECK((Z)(lw[a]-rootlog-ERR)*1000*ACC>=(Z)S*L*e[a]);
                inc=(Z)w[a]*lw[a];
                for(int t=b;t;t&=t-1){
                    int y=a^(t&-t);I l=w[y]+w[a];
                    inc+=(Z)l*lower(l)-(Z)w[a]*(lw[a]+ERR)-(Z)w[y]*(lw[y]+ERR);
                }
            }
            used[a]=1;v[h]=a;
            Mask fr[CH]={0};
            for(int j=0;j<(N+63)/64;j++)fr[j]=front[j]|adj[i][j];
            fr[k]&=~B(i);
            for(int j=0;j<h;j++){int r=ord[v[j]];fr[r/64]&=~B(r);}
            visit(h+1,axes|a,fr,fee+price[d],W+w[a],H+inc,peak>e[a]?peak:e[a]);
            used[a]=0;
        }
    }
}
static void run(int dim,int lambda,int goal,int bound,const int *fees){
    n=dim;N=1<<n;L=lambda;need=goal;threshold=bound;
    for(int j=0;j<=n;j++)price[j]=fees[j];
    for(int j=0;j<LIM;j++)calls[j]=done[j]=0;
    total=largest=0;int z=0;
    for(int j=0;j<=n;j++)for(int a=0;a<N;a++)if(__builtin_popcount(a)==j){ord[a]=z;raw[z++]=a;}
    for(int i=0;i<N;i++){
        w[i]=0;
        for(int j=0;j<CH;j++)adj[i][j]=0;
        for(int j=1;j<N;j*=2){int r=ord[raw[i]^j];adj[i][r/64]|=B(r);}
    }
    used[0]=1;w[0]=UNIT;e[0]=0;lw[0]=rootlog=lower(UNIT);
    printf("checking n=%d lambda=%d need=%d bound=%d\n",n,L,need,threshold);fflush(0);
    visit(1,0,adj[0],0,UNIT,(Z)UNIT*rootlog,0);
    for(int j=1;j<LIM;j++)if(calls[j])printf("size=%d calls=%lld stop=%lld\n",j,calls[j],done[j]);
    printf("PASS n=%d total=%lld max4=%lld\n",n,total,largest);fflush(0);
}
int main(void){
    ln2=unitlog(2,1);
    for(int i=0;i<M;i++)table[i]=unitlog(M+i,M);
    run(4,0,0,6553600,(int[]){0,0,0,0,0});
    run(5,680,2410000,10485760,(int[]){0, 1089867, 399558, 151818, 57966, 22148});
    run(6,750,3447000,16777216,(int[]){0, 1136872, 431688, 170254, 67518, 26799, 10638});
    run(7,750,3815000,26843545,(int[]){0, 1136872, 431688, 170254, 67518, 26799, 10638, 4223});
    run(8,700,2630000,42949672,(int[]){0, 1103187, 408568, 156922, 60574, 23400, 9041, 3493, 1350});
    return 0;
}
~~~

#### audit160.py

~~~python
"""Independent small-case and arithmetic checks for the terminal search.
Run after the C and Python replays. No packages needed.  This does not
replace the complete traversal. Python 3.10+, assertions enabled.
"""
from pathlib import Path
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import exp, log, ceil
from functools import lru_cache
from collections import Counter
if not __debug__: raise RuntimeError('enable assertions')
root=Path(__file__).resolve().parent
def read(name):return (root/name).read_text(encoding='utf-8-sig')
code=read('strict160.c')
tab=read('termTables.log')
trace=read('strict160.log')
params={}
for line in tab.splitlines()[:4]:
    n,L,g,T,F=(*line.split()[:4],line.split('[')[1].split(']')[0])
    assert f'run({n},{L},{g},{T},(int[]){{{F}}})' in code
    params[int(n)]=(int(L),int(g),int(T),list(map(int,F.split(','))))
assert tab.strip().endswith('PASS')
getcontext().prec=48
S=10**10; G=2**17; U=2**20; EPS=6401+S//G
def low(p,q):
    a=z=S*(p-q)//(p+q)
    b=0
    for j in range(1,36,2):
        b+=2*a//j
        a=a*z*z//(S*S)
    return b
D2=low(2,1)
assert 0<=S*D(2).ln()-D2<=100
grid=[low(G+i,G) for i in range(G)]
for i,v in enumerate(grid):
    assert 0 <= S*(D(G+i)/G).ln()-v <= 100
    assert S*(D(G+i+1)/G).ln()-v+6300 <= EPS
print('log grid, both endpoints and powers of two checked',flush=True)
def ll(k):
    b=k.bit_length()-1
    return b*D2+grid[(k>>(b-17))-G]
records={}
for line in trace.splitlines():
    if line.startswith('checking'):
        dim=int(line.split()[1].split('=')[1]);records[dim]={}
    if line.startswith('size='):
        k,v,s=[int(i.split('=')[1]) for i in line.split()]
        records[dim][k]=(v,s)
    if line.startswith('PASS n='):
        assert int(line.split()[2].split('=')[1])==sum(v for v,s in records[dim].values())
        assert v==s
assert set(records)==set(range(4,9)) and trace.count('PASS n=')==5

def replay(n):
    seen=Counter();stops=Counter();peak=Q(0)
    if n!=4:L,g,T,F=params[n]
    bits=[1<<i for i in range(n)]
    floor=16 if n==4 else 9
    def rank(v):return (v.bit_count(),v)
    def neighbors(a):return [a^b for b in bits]
    prior=[]; costs={}; sw={}; expected={}
    @lru_cache(None)
    def price(u):
        a=int(U*1.00004*exp(L*u/10**12))+1 if u else U
        assert not u or (ll(a)-ll(U)-EPS)*10**12>=S*L*u
        return a
    def rec(axes):
        nonlocal peak
        k=len(prior);seen[k]+=1
        if n==4:
            peak=max(peak,expected[prior[-1]])
            if k==16:stops[k]+=1;return
        else:
            assert max(sw.values())<1000*T
            weights={v:price(sw[v]) for v in prior}
            W=sum(weights.values()); fee=sum(F[costs[v]] for v in prior)
            H=sum(a*ll(a) for a in weights.values())
            edge=[]
            for v in prior:
                for j in bits:
                    u=v^j
                    if u>v and u in weights:
                        a,b=weights[u],weights[v]
                        edge.append((a,b))
                        H+=(a+b)*ll(a+b)-a*(ll(a)+EPS)-b*(ll(b)+EPS)
            b=4 if max(sw.values())+10**9+n*700000000<1000*T else 9
            if max(sw.values())<1000*T and 4*(fee-g)*S*W >= 10**6*(4*(ll(W)+EPS-ll(U))*W+b*((ll(W)+EPS)*W-H)):
                stops[k]+=1
                # Cross-check each accepted suffix with direct Shannon entropy.
                m=sum((a/W)*log(W/a) for a in weights.values())
                internal=sum(a*log(1+y/a)+y*log(1+a/y) for a,y in edge)/W
                first=max(L/1000*float(expected[v])+log(W/a) for v,a in weights.items())
                assert first+b/4*(m-internal)<=(fee-g)/10**6+1e-10
                return
        if k>=floor:return
        possible={v for a in prior for v in neighbors(a)}-expected.keys()
        for v in possible:
            if v.bit_length()>axes+1:continue
            out=[u for u in neighbors(v) if u in expected]
            d=len(out)
            last=max(prior.index(w) for w in out)
            if any((d,rank(v))<(costs[w],rank(w)) for w in prior[last+1:]):continue
            f={v}
            for u in out:f|={x^(u^v) for x in f}
            if not (f-{v})<=expected.keys():continue
            if any(all((x^(v))&(v^w)==0 for w in out) for x in prior):continue
            costs[v]=d;expected[v]=1+sum(expected[w] for w in out)/d
            sw[v]=10**9+ceil(Q(sum(sw[w] for w in out),d))
            assert expected[v]<=Q(sw[v],10**9)
            prior.append(v);rec(max(axes,v.bit_length()));prior.pop()
            del expected[v],costs[v],sw[v]
    prior.append(0);costs[0]=sw[0]=0;expected[0]=Q(0)
    rec(0)
    for h in range(1,floor+1):assert records[n][h]==(seen[h],stops[h]),(h,n)
    if n==4:assert peak==Q(1207,216)
    print(n,'checked through',floor,'states',sum(seen.values()),'stopped',sum(stops.values()),'peak4',peak,flush=True)
for n in range(4,9):replay(n)
print('PASS')
~~~

## A Lean bridge from the cube to terminal entropy

This addition formalizes the reduction behind the [(8/5)^n calculation](#computer-assisted-bound-with-terminal-entropy). It works on the actual AUSO of [proposed statement #12](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/12/commits/60baa7061e77abb1676c47226794c9710334fd8f). The proof continues the credited entropy argument of [Darby Bailey, desk #13139](https://github.com/darbybailey/left-to-solve-biology/blob/682cf893a0168a0fc5d4552d99e1d9ed4b342e22/notes/random-edge-auso-semismooth-fitness-landscape/darbybailey-1.md), under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). I retain that license and the earlier credits. The formalization here is by @jamesl34j.

### What the theorem checks

`BlockBridge.cube_bound` takes a forward prefix v(0), ..., v(m) and a weight vector w on the cube, positive exactly on the closed terminal block. The prefix and block together must contain every successor of a prefix vertex. Every prefix vertex after the start needs an earlier predecessor. The order outside this subgraph plays no role.

* `of_cut` constructs the sequence of remaining masses. `exists_balance` constructs the outgoing flow from local incoming sums. `of_balance` proves conservation against every test function vanishing on the block.
* Write gap(f) for the unnormalized entropy of f minus its internal edge sum. `cube_gap` uses the entropy theorem of #696. When we delete a vertex of mass p leaving mass U, the change in gap equals h(p,U) minus the sum of h on its outgoing edges. Weight these identities by the nondecreasing P values. The intermediate gaps have favorable signs and the surviving gap has coefficient z at the last prefix vertex. This is `ledger`.
* `per_sender` applies the log tangent on each outgoing edge. The test function L E(u) minus log f(0,u) incorporates the walk recurrence and log transport in one step. `core` combines these inequalities, and `priced` applies the calibrated fees. The block estimate uses the full cube with zero weights off the block. An edge with a zero endpoint contributes zero.
* `scale_from_peak` proves the choice of b under the contradiction hypothesis E > T. For the small search take K = 0.56 n. If b = 1 and r <= 9/4 then K(r-b) <= 0.70 n. Taking b >= r always works. The C program tests the available cases. `cap` uses H as a lower bound for the unnormalized block value, C as the common weight unit and G as the terminal allowance.

In particular, the theorem assumes no supplied walk probabilities, suffix entropy inequalities or entry distribution. It still needs the ordered cut, positive scalar parameters and the explicit inequalities in its statement. To get the numerical result, the degree count and exclusions must pay for the budget, and the search must supply the cut and bounds or handle a start inside the block. The enumeration, coverage and numerical checks in the replay programs remain outside this Lean theorem. The fully formal uniform bound in #696 at 6fe7993 is (167/100)^n.

### How to build BlockBridge

Use Lean 4.33.1 and the pinned Mathlib of #696. Compile the statement from #12 at the linked commit. Save [the single proof file at 6fe7993](https://github.com/jamesl34j/left-to-solve-biology/blob/6fe799307bc661dd96d0b8bd436fd67489ce1bbd/proofs/random-edge-auso-semismooth-fitness-landscape.lean) as EdgeDegree.lean. Save the earlier blocks from this note as SuffixCredit.lean, SuffixMixture.lean and TerminalEntropy.lean. With the current folder on LEAN_PATH, compile each of those four files to the corresponding olean before this one. I used `lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o BlockBridge.olean BlockBridge.lean`. All four axiom checks below reported only propext, Classical.choice and Quot.sound.

~~~lean
import EdgeDegree
import SuffixMixture
import TerminalEntropy

/- Replacing the rest of a topological order by a terminal distribution.
   The potential is the difference between entropy and the internal edge
   sum, both in unnormalized units. -/
namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} [Fintype V]

def lump (x : ℝ) := x*log x

def incident (A : V → Finset V) (f : V → ℝ) (v : V) :=
  ∑ u ∈ A v, h (f v) (f u)

def gap (A : V → Finset V) (f : V → ℝ) :=
  lump (∑ v, f v) - (∑ v, lump (f v)) - ∑ v, incident A f v

open Bio.RandomEdgeAUSO MetricWalk SuffixAUSO in
theorem cube_gap {n : ℕ} (O : AUSO n) (f : Cube n → ℝ) (hf : ∀ v, 0 ≤ f v) :
    0 ≤ gap (nextSet O) f := by
  have e (v : Cube n) : incident (nextSet O) f v = SuffixAUSO.oriented O.orient f v := by
    unfold incident nextSet
    rw [sum_image (fun _ _ _ _ he => flipAt_inj _ he)]
    unfold outIdx
    rw [sum_filter]
    rfl
  unfold gap
  simp_rw [e]
  rw [SuffixAUSO.cube_sum n O.orient f O.consistent]
  exact sub_nonneg.mpr (EdgeEntropy.cube_entropy n f hf)

theorem homogeneous (A : V → Finset V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (r : ℝ) (hr : 0 < r) : gap A (fun v => r*f v) = r*gap A f := by
  have one (x : ℝ) : lump (r*x) = r*lump x + r*x*log r := by
    by_cases he : x = 0
    · simp [he,lump]
    unfold lump
    rw [log_mul hr.ne' he]
    ring
  have e (v u : V) : h (r*f v) (r*f u) = r*h (f v) (f u) := by
    rcases (hf u).eq_or_lt with a|a
    · simp [← a,h]
    exact SuffixMixture.scale (hf v) a hr
  have two (v : V) : incident A (fun u => r*f u) v = r*incident A f v := by
    unfold incident
    rw [mul_sum]
    exact sum_congr rfl fun u _ => e v u
  unfold gap
  simp_rw [two,one]
  rw [← mul_sum,one,sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,← mul_sum]
  ring

theorem change {A : V → Finset V} (u : V) (f g : V → ℝ)
    (zero : g u = 0) (same : ∀ v, v ≠ u → g v = f v)
    (past : ∀ v, u ∈ A v → f v = 0) :
    gap A f - gap A g = h (f u) (∑ v, g v) - incident A f u := by
  classical
  have row (v : V) (hv : v ≠ u) : incident A f v = incident A g v := by
    apply sum_congr rfl
    intro w hw
    rw [same v hv]
    by_cases a : w = u
    · subst w
      simp [past v hw,h]
    rw [same w a]
  have inc : incident A g u = 0 := by simp [incident,zero,h]
  have linear (R : ℝ → ℝ) (hR : R 0 = 0) :
      ∑ v, R (f v) = R (f u) + ∑ v, R (g v) := by
    rw [← sum_erase_add _ _ (mem_univ u), ← sum_erase_add _ (fun v => R (g v)) (mem_univ u),
      zero,hR,add_zero,add_comm]
    congr 1
    exact sum_congr rfl fun v hv => by rw [same v (mem_erase.mp hv).1]
  have edge : ∑ v, incident A f v = incident A f u + ∑ v, incident A g v := by
    rw [← sum_erase_add _ _ (mem_univ u),← sum_erase_add _ (incident A g) (mem_univ u),
      inc,add_zero,add_comm]
    congr 1
    exact sum_congr rfl fun v hv => row v (mem_erase.mp hv).1
  unfold gap
  rw [linear (fun x => x) rfl,linear lump (by simp [lump]),edge]
  unfold h lump
  ring

end
end BlockBridge

namespace BlockBridge
open Real Set SuffixMixture
noncomputable section

def beta (x : ℝ) := x * (log (1+x)-log x)
def intercept (t : ℝ) := log (1+t)+beta t*(1-log t)

theorem beta_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt beta (log (1+x)-log x-1/(1+x)) x := by
  have a := hasDerivAt_id' x
  have g := a.mul (((a.const_add 1).log (by dsimp; positivity : 1+x ≠ 0)).sub
    (hasDerivAt_log hx.ne'))
  apply HasDerivAt.congr_deriv g
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem beta_mono : MonotoneOn beta (Ioi 0) := by
  have hd : DifferentiableOn ℝ beta (Ioi 0) := fun x hx =>
    (beta_deriv hx).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hd.continuousOn (hd.mono interior_subset) ?_
  intro x hx
  have hy : 0 < x := interior_subset hx
  rw [(beta_deriv hy).deriv]
  have q := log_le_sub_one_of_pos (show 0 < x/(1+x) by positivity)
  rw [log_div hy.ne' (by positivity)] at q
  have h : x/(1+x) - 1 = -(1/(1+x)) := by field_simp; ring
  linarith only [q,h]

def error (t x : ℝ) := h 1 x - beta t*log x

theorem err_deriv (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (error t) ((beta x-beta t)/x) x := by
  have i := hasDerivAt_id' x
  have a := i.const_add 1
  have l := hasDerivAt_log hx.ne'
  have H := ((((a.mul (a.log (by dsimp; positivity : 1+x ≠ 0))).sub_const
    (1*log 1))).sub (i.mul l)).sub (l.const_mul (beta t))
  apply HasDerivAt.congr_deriv H
  unfold beta
  field_simp
  ring

theorem support {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    intercept t + beta t*log x ≤ h 1 x := by
  have eq : error t t = intercept t := by
    simp only [error,intercept,h,log_one,beta]
    ring
  rw [← le_sub_iff_add_le,← eq]
  change error t t ≤ error t x
  rcases le_total t x with e|e
  · have hd : DifferentiableOn ℝ (error t) (Ici t) :=
      fun _ hy => (err_deriv t (ht.trans_le hy)).differentiableAt.differentiableWithinAt
    have mon : MonotoneOn (error t) (Ici t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuousOn (hd.mono interior_subset) ?_
      intro y hy
      have hty : t ≤ y := interior_subset hy
      have hp := ht.trans_le hty
      rw [(err_deriv t hp).deriv]
      exact div_nonneg (sub_nonneg.mpr (beta_mono ht hp hty)) hp.le
    exact mon (mem_Ici.mpr le_rfl) (mem_Ici.mpr e) e
  have hd : DifferentiableOn ℝ (error t) (Ioc 0 t) :=
    fun _ hy => (err_deriv t hy.1).differentiableAt.differentiableWithinAt
  have ant : AntitoneOn (error t) (Ioc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro y hy
    have hty : y ∈ Ioc (0:ℝ) t := interior_subset hy
    rw [(err_deriv t hty.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (beta_mono hty.1 ht hty.2)) hty.1.le
  exact ant ⟨hx,e⟩ ⟨ht,le_rfl⟩ e

theorem edge {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    a*(intercept t + beta t*(log b-log a)) ≤ h a b := by
  have z := mul_le_mul_of_nonneg_left (support ht (div_pos hb ha)) ha.le
  rw [log_div hb.ne' ha.ne'] at z
  have d := SuffixMixture.scale (show (0:ℝ) ≤ 1 by norm_num) (div_pos hb ha) ha
  rw [mul_one,mul_div_cancel₀ _ ha.ne'] at d
  exact z.trans_eq d.symm

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section
variable {V : Type} [Fintype V] {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}

/-- A forward sweep of m vertices. f i is the auxiliary mass remaining
at stage i. The outgoing neighbors of v i all still have positive mass. -/
structure Sweep (A : V → Finset V) (v : ℕ → V) (m : ℕ) (x z : ℕ → ℝ)
    (f : ℕ → V → ℝ) : Prop where
  good : Good x z
  init : ∑ u, f 0 u = 1
  nn : ∀ i ≤ m, ∀ u, 0 ≤ f i u
  sender : ∀ i < m, f i (v i) = p x z i
  live : ∀ i < m, 0 < f i (v i)
  future : ∀ i < m, ∀ u ∈ A (v i), 0 < f i u
  drop : ∀ i < m, f (i+1) (v i) = 0
  keep : ∀ i < m, ∀ u, u ≠ v i → f (i+1) u = f i u
  past : ∀ i < m, ∀ u, v i ∈ A u → f i u = 0

theorem mass_left (s : Sweep A v m x z f) :
    ∀ i ≤ m, ∑ u, f i u = U x z i := by
  classical
  intro i hi
  induction i with
  | zero => exact s.init
  | succ i ih =>
    have c := ih (by omega)
    rw [← sum_erase_add _ _ (mem_univ (v i)),s.sender i hi] at c
    rw [← sum_erase_add _ _ (mem_univ (v i)),s.drop i hi,add_zero]
    rw [sum_congr rfl (fun u hu => s.keep i hi u (mem_erase.mp hu).1)]
    linarith only [c,SuffixMixture.unit s.good i]

theorem unchanged (s : Sweep A v m x z f) {i : ℕ} (hi : i ≤ m)
    (u : V) (hp : 0 < f i u) : f i u = f 0 u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hn : u ≠ v i := by
      intro e
      rw [e,s.drop i hi] at hp
      exact lt_irrefl _ hp
    rw [s.keep i hi u hn] at hp ⊢
    exact ih (by omega) hp

theorem weighted (g : Good x z) (i : ℕ) : P x z (i+1) * p x z i = x i := by
  have hp := survival g i
  have hd := SuffixMixture.den g i
  rw [P,p]
  field_simp

theorem ledger (s : Sweep A v m x z f)
    (cube : ∀ w : V → ℝ, (∀ u, 0 ≤ w u) → 0 ≤ gap A w) :
    (∑ i ∈ range m, P x z (i+1)*incident A (f i) (v i)) ≤
      (∑ i ∈ range m, h (x i) (z i)) + P x z m*gap A (f m) := by
  let J := fun i => P x z i * gap A (f i)
  have step (i : ℕ) (hi : i ∈ range m) :
      P x z (i+1)*incident A (f i) (v i) ≤ h (x i) (z i) + (J (i+1)-J i) := by
    have hi' := mem_range.mp hi
    have g := s.good
    have k := change (v i) (f i) (f (i+1)) (s.drop i hi') (s.keep i hi') (s.past i hi')
    rw [s.sender i hi',mass_left s (i+1) hi'] at k
    have e := SuffixMixture.scale (show 0 ≤ p x z i by
      rw [← s.sender i hi']; exact (s.live i hi').le) (survival g (i+1))
      (show 0 < P x z (i+1) from div_pos (SuffixMixture.den g i) (survival g i))
    rw [weighted g,residual g] at e
    have d : 0 ≤ P x z (i+1) - P x z i :=
      nonneg_of_mul_nonneg_left (SuffixMixture.nonneg g i) (survival g i)
    unfold J
    linarith only [e,congrArg (fun a => P x z (i+1)*a) k,
      mul_nonneg d (cube _ (s.nn i hi'.le))]
  have a := sum_le_sum step
  rw [sum_add_distrib,sum_range_sub] at a
  unfold J at a
  rw [show P x z 0 = 0 by rfl,zero_mul,sub_zero] at a
  exact a

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} [Fintype V] {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}

def jump (A : V → Finset V) (F : V → ℝ) (a : V) :=
  ∑ b ∈ A a, (F a - F b)

theorem beta_positive (t : ℝ) (ht : 0 < t) : 0 < beta t :=
  mul_pos ht (sub_pos.mpr (log_lt_log ht (by linarith)))

/-- The balance test uses only functions zero on the terminal set. -/
def Conserves (A : V → Finset V) (v : ℕ → V) (m : ℕ) (q : ℕ → ℝ) (mu : V → ℝ) :=
  ∀ F : V → ℝ, (∀ u, 0 < mu u → F u = 0) →
    ∑ i ∈ range m, q i * jump A F (v i) = F (v 0)

theorem transport (s : Sweep A v m x z f) (hm : 0 < m) (q : ℕ → ℝ)
    (hq : ∀ i < m, 0 ≤ q i) (flow : Conserves A v m q (f m))
    (F : V → ℝ) (B : ℝ) (ends : ∀ u, 0 < f m u → F u ≤ B) :
    F (v 0) - B ≤ ∑ i ∈ range m, q i * jump A F (v i) := by
  let G := fun u => if 0 < f m u then 0 else F u - B
  have ht (i : ℕ) (hi : i < m) : G (v i) = F (v i) - B := by
    have h : ¬0 < f m (v i) := by
      intro h
      have persist : ∀ j ≤ m, 0 < f j (v i) → i < j → False := by
        intro j hj hpos
        induction j with
        | zero => omega
        | succ j ih =>
          intro lt
          have ne : v i ≠ v j := by
            intro eq
            rw [eq,s.drop j hj] at hpos
            exact lt_irrefl _ hpos
          have hne : i ≠ j := fun e => ne (congrArg v e)
          rw [s.keep j hj _ ne] at hpos
          exact ih (by omega) hpos (by omega)
      exact persist m le_rfl h hi
    exact if_neg h
  rw [← ht 0 hm,← flow G (fun _ h => if_pos h)]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hq i (mem_range.mp hi))
  refine sum_le_sum fun u _ => ?_
  rw [ht i (mem_range.mp hi)]
  unfold G
  split
  next h => linarith only [ends u h]
  linarith

theorem per_sender (s : Sweep A v m x z f) (i : ℕ) (hi : i < m)
    (E : V → ℝ) (bell : jump A E (v i) = (A (v i)).card)
    (L r : ℝ) (hr : 0 < r) :
    (intercept r - L*beta r)*(A (v i)).card*x i +
      (beta r*x i)*jump A (fun u => L*E u-log (f 0 u)) (v i) ≤
      P x z (i+1)*incident A (f i) (v i) := by
  let a := v i
  have z0 := s.live i hi
  have main (u : V) (hu : u ∈ A a) :
      intercept r*x i +
        (beta r*x i)*((L*E a-log (f 0 a))-(L*E u-log (f 0 u))) ≤
      P x z (i+1)*h (f i a) (f i u) + (beta r*x i*L)*(E a-E u) := by
    have h := edge hr z0 (s.future i hi u hu)
    have k := mul_le_mul_of_nonneg_left h
      (show 0 ≤ P x z (i+1) from (div_pos (SuffixMixture.den s.good i) (survival s.good i)).le)
    rw [← mul_assoc,show P x z (i+1)*f i (v i) = x i by
      rw [s.sender i hi,weighted s.good]] at k
    rw [← unchanged s hi.le a z0, ← unchanged s hi.le u (s.future i hi u hu)]
    unfold a
    linarith only [k]
  have all := sum_le_sum main
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at all
  unfold a at all
  unfold jump at bell ⊢
  unfold incident
  rw [bell] at all
  linarith only [all]

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} [Fintype V] {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}

def bill (A : V → Finset V) (v : ℕ → V) (t : ℕ → ℝ) (L : ℝ) (i : ℕ) :=
  (intercept (t i) - L*beta (t i))*(A (v i)).card

theorem core (s : Sweep A v (m+1) x z f)
    (cube : ∀ w : V → ℝ, (∀ u, 0 ≤ w u) → 0 ≤ gap A w)
    (E : V → ℝ) (bell : ∀ i < m+1, jump A E (v i) = (A (v i)).card)
    (ht : ∀ i < m+1, 0 < t i)
    (flow : Conserves A v (m+1) (fun i => beta (t i)*x i) (f (m+1)))
    (mu : V → ℝ) (hmu : ∀ u, 0 ≤ mu u)
    (final : f (m+1) = fun u => U x z (m+1)*mu u)
    (L G b : ℝ) (hb : z m ≤ b)
    (endcap : ∀ u, 0 < mu u → L*E u - log (mu u) + b*gap A mu ≤ G) :
    L*E (v 0) ≤ (∑ i ∈ range (m+1), (B (x i) (z i) - bill A v t L i*x i)) +
      log (p x z 0) + G := by
  have hp := survival s.good (m+1)
  let F := fun u => L*E u - log (f 0 u)
  have bound (u : V) (hu : 0 < f (m+1) u) :
      F u ≤ G - b*gap A mu - log (U x z (m+1)) := by
    unfold F
    rw [← unchanged s le_rfl u hu,final]
    rw [final] at hu
    have h : 0 < mu u := pos_of_mul_pos_right hu hp.le
    rw [log_mul hp.ne' h.ne']
    linarith only [endcap u h]
  have a := transport s (Nat.succ_pos m) (fun i => beta (t i)*x i)
    (fun i hi => mul_nonneg (beta_positive _ (ht i hi)).le (s.good.nx i)) flow F _ bound
  have e := sum_le_sum (s := range (m+1)) fun i hi =>
    per_sender s i (mem_range.mp hi) E (bell i (mem_range.mp hi)) L (t i) (ht i (mem_range.mp hi))
  rw [sum_add_distrib] at e
  have q := ledger s cube
  have last : P x z (m+1) * gap A (f (m+1)) ≤ b * gap A mu := by
    rw [final,homogeneous A mu hmu _ hp,← mul_assoc,residual s.good]
    exact mul_le_mul_of_nonneg_right hb (cube mu hmu)
  have j := SuffixMixture.normalize s.good (m+1)
  rw [SuffixMixture.mixture s.good] at j
  unfold F at a
  rw [s.sender 0 (Nat.succ_pos _)] at a
  unfold bill
  rw [sum_sub_distrib]
  linarith only [a,e,q,last,j]

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} [Fintype V] {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}


def scales (R : ℕ → ℝ) := fun j => TerminalEntropy.scale (R j)
def initial (X r t : ℝ) := D r + h X r + log (X/r) - intercept t / beta t

theorem short_table (x R a : ℕ → ℝ) (r : ℝ) (hx : ∀ i, 0 ≤ x i)
    (hR : ∀ i, 0 < R i) (m : ℕ) (ha : ∀ i < m, TerminalEntropy.charge (R i) ≤ a i) :
    (∑ i ∈ range m, (B (x i) (tail x (scales R) r (i+1)) - a i*x i))
      ≤ (∑ i ∈ range m, TerminalEntropy.price (R i)) + credit r := by
  have h := sum_le_sum (s := range m) fun i hi =>
    TerminalEntropy.calibrated (hR i) (hx i) (ha i (mem_range.mp hi))
  have c := amortize x (scales R) r hx
    (fun i => (TerminalEntropy.scale_bounds (hR i)).1)
    (fun i => (TerminalEntropy.scale_bounds (hR i)).2) m
  rw [sum_sub_distrib] at h ⊢
  unfold scales at c ⊢
  linarith only [h,c,credit_nonneg (tail x (fun j => TerminalEntropy.scale (R j)) r m)]

theorem priced {X r L : ℝ} {R : ℕ → ℝ} (hX : 0 < X) (hr : 1 ≤ r)
    (hx : ∀ i, 0 ≤ x i) (hR : ∀ i, 0 < R i)
    (s : Sweep A v (m+1) (SuffixMixture.cons X x) (tail x (scales R) r) f)
    (cube : ∀ w : V → ℝ, (∀ u, 0 ≤ w u) → 0 ≤ gap A w)
    (E : V → ℝ) (bell : ∀ i < m+1, jump A E (v i) = (A (v i)).card)
    (ht : ∀ i < m+1, 0 < t i)
    (flow : Conserves A v (m+1) (fun i => beta (t i)*SuffixMixture.cons X x i) (f (m+1)))
    (mu : V → ℝ) (hmu : ∀ u, 0 ≤ mu u)
    (final : f (m+1) = fun u => U (SuffixMixture.cons X x) (tail x (scales R) r) (m+1)*mu u)
    (first : beta (t 0)*X*(A (v 0)).card = 1)
    (cost : ∀ i < m, TerminalEntropy.charge (R i) ≤ bill A v t L (i+1))
    (G b : ℝ) (hb : max 1 (r - ∑ i ∈ range m, x i) ≤ b)
    (endcap : ∀ u, 0 < mu u → L*E u - log (mu u) + b*gap A mu ≤ G) :
    L*(E (v 0)-1) ≤ initial X r (t 0) +
      (∑ i ∈ range m, TerminalEntropy.price (R i)) + G := by
  have stop := TerminalEntropy.final_scale x (scales R) r hx
    (fun i => (TerminalEntropy.scale_bounds (hR i)).2) m
  have q := core s cube E bell ht flow mu hmu final L G b (stop.trans hb) endcap
  rw [sum_range_succ'] at q
  have tab := short_table x R (fun i => bill A v t L (i+1)) r hx hR m cost
  rw [credit,max_eq_right hr] at tab
  have hr' : 0 < r := lt_of_lt_of_le one_pos hr
  have init : B X r + log (p (SuffixMixture.cons X x) (tail x (scales R) r) 0) = h X r + log (X/r) := by
    rw [p,U,SuffixMixture.cons,tail,one_mul,log_div hX.ne' (add_pos hX hr').ne',log_div hX.ne' hr'.ne']
    unfold h B
    ring
  have fac : bill A v t L 0 * X = intercept (t 0) / beta (t 0) - L := by
    have pos := beta_positive _ (ht 0 (Nat.succ_pos _))
    unfold bill
    field_simp
    linarith only [congrArg (fun w => intercept (t 0)*w) first,
      congrArg (fun w => L*beta (t 0)*w) first]
  simp only [SuffixMixture.cons,show tail x (scales R) r 0 = r from rfl] at q
  unfold initial
  linarith only [fac,tab,init,q]

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} [Fintype V] {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}


def blockValue (A : V → Finset V) (w : V → ℝ) :=
  (∑ u, lump (w u)) + ∑ u, incident A w u

theorem block_gap (A : V → Finset V) {W : ℝ} (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = W) (hp : 0 < W) :
    gap A (fun u => w u/W) = log W - blockValue A w / W := by
  have f : (fun u => w u/W) = fun u => W⁻¹*w u :=
    funext fun u => by rw [div_eq_inv_mul]
  rw [f,homogeneous A w hw _ (inv_pos.mpr hp)]
  unfold gap blockValue
  rw [hs]
  unfold lump
  field_simp
  ring

theorem cap (A : V → Finset V) (w E : V → ℝ) {W T L b H G : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = W) (hp : 0 < W)
    (hL : ∀ i, 0 < w i → L*E i ≤ log (w i) - log T)
    (hb : 0 ≤ b) (hH : H ≤ blockValue A w)
    (hg : log W - log T + b*(log W-H/W) ≤ G) :
    ∀ u, 0 < w u/W → L*E u - log (w u/W) + b*gap A (fun i => w i/W) ≤ G := by
  intro u hu
  have h := (div_pos_iff_of_pos_right hp).mp hu
  rw [block_gap A w hw hs hp,log_div h.ne' hp.ne']
  have a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH hp.le) hb
  linarith only [a,hg,hL u h]

open Bio.RandomEdgeAUSO MetricWalk in
theorem cube_jump {n : ℕ} (O : AUSO n) (u : Cube n) (hd : (nextSet O u).card ≠ 0) :
    jump (nextSet O) (expSteps O) u = (nextSet O u).card := by
  have h := next_exp O u (by rwa [← count_next])
  have hp : ((nextSet O u).card:ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp at h
  unfold jump
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [h]

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} [Fintype V] {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}


/-- A cut in a forward ordering of a closed subgraph. Only the prefix
needs an order. The block is the support of w. -/
structure Cut (A : V → Finset V) (v : ℕ → V) (m : ℕ) (w : V → ℝ) : Prop where
  unique : ∀ i < m, ∀ j < m, v i = v j → i = j
  apart : ∀ i < m, w (v i) = 0
  later : ∀ i < m, ∀ j < m, v j ∈ A (v i) → i < j
  cover : ∀ i < m, ∀ u ∈ A (v i), 0 < w u ∨ ∃ j < m, v j = u
  closed : ∀ u, 0 < w u → ∀ a ∈ A u, 0 < w a

variable {w : V → ℝ}

open Classical in
def rest (v : ℕ → V) (m : ℕ) (x z : ℕ → ℝ) (w : V → ℝ) (i : ℕ) (u : V) :=
  (∑ j ∈ Ico i m, if v j = u then p x z j else 0) + U x z m * w u

theorem of_cut (g : Good x z) (order : Cut A v m w) (hw : ∀ u, 0 ≤ w u)
    (hs : ∑ u, w u = 1) (live : ∀ i < m, 0 < x i) :
    Sweep A v m x z (rest v m x z w) := by
  classical
  have pp (i : ℕ) (hi : i < m) : 0 < p x z i :=
    div_pos (mul_pos (survival g i) (live i hi)) (SuffixMixture.den g i)
  have nn (i : ℕ) (u : V) : 0 ≤ ∑ j ∈ Ico i m, if v j = u then p x z j else 0 :=
    sum_nonneg fun j hj => ite_nonneg (pp j (mem_Ico.mp hj).2).le le_rfl
  have sender (i j : ℕ) (hj : j < m) (hij : i ≤ j) :
      rest v m x z w i (v j) = p x z j := by
    rw [rest,order.apart j hj,mul_zero,add_zero,sum_eq_single_of_mem j (mem_Ico.mpr ⟨hij,hj⟩)]
    · simp
    intro k hk hne
    exact if_neg (fun he => hne (order.unique k (mem_Ico.mp hk).2 j hj he))
  refine ⟨g,?_,fun i _ u => add_nonneg (nn i u) (mul_nonneg (survival g m).le (hw u)),
    fun i hi => sender i i hi le_rfl, fun i hi => (sender i i hi le_rfl).symm ▸ pp i hi,?_,?_,?_,?_⟩
  · unfold rest
    rw [sum_add_distrib,sum_comm,← mul_sum,hs,mul_one]
    have eq := (div_eq_one_iff_eq (survival g 0).ne').mp (probability g 0 m (Nat.zero_le _))
    simpa [U] using eq
  · intro i hi u hu
    rcases order.cover i hi u hu with h|⟨j,hj,rfl⟩
    · exact add_pos_of_nonneg_of_pos (nn i u) (mul_pos (survival g m) h)
    rw [sender i j hj (order.later i hi j hj hu).le]
    exact pp j hj
  · intro i hi
    rw [rest,order.apart i hi,mul_zero,add_zero]
    refine sum_eq_zero fun j hj => if_neg ?_
    intro eq
    have k := order.unique j (mem_Ico.mp hj).2 i hi eq
    have := (mem_Ico.mp hj).1
    omega
  · intro i hi u h
    unfold rest
    rw [← sum_Ico_consecutive _ (Nat.le_succ i) hi,Nat.Ico_succ_singleton,sum_singleton,
      if_neg (Ne.symm h),zero_add]
  · intro i hi u hu
    have hw0 : w u = 0 := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (hw u)
      have a := order.closed u h _ hu
      rw [order.apart i hi] at a
      exact lt_irrefl _ a
    rw [rest,hw0,mul_zero,add_zero]
    refine sum_eq_zero fun j hj => if_neg ?_
    rintro rfl
    exact (not_lt_of_ge (mem_Ico.mp hj).1) (order.later j (mem_Ico.mp hj).2 i hi hu)

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}


variable {w : V → ℝ} [DecidableEq V]

def income (A : V → Finset V) (v : ℕ → V) (q : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, if v j ∈ A (v i) then q i else 0

def Balance (A : V → Finset V) (v : ℕ → V) (m : ℕ) (q : ℕ → ℝ) :=
  ∀ j < m, q j * (A (v j)).card = (if j = 0 then 1 else 0) + income A v q j

theorem of_balance (order : Cut A v m w) (hm : 0 < m) (q : ℕ → ℝ)
    (bal : Balance A v m q) (r : ℝ) (hr : 0 < r) :
    Conserves A v m q (fun u => r*w u) := by
  intro F ends
  have one (i : ℕ) (hi : i ∈ range m) :
      ∑ u ∈ A (v i), F u = ∑ j ∈ range m, if v j ∈ A (v i) then F (v j) else 0 := by
    let S := (range m).filter fun j => v j ∈ A (v i)
    have he : ∑ u ∈ S.image v, F u = ∑ u ∈ A (v i), F u := by
      apply sum_subset
      · intro u hu
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp hj).2
      · intro u hu hn
        rcases order.cover i (mem_range.mp hi) u hu with h|⟨j,hj,rfl⟩
        · exact ends u (mul_pos hr h)
        exact False.elim (hn (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hu⟩,rfl⟩))
    rw [← he,← sum_filter,sum_image]
    intro j hj k hk e
    exact order.unique j (mem_range.mp (mem_filter.mp hj).1)
      k (mem_range.mp (mem_filter.mp hk).1) e
  have two (j : ℕ) (hj : j ∈ range m) :
      (∑ i ∈ range m, q i * (if v j ∈ A (v i) then F (v j) else 0)) =
        income A v q j * F (v j) := by
    unfold income
    rw [sum_mul]
    simp only [ite_mul,zero_mul,mul_ite,mul_zero]
    refine (sum_subset (range_mono (mem_range.mp hj).le) ?_).symm
    intro i hi hn
    exact if_neg fun h => hn (mem_range.mpr (order.later i (mem_range.mp hi)
      j (mem_range.mp hj) h))
  have per (i : ℕ) (hi : i ∈ range m) :
      q i * jump A F (v i) = ((if i = 0 then 1 else 0) + income A v q i)*F (v i) -
      ∑ j ∈ range m, q i * (if v j ∈ A (v i) then F (v j) else 0) := by
    rw [jump,sum_sub_distrib,sum_const,nsmul_eq_mul,one i hi,mul_sub,← mul_assoc,
      bal i (mem_range.mp hi),mul_sum]
  rw [sum_congr rfl per,sum_sub_distrib,sum_comm (s := range m) (t := range m),
    sum_congr rfl two,← sum_sub_distrib]
  simp [add_mul,ite_mul,hm]
theorem exists_balance (A : V → Finset V) (v : ℕ → V) (m : ℕ)
    (hd : ∀ i < m, (A (v i)).card ≠ 0)
    (reach : ∀ i < m, i ≠ 0 → ∃ j < i, v i ∈ A (v j)) :
    ∃ q, Balance A v m q ∧ ∀ i < m, 0 < q i := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨q,hq,hp⟩ := ih (fun i hi => hd i (by omega)) (fun i hi => reach i (by omega))
    let y := (if m = 0 then 1 else 0) + income A v q m
    have hy : 0 < y := by
      by_cases he : m = 0
      · simp [y,he,income]
      unfold y income
      rw [if_neg he,zero_add]
      obtain ⟨j,hj,h⟩ := reach m (by omega) he
      apply sum_pos'
      · intro i hi
        exact ite_nonneg (hp i (mem_range.mp hi)).le le_rfl
      exact ⟨j,mem_range.mpr hj,by rw [if_pos h]; exact hp j hj⟩
    have hd' : 0 < ((A (v m)).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hd m (by omega))
    let g := fun i => if i = m then y/((A (v m)).card:ℝ) else q i
    have same (i : ℕ) (hi : i ≤ m) : income A v g i = income A v q i := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      simp [g,show j ≠ m by omega]
    refine ⟨g,?_,?_⟩
    · intro i hi
      rw [same i (by omega)]
      by_cases h : i = m
      · subst i
        unfold g
        rw [if_pos rfl,div_mul_cancel₀ _ hd'.ne']
      unfold g
      rw [if_neg h]
      exact hq i (by omega)
    intro i hi
    unfold g
    split
    · exact div_pos hy hd'
    exact hp i (by omega)

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} [Fintype V] {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}


theorem scale_from_peak {X r b K M T : ℝ} (s : Sweep A v (m+1) (SuffixMixture.cons X x) z f)
    (E : V → ℝ) (bell : ∀ i < m+1, jump A E (v i) = (A (v i)).card)
    (ht : ∀ i < m+1, 0 < t i)
    (flow : Conserves A v (m+1) (fun i => beta (t i)*SuffixMixture.cons X x i) (f (m+1)))
    (first : beta (t 0)*X*(A (v 0)).card = 1)
    (peak : ∀ u, 0 < f (m+1) u → E u ≤ M)
    (speed : ∀ i < m, beta (t (i+1))*(A (v (i+1))).card ≤ K)
    (hk : 0 ≤ K) (hb : 1 ≤ b) (split : r ≤ b ∨ 1 + M + K*(r-b) ≤ T)
    (bad : T < E (v 0)) : max 1 (r - ∑ i ∈ range m, x i) ≤ b := by
  have hx (i : ℕ) : 0 ≤ x i := s.good.nx (i+1)
  refine max_le hb ?_
  rcases split with a|a
  · exact (sub_le_self _ (sum_nonneg fun i _ => hx i)).trans a
  have start := transport s (Nat.succ_pos _) _
    (fun i hi => mul_nonneg (beta_positive _ (ht i hi)).le (s.good.nx i)) flow E M peak
  rw [sum_range_succ',bell 0 (Nat.succ_pos _),SuffixMixture.cons,first] at start
  have c := sum_le_sum (s := range m) (fun i hi =>
    show beta (t (i+1))*SuffixMixture.cons X x (i+1)*jump A E (v (i+1)) ≤ K*x i by
      rw [bell (i+1) (by have := mem_range.mp hi; omega),SuffixMixture.cons,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (speed i (mem_range.mp hi)) (hx i))
  rw [← mul_sum] at c
  by_contra! hn
  have hb' : ∑ i ∈ range m, x i ≤ r-b := by linarith only [hn]
  linarith only [a,bad,start,c,mul_le_mul_of_nonneg_left hb' hk]

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit
noncomputable section

variable {V : Type} {A : V → Finset V} {m : ℕ}
  {x z t : ℕ → ℝ} {v : ℕ → V} {f : ℕ → V → ℝ}


variable {w : V → ℝ}

theorem normalize_cut (order : Cut A v m w) {W : ℝ} (hp : 0 < W) :
    Cut A v m (fun u => w u/W) where
  unique := order.unique
  apart i hi := by rw [order.apart i hi,zero_div]
  later := order.later
  cover i hi u hu := (order.cover i hi u hu).imp_left fun h => div_pos h hp
  closed _ h _ hu := div_pos (order.closed _ ((div_pos_iff_of_pos_right hp).mp h) _ hu) hp

theorem make_flow [DecidableEq V] {X : ℝ} (order : Cut A v (m+1) w)
    (hd : ∀ i < m+1, (A (v i)).card ≠ 0)
    (reach : ∀ i < m+1, i ≠ 0 → ∃ j < i, v i ∈ A (v j))
    (ht : ∀ i < m+1, 0 < t i)
    (first : beta (t 0)*X*(A (v 0)).card = 1) :
    ∃ x : ℕ → ℝ, (∀ i, 0 < x i) ∧ ∀ r : ℝ, 0 < r →
      Conserves A v (m+1) (fun i => beta (t i)*SuffixMixture.cons X x i)
        (fun u => r*w u) := by
  obtain ⟨q,bal,live⟩ := exists_balance A v (m+1) hd reach
  let x := fun i => if i < m then q (i+1) / beta (t (i+1)) else 1
  have eq (i : ℕ) (hi : i < m+1) : beta (t i)*SuffixMixture.cons X x i = q i := by
    cases i with
    | zero =>
      have a := bal 0 hi
      simp only [if_true,income,range_zero,sum_empty,add_zero] at a
      exact mul_right_cancel₀ (show ((A (v 0)).card:ℝ) ≠ 0 by exact_mod_cast hd 0 hi)
        (first.trans a.symm)
    | succ i =>
      rw [SuffixMixture.cons,show x i = q (i+1) / beta (t (i+1)) from if_pos (by omega),
        mul_div_cancel₀ _ (beta_positive _ (ht _ hi)).ne']
  refine ⟨x,?_,?_⟩
  · intro i
    unfold x
    split
    · exact div_pos (live _ (by omega)) (beta_positive _ (ht _ (by omega)))
    exact one_pos
  intro r hr F endF
  have e := of_balance order (Nat.succ_pos m) q bal r hr F endF
  exact (sum_congr rfl fun i hi => congrArg (fun y => y*jump A F (v i))
    (eq i (mem_range.mp hi))).trans e

end
end BlockBridge

namespace BlockBridge
open Real Finset SuffixMixture SuffixCredit Bio.RandomEdgeAUSO MetricWalk
noncomputable section

/-- Reduction on an actual AUSO. Vectors have zero-based indices.
There are m+1 prefix vertices, including the start. The terminal parameters
are independent of how the walk enters the block. -/
theorem cube_bound {n m : ℕ} (O : AUSO n) (v : ℕ → Cube n) (w : Cube n → ℝ)
    (t R : ℕ → ℝ) {X r L W T M K b H G C : ℝ}
    (order : Cut (nextSet O) v (m+1) w)
    (hd : ∀ i < m+1, (nextSet O (v i)).card ≠ 0)
    (reach : ∀ i < m+1, i ≠ 0 → ∃ j < i, v i ∈ nextSet O (v j))
    (ht : ∀ i < m+1, 0 < t i) (hR : ∀ i, 0 < R i)
    (hX : 0 < X) (hr : 1 ≤ r) (hL : 0 < L)
    (first : beta (t 0)*X*(nextSet O (v 0)).card = 1)
    (cost : ∀ i < m, TerminalEntropy.charge (R i) ≤ bill (nextSet O) v t L (i+1))
    (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = W) (hp : 0 < W)
    (hlog : ∀ u, 0 < w u → L*expSteps O u ≤ log (w u) - log C)
    (peak : ∀ u, 0 < w u → expSteps O u ≤ M)
    (speed : ∀ i < m, beta (t (i+1))*(nextSet O (v (i+1))).card ≤ K)
    (hk : 0 ≤ K) (hb : 1 ≤ b) (split : r ≤ b ∨ 1 + M + K*(r-b) ≤ T)
    (hH : H ≤ blockValue (nextSet O) w)
    (hg : log W - log C + b*(log W-H/W) ≤ G)
    (budget : initial X r (t 0) + (∑ i ∈ range m, TerminalEntropy.price (R i)) + G
      ≤ L*(T-1)) : expSteps O (v 0) ≤ T := by
  classical
  by_contra! bad
  obtain ⟨x,hx,fl⟩ := make_flow order hd reach ht first
  let y := SuffixMixture.cons X x
  let z := tail x (scales R) r
  let mu := fun u => w u/W
  have pm (u : Cube n) : 0 ≤ mu u := div_nonneg (hw u) hp.le
  have sm : ∑ u, mu u = 1 := by
    unfold mu
    rw [← sum_div,hs,div_self hp.ne']
  have good : Good y z := feasible hX hr (fun i => (hx i).le)
    (fun i => (TerminalEntropy.scale_bounds (hR i)).1)
    (fun i => (TerminalEntropy.scale_bounds (hR i)).2)
  have live (i : ℕ) (_ : i < m+1) : 0 < y i := by
    cases i with
    | zero => exact hX
    | succ i => exact hx i
  let f := rest v (m+1) y z mu
  have s := of_cut good (normalize_cut order hp) pm sm live
  have final : f (m+1) = fun u => U y z (m+1)*mu u := by
    funext u
    simp [f,rest]
  have hp' := survival good (m+1)
  have flow : Conserves (nextSet O) v (m+1) (fun i => beta (t i)*y i) (f (m+1)) := by
    rw [final,show (fun u => U y z (m+1)*mu u) = (fun u => (U y z (m+1)/W)*w u) by
      funext u; unfold mu; ring]
    exact fl _ (div_pos hp' hp)
  have pm' (u : Cube n) (hu : 0 < f (m+1) u) : expSteps O u ≤ M := by
    rw [final] at hu
    exact peak u ((div_pos_iff_of_pos_right hp).mp (pos_of_mul_pos_right hu hp'.le))
  have bell (i : ℕ) (hi : i < m+1) := cube_jump O (v i) (hd i hi)
  have ke := scale_from_peak s (expSteps O) bell ht flow first pm' speed hk hb split bad
  have endcap := cap (nextSet O) w (expSteps O) hw hs hp hlog (zero_le_one.trans hb) hH hg
  have c := priced hX hr (fun i => (hx i).le) hR s (cube_gap O) (expSteps O)
    bell ht flow mu pm final first cost G b ke endcap
  exact (not_lt_of_ge (c.trans budget)) (mul_lt_mul_of_pos_left (sub_lt_sub_right bad 1) hL)

end
end BlockBridge

#print axioms BlockBridge.core
#print axioms BlockBridge.of_cut
#print axioms BlockBridge.exists_balance
#print axioms BlockBridge.cube_bound
~~~

## Degree budget and dimension nine

**Lean result.** For every n >= 9 and every starting vertex, the expected length is at most (8/5)^n. The theorem is `NineRows.from_nine` below. It uses the definitions in proposed statement #12 at 60baa7061e77abb1676c47226794c9710334fd8f. It requires no finite traversal, numerical oracle or unproved table. For the computer-assisted all-dimension result, the outstanding replay obligations are now confined to dimensions zero through eight.

### The degree budget

Here is an alternative to the incoming face calculation. Write S for the outmap at the start and s for its size. The outmap bijection and `OrderFilter.antitone` in #696 imply that every label containing S occurs at or before the start. For any nonnegative table F define

    binSum(F,n,s) = sum_{j=0}^{n-s} choose(n-s,j) F(s+j).

The cost of the vertices strictly after the start is at most binSum(F,n,0) minus binSum(F,n,s). This saves F(s) and at least the previous M_s, since F(s+j) is one of the entries in the minimum there. The deduction needs no monotonicity of F. When F is decreasing on positive indices the two deductions coincide.

`BlockBudget.make_prefix` takes the reachable vertices outside a closed terminal block containing the sink, lists them by increasing rank and proves the prefix hypotheses. The start in the block is handled by its direct expectation bound. Otherwise `BlockBudget.budget` charges every later prefix vertex and every block vertex at most once. `BlockBudget.interval_bound` checks the mathematical implication of a successful stopping test using rounded expectations and one-sided logarithm estimates. Its H sum runs over positive weights and their outgoing edges. The walk recurrence and the lower estimate for H are proved separately as `walk_upper` and `block_lower`. The assumptions about reachability, closure, the log enclosures, the numerical inequalities and coverage by the traversal still have to be discharged for each application.

### Avoiding a search in dimension nine

For a singleton block at the sink take weight and unit both one. The block contributes zero. `BlockBudget.sink_bound` removes all graph hypotheses except the AUSO itself and the starting outdegree in the scalar test. In dimension nine use L = 7/10, t = 1/2 both at the start and elsewhere, and r = 1. This choice permits a short table with some slack. The normalized start contribution is at most 3.1 X - 3.68 where X = 1/(s beta) and beta >= 0.549. The proof of this line uses the tangent to h(X,1) at 1/2 and the tangent to log X there. The table costs 49.5275 before any deduction. The check compares the resulting rational upper bound with L((8/5)^9 - 1) for each positive s.

For the log bounds we use a lower cubic estimate on the ratio of a power of two to the argument. For small x we also use log(1+x) <= (x/2)(1+1/(1+x)), proved by differentiation. In dimension ten and higher the asymptotic bound in #696 suffices directly.

### Build and attribution

Use the preceding build instructions for BlockBridge with [the proof file at 4071848](https://github.com/jamesl34j/left-to-solve-biology/blob/407184858a5a6ec48b40e3ae84d0f7021e6677ca/proofs/random-edge-auso-semismooth-fitness-landscape.lean) as EdgeDegree.lean. Rebuild BlockBridge.olean with that version. Save these two blocks as BlockBudget.lean and NineRows.lean and compile in that order. All eight axiom reports contain only propext, Classical.choice and Quot.sound. The Lean checks use 4.33.1 with the pinned Mathlib. These additions by @jamesl34j continue the entropy method credited above, including [Darby Bailey, desk #13139](https://github.com/darbybailey/left-to-solve-biology/blob/682cf893a0168a0fc5d4552d99e1d9ed4b342e22/notes/random-edge-auso-semismooth-fitness-landscape/darbybailey-1.md), under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The credits and license are retained.

~~~lean
import BlockBridge
namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

/-- Total price on all labels containing a fixed s-element set. -/
def binSum (F : ℕ → ℝ) (n s : ℕ) :=
  ∑ j ∈ range (n-s+1), ((n-s).choose j : ℝ)*F (s+j)

theorem by_sets (S : Finset (Fin n)) (F : ℕ → ℝ) :
    (∑ T : Finset (Fin n), if S ⊆ T then F T.card else 0) = binSum F n S.card := by
  classical
  have a : ∑ U ∈ Sᶜ.powerset, F (S.card + U.card) = binSum F n S.card := by
    have maps : ∀ U ∈ Sᶜ.powerset, U.card ∈ range (n-S.card+1) := by
      intro U hu
      have b := card_le_card (mem_powerset.mp hu)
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

def degree (O : AUSO n) (u : Cube n) := (outIdx O u).card

theorem after_price (O : AUSO n) (a : Cube n) (F : ℕ → ℝ) (hf : ∀ d ≤ n, 0 ≤ F d) :
    (∑ u, if idx O a < idx O u then F (degree O u) else 0) ≤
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
  rw [← tot,← omitSum,le_sub_iff_add_le,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  have h := hf (degree O u) ((card_le_univ _).trans_eq (Fintype.card_fin n))
  by_cases hsub : outIdx O a ⊆ outIdx O u
  · rw [if_pos hsub,if_neg (not_lt_of_ge (OrderFilter.antitone O hsub)),zero_add]
  rw [if_neg hsub,add_zero]
  split <;> first | exact le_rfl | exact h

end
end BlockBudget

namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

inductive Visit (O : AUSO n) (a : Cube n) : Cube n → Prop
  | start : Visit O a a
  | move {u z : Cube n} : Visit O a u → z ∈ nextSet O u → Visit O a z

theorem rank_le {O : AUSO n} {a u : Cube n} (h : Visit O a u) :
    idx O a ≤ idx O u := by
  induction h with
  | start => exact le_rfl
  | move _ edge ih => exact ih.trans (Nat.succ_le_succ (ahead edge).1.le)

/-- List an arbitrary nonempty set in increasing topological order. -/
theorem list_set (O : AUSO n) (S : Finset (Cube n)) (a : Cube n) (ha : a ∈ S) :
    ∃ (m : ℕ) (v : ℕ → Cube n),
      (∀ i < m+1, v i ∈ S) ∧ (∀ u ∈ S, ∃ i < m+1, v i = u) ∧
      ∀ i < m+1, ∀ j < m+1, i < j → idx O (v i) < idx O (v j) := by
  classical
  let I := S.image (idx O)
  have hi : 0 < I.card := card_pos.mpr ⟨_,mem_image_of_mem _ ha⟩
  let m := I.card - 1
  have e : I.card = m+1 := by omega
  let p := I.orderEmbOfFin e
  have ex (i : Fin (m+1)) : ∃ u ∈ S, idx O u = p i :=
    mem_image.mp (I.orderEmbOfFin_mem e i)
  choose f hf he using ex
  let v := fun i => if h : i < m+1 then f ⟨i,h⟩ else a
  refine ⟨m,v,?_,?_,?_⟩
  · intro i h
    rw [show v i = f ⟨i,h⟩ from dif_pos h]
    exact hf _
  · intro u hu
    have h : idx O u ∈ I := mem_image_of_mem _ hu
    rw [← I.image_orderEmbOfFin_univ e] at h
    obtain ⟨i,_,h⟩ := mem_image.mp h
    refine ⟨i.val,i.isLt,?_⟩
    rw [show v i.val = f i from dif_pos i.isLt]
    exact idx_inj O ((he i).trans h)
  intro i hi j hj lt
  simp only [v,dif_pos hi,dif_pos hj,he]
  exact p.strictMono (show (⟨i,hi⟩ : Fin (m+1)) < ⟨j,hj⟩ from lt)

end
end BlockBudget

namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

structure Prefix (O : AUSO n) (a : Cube n) (w : Cube n → ℝ) (m : ℕ) (v : ℕ → Cube n) : Prop where
  first : v 0 = a
  order : Cut (nextSet O) v (m+1) w
  moving : ∀ i < m+1, (nextSet O (v i)).card ≠ 0
  prior : ∀ i < m+1, i ≠ 0 → ∃ j < i, v i ∈ nextSet O (v j)
  late : ∀ i < m, idx O a < idx O (v (i+1))

theorem make_prefix (O : AUSO n) (a : Cube n) (w : Cube n → ℝ)
    (hw : ∀ u, 0 ≤ w u) (ha : w a = 0) (hsink : 0 < w (globalSink O))
    (closed : ∀ u, 0 < w u → ∀ b ∈ nextSet O u, 0 < w b) :
    ∃ m v, Prefix O a w m v := by
  classical
  let S := univ.filter (fun u => Visit O a u ∧ w u = 0)
  have mem (u : Cube n) : u ∈ S ↔ Visit O a u ∧ w u = 0 := by simp [S]
  have h : a ∈ S := (mem a).mpr ⟨.start,ha⟩
  obtain ⟨m,v,hv,hit,mono⟩ := list_set O S a h
  have live (i : ℕ) (hi : i < m+1) := (mem (v i)).mp (hv i hi)
  have start : v 0 = a := by
    obtain ⟨j,hj,e⟩ := hit a h
    by_cases hz : j = 0
    · rwa [hz] at e
    have b := mono 0 (Nat.succ_pos _) j hj (Nat.pos_of_ne_zero hz)
    rw [e] at b
    exact False.elim (not_lt_of_ge (rank_le (live 0 (Nat.succ_pos _)).1) b)
  have uniq (i : ℕ) (hi : i < m+1) (j : ℕ) (hj : j < m+1) (he : v i = v j) :
      i = j := by
    rcases lt_trichotomy i j with e|e|e
    · exact (ne_of_lt (mono i hi j hj e) (congrArg (idx O) he)).elim
    · exact e
    exact (ne_of_lt (mono j hj i hi e) (congrArg (idx O) he.symm)).elim
  have later (i : ℕ) (hi : i < m+1) (j : ℕ) (hj : j < m+1) (e : v j ∈ nextSet O (v i)) :
      i < j := by
    have b : idx O (v i) < idx O (v j) := Nat.succ_lt_succ (ahead e).1
    rcases lt_trichotomy i j with p|p|p
    · exact p
    · subst j
      exact (lt_irrefl _ b).elim
    exact ((not_lt_of_gt b) (mono j hj i hi p)).elim
  refine ⟨m,v,start,⟨uniq,fun i hi => (live i hi).2,later,?_,closed⟩,?_,?_,?_⟩
  · intro i hi u hu
    rcases (hw u).eq_or_lt with eq|pos
    · exact Or.inr (hit u ((mem u).mpr ⟨.move (live i hi).1 hu,eq.symm⟩))
    exact Or.inl pos
  · intro i hi he
    rw [count_next] at he
    have b := (live i hi).2
    rw [(card_outIdx_eq_zero_iff O _).mp he] at b
    exact hsink.ne b.symm
  · intro i hi hn
    have move (u : Cube n) (e : u = v i) (p : Visit O a u) :
        ∃ j < i, v i ∈ nextSet O (v j) := by
      cases p with
      | start => exact False.elim (hn (uniq i hi 0 (Nat.succ_pos _) (e.symm.trans start.symm)))
      | @move y _ path edge =>
        rw [e] at edge
        have zero : w y = 0 := by
          rcases (hw y).eq_or_lt with hz|hz
          · exact hz.symm
          exact ((closed y hz _ edge).ne (live i hi).2.symm).elim
        obtain ⟨j,hj,rfl⟩ := hit y ((mem y).mpr ⟨path,zero⟩)
        exact ⟨j,later j hj i hi edge,edge⟩
    exact move _ rfl (live i hi).1
  intro i hi
  rw [← start]
  exact mono 0 (by omega) (i+1) (by omega) (by omega)

end
end BlockBudget

namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

open Classical in
def blockPrice (O : AUSO n) (w : Cube n → ℝ) (F : ℕ → ℝ) :=
  ∑ u ∈ univ.filter (fun u => 0 < w u), F (degree O u)

theorem budget {O : AUSO n} {a : Cube n} {m : ℕ} {v : ℕ → Cube n} {w : Cube n → ℝ}
    (p : Prefix O a w m v) (vis : ∀ u, 0 < w u → Visit O a u)
    (F : ℕ → ℝ) (hf : ∀ d ≤ n, 0 ≤ F d) :
    (∑ i ∈ range m, F (degree O (v (i+1)))) + blockPrice O w F ≤
      binSum F n 0 - binSum F n (degree O a) := by
  classical
  let f := fun u => F (degree O u)
  let A := (range m).image (fun i => v (i+1))
  let B := univ.filter (fun u => 0 < w u)
  have map : ∑ u ∈ A, f u = ∑ i ∈ range m, F (degree O (v (i+1))) := by
    unfold A f
    rw [sum_image]
    intro i hi j hj e
    exact Nat.succ.inj (p.order.unique (i+1) (Nat.succ_lt_succ (mem_range.mp hi))
      (j+1) (Nat.succ_lt_succ (mem_range.mp hj)) e)
  have sep : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro u hu h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp h).2.ne (p.order.apart _ (Nat.succ_lt_succ (mem_range.mp hi))).symm
  have sub : A ∪ B ⊆ univ.filter (fun u => idx O a < idx O u) := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hu with ha|hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact p.late i (mem_range.mp hi)
    have pos := (mem_filter.mp hb).2
    refine lt_of_le_of_ne (rank_le (vis _ pos)) ?_
    intro e
    have h := p.order.apart 0 (Nat.succ_pos _)
    rw [p.first,idx_inj O e] at h
    exact pos.ne h.symm
  refine le_trans ?_ (after_price O a F hf)
  rw [← map,← sum_filter]
  change ∑ u ∈ A, f u + ∑ u ∈ B, f u ≤ _
  rw [← sum_union sep]
  exact sum_le_sum_of_subset_of_nonneg sub fun u _ _ =>
    hf _ ((card_le_univ _).trans_eq (Fintype.card_fin n))

end
end BlockBudget

namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

/-- A per-degree table, one start calculation and a closed reachable block
suffice. The prefix and its probability flow are constructed internally. -/
theorem table_bound (O : AUSO n) (a : Cube n) (w : Cube n → ℝ) (R F : ℕ → ℝ)
    {t t₀ X r L W T M K b H g C : ℝ}
    (hf : ∀ d ≤ n, 0 ≤ F d) (hR : ∀ d, 0 < R d)
    (ht : 0 < t) (ht₀ : 0 < t₀) (hX : 0 < X) (hr : 1 ≤ r) (hL : 0 < L)
    (first : beta t₀*X*degree O a = 1)
    (hc : ∀ d, 1 ≤ d → d ≤ n → TerminalEntropy.charge (R d) ≤ (intercept t-L*beta t)*d)
    (hfee : ∀ d, 1 ≤ d → d ≤ n → TerminalEntropy.price (R d) ≤ F d)
    (start : initial X r t₀ + binSum F n 0 - binSum F n (degree O a) - g ≤ L*(T-1))
    (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = W) (hp : 0 < W)
    (hsink : 0 < w (globalSink O))
    (closed : ∀ u, 0 < w u → ∀ y ∈ nextSet O u, 0 < w y)
    (vis : ∀ u, 0 < w u → Visit O a u)
    (hlog : ∀ u, 0 < w u → L*expSteps O u ≤ log (w u) - log C)
    (peak : ∀ u, 0 < w u → expSteps O u ≤ M) (hM : M ≤ T)
    (speed : beta t*n ≤ K) (hb : 1 ≤ b) (split : r ≤ b ∨ 1 + M + K*(r-b) ≤ T)
    (hH : H ≤ blockValue (nextSet O) w)
    (hg : log W - log C + b*(log W-H/W) ≤ blockPrice O w F - g) :
    expSteps O a ≤ T := by
  classical
  rcases (hw a).eq_or_lt with ha|ha
  case inr => exact (peak a ha).trans hM
  obtain ⟨m,v,p⟩ := make_prefix O a w hw ha.symm hsink closed
  let rate : ℕ → ℝ := SuffixMixture.cons t₀ (fun _ => t)
  let R' := fun i => R (degree O (v (i+1)))
  have up (u : Cube n) : degree O u ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  have lo (i : ℕ) (hi : i < m) : 1 ≤ degree O (v (i+1)) := by
    have h := p.moving (i+1) (Nat.succ_lt_succ hi)
    rw [count_next] at h
    exact Nat.pos_of_ne_zero h
  have pos (i : ℕ) (_ : i < m+1) : 0 < rate i := by
    cases i with
    | zero => exact ht₀
    | succ i => exact ht
  have h0 : beta (rate 0)*X*(nextSet O (v 0)).card = 1 := by
    rw [p.first,count_next]
    exact first
  have cost (i : ℕ) (hi : i < m) :
      TerminalEntropy.charge (R' i) ≤ bill (nextSet O) v rate L (i+1) := by
    rw [bill,count_next]
    exact hc _ (lo i hi) (up _)
  have z := beta_positive t ht
  have sp (i : ℕ) (_ : i < m) : beta (rate (i+1))*(nextSet O (v (i+1))).card ≤ K := by
    rw [count_next]
    refine le_trans ?_ speed
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (up _)) z.le
  have fees := sum_le_sum (s := range m) fun i hi =>
    hfee _ (lo i (mem_range.mp hi)) (up _)
  have pay : initial X r (rate 0) + (∑ i ∈ range m, TerminalEntropy.price (R' i)) +
      (blockPrice O w F - g) ≤ L*(T-1) := by
    change initial X r t₀ + (∑ i ∈ range m, TerminalEntropy.price (R (degree O (v (i+1))))) +
      (blockPrice O w F - g) ≤ L*(T-1)
    linarith only [budget p vis F hf,fees,start]
  have bnd := cube_bound O v w rate R' p.order p.moving p.prior pos (fun _ => hR _)
    hX hr hL h0 cost hw hs hp hlog peak sp ((mul_nonneg z.le (Nat.cast_nonneg _)).trans speed)
    hb split hH hg pay
  rwa [p.first] at bnd

end
end BlockBudget

namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

/-- Upper bounds can be propagated backwards using rounded values at
the outgoing neighbors. -/
theorem walk_upper (O : AUSO n) (w e : Cube n → ℝ)
    (closed : ∀ u, 0 < w u → ∀ y ∈ nextSet O u, 0 < w y)
    (stop : 0 ≤ e (globalSink O))
    (step : ∀ u, 0 < w u → (nextSet O u).card ≠ 0 →
      1 + (∑ y ∈ nextSet O u, e y) / ((nextSet O u).card:ℝ) ≤ e u) :
    ∀ u, 0 < w u → expSteps O u ≤ e u := by
  have aux (k : ℕ) : ∀ u, 0 < w u → 2^n - (topoRank O u).val ≤ k →
      expSteps O u ≤ e u := by
    induction k with
    | zero =>
      intro u _ hu
      have := (topoRank O u).isLt
      omega
    | succ k ih =>
      intro u h hu
      by_cases hd : (outIdx O u).card = 0
      · rw [expSteps_eq_zero_of_card_zero O hd,(card_outIdx_eq_zero_iff O u).mp hd]
        exact stop
      rw [next_exp O u hd]
      refine le_trans ?_ (step u h (by rwa [count_next]))
      refine add_le_add le_rfl (div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity))
      intro y hy
      have := (ahead hy).1
      exact ih y (closed _ h _ hy) (by omega)
  exact fun u hu => aux (2^n) u hu (Nat.sub_le _ _)

def lowerValue (O : AUSO n) (w : Cube n → ℝ) (lo hi : ℝ → ℝ) :=
  ∑ u ∈ univ.filter (fun u => 0 < w u),
    (w u*lo (w u) + ∑ v ∈ nextSet O u,
      ((w u+w v)*lo (w u+w v) - w u*hi (w u) - w v*hi (w v)))

theorem block_lower (O : AUSO n) (w : Cube n → ℝ) (lo hi : ℝ → ℝ)
    (hw : ∀ u, 0 ≤ w u)
    (closed : ∀ u, 0 < w u → ∀ y ∈ nextSet O u, 0 < w y)
    (hl : ∀ u, 0 < w u → lo (w u) ≤ log (w u))
    (hh : ∀ u, 0 < w u → log (w u) ≤ hi (w u))
    (he : ∀ u, 0 < w u → ∀ v ∈ nextSet O u, lo (w u+w v) ≤ log (w u+w v)) :
    lowerValue O w lo hi ≤ blockValue (nextSet O) w := by
  unfold lowerValue blockValue
  rw [← sum_add_distrib,sum_filter]
  refine sum_le_sum fun u _ => ?_
  split
  next hu =>
    refine add_le_add (mul_le_mul_of_nonneg_left (hl u hu) hu.le) (sum_le_sum ?_)
    intro v hv
    have hp := closed u hu v hv
    exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left (he u hu v hv) (add_nonneg hu.le hp.le))
      (mul_le_mul_of_nonneg_left (hh u hu) hu.le)) (mul_le_mul_of_nonneg_left (hh v hp) hp.le)
  next hu =>
    have hz : w u = 0 := le_antisymm (not_lt.mp hu) (hw u)
    simp [lump,incident,hz,SuffixMixture.h]

end
end BlockBudget

namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

/-- Interface for a successful stopping test. All interval tests are
on the supplied weights, including a separate exact case at the sink. -/
theorem interval_bound (O : AUSO n) (a : Cube n) (w e : Cube n → ℝ) (lo hi : ℝ → ℝ) (R F : ℕ → ℝ)
    {t t₀ X r L W T M K b g C : ℝ}
    (hf : ∀ d ≤ n, 0 ≤ F d) (hR : ∀ d, 0 < R d)
    (ht : 0 < t) (ht₀ : 0 < t₀) (hX : 0 < X) (hr : 1 ≤ r) (hL : 0 < L)
    (first : beta t₀*X*degree O a = 1)
    (hc : ∀ d, 1 ≤ d → d ≤ n → TerminalEntropy.charge (R d) ≤ (intercept t-L*beta t)*d)
    (hfee : ∀ d, 1 ≤ d → d ≤ n → TerminalEntropy.price (R d) ≤ F d)
    (start : initial X r t₀ + binSum F n 0 - binSum F n (degree O a) - g ≤ L*(T-1))
    (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = W) (hp : 0 < W)
    (hsink : 0 < w (globalSink O))
    (closed : ∀ u, 0 < w u → ∀ y ∈ nextSet O u, 0 < w y)
    (vis : ∀ u, 0 < w u → Visit O a u)
    (stop : 0 ≤ e (globalSink O))
    (step : ∀ u, 0 < w u → (nextSet O u).card ≠ 0 →
      1 + (∑ y ∈ nextSet O u, e y) / ((nextSet O u).card:ℝ) ≤ e u)
    (hl : ∀ u, 0 < w u → lo (w u) ≤ log (w u))
    (hh : ∀ u, 0 < w u → log (w u) ≤ hi (w u))
    (he : ∀ u, 0 < w u → ∀ v ∈ nextSet O u, lo (w u+w v) ≤ log (w u+w v))
    (hC : lo C ≤ log C ∧ log C ≤ hi C) (hW : log W ≤ hi W)
    (hlog : ∀ u, 0 < w u → (w u = C ∧ e u = 0) ∨ L*e u ≤ lo (w u) - hi C)
    (peak : ∀ u, 0 < w u → e u ≤ M) (hM : M ≤ T)
    (speed : beta t*n ≤ K) (hb : 1 ≤ b) (split : r ≤ b ∨ 1 + M + K*(r-b) ≤ T)
    (hg : hi W - lo C + b*(hi W-lowerValue O w lo hi/W) ≤ blockPrice O w F - g) :
    expSteps O a ≤ T := by
  have walk := walk_upper O w e closed stop step
  have h (u : Cube n) (hu : 0 < w u) : L*expSteps O u ≤ log (w u) - log C := by
    refine (mul_le_mul_of_nonneg_left (walk u hu) hL.le).trans ?_
    rcases hlog u hu with ⟨eq,z⟩|bound
    · simp [eq,z]
    exact bound.trans (sub_le_sub (hl u hu) hC.2)
  have tcap := (add_le_add (sub_le_sub hW hC.1)
    (mul_le_mul_of_nonneg_left (sub_le_sub hW le_rfl) (zero_le_one.trans hb))).trans hg
  exact table_bound O a w R F hf hR ht ht₀ hX hr hL first hc hfee start hw hs hp hsink closed
    vis h (fun u hu => (walk u hu).trans (peak u hu)) hM speed hb split
    (block_lower O w lo hi hw closed hl hh he) tcap

end
end BlockBudget

namespace BlockBudget
open Real Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO BlockBridge
noncomputable section
variable {n : ℕ}

theorem visit_sink (O : AUSO n) (a : Cube n) : Visit O a (globalSink O) := by
  classical
  let S := univ.filter (Visit O a)
  have mem (u : Cube n) : u ∈ S ↔ Visit O a u := by simp [S]
  obtain ⟨u,hu,maxi⟩ := exists_max_image S (idx O) ⟨a,(mem a).mpr .start⟩
  have zero : (nextSet O u).card = 0 := by
    by_contra hh
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    have hm := maxi y ((mem y).mpr (.move ((mem u).mp hu) hy))
    exact (not_lt_of_ge hm) (Nat.succ_lt_succ (ahead hy).1)
  rw [count_next] at zero
  rwa [← (card_outIdx_eq_zero_iff O u).mp zero,← mem]

/-- With just the sink as the terminal block, all remaining premises
are scalar tests. No traversal of cube orientations is needed. -/
theorem sink_bound (O : AUSO n) (a : Cube n) (R F : ℕ → ℝ)
    {t t₀ X r L T : ℝ}
    (hf : ∀ d ≤ n, 0 ≤ F d) (hR : ∀ d, 0 < R d)
    (ht : 0 < t) (ht₀ : 0 < t₀) (hX : 0 < X) (hr : 1 ≤ r) (hL : 0 < L)
    (first : beta t₀*X*degree O a = 1)
    (hc : ∀ d, 1 ≤ d → d ≤ n → TerminalEntropy.charge (R d) ≤ (intercept t-L*beta t)*d)
    (hfee : ∀ d, 1 ≤ d → d ≤ n → TerminalEntropy.price (R d) ≤ F d)
    (start : initial X r t₀ + binSum F n 0 - binSum F n (degree O a) ≤ L*(T-1))
    (hT : 0 ≤ T) : expSteps O a ≤ T := by
  classical
  let s := globalSink O
  let w := fun u => if s = u then (1:ℝ) else 0
  have onlyS (u : Cube n) (hu : 0 < w u) : u = s := by
    by_contra e
    simp [w,Ne.symm e] at hu
  have stop : (outIdx O s).card = 0 := (card_outIdx_eq_zero_iff O s).mpr rfl
  have last : nextSet O s = ∅ := card_eq_zero.mp (by rw [count_next,stop])
  have atS := expSteps_eq_zero_of_card_zero O stop
  have sum : ∑ u, w u = 1 := by simp [w]
  have price : 0 ≤ blockPrice O w F :=
    sum_nonneg fun u _ => hf _ ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have value : blockValue (nextSet O) w = 0 := by
    have h (u : Cube n) : incident (nextSet O) w u = 0 := by
      by_cases e : u = s
      · subst u; simp [incident,last]
      simp [incident,w,Ne.symm e,SuffixMixture.h]
    have k (u : Cube n) : lump (w u) = 0 := by unfold w; split <;> simp [lump]
    simp [blockValue,h,k]
  refine table_bound (W := 1) (M := 0) (b := r) (g := 0) (H := 0) (C := 1)
    O a w R F hf hR ht ht₀ hX hr hL first hc hfee (by simpa using start)
    (fun u => by unfold w; split <;> norm_num) sum one_pos (by simp [w,s]) ?_ ?_ ?_ ?_
    hT le_rfl hr (Or.inl le_rfl) value.ge ?_
  · intro u hu
    rw [onlyS u hu,last]
    simp
  · intro u hu
    rw [onlyS u hu]
    exact visit_sink O a
  · intro u hu
    rw [onlyS u hu,atS]
    simp [w]
  · intro u hu
    rw [onlyS u hu,atS]
  simpa using price

end
end BlockBudget

#print axioms BlockBudget.make_prefix
#print axioms BlockBudget.budget
#print axioms BlockBudget.interval_bound
#print axioms BlockBudget.sink_bound
~~~

~~~lean
import BlockBudget
namespace NineRows
open Real Finset BlockBridge BlockBudget Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

def roundLog (k : ℕ) (x : ℝ) :=
  let y := 2^k / x - 1
  (k:ℝ)*(693148/1000000) - (2*y/(2+y)+2/3*(y/(2+y))^3)

theorem enclose (k : ℕ) (x : ℝ) (hx : 0 < x) (hu : x ≤ 2^k) :
    log x ≤ roundLog k x := by
  have a := EarlierCutoff.log_lower_cubic (2^k/x-1)
    (sub_nonneg.mpr ((one_le_div hx).mpr hu))
  rw [add_sub_cancel,log_div (by positivity) hx.ne',log_pow] at a
  have h2 : log 2 ≤ 693148/1000000 := by linarith only [log_two_lt_d9]
  unfold roundLog
  dsimp only
  linarith only [a,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)]

def trap (x : ℝ) := x/2*(1+1/(1+x))

theorem trap_log (x : ℝ) (hx : 0 ≤ x) : log (1+x) ≤ trap x := by
  let f := fun t => trap t - log (1+t)
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (t^2/(2*(1+t)^2)) t := by
    have a := hasDerivAt_id' t
    have b := a.const_add (1:ℝ)
    have nn : 1+t ≠ 0 := by positivity
    have e := ((a.div_const 2).mul (((hasDerivAt_const t (1:ℝ)).div b nn).const_add 1)).sub
      (b.log nn)
    apply HasDerivAt.congr_deriv e
    simp only [Pi.div_apply]
    field_simp
    ring
  have hf : DifferentiableOn ℝ f (Set.Ici 0) := fun t ht =>
    (d t ht).differentiableAt.differentiableWithinAt
  have mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuousOn
      (hf.mono interior_subset) ?_
    intro u hu
    rw [(d u (interior_subset hu)).deriv]
    positivity
  have a := mono (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show x ∈ Set.Ici 0 from Set.mem_Ici.mpr hx) hx
  rw [show f 0 = 0 by norm_num [f,trap]] at a
  exact sub_nonneg.mp a

theorem base_logs :
    0.4053 ≤ log (1+1/2) ∧ log (1+1/2) ≤ 0.406 ∧ log (1/2) = -log 2 := by
  have a := EarlierCutoff.log_lower_cubic (1/2) (by norm_num)
  have b := enclose 1 (1+1/2) (by norm_num) (by norm_num)
  unfold roundLog at b
  refine ⟨by linarith only [a],by linarith only [b],?_⟩
  rw [one_div,log_inv]

theorem beta_bounds : 0.549 ≤ beta (1/2) ∧ beta (1/2) ≤ 0.55 := by
  obtain ⟨a,b,c⟩ := base_logs
  unfold beta
  constructor <;> linarith only [a,b,c,log_two_gt_d9,log_two_lt_d9]

theorem rate_bound : 0.9504 ≤ intercept (1/2) - 7/10 * beta (1/2) := by
  obtain ⟨a,_,c⟩ := base_logs
  have h : 0.6931 ≤ log 2 := by linarith only [log_two_gt_d9]
  have z := mul_le_mul beta_bounds.1 h (by norm_num) (by linarith only [beta_bounds.1])
  unfold intercept
  rw [c]
  linarith only [a,z,beta_bounds.1]

end
end NineRows

namespace NineRows
open Real Finset BlockBridge BlockBudget Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

def param : ℕ → ℝ
  | 1 => 2017000/1000000
  | 2 => 506000/1000000
  | 3 => 171000/1000000
  | 4 => 62720/1000000
  | 5 => 23760/1000000
  | 6 => 9115/1000000
  | 7 => 3517/1000000
  | 8 => 1358/1000000
  | 9 => 525/1000000
  | _ => 1

def price : ℕ → ℝ
  | 1 => 110429/100000
  | 2 => 40949/100000
  | 3 => 15852/100000
  | 4 => 6087/100000
  | 5 => 2349/100000
  | 6 => 908/100000
  | 7 => 352/100000
  | 8 => 136/100000
  | 9 => 53/100000
  | _ => 0

theorem pos (d : ℕ) : 0 < param d := by unfold param; split <;> norm_num
theorem nn (d : ℕ) : 0 ≤ price d := by unfold price; split <;> norm_num

theorem row {d : ℕ} (k : ℕ) {B : ℝ}
    (hu : 1 + 1 / param d ≤ 2^k)
    (h : log (1+param d) ≤ B) (hb : B ≤ price d)
    (a : roundLog k (1+1/param d) + B / param d ≤ 0.9504*d) :
    TerminalEntropy.charge (param d) ≤
      (intercept (1/2) - 7/10 * beta (1/2))*d ∧ TerminalEntropy.price (param d) ≤ price d := by
  have hp := pos d
  exact ⟨(add_le_add (enclose k _ (by positivity) hu)
    (div_le_div_of_nonneg_right h hp.le)).trans
    (a.trans (mul_le_mul_of_nonneg_right rate_bound (Nat.cast_nonneg d))),h.trans hb⟩

set_option maxHeartbeats 1800000 in
theorem checked (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 9) :
    TerminalEntropy.charge (param d) ≤
      (intercept (1/2) - 7/10 * beta (1/2))*d ∧ TerminalEntropy.price (param d) ≤ price d := by
  interval_cases d
  · refine row 1 ?_ (enclose 2 _ (by norm_num [param]) (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 2 ?_ (enclose 1 _ (by norm_num [param]) (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 3 ?_ (trap_log _ (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 5 ?_ (trap_log _ (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 6 ?_ (trap_log _ (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 7 ?_ (trap_log _ (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 9 ?_ (trap_log _ (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 10 ?_ (trap_log _ (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]
  · refine row 11 ?_ (trap_log _ (by norm_num [param])) ?_ ?_ <;>
      norm_num [param,price,trap,roundLog]

end
end NineRows

namespace NineRows
open Real Finset BlockBridge BlockBudget Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

theorem entropy_line {x : ℝ} (hx : 0 < x) :
    SuffixMixture.h x 1 + log x ≤ 3.1*x - 1.28 := by
  have a := log_le_sub_one_of_pos (show 0 < (1+x)/(1+1/2) by positivity)
  have b := log_le_sub_one_of_pos (show 0 < (1+x)/(3*x) by positivity)
  have c := log_le_sub_one_of_pos (show 0 < 2*x by positivity)
  rw [log_div (by positivity) (by norm_num),show (1+x)/(1+1/2) = (1+x)*(2/3) by ring] at a
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hx.ne'] at b
  rw [log_mul (by norm_num) hx.ne'] at c
  have k : log 3 ≤ 1.1 := by
    rw [show (3:ℝ)=2*(1+1/2) by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_lt_d9,base_logs.2.1]
  have w := mul_le_mul_of_nonneg_right b hx.le
  rw [sub_mul _ 1,show (1+x)/(3*x)*x = (1+x)/3 by field_simp] at w
  unfold SuffixMixture.h
  rw [log_one,add_comm x 1]
  linarith only [a,w,c,mul_le_mul_of_nonneg_right k hx.le,base_logs.2.1,log_two_gt_d9]

theorem startup {x : ℝ} (hx : 0 < x) : initial x 1 (1/2) ≤ 3.1*x - 3.68 := by
  have hp : 0 < beta (1/2) := by linarith only [beta_bounds.1]
  have b : 2.4 ≤ intercept (1/2) / beta (1/2) := by
    rw [le_div_iff₀ hp,intercept,base_logs.2.2]
    have t : 0.69 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [base_logs.1,beta_bounds.2,mul_le_mul_of_nonneg_left t hp.le]
  unfold initial
  rw [show SuffixCredit.D 1 = 0 by norm_num [SuffixCredit.D],div_one]
  linarith only [entropy_line hx,b]

end
end NineRows

namespace NineRows
open Real Finset BlockBridge BlockBudget Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

set_option maxHeartbeats 2800000 in
theorem small_table (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 9) :
    3.1*(1/(0.549*d))-3.68 + binSum price 9 0 - binSum price 9 d ≤
      7/10*((8/5)^9-1) := by
  have e : binSum price 9 0 = 49.5275 := by
    norm_num [binSum,sum_range_succ,Nat.choose,price]
  rw [e]
  interval_cases d <;> norm_num [binSum,sum_range_succ,Nat.choose,price]

theorem nine (O : AUSO 9) (a : Cube 9) : expSteps O a ≤ (8/5:ℝ)^9 := by
  by_cases hd : (outIdx O a).card = 0
  · rw [expSteps_eq_zero_of_card_zero O hd]
    norm_num
  have lo : 1 ≤ degree O a := Nat.pos_of_ne_zero hd
  have up : degree O a ≤ 9 := (card_le_univ _).trans_eq (Fintype.card_fin 9)
  have hp : 0 < (degree O a:ℝ) := Nat.cast_pos.mpr lo
  let x : ℝ := 1 / (beta (1/2)*degree O a)
  have hb : 0 < beta (1/2) := by linarith only [beta_bounds.1]
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/(0.549*degree O a) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right beta_bounds.1 hp.le)
  have first : beta (1/2)*x*degree O a = 1 := by
    unfold x
    field_simp
  refine sink_bound O a param price (t := 1/2) (r := 1) (L := 7/10)
    (fun d _ => nn d) pos (by norm_num) (by norm_num) hx le_rfl (by norm_num) first
    (fun d h h' => (checked d h h').1) (fun d h h' => (checked d h h').2) ?_ (by norm_num)
  linarith only [startup hx,hx',small_table _ lo up]

end
end NineRows

namespace NineRows
open Real Finset BlockBridge BlockBudget Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

theorem growth (n : ℕ) (hn : 10 ≤ n) :
    log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n ≤ (8/5:ℝ)^n := by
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
    have nh : (10:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*(8/5) := by
      linarith only [nh]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ log 2 * exp 2 / 5 * (5/4:ℝ)^n by positivity)]

/-- Only dimensions below nine remain for the computer-assisted bound. -/
theorem from_nine {n : ℕ} (O : AUSO n) (a : Cube n) (hn : 9 ≤ n) :
    expSteps O a ≤ (8/5:ℝ)^n := by
  by_cases h : n = 9
  · subst n
    exact nine O a
  exact (TiltNumbers.all_dimensions O a).trans (growth n (by omega))

end
end NineRows

#print axioms NineRows.checked
#print axioms NineRows.startup
#print axioms NineRows.nine
#print axioms NineRows.from_nine
~~~

## Small cubes without enumeration

The following Lean supplement proves E <= (8/5)^n for n <= 3 without enumerating orientations. In dimension three it gives E <= 4. Direct enumeration in the earlier replay gives the sharper 15/4. Together with `NineRows.from_nine`, this leaves **only n = 4 through 8** to check externally for the (8/5)^n result.

### The argument in dimension three

Let s be the sink and u its opposite corner. Name the three neighbors of u in decreasing topological rank x, y, z, so an outgoing edge always points toward a higher rank. The three neighbors of s touch respectively the pairs xy, xz and yz. Call those neighbors a, b and c. Each has one edge to s. The equations used here state that the sum of E(v) - 1 - E(w) over outgoing edges v to w is zero.

* The corner u has an outgoing edge and therefore sends to x. Every successor of x has only the sink left to move to. Thus E(x) <= 2.
* If y sends to u, the only successor of u is x. Hence E(u) <= 3 and E(y) <= 4. Any neighbor of the sink receiving from z has expectation at most 3, so E(z) <= 4.
* Otherwise E(y) <= 3. If z sends to u, the only difficult case occurs when E(y) > 2. Then x must send to b. Indeed, if x did not, it would have to send to a, forcing E(a) = 1 and E(y) <= 2. Thus b also receives from z and has expectation one. This compensates for the possible contribution from u in the average at z. If z does not send to u, its successors already have expectation at most three. The corner equation with E(x) <= 2, E(y) <= 3 and E(z) <= 4 now suffices.

`ThreeWalk.three_rows` proves the scalar implications. The geometry is proved with the actual bit flips at s and its opposite corner. In dimension two, a vertex with fewer than two outgoing edges has a predecessor. Otherwise its two successors have distinct ranks. Bounding by remaining rank gives E <= 5/2. Dimensions zero and one use the maximum path length.

### Build ThreeWalk

Use EdgeDegree.lean from [4071848](https://github.com/jamesl34j/left-to-solve-biology/blob/407184858a5a6ec48b40e3ae84d0f7021e6677ca/proofs/random-edge-auso-semismooth-fitness-landscape.lean), the earlier modules and the same statement pin as in the degree budget section. Save this block as ThreeWalk.lean and compile it after BlockBudget.lean. All four checks print only propext, Classical.choice and Quot.sound. This addition by @jamesl34j retains the earlier credits and [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) license.

~~~lean
import BlockBudget
namespace ThreeWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

structure Pt where
  r : ℕ
  e : ℝ

def due (x y : Pt) := if x.r < y.r then x.e - 1 - y.e else 0

def Row (x a b c : Pt) :=
  (x.r < a.r ∨ x.r < b.r ∨ x.r < c.r) ∧ due x a + due x b + due x c = 0

def Near (a x y : Pt) := a.e - 1 + due a x + due a y = 0

variable {x y z a b c u : Pt}

theorem cap {M : ℝ} (row : Row x a b c)
    (ha : x.r < a.r → a.e ≤ M) (hb : x.r < b.r → b.e ≤ M)
    (hc : x.r < c.r → c.e ≤ M) : x.e ≤ 1+M := by
  have h := row.2
  unfold due at h
  have live := row.1
  split_ifs at h <;> grind

theorem old (h : Near a x y) (p : x.r < a.r) (q : y.r ≤ x.r) : a.e ≤ 1 := by
  unfold Near due at h
  rw [if_neg (show ¬ a.r < x.r by omega),if_neg (show ¬ a.r < y.r by omega)] at h
  linarith only [h]

theorem middle (h : Near a x y) (p : y.r < a.r) (hx : x.e ≤ 2) : a.e ≤ 2 := by
  unfold Near due at h
  rw [if_neg (show ¬ a.r < y.r by omega)] at h
  split at h <;> linarith only [h,hx]

theorem before (h : Near a x z) (p : z.r < a.r) (hx : x.e ≤ 4) : a.e ≤ 3 := by
  unfold Near due at h
  rw [if_neg (show ¬ a.r < z.r by omega)] at h
  split at h <;> linarith only [h,hx]

theorem near_bound (h : Near a x y) (hx : x.e ≤ 4) (hy : y.e ≤ 4) : a.e ≤ 4 := by
  unfold Near due at h
  split_ifs at h <;> linarith only [h,hx,hy]

/-- x,y,z are the vertices at distance two in decreasing rank order.
The vertices a,b,c touch the sink and respectively the pairs xy,xz,yz.
The remaining corner u is adjacent to all of x,y,z. -/
theorem three_rows (xy : y.r ≤ x.r) (yz : z.r ≤ y.r)
    (ha : Near a x y) (hb : Near b x z) (hc : Near c y z)
    (rx : Row x a b u) (ry : Row y a c u) (rz : Row z b c u) (ru : Row u x y z) :
    x.e ≤ 4 ∧ y.e ≤ 4 ∧ z.e ≤ 4 ∧ a.e ≤ 4 ∧ b.e ≤ 4 ∧ c.e ≤ 4 ∧ u.e ≤ 4 := by
  have ux : u.r < x.r := by have := ru.1; omega
  have bx : x.e ≤ 2 := by
    have h := cap (M := 1) rx (fun p => old ha p xy)
      (fun p => old hb p (yz.trans xy)) (fun p => by omega)
    norm_num at h
    exact h
  have x4 : x.e ≤ 4 := by linarith only [bx]
  suffices yzu : y.e ≤ 4 ∧ z.e ≤ 4 ∧ u.e ≤ 4 by
    obtain ⟨y4,z4,u4⟩ := yzu
    exact ⟨x4,y4,z4,near_bound ha x4 y4,near_bound hb x4 z4,near_bound hc y4 z4,u4⟩
  have aa := fun p => middle ha p bx
  have cc := fun p => old hc p yz
  have zstep (y4 : y.e ≤ 4) (h : z.r < u.r → u.e ≤ 3) : z.e ≤ 4 := by
    have e := cap (M := 3) rz (fun p => before hb p x4) (fun p => before hc p y4) h
    linarith only [e]
  by_cases p : y.r < u.r
  · have h : u.e ≤ 3 := by
      have h := cap (M := 2) ru (fun _ => bx) (fun _ => by omega) (fun _ => by omega)
      linarith only [h]
    have y4 : y.e ≤ 4 := by
      have t := cap (M := 3) ry (fun d => by linarith only [aa d])
        (fun d => by linarith only [cc d]) (fun _ => h)
      linarith only [t]
    exact ⟨y4,zstep y4 (fun _ => h),by linarith only [h]⟩
  have y3 : y.e ≤ 3 := by
    have q := cap (M := 2) ry aa (fun d => by linarith only [cc d]) (fun _ => by omega)
    linarith only [q]
  have y4 : y.e ≤ 4 := by linarith only [y3]
  have z4 : z.e ≤ 4 := by
    by_cases q : z.r < u.r
    · by_cases r : x.r < b.r
      · have b1 := old hb r (yz.trans xy)
        have t : u.e ≤ 4 := by
          have t := cap (M := 3) ru (fun _ => by linarith only [bx]) (fun _ => y3) (fun _ => by omega)
          linarith only [t]
        have h := rz.2
        unfold due at h
        rw [if_pos ((yz.trans xy).trans_lt r),if_pos q] at h
        split at h
        next g => linarith only [h,t,b1,before hc g y4]
        linarith only [h,t,b1]
      have r' : x.r < a.r := by have := rx.1; omega
      have y2 := cap (M := 1) ry (fun _ => old ha r' xy) cc (fun _ => by omega)
      apply zstep y4
      intro _
      have h := cap (M := 2) ru (fun _ => bx)
        (fun _ => by linarith only [y2]) (fun _ => by omega)
      linarith only [h]
    exact zstep y4 (fun _ => by omega)
  refine ⟨y4,z4,?_⟩
  have e := ru.2
  unfold due at e
  rw [if_pos ux] at e
  split_ifs at e <;> linarith only [bx,y3,z4,e]

end
end ThreeWalk

namespace ThreeWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

abbrev V := Cube 3
abbrev I := Fin 3

def point (O : AUSO 3) (v : V) : Pt := ⟨idx O v,expSteps O v⟩

theorem arrow (O : AUSO 3) (v : V) (i : I) :
    (point O v).r < (point O (flipAt v i)).r ↔ i ∈ outIdx O v := by
  change idx O v < idx O (flipAt v i) ↔ _
  rw [mem_outIdx_iff]
  constructor
  · intro h
    by_contra he
    have rev : O.orient (flipAt v i) i = true := by
      rw [O.consistent,Bool.eq_false_iff.mpr he]
      rfl
    have b := topoRank_lt_of_orient O rev
    rw [flipAt_involutive] at b
    exact (not_lt_of_gt b) (Nat.lt_of_succ_lt_succ h)
  intro h
  exact Nat.succ_lt_succ (topoRank_lt_of_orient O h)

theorem covers (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (univ : Finset I) = {i,j,k} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [ij,ik,jk,I]

theorem equation (O : AUSO 3) (v : V) (i j k : I) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (ne : v ≠ globalSink O) :
    Row (point O v) (point O (flipAt v i)) (point O (flipAt v j)) (point O (flipAt v k)) := by
  have hd : (outIdx O v).card ≠ 0 := mt (card_outIdx_eq_zero_iff O v).mp ne
  have all := covers i j k ij ik jk
  constructor
  · obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
    have hh : l ∈ ({i,j,k} : Finset I) := all ▸ mem_univ l
    simp only [mem_insert,mem_singleton] at hh
    rw [arrow,arrow,arrow]
    rcases hh with rfl|rfl|rfl <;> tauto
  have z : ∑ l : I, due (point O v) (point O (flipAt v l)) = 0 := by
    simp_rw [due,arrow]
    rw [← sum_filter,show (univ.filter (fun l => l ∈ outIdx O v)) = outIdx O v by ext; simp]
    simp only [point]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have pos : ((outIdx O v).card:ℝ) ≠ 0 := by exact_mod_cast hd
    rw [expSteps_bellman O hd,add_sub_cancel_left,mul_div_cancel₀ _ pos,sub_self]
  rw [all,sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),sum_singleton,← add_assoc] at z
  exact z

def opposite (v : V) : V := fun i => !(v i)

theorem other (s : V) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    flipAt (flipAt s i) j = flipAt (opposite s) k := by
  funext l
  have h : l ∈ ({i,j,k} : Finset I) := by rw [← covers i j k ij ik jk]; exact mem_univ l
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> simp [flipAt,opposite,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]

theorem far (s : V) (i : I) : flipAt (opposite s) i ≠ s := by
  obtain ⟨j,hj⟩ := exists_ne i
  intro he
  have h := congrFun he j
  rw [flipAt_ne_coord _ hj] at h
  simp [opposite] at h

end
end ThreeWalk

namespace ThreeWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

def layer1 (O : AUSO 3) (i : I) := point O (flipAt (globalSink O) i)
def layer2 (O : AUSO 3) (i : I) := point O (flipAt (opposite (globalSink O)) i)
def top (O : AUSO 3) := point O (opposite (globalSink O))

theorem sink_angle (O : AUSO 3) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Near (layer1 O i) (layer2 O j) (layer2 O k) := by
  let s := globalSink O
  have ne := flipAt_ne s i
  have e := (equation O (flipAt s i) i k j ik ij jk.symm ne).2
  rw [flipAt_involutive,other s i k j ik ij jk.symm,other s i j k ij ik jk] at e
  have hs : (point O (flipAt s i)).r < (point O s).r := by
    change idx O _ < idx O (globalSink O)
    apply lt_of_le_of_ne
    · rw [idx_last]
      exact (topoRank O _).isLt
    exact fun he => ne (idx_inj O he)
  have stop : expSteps O s = 0 :=
    expSteps_eq_zero_of_card_zero O ((card_outIdx_eq_zero_iff O s).mpr rfl)
  rw [due,if_pos hs,show (point O s).e = 0 from stop,sub_zero] at e
  exact e

theorem far_row (O : AUSO 3) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Row (layer2 O i) (layer1 O j) (layer1 O k) (top O) := by
  let s := globalSink O
  have e := equation O _ k j i jk.symm ik.symm ij.symm (far s i)
  rw [flipAt_involutive,other (opposite s) i k j ik ij jk.symm,
    other (opposite s) i j k ij ik jk,show opposite (opposite s) = s by funext l; simp [opposite]] at e
  exact e

theorem corner_row (O : AUSO 3) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Row (top O) (layer2 O i) (layer2 O j) (layer2 O k) := by
  have ne : opposite (globalSink O) ≠ globalSink O := by
    intro h
    have e := congrFun h 0
    simp [opposite] at e
  exact equation O _ i j k ij ik jk ne

theorem choose_order (f : I → ℕ) :
    ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f j ≤ f i ∧ f k ≤ f j := by
  by_cases xy : f 1 ≤ f 0
  · by_cases yz : f 2 ≤ f 1
    · exact ⟨0,1,2,by decide,by decide,by decide,xy,yz⟩
    by_cases xz : f 2 ≤ f 0
    · exact ⟨0,2,1,by decide,by decide,by decide,xz,by omega⟩
    exact ⟨2,0,1,by decide,by decide,by decide,by omega,xy⟩
  by_cases xz : f 2 ≤ f 0
  · exact ⟨1,0,2,by decide,by decide,by decide,by omega,xz⟩
  by_cases yz : f 2 ≤ f 1
  · exact ⟨1,2,0,by decide,by decide,by decide,yz,by omega⟩
  exact ⟨2,1,0,by decide,by decide,by decide,by omega,by omega⟩

end
end ThreeWalk

namespace ThreeWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

theorem cover (s v : V) : v = s ∨ v = opposite s ∨
    (∃ i : I, v = flipAt s i) ∨ (∃ i : I, v = flipAt (opposite s) i) := by
  have bits (i : I) : v i = s i ∨ v i = !(s i) := by
    cases v i <;> cases s i <;> decide
  have ext (w : V) (a : v 0 = w 0) (b : v 1 = w 1) (c : v 2 = w 2) : v = w := by
    funext i
    fin_cases i
    · exact a
    · exact b
    exact c
  rcases bits 0 with a|a <;> rcases bits 1 with b|b <;> rcases bits 2 with c|c
  · exact Or.inl (ext _ a b c)
  · right; right; left; use 2
    apply ext <;> simp [flipAt,a,b,c]
  · right; right; left; use 1
    apply ext <;> simp [flipAt,a,b,c]
  · right; right; right; use 0
    apply ext <;> simp [flipAt,opposite,a,b,c]
  · right; right; left; use 0
    apply ext <;> simp [flipAt,a,b,c]
  · right; right; right; use 1
    apply ext <;> simp [flipAt,opposite,a,b,c]
  · right; right; right; use 2
    apply ext <;> simp [flipAt,opposite,a,b,c]
  exact Or.inr (Or.inl (ext _ a b c))

theorem three (O : AUSO 3) (v : V) : expSteps O v ≤ 4 := by
  obtain ⟨i,j,k,ij,ik,jk,xy,yz⟩ := choose_order (fun i => (layer2 O i).r)
  have ah := sink_angle O k i j ik.symm jk.symm ij
  have bh := sink_angle O j i k ij.symm jk ik
  have ch := sink_angle O i j k ij ik jk
  obtain ⟨x,y,z,a,b,c,u⟩ := three_rows xy yz ah bh ch
    (far_row O i k j ik ij jk.symm) (far_row O j k i jk ij.symm ik.symm)
    (far_row O k j i jk.symm ik.symm ij.symm) (corner_row O i j k ij ik jk)
  have labels (l : I) : l = i ∨ l = j ∨ l = k := by
    have h : l ∈ ({i,j,k} : Finset I) := by rw [← covers i j k ij ik jk]; exact mem_univ l
    simpa only [mem_insert,mem_singleton] using h
  rcases cover (globalSink O) v with rfl|rfl|⟨l,rfl⟩|⟨l,rfl⟩
  · rw [expSteps_eq_zero_of_card_zero O ((card_outIdx_eq_zero_iff O _).mpr rfl)]
    norm_num
  · exact u
  · rcases labels l with rfl|rfl|rfl
    · exact c
    · exact b
    exact a
  rcases labels l with rfl|rfl|rfl
  · exact x
  · exact y
  exact z

end
end ThreeWalk

namespace ThreeWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

open MetricWalk

theorem index_bound (O : AUSO 2) (v : Cube 2) :
    expSteps O v ≤ 4 - (idx O v:ℝ) := by
  let e := fun u => 4 - (idx O u:ℝ)
  have step (u : Cube 2) (_ : 0 < (1:ℝ)) (hd : (nextSet O u).card ≠ 0) :
      1 + (∑ y ∈ nextSet O u, e y) / ((nextSet O u).card:ℝ) ≤ e u := by
    have hp : 0 < ((nextSet O u).card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have h : ∑ y ∈ nextSet O u, e y ≤ ∑ _y ∈ nextSet O u, (e u - 1) := by
      refine sum_le_sum fun y hy => ?_
      have a : idx O u + 1 ≤ idx O y := Nat.succ_lt_succ (ahead hy).1
      have b : (idx O u:ℝ) + 1 ≤ idx O y := by exact_mod_cast a
      unfold e
      linarith
    rw [sum_const,nsmul_eq_mul] at h
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hp,mul_comm]
    exact h
  exact BlockBudget.walk_upper O (fun _ => 1) e (fun _ _ _ _ => one_pos)
    (by unfold e; rw [idx_last]; norm_num) step v one_pos

theorem two (O : AUSO 2) (v : Cube 2) : expSteps O v ≤ 5/2 := by
  by_cases h : (outIdx O v).card < 2
  · obtain ⟨u,hu,_,_⟩ := TiltFlow.predecessor O v h
    have p : 1 ≤ idx O u := Nat.succ_pos _
    have b : (2:ℝ) ≤ idx O v := by exact_mod_cast (show 2 ≤ idx O v by omega)
    linarith only [b,index_bound O v]
  have eq : outIdx O v = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin]; omega)
  have p (i : Fin 2) : 2 ≤ idx O (flipAt v i) := by
    have ht := topoRank_lt_of_orient O ((mem_outIdx_iff O v i).mp (by rw [eq]; simp))
    unfold idx
    omega
  have ne : idx O (flipAt v 0) ≠ idx O (flipAt v 1) :=
    fun e => (show (0 : Fin 2) ≠ 1 by decide) (flipAt_inj _ (idx_inj O e))
  have s : (5:ℝ) ≤ (idx O (flipAt v 0):ℝ) + idx O (flipAt v 1) := by
    exact_mod_cast (show 5 ≤ idx O (flipAt v 0) + idx O (flipAt v 1) by
      have := p 0
      have := p 1
      omega)
  rw [expSteps_bellman O (by omega),eq,Fin.sum_univ_two,card_univ,Fintype.card_fin]
  push_cast
  linarith only [s,index_bound O (flipAt v 0),index_bound O (flipAt v 1)]

end
end ThreeWalk

namespace ThreeWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

theorem through_three {n : ℕ} (O : AUSO n) (v : Cube n) (h : n ≤ 3) :
    expSteps O v ≤ (8/5:ℝ)^n := by
  interval_cases n
  · exact (expSteps_le_pow_sub_one O v).trans (by norm_num)
  · exact (expSteps_le_pow_sub_one O v).trans (by norm_num)
  · exact (two O v).trans (by norm_num)
  exact (three O v).trans (by norm_num)

end
end ThreeWalk

#print axioms ThreeWalk.three_rows
#print axioms ThreeWalk.three
#print axioms ThreeWalk.two
#print axioms ThreeWalk.through_three
~~~

## Remaining finite checks

**Entry point for review.** See `FiniteRemainder.reduce_all` at the end of the second Lean block below. It proves the (8/5)^n bound for every start **conditional on coverage** in dimensions four through eight. The hypothesis is explicit and involves no expected walk lengths. I have checked the hypothesis by mathematical reasoning with external programs. It remains outside Lean. The fully formal all-dimension result in [#696 at 4071848](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/407184858a5a6ec48b40e3ae84d0f7021e6677ca) is (5/3)^n. Both results are relative to the definitions of the proposed statement in #12.

### The price tables

`PriceCheck` proves the fee and initial inequalities for all starts in dimensions five through eight. It uses precisely the integer fees and rebates in strict160.c, in units of one millionth. It supplies its own rational witnesses R for those fees. There is no need to trust the root search in termTables.py.

For x >= 1 write u = (x-1)/(x+1). The first ten terms of twice the odd-power series for atanh(u) give a lower bound for log x. The derivative of the residual after k terms is 2 u^(2k)/(1-u^2). Applying this lower bound to x/2^j or 2^j/x and using the two bounds for log 2 supplies directed estimates. `PriceCheck.move_up` gives a supporting line for h(x,r) at a rational upper endpoint y of x. This permits outward rounding in the start cost. The log bounds, normalized fees, comparison by starting degree and the choice of terminal scale are all proved in Lean. No floating point calculations enter the Lean proof.

`FiniteRemainder.EndTest` records a closed support containing the sink and a supersolution e of the walk recurrence there. The peak of e must pass the target. If the start is in the support, this suffices, including when the search exhausts the reachable set. Otherwise `Saved` requires a reachable support and one-sided bounds implementing the entropy test with the applicable scale. The proof accepts either alternative for each orientation and start. The terminals need not be the same for all starts.

Build the previous supplements with EdgeDegree at 4071848. Save the first block as PriceCheck.lean and compile after BlockBudget. Save the second as FiniteRemainder.lean and compile after PriceCheck, NineRows and ThreeWalk. The seven new axiom checks report only propext, Classical.choice and Quot.sound. The same attribution and [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) apply, including [Darby Bailey's entropy method, desk #13139](https://github.com/darbybailey/left-to-solve-biology/blob/682cf893a0168a0fc5d4552d99e1d9ed4b342e22/notes/random-edge-auso-semismooth-fitness-landscape/darbybailey-1.md). These additions and the second program are by @jamesl34j.

~~~lean
import BlockBudget
namespace PriceCheck
open Real Finset BlockBridge BlockBudget
noncomputable section

def series (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => series x k + 2*x^(2*k+1)/(2*(k:ℝ)+1)

def remainder (k : ℕ) (x : ℝ) := log (1+x) - log (1-x) - series x k

theorem deriv (k : ℕ) (x : ℝ) (h : 0 ≤ x) (hu : x < 1) :
    HasDerivAt (remainder k) (2*x^(2*k)/((1+x)*(1-x))) x := by
  have a := hasDerivAt_id' x
  have p : 1-x ≠ 0 := by linarith
  have q : 1+x ≠ 0 := by positivity
  induction k with
  | zero =>
    have t := (((a.const_add 1).log q).sub ((a.const_sub 1).log p)).sub_const 0
    apply HasDerivAt.congr_deriv t
    field_simp
    ring
  | succ k ih =>
    have t := ih.sub (((a.pow (2*k+1)).const_mul 2).div_const (2*(k:ℝ)+1))
    rw [show remainder (k+1) =
      (remainder k - fun y : ℝ => 2*y^(2*k+1)/(2*(k:ℝ)+1)) by
        funext y; simp only [Pi.sub_apply,remainder,series];ring]
    apply HasDerivAt.congr_deriv t
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [Nat.mul_succ,pow_add]
    field_simp
    ring

theorem below (x : ℝ) (hx : 1 ≤ x) :
    series ((x-1)/(x+1)) 10 ≤ log x := by
  let t := (x-1)/(x+1)
  have xp : 0 < x := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hu : t < 1 := (div_lt_one (by linarith : 0 < x+1)).mpr (by linarith)
  have hd : DifferentiableOn ℝ (remainder 10) (Set.Ico 0 1) :=
    fun u h => (deriv 10 u h.1 h.2).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn (remainder 10) (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro u h
    have hh : u ∈ Set.Ico (0:ℝ) 1 := interior_subset h
    rw [(deriv 10 u hh.1 hh.2).deriv]
    have := hh.1
    have := sub_pos.mpr hh.2
    positivity
  have b := hm (Set.mem_Ico.mpr ⟨le_rfl,zero_lt_one⟩) (Set.mem_Ico.mpr ⟨ht,hu⟩) ht
  rw [show remainder 10 0 = 0 by norm_num [remainder,series],remainder,
    ← log_div (by positivity) (sub_pos.mpr hu).ne',
    show (1+t)/(1-t)=x by unfold t; field_simp;ring] at b
  exact sub_nonneg.mp b

def low (x : ℝ) (k : ℕ) :=
  k * (0.693147180:ℝ) + series ((x-2^k)/(x+2^k)) 10
def high (x : ℝ) (k : ℕ) :=
  k * (0.693147181:ℝ) - series ((2^k-x)/(2^k+x)) 10

theorem lo (x : ℝ) (k : ℕ) (hx : 2^k ≤ x) : low x k ≤ log x := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have e := below (x/2^k) ((one_le_div (by positivity)).mpr hx)
  rw [log_div hp.ne' (by positivity),log_pow,
    show (x/2^k-1)/(x/2^k+1) = (x-2^k)/(x+2^k) by field_simp] at e
  unfold low
  linarith only [e,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k)]

theorem hi (x : ℝ) (k : ℕ) (hx : 0 < x) (ht : x ≤ 2^k) : log x ≤ high x k := by
  have e := below (2^k/x) ((one_le_div hx).mpr ht)
  rw [log_div (by positivity) hx.ne',log_pow,
    show (2^k/x-1)/(2^k/x+1) = (2^k-x)/(2^k+x) by field_simp] at e
  unfold high
  linarith only [e,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k)]

end
end PriceCheck

namespace PriceCheck
open Real Finset BlockBridge BlockBudget
noncomputable section

theorem beta_log {t : ℝ} (ht : 0 < t) : beta t = t*log (1+1/t) := by
  rw [beta,show 1+1/t = (1+t)/t by field_simp; ring,log_div (by positivity) ht.ne']

theorem rate {t L A : ℝ} (ht : 0 < t) (k j : ℕ)
    (hx : 2^k ≤ 1+1/t) (hy : 1+1/t ≤ 2^(k+1)) (hz : 2^j ≤ 1/t)
    (hp : 0 ≤ 1+low (1/t) j-L)
    (ha : A ≤ low (1+t) 0+t*low (1+1/t) k*(1+low (1/t) j-L))
    (hb : t*high (1+1/t) (k+1) ≤ 0.56) :
    A ≤ intercept t - L*beta t ∧ beta t ≤ 0.56 := by
  have pl := lo (1+t) 0 (by simp; linarith)
  have bl := mul_le_mul_of_nonneg_left (lo _ k hx) ht.le
  rw [← beta_log ht] at bl
  have b := lo _ j hz
  rw [show log (1/t) = -log t by rw [one_div,log_inv]] at b
  have h := mul_le_mul bl (show 1+low (1/t) j-L ≤ 1-log t-L by linarith only [b])
    hp (beta_positive t ht).le
  refine ⟨?_,?_⟩
  · unfold intercept
    linarith only [ha,pl,h]
  rw [beta_log ht]
  exact (mul_le_mul_of_nonneg_left (hi _ (k+1) (by positivity) hy) ht.le).trans hb

theorem entry {r A f : ℝ} {d : ℕ} (k m : ℕ) (hr : 0 < r)
    (ha : 1+1/r ≤ 2^k) (hb : 1+r ≤ 2^m)
    (hc : high (1+1/r) k + high (1+r) m / r ≤ A*d)
    (hp : high (1+r) m ≤ f) :
    TerminalEntropy.charge r ≤ A*d ∧ TerminalEntropy.price r ≤ f := by
  have le := hi _ m (by positivity) hb
  exact ⟨(add_le_add (hi _ k (by positivity) ha)
    (div_le_div_of_nonneg_right le hr.le)).trans hc,le.trans hp⟩

set_option maxHeartbeats 2000000 in
theorem rate680 :
    (96201167:ℝ)/100000000 ≤ intercept (507/1000) - 680/1000*beta (507/1000) ∧
    beta (507/1000) ≤ 0.56 := by
  refine rate (by norm_num) 1 0 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [high,low,series]

def param680 : ℕ → ℝ
  | 1 => 19738782556/10000000000
  | 2 => 4911650061/10000000000
  | 3 => 1639481700/10000000000
  | 4 => 596787189/10000000000
  | 5 => 223947500/10000000000
  | _ => 1

def fee680 : ℕ → ℝ
  | 1 => 1089867/1000000
  | 2 => 399558/1000000
  | 3 => 151818/1000000
  | 4 => 57966/1000000
  | 5 => 22148/1000000
  | _ => 0

set_option maxHeartbeats 8000000 in
theorem rows680 (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 5) :
    TerminalEntropy.charge (param680 d) ≤
      (intercept (507/1000)-680/1000*beta (507/1000))*d ∧
    TerminalEntropy.price (param680 d) ≤ fee680 d := by
  suffices h : TerminalEntropy.charge (param680 d) ≤ 96201167/100000000*d ∧
      TerminalEntropy.price (param680 d) ≤ fee680 d from
    ⟨h.1.trans (mul_le_mul_of_nonneg_right rate680.1 (Nat.cast_nonneg _)),h.2⟩
  interval_cases d
  · refine entry 1 2 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param680,fee680,high,series]
  · refine entry 2 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param680,fee680,high,series]
  · refine entry 3 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param680,fee680,high,series]
  · refine entry 5 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param680,fee680,high,series]
  · refine entry 6 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param680,fee680,high,series]

set_option maxHeartbeats 2000000 in
theorem rate750 :
    (92389076:ℝ)/100000000 ≤ intercept (472/1000) - 750/1000*beta (472/1000) ∧
    beta (472/1000) ≤ 0.56 := by
  refine rate (by norm_num) 1 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [high,low,series]

def param750 : ℕ → ℝ
  | 1 => 21170017315/10000000000
  | 2 => 5398544126/10000000000
  | 3 => 1856058004/10000000000
  | 4 => 698490807/10000000000
  | 5 => 271608660/10000000000
  | 6 => 106946930/10000000000
  | 7 => 42318763/10000000000
  | _ => 1

def fee750 : ℕ → ℝ
  | 1 => 1136872/1000000
  | 2 => 431688/1000000
  | 3 => 170254/1000000
  | 4 => 67518/1000000
  | 5 => 26799/1000000
  | 6 => 10638/1000000
  | 7 => 4223/1000000
  | _ => 0

set_option maxHeartbeats 8000000 in
theorem rows750 (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 7) :
    TerminalEntropy.charge (param750 d) ≤
      (intercept (472/1000)-750/1000*beta (472/1000))*d ∧
    TerminalEntropy.price (param750 d) ≤ fee750 d := by
  suffices h : TerminalEntropy.charge (param750 d) ≤ 92389076/100000000*d ∧
      TerminalEntropy.price (param750 d) ≤ fee750 d from
    ⟨h.1.trans (mul_le_mul_of_nonneg_right rate750.1 (Nat.cast_nonneg _)),h.2⟩
  interval_cases d
  · refine entry 1 2 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param750,fee750,high,series]
  · refine entry 2 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param750,fee750,high,series]
  · refine entry 3 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param750,fee750,high,series]
  · refine entry 4 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param750,fee750,high,series]
  · refine entry 6 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param750,fee750,high,series]
  · refine entry 7 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param750,fee750,high,series]
  · refine entry 8 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param750,fee750,high,series]

set_option maxHeartbeats 2000000 in
theorem rate700 :
    (95101194:ℝ)/100000000 ≤ intercept (497/1000) - 700/1000*beta (497/1000) ∧
    beta (497/1000) ≤ 0.56 := by
  refine rate (by norm_num) 1 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [high,low,series]

def param700 : ℕ → ℝ
  | 1 => 20137543026/10000000000
  | 2 => 5046613989/10000000000
  | 3 => 1699039883/10000000000
  | 4 => 624460429/10000000000
  | 5 => 236757169/10000000000
  | 6 => 90816159/10000000000
  | 7 => 34989521/10000000000
  | 8 => 13506111/10000000000
  | _ => 1

def fee700 : ℕ → ℝ
  | 1 => 1103187/1000000
  | 2 => 408568/1000000
  | 3 => 156922/1000000
  | 4 => 60574/1000000
  | 5 => 23400/1000000
  | 6 => 9041/1000000
  | 7 => 3493/1000000
  | 8 => 1350/1000000
  | _ => 0

set_option maxHeartbeats 8000000 in
theorem rows700 (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 8) :
    TerminalEntropy.charge (param700 d) ≤
      (intercept (497/1000)-700/1000*beta (497/1000))*d ∧
    TerminalEntropy.price (param700 d) ≤ fee700 d := by
  suffices h : TerminalEntropy.charge (param700 d) ≤ 95101194/100000000*d ∧
      TerminalEntropy.price (param700 d) ≤ fee700 d from
    ⟨h.1.trans (mul_le_mul_of_nonneg_right rate700.1 (Nat.cast_nonneg _)),h.2⟩
  interval_cases d
  · refine entry 1 2 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]
  · refine entry 2 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]
  · refine entry 3 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]
  · refine entry 5 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]
  · refine entry 6 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]
  · refine entry 7 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]
  · refine entry 9 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]
  · refine entry 10 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param700,fee700,high,series]

end
end PriceCheck

namespace PriceCheck
open Real Finset BlockBridge BlockBudget
noncomputable section

/-- Move the start to a rational upper endpoint. -/
theorem move_up {x y r : ℝ} (hx : 0 < x) (hr : 0 < r) (le : x ≤ y) :
    SuffixMixture.h x r + log (x/r) ≤
      (r+1)*log (1+y/r)+y*log (1+r/y)-log (1+r/y) := by
  have hy := hx.trans_le le
  have a := log_le_sub_one_of_pos (show 0 < (x+r)/(y+r) by positivity)
  have b := log_le_sub_one_of_pos (show 0 < (x+r)*y/((y+r)*x) by positivity)
  rw [log_div (by positivity) (by positivity)] at a
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hy.ne',
    log_mul (by positivity) hx.ne'] at b
  have h : r*((x+r)/(y+r)-1)+x*((x+r)*y/((y+r)*x)-1) = 0 := by field_simp; ring
  have k := Real.log_nonneg (show 1 ≤ (y+r)/y from (one_le_div hy).mpr (by linarith))
  rw [log_div (by positivity) hy.ne'] at k
  unfold SuffixMixture.h
  rw [show 1+y/r=(y+r)/r by field_simp;ring,show 1+r/y=(y+r)/y by field_simp,
    log_div hx.ne' hr.ne',log_div (by positivity) hr.ne',log_div (by positivity) hy.ne']
  linarith only [h,mul_le_mul_of_nonneg_left a hr.le,mul_le_mul_of_nonneg_left b hx.le,
    mul_le_mul_of_nonneg_right le k,log_le_log hx le]

theorem start_row {t r x B : ℝ} {d : ℕ} (y q : ℝ) (k j z w : ℕ)
    (hx : 0 < x) (first : beta t*x*d = 1)
    (ht : 0 < t) (hr : 0 < r) (hy : 0 < y) (hq : 0 ≤ q) (hs : t ≤ 1)
    (h1 : 2^k ≤ 1+1/t) (h2 : 1+1/t ≤ 2^(k+1))
    (h3 : 2^j ≤ 1+r/y) (h4 : 1+r/y ≤ 2^(j+1))
    (h5 : 1+y/r ≤ 2^z) (h6 : r ≤ 2^w)
    (h7 : 1 ≤ t*low (1+1/t) k*y*d)
    (h8 : q*(t*high (1+1/t) (k+1)) ≤ low (1+t) 0)
    (cost : (r+1)*high r w - 2*(r-1) +
      ((r+1)*high (1+y/r) z+y*high (1+r/y) (j+1)-low (1+r/y) j)
      - (q+1+low (1/t) 0) ≤ B) :
    initial x r t ≤ B := by
  have hp := beta_positive _ ht
  have p : 0 < (d:ℝ) := by
    by_contra! hn
    linarith only [first,mul_nonpos_of_nonneg_of_nonpos (mul_pos hp hx).le hn]
  have yl := mul_le_mul_of_nonneg_left (lo _ k h1) ht.le
  have yu := mul_le_mul_of_nonneg_left (hi _ (k+1) (by positivity) h2) ht.le
  rw [← beta_log ht] at yl yu
  have hxy : x ≤ y := by
    have t := h7.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right yl hy.le) p.le)
    apply le_of_mul_le_mul_left _ (mul_pos hp p)
    linarith only [first,t]
  have e : q*beta t ≤ log (1+t) :=
    (mul_le_mul_of_nonneg_left yu hq).trans (h8.trans (lo _ 0 (by simp; linarith)))
  have f := lo (1/t) 0 (by rw [pow_zero,one_le_div ht];exact hs)
  rw [show log (1/t) = -log t by rw [one_div,log_inv]] at f
  have a : q+1+low (1/t) 0 ≤ intercept t / beta t := by
    rw [le_div_iff₀ hp,intercept]
    linarith only [e,mul_le_mul_of_nonneg_right f hp.le]
  have b := sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (hi _ z (by positivity) h5) (by positivity : 0 ≤ r+1))
    (mul_le_mul_of_nonneg_left (hi _ (j+1) (by positivity) h4) hy.le)) (lo _ j h3)
  have g := mul_le_mul_of_nonneg_left (hi _ w hr h6) (by positivity : 0 ≤ r+1)
  unfold initial SuffixCredit.D
  linarith only [a,b,g,move_up hx hr hxy,cost]

end
end PriceCheck

namespace PriceCheck
open Real Finset BlockBridge BlockBudget
noncomputable section

def angle : ℕ → ℝ
  | 1 => 575/1000
  | 2 => 925/1000
  | 3 => 725/1000
  | 4 => 600/1000
  | _ => 500/1000

def initScale : ℕ → ℝ
  | 1 => 1
  | 2 => 2
  | 3 => 11/5
  | _ => 9/4

def limit : ℕ → ℝ
  | 1 => 1/10000
  | 2 => -13669/10000
  | 3 => -21442/10000
  | 4 => -26701/10000
  | 5 => -30617/10000
  | 6 => -33683/10000
  | 7 => -36177/10000
  | 8 => -38268/10000
  | _ => 0

set_option maxHeartbeats 12000000 in
theorem initial_upper (s : ℕ) (hl : 1 ≤ s) (hu : s ≤ 8) (x : ℝ) (hx : 0 < x)
    (first : beta (angle s)*x*s = 1) :
    initial x (initScale s) (angle s) ≤ limit s := by
  interval_cases s
  · refine start_row (172595/100000) (78401/100000) 1 0 2 0
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]
  · refine start_row (73755/100000) (96607/100000) 1 1 1 1
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]
  · refine start_row (53042/100000) (86759/100000) 1 2 1 2
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]
  · refine start_row (42482/100000) (79864/100000) 1 2 1 2
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]
  · refine start_row (36410/100000) (73814/100000) 1 2 1 2
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]
  · refine start_row (30342/100000) (73814/100000) 1 3 1 2
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]
  · refine start_row (26007/100000) (73814/100000) 1 3 1 2
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]
  · refine start_row (22756/100000) (73814/100000) 1 3 1 2
      hx first ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [angle,initScale,limit,high,low,series]

def fee (n : ℕ) := if n = 5 then fee680 else if n = 8 then fee700 else fee750
def param (n : ℕ) := if n = 5 then param680 else if n = 8 then param700 else param750
def tilt (n : ℕ) : ℝ := if n = 5 then 507/1000 else if n = 8 then 497/1000 else 472/1000
def coeff (n : ℕ) : ℝ := if n = 5 then 680/1000 else if n = 8 then 700/1000 else 750/1000
def rebate (n : ℕ) : ℝ :=
  if n = 5 then 241/100 else if n = 6 then 3447/1000 else if n = 7 then 3815/1000 else 263/100

set_option maxHeartbeats 6000000 in
theorem pay (n s : ℕ) (hl : 5 ≤ n) (hu : n ≤ 8) (hs : 1 ≤ s) (hp : s ≤ n) :
    limit s + binSum (fee n) n 0 - binSum (fee n) n s - rebate n ≤
      coeff n*((8/5:ℝ)^n-1) := by
  interval_cases n <;> interval_cases s <;>
    norm_num [limit,fee,rebate,coeff,binSum,sum_range_succ,Nat.choose,fee680,fee700,fee750]

end
end PriceCheck

namespace PriceCheck
open Real Finset BlockBridge BlockBudget
noncomputable section

open Bio.RandomEdgeAUSO SuffixAUSO MetricWalk

theorem rates (n : ℕ) (lower : 5 ≤ n) (upper : n ≤ 8) :
    beta (tilt n) ≤ 0.56 ∧
    ∀ d, 1 ≤ d → d ≤ n →
      TerminalEntropy.charge (param n d) ≤ (intercept (tilt n)-coeff n*beta (tilt n))*d ∧
      TerminalEntropy.price (param n d) ≤ fee n d := by
  interval_cases n
  · exact ⟨rate680.2,rows680⟩
  · exact ⟨rate750.2,fun d h e => rows750 d h (by omega)⟩
  · exact ⟨rate750.2,rows750⟩
  exact ⟨rate700.2,rows700⟩

theorem initial_pos (s : ℕ) : 0 < angle s := by unfold angle; split <;> norm_num

theorem initial_range (s : ℕ) : 1 ≤ initScale s ∧ initScale s ≤ 9/4 := by
  unfold initScale
  split <;> norm_num

/-- All prices and constants are fixed. A valid block checked against
the two stopping tests suffices at each start. -/
theorem terminal_test {n : ℕ} (lower : 5 ≤ n) (upper : n ≤ 8)
    (O : AUSO n) (a : Cube n) (w e : Cube n → ℝ) (lo hi : ℝ → ℝ)
    {W M b C : ℝ}
    (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = W) (hp : 0 < W)
    (hsink : 0 < w (globalSink O))
    (closed : ∀ u, 0 < w u → ∀ y ∈ nextSet O u, 0 < w y)
    (vis : ∀ u, 0 < w u → Visit O a u)
    (stop : 0 ≤ e (globalSink O))
    (step : ∀ u, 0 < w u → (nextSet O u).card ≠ 0 →
      1 + (∑ y ∈ nextSet O u, e y) / ((nextSet O u).card:ℝ) ≤ e u)
    (hl : ∀ u, 0 < w u → lo (w u) ≤ log (w u))
    (hh : ∀ u, 0 < w u → log (w u) ≤ hi (w u))
    (he : ∀ u, 0 < w u → ∀ v ∈ nextSet O u, lo (w u+w v) ≤ log (w u+w v))
    (hC : lo C ≤ log C ∧ log C ≤ hi C) (hW : log W ≤ hi W)
    (hlog : ∀ u, 0 < w u → (w u = C ∧ e u = 0) ∨ coeff n*e u ≤ lo (w u) - hi C)
    (peak : ∀ u, 0 < w u → e u ≤ M) (hM : M ≤ (8/5:ℝ)^n)
    (split : b = 9/4 ∨ b = 1 ∧ 1 + M + 0.70*n ≤ (8/5:ℝ)^n)
    (hg : hi W - lo C + b*(hi W-lowerValue O w lo hi/W) ≤ blockPrice O w (fee n) - rebate n) :
    expSteps O a ≤ (8/5:ℝ)^n := by
  by_cases h : (outIdx O a).card = 0
  · rw [expSteps_eq_zero_of_card_zero O h]
    positivity
  let d := degree O a
  have hd : 1 ≤ d := Nat.pos_of_ne_zero h
  have hu : d ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have ha := initial_pos d
  have hr := initial_range d
  let X := 1/(beta (angle d)*d)
  have bp := beta_positive _ ha
  have pd : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hx : 0 < X := by unfold X; positivity
  have first : beta (angle d)*X*d = 1 := by unfold X;field_simp
  have start : initial X (initScale d) (angle d) +
      binSum (fee n) n 0 - binSum (fee n) n d - rebate n ≤ coeff n*((8/5:ℝ)^n-1) := by
    linarith only [initial_upper d hd (hu.trans upper) X hx first,pay n d lower upper hd hu]
  have f (i : ℕ) (_ : i ≤ n) : 0 ≤ fee n i := by
    unfold fee
    split_ifs <;> first | unfold fee680 | unfold fee700 | unfold fee750
    all_goals split <;> norm_num
  have pr (i : ℕ) : 0 < param n i := by
    unfold param
    split_ifs <;> first | unfold param680 | unfold param700 | unfold param750
    all_goals split <;> norm_num
  have scale : 1 ≤ b ∧ (initScale d ≤ b ∨ 1 + M + (0.56*n)*(initScale d-b) ≤ (8/5:ℝ)^n) := by
    rcases split with rfl|⟨rfl,h⟩
    · exact ⟨by norm_num,Or.inl hr.2⟩
    refine ⟨le_rfl,Or.inr ?_⟩
    linarith only [h,mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg n)]
  have p := rates n lower upper
  exact interval_bound O a w e lo hi (param n) (fee n)
    (t := tilt n) (L := coeff n) f pr (by unfold tilt;split_ifs <;> norm_num)
    ha hx hr.1 (by unfold coeff;split_ifs <;> norm_num) first
    (fun i j k => (p.2 i j k).1) (fun i j k => (p.2 i j k).2) start
    hw hs hp hsink closed vis stop step hl hh he hC hW hlog peak hM
    (mul_le_mul_of_nonneg_right p.1 (Nat.cast_nonneg n)) scale.1 scale.2 hg

end
end PriceCheck

namespace PriceCheck
open Real Finset BlockBridge BlockBudget
noncomputable section

open Bio.RandomEdgeAUSO SuffixAUSO

/-- A completely enumerated cube can use just the rounded recurrence. -/
theorem complete {n : ℕ} (O : AUSO n) (e : Cube n → ℝ) (stop : 0 ≤ e (globalSink O))
    (step : ∀ u, (MetricWalk.nextSet O u).card ≠ 0 →
      1 + (∑ y ∈ MetricWalk.nextSet O u, e y) / ((MetricWalk.nextSet O u).card:ℝ) ≤ e u)
    (peak : ∀ u, e u ≤ (8/5:ℝ)^n) (a : Cube n) : expSteps O a ≤ (8/5:ℝ)^n :=
  (walk_upper O (fun _ => 1) e (fun _ _ _ _ => one_pos) stop
    (fun u _ => step u) a one_pos).trans (peak a)

end
end PriceCheck

#print axioms PriceCheck.rates
#print axioms PriceCheck.initial_upper
#print axioms PriceCheck.pay
#print axioms PriceCheck.terminal_test
#print axioms PriceCheck.complete
~~~

~~~lean
import PriceCheck
import NineRows
import ThreeWalk

/- The only external hypothesis is the existence of certificates on
cubes of dimensions four through eight. No walk expectation occurs
in the definition of either type of certificate. -/
namespace FiniteRemainder
open Real Finset Bio.RandomEdgeAUSO SuffixAUSO MetricWalk BlockBudget PriceCheck
noncomputable section
variable {n : ℕ}

structure EndTest (O : AUSO n) (a : Cube n) where
  w : Cube n → ℝ
  e : Cube n → ℝ
  M : ℝ
  sink : 0 < w (globalSink O)
  closed : ∀ u, 0 < w u → ∀ y ∈ nextSet O u, 0 < w y
  stop : 0 ≤ e (globalSink O)
  step : ∀ u, 0 < w u → (nextSet O u).card ≠ 0 →
    1 + (∑ y ∈ nextSet O u, e y) / ((nextSet O u).card:ℝ) ≤ e u
  peak : ∀ u, 0 < w u → e u ≤ M
  target : M ≤ (8/5:ℝ)^n

def Saved {O : AUSO n} {a : Cube n} (z : EndTest O a) : Prop :=
  5 ≤ n ∧ (∀ u, 0 ≤ z.w u) ∧ (∀ u, 0 < z.w u → Visit O a u) ∧
  ∃ (lo hi : ℝ → ℝ) (W C b : ℝ),
    (∑ u, z.w u) = W ∧ 0 < W ∧
    (∀ u, 0 < z.w u → lo (z.w u) ≤ log (z.w u)) ∧
    (∀ u, 0 < z.w u → log (z.w u) ≤ hi (z.w u)) ∧
    (∀ u, 0 < z.w u → ∀ v ∈ nextSet O u, lo (z.w u+z.w v) ≤ log (z.w u+z.w v)) ∧
    (lo C ≤ log C ∧ log C ≤ hi C) ∧ log W ≤ hi W ∧
    (∀ u, 0 < z.w u → (z.w u = C ∧ z.e u = 0) ∨ coeff n*z.e u ≤ lo (z.w u) - hi C) ∧
    (b = 9/4 ∨ b = 1 ∧ 1 + z.M + 0.70*n ≤ (8/5:ℝ)^n) ∧
    hi W - lo C + b*(hi W-lowerValue O z.w lo hi/W) ≤ blockPrice O z.w (fee n) - rebate n

def Covered (O : AUSO n) (a : Cube n) : Prop :=
  ∃ z : EndTest O a, 0 < z.w a ∨ Saved z

theorem use_test (hu : n ≤ 8) (O : AUSO n) (a : Cube n) (h : Covered O a) :
    expSteps O a ≤ (8/5:ℝ)^n := by
  obtain ⟨z,direct|s⟩ := h
  · have h := walk_upper O z.w z.e z.closed z.stop z.step a direct
    exact (h.trans (z.peak a direct)).trans z.target
  obtain ⟨hl,hw,vis,lo,hi,W,C,b,hs,hp,h1,h2,h3,h4,h5,h6,h7,h8⟩ := s
  exact terminal_test hl hu O a z.w z.e lo hi hw hs hp z.sink z.closed vis
    z.stop z.step h1 h2 h3 h4 h5 h6 z.peak z.target h7 h8

/-- Conditional on the two concrete certificate tests in dimensions
4 to 8. The finite coverage hypothesis is deliberately explicit. -/
theorem reduce_all
    (finite : ∀ m, 4 ≤ m → m ≤ 8 → ∀ (O : AUSO m) (a : Cube m), Covered O a)
    (O : AUSO n) (a : Cube n) : expSteps O a ≤ (8/5:ℝ)^n := by
  by_cases l : n ≤ 3
  · exact ThreeWalk.through_three O a l
  by_cases h : 9 ≤ n
  · exact NineRows.from_nine O a h
  exact use_test (by omega) O a (finite n (by omega) (by omega) O a)

end
end FiniteRemainder

#print axioms FiniteRemainder.use_test
#print axioms FiniteRemainder.reduce_all
~~~

### Second full replay

Save the following as counter160.c. Build with `clang -O3 -std=c11 -ftrapv counter160.c -o counter160 -lm`, omitting -lm where the default runtime supplies math functions. The same arithmetic conventions apply as in [the original calculation](#computer-assisted-bound-with-terminal-entropy). In particular, use Clang with signed 128-bit integers and no fast-math.

The two implementations share the ordering rule and fixed-point log bounds. This replay uses raw binary vertex indices and updates masks of incident axes as each vertex enters or leaves. For the ordering test it keeps the positions of right-to-left maxima of the keys. Among maxima after the most recent neighbor, the leftmost one is the largest key in that suffix. A candidate cannot follow a larger key there, since it could move ahead of that key. The program counts already present members of the outgoing face, and checks outmap separation by comparing every pair on the coordinates where the vertices differ. It rearranges the integer H sum by collecting terms with a common weight and recomputes the stopping inequality using direct log ratios as a floating point diagnostic. The integer inequalities decide when to stop. For n = 4 it also computes expectations with common denominator 12^15 and checks divisibility at each step.

On my replay the two runs agreed on all 113 pairs of visit and stopping counts indexed by dimension and depth. There were 2,444,213,611 visits and 1,683,520,121 stops, including complete listings at n = 4. The exact dimension-four maximum was 1207/216. The least observed direct-check margin in dimensions five through eight was greater than 0.000024. That last figure is a diagnostic only. The two runs still rely on the same mathematical argument that every required order is represented. Independent review of that argument and the integer arithmetic remains valuable.

~~~c
/* Second replay of the terminal-certificate tree. Same canonical key.
   Compare counts by depth, not traversal order. Build with Clang and
   -ftrapv. No fast-math. The floating check supplements the integer test. */
extern int printf(const char *, ...);
extern int fflush(void *);
extern void exit(int);
extern double log(double);
extern double exp(double);
typedef long long N;
typedef unsigned long long Bits;
typedef __int128 Big;
#define ASSERT(ok) do { if (!(ok)) {printf("FAIL line=%d\n",__LINE__);exit(2);} } while(0)
#define ONE 1048576LL
#define F 1000000000LL
#define Q 10000000000LL
#define COUNT 131072
#define ERR (6401+Q/COUNT)
#define BIT(k) (1ULL<<((k)%64))
#define MAX 34
#define EXACT 15407021574586368LL /* 12^15 */

static N lg[2*COUNT+1], offset;
static N approx(N x){
    ASSERT(x>=ONE);
    unsigned shift=46-__builtin_clzll((Bits)x);
    return lg[x>>shift]+(shift+17)*lg[2*COUNT];
}
static void grid(void){
    for(N j=COUNT;j<=2*COUNT;j++){
        N a=Q*(j-COUNT)/(j+COUNT),p=a;
        for(N d=1;d<=35;d+=2){
            lg[j]+=p*2/d;
            p=(Big)p*a*a/((Big)Q*Q);
        }
        ASSERT(lg[j]<=Q*log((double)j/COUNT)+0.001);
        ASSERT(Q*log((double)j/COUNT)<lg[j]+100);
    }
    offset=approx(ONE);
}

struct Layer {
    Bits available[4],record;
    N fee,mass,worst;
    double direct;
    Big value;
    int axes;
};
static int n,dim,Lambda,goal,limit,fee[9];
static int list[MAX],key[MAX],dir[MAX];
static unsigned mask[256],taken[256];
static Bits times[256];
static N E[256],mass[256],lmass[256],exact[256];
static N visited[MAX],ended[MAX],total,max4;
static double slack;
static void search(int h,struct Layer state){
    total++;visited[h]++;
    if(total%100000000==0){
        printf("audit n=%d visited=%lld\n",n,total);fflush(0);
    }
    if(n==4){
        if(h==16){ended[h]++;return;}
    }else{
        ASSERT(state.worst < 1000LL*limit);
        N peakRoom=1000LL*limit-state.worst-F;
        int t=peakRoom>700000000LL*n?4:9;
        N W=state.mass,top=approx(W)+ERR;
        Big lhs=(Big)4*(state.fee-goal)*(Q/1000000)*W;
        Big rhs=(Big)((4+t)*top-4*offset)*W-t*state.value;
        if(lhs>=rhs){
            double delta=log((double)W)-state.direct/W;
            double margin=(state.fee-goal)*1e-6-log((double)W/ONE)-delta*t/4;
            ASSERT(delta>=-1e-10 && margin>=-1e-10);
            if(margin<slack)slack=margin;
            ended[h]++;return;
        }
    }
    ASSERT(h<MAX-1);
    int span=state.axes<n?2<<state.axes:dim;
    for(int chunk=0;chunk*64<span;chunk++){
        Bits remaining=state.available[chunk];
        if(span<64)remaining&=(1ULL<<span)-1;
        while(remaining){
            int a=64*chunk+__builtin_ctzll(remaining);
            remaining&=remaining-1;
            int D=mask[a],d=__builtin_popcount(D);
            ASSERT(times[a] && !taken[a] && d);
            if((1<<d)>h+1)continue;
            int order=d*4096+__builtin_popcount(a)*256+a;
            /* The leftmost surviving record after the last neighbor
               is the largest key in that nonadjacent suffix. */
            Bits tail=state.record>>(64-__builtin_clzll(times[a]));
            if(tail && order<key[64-__builtin_clzll(times[a])+__builtin_ctzll(tail)])continue;
            int inside=1,valid=1;
            for(int j=0;j<h;j++){
                int x=list[j]^a;
                if(!(x&D)){valid=0;break;}
                inside+=(x&~D)==0;
            }
            if(!valid || inside!=(1<<d))continue;
            /* Cross-check Szabo-Welzl separation for the two full outmaps. */
            for(int j=0;j<h;j++)ASSERT((list[j]^a)&(dir[j]^D));
            N sum=0,nums=0;
            for(int b=D;b;b&=b-1){
                int u=a^(b&-b);
                ASSERT(taken[u]);sum+=E[u];
                if(n==4)nums+=exact[u];
            }
            E[a]=F+sum/d+(sum%d!=0);
            struct Layer z=state;
            if(n==4){
                ASSERT(nums%d==0);
                exact[a]=EXACT+nums/d;
                if(exact[a]>max4)max4=exact[a];
                ASSERT((Big)exact[a]*216<=(Big)1207*EXACT);
            }else{
                double v=(double)(Lambda*E[a])/1000000000000.;
                double w=exp(v)*(ONE*1.00004);
                ASSERT(w>=ONE && w<2.0e17);
                N A=mass[a]=(N)w+1;
                N la=lmass[a]=approx(A);
                ASSERT((Big)(la-offset-ERR)*1000*F>=(Big)Lambda*E[a]*Q);
                ASSERT(log((double)A/ONE)>=v);
                z.mass+=A; z.fee+=fee[d];
                z.value+=(Big)A*((1-d)*la-d*ERR);
                z.direct+=A*log((double)A);
                for(int b=D;b;b&=b-1){
                    int u=a^(b&-b);N B=mass[u];
                    z.value+=(Big)(A+B)*approx(A+B)-(Big)B*(lmass[u]+ERR);
                    z.direct+=A*log(1.+(double)B/A)+B*log(1.+(double)A/B);
                }
                if(E[a]>z.worst)z.worst=E[a];
            }
            list[h]=a;dir[h]=D;key[h]=order;
            taken[a]=1;
            while(z.record && key[63-__builtin_clzll(z.record)]<order)
                z.record^=BIT(63-__builtin_clzll(z.record));
            z.record|=BIT(h);
            if(a>=(1<<z.axes))z.axes++;
            z.available[chunk]^=BIT(a);
            for(int b=1;b<dim;b<<=1){
                int u=a^b;
                if(taken[u])continue;
                mask[u]|=b;times[u]|=BIT(h);
                z.available[u/64]|=BIT(u);
            }
            search(h+1,z);
            for(int b=1;b<dim;b<<=1){
                int u=a^b;
                if(taken[u])continue;
                mask[u]^=b;times[u]^=BIT(h);
            }
            taken[a]=0;
        }
    }
}
static void check(int size,int lambda,int g,int target,const int costs[]){
    dim=1<<size;n=size;goal=g;limit=target;Lambda=lambda;
    for(int i=0;i<=n;i++)fee[i]=costs[i];
    for(int i=0;i<dim;i++){mask[i]=taken[i]=times[i]=0;E[i]=0;}
    for(int i=0;i<MAX;i++)visited[i]=ended[i]=0;
    total=0;slack=1000;
    struct Layer z={0};
    for(int b=1;b<dim;b<<=1){
        mask[b]=b;times[b]=1;z.available[b/64]|=BIT(b);
    }
    taken[0]=1;z.mass=mass[0]=ONE;lmass[0]=offset;
    z.value=ONE*offset;z.direct=ONE*log((double)ONE);
    printf("begin n=%d\n",n);fflush(0);
    search(1,z);
    for(int j=1;j<MAX;j++)if(visited[j])
        printf("size=%d calls=%lld stop=%lld\n",j,visited[j],ended[j]);
    if(n==4)ASSERT((Big)max4*216==(Big)1207*EXACT);
    printf("REPLAY n=%d total=%lld least_margin=%.11g\n",n,total,slack);fflush(0);
}
int main(void){
    grid();
    check(4,0,0,6553600,(int[]){0,0,0,0,0});
    check(5,680,2410000,10485760,(int[]){0, 1089867, 399558, 151818, 57966, 22148});
    check(6,750,3447000,16777216,(int[]){0, 1136872, 431688, 170254, 67518, 26799, 10638});
    check(7,750,3815000,26843545,(int[]){0, 1136872, 431688, 170254, 67518, 26799, 10638, 4223});
    check(8,700,2630000,42949672,(int[]){0, 1103187, 408568, 156922, 60574, 23400, 9041, 3493, 1350});
    return 0;
}
~~~

## Reverse order and pruning

This supplement addresses the ordering argument used in both C replays. The main theorems are `ReverseOrder.full_reachable` for the reachable search and `ReverseOrder.full_cube` for the complete enumeration. Both produce a history with one fixed permutation of the coordinates. Instead of minimizing a complete sequence at once we can choose the next vertex greedily while allowing permutations of all unused axes.

Let S be the search domain and B the set already listed. Both are closed under outgoing edges. A vertex outside B is ready when every outgoing edge lands in B.

1. Every proper stage has a ready vertex in S. Take the highest rank still missing. A ready vertex touches B because the unique sink was listed first. Its neighbors in B are precisely its outgoing neighbors.
2. Except for the new vertex, the entire face on its outgoing axes belongs to B. If a point were missing, pick the missing point of lowest rank. Any incident edge pointing into that point within the face would have to come from the enlarged closed set or a missing point of lower rank. Both are impossible. This gives a second source on the face, contrary to outmap separation. Dually, a point of B on the incoming face would give a second sink by taking the highest rank in the intersection. See `outward`, `face_size` and `inward`.
3. Encode labels relative to the sink. At each step minimize the key over ready vertices and permutations agreeing on previously used axes. The key has the same order as (outdegree, Hamming weight, label) for n <= 8. At most one previously unused coordinate can occur in the new label since it has a neighbor in B. If that coordinate did not get the lowest unused bit, swapping two unused bits would strictly reduce the label. This is `novel` and `lowest`.
4. Relabeling unused axes preserves the entire prior history, including its earlier minimality comparisons. Maximize the cardinality of a set with such a history. A proper subset could be enlarged by a greedy choice, so a single final permutation works for the complete order. Finally, if a candidate has no neighbors among the intervening vertices it was already ready at the earlier choice. Thus it cannot have a smaller key. This is `no_skip`.

This proves the structural lemmas on the mathematical cube. The connection between these definitions and the machine-level traversal, its integer enclosures and the actual stopping certificates remains subject to external verification. In particular, this file does not supply the hypothesis of `FiniteRemainder.reduce_all`.

Save the block below as ReverseOrder.lean and compile it after BlockBudget using the previous pins. Each of the eight axiom checks returned only propext, Classical.choice and Quot.sound. This addition by @jamesl34j uses the outmap separation theorem in #696, retains the credits above and continues the [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) research note.

~~~lean
import BlockBudget
namespace ReverseOrder
open Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk
noncomputable section
variable {n : ℕ} {O : AUSO n} {S B : Finset (Cube n)} {v : Cube n}

def Closed (O : AUSO n) (B : Finset (Cube n)) :=
  ∀ v ∈ B, ∀ i ∈ outIdx O v, flipAt v i ∈ B

def Ready (O : AUSO n) (B : Finset (Cube n)) (v : Cube n) :=
  v ∉ B ∧ ∀ i ∈ outIdx O v, flipAt v i ∈ B

theorem add_ready (h : Closed O B) (r : Ready O B v) : Closed O (insert v B) := by
  intro u hu i hi
  apply mem_insert_of_mem
  rcases mem_insert.mp hu with e|a
  · subst u
    exact r.2 i hi
  exact h u a i hi

theorem backward {i : Fin n} (hi : i ∉ outIdx O v) :
    i ∈ outIdx O (flipAt v i) := by
  rw [mem_outIdx_iff,O.consistent,Bool.eq_false_iff.mpr (mt (mem_outIdx_iff O v i).mpr hi)]
  rfl

theorem exact_mask (h : Closed O B) (r : Ready O B v) (i : Fin n) :
    flipAt v i ∈ B ↔ i ∈ outIdx O v := by
  refine ⟨fun e => ?_,r.2 i⟩
  by_contra hn
  have a := h _ e _ (backward hn)
  rw [flipAt_involutive] at a
  exact r.1 a

theorem inward (h : Closed O B) (hv : v ∉ B) (u : Cube n) (hu : u ∈ B) :
    ∃ i ∈ outIdx O v, u i ≠ v i := by
  classical
  by_contra! e
  let T := B.filter fun w => ∀ i ∈ outIdx O v, w i = v i
  obtain ⟨w,hw,high⟩ := exists_max_image T (idx O) ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
  obtain ⟨inB,fix⟩ := mem_filter.mp hw
  have idw : w = v := by
    apply separate O v w (outIdx O v)ᶜ (fun i hi => fix i (by simpa using hi))
    intro i hi
    rw [Bool.eq_false_iff.mpr (mt (mem_outIdx_iff O v i).mpr (mem_compl.mp hi))]
    apply Bool.eq_false_iff.mpr
    intro he
    have step : flipAt w i ∈ T :=
      mem_filter.mpr ⟨h _ inB i ((mem_outIdx_iff O w i).mpr he),fun j hj => by
        rw [flipAt_ne_coord _ (show j ≠ i by rintro rfl; exact mem_compl.mp hi hj),fix j hj]⟩
    exact (not_lt_of_ge (high _ step)) (Nat.succ_lt_succ (topoRank_lt_of_orient O he))
  exact hv (idw ▸ inB)

theorem outward (h : Closed O B) (r : Ready O B v) (u : Cube n) (ne : u ≠ v)
    (face : ∀ i ∉ outIdx O v, u i = v i) : u ∈ B := by
  classical
  let C := insert v B
  have hc := add_ready h r
  let T := univ.filter (fun w : Cube n => w ∉ C ∧ ∀ i ∉ outIdx O v, w i = v i)
  by_contra hn
  have hu : u ∈ T := mem_filter.mpr ⟨mem_univ _,by simp [C,ne,hn],face⟩
  obtain ⟨w,hw,low⟩ := exists_min_image T (idx O) ⟨u,hu⟩
  obtain ⟨out,fix⟩ := (mem_filter.mp hw).2
  have idw : w = v := by
    apply separate O v w (outIdx O v) fix
    intro i hi
    rw [(mem_outIdx_iff O v i).mp hi]
    by_contra he
    have step : flipAt w i ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro hc'
        have a := hc _ hc' i (backward (mt (mem_outIdx_iff O w i).mp he))
        rw [flipAt_involutive] at a
        exact out a
      intro j hj
      rw [flipAt_ne_coord _ (show j ≠ i by rintro rfl; contradiction),fix j hj]
    exact (not_lt_of_ge (low _ step)) (Nat.succ_lt_succ (back O (Bool.eq_false_iff.mpr he)))
  exact out (idw.symm ▸ mem_insert_self v B)

end
end ReverseOrder

namespace ReverseOrder
open Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk
noncomputable section
variable {n : ℕ} {O : AUSO n} {S B : Finset (Cube n)} {v : Cube n}

theorem exists_ready (hs : Closed O S) (proper : ¬ S ⊆ B) :
    ∃ x ∈ S, Ready O B x := by
  classical
  obtain ⟨x,hx,hn⟩ := not_subset.mp proper
  obtain ⟨w,hw,high⟩ := exists_max_image (S \ B) (idx O) ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
  obtain ⟨ws,wb⟩ := mem_sdiff.mp hw
  refine ⟨w,ws,wb,?_⟩
  intro i hi
  by_contra he
  have a := high _ (mem_sdiff.mpr ⟨hs _ ws i hi,he⟩)
  exact (not_lt_of_ge a) (Nat.succ_lt_succ (topoRank_lt_of_orient O
    ((mem_outIdx_iff O w i).mp hi)))

def Used (s : Cube n) (B : Finset (Cube n)) (i : Fin n) :=
  ∃ w ∈ B, w i ≠ s i

def label (s : Cube n) (p : Equiv.Perm (Fin n)) (v : Cube n) : ℕ :=
  ∑ i : Fin n, if v i = s i then 0 else 2^(p i).val

def key (O : AUSO n) (p : Equiv.Perm (Fin n)) (v : Cube n) :=
  (outIdx O v).card * 4096 + (axes v (globalSink O)).card * 256 + label (globalSink O) p v

def Agrees (s : Cube n) (B : Finset (Cube n)) (p q : Equiv.Perm (Fin n)) :=
  ∀ i, Used s B i → p i = q i

theorem stable {s : Cube n} {p q : Equiv.Perm (Fin n)} (h : Agrees s B p q) (hv : v ∈ B) :
    label s p v = label s q v := by
  apply sum_congr rfl
  intro i _
  by_cases hi : v i = s i
  · simp [hi]
  rw [h i ⟨v,hv,hi⟩]

def Minimum (O : AUSO n) (S B : Finset (Cube n)) (p : Equiv.Perm (Fin n)) (v : Cube n) :=
  ∀ u ∈ S, Ready O B u → ∀ q : Equiv.Perm (Fin n), Agrees (globalSink O) B q p →
    key O p v ≤ key O q u

theorem greedy (hs : Closed O S) (proper : ¬ S ⊆ B) (p : Equiv.Perm (Fin n)) :
    ∃ v ∈ S, Ready O B v ∧ ∃ q, Agrees (globalSink O) B q p ∧ Minimum O S B q v := by
  classical
  obtain ⟨x,hx,hr⟩ := exists_ready hs proper
  let T := univ.filter (fun z : Cube n × Equiv.Perm (Fin n) =>
    z.1 ∈ S ∧ Ready O B z.1 ∧ Agrees (globalSink O) B z.2 p)
  have h : (x,p) ∈ T := mem_filter.mpr ⟨mem_univ _,hx,hr,fun _ _ => rfl⟩
  obtain ⟨⟨v,q⟩,hz,low⟩ := exists_min_image T (fun z => key O z.2 z.1) ⟨_,h⟩
  obtain ⟨hv,r,a⟩ := (mem_filter.mp hz).2
  refine ⟨v,hv,r,q,a,?_⟩
  intro u hu ready w agree
  exact low (u,w) (mem_filter.mpr ⟨mem_univ _,hu,ready,fun i hi =>
    (agree i hi).trans (a i hi)⟩)

end
end ReverseOrder

namespace ReverseOrder
open Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk
noncomputable section
variable {n : ℕ} {O : AUSO n} {S B : Finset (Cube n)} {v : Cube n}

variable {p : Equiv.Perm (Fin n)}

theorem touched (hs : globalSink O ∈ B) (r : Ready O B v) :
    ∃ i : Fin n, flipAt v i ∈ B := by
  have ne : (outIdx O v).card ≠ 0 := by
    intro e
    have a := (card_outIdx_eq_zero_iff O v).mp e
    exact r.1 (a.symm ▸ hs)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  exact ⟨i,r.2 i hi⟩

theorem novel (hs : globalSink O ∈ B) (r : Ready O B v)
    {i : Fin n} (hi : ¬ Used (globalSink O) B i) (diff : v i ≠ globalSink O i)
    {j : Fin n} (hj : ¬ Used (globalSink O) B j) (ne : i ≠ j) :
    v j = globalSink O j := by
  obtain ⟨k,hk⟩ := touched hs r
  have e : i = k := by
    by_contra e
    exact hi ⟨_,hk,by rw [flipAt_ne_coord _ e]; exact diff⟩
  by_contra h
  exact hj ⟨_,hk,by rw [flipAt_ne_coord _ (show j ≠ k by omega)];exact h⟩

theorem lowest (hs : globalSink O ∈ B) (r : Ready O B v)
    (hv : v ∈ S) (h : Minimum O S B p v)
    {i : Fin n} (hi : ¬ Used (globalSink O) B i) (diff : v i ≠ globalSink O i)
    {j : Fin n} (hj : ¬ Used (globalSink O) B j) : (p i).val ≤ (p j).val := by
  classical
  by_contra! lt
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
  have same := novel hs r hi diff hj ne
  let q := (Equiv.swap i j).trans p
  have unchanged (k : Fin n) (ki : k ≠ i) (kj : k ≠ j) : q k = p k := by
    simp [q,Equiv.swap_apply_of_ne_of_ne ki kj]
  have agree : Agrees (globalSink O) B q p := by
    intro k hk
    exact unchanged k (fun e => hi (e ▸ hk)) (fun e => hj (e ▸ hk))
  have compare := h _ hv r q agree
  unfold key at compare
  have le := Nat.le_of_add_le_add_left compare
  unfold label at le
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _
    (fun k => if v k = globalSink O k then 0 else 2^(q k).val) (mem_univ i)] at le
  have other : (∑ k ∈ univ.erase i, if v k = globalSink O k then 0 else 2^(p k).val) =
      ∑ k ∈ univ.erase i, if v k = globalSink O k then 0 else 2^(q k).val := by
    apply sum_congr rfl
    intro k hk
    by_cases e : k = j
    · simp [e,same]
    rw [unchanged k (mem_erase.mp hk).1 e]
  rw [other,if_neg diff,if_neg diff,show q i = p j by simp [q]] at le
  exact not_lt_of_ge (Nat.le_of_add_le_add_left le)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)

/-- When all the intervening positions are nonneighbors, the candidate
was already ready at the earlier choice. The key cannot decrease. -/
theorem no_skip {C : Finset (Cube n)} {u : Cube n} {q : Equiv.Perm (Fin n)}
    (h : Minimum O S B p u) (sub : B ⊆ C) (hv : v ∈ S) (r : Ready O C v)
    (agree : Agrees (globalSink O) (insert u B) q p)
    (gap : ∀ i, flipAt v i ∈ C → flipAt v i ∈ B) : key O q u ≤ key O q v := by
  have r0 : Ready O B v := ⟨fun a => r.1 (sub a), fun i hi => gap _ (r.2 _ hi)⟩
  have z := h v hv r0 q (fun i hi => by
    obtain ⟨w,hw,b⟩ := hi
    exact agree i ⟨w,mem_insert_of_mem hw,b⟩)
  unfold key at z ⊢
  rw [stable agree (mem_insert_self u B)]
  exact z

end
end ReverseOrder

namespace ReverseOrder
open Finset Bio.RandomEdgeAUSO MetricWalk SuffixAUSO SiblingWalk
noncomputable section
variable {n : ℕ} {O : AUSO n} {S B : Finset (Cube n)} {v : Cube n}

open BlockBudget

theorem restriction {C : Finset (Cube n)} {p q : Equiv.Perm (Fin n)}
    (s : Cube n) (sub : B ⊆ C) (h : Agrees s C q p) : Agrees s B q p := by
  intro i hi
  obtain ⟨w,hw,ne⟩ := hi
  exact h i ⟨w,sub hw,ne⟩

/-- A single permutation is used for the entire history. At every
choice, competing permutations may still exchange the unused axes. -/
inductive History (O : AUSO n) (S : Finset (Cube n)) (p : Equiv.Perm (Fin n)) :
    Finset (Cube n) → Prop
  | start : History O S p {globalSink O}
  | step {C : Finset (Cube n)} {x : Cube n} : History O S p C → x ∈ S →
      Ready O C x → Minimum O S C p x → History O S p (insert x C)

variable {p q : Equiv.Perm (Fin n)}

theorem relabel (h : History O S p B) (agree : Agrees (globalSink O) B q p) :
    History O S q B := by
  induction h with
  | start => exact .start
  | @step C x _ hx r least ih =>
    have sub := restriction _ (subset_insert x C) agree
    refine .step (ih sub) hx r ?_
    intro u hu ready f good
    have h := least u hu ready f (fun i hi => (good i hi).trans (sub i hi))
    unfold key at h ⊢
    rw [stable agree (mem_insert_self x C)]
    exact h

theorem valid (h : History O S p B) (hs : globalSink O ∈ S) :
    B ⊆ S ∧ globalSink O ∈ B ∧ Closed O B := by
  induction h with
  | start =>
    refine ⟨singleton_subset_iff.mpr hs,mem_singleton_self _,?_⟩
    intro u hu i hi
    have e := mem_singleton.mp hu
    rw [e,outIdx_globalSink] at hi
    exact (notMem_empty _ hi).elim
  | @step C x _ hx r _ ih =>
    exact ⟨insert_subset hx ih.1,mem_insert_of_mem ih.2.1,add_ready ih.2.2 r⟩

/-- In any closed set containing the sink there exists a complete
reverse greedy order using one fixed permutation of the coordinates. -/
theorem full_order (O : AUSO n) (S : Finset (Cube n)) (hs : globalSink O ∈ S)
    (hc : Closed O S) : ∃ p, History O S p S := by
  classical
  let T := S.powerset.filter (fun C => ∃ p, History O S p C)
  have h : {globalSink O} ∈ T :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hs),Equiv.refl _,.start⟩
  obtain ⟨B,hB,high⟩ := exists_max_image T Finset.card ⟨_,h⟩
  obtain ⟨p,hp⟩ := (mem_filter.mp hB).2
  have sub := (valid hp hs).1
  by_cases e : S ⊆ B
  · have eq := Subset.antisymm e sub
    rw [← eq] at hp
    exact ⟨p,hp⟩
  obtain ⟨x,hx,r,q,a,m⟩ := greedy hc e p
  have ex : insert x B ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),q,
    History.step (relabel hp a) hx r m⟩
  have bad := high _ ex
  rw [card_insert_of_notMem r.1] at bad
  omega

open Classical in
def visits (O : AUSO n) (a : Cube n) := univ.filter (Visit O a)

theorem full_reachable (O : AUSO n) (a : Cube n) :
    ∃ p, History O (visits O a) p (visits O a) := by
  classical
  apply full_order
  · exact mem_filter.mpr ⟨mem_univ _,visit_sink O a⟩
  intro x hx i hi
  exact mem_filter.mpr ⟨mem_univ _,Visit.move ((mem_filter.mp hx).2)
    (mem_image_of_mem _ hi)⟩

theorem full_cube (O : AUSO n) :
    ∃ p, History O univ p univ :=
  full_order O univ (mem_univ _) (fun _ _ _ _ => mem_univ _)

/-- The outgoing face, including the new vertex, fits inside the
enlarged set. This is the cardinality test before full face membership. -/
theorem face_size (h : Closed O B) (r : Ready O B v) :
    2^(outIdx O v).card ≤ B.card+1 := by
  classical
  let f := fun (T : Finset (Fin n)) (i : Fin n) => if i ∈ T then !(v i) else v i
  have inj : Function.Injective f := by
    intro T U he
    ext i
    have q := congrFun he i
    by_cases t : i ∈ T <;> by_cases u : i ∈ U <;> simp [f,t,u] at q ⊢
  have sub : (outIdx O v).powerset.image f ⊆ insert v B := by
    intro w hw
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw
    by_cases eq : f T = v
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    apply outward h r _ eq
    intro i hi
    exact if_neg (fun e => hi (mem_powerset.mp ht e))
  have a := card_le_card sub
  rw [card_image_of_injective _ inj,card_powerset,card_insert_of_notMem r.1] at a
  exact a

end
end ReverseOrder

#print axioms ReverseOrder.exact_mask
#print axioms ReverseOrder.inward
#print axioms ReverseOrder.outward
#print axioms ReverseOrder.face_size
#print axioms ReverseOrder.lowest
#print axioms ReverseOrder.no_skip
#print axioms ReverseOrder.full_reachable
#print axioms ReverseOrder.full_cube
~~~

## Dimension seven and eight without a search

The finite price tables can also certify intermediate bounds by themselves. For every AUSO and every start the following gives E ≤ (41/25)^7 for n = 7 and E ≤ (1617/1000)^8 for n = 8. These strengthen the dimension-specific conclusions of the [uniform 1.647 proof](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/81992e0ea301b8c15ccd9fd6016c87a2662eda2d). Proving (8/5)^n for these dimensions still requires the coverage argument above.

Use only the global sink as the terminal block in BlockBudget.sink_bound. For starting degree d, the available budget is the initial cost plus the total of all fees less the fees on the full up-set of the starting outmap. Bounding the initial cost by PriceCheck.limit and dividing the budget by L gives an upper bound on E minus one. The n = 8 row can reuse the old table by adding back the rebate divided by L. At n = 7 use L = 0.790 and t = 0.454. A new rational enclosure of the rate and seven charges is just enough to cross 1.64.

Save this block as SinkPrices.lean and compile with PriceCheck.lean from the preceding sections. Use EdgeDegree.lean from the same 4071848 revision as PriceCheck. The Lean audit reported only propext, Classical.choice and Quot.sound. The preceding credits and CC BY-SA 4.0 license apply.

```lean
import PriceCheck

/- The price tests can also be used without a finite search. Pay the
entire sum of fees outside the start's omitted set and use only the
global sink as the terminal block. -/
namespace SinkPrices
open SuffixAUSO Real Finset BlockBudget BlockBridge Bio.RandomEdgeAUSO PriceCheck
noncomputable section

theorem from_rows {n : ℕ} (O : AUSO n) (a : Cube n) (upper : n ≤ 8)
    (R F : ℕ → ℝ) {t L T : ℝ} (ht : 0 < t) (hL : 0 < L) (hT : 0 ≤ T)
    (hf : ∀ d ≤ n, 0 ≤ F d) (hR : ∀ d, 0 < R d)
    (rows : ∀ d, 1 ≤ d → d ≤ n →
      TerminalEntropy.charge (R d) ≤ (intercept t-L*beta t)*d ∧
      TerminalEntropy.price (R d) ≤ F d)
    (cost : ∀ d, 1 ≤ d → d ≤ n →
      limit d + binSum F n 0 - binSum F n d ≤ L*(T-1)) :
    expSteps O a ≤ T := by
  by_cases h : (outIdx O a).card = 0
  · rw [expSteps_eq_zero_of_card_zero O h]
    exact hT
  let d := degree O a
  have hd : 1 ≤ d := Nat.pos_of_ne_zero h
  have hu : d ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have ha := initial_pos d
  let X := 1/(beta (angle d)*d)
  have bp := beta_positive _ ha
  have pd : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hx : 0 < X := by unfold X; positivity
  have first : beta (angle d)*X*d = 1 := by unfold X; field_simp
  refine sink_bound O a R F hf hR ht ha hx (initial_range d).1 hL first
    (fun i j k => (rows i j k).1) (fun i j k => (rows i j k).2) ?_ hT
  exact le_trans (sub_le_sub (add_le_add (initial_upper d hd (hu.trans upper) X hx first) le_rfl) le_rfl) (cost d hd hu)

theorem no_search {n : ℕ} (O : AUSO n) (a : Cube n) (hl : 5 ≤ n) (hu : n ≤ 8) :
    expSteps O a ≤ (8/5:ℝ)^n + rebate n / coeff n := by
  have hT : 0 < coeff n := by unfold coeff; split_ifs <;> norm_num
  have hr : 0 < rebate n := by unfold rebate; split_ifs <;> norm_num
  refine from_rows O a hu (param n) (fee n) (t := tilt n)
    (by unfold tilt; split_ifs <;> norm_num) hT (by positivity) ?_ ?_ (rates n hl hu).2 ?_
  · intro i _
    unfold fee
    split_ifs <;> first | unfold fee680 | unfold fee700 | unfold fee750
    all_goals split <;> norm_num
  · intro i
    unfold param
    split_ifs <;> first | unfold param680 | unfold param700 | unfold param750
    all_goals split <;> norm_num
  intro i hi he
  linarith only [pay n i hl hu hi he,mul_div_cancel₀ (rebate n) hT.ne']

theorem eight (O : AUSO 8) (a : Cube 8) : expSteps O a ≤ (1617/1000:ℝ)^8 := by
  exact (no_search O a (by decide) (by decide)).trans (by norm_num [rebate,coeff])
set_option maxHeartbeats 2000000 in
theorem rate790 :
    (90258295:ℝ)/100000000 ≤ intercept (454/1000) - 790/1000*beta (454/1000) ∧
    beta (454/1000) ≤ 0.56 := by
  refine rate (by norm_num) 1 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [high,low,series]

def param790 : ℕ → ℝ
  | 1 => 2203397132/1000000000
  | 2 => 569560454/1000000000
  | 3 => 199041236/1000000000
  | 4 => 76297290/1000000000
  | 5 => 30259803/1000000000
  | 6 => 12161974/1000000000
  | 7 => 4914195/1000000000
  | _ => 1

def fee790 : ℕ → ℝ
  | 1 => 1164212/1000000
  | 2 => 450796/1000000
  | 3 => 181523/1000000
  | 4 => 73527/1000000
  | 5 => 29812/1000000
  | 6 => 12089/1000000
  | 7 => 4903/1000000
  | _ => 0

set_option maxHeartbeats 8000000 in
theorem rows790 (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 7) :
    TerminalEntropy.charge (param790 d) ≤
      (intercept (454/1000)-790/1000*beta (454/1000))*d ∧
    TerminalEntropy.price (param790 d) ≤ fee790 d := by
  suffices h : TerminalEntropy.charge (param790 d) ≤ 90258295/100000000*d ∧
      TerminalEntropy.price (param790 d) ≤ fee790 d from
    ⟨h.1.trans (mul_le_mul_of_nonneg_right rate790.1 (Nat.cast_nonneg _)),h.2⟩
  interval_cases d
  · refine entry 1 2 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param790,fee790,high,series]
  · refine entry 2 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param790,fee790,high,series]
  · refine entry 3 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param790,fee790,high,series]
  · refine entry 4 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param790,fee790,high,series]
  · refine entry 6 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param790,fee790,high,series]
  · refine entry 7 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param790,fee790,high,series]
  · refine entry 8 1 ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [param790,fee790,high,series]

set_option maxHeartbeats 3000000 in
theorem sharp7 (O : AUSO 7) (a : Cube 7) : expSteps O a ≤ (41/25:ℝ)^7 := by
  refine from_rows O a (by decide) param790 fee790 (t := 454/1000) (L := 790/1000)
    (by norm_num) (by norm_num) (by positivity) ?_ ?_ rows790 ?_
  · intro d _
    unfold fee790
    split <;> norm_num
  · intro d
    unfold param790
    split <;> norm_num
  intro d lo hi
  interval_cases d <;> norm_num [limit,fee790,binSum,sum_range_succ,Nat.choose]


end
end SinkPrices

#print axioms SinkPrices.no_search
#print axioms SinkPrices.eight
#print axioms SinkPrices.sharp7
```

## Dimension four by ordering the even vertices

For every starting vertex in a four-dimensional AUSO, `Facet21.four_sharp` proves an upper bound of 6381/1000 on the expected number of moves. This implies (8/5)^4 = 6.5536. The bound has slack. For example, the much longer exact search in #1067 gives a maximum of 1207/216. The proof here needs no external enumeration.

* Translate the sink to 0 and number the vertices in binary. Choose a coordinate permutation maximizing the topological ranks of 3 and then 5, lexicographically. This puts 3 before the other weight-two vertices in reverse order and 5 before 6, 9 and 10. The antipode 15 is free. The checker can now work through just 210 orders of the seven remaining even vertices. The proof that an order exists uses the rank of the given orientation.
* At the next even vertex v, write k(w) for the number of even neighbors of odd vertex w already processed. If S is the set of outward neighbors of v and d is its size, then twice the sum of k over S is the sum of k over **all** neighbors of v plus d(d−1). In a square through v, a processed opposite corner contributes to the counts of both adjacent neighbors. Two outward edges force the opposite corner to be processed, and two inward edges force it to be unprocessed. A mixed pair cancels from the difference. This proves the test in `split_sum`.
* Keep a rounded upper bound m(w) in thousandths for each odd vertex. Either its expectation is already bounded or all its processed neighbors are successors with total cost at most k(w)m(w). For each outward subset passing the square test, average the m values and add one step. To update a neighbor w that might point into v, bound v again with w excluded. The conditional bound avoids allowing the same edge in both directions. Every integer division rounds conservatively.
* `Geom21` proves the reduction from a cube to these hypotheses. `Facet21End` proves preservation of the bounds, checks the finite tree with Lean's kernel via `decide +kernel`, then applies the result to every vertex.

Rebuild this section as a separate collection of modules with Lean 4.33.1 and the matching Mathlib. Save each block under the indicated filename. With the module directory on LEAN_PATH, compile in the order shown using `lean -j2 -o Name.olean Name.lean`. The final axiom checks report only propext, Classical.choice and Quot.sound.

The small Core21 module reproduces the definitions from @ChaloupeMusic's proposed statement #12 at 60baa70 and just the required lemmas from #696 at 5fafb64, including the AUSO core adapted from @DataCraftsmanAU (#441, #447). Keeping it separate avoids importing the full entropy and price calculations. Do not also import EdgeDegree or the statement in this separate build. The dimension-four argument is by @jamesl34j.

### Core21.lean

```lean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Convert
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
namespace Bio

namespace RandomEdgeAUSO

/-- A vertex of the `n`-cube `{0,1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Flip coordinate `i` of a vertex (api: PR #91's `flipv`, renamed per PR #12). -/
def flipAt {n : ℕ} (v : Cube n) (i : Fin n) : Cube n :=
  Function.update v i (!(v i))

/-- `v` is a sink of the face given by the partial assignment `p`
(`none` = free, `some b` = fixed to `b`): it agrees with every fixed
coordinate and has no out-edge at any free coordinate. -/
def IsSinkIn {n : ℕ} (orient : Cube n → Fin n → Bool) (p : Fin n → Option Bool) (v : Cube n) : Prop :=
  (∀ i b, p i = some b → v i = b) ∧ (∀ i, p i = none → orient v i = false)

/-- An acyclic unique sink orientation of the `n`-cube, bundled:
antisymmetry on every edge, a rank strictly increasing along out-edges and
bounded by `2^n` (no loss of generality on the finite cube: any acyclic
orientation admits such a rank, e.g. longest directed path ending at `v`),
and a unique sink in every face. -/
structure AUSO (n : ℕ) where
  orient : Cube n → Fin n → Bool
  consistent : ∀ v i, orient (flipAt v i) i = !(orient v i)
  rank : Cube n → ℕ
  rank_lt : ∀ v, rank v < 2 ^ n
  rank_mono : ∀ v i, orient v i = true → rank v < rank (flipAt v i)
  face_unique_sink : ∀ p : Fin n → Option Bool, ∃! v, IsSinkIn orient p v

/-- Out-neighbour coordinates of `v`: the indices `i` with an out-edge
`v → flipAt v i`. Distinct indices give distinct neighbours, so averaging
over this finset is the uniform Random-Edge choice. -/
def outIdx {n : ℕ} (O : AUSO n) (v : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => O.orient v i = true)

/-- Fuel recursion for the expected hitting time: `0` at fuel `0` or at a
sink (no out-neighbours), else `1 +` the average over out-neighbours. -/
noncomputable def expAux {n : ℕ} (O : AUSO n) : ℕ → Cube n → ℝ
  | 0, _ => 0
  | k + 1, v =>
      if (outIdx O v).card = 0 then 0
      else 1 + (∑ i ∈ outIdx O v, expAux O k (flipAt v i)) / ((outIdx O v).card : ℝ)

/-- Expected Random-Edge steps from `v` to the sink of `O`, with fuel `2^n`;
adequate by `rank_lt` + `rank_mono` (see module doc). -/
noncomputable def expSteps {n : ℕ} (O : AUSO n) (v : Cube n) : ℝ :=
  expAux O (2 ^ n) v

end RandomEdgeAUSO
end Bio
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


noncomputable section
def idx {n : ℕ} (O : AUSO n) (v : Cube n) := (topoRank O v).val+1

theorem idx_inj {n : ℕ} (O : AUSO n) : Function.Injective (idx O) := by
  intro u v h
  apply (topoEquiv O).symm.injective
  exact Fin.ext (Nat.succ.inj h)

theorem idx_last {n : ℕ} (O : AUSO n) : idx O (globalSink O) = 2^n := by
  unfold idx
  rw [topoRank_globalSink]
  have : 0 < 2^n := by positivity
  omega

end
end SuffixAUSO
namespace SiblingWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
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

theorem back {n : ℕ} (O : AUSO n) {v : Cube n} {i : Fin n} (hi : O.orient v i = false) :
    (topoRank O (flipAt v i)).val < (topoRank O v).val := by
  have h := topoRank_lt_of_orient O (show O.orient (flipAt v i) i = true by
    rw [O.consistent,hi]; rfl)
  rwa [flipAt_involutive] at h

end SiblingWalk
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

end
end OrderFilter
```

### Facet21Base.lean

```lean
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace Facet21
noncomputable section
structure Pt where
  r : ℕ
  e : ℝ

def nbr (v : ℕ) := [v ^^^ 1, v ^^^ 2, v ^^^ 4, v ^^^ 8]
def ev := [0,3,5,6,9,10,12,15]
def od := [1,2,4,7,8,11,13,14]
def dest (x : ℕ → Pt) (v : ℕ) := (nbr v).filter fun w => decide ((x v).r < (x w).r)
def cost (x : ℕ → Pt) (s : List ℕ) := (s.map fun w => 1 + (x w).e).sum

structure Basic (x : ℕ → Pt) : Prop where
  inj : ∀ v < 16, ∀ w < 16, (x v).r = (x w).r → v = w
  stop : (x 0).e = 0
  live : ∀ v < 16, v ≠ 0 → dest x v ≠ []
  bell : ∀ v < 16, ((dest x v).length : ℝ) * (x v).e = cost x (dest x v)
  rect : ∀ v ∈ ev, ∀ a ∈ nbr v, ∀ b ∈ nbr v, a ≠ b →
    (a ∈ dest x v → b ∈ dest x v → (x v).r < (x (v ^^^ a ^^^ b)).r) ∧
    (a ∉ dest x v → b ∉ dest x v → (x (v ^^^ a ^^^ b)).r < (x v).r)
  high : ∀ v ∈ [3,5,6,9,10,12,15], (x v).r < (x 0).r
  mid : ∀ v ∈ [5,6,9,10,12], (x v).r < (x 3).r
  low : ∀ v ∈ [6,9,10], (x v).r < (x 5).r

end
end Facet21
```

### Facet21Sum.lean

```lean
import Facet21Base

/- Count the processed diagonals of squares twice. At a vertex v, every
square with two outward edges contributes one extra count to the outward
side. Squares with two inward edges contribute none. -/
namespace Facet21
open Finset

private theorem nb_facts : ∀ v ∈ ev, (nbr v).Nodup ∧
    ∀ a ∈ nbr v, (nbr a).Nodup ∧
      (nbr a).toFinset = (nbr v).toFinset.image (fun b => v ^^^ a ^^^ b) ∧
      ∀ b ∈ nbr v, v ^^^ a ^^^ b = v ^^^ b ^^^ a ∧ (a = b → v ^^^ a ^^^ b = v) := by
  decide +kernel

private theorem count_sum (l : List ℕ) (hl : l.Nodup) (p : ℕ → Bool) :
    (l.filter p).length = ∑ i ∈ l.toFinset, if p i then 1 else 0 := by
  rw [List.sum_toFinset _ hl]
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

theorem split_sum {x : ℕ → Pt} (hx : Basic x) {v : ℕ} (hv : v ∈ ev) {k : ℕ → ℕ}
    (hk : ∀ w ∈ nbr v, k w = ((nbr w).filter fun u => decide ((x v).r < (x u).r)).length) :
    2 * ((dest x v).map k).sum = ((nbr v).map k).sum +
      (dest x v).length * ((dest x v).length - 1) := by
  let T := (nbr v).toFinset
  let D := (dest x v).toFinset
  let C (a b : ℕ) : ℕ := if (x v).r < (x (v ^^^ a ^^^ b)).r then 1 else 0
  let J (a : ℕ) : ℕ := if a ∈ D then 1 else 0
  obtain ⟨nt,n⟩ := nb_facts v hv
  have nd : (dest x v).Nodup := nt.filter _
  have sub : D ⊆ T := fun _ ha =>
    List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  have row (a : ℕ) (ha : a ∈ T) : k a = ∑ b ∈ T, C a b := by
    have ha' := List.mem_toFinset.mp ha
    rw [hk a ha',count_sum _ (n a ha').1,(n a ha').2.1,sum_image]
    · simp [T,C]
    intro b _ c _ h
    have e := congrArg (fun z => (v ^^^ a) ^^^ z) h
    simpa [← Nat.xor_assoc] using e
  have pair (a : ℕ) (ha : a ∈ T) (b : ℕ) (hb : b ∈ T) :
      J a * C a b + J b * C b a + (if a = b then J a else 0) =
        C a b + J a * J b := by
    have ha' := List.mem_toFinset.mp ha
    have hb' := List.mem_toFinset.mp hb
    obtain ⟨symm,diag⟩ := (n a ha').2.2 b hb'
    unfold C J D
    rw [← symm]
    simp only [List.mem_toFinset]
    by_cases he : a = b
    · subst b
      rw [diag rfl]
      by_cases e : a ∈ dest x v <;> simp [e]
    obtain ⟨hin,hout⟩ := hx.rect v hv a ha' b hb' he
    by_cases a' : a ∈ dest x v <;> by_cases b' : b ∈ dest x v
    · simp [he, a', b', hin a' b']
    · simp [he, a', b']
    · simp [he, a', b']
    · simp [he, a', b', (hout a' b').not_gt]
  have j : ∑ a ∈ T, J a = D.card := by
    simp only [J,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,
      smul_eq_mul,mul_one]
  have t : (∑ a ∈ T, ∑ b ∈ T, C a b) = ∑ a ∈ T, k a :=
    (sum_congr rfl row).symm
  have d : (∑ a ∈ T, ∑ b ∈ T, J a * C a b) = ∑ a ∈ D, k a := by
    simp only [← mul_sum]
    rw [sum_congr (s₂ := T) (g := fun a => J a * k a) rfl
      (fun a ha => congrArg (J a * ·) (row a ha).symm)]
    simp [J, inter_eq_right.mpr sub]
  have e := sum_congr (s₁ := T) rfl (fun a ha =>
    sum_congr (s₁ := T) rfl (fun b hb => pair a ha b hb))
  simp only [sum_add_distrib,sum_ite_eq] at e
  rw [sum_comm (f := fun a b => J b * C b a),d,t] at e
  have diag : (∑ a ∈ T, if a ∈ T then J a else 0) = D.card :=
    (sum_congr rfl (fun a ha => if_pos ha)).trans j
  rw [diag] at e
  have jj : (∑ a ∈ T, ∑ b ∈ T, J a * J b) = D.card * D.card := by
    simp only [← mul_sum, ← sum_mul, j]
  rw [jj] at e
  rw [← List.sum_toFinset _ nd,← List.sum_toFinset _ nt,← List.toFinset_card_of_nodup nd]
  change 2 * ∑ a ∈ D, k a = (∑ a ∈ T, k a) + D.card * (D.card - 1)
  rw [Nat.mul_sub, mul_one]
  have : D.card ≤ D.card * D.card := Nat.le_mul_self _
  omega

#print axioms split_sum
end Facet21
```

### Geom21.lean

```lean
import Core21
import Facet21Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

namespace Facet21
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section

namespace Geometry

abbrev Perm := Equiv.Perm (Fin 4)

variable (O : AUSO 4) (p : Perm)

/-- Relabel the sink as zero and assign bit i to the ambient direction p i. -/
def vertex (v : ℕ) : Cube 4 := fun j =>
  if v.testBit (p.symm j).val then !(globalSink O j) else globalSink O j

def points (v : ℕ) : Pt := ⟨idx O (vertex O p v),expSteps O (vertex O p v)⟩

theorem vertex_zero : vertex O p 0 = globalSink O := by
  funext j
  simp [vertex]

theorem vertex_inj {v w : ℕ} (hv : v < 16) (hw : w < 16)
    (h : vertex O p v = vertex O p w) : v = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 4
  · have e := congrFun h (p ⟨i,hi⟩)
    simp only [vertex, Equiv.symm_apply_apply] at e
    cases hv' : v.testBit i <;> cases hw' : w.testBit i <;> simp_all
  have hpow : 16 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (hv.trans_le hpow),Nat.testBit_lt_two_pow (hw.trans_le hpow)]

theorem rank_inj (v : ℕ) (hv : v < 16) (w : ℕ) (hw : w < 16)
    (h : (points O p v).r = (points O p w).r) : v = w :=
  vertex_inj O p hv hw (idx_inj O h)

theorem covers (u : Cube 4) : ∃ i < 16, expSteps O u = (points O p i).e := by
  let f : Fin 16 → Cube 4 := fun i => vertex O p i.val
  have inj : Function.Injective f :=
    fun i j h => Fin.ext (vertex_inj O p i.isLt j.isLt h)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin,card_cube]; decide⟩
  obtain ⟨i,rfl⟩ := bij.surjective u
  exact ⟨i.val,i.isLt,rfl⟩

def toggle (v : ℕ) (i : Fin 4) := v ^^^ (2 ^ i.val)

theorem flip (v : ℕ) (i : Fin 4) :
    vertex O p (toggle v i) = flipAt (vertex O p v) (p i) := by
  funext j
  obtain ⟨k,rfl⟩ := p.surjective j
  by_cases hk : k = i
  · subst k
    rw [flipAt_self]
    cases h : v.testBit i.val <;> simp [vertex,toggle,h]
  rw [flipAt_ne_coord _ (fun h => hk (p.injective h))]
  have ne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
  simp [vertex,toggle,ne]

theorem neighbor (v a : ℕ) : a ∈ nbr v ↔ ∃ i, a = toggle v i := by
  simp only [nbr,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  rintro ⟨i,rfl⟩
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr rfl))

theorem ahead (v : ℕ) (i : Fin 4) :
    (points O p v).r < (points O p (toggle v i)).r ↔ O.orient (vertex O p v) (p i) = true := by
  change idx O (vertex O p v) < idx O (vertex O p (toggle v i)) ↔ _
  rw [flip]
  constructor
  · intro lt
    by_contra h
    have b := SiblingWalk.back O (Bool.eq_false_iff.mpr h)
    exact (not_lt_of_gt b) (Nat.lt_of_succ_lt_succ lt)
  intro h
  exact Nat.succ_lt_succ (topoRank_lt_of_orient O h)

theorem arc (v : ℕ) (i : Fin 4) :
    toggle v i ∈ dest (points O p) v ↔ O.orient (vertex O p v) (p i) = true := by
  rw [dest,List.mem_filter,decide_eq_true_eq,ahead,
    and_iff_right ((neighbor v (toggle v i)).mpr ⟨i,rfl⟩)]

theorem live (v : ℕ) (hv : v < 16) (hne : v ≠ 0) : dest (points O p) v ≠ [] := by
  have ne : vertex O p v ≠ globalSink O := by
    rw [← vertex_zero O p]
    exact fun h => hne (vertex_inj O p hv (by decide) h)
  have hd := mt (card_outIdx_eq_zero_iff O _).mp ne
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
  obtain ⟨i,rfl⟩ := p.surjective j
  have h := (arc O p v i).mpr ((mem_outIdx_iff O _ _).mp hj)
  intro e
  rw [e] at h
  contradiction

theorem filter_step (b : ℕ → Bool) (f : ℕ → ℝ) (a : ℕ) (s : List ℕ) :
    (((a :: s).filter b).map f).sum =
      (if b a then f a else 0) + ((s.filter b).map f).sum := by
  cases h : b a <;> simp [h]

theorem sum_dest (v : ℕ) (f : Cube 4 → ℝ) :
    ((dest (points O p) v).map fun w => f (vertex O p w)).sum =
      ∑ j ∈ outIdx O (vertex O p v), f (flipAt (vertex O p v) j) := by
  rw [outIdx,sum_filter,← Equiv.sum_comp p,Fin.sum_univ_four]
  change ((([toggle v 0,toggle v 1,toggle v 2,toggle v 3]).filter
    fun w => decide ((points O p v).r < (points O p w).r)).map
    fun w => f (vertex O p w)).sum = _
  simp only [filter_step,decide_eq_true_eq,ahead,flip,List.filter_nil,List.map_nil,
    List.sum_nil,add_zero,add_assoc]

theorem bell (v : ℕ) :
    ((dest (points O p) v).length : ℝ) * (points O p v).e =
      cost (points O p) (dest (points O p) v) := by
  have len := sum_dest O p v (fun _ => 1)
  simp [List.map_const',List.sum_replicate] at len
  change ((dest (points O p) v).length : ℝ) * expSteps O (vertex O p v) =
    ((dest (points O p) v).map fun w => 1 + expSteps O (vertex O p w)).sum
  rw [sum_dest O p v (fun u => 1 + expSteps O u),sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  have eq : ((dest (points O p) v).length : ℝ) = (outIdx O (vertex O p v)).card := by
    exact_mod_cast len
  rw [eq]
  by_cases hd : (outIdx O (vertex O p v)).card = 0
  · rw [card_eq_zero.mp hd]
    simp
  have hp : ((outIdx O (vertex O p v)).card:ℝ) ≠ 0 := by exact_mod_cast hd
  rw [expSteps_bellman O hd,mul_add,mul_one,mul_div_cancel₀ _ hp]

/-- Opposite vertices of a square have a strict order whenever both edges
at the first vertex point the same way. -/
theorem compare_corner (u : Cube 4) (i j : Fin 4) (ne : i ≠ j)
    (b : Bool) (hi : O.orient u i = b) (hj : O.orient u j = b) :
    if b then idx O u < idx O (flipAt (flipAt u i) j)
    else idx O (flipAt (flipAt u i) j) < idx O u := by
  have neq : idx O (flipAt (flipAt u i) j) ≠ idx O u := by
    intro e
    have h := congrArg (fun w => flipAt w j) (idx_inj O e)
    simp only [flipAt_involutive] at h
    exact ne (flipAt_inj u h)
  have hfix (k : Fin 4) (hk : k ∉ ({i,j} : Finset (Fin 4))) :
      flipAt (flipAt u i) j k = u k := by
    simp at hk
    rw [flipAt_ne_coord _ hk.2,flipAt_ne_coord _ hk.1]
  have hb (k : Fin 4) (hk : k ∈ ({i,j} : Finset (Fin 4))) : O.orient u k = b := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hi
    exact hj
  have e := OrderFilter.extreme O u (flipAt (flipAt u i) j) {i,j} hfix b hb
  cases b
  · exact lt_of_le_of_ne e neq
  exact lt_of_le_of_ne e neq.symm

theorem rect (v a : ℕ) (ha : a ∈ nbr v) (b : ℕ) (hb : b ∈ nbr v) (ne : a ≠ b) :
    (a ∈ dest (points O p) v → b ∈ dest (points O p) v →
      (points O p v).r < (points O p (v ^^^ a ^^^ b)).r) ∧
    (a ∉ dest (points O p) v → b ∉ dest (points O p) v →
      (points O p (v ^^^ a ^^^ b)).r < (points O p v).r) := by
  obtain ⟨i,rfl⟩ := (neighbor _ _).mp ha
  obtain ⟨j,rfl⟩ := (neighbor _ _).mp hb
  have hij : p i ≠ p j := fun h => ne (congrArg (toggle v) (p.injective h))
  have eq : v ^^^ toggle v i ^^^ toggle v j = toggle (toggle v i) j := by
    unfold toggle
    rw [← Nat.xor_assoc v v,Nat.xor_self,Nat.zero_xor,
      ← Nat.xor_assoc,Nat.xor_comm _ v]
  rw [arc,arc,eq]
  simp only [points,flip]
  constructor
  · exact fun hi hj => compare_corner O _ _ _ hij true hi hj
  exact fun hi hj => compare_corner O _ _ _ hij false
    (Bool.eq_false_iff.mpr hi) (Bool.eq_false_iff.mpr hj)

theorem high (v : ℕ) (hv : v ∈ [3,5,6,9,10,12,15]) :
    (points O p v).r < (points O p 0).r := by
  have h : v < 16 ∧ v ≠ 0 := by simp at hv; omega
  refine lt_of_le_of_ne ?_ (fun e => h.2 (rank_inj O p _ h.1 _ (by decide) e))
  change idx O (vertex O p v) ≤ idx O (vertex O p 0)
  rw [vertex_zero,idx_last]
  exact (topoRank O _).isLt

/-- The normalized coordinates maximize the rank of 3 and, among ties,
the rank of 5. There are 16 distinct positive ranks. -/
def score := 16 * (points O p 3).r + (points O p 5).r

def Moves (q : Perm) (a b : ℕ) := ∀ i : Fin 4, a.testBit i.val = b.testBit (q i).val

instance (q : Perm) (a b : ℕ) : Decidable (Moves q a b) := by
  unfold Moves
  infer_instance

theorem permute (q : Perm) (a b : ℕ) (h : Moves q a b) :
    (points O (q.trans p) a).r = (points O p b).r := by
  unfold Moves at h
  change idx O (vertex O (q.trans p) a) = idx O (vertex O p b)
  apply congrArg (idx O)
  funext j
  simp only [vertex,Equiv.symm_trans_apply,h,Equiv.apply_symm_apply]

theorem first_move (v : ℕ) (hv : v ∈ [5,6,9,10,12]) :
    v < 16 ∧ v ≠ 3 ∧ ∃ q : Perm, Moves q 3 v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  refine ⟨by omega,by omega,?_⟩
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨Equiv.swap 1 2,by decide⟩
  · exact ⟨Equiv.swap 0 2,by decide⟩
  · exact ⟨Equiv.swap 1 3,by decide⟩
  · exact ⟨Equiv.swap 0 3,by decide⟩
  exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3),by decide⟩

theorem second_move (v : ℕ) (hv : v ∈ [6,9,10]) :
    v < 16 ∧ v ≠ 5 ∧ ∃ q : Perm, Moves q 3 3 ∧ Moves q 5 v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  refine ⟨by omega,by omega,?_⟩
  rcases hv with rfl|rfl|rfl
  · exact ⟨Equiv.swap 0 1,by decide⟩
  · exact ⟨Equiv.swap 2 3,by decide⟩
  exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3),by decide⟩

theorem mid (best : ∀ q, score O q ≤ score O p)
    (v : ℕ) (hv : v ∈ [5,6,9,10,12]) : (points O p v).r < (points O p 3).r := by
  obtain ⟨lt,ne,q,hq⟩ := first_move v hv
  have h := best (q.trans p)
  unfold score at h
  rw [permute O p q _ _ hq] at h
  have b : (points O p 5).r ≤ 16 := (topoRank O _).isLt
  have a : 1 ≤ (points O (q.trans p) 5).r := Nat.succ_pos _
  exact lt_of_le_of_ne (by omega) (fun e => ne (rank_inj O p _ lt _ (by decide) e))

theorem low (best : ∀ q, score O q ≤ score O p)
    (v : ℕ) (hv : v ∈ [6,9,10]) : (points O p v).r < (points O p 5).r := by
  obtain ⟨lt,ne,q,h3,h5⟩ := second_move v hv
  have h := best (q.trans p)
  unfold score at h
  rw [permute O p q _ _ h3,permute O p q _ _ h5] at h
  exact lt_of_le_of_ne (by omega) (fun e => ne (rank_inj O p _ lt _ (by decide) e))

end Geometry

open Geometry

theorem realize (O : AUSO 4) : ∃ x : ℕ → Pt, Basic x ∧
    ∀ v : Cube 4, ∃ i < 16, expSteps O v = (x i).e := by
  classical
  obtain ⟨p,_,hp⟩ := exists_max_image univ (score O) ⟨Equiv.refl _,mem_univ _⟩
  have best (q) := hp q (mem_univ _)
  refine ⟨points O p,⟨rank_inj O p,?_,live O p,fun v _ => bell O p v,
    fun v _ => rect O p v,high O p,mid O p best,low O p best⟩,covers O p⟩
  change expSteps O (vertex O p 0) = 0
  rw [vertex_zero]
  exact expSteps_eq_zero_of_card_zero O ((card_outIdx_eq_zero_iff O _).mpr rfl)

end
end Facet21

#print axioms Facet21.realize

namespace Facet21

/-- The previously sorted vertices include the two required predecessors
whenever the next vertex depends on them. -/
def Allowed : List ℕ → List ℕ → Prop
  | _, [] => True
  | p, v :: t => ((v ∈ [5,6,9,10,12] → 3 ∈ p) ∧ (v ∈ [6,9,10] → 5 ∈ p)) ∧ Allowed (v::p) t

theorem allowed_of_order {x : ℕ → Pt} (hx : Basic x) (p t : List ℕ)
    (hc : ∀ a ∈ ev, a ∈ p ∨ a ∈ t)
    (hp : t.Pairwise (fun v w => (x w).r < (x v).r)) : Allowed p t := by
  induction t generalizing p with
  | nil => exact True.intro
  | cons v t ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hp
    have prev (a : ℕ) (ha : a ∈ ev) (lt : (x v).r < (x a).r) : a ∈ p := by
      rcases hc a ha with h|h
      · exact h
      rcases List.mem_cons.mp h with rfl|h
      · exact (lt_irrefl _ lt).elim
      exact (not_lt_of_gt (first a h) lt).elim
    refine ⟨⟨fun h => prev 3 (by decide) (hx.mid v h),
      fun h => prev 5 (by decide) (hx.low v h)⟩,ih (v::p) ?_ rest⟩
    intro a ha
    rcases hc a ha with h|h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl (List.mem_cons_self ..)
    exact Or.inr h

theorem ordered {x : ℕ → Pt} (hx : Basic x) : ∃ t : List ℕ,
    (0::t).Perm ev ∧ (0::t).Pairwise (fun v w => (x w).r < (x v).r) ∧ Allowed [0] t := by
  let s : List ℕ := [3,5,6,9,10,12,15]
  let cmp := fun v w => decide ((x w).r ≤ (x v).r)
  let t := s.mergeSort cmp
  have ht : t.Perm s := List.mergeSort_perm s cmp
  have tr (a b c : ℕ) : cmp a b → cmp b c → cmp a c := by
    simp only [cmp,decide_eq_true_eq]
    exact fun h k => k.trans h
  have tot (a b : ℕ) : cmp a b || cmp b a := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have weak : t.Pairwise (fun v w => (x w).r ≤ (x v).r) := by
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort (le := cmp) tr tot s
  have diff : t.Pairwise (· ≠ ·) := ht.nodup_iff.mpr (by unfold s; decide)
  have small (a : ℕ) (ha : a ∈ t) : a < 16 := by
    have h := ht.mem_iff.mp ha
    simp [s] at h
    omega
  have strict : t.Pairwise (fun v w => (x w).r < (x v).r) := by
    refine (weak.and diff).imp_of_mem ?_
    intro a b ha hb h
    exact lt_of_le_of_ne h.1 fun e => h.2 (hx.inj a (small _ ha) b (small _ hb) e.symm)
  have all : (0::t).Perm ev := ht.cons 0
  refine ⟨t,all,List.pairwise_cons.mpr ⟨fun v hv => hx.high v (ht.mem_iff.mp hv),strict⟩,
    allowed_of_order hx _ _ ?_ strict⟩
  intro a ha
  rcases List.mem_cons.mp (all.mem_iff.mpr ha) with rfl|h
  · exact Or.inl (List.mem_cons_self ..)
  exact Or.inr h

end Facet21

#print axioms Facet21.ordered
```

### Facet21End.lean

```lean
import Facet21Sum
import Geom21

namespace Facet21

/-!
Process even vertices from largest to smallest topological index. For an odd vertex
w, k w counts processed neighbors and m w records an upper estimate in thousandths.
Either m w already bounds the expectation at w in those units, or the processed
neighbors are all successors and their total cost in thousandths (one step plus
the expectation at each destination) is at most k w * m w. See Good and finished.
-/
def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | w::t => let l := subs t; l ++ l.map (w :: ·)

structure Reg where
  k : ℕ → ℕ
  m : ℕ → ℕ

def initial : Reg :=
  ⟨fun w => if 0 ∈ nbr w then 1 else 0,fun w => if 0 ∈ nbr w then 1000 else 0⟩

def estimate (s : Reg) (g : List ℕ) :=
  1000 + ((g.map s.m).sum / g.length + 1)

/-- The argument i specifies a neighbor known to point into v. The sentinel
16 gives an unconditional bound. For each possible outgoing subset g we test
the exact count identity from split_sum, then round the mean upwards. -/
def ceilEven (s : Reg) (v : ℕ) (i : ℕ) :=
  let total := ((nbr v).map s.k).sum
  ((subs (nbr v)).map (fun g =>
    if 2 * (g.map s.k).sum = total + g.length * (g.length - 1) ∧ i ∉ g
    then estimate s g else 0)).foldr max 0

/-- In the partial sum case a newly added neighbor v of w contributes one
step plus the conditional bound with w excluded. Taking the maximum preserves
the old estimate if all of w's successors have already been processed. -/
def advance (s : Reg) (v : ℕ) : Reg :=
  ⟨fun w => if w ∈ nbr v then s.k w + 1 else s.k w,
   fun w => if w ∈ nbr v then max (s.m w)
      ((s.k w * s.m w + 1000 + ceilEven s v w) / (s.k w + 1) + 1) else s.m w⟩

def test (s : Reg) (v : ℕ) :=
  decide (ceilEven s v 16 ≤ 6381) && (nbr v).all (fun w => decide ((advance s v).m w ≤ 6381))

/-- The symmetry conditions in Basic leave 210 possible orders. -/
def gate (p : List ℕ) (v : ℕ) :=
  decide ((v ∈ [5,6,9,10,12] → 3 ∈ p) ∧ (v ∈ [6,9,10] → 5 ∈ p))

def verify : ℕ → Reg → List ℕ → List ℕ → Bool
 | 0,_,_,_ => true
 | n+1,s,p,t => t.all fun v => !(gate p v) || (test s v && verify n (advance s v) (v::p) (t.erase v))

def check := verify 7 initial [0] [3,5,6,9,10,12,15]

end Facet21

namespace Facet21
noncomputable section

variable {x : ℕ → Pt} {v w : ℕ} {p : List ℕ} {s : Reg}

theorem ev_lt : ∀ v ∈ ev, v < 16 := by decide
theorem od_lt : ∀ v ∈ od, v < 16 := by decide
theorem od_ne : ∀ v ∈ od, v ≠ 0 := by decide
theorem ev_adj : ∀ v ∈ ev, ∀ w ∈ nbr v, w ∈ od ∧ v ∈ nbr w := by decide
theorem od_adj : ∀ w ∈ od, ∀ v ∈ nbr w, v ∈ ev ∧ w ∈ nbr v := by decide
theorem disj : ∀ v ∈ ev, ∀ w ∈ od, v ≠ w := by decide
theorem odd_nd : ∀ w ∈ od, (nbr w).Nodup := by decide

theorem rounded {d : ℕ} (n : ℕ) (hd : 0 < d) :
    (n : ℝ) ≤ (d : ℝ) * ((n / d + 1 : ℕ) : ℝ) := by
  have h : n < (n / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [mul_comm]
  exact_mod_cast h.le

theorem summed (s : Reg) (g : List ℕ) (h : ∀ a ∈ g, 1000 * (x a).e ≤ s.m a) :
    1000 * cost x g ≤ (g.length : ℝ) * 1000 + ((g.map s.m).sum : ℝ) := by
  induction g with
  | nil => simp [cost]
  | cons a g ih =>
    have z := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have y := h a (List.mem_cons_self ..)
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at z ⊢
    linarith only [y,z]

theorem submem (f : ℕ → Bool) (g : List ℕ) : g.filter f ∈ subs g := by
  induction g with
  | nil => simp [subs]
  | cons a g ih =>
    rw [subs,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact List.mem_append_left _ ih

theorem maxmem {i : ℕ} {g : List ℕ} (h : i ∈ g) : i ≤ g.foldr max 0 := by
  induction g with
  | nil => simp at h
  | cons a g ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

theorem evenBound (hx : Basic x) (hv : v ∈ ev)
    (hk : ∀ w ∈ nbr v, s.k w = ((nbr w).filter fun u => decide ((x v).r < (x u).r)).length)
    (hm : ∀ a ∈ dest x v, 1000 * (x a).e ≤ s.m a) {i : ℕ} (hi : i ∉ dest x v) :
    1000 * (x v).e ≤ ceilEven s v i := by
  by_cases h : v = 0
  · rw [h,hx.stop,mul_zero]
    positivity
  have e : estimate s (dest x v) ≤ ceilEven s v i := by
    apply maxmem
    refine List.mem_map.mpr ⟨_,submem (fun w => decide ((x v).r < (x w).r)) (nbr v),?_⟩
    exact if_pos ⟨split_sum hx hv hk, hi⟩
  apply le_trans _ (Nat.cast_le.mpr e)
  have pos := List.length_pos_iff.mpr (hx.live _ (ev_lt _ hv) h)
  have q := rounded (((dest x v).map s.m).sum) pos
  have z := summed s (dest x v) hm
  rw [← hx.bell v (ev_lt _ hv)] at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (dest x v).length by exact_mod_cast pos)
  unfold estimate
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at q ⊢
  linarith only [z, q]

def seen (p : List ℕ) (w : ℕ) := p.filter fun u => decide (w ∈ nbr u)

structure Good (x : ℕ → Pt) (p : List ℕ) (s : Reg) : Prop where
  bounded : ∀ w ∈ od, s.m w ≤ 6381
  count : ∀ w ∈ od, s.k w = (seen p w).length
  mass : ∀ w ∈ od, 1000 * (x w).e ≤ s.m w ∨
    (seen p w ⊆ dest x w ∧ 1000 * cost x (seen p w) ≤ (s.k w : ℝ) * s.m w)

theorem finished (hx : Basic x) (hp : p.Nodup) (hs : Good x p s)
    (hw : w ∈ od) (all : dest x w ⊆ p) : 1000 * (x w).e ≤ s.m w := by
  rcases hs.mass w hw with z|⟨sub,h⟩
  · exact z
  have perm : (seen p w).Perm (dest x w) := by
    apply (List.perm_ext_iff_of_nodup (hp.filter _) ((odd_nd w hw).filter _)).mpr
    intro v
    exact ⟨fun hv => sub hv,fun hv => List.mem_filter.mpr
      ⟨all hv,decide_eq_true (od_adj w hw v (List.mem_filter.mp hv).1).2⟩⟩
  have c : cost x (seen p w) = cost x (dest x w) := (perm.map _).sum_eq
  rw [hs.count w hw,perm.length_eq,c,← hx.bell w (od_lt w hw)] at h
  have pos := List.length_pos_iff.mpr (hx.live w (od_lt w hw) (od_ne w hw))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (dest x w).length by exact_mod_cast pos)
  linarith only [h]

theorem initialGood (hx : Basic x) : Good x [0] initial := by
  constructor
  · intro w _
    simp only [initial]
    split <;> decide
  · intro w hw
    have c : w ∈ nbr 0 ↔ 0 ∈ nbr w :=
      ⟨fun h => (ev_adj _ (by decide : 0 ∈ ev) _ h).2,fun h => (od_adj _ hw _ h).2⟩
    by_cases h : 0 ∈ nbr w <;> simp [initial,seen,c,h]
  intro w hw
  right
  by_cases h : w ∈ nbr 0
  · have i := (ev_adj _ (by decide : 0 ∈ ev) _ h).2
    have f : 0 ∈ dest x w := by
      obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp
        (List.length_pos_iff.mpr (hx.live w (od_lt _ hw) (od_ne _ hw)))
      obtain ⟨ha',r⟩ := List.mem_filter.mp ha
      have t : (x w).r < (x a).r := of_decide_eq_true r
      refine List.mem_filter.mpr ⟨i,decide_eq_true ?_⟩
      rcases List.mem_cons.mp (show a ∈ 0::[3,5,6,9,10,12,15] from (od_adj _ hw _ ha').1) with rfl|ha
      · exact t
      exact t.trans (hx.high a ha)
    simp [seen,h,initial,i,cost,hx.stop,f]
  simp [seen,h,cost]; positivity

theorem advanceMass (s : Reg) (v w : ℕ) (hw : w ∈ nbr v) :
    (s.k w : ℝ) * s.m w + 1000 + ceilEven s v w ≤
      ((advance s v).k w : ℝ) * (advance s v).m w := by
  let a := s.k w * s.m w + 1000 + ceilEven s v w
  have r := rounded a (show 0 < s.k w + 1 by omega)
  have m : a / (s.k w + 1) + 1 ≤ (advance s v).m w := by
    simp only [advance,if_pos hw]
    exact le_max_right _ _
  have l := r.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m) (by positivity))
  simpa only [a,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,advance,if_pos hw] using l

end
end Facet21

namespace Facet21
noncomputable section

variable {x : ℕ → Pt} {v w : ℕ} {p : List ℕ} {s : Reg}

/-- Once all later even vertices are processed, each odd successor has its
whole set of successors accounted for. Propagate the bound to one even
vertex, then update all four incident odd registers. -/
theorem step (hx : Basic x) (hv : v ∈ ev) (hp : p.Nodup)
    (sub : p ⊆ ev) (order : ∀ u ∈ ev, u ∈ p ↔ (x v).r < (x u).r)
    (hs : Good x p s) (ht : test s v = true) :
    1000 * (x v).e ≤ 6381 ∧ Good x (v::p) (advance s v) := by
  have count (w : ℕ) (hw : w ∈ nbr v) :
      s.k w = ((nbr w).filter fun u => decide ((x v).r < (x u).r)).length := by
    have odd := (ev_adj _ hv _ hw).1
    rw [hs.count w odd]
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (hp.filter _) ((odd_nd w odd).filter _)).mpr
    intro u
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨hu,h⟩
      exact ⟨(ev_adj u (sub hu) w h).2,(order u (sub hu)).mp hu⟩
    rintro ⟨hu,h⟩
    have e := od_adj w odd u hu
    exact ⟨(order u e.1).mpr h,e.2⟩
  have doneW (w : ℕ) (hw : w ∈ dest x v) : 1000 * (x w).e ≤ s.m w := by
    have odd := (ev_adj _ hv _ (List.mem_filter.mp hw).1).1
    apply finished hx hp hs odd
    intro u hu
    apply (order u (od_adj _ odd _ (List.mem_filter.mp hu).1).1).mpr
    exact lt_trans (of_decide_eq_true (List.mem_filter.mp hw).2)
      (of_decide_eq_true (List.mem_filter.mp hu).2)
  have h := Bool.and_eq_true_iff.mp ht
  constructor
  · have hn : 16 ∉ dest x v := fun a =>
      lt_irrefl _ (od_lt 16 (ev_adj _ hv _ (List.mem_filter.mp a).1).1)
    have e : (ceilEven s v 16 : ℝ) ≤ 6381 := by
      exact_mod_cast (of_decide_eq_true h.1 : ceilEven s v 16 ≤ 6381)
    exact (evenBound hx hv count doneW hn).trans e
  constructor
  · intro w hw
    by_cases i : w ∈ nbr v
    · exact of_decide_eq_true (List.all_eq_true.mp h.2 w i)
    simpa only [advance,if_neg i] using hs.bounded w hw
  · intro w hw
    by_cases i : w ∈ nbr v <;> simp [seen,advance,i,hs.count w hw]
  intro w hw
  by_cases i : w ∈ nbr v
  · have mono : s.m w ≤ (advance s v).m w := by
      simp only [advance,if_pos i]
      exact le_max_left _ _
    by_cases d : w ∈ dest x v
    · exact Or.inl ((doneW w d).trans (Nat.cast_le.mpr mono))
    rcases hs.mass w hw with e|⟨sub',bound⟩
    · exact Or.inl (e.trans (Nat.cast_le.mpr mono))
    have vw : v ∈ dest x w := by
      have nr : (x v).r ≠ (x w).r := fun e =>
        disj _ hv _ hw (hx.inj _ (ev_lt _ hv) _ (od_lt _ hw) e)
      have le : ¬ (x v).r < (x w).r := fun e =>
        d (List.mem_filter.mpr ⟨i, decide_eq_true e⟩)
      exact List.mem_filter.mpr ⟨(ev_adj _ hv _ i).2,decide_eq_true (by omega)⟩
    have c : seen (v::p) w = v :: seen p w := by simp [seen,i]
    rw [c]
    refine Or.inr ⟨?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact vw
      exact sub' hu
    have e := evenBound hx hv count doneW d
    have z : cost x (v::seen p w) = 1 + (x v).e + cost x (seen p w) := by simp [cost]
    rw [z]
    linarith only [e, bound, advanceMass s v w i]
  simpa [seen,advance,i] using hs.mass w hw

end
end Facet21



namespace Facet21
noncomputable section

variable {x : ℕ → Pt}

theorem sweep (hx : Basic x) (l : List ℕ) {n : ℕ} {s : Reg} {p t : List ℕ}
    (hs : Good x p s)
    (cover : (p ++ l).Perm ev)
    (cross : ∀ a ∈ l, ∀ b ∈ p, (x a).r < (x b).r)
    (sorted : l.Pairwise fun a b => (x b).r < (x a).r)
    (valid : Allowed p l)
    (perm : l.Perm t)
    (len : n = l.length)
    (run : verify n s p t = true) :
    (∀ v ∈ l, 1000 * (x v).e ≤ 6381) ∧ (∀ w ∈ od, 1000 * (x w).e ≤ 6381) := by
  induction l generalizing n s p t with
  | nil =>
    rw [List.append_nil] at cover
    have np := (show ev.Nodup by decide).perm cover.symm
    refine ⟨by simp, ?_⟩
    intro w hw
    have sub : dest x w ⊆ p := by
      intro v hv
      exact cover.mem_iff.mpr (od_adj _ hw _ (List.mem_filter.mp hv).1).1
    exact (finished hx np hs hw sub).trans (by exact_mod_cast hs.bounded _ hw)
  | cons v l ih =>
    obtain ⟨hv,rest⟩ := List.cons_perm_iff_perm_erase.mp perm
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sorted
    have vp : v ∈ ev := cover.mem_iff.mp (List.mem_append_right _ (List.mem_cons_self ..))
    have sub : p ⊆ ev := fun _ h => cover.mem_iff.mp (List.mem_append_left _ h)
    have nd : p.Nodup := (List.nodup_append.mp
      ((show ev.Nodup by decide).perm cover.symm)).1
    have after : ∀ u ∈ ev, u ∈ p ↔ (x v).r < (x u).r := by
      intro u hu
      refine ⟨cross v (by simp) u,fun high => ?_⟩
      rcases List.mem_append.mp (cover.mem_iff.mpr hu) with h|h
      · exact h
      rcases List.mem_cons.mp h with rfl|h
      · exact False.elim ((lt_irrefl _) high)
      exact False.elim ((first u h).not_gt high)
    rw [Allowed] at valid
    have yes : gate p v = true := decide_eq_true valid.1
    rw [len,List.length_cons,verify] at run
    have r := List.all_eq_true.mp run v hv
    simp [yes] at r
    obtain ⟨one,hs'⟩ := step hx vp nd sub after hs r.1
    have cross' : ∀ a ∈ l, ∀ b ∈ v::p, (x a).r < (x b).r := by
      intro a ha b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact first a ha
      exact cross a (List.mem_cons_of_mem _ ha) b hb
    obtain ⟨even,odd⟩ := ih hs' (List.perm_middle.symm.trans cover) cross' later valid.2 rest rfl r.2
    refine ⟨?_,odd⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact one
    exact even u hu

theorem sharp_four (cert : check = true) (hx : Basic x) (i : ℕ) (hi : i < 16) :
    (x i).e ≤ (6381/1000:ℝ) := by
  obtain ⟨l,all,sort,ok⟩ := ordered hx
  obtain ⟨a,b⟩ := List.pairwise_cons.mp sort
  have cross : ∀ u ∈ l, ∀ v ∈ [0], (x u).r < (x v).r := by
    intro u hu v hv
    rw [List.mem_singleton.mp hv]
    exact a u hu
  have perm : l.Perm [3,5,6,9,10,12,15] := (List.perm_cons 0).mp all
  have len : 7 = l.length := perm.length_eq.symm
  obtain ⟨e,o⟩ := sweep hx l (initialGood hx) all cross b ok perm len cert
  have ho : i ∈ ev ∨ i ∈ od := by
    interval_cases i <;> decide
  have h : 1000 * (x i).e ≤ 6381 := by
    rcases ho with h|h
    · rcases List.mem_cons.mp (all.mem_iff.mpr h) with rfl|h
      · rw [hx.stop]
        norm_num
      exact e _ h
    exact o _ h
  linarith only [h]

theorem valid_four (cert : check = true) (hx : Basic x) (i : ℕ) (hi : i < 16) :
    (x i).e ≤ (8/5:ℝ)^4 := (sharp_four cert hx i hi).trans (by norm_num)


end
end Facet21

namespace Facet21

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem passed : check = true := by decide +kernel

theorem all_points {x : ℕ → Pt} (hx : Basic x) (i : ℕ) (hi : i < 16) :
    (x i).e ≤ (8/5:ℝ)^4 := valid_four passed hx i hi

#print axioms all_points
end Facet21

namespace Facet21
open Bio.RandomEdgeAUSO

theorem four_sharp (O : AUSO 4) (v : Cube 4) : expSteps O v ≤ 6381/1000 := by
  obtain ⟨x,hx,labels⟩ := realize O
  obtain ⟨i,hi,e⟩ := labels v
  rw [e]
  exact sharp_four passed hx i hi

theorem four (O : AUSO 4) (v : Cube 4) : expSteps O v ≤ (8/5:ℝ)^4 :=
  (four_sharp O v).trans (by norm_num)

#print axioms four_sharp
#print axioms four
end Facet21
```

## Exact reduction for one outward edge

Let A(n) denote the set of possible expected lengths for any start in dimension n. The set of possible lengths for starts with just one outward edge in dimension n+1 is **exactly** 1+A(n). In particular any improvement of a universal bound in one dimension immediately gives the corresponding shifted bound on this class of starts.

* For the forward direction the starting vertex is a sink in its own facet. Every other vertex there has a path to this sink. Hence the walk's first step takes it to the opposite facet and no subsequent step can take it back. Restrict the orientation, compress its rank and use the Bellman recurrence on the remaining suffix. This is the argument used in [#696 at f722529](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/696/commits/f72252951458e70ebd20d7d2e45c95ffe10ec684).
* Conversely, put the given orientation on the upper facet. Orient the lower facet toward the desired starting corner, and point all vertical edges upward. In any face crossing the two layers, the unique sink must be the sink of the upper part. Every start in the upper layer retains its old value. The corner immediately below a prescribed starting vertex has exactly one outgoing edge.
* `FacetWalk.spectrum` proves both directions. Combining the forward direction with the preceding four-dimensional theorem gives `FacetWalk.first_five`, an upper bound of 7381/1000 for every degree-one start in dimension five.

Compile the following modules after the preceding five. The final axiom reports for the equivalence, preservation of values and the five-dimensional application contain only propext, Classical.choice and Quot.sound.

### Forced21.lean

```lean
import Core21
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
    rw [← card_cube,← card_univ]
    apply card_lt_card
    refine ⟨subset_univ _,fun e => ?_⟩
    exact (lt_irrefl _) (mem_filter.mp (e (mem_univ x))).2
  rank_mono x j hj := by
    have a := O.rank_mono (ins i b x) (i.succAbove j) hj
    rw [← move] at a
    apply card_lt_card
    refine ⟨fun y hy => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2).trans a⟩,?_⟩
    intro e
    have t := e (mem_filter.mpr ⟨mem_univ x,a⟩)
    exact (lt_irrefl _) (mem_filter.mp t).2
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
  · exact iff_of_false h (by rintro g; obtain ⟨l,_,he⟩ := mem_image.mp g; exact Fin.succAbove_ne _ _ he)
  have e : i.succAbove k ∈ image i.succAbove (outIdx (facet O i b) x) ↔ k ∈ outIdx (facet O i b) x := by
    constructor
    · intro he
      obtain ⟨l,hl,eh⟩ := mem_image.mp he
      rwa [← Fin.succAbove_right_injective eh]
    exact fun h => mem_image_of_mem _ h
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
    rw [card_image_of_injective _ (show Function.Injective i.succAbove from Fin.succAbove_right_injective)] at hc
    by_cases hzero : (outIdx (facet O i b) z).card = 0
    · rw [expSteps_eq_zero_of_card_zero O (hc.trans hzero),
        expSteps_eq_zero_of_card_zero _ hzero]
    rw [expSteps_bellman O (hc.trans_ne hzero), expSteps_bellman _ hzero, hc, ho,
      sum_image (show Function.Injective i.succAbove from Fin.succAbove_right_injective).injOn]
    congr 2
    apply sum_congr rfl
    intro j hj
    have hj' : O.orient (ins i b z) (i.succAbove j) = true :=
      (mem_outIdx_iff (facet O i b) z j).mp hj
    have a := O.rank_mono _ _ hj'
    have c := Nat.succ_lt_succ (topoRank_lt_of_orient O hj')
    rw [← move] at a c ⊢
    exact ih _ (le_trans hz c.le) (by omega)

theorem reduce {n : ℕ} (O : AUSO (n+1)) (v : Cube (n+1)) (hv : (outIdx O v).card = 1) :
    ∃ (P : AUSO n) (x : Cube n), expSteps O v = 1 + expSteps P x := by
  obtain ⟨j,hj⟩ := card_eq_one.mp hv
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
      rw [hj,mem_singleton] at e
      exact (mem_erase.mp ha).1 e
    exact (not_lt_of_ge (hy.trans e)) step
  let x := v ∘ j.succAbove
  have hflip : ins j (!(v j)) x = flipAt v j := by
    rw [← cross]
    unfold x
    rw [write]
  refine ⟨facet O j (!(v j)), x, ?_⟩
  rw [expSteps_bellman _ (by omega : (outIdx O v).card ≠ 0), hj,
    sum_singleton, card_singleton, Nat.cast_one, div_one]
  rw [← tail O j (!(v j)) _ cut x (by rw [hflip]),hflip]

end
end FacetWalk

#print axioms FacetWalk.reduce
```

### Stack21.lean

```lean
import Forced21

/- Every expectation in dimension n is attained, plus one, by a
degree-one vertex one dimension higher. The construction also embeds
the original walk without change for every starting vertex of its
upper facet. -/
namespace FacetWalk
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section
variable {n : ℕ}

/-- Flat orientation towards a prescribed corner a. -/
def flat (a : Cube n) : AUSO n where
  orient u j := !(u j == a j)
  consistent u j := by
    rw [flipAt_self]
    cases u j <;> cases a j <;> rfl
  rank u := (univ.filter (fun j => u j = a j)).card
  rank_lt u := by
    have h := (card_le_univ (univ.filter (fun j => u j = a j))).trans_eq (Fintype.card_fin n)
    exact h.trans_lt (Nat.lt_two_pow_self)
  rank_mono u i hi := by
    have ne : u i ≠ a i := by simpa using hi
    apply card_lt_card
    constructor
    · intro j hj
      obtain ⟨hu,e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hu,(flipAt_ne_coord _ (show j ≠ i by rintro rfl; exact ne e)).trans e⟩
    intro h
    have e : flipAt u i i = a i := by
      rw [flipAt_self]
      cases x : u i <;> cases y : a i <;> simp [x,y] at ne ⊢
    exact ne (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,e⟩))).2
  face_unique_sink p := by
    refine ⟨fun j => (p j).getD (a j),⟨?_,?_⟩,?_⟩
    · intro j b h
      simp [h]
    · intro j h
      simp [h]
    intro y hy
    funext j
    cases e : p j with
    | some b => simpa only [Option.getD_some] using hy.1 j b e
    | none => simpa using hy.2 j e

def lower (x : Cube (n+1)) : Cube n := fun j => x j.succ
def put (b : Bool) (x : Cube n) : Cube (n+1) := Fin.cons b x

@[simp] theorem head (b : Bool) (x : Cube n) : put b x 0 = b := by simp [put]
@[simp] theorem tail_put (b : Bool) (x : Cube n) : lower (put b x) = x := by
  funext j
  simp [lower,put]
@[simp] theorem put_tail (x : Cube (n+1)) : put (x 0) (lower x) = x := by
  funext j
  cases j using Fin.cases <;> simp [put,lower]

theorem vertical (x : Cube (n+1)) : flipAt x 0 = put (!(x 0)) (lower x) := by
  funext j
  cases j using Fin.cases
  · rw [flipAt_self,head]
  · simp [flipAt,put,lower]

theorem horizontal (x : Cube (n+1)) (j : Fin n) :
    flipAt x j.succ = put (x 0) (flipAt (lower x) j) := by
  funext k
  cases k using Fin.cases with
  | zero => rw [flipAt_ne_coord _ (Fin.succ_ne_zero j).symm,head]
  | succ i =>
    have h (a : Bool) (u : Cube n) : put a u i.succ = u i := by simp [put]
    rw [h]
    by_cases e : i = j
    · subst j
      rw [flipAt_self,flipAt_self]
      rfl
    rw [flipAt_ne_coord _ (show i.succ ≠ j.succ from fun c => e (Fin.succ_inj.mp c)),
        flipAt_ne_coord _ e]
    rfl

def lamina (P Q : AUSO n) (b : Bool) := if b then Q else P
def stair (P Q : AUSO n) (x : Cube (n+1)) : Fin (n+1) → Bool :=
  Fin.cons (!(x 0)) ((lamina P Q (x 0)).orient (lower x))
@[simp] theorem stair_head (P Q : AUSO n) (x : Cube (n+1)) :
    stair P Q x 0 = !(x 0) := by simp [stair]
@[simp] theorem stair_tail (P Q : AUSO n) (x : Cube (n+1)) (j : Fin n) :
    stair P Q x j.succ = (lamina P Q (x 0)).orient (lower x) j := by simp [stair]

def stack (P Q : AUSO n) : AUSO (n+1) where
  orient := stair P Q
  consistent x j := by
    cases j using Fin.cases with
    | zero => rw [stair_head,stair_head,flipAt_self]
    | succ j => rw [stair_tail,horizontal,head,tail_put,stair_tail,AUSO.consistent]
  rank x := (if x 0 then 2^n else 0) + (lamina P Q (x 0)).rank (lower x)
  rank_lt x := by
    have h := (lamina P Q (x 0)).rank_lt (lower x)
    rw [pow_succ]
    split <;> omega
  rank_mono x j hj := by
    cases j using Fin.cases with
    | zero =>
      have he : x 0 = false := by simpa using hj
      rw [vertical,he,head,tail_put]
      simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
      have := (lamina P Q false).rank_lt (lower x)
      omega
    | succ j =>
      rw [stair_tail] at hj
      rw [horizontal,head,tail_put]
      exact Nat.add_lt_add_left ((lamina P Q (x 0)).rank_mono _ _ hj) _
  face_unique_sink p := by
    let b := (p 0).getD true
    let q : Fin n → Option Bool := fun j => p j.succ
    obtain ⟨y,hy,uniq⟩ := (lamina P Q b).face_unique_sink q
    refine ⟨put b y,⟨?_,?_⟩,?_⟩
    · intro i t h
      cases i using Fin.cases with
      | zero => simp [b,h]
      | succ j => simpa [put] using hy.1 j t h
    · intro i h
      cases i using Fin.cases with
      | zero => simp [b,h]
      | succ j => rw [stair_tail,head,tail_put]; exact hy.2 _ h
    intro z hz
    have e : z 0 = b := by
      unfold b
      cases h : p 0 with
      | none => simpa using hz.2 _ h
      | some t => exact hz.1 _ t h
    have f : lower z = y := by
      apply uniq
      refine ⟨fun j t h => hz.1 j.succ t h, ?_⟩
      intro j h
      have a := hz.2 j.succ h
      rw [stair_tail,e] at a
      exact a
    rw [← e,← f,put_tail]

theorem above (P Q : AUSO n) (x : Cube n) :
    outIdx (stack P Q) (put true x) = (outIdx Q x).image Fin.succ := by
  ext j
  cases j using Fin.cases with
  | zero =>
    rw [mem_outIdx_iff]
    change stair P Q (put true x) 0 = true ↔ _
    simp
  | succ i =>
    rw [mem_outIdx_iff,mem_image]
    change stair P Q (put true x) i.succ = true ↔ _
    simp [lamina,mem_outIdx_iff]

theorem preserve (P Q : AUSO n) (x : Cube n) :
    expSteps (stack P Q) (put true x) = expSteps Q x := by
  have run (m : ℕ) (u : Cube n) :
      expAux (stack P Q) m (put true u) = expAux Q m u := by
    induction m generalizing u with
    | zero => rfl
    | succ m ih =>
      simp only [expAux]
      rw [above,card_image_of_injective _ (Fin.succ_injective _),
        sum_image (Fin.succ_injective _).injOn]
      simp only [horizontal,head,tail_put,ih]
  unfold expSteps
  rw [run]
  exact expAux_eq_expSteps Q (by rw [pow_succ]; omega)

/-- Every initial value lifts to a degree-one initial value plus one.
All starts in the opposite facet continue to have their old values. -/
theorem realize (Q : AUSO n) (a : Cube n) :
    ∃ (O : AUSO (n+1)) (x : Cube (n+1)), (outIdx O x).card = 1 ∧
      expSteps O x = 1 + expSteps Q a := by
  let O := stack (flat a) Q
  have h : outIdx O (put false a) = {0} := by
    ext j
    rw [mem_outIdx_iff,mem_singleton]
    change stair (flat a) Q (put false a) j = true ↔ _
    cases j using Fin.cases <;> simp [lamina,flat]
  have hc := congrArg Finset.card h
  rw [card_singleton] at hc
  refine ⟨O,put false a,hc,?_⟩
  rw [expSteps_bellman O (by omega : (outIdx O (put false a)).card ≠ 0),h,
    card_singleton,sum_singleton,Nat.cast_one,div_one,vertical,head,tail_put]
  exact congrArg (1 + ·) (preserve (flat a) Q a)

/-- Exact equality of attainable value sets. -/
theorem spectrum (n : ℕ) (r : ℝ) :
    (∃ (O : AUSO (n+1)) (x : Cube (n+1)), (outIdx O x).card = 1 ∧ expSteps O x = r) ↔
      ∃ (Q : AUSO n) (a : Cube n), 1 + expSteps Q a = r := by
  constructor
  · rintro ⟨O,x,h,e⟩
    obtain ⟨Q,a,t⟩ := reduce O x h
    exact ⟨Q,a,t.symm.trans e⟩
  rintro ⟨Q,a,rfl⟩
  exact realize Q a

end
end FacetWalk

#print axioms FacetWalk.spectrum
#print axioms FacetWalk.preserve
```

### Bridge21.lean

```lean
import Stack21
import Facet21End

namespace FacetWalk
open Bio.RandomEdgeAUSO

/-- Transfer the four-dimensional theorem to every degree-one five-cube start. -/
theorem first_five (O : AUSO 5) (x : Cube 5) (h : (outIdx O x).card = 1) :
    expSteps O x ≤ 7381/1000 := by
  obtain ⟨Q,a,e⟩ := reduce (n := 4) O x h
  rw [e]
  linarith only [Facet21.four_sharp Q a]

end FacetWalk

#print axioms FacetWalk.first_five
```
