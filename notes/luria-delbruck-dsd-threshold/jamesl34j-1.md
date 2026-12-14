# High differences of the canonical thresholds

This supplementary note builds on PRs #4, #6 and #538 and desk note #9175. It gives a finite error bound for evaluating high differences and a uniform asymptotic formula when both the index and the step can change. The Lean result below is a theorem about any nonnegative normalized reciprocal-power mixture. The identification of the threshold with such a mixture relies on the analysis in PR #538, as does the later asymptotic argument.

## A finite enclosure with a Lean proof

Use coefficients indexed from zero, so that g(x) = sum c_n / x^(n+1) for x>=1. Assume nonnegative coefficients summing to one. Define D(k,n,x) to be the signed kth forward difference at step b>0 of x^(-n), with the sign chosen to give f(x)-f(x+b) at order one. Then

    (x+(k+1)b) D(k+1,n+1,x) = D(k+1,n,x) + (k+1)b D(k,n+1,x).

This recurrence uses only positive quantities or zero when computing the components. The base cases are D(0,n,x)=x^(-n) and D(k,0,x)=0 for positive k. For the signed difference of g, start with g(x) and subtract the first N weighted deficits c_n times [x^(-n-1)-D(k,n+1,x)]. The result U is an upper bound. Its excess is at most

    (1 - sum_{n<N} c_n) k / (x+b)^(N+1).

In particular at x=1 one can start with the exact value 1 and get a geometrically decreasing absolute error bound even when the coefficient tail alone decays slowly. At other x, an input interval for g(x) passes through by shifting both endpoints by the same finite correction and subtracting the error allowance from the lower endpoint.

The following file compiled on Lean 4.33.1, Mathlib 0df444a3, with both implicit-variable options disabled. The axiom audits are included. The theorem enclosure is conditional on the coefficient representation and normalization.

```lean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Signed differences of a reciprocal-power mixture.
The asymptotic analysis in the accompanying text is separate.
-/
namespace ThresholdDifferences
open Finset
noncomputable section

def diff (b : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | k+1, x => diff b f k x - diff b f k (x+b)

def D (b : ℝ) (k n : ℕ) (x : ℝ) := diff b (fun u => 1 / u^n) k x

theorem step (b : ℝ) (k n : ℕ) (x : ℝ) :
    D b (k+1) n x = D b k n x - D b k n (x+b) := by
  rfl

theorem zeroth (b : ℝ) (k : ℕ) (x : ℝ) : D b (k+1) 0 x = 0 := by
  induction k generalizing x with
  | zero => simp [D,diff]
  | succ k ih => rw [step, ih, ih, sub_self]

theorem recurrence (b : ℝ) (hb : 0 < b) (k n : ℕ) (x : ℝ) (hx : 0 < x) :
    (x + (↑k + 1)*b) * D b (k+1) (n+1) x =
      D b (k+1) n x + (↑k+1)*b*D b k (n+1) x := by
  induction k generalizing x with
  | zero =>
    have h (u : ℝ) (hu : 0 < u) : u * D b 0 (n+1) u = D b 0 n u := by
      simp only [D, diff, pow_succ]
      field_simp
    rw [step, step b 0 n, Nat.cast_zero]
    linarith only [h x hx, h (x+b) (add_pos hx hb)]
  | succ k ih =>
    rw [step b (k+1) (n+1), step b (k+1) n, Nat.cast_succ]
    have id : D b (k+1) (n+1) x = D b k (n+1) x - D b k (n+1) (x+b) := step _ _ _ _
    linear_combination ih x hx - ih (x+b) (add_pos hx hb) - (↑k+1)*b*id

theorem positive (b : ℝ) (hb : 0 < b) (k n : ℕ) (x : ℝ) (hx : 0 < x) :
    0 < D b k (n+1) x := by
  induction k generalizing n with
  | zero =>
    simp only [D,diff]
    positivity
  | succ k ih =>
    induction n with
    | zero =>
      have h := recurrence b hb k 0 x hx
      rw [zeroth, zero_add ((↑k+1)*b*D b k (0+1) x)] at h
      have hp : 0 < (↑k+1)*b*D b k (0+1) x :=
        mul_pos (by positivity) (ih 0)
      exact pos_of_mul_pos_right (h.symm ▸ hp : 0 < (x+(↑k+1)*b)*D b (k+1) (0+1) x)
        (by positivity)
    | succ n ind =>
      have h := recurrence b hb k (n+1) x hx
      have hp := add_pos ind (mul_pos (show (0:ℝ) < (↑k+1)*b by positivity) (ih (n+1)))
      exact pos_of_mul_pos_right (h.symm ▸ hp : 0 < (x+(↑k+1)*b)*D b (k+1) (n+1+1) x)
        (by positivity)

theorem upper (b : ℝ) (hb : 0 < b) (k n : ℕ) (x : ℝ) (hx : 0 < x) :
    D b k (n+1) x ≤ 1/x^(n+1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [step]
    exact (sub_le_self _ (positive b hb k n (x+b) (add_pos hx hb)).le).trans ih

theorem deficit (b : ℝ) (hb : 0 < b) (k n : ℕ) (x : ℝ) (hx : 0 < x) :
    1/x^(n+1) - D b k (n+1) x ≤ (k:ℝ)/(x+b)^(n+1) := by
  induction k with
  | zero => simp [D,diff]
  | succ k ih =>
    rw [step, Nat.cast_succ, add_div]
    linarith only [ih, upper b hb k n (x+b) (add_pos hx hb)]


variable {c : ℕ → ℝ} {g : ℝ → ℝ}

theorem mix (h : ∀ x : ℝ, 1 ≤ x →
    HasSum (fun n : ℕ => c n * (1/x^(n+1))) (g x))
    (b : ℝ) (hb : 0 < b) (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    HasSum (fun n => c n * D b k (n+1) x) (diff b g k x) := by
  induction k generalizing x with
  | zero => exact h x hx
  | succ k ih =>
    simp only [step, mul_sub, diff]
    exact (ih x hx).sub (ih (x+b) (by linarith))

def err (c : ℕ → ℝ) (b x : ℝ) (k n : ℕ) :=
  c n * (1/x^(n+1) - D b k (n+1) x)

theorem enclosure (hc : ∀ i, 0 ≤ c i) (hm : HasSum c 1)
    (h : ∀ x : ℝ, 1 ≤ x → HasSum (fun n : ℕ => c n * (1/x^(n+1))) (g x))
    (b : ℝ) (hb : 0 < b) (k N : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    let U := g x - ∑ n ∈ range N, err c b x k n
    0 ≤ U - diff b g k x ∧
    U - diff b g k x ≤ (1 - ∑ n ∈ range N, c n) * ((k:ℝ)/(x+b)^(N+1)) := by
  dsimp only
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : HasSum (err c b x k) (g x - diff b g k x) := by
    have hs' := (h x hx).sub (mix h b hb k x hx)
    unfold err
    simpa only [mul_sub] using hs'
  have ht := (hasSum_nat_add_iff' N).mpr hs
  have hc' := ((hasSum_nat_add_iff' N).mpr hm).mul_right ((k:ℝ)/(x+b)^(N+1))
  have low : ∀ i, 0 ≤ err c b x k (i+N) := fun i =>
    mul_nonneg (hc _) (sub_nonneg.mpr (upper b hb k (i+N) x hx0))
  have hi : ∀ i, err c b x k (i+N) ≤ c (i+N) * ((k:ℝ)/(x+b)^(N+1)) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (hc _)
    refine (deficit b hb k (i+N) x hx0).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ x+b) (by omega))
  rw [sub_right_comm (g x)]
  constructor
  · rw [← ht.tsum_eq]
    exact tsum_nonneg low
  · rw [← ht.tsum_eq, ← hc'.tsum_eq]
    exact ht.summable.tsum_le_tsum hi hc'.summable

end
end ThresholdDifferences

#print axioms ThresholdDifferences.step
#print axioms ThresholdDifferences.zeroth
#print axioms ThresholdDifferences.recurrence
#print axioms ThresholdDifferences.positive
#print axioms ThresholdDifferences.upper
#print axioms ThresholdDifferences.deficit
#print axioms ThresholdDifferences.mix
#print axioms ThresholdDifferences.enclosure

```

# A uniform formula for high differences at the mode threshold

This mathematical extension assumes the coefficient, contour and endpoint results in [PR 538, Appendices C and D](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/538). It does not independently certify the complex-analytic computations there. The aim is a single asymptotic estimate when the starting point and the step both vary with the order.

Let G be the real-index threshold, with G(1)=1. Use the positive density g from that note, normalized so G(m) is the Laplace transform of g at m-1. Write

    D = (-1)^k Delta_b^k G(m),    m>=1, b>0, k>=1,
    a=(m-1)/b,   P=product_{j=1}^k j/(j+a),
    mu=sum_{j=1}^k 1/(j+a),   V=sum_{j=1}^k 1/(j+a)^2,
    F(u)=integral_{0}^infty exp(-a t) g((u+t)/b) dt/b.

Then, uniformly for all these m and b, as k tends to infinity,

    D = P [ F(mu) + V F''(mu)/2 + O(F(mu)/(log k)^3) ].

The correction is O(F(mu)/(log k)^2). Thus even the leading term alone has uniformly vanishing relative error. No alternating sum is needed. For every fixed integer r>=1, replacing the bracket by the Taylor terms through order r with the central moments specified below gives relative error O_r((log k)^(-r-1)).

## 1. Exact representation

Let Y_j be independent exponentials of rates j, for j=1,...,k. The distribution function of their sum S_0 is (1-exp(-s))^k on s>=0. Indeed the maximum of k independent unit exponentials has this distribution, and successive spacings in increasing order are independent exponentials of rates k,k-1,...,1 by memorylessness.

Substituting the Laplace representation into the difference gives

    D = integral_{0}^infty exp(-a s) Pr(S_0<=s) g(s/b) ds/b
      = E[exp(-a S_0) F(S_0)] = P E[F(S)].

Here S is the sum of independent exponentials of rates a+j. The second step uses nonnegativity and the third is the exponential tilt of each factor. This includes a=0 directly. The mean and variance of S are mu and V. The cumulants of order l>=2 are (l-1)! sum_j (a+j)^(-l), which determine all central moments.

## 2. Density estimates

The cited result gives continuity, strict positivity and g(s) asymptotic to ln(2)/(s log^2 s). Consequently g is bounded above and below by positive constant multiples of

    p(s)=1/[(1+s) log^2(e+s)].

For each fixed l>=1 one also has |g^(l)(s)| <= C_l p(s)/(1+s)^l. To justify derivatives, use the two-cut coefficient identity in Appendix C, not differentiation of an unspecified asymptotic error. Multiply its nth coefficient by exp(-s) s^(n-1)/(n-1)! and sum. The inner circle produces an integral of exp(-(1-z)s) times G(z) dz/(2 pi i) with |z|=0.95, and the negative cut has exponent -(1+x)s with x>=0.95. Both remain exponentially small after fixed-order differentiation. On the positive cut put y=1-x. The density is O(1/log^2(1/y)) near zero by Appendix D. Differentiating multiplies by (-y)^l. For large s split at y=1/sqrt(s). The lower segment contributes O_l(s^(-1-l)/log^2 s) by integration against exp(-sy), and the rest is exponentially small in sqrt(s). Bounded contours and densities justify the operations and control compact s.

It follows by differentiation under the integral that |u^l F^(l)(u)| <= C_l F(u) for u>0, independently of b and a. Moreover for x>0,

    F(xu)/F(u) <= C max(1,x^(-3)).

Indeed compare p at (xu+t)/b and (u+t)/b. For x<=1 the first argument is at least x times the second. The ratio of the linear factors costs at most 1/x and that of the squared logarithms at most 1/x^2 by concavity of log(e+s). For x>=1 use monotonicity of p.

## 3. Uniform concentration

Set H=sum_{j=1}^k 1/j and R=S/mu. Then R has the law of sum_j p_j E_j for independent unit exponentials E_j, with p_j=1/((a+j) mu). These decreasing weights are majorized by 1/(j H) since the ratio of the two weight sequences increases in j and both sum to one. Thus max p_j<=1/H and sum p_j^2<=2/H^2 by convexity.

For |v|<=1/2, log E exp(v H (R-1)) is bounded above by 2 v^2 H^2 sum p_j^2 via the series for -log(1-y)-y. This gives E|R-1|^l=O_l(H^(-l)) and Pr(|R-1|>1/2)=O(exp(-H/4)). To handle the lower tail uniformly even for tiny b, use

    E exp(-u R) = product_j (1+u p_j)^(-1) <= (1+u/H)^(-H)

for u>=0, by concavity of log(1+u p) between p=0 and p=1/H. Integration against u^5/5! gives E R^(-6) <= H^6 / product_{j=1}^6 (H-j) for H>6. This is bounded for all sufficiently large k.

Taylor-expand F(mu R) about mu on |R-1|<=1/2. The derivative and comparison bounds give expected absolute remainder at most C_r F(mu) E|R-1|^(r+1). The excluded integral and each excluded Taylor term are exponentially small in H relative to F(mu), by Cauchy-Schwarz, the inverse moment estimate and the positive moment bounds. Taking expectations yields the claimed expansion. The linear term cancels because E R=1.

## 4. Moving towards the endpoint

For fixed b and a log k tending to a finite positive number lambda, mu is asymptotic to log k and P tends to exp(-lambda). Substituting t=mu v in F and using the density asymptotic with dominated convergence gives

    D ~ ln(2) E1(lambda)/(log log k)^2,
    E1(lambda) = integral_lambda^infty exp(-y) dy/y.

At exactly a=0, F(mu) is the survival probability of g beyond mu/b, asymptotic to ln(2)/log log k. Thus substituting a shrinking a in a fixed-positive-a equivalent without uniform error control can give a different answer. The general formula covers both regimes.

