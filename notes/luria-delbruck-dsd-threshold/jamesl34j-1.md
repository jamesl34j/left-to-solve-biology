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

## Arithmetic of adjacent ties

This separate Lean proof formalizes the argument of @dhirabhishek in [PR #392](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/392). It uses the original adjacent equality directly and requires no assumption on the series coefficients.

If the exponent g in (0,1) were rational, dividing the adjacent equality by the appropriate positive scale would give two positive radicals with rational sum and rational powers. Every automorphism of the algebraic closure of the rationals in the complex numbers preserves both moduli. Equality of the sum of their real parts to the sum of their moduli forces each radical to be fixed. The first is therefore rational. Bézout then gives a rational root of the ratio of consecutive integers, impossible by reduction to lowest terms.

For g at least one, the product form in psi_product gives strict decrease. Thus rational_no_tie excludes adjacent ties for every positive rational exponent.

## Pairwise distinct values at rational exponents

The extension in rational_distinct excludes a tie between any two distinct positive indices, even away from a maximum. This argument uses no assumptions on the threshold series.

For 0 < g < 1 and m < n, divide a hypothetical tie by m^(1-g). This gives 1+a=b+c with a=(n/m)(m/(n+1))^g, b=(m/(m+1))^g, c=(n/m)^(1-g)>1. When g is rational, all three positive numbers have rational powers of a common positive order.

For each automorphism s of the algebraic closure over the rationals set x=s(a)/a and define y,z similarly. The identity 1+a x^k=b y^k+c z^k holds for k=-1,0,1,2. The original identity and its image give k=0,1. Complex conjugation gives k=-1 because the multipliers have unit modulus. Applying s to the inverse automorphism's conjugated identity gives k=2. Eliminating terms yields (x-1)(1-y)(1-z)=0. The four identities together with positivity and c different from one force y=1, as checked by moments. Hence b is rational. The earlier coprimality argument excludes this for a reduced exponent strictly between zero and one.

```lean
import Mathlib
namespace ThresholdArithmetic

theorem radical_pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (hn : 0 < n) (u v t : ℚ)
    (h1 : a^n = u) (h2 : b^n = v) (h3 : a+b = t) :
    ∃ q : ℚ, (q:ℝ) = a := by
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hu : (a:ℂ)^n = (u:ℂ) := by exact_mod_cast h1
  have hv : (b:ℂ)^n = (v:ℂ) := by exact_mod_cast h2
  have ht : (a:ℂ)+(b:ℂ) = (t:ℂ) := by exact_mod_cast h3
  have aa : (a:ℂ) ∈ K := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow hn
    rw [hu]
    exact isAlgebraic_algebraMap u
  have bb : (b:ℂ) ∈ K := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow hn
    rw [hv]
    exact isAlgebraic_algebraMap v
  let A : K := ⟨a,aa⟩
  let B : K := ⟨b,bb⟩
  have hA : A^n = algebraMap ℚ K u := by
    apply Subtype.ext
    simpa [A] using hu
  have hB : B^n = algebraMap ℚ K v := by
    apply Subtype.ext
    simpa [B] using hv
  have hT : A+B = algebraMap ℚ K t := by
    apply Subtype.ext
    simpa [A,B] using ht
  have fixed : A ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed A).mpr
    intro σ
    let z : ℂ := (σ A).val
    let w : ℂ := (σ B).val
    have ez : z^n = (a:ℂ)^n := by
      have hp : (σ A)^n = A^n := by rw [← map_pow, hA, σ.commutes]
      exact congrArg Subtype.val hp
    have ew : w^n = (b:ℂ)^n := by
      have hp : (σ B)^n = B^n := by rw [← map_pow, hB, σ.commutes]
      exact congrArg Subtype.val hp
    have et : z+w = (a:ℂ)+(b:ℂ) := by
      have hp : σ A + σ B = A+B := by rw [← map_add, hT, σ.commutes]
      exact congrArg Subtype.val hp
    have nz : ‖z‖ = a := by
      apply (pow_left_inj₀ (norm_nonneg z) ha.le hn.ne').mp
      rw [← norm_pow, ez, norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    have nw : ‖w‖ = b := by
      apply (pow_left_inj₀ (norm_nonneg w) hb.le hn.ne').mp
      rw [← norm_pow, ew, norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    have er := congrArg Complex.re et
    simp only [Complex.add_re,Complex.ofReal_re] at er
    have rz : z.re = a := by linarith only [nz,nw,er,Complex.re_le_norm z,Complex.re_le_norm w]
    have iz : z.im = 0 := by
      have e := Complex.sq_norm z
      rw [Complex.normSq_apply,nz,rz] at e
      nlinarith
    apply Subtype.ext
    change z = (a:ℂ)
    exact Complex.ext rz iz
  obtain ⟨q,hq⟩ := fixed
  refine ⟨q,?_⟩
  have e : (q:ℂ) = (a:ℂ) := by simpa [A] using congrArg Subtype.val hq
  exact_mod_cast e

theorem coprime_radical (p q : ℕ) (hc : p.Coprime q) (r z : ℚ)
    (hr : r ≠ 0) (he : z ^ q = r ^ p) :
    ∃ y : ℚ, y^q = r := by
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one, Nat.cast_one] at h
  refine ⟨z^(Nat.gcdA p q) * r^(Nat.gcdB p q),?_⟩
  rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdA p q) (q:ℤ), zpow_mul, zpow_natCast, he]
  rw [← zpow_natCast, ← zpow_mul]
  have h2 : (r^(Nat.gcdB p q))^q = r^((q:ℤ)*Nat.gcdB p q) := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  rw [h2, ← zpow_add₀ hr, ← h, zpow_one]

theorem no_consecutive (m q a b : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (ha : a^q = m) (hb : b^q = m+1) : False := by
  have hab : a < b := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh q
    omega
  have hp : 0 < a := by
    by_contra! h
    have h0 : a=0 := by omega
    rw [h0,zero_pow (by omega)] at ha
    omega
  have hgap : ∀ k : ℕ, 2 ≤ k → a^k + 2 ≤ b^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => nlinarith
    | succ k hk ih =>
      rw [pow_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_right b ih,Nat.mul_le_mul_left (a^k) hab.le]
  have := hgap q hq
  omega

theorem consecutive (m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) (y : ℚ) :
    y^q ≠ (m:ℚ)/(m+1) := by
  intro he
  have hc : m.Coprime (m+1) := by simp
  have hn := Rat.num_div_eq_of_coprime (a := (m:ℤ)) (b := ((m+1:ℕ):ℤ))
    (by omega) (by simpa only [Int.natAbs_natCast] using hc)
  have hd := Rat.den_div_eq_of_coprime (a := (m:ℤ)) (b := ((m+1:ℕ):ℤ))
    (by omega) (by simpa only [Int.natAbs_natCast] using hc)
  push_cast at hn hd
  rw [← he, Rat.num_pow] at hn
  rw [← he, Rat.den_pow] at hd
  apply no_consecutive m q y.num.natAbs y.den hm hq
  · simpa using congrArg Int.natAbs hn
  · exact_mod_cast hd

theorem threshold_irrational (m : ℕ) (hm : 1 ≤ m) (g : ℝ) (hg : 0 < g) (h1 : g < 1)
    (he : ((m:ℝ)/(m+1))^(1-g) + (((m:ℝ)+1)/(m+2))^g = (2*(m:ℝ)+1)/(m+1)) :
    Irrational g := by
  rintro ⟨r,hr⟩
  let t : ℚ := 1-r
  have ht : (t:ℝ) = 1-g := by simp [t,hr]
  have ht0 : 0 < t := Rat.cast_pos.mp (show 0 < (t:ℝ) by linarith)
  let p := t.num.natAbs
  let q := t.den
  have hq := t.den_pos
  have hp : (p:ℤ) = t.num := by
    have hn := Rat.num_nonneg.mpr ht0.le
    unfold p
    omega
  have hmul : (1-g)*(q:ℝ) = p := by
    rw [← ht, Rat.cast_def]
    unfold q
    rw [div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hp.symm
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hlt : p < q := by exact_mod_cast (show (p:ℝ) < q by nlinarith)
  have hpos : 0 < p := by exact_mod_cast (show (0:ℝ) < p by nlinarith)
  have hq2 : 2 ≤ q := by omega
  let u : ℚ := (m:ℚ)/(m+1)
  let v : ℚ := ((m:ℚ)+1)/(m+2)
  have hu : 0 < (u:ℝ) := by unfold u; push_cast; positivity
  have hv : 0 < (v:ℝ) := by unfold v; push_cast; positivity
  have hA : ((u:ℝ)^(1-g))^q = ((u^p:ℚ):ℝ) := by
    rw [← Real.rpow_mul_natCast hu.le, hmul, Real.rpow_natCast, Rat.cast_pow]
  have hB : ((v:ℝ)^g)^q = ((v^(q-p):ℚ):ℝ) := by
    have h' : g*(q:ℝ) = ((q-p:ℕ):ℝ) := by rw [Nat.cast_sub hlt.le]; linarith
    rw [← Real.rpow_mul_natCast hv.le, h', Real.rpow_natCast, Rat.cast_pow]
  have hT : (u:ℝ)^(1-g)+(v:ℝ)^g = (((2*(m:ℚ)+1)/(m+1):ℚ):ℝ) := by
    unfold u v
    push_cast
    exact he
  obtain ⟨z,hz⟩ := radical_pair _ _ (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)
    q (by omega) _ _ _ hA hB hT
  have hpow : z^q = u^p := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_pow, hz, hA]
  obtain ⟨y,hy⟩ := coprime_radical p q t.reduced u z (by unfold u; positivity) hpow
  exact consecutive m q hm hq2 y hy

noncomputable def psi (g x : ℝ) := x * (x^(-g) - (x+1)^(-g))

theorem tie_irrational (m : ℕ) (hm : 1 ≤ m) (g : ℝ) (hg : 0 < g) (h1 : g < 1)
    (he : psi g m = psi g (m+1)) : Irrational g := by
  have hp : (0:ℝ) < m := by positivity
  have ht : 0 < (m:ℝ)+1 := by positivity
  have hu : 0 < (m:ℝ)+2 := by positivity
  have ha := Real.rpow_pos_of_pos hp g
  have hb := Real.rpow_pos_of_pos ht g
  have hc := Real.rpow_pos_of_pos hu g
  unfold psi at he
  rw [show (m:ℝ)+1+1 = m+2 by ring, Real.rpow_neg hp.le, Real.rpow_neg ht.le,
    Real.rpow_neg hu.le] at he
  apply threshold_irrational m hm g hg h1
  rw [Real.rpow_one_sub' (div_pos hp ht).le (by linarith), Real.div_rpow hp.le ht.le,
      Real.div_rpow ht.le hu.le]
  field_simp at he ⊢
  linarith only [he]

theorem psi_product (g x : ℝ) (hx : 0 < x) :
    psi g x = x^(1-g) * (1-(x/(x+1))^g) := by
  have ht : 0 < x+1 := by positivity
  have ha := Real.rpow_pos_of_pos hx g
  have hb := Real.rpow_pos_of_pos ht g
  unfold psi
  rw [Real.rpow_sub hx, Real.rpow_one, Real.div_rpow hx.le ht.le, Real.rpow_neg hx.le,
      Real.rpow_neg ht.le]
  field_simp

theorem decreasing (g x y : ℝ) (hg : 1 ≤ g) (hx : 0 < x) (h : x < y) :
    psi g y < psi g x := by
  have hy := hx.trans h
  have ht : x/(x+1) < y/(y+1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hp : x/(x+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hg' : 0 < g := by linarith
  have hr := Real.rpow_lt_rpow (by positivity) ht hg'
  have hs := Real.rpow_lt_rpow (by positivity) hp hg'
  rw [Real.one_rpow] at hs
  rw [psi_product g y hy, psi_product g x hx]
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hr 1) (Real.rpow_pos_of_pos hy _))
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx h.le (by linarith))
      (sub_nonneg.mpr hs.le))

theorem rational_no_tie (m : ℕ) (hm : 1 ≤ m) (r : ℚ) (hr : 0 < r) :
    psi r m ≠ psi r (m+1) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  rcases lt_or_ge (r:ℝ) 1 with h|h
  · intro e
    exact tie_irrational m hm _ hp h e ⟨r,rfl⟩
  · exact (decreasing _ _ _ h (by positivity : (0:ℝ) < m) (lt_add_one _)).ne'


open scoped ComplexConjugate
private theorem moments {K : Type} [Field K] (a b c x y z : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : 1+a ≠ 0) (hc1 : c ≠ 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : 1+a=b+c) (h1 : 1+a*x=b*y+c*z)
    (h2 : 1+a*x^2=b*y^2+c*z^2) (hm : 1+a/x=b/y+c/z) : y = 1 := by
  have t : (1-y)*(1-z) + a*(x-y)*(x-z) = 0 := by
    linear_combination h2 - (y+z)*h1 + y*z*h
  have u : x*((1-y)*(1-z)) + a*(x-y)*(x-z) = 0 := by
    field_simp at hm
    linear_combination x*h1 - x*(y+z)*h + hm
  by_cases he : x = 1
  · rw [he] at h1 t
    have hv : (1+a)*(1-y)*(1-z) = 0 := by linear_combination t
    rcases mul_eq_zero.mp hv with hy'|hz'
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left hn)).symm
    · have eq := sub_eq_zero.mp hz'
      rw [← eq] at h1
      have hy' : b*(y-1) = 0 := by linear_combination h - h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left hb)
  have v : (x-1)*((1-y)*(1-z)) = 0 := by linear_combination u - t
  rcases mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr he)) with r|r
  · exact (sub_eq_zero.mp r).symm
  rw [← sub_eq_zero.mp r] at t h1
  have w : a*(x-y)*(x-1) = 0 := by linear_combination t
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp w).resolve_right
    (sub_ne_zero.mpr he))).resolve_left ha)
  rw [← eq] at h1
  have hv : (c-1)*(x-1) = 0 := by linear_combination h1 - x*h
  exact (hc1 (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr he)))).elim

private noncomputable abbrev K := algebraicClosure ℚ ℂ

private theorem reflect (A : K) (a : ℝ) (h : A.val = (a:ℂ)) (ha : a ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (u : ℚ) (hp : A^n = algebraMap ℚ K u)
    (σ : K ≃ₐ[ℚ] K) : (A^2 / σ A : K).val = conj (σ A).val := by
  have he : (σ A)^n = A^n := by rw [← map_pow, hp, σ.commutes]
  have hw : (σ A).val^n = (a:ℂ)^n := by rw [← h]; exact congrArg Subtype.val he
  have nw : ‖(σ A).val‖ = ‖(a:ℂ)‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp
    rw [← norm_pow, hw, norm_pow]
  have nz : (σ A).val ≠ 0 := by
    rw [← norm_ne_zero_iff, nw, norm_ne_zero_iff]
    exact_mod_cast ha
  change A.val^2 / (σ A).val = _
  rw [h, div_eq_iff nz, mul_comm, Complex.mul_conj, ← Complex.sq_norm, nw,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]

private theorem liftRad (a : ℝ) (n : ℕ) (hn : n ≠ 0) (u : ℚ)
    (hp : a^n = u) : ∃ A : K, A.val = (a:ℂ) ∧ A^n = algebraMap ℚ K u := by
  have hc : (a:ℂ)^n = (u:ℂ) := by exact_mod_cast hp
  have ha : (a:ℂ) ∈ K := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
    rw [hc]
    exact isAlgebraic_algebraMap u
  refine ⟨⟨a,ha⟩,rfl,?_⟩
  apply Subtype.ext
  simpa using hc


theorem radical_four (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : c ≠ 1)
    (n : ℕ) (hn : n ≠ 0) (u v w : ℚ)
    (h1 : a^n = u) (h2 : b^n = v) (h3 : c^n = w) (h : 1+a=b+c) :
    ∃ q : ℚ, (q:ℝ) = b := by
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := inferInstance }
  obtain ⟨A,hA,pa⟩ := liftRad a n hn u h1
  obtain ⟨B,hB,pb⟩ := liftRad b n hn v h2
  obtain ⟨C,hC,pc⟩ := liftRad c n hn w h3
  have na : A ≠ 0 := fun e => ha.ne' (by rw [e] at hA; simpa using hA.symm)
  have nb : B ≠ 0 := fun e => hb.ne' (by rw [e] at hB; simpa using hB.symm)
  have nc : C ≠ 0 := fun e => hc.ne' (by rw [e] at hC; simpa using hC.symm)
  have nc1 : C ≠ 1 := fun e => hc1 (by rw [e] at hC; simpa using hC.symm)
  have nt : 1+A ≠ 0 := by
    intro e
    have he : (1:ℂ)+A.val=0 := congrArg Subtype.val e
    rw [hA] at he
    have : 1+a=0 := by exact_mod_cast he
    linarith
  have eq : 1+A=B+C := by
    apply Subtype.ext
    change (1:ℂ)+A.val=B.val+C.val
    rw [hA,hB,hC]
    exact_mod_cast h
  have inv (σ : K ≃ₐ[ℚ] K) : 1+A^2/σ A=B^2/σ B+C^2/σ C := by
    apply Subtype.ext
    change (1:ℂ)+(A^2/σ A : K).val=(B^2/σ B : K).val+(C^2/σ C : K).val
    rw [reflect A a hA ha.ne' n hn u pa, reflect B b hB hb.ne' n hn v pb,
      reflect C c hC hc.ne' n hn w pc, ← map_one (starRingEnd ℂ), ← map_add, ← map_add]
    apply congrArg
    have e := congrArg σ eq
    rw [map_add,map_add,map_one] at e
    exact congrArg Subtype.val e
  have fixed : B ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed B).mpr
    intro σ
    have e := congrArg σ eq
    rw [map_add,map_add,map_one] at e
    have e2 := congrArg σ (inv σ.symm)
    simp only [map_add,map_one,map_div₀,map_pow,AlgEquiv.apply_symm_apply] at e2
    have hrat : σ B / B = 1 := by
      apply moments A B C (σ A/A) (σ B/B) (σ C/C) na nb nt nc1
        (div_ne_zero (by simp [na]) na)
        (div_ne_zero (by simp [nb]) nb) (div_ne_zero (by simp [nc]) nc) eq
      · rw [mul_div_cancel₀ _ na, mul_div_cancel₀ _ nb, mul_div_cancel₀ _ nc]
        exact e
      · have aux (j : K) (hj : j ≠ 0) : j * (σ j/j)^2 = (σ j)^2 / j := by field_simp
        rw [aux A na,aux B nb,aux C nc]
        exact e2
      · simpa [div_div_eq_mul_div, sq] using inv σ
    exact (div_eq_one_iff_eq nb).mp hrat
  obtain ⟨q,hq⟩ := fixed
  refine ⟨q,?_⟩
  have e : (q:ℂ) = (b:ℂ) := by simpa using (congrArg Subtype.val hq).trans hB
  exact_mod_cast e


theorem rational_distinct (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) (r : ℚ) (hr : 0 < r) :
    psi r m ≠ psi r n := by
  have hm' : (0:ℝ) < m := by positivity
  have hmn' : (m:ℝ) < n := by exact_mod_cast hmn
  have hn' := hm'.trans hmn'
  have hg : 0 < (r:ℝ) := by exact_mod_cast hr
  rcases lt_or_ge (r:ℝ) 1 with h|h
  swap
  · exact (decreasing _ _ _ h hm' hmn').ne'
  intro e
  let p := r.num.natAbs
  let q := r.den
  have hq := r.den_pos
  have hp : (p:ℤ) = r.num := by
    have := Rat.num_nonneg.mpr hr.le
    unfold p
    omega
  have hmul : (r:ℝ)*(q:ℝ) = p := by
    rw [Rat.cast_def]
    unfold q
    rw [div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hp.symm
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hlt : p < q := by exact_mod_cast (show (p:ℝ) < q by nlinarith)
  have hpos : 0 < p := by exact_mod_cast (show (0:ℝ) < p by nlinarith)
  have hq2 : 2 ≤ q := by omega
  let u := (m:ℚ)/(m+1)
  let v := (m:ℚ)/(n+1)
  let t := (n:ℚ)/m
  have hu : 0 < (u:ℝ) := by unfold u; push_cast; positivity
  have hv : 0 < (v:ℝ) := by unfold v; push_cast; positivity
  have ht : 1 < (t:ℝ) := by unfold t; push_cast; exact (one_lt_div hm').mpr hmn'
  have ht0 := zero_lt_one.trans ht
  have ha : ((t:ℝ)*(v:ℝ)^(r:ℝ))^q = ((t^q*v^p:ℚ):ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hv.le, hmul, Real.rpow_natCast]
    push_cast
    rfl
  have hb : ((u:ℝ)^(r:ℝ))^q = ((u^p:ℚ):ℝ) := by
    rw [← Real.rpow_mul_natCast hu.le, hmul, Real.rpow_natCast,Rat.cast_pow]
  have hc : ((t:ℝ)^(1-(r:ℝ)))^q = ((t^(q-p):ℚ):ℝ) := by
    have h' : (1-(r:ℝ))*(q:ℝ) = ((q-p:ℕ):ℝ) := by rw [Nat.cast_sub hlt.le]; linarith
    rw [← Real.rpow_mul_natCast ht0.le,h',Real.rpow_natCast,Rat.cast_pow]
  have he : 1+(t:ℝ)*(v:ℝ)^(r:ℝ) = (u:ℝ)^(r:ℝ) + (t:ℝ)^(1-(r:ℝ)) := by
    unfold u v t
    push_cast
    unfold psi at e
    have hA := Real.rpow_pos_of_pos hm' (r:ℝ)
    have hB := Real.rpow_pos_of_pos hn' (r:ℝ)
    have hC := Real.rpow_pos_of_pos (show (0:ℝ) < m+1 by positivity) (r:ℝ)
    have hD := Real.rpow_pos_of_pos (show (0:ℝ) < n+1 by positivity) (r:ℝ)
    rw [Real.rpow_neg hm'.le,Real.rpow_neg hn'.le,Real.rpow_neg (by positivity : (0:ℝ) ≤ m+1),
      Real.rpow_neg (by positivity : (0:ℝ) ≤ n+1)] at e
    rw [Real.rpow_one_sub' (div_pos hn' hm').le (by linarith),
        Real.div_rpow hn'.le hm'.le,Real.div_rpow hm'.le (by positivity),Real.div_rpow hm'.le (by positivity)]
    field_simp at e ⊢
    linarith only [e]
  obtain ⟨z,hz⟩ := radical_four _ _ _ (mul_pos ht0 (Real.rpow_pos_of_pos hv _))
    (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos ht0 _)
    (Real.one_lt_rpow ht (sub_pos.mpr h)).ne' q (by omega) _ _ _ ha hb hc he
  have hpow : z^q = u^p := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_pow, hz, hb]
  obtain ⟨y,hy⟩ := coprime_radical p q r.reduced u z (by unfold u; positivity) hpow
  exact consecutive m q hm hq2 y hy

end ThresholdArithmetic
#print axioms ThresholdArithmetic.radical_four
#print axioms ThresholdArithmetic.rational_distinct

```

## Ordering every pair of crossing exponents

Write C(a,b) for the unique positive crossing exponent for real indices 0 < a < b. For 0 < a < b < c the strict order is

    C(b,c) < C(a,c) < C(a,b).

Consequently moving both endpoints right decreases the crossing even for overlapping intervals. This gives strict antitonicity of the entire integer threshold sequence, including desk subgoal 2. The Lean proof works directly from the single-crossing result in PR #794 by @mattbromage, which formalizes the argument from desk #9481 reviewed in #9507. It uses no series hypothesis.

The index derivative multiplied by (x+1)^(g+1) equals (1-g) x (((x+1)/x)^(g+1)-1) - 1. Strict convexity of the power g+1 makes this strictly decreasing in x for 0 < g < 1. Rolle's theorem between two tied indices locates a peak. The derivative sign gives strict ascent and descent on the respective sides. Every interior index therefore beats both endpoints at their crossing, while every exterior index loses. Apply the crossing sign rule twice to obtain the displayed inequalities.

To reproduce, save the Lean block from #794 at 22d90b64a5d28d283ed764949a98314e89518e16 as CrossBase.lean and compile it with lean -o CrossBase.olean CrossBase.lean. Include its directory on LEAN_PATH and compile this block as CrossingOrder.lean with the pinned toolchain. The dependency and this block passed locally with Lean 4.33.1.

```lean
import CrossBase

/-!
Ordering of all pairwise crossing exponents.
Uses the definitions and single crossing theorem from @mattbromage, PR #794.
-/
noncomputable section
namespace CrossingOrder
open Real Set LuriaCrossExt

/-- A positive multiple of the derivative with respect to the index x. -/
def turn (g x : ℝ) := (1-g) * (x * (((x+1)/x)^(g+1)-1)) - 1

theorem turn_strict {g : ℝ} (hg : 0 < g) (h1 : g < 1) :
    StrictAntiOn (turn g) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hp : 0 < x/y := div_pos hx hy
  have hq : 0 < 1-x/y := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have hs := (strictConvexOn_rpow (show 1 < g+1 by linarith)).2
    (mem_Ici.mpr (show 0 ≤ (x+1)/x by positivity)) (mem_Ici.mpr zero_le_one)
    (ne_of_gt ((one_lt_div hx).mpr (lt_add_one x))) hp hq (by ring)
  simp only [smul_eq_mul, mul_one, one_rpow] at hs
  rw [show x/y*((x+1)/x)+(1-x/y)=(y+1)/y by field_simp; ring] at hs
  unfold turn
  apply sub_lt_sub_right
  apply mul_lt_mul_of_pos_left _ (by linarith)
  field_simp at hs
  linarith only [hs]

theorem index_deriv (g : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (psi g) (turn g x / (x+1)^(g+1)) x := by
  have ht : 0 < x+1 := by positivity
  have f := hasDerivAt_id' x
  have hh := f.mul ((f.rpow_const (p := -g) (Or.inl hx.ne')).sub
      ((f.add_const 1).rpow_const (p := -g) (Or.inl ht.ne')))
  apply HasDerivAt.congr_deriv hh
  simp only [Pi.sub_apply]
  unfold turn
  rw [div_rpow ht.le hx.le, rpow_add_one ht.ne', rpow_add_one hx.ne',
      rpow_sub_one hx.ne', rpow_sub_one ht.ne', rpow_neg ht.le, rpow_neg hx.le]
  have ha := rpow_pos_of_pos hx g
  have hb := rpow_pos_of_pos ht g
  field_simp
  ring

theorem continuous_index (g : ℝ) {x y : ℝ} (hx : 0 < x) :
    ContinuousOn (psi g) (Icc x y) :=
  fun _ ht => (index_deriv g (hx.trans_le ht.1)).continuousAt.continuousWithinAt

theorem peak_between {g a b : ℝ} (hg : 0 < g) (h1 : g < 1)
    (ha : 0 < a) (hab : a < b) (he : psi g a = psi g b) :
    ∃ p ∈ Ioo a b, turn g p = 0 ∧
      StrictMonoOn (psi g) (Ioc 0 p) ∧ StrictAntiOn (psi g) (Ici p) := by
  obtain ⟨p,hp,hz⟩ := exists_deriv_eq_zero hab (continuous_index g ha) he
  have hpos := ha.trans hp.1
  rw [(index_deriv g hpos).deriv] at hz
  have ht := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  refine ⟨p,hp,ht,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
    · exact fun _ hx => (index_deriv g hx.1).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Ioc] at hx
    rw [(index_deriv g hx.1).deriv]
    exact div_pos (ht ▸ turn_strict hg h1 hx.1 hpos hx.2 : 0 < turn g x)
      (rpow_pos_of_pos (by linarith [hx.1]) _)
  · apply strictAntiOn_of_deriv_neg (convex_Ici ..)
    · exact fun _ hx => (index_deriv g (hpos.trans_le hx)).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Ici] at hx
    have hx' := hpos.trans hx
    rw [(index_deriv g hx').deriv]
    have hs : turn g x < turn g p := turn_strict hg h1 hpos hx' hx
    exact div_neg_of_neg_of_pos (hs.trans_eq ht) (by positivity)

theorem shape {g a b : ℝ} (hg : g ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) (hab : a < b) (he : psi g a = psi g b) :
    (∀ x ∈ Ioo a b, psi g a < psi g x) ∧
    (∀ x ∈ Ioi b, psi g x < psi g b) ∧
    (∀ x ∈ Ioo 0 a, psi g x < psi g a) := by
  obtain ⟨p,hp,_,hl,hr⟩ := peak_between hg.1 hg.2 ha hab he
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases le_total x p with h|h
    · exact hl ⟨ha,hp.1.le⟩ ⟨ha.trans hx.1,h⟩ hx.1
    · rw [he]
      exact hr h hp.2.le hx.2
  · intro x hx
    exact hr hp.2.le (hp.2.trans hx).le hx
  · intro x hx
    exact hl ⟨hx.1,(hx.2.trans hp.1).le⟩ ⟨ha,hp.1.le⟩ hx.2

/-- The crossing for any two distinct positive real indices in increasing order. -/
def cross (a b : ℝ) (ha : 0 < a) (hab : a < b) :=
  Classical.choose (single_crossing ha hab)

theorem spec {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    cross a b ha hab ∈ Ioo (0:ℝ) 1 ∧
    psi (cross a b ha hab) a = psi (cross a b ha hab) b :=
  ⟨(Classical.choose_spec (single_crossing ha hab)).1,
    (Classical.choose_spec (single_crossing ha hab)).2.1⟩

theorem win {a b g : ℝ} (ha : 0 < a) (hab : a < b) (hg : 0 < g) :
    psi g b < psi g a ↔ cross a b ha hab < g :=
  smaller_index_wins ha hab hg (spec ha hab).1 (spec ha hab).2

theorem interlace {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    cross b c (ha.trans hab) hbc < cross a c ha (hab.trans hbc) ∧
    cross a c ha (hab.trans hbc) < cross a b ha hab := by
  constructor
  · obtain ⟨hg,he⟩ := spec ha (hab.trans hbc)
    apply (win (ha.trans hab) hbc hg.1).mp
    rw [← he]
    exact (shape hg ha (hab.trans hbc) he).1 b ⟨hab,hbc⟩
  · obtain ⟨hg,he⟩ := spec ha hab
    apply (win ha (hab.trans hbc) hg.1).mp
    rw [he]
    exact (shape hg ha hab he).2.1 c hbc

/-- Simultaneously shifting both indices right decreases the crossing, even
    for overlapping intervals. -/
theorem shift {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hcd : c < d)
    (hac : a < c) (hbd : b < d) :
    cross c d (ha.trans hac) hcd < cross a b ha hab :=
  (interlace ha hac hcd).1.trans (interlace ha hab hbd).2

theorem gamma_eq (i : ℕ) :
    gamma i = cross ((i:ℝ)+1) ((i:ℝ)+2) (by positivity) (by linarith) := by
  have hs := spec (show (0:ℝ) < i+1 by positivity) (show (i:ℝ)+1 < i+2 by linarith)
  exact ((Classical.choose_spec (gamma_i_unique i)).2 _ ⟨hs.1.1,hs.2⟩).symm

theorem gamma_strict : StrictAnti gamma := by
  intro i j hij
  have h : (i:ℝ) < j := by exact_mod_cast hij
  rw [gamma_eq,gamma_eq]
  exact shift _ _ _ (by linarith) (by linarith)
end CrossingOrder
#print axioms CrossingOrder.interlace
#print axioms CrossingOrder.shift
#print axioms CrossingOrder.gamma_strict
```

## Modes on unevenly spaced grids

Let x(0), x(1), ... be any strictly increasing sequence of positive real numbers tending to infinity. Write c(i) = C(x(i), x(i+1)). These cutoffs strictly decrease to zero. Given any g > 0, let j be the least index with c(j) ≤ g. The values of psi increase strictly through j and decrease strictly from j+1 onwards. The set of maximizing indices is exactly

* {j} if c(j) < g,
* {j, j+1} if c(j) = g.

The first maximizing index is nonincreasing as a function of g. This covers sparse subsequences and nonuniform real grids. For x(i) = i+1, the cutoffs are gamma i by CrossingOrder.gamma_eq. Between gamma(i+1) and gamma(i), the first maximizing index is i+1 on this zero-based grid, hence the maximizing argument is i+2.

For the proof, compare any sufficiently late pair of grid points with a fixed integer pair using CrossingOrder.shift. This dominates the late cutoffs by an arbitrarily small integer cutoff. The crossing sign rules on either side of the first qualifying index give the two strict chains. Equality at that index accounts for the entire tie case.

Compile the preceding file with lean -o CrossingOrder.olean CrossingOrder.lean and save this block as GridMode.lean in the same environment.

```lean
import CrossingOrder

/-! Modes on strictly increasing, unbounded sequences of positive real indices. -/
noncomputable section
open LuriaCrossExt CrossingOrder Set Filter Topology

namespace CrossingOrder

theorem lose {a b g : ℝ} (ha : 0 < a) (hab : a < b) (hg : 0 < g)
    (h : g < cross a b ha hab) : psi g a < psi g b := by
  obtain ⟨hc,he⟩ := spec ha hab
  have hh := Hval_strictMonoOn ha hab (mem_Ioi.mpr hg) (mem_Ioi.mpr hc.1) h
  rw [← log_ratio ha hab hg, ← log_ratio ha hab hc.1, he,
    div_self (psi_pos hc.1 (ha.trans hab)).ne', Real.log_one] at hh
  exact (div_lt_one (psi_pos hg (ha.trans hab))).mp
    ((Real.log_neg_iff (div_pos (psi_pos hg ha) (psi_pos hg (ha.trans hab)))).mp hh)

structure Grid where
  x : ℕ → ℝ
  pos : ∀ i, 0 < x i
  inc : StrictMono x
  away : Tendsto x atTop atTop

namespace Grid
variable (s : Grid)

def cut (i : ℕ) := cross (s.x i) (s.x (i+1)) (s.pos i) (s.inc (Nat.lt_succ_self i))

theorem cut_pos (i : ℕ) : 0 < s.cut i :=
  (spec (s.pos i) (s.inc (Nat.lt_succ_self i))).1.1

theorem cut_tie (i : ℕ) : psi (s.cut i) (s.x i) = psi (s.cut i) (s.x (i+1)) :=
  (spec (s.pos i) (s.inc (Nat.lt_succ_self i))).2

theorem cut_strict : StrictAnti s.cut := by
  intro i j hij
  exact shift (s.pos i) (s.inc (Nat.lt_succ_self i)) (s.inc (Nat.lt_succ_self j))
    (s.inc hij) (s.inc (Nat.succ_lt_succ hij))

theorem cut_limit : Tendsto s.cut atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans (s.cut_pos i), ?_⟩
  intro b hb
  obtain ⟨k,hk⟩ := (gamma_i_tendsto_zero.eventually (gt_mem_nhds hb)).exists
  change gamma k < b at hk
  rw [gamma_eq] at hk
  filter_upwards [s.away.eventually (eventually_gt_atTop ((k:ℝ)+2))] with i hi
  exact lt_trans (shift _ _ (s.inc (Nat.lt_succ_self i)) (by linarith)
    (hi.trans (s.inc (Nat.lt_succ_self i)))) hk

theorem exists_cut {g : ℝ} (hg : 0 < g) : ∃ i, s.cut i ≤ g := by
  obtain ⟨i,hi⟩ := (s.cut_limit.eventually (gt_mem_nhds hg)).exists
  exact ⟨i,le_of_lt hi⟩

/-- Leftmost maximizing index. -/
def first (g : ℝ) (hg : 0 < g) := Nat.find (s.exists_cut hg)

theorem first_spec {g : ℝ} (hg : 0 < g) : s.cut (s.first g hg) ≤ g :=
  Nat.find_spec (s.exists_cut hg)

theorem first_le_iff {g : ℝ} (hg : 0 < g) (i : ℕ) :
    s.first g hg ≤ i ↔ s.cut i ≤ g :=
  ⟨fun h => (s.cut_strict.antitone h).trans (s.first_spec hg),
    fun h => Nat.find_min' (s.exists_cut hg) h⟩

theorem first_antitone {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hgh : g ≤ h) :
    s.first h hh ≤ s.first g hg :=
  (s.first_le_iff hh _).mpr ((s.first_spec hg).trans hgh)

theorem rise {g : ℝ} (hg : 0 < g) :
    StrictMonoOn (fun i => psi g (s.x i)) (Iic (s.first g hg)) := by
  intro i _ j hj hij
  change j ≤ s.first g hg at hj
  have step (k : ℕ) (h : k < s.first g hg) : psi g (s.x k) < psi g (s.x (k+1)) := by
    apply lose (s.pos k) (s.inc (Nat.lt_succ_self k)) hg
    exact lt_of_not_ge (mt (s.first_le_iff hg k).mpr (not_le.mpr h))
  change psi g (s.x i) < psi g (s.x j)
  induction j,hij using Nat.le_induction with
  | base => exact step i hj
  | succ k _ ih => exact (ih (by omega)).trans (step k hj)

theorem fall {g : ℝ} (hg : 0 < g) :
    StrictAntiOn (fun i => psi g (s.x i)) (Ioi (s.first g hg)) := by
  intro i hi j hj hij
  clear hj
  have step (k : ℕ) (h : s.first g hg < k) : psi g (s.x (k+1)) < psi g (s.x k) :=
    (win (s.pos k) (s.inc (Nat.lt_succ_self k)) hg).mpr
      ((s.cut_strict h).trans_le (s.first_spec hg))
  change s.first g hg < i at hi
  change psi g (s.x j) < psi g (s.x i)
  induction j,hij using Nat.le_induction with
  | base => exact step i hi
  | succ k _ ih => exact (step k (by omega)).trans ih

theorem top_step {g : ℝ} (hg : 0 < g) :
    let i := s.first g hg
    psi g (s.x (i+1)) ≤ psi g (s.x i) ∧
    (psi g (s.x (i+1)) = psi g (s.x i) ↔ g = s.cut i) := by
  dsimp only
  rcases (s.first_spec hg).eq_or_lt with he|he
  · have ht := s.cut_tie (s.first g hg)
    rw [he] at ht
    exact ⟨ht.ge,iff_of_true ht.symm he.symm⟩
  · have ht := (win (s.pos _) (s.inc (Nat.lt_succ_self _)) hg).mpr he
    exact ⟨ht.le,iff_of_false ht.ne he.ne'⟩

theorem maximizers {g : ℝ} (hg : 0 < g) (j : ℕ) :
    let i := s.first g hg
    (∀ k, psi g (s.x k) ≤ psi g (s.x j)) ↔
    j = i ∨ (j = i+1 ∧ g = s.cut i) := by
  let i := s.first g hg
  obtain ⟨ht,he⟩ := s.top_step hg
  have left (k : ℕ) (h : k < i) : psi g (s.x k) < psi g (s.x i) :=
    s.rise hg h.le (mem_Iic.mpr le_rfl) h
  have right (k : ℕ) (h : i+1 < k) : psi g (s.x k) < psi g (s.x i) :=
    (s.fall hg (Nat.lt_succ_self i) (by exact Nat.lt_trans (Nat.lt_succ_self i) h) h).trans_le ht
  have top (k : ℕ) : psi g (s.x k) ≤ psi g (s.x i) := by
    rcases lt_trichotomy k i with h|h|h
    · exact (left k h).le
    · exact h ▸ le_rfl
    · rcases Nat.eq_or_lt_of_le h with e|e
      · rw [← e]; exact ht
      · exact (right k e).le
  constructor
  · intro h
    have hh := h i
    rcases lt_trichotomy j i with e|e|e
    · exact ((left j e).not_ge hh).elim
    · exact Or.inl e
    · rcases Nat.eq_or_lt_of_le e with a|a
      · subst j
        exact Or.inr ⟨rfl,he.mp (le_antisymm ht hh)⟩
      · exact ((right j a).not_ge hh).elim
  · rintro (rfl | ⟨rfl,h⟩)
    · exact top
    · intro k
      exact (top k).trans_eq (he.mpr h).symm

end Grid
end CrossingOrder
#print axioms CrossingOrder.Grid.cut_limit
#print axioms CrossingOrder.Grid.first_antitone
#print axioms CrossingOrder.Grid.maximizers
```

## Chord and tangent bounds with a uniform contraction

This separate development formalizes the strict convexity and improved chord bound from @nathanannis-netizen in desk #9507, then gives a uniform two-sided error estimate for repeated refinement. It uses the crossing equation from #794. Let g be the crossing, H(x) the logarithm of the ratio psi(x,m)/psi(x,n), D = -H(0) by continuous extension, L = H(1) and U = log(n/m). For 0 < m < n and g < x ≤ 1 set

    lower(x) = D x / (D + H(x))
    upper(x) = x - H(x)/H'(x).

Then lower(x) < g < upper(x), with upper(x)-g < (x-g)/2 and g-lower(x) < x-g. In particular D/(D+L) < g. Start at x = 1 and replace x by upper(x). The new point remains above the crossing and its error more than halves at every step. These are exact real-arithmetic bounds. Any floating-point implementation needs to control rounding error separately.

The key is that H' increases strictly and lies strictly between U/2 and U. The two secant slopes on [0,g] and [g,x] are therefore ordered and their ratio is less than two. Comparing the second slope with H'(x) gives the tangent bound. The formal derivative argument uses strict convexity of sinh on the positive half-line.

Compile this block as ConvexLite.lean. For a smaller build of the dependency, take the same #794 source as above, name it CrossLite.lean and replace its single import Mathlib line with the following list, leaving the proof unchanged. Compile with lean -o CrossLite.olean CrossLite.lean.

```lean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
```

```lean
import CrossLite

/-! Convexity and certified root bounds for the logarithmic crossing equation.
The convexity argument follows desk #9507 by @nathanannis-netizen. -/
noncomputable section
open LuriaCrossExt Real Set Filter Topology

namespace CrossingBounds

theorem convex_sinh : StrictConvexOn ℝ (Ici 0) sinh := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
  rw [Real.deriv_sinh]
  exact cosh_strictMonoOn.mono interior_subset

def weight (g t : ℝ) := t / (2*sinh (g*t/2))

theorem weight_pos {g t : ℝ} (hg : 0 < g) (ht : 0 < t) : 0 < weight g t :=
  div_pos ht (mul_pos (by norm_num) (sinh_pos_iff.mpr (by positivity)))

theorem weight_anti {g : ℝ} (hg : 0 < g) : StrictAntiOn (weight g) (Ioi 0) := by
  intro b hb a ha h
  change 0 < b at hb
  change 0 < a at ha
  have h1 : 0 < g*a/2 := by positivity
  have hs := convex_sinh.2 (mem_Ici.mpr h1.le) (mem_Ici.mpr le_rfl) h1.ne'
    (div_pos hb ha) (sub_pos.mpr ((div_lt_one ha).mpr h)) (by ring)
  simp only [smul_eq_mul, sinh_zero, mul_zero, add_zero] at hs
  rw [show b/a*(g*a/2) = g*b/2 by field_simp] at hs
  have h2 := sinh_pos_iff.mpr h1
  have h3 := sinh_pos_iff.mpr (by positivity : 0 < g*b/2)
  unfold weight
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  field_simp at hs
  linarith only [hs]

theorem F_param {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    HasDerivAt (fun x => Fval x t) (-(weight g t)^2) g := by
  have hn : 0 < 1-exp (-g*t) := by
    rw [sub_pos, exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hg) ht
  have hd := ((((hasDerivAt_id' g).neg.mul_const t).exp).const_sub (1:ℝ))
  have hf := (hasDerivAt_const g t).div hd hn.ne'
  apply HasDerivAt.congr_deriv hf
  have hE : 1-exp (-g*t) = 2*sinh (g*t/2)*exp (-(g*t/2)) := by
    rw [sinh_eq, show -g*t= -(g*t/2)+ -(g*t/2) by ring,exp_add]
    have he : exp (g*t/2)*exp (-(g*t/2)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [he]
  have hE2 : exp (-g*t) = exp (-(g*t/2))^2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have hs := sinh_pos_iff.mpr (show 0 < g*t/2 by positivity)
  unfold weight
  simp only [Pi.neg_apply]
  rw [hE, hE2]
  field_simp
  ring

def slopeH (m n g : ℝ) := LVal m n + Fval g (aVal m) - Fval g (bVal n)
def bend (m n g : ℝ) := (weight g (bVal n))^2 - (weight g (aVal m))^2

variable {m n : ℝ}

theorem bend_pos (hm : 0 < m) (hn : m < n) {g : ℝ} (hg : 0 < g) :
    0 < bend m n g := by
  have ha := aVal_pos hm
  have hb := bVal_pos (hm.trans hn)
  have h := weight_anti hg hb ha (aVal_lt_bVal hm hn)
  exact sub_pos.mpr (pow_lt_pow_left₀ h (weight_pos hg ha).le (by norm_num))

theorem slope_deriv (hm : 0 < m) (hn : m < n) {g : ℝ} (hg : 0 < g) :
    HasDerivAt (slopeH m n) (bend m n g) g := by
  apply HasDerivAt.congr_deriv (((F_param hg (aVal_pos hm)).const_add (LVal m n)).sub
    (F_param hg (bVal_pos (hm.trans hn))))
  unfold bend
  ring

theorem slope_strict (hm : 0 < m) (hn : m < n) :
    StrictMonoOn (slopeH m n) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · exact fun _ hx => (slope_deriv hm hn hx).continuousAt.continuousWithinAt
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(slope_deriv hm hn hp).deriv]
  exact bend_pos hm hn hp

theorem ext_deriv (hm : 0 < m) (hn : m < n) {g : ℝ} (hg : 0 < g) :
    HasDerivAt (Hext m n) (slopeH m n g) g := by
  apply (Hval_hasDerivAt hm hn hg).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hg] with x hx
  simp only [Hext,if_neg (ne_of_gt hx)]

theorem convex_log_ratio (hm : 0 < m) (hn : m < n) :
    StrictConvexOn ℝ (Icc 0 1) (Hext m n) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc ..) (Hext_continuousOn hm hn)
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(ext_deriv hm hn hx.1).deriv,(ext_deriv hm hn hy.1).deriv]
  exact slope_strict hm hn hx.1 hy.1 hxy

/-- The intercept of the chord from zero, followed by the tangent intercept. -/
def lower (m n x : ℝ) := DVal m n * x / (DVal m n + Hval m n x)
def upper (m n x : ℝ) := x - Hval m n x / slopeH m n x

theorem slope_range (hm : 0 < m) (hn : m < n) {x : ℝ} (hx : 0 < x) :
    UVal m n / 2 < slopeH m n x ∧ slopeH m n x < UVal m n := by
  have hs := slope_sandwich hm hn hx
  rw [Hval_deriv hm hn hx] at hs
  exact ⟨lt_trans (by linarith only [LVal_pos hm hn]) hs.1, hs.2⟩

theorem root_zero (hm : 0 < m) (hn : m < n) {g : ℝ} (hg : 0 < g)
    (he : psi g m = psi g n) : Hval m n g = 0 := by
  rw [← log_ratio hm hn hg,he,div_self (psi_pos hg (hm.trans hn)).ne',log_one]

theorem mean (hm : 0 < m) (hn : m < n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ t ∈ Ioo x y, Hext m n y - Hext m n x = slopeH m n t * (y-x) := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (Hext m n) (slopeH m n) hxy
    ((Hext_continuousOn hm hn).mono (Icc_subset_Icc hx hy))
    (fun _ hz => ext_deriv hm hn (hx.trans_lt hz.1))
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hxy).ne').mp h).symm⟩

theorem bracket (hm : 0 < m) (hn : m < n) {g x : ℝ} (hg : 0 < g)
    (he : psi g m = psi g n) (hx : g < x) (hx1 : x ≤ 1) :
    lower m n x < g ∧ g < upper m n x ∧
    upper m n x - g < (x-g)/2 ∧ g - lower m n x < x-g := by
  have hx0 := hg.trans hx
  obtain ⟨r,hr,er⟩ := mean hm hn le_rfl hg (hx.le.trans hx1)
  obtain ⟨s,hs,es⟩ := mean hm hn hg.le hx hx1
  have hz := root_zero hm hn hg he
  simp only [Hext, if_neg hg.ne', if_neg hx0.ne', if_true, hz, zero_sub, neg_neg,
    sub_zero] at er es
  have hU := UVal_pos hm hn
  have hD := DVal_pos hm hn
  have hsr := slope_strict hm hn hr.1 (hg.trans hs.1) (hr.2.trans hs.1)
  have hxs := slope_strict hm hn (hg.trans hs.1) hx0 hs.2
  have hrb := slope_range hm hn hr.1
  have hsb := slope_range hm hn (hg.trans hs.1)
  have hxb := slope_range hm hn hx0
  have hS : 0 < slopeH m n x := by linarith only [hU,hxb.1]
  have hH : 0 < Hval m n x := es.symm ▸ mul_pos (by linarith only [hU,hsb.1]) (sub_pos.mpr hx)
  have hp := add_pos hD hH
  have hgap := sub_pos.mpr hx
  unfold lower upper
  refine ⟨(div_lt_iff₀ hp).mpr ?_, ?_, ?_, ?_⟩
  · rw [er, es]
    nlinarith only [mul_lt_mul_of_pos_right hsr (mul_pos hg hgap)]
  · rw [lt_sub_comm, div_lt_iff₀ hS, es, mul_comm]
    exact mul_lt_mul_of_pos_left hxs hgap
  · rw [sub_right_comm, sub_lt_comm, lt_div_iff₀ hS,es]
    nlinarith only [mul_lt_mul_of_pos_right
      (show slopeH m n x < 2*slopeH m n s by linarith only [hxb.2,hsb.1]) hgap]
  · rw [sub_lt_comm, lt_div_iff₀ hp, er, es]
    nlinarith only [mul_lt_mul_of_pos_right
      (show slopeH m n s < 2*slopeH m n r by linarith only [hrb.1,hsb.2]) (mul_pos hg hgap),
      mul_pos (by linarith only [hU,hsb.1] : 0 < slopeH m n s) (mul_pos hgap hgap)]

theorem chord (hm : 0 < m) (hn : m < n) {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1)
    (he : psi g m = psi g n) :
    DVal m n / (DVal m n + LVal m n) < g := by
  have h := (bracket hm hn hg.1 he hg.2 le_rfl).1
  simpa only [lower, Hval_one hm hn, mul_one] using h
end CrossingBounds
#print axioms CrossingBounds.convex_log_ratio
#print axioms CrossingBounds.bracket
#print axioms CrossingBounds.chord
```

## A uniform quadratic error bound

For every real pair 1 ≤ m < n, let g denote its crossing. Start at x(0) = 1 and apply the tangent update x(k+1) = upper(x(k)). In exact real arithmetic the Lean theorem CrossingBounds.estimate proves

    0 < x(k)-g < 1 / 24^(2^k-1).

Four updates therefore give absolute error below 2 × 10^(-21) for every such pair, including all adjacent integer thresholds. This bounds the exact iteration only. A numerical implementation must separately certify evaluation and rounding.

The curvature estimate in #9507 suggests the coefficient K = (a²-b²)/12, with a = log(1+1/m) and b = log(1+1/n). Here is a short route to the bound H'' < K. For z>0, sinh(z)^3 exceeds 3(z cosh(z)-sinh(z)) since the derivative of their difference is 3 sinh(z)(sinh(z) cosh(z)-z)>0. Consequently, at fixed positive exponent u the function

    t ↦ (t / (2 sinh(ut/2)))² + t²/12

is strictly increasing. Comparing at b and a proves the curvature bound. Now 2L ≥ U for m ≥ 1 by (mn-1)(n-m) ≥ 0. Along with a+b < 3/2, this gives 24K < L+U. A Taylor bound at the upper point x gives upper(x)-g < K (x-g)²/(2 H'(x)) < (x-g)²/24. Induction completes the proof.

Compile ConvexLite.lean with lean -o ConvexLite.olean ConvexLite.lean before compiling this block as Curvature.lean.

```lean
import Mathlib.Analysis.Complex.ExponentialBounds
import ConvexLite
noncomputable section
namespace CrossingBounds
open LuriaCrossExt Real Set Topology Filter

private theorem gap (x : ℝ) (hx : 0 < x) :
    3*(x*cosh x - sinh x) < (sinh x)^3 := by
  let f : ℝ → ℝ := fun t => (sinh t)^3 - 3*(t*cosh t - sinh t)
  have hf (t : ℝ) : HasDerivAt f (3*sinh t*(sinh t*cosh t-t)) t := by
    apply HasDerivAt.congr_deriv (((Real.hasDerivAt_sinh t).pow 3).sub
      ((((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).const_mul 3))
    norm_num
    ring
  have hs : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici ..) (fun t _ => (hf t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [(hf t).deriv]
    have hq := Real.self_lt_sinh_iff.mpr (show 0 < 2*t by positivity)
    rw [Real.sinh_two_mul] at hq
    exact mul_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr ht)) (by linarith only [hq])
  have hn := hs (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  simpa [f,sub_pos] using hn

private theorem weight_sq_deriv {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    HasDerivAt (fun a => (weight g a)^2)
      (-(t/2) * ((g*t/2)*cosh (g*t/2) - sinh (g*t/2)) / sinh (g*t/2)^3) t := by
  have h := hasDerivAt_id' t
  have hs := Real.sinh_pos_iff.mpr (show 0 < g*t/2 by positivity)
  have hd := ((((h.const_mul g).div_const 2).sinh).const_mul 2)
  have hh := (h.div hd (by positivity : 2*sinh (g*t/2) ≠ 0)).pow 2
  apply HasDerivAt.congr_deriv hh
  norm_num
  field_simp
  ring

theorem curvature_bound {m n g : ℝ} (hm : 0 < m) (hn : m < n) (hg : 0 < g) :
    bend m n g < ((aVal m)^2 - (bVal n)^2)/12 := by
  let f := fun t : ℝ => (weight g t)^2 + t^2/12
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f
      (-(t/2) * ((g*t/2)*cosh (g*t/2) - sinh (g*t/2)) / sinh (g*t/2)^3 + t/6) t := by
    apply HasDerivAt.congr_deriv ((weight_sq_deriv hg ht).add (((hasDerivAt_id' t).pow 2).div_const 12))
    norm_num
    ring
  have hinc : StrictMonoOn f (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun t ht => (hf t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have hp : 0 < t := interior_subset ht
    rw [(hf t hp).deriv]
    have hz : 0 < g*t/2 := by positivity
    have hh := Real.sinh_pos_iff.mpr hz
    rw [neg_mul,neg_div,neg_add_eq_sub,sub_pos,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left (gap _ hz) hp]
  have hs := hinc (bVal_pos (hm.trans hn)) (aVal_pos hm) (aVal_lt_bVal hm hn)
  unfold f at hs
  unfold bend
  linarith only [hs]

variable {m n g x : ℝ}

def cap (m n : ℝ) := ((aVal m)^2 - (bVal n)^2)/12

theorem slope_change (hm : 0 < m) (hn : m < n) (hg : 0 < g) (hx : g < x) :
    slopeH m n x - slopeH m n g < cap m n * (x-g) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (slopeH m n) (bend m n) hx
    (fun _ h => (slope_deriv hm hn (hg.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => slope_deriv hm hn (hg.trans h.1))
  apply (div_lt_iff₀ (sub_pos.mpr hx)).mp
  rw [← he]
  exact curvature_bound hm hn (hg.trans ht.1)

theorem taylor (hm : 0 < m) (hn : m < n) (hg : 0 < g) (hx : g < x) :
    (x-g)*slopeH m n x - (Hval m n x - Hval m n g) < cap m n / 2 * (x-g)^2 := by
  let f := fun t => Hval m n t - slopeH m n x * t - cap m n / 2 * (x-t)^2
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f
      (slopeH m n t - slopeH m n x + cap m n * (x-t)) t := by
    have hi := hasDerivAt_id' t
    apply HasDerivAt.congr_deriv (((Hval_hasDerivAt hm hn ht).sub
      (hi.const_mul (slopeH m n x))).sub (((hi.const_sub x).pow 2).const_mul (cap m n / 2)))
    unfold slopeH
    norm_num
    ring
  have hi : StrictMonoOn f (Icc g x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun _ ht =>
      (hf _ (hg.trans_le ht.1)).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have hp := hg.trans ht.1
    rw [(hf t hp).deriv]
    linarith only [slope_change hm hn hp ht.2]
  have he := hi (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  unfold f at he
  linarith only [he]

theorem ratio_bound (hm : 1 ≤ m) (hn : m < n) :
    24 * cap m n < LVal m n + UVal m n := by
  have h0 : 0 < m := by linarith
  have h1 := h0.trans hn
  have ha : aVal m < 3/4 := by
    have he : 1 + 1/m ≤ 2 := by linarith only [(div_le_one h0).mpr hm]
    exact (Real.log_le_log (by positivity) he).trans_lt (by linarith only [log_two_lt_d9])
  have hb := aVal_lt_bVal h0 hn
  have hu : UVal m n ≤ 2*LVal m n := by
    unfold UVal LVal
    rw [show 2*log ((n+1)/(m+1)) = log (((n+1)/(m+1))^2) by rw [Real.log_pow];norm_num]
    apply Real.log_le_log (by positivity)
    field_simp
    have hmn : 1 ≤ m*n := one_le_mul_of_one_le_of_one_le hm (hm.trans hn.le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hn.le)]
  have he := U_add_b_sub_a h0 hn
  unfold cap
  nlinarith only [hu,he,mul_pos (sub_pos.mpr hb)
    (show 0 < 3/2-(aVal m+bVal n) by linarith only [ha,hb])]

theorem quadratic (hm : 1 ≤ m) (hn : m < n) (hg : 0 < g) (he : psi g m = psi g n)
    (hx : g < x) :
    upper m n x - g < (x-g)^2 / 24 := by
  have h0 : 0 < m := by linarith
  have hs := slope_sandwich h0 hn (hg.trans hx)
  rw [Hval_deriv h0 hn (hg.trans hx)] at hs
  have hp : 0 < slopeH m n x := by
    unfold slopeH
    linarith only [hs.1, LVal_pos h0 hn,UVal_pos h0 hn]
  have hk : cap m n / 2 < slopeH m n x / 24 := by
    unfold slopeH
    linarith only [hs.1,ratio_bound hm hn]
  have ht := taylor h0 hn hg hx
  rw [root_zero h0 hn hg he,sub_zero] at ht
  unfold upper
  rw [sub_right_comm,sub_lt_comm,lt_div_iff₀ hp]
  linarith only [ht,mul_lt_mul_of_pos_right hk (pow_pos (sub_pos.mpr hx) 2)]

def iterate (m n : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => upper m n (iterate m n k)

theorem estimate (hm : 1 ≤ m) (hn : m < n) (hg : g ∈ Ioo (0:ℝ) 1)
    (he : psi g m = psi g n) (k : ℕ) :
    g < iterate m n k ∧ iterate m n k ≤ 1 ∧
    iterate m n k - g < 1 / (24:ℝ) ^ (2^k-1 : ℕ) := by
  have h0 : 0 < m := by linarith
  induction k with
  | zero =>
    simp only [iterate,pow_zero, Nat.sub_self, div_one]
    exact ⟨hg.2,le_rfl,sub_lt_self _ hg.1⟩
  | succ k ih =>
    obtain ⟨hx, h1, hδ⟩ := ih
    have h := bracket h0 hn hg.1 he hx h1
    rw [iterate]
    refine ⟨h.2.1,by linarith only [h.2.2.1,h1,hg.2], ?_⟩
    apply (quadratic hm hn hg.1 he hx).trans
    have ht := pow_lt_pow_left₀ hδ (sub_nonneg.mpr hx.le) (show (2:ℕ) ≠ 0 by decide)
    refine (div_lt_div_of_pos_right ht (by norm_num : (0:ℝ)<24)).trans_eq ?_
    have hv : 2^(k+1)-1 = (2^k-1)*2+1 := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^k := by positivity
      omega
    rw [hv,pow_succ (24:ℝ) ((2^k-1)*2),pow_mul,div_pow,one_pow]
    field_simp

end CrossingBounds
#print axioms CrossingBounds.curvature_bound
#print axioms CrossingBounds.quadratic

#print axioms CrossingBounds.estimate
```

## Integer certificates for actual numerical brackets

The following checker avoids logarithms, exponentials and floating point entirely. If DyadicCheck.accepts m n s k p is true, DyadicCheck.sound proves that the unique positive crossing of the two integer indices lies strictly between p / 2^k and (p+1) / 2^k. The scale s is an arbitrary positive integer. The proof includes the exact interval width.

For each base x in {m,m+1,n,n+1} the checker tracks enclosing integers for s times x^(-g). At exponent zero use the singleton s. At exponent one use floor(s/x) and its successor. At a midpoint the scaled power is the geometric mean of the two endpoint values. Integer square roots of the products give outward bounds, adding one on the upper side. Reading the binary digits of p selects the correct cell. The checker needs strict separated bounds at both endpoints and rejects if they overlap. Its soundness does not depend on the method of finding p, the choice of precision, the correctness of an external search program, or the Newton convergence proof.

Save this block as Dyadic.lean and compile against the same CrossLite.olean. The theorem is a statement about the checker for arbitrary inputs. An individual certificate also requires establishing that the checker returns true on its five integers.

```lean
import CrossLite
import Mathlib.Data.Nat.Sqrt
/-! An integer checker for brackets with dyadic endpoints. -/
namespace DyadicCheck
open LuriaCrossExt Real

structure Box where
  lo : ℕ
  hi : ℕ
  deriving Repr

def mid (a b : Box) : Box :=
  ⟨Nat.sqrt (a.lo*b.lo), Nat.sqrt (a.hi*b.hi)+1⟩

def cell (s x : ℕ) : ℕ → ℕ → Box × Box
  | 0, _ => (⟨s,s⟩, ⟨s/x, s/x+1⟩)
  | k+1, p =>
    let (a,b) := cell s x k (p/2)
    if p%2 = 0 then (a,mid a b) else (mid a b,b)

def less (m n : ℕ) (a b c d : Box) : Bool :=
  decide (m*a.hi + n*d.hi < n*c.lo + m*b.lo)

def accepts (m n s k p : ℕ) : Bool :=
  let a := cell s m k p
  let b := cell s (m+1) k p
  let c := cell s n k p
  let d := cell s (n+1) k p
  decide (0 < m ∧ m < n ∧ 0 < s ∧ 0 < p ∧ p < 2^k) &&
    less m n a.1 b.1 c.1 d.1 && less n m c.2 d.2 a.2 b.2

def OK (s x : ℕ) (g : ℝ) (a : Box) : Prop :=
  (a.lo:ℝ) ≤ s * (x:ℝ)^(-g) ∧ (s:ℝ) * (x:ℝ)^(-g) ≤ a.hi

noncomputable def point (k p : ℕ) : ℝ := (p:ℝ) / 2^k

theorem mid_ok {s x : ℕ} (hx : 0 < x) {g h : ℝ} {a b : Box}
    (ha : OK s x g a) (hb : OK s x h b) : OK s x ((g+h)/2) (mid a b) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have he : ((s:ℝ)*(x:ℝ)^(-((g+h)/2)))^2 =
      ((s:ℝ)*(x:ℝ)^(-g))*((s:ℝ)*(x:ℝ)^(-h)) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le, mul_mul_mul_comm,
        ← Real.rpow_add hx', show -((g+h)/2)*((2:ℕ):ℝ) = -g + -h by push_cast; ring, sq]
  have hl : ((mid a b).lo:ℝ)^2 ≤ (a.lo:ℝ)*b.lo := by
    exact_mod_cast Nat.sqrt_le' (a.lo*b.lo)
  have hu : (a.hi:ℝ)*b.hi < ((mid a b).hi:ℝ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (a.hi*b.hi)
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [he]
    exact hl.trans (mul_le_mul ha.1 hb.1 (by positivity) (by positivity))
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [he]
    exact (mul_le_mul ha.2 hb.2 (by positivity) (by positivity)).trans hu.le

theorem cell_ok (s x : ℕ) (hx : 0 < x) (k p : ℕ) (hp : p < 2^k) :
    OK s x (point k p) (cell s x k p).1 ∧
    OK s x (point k (p+1)) (cell s x k p).2 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero] at hp
    have h : p = 0 := by omega
    subst p
    have hx' : (0:ℝ) < x := by exact_mod_cast hx
    constructor
    · simp [OK,cell,point]
    · simp only [cell,OK,point,Nat.cast_add,Nat.cast_one,zero_add,pow_zero,div_one,
        Real.rpow_neg hx'.le, Real.rpow_one, ← div_eq_mul_inv]
      constructor
      · rw [le_div_iff₀ hx']
        exact_mod_cast Nat.div_mul_le_self s x
      · rw [div_le_iff₀ hx']
        exact_mod_cast (Nat.lt_mul_div_succ s hx).le.trans_eq (Nat.mul_comm _ _)
  | succ k ih =>
    rw [pow_succ] at hp
    obtain ⟨ha,hb⟩ := ih (p/2) (by omega)
    have hm := mid_ok hx ha hb
    have he (q : ℕ) : point (k+1) (2*q) = point k q := by
      unfold point
      push_cast
      rw [pow_succ]
      ring
    have ho (q : ℕ) : point (k+1) (2*q+1) = (point k q + point k (q+1))/2 := by
      unfold point
      push_cast
      rw [pow_succ]
      ring
    rw [cell]
    by_cases h : p%2=0
    · simp only [if_pos h]
      rw [show point (k+1) p = point k (p/2) by rw [← he];congr 1;omega,
          show point (k+1) (p+1) = (point k (p/2) + point k (p/2+1))/2 by rw [← ho];congr 1;omega]
      exact ⟨ha,hm⟩
    · simp only [if_neg h]
      rw [show point (k+1) p = (point k (p/2) + point k (p/2+1))/2 by rw [← ho];congr 1;omega,
          show point (k+1) (p+1) = point k (p/2+1) by rw [← he];congr 1;omega]
      exact ⟨hm,hb⟩

theorem less_ok {s m n : ℕ} {g : ℝ} {a b c d : Box}
    (ha : OK s m g a) (hb : OK s (m+1) g b) (hc : OK s n g c) (hd : OK s (n+1) g d)
    (h : less m n a b c d = true) : psi g m < psi g n := by
  have hh : (m:ℝ)*a.hi + n*d.hi < (n:ℝ)*c.lo + m*b.lo := by
    exact_mod_cast of_decide_eq_true h
  have h1 := mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg (α := ℝ) m)
  have h3 := mul_le_mul_of_nonneg_left hc.1 (Nat.cast_nonneg (α := ℝ) n)
  have h4 := mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α := ℝ) n)
  push_cast at h2 h4
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) s)
  unfold psi at hm
  linarith only [hh,h1,h2,h3,h4,hm]

theorem signs {s m n k p : ℕ} (h : accepts m n s k p = true) :
    0 < m ∧ m < n ∧ 0 < p ∧ p < 2^k ∧
    psi (point k p) m < psi (point k p) n ∧
    psi (point k (p+1)) n < psi (point k (p+1)) m := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm,hn,_,hp,hk⟩,hl⟩,hu⟩ := h
  have A := cell_ok s m hm k p hk
  have B := cell_ok s (m+1) (by omega) k p hk
  have C := cell_ok s n (by omega) k p hk
  have D := cell_ok s (n+1) (by omega) k p hk
  exact ⟨hm,hn,hp,hk,less_ok A.1 B.1 C.1 D.1 hl,less_ok C.2 D.2 A.2 B.2 hu⟩

theorem sound {s m n k p : ℕ} (h : accepts m n s k p = true) :
    ∃ g ∈ Set.Ioo (point k p) (point k (p+1)),
      psi g m = psi g n ∧
      (∀ t : ℝ, 0 < t → psi t m = psi t n → t = g) ∧
      point k (p+1) - point k p = 1 / (2:ℝ)^k := by
  obtain ⟨hm,hn,hp,_,hl,hu⟩ := signs h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) < n := by exact_mod_cast hn
  obtain ⟨g,hg,he,_⟩ := single_crossing hm' hn'
  have uniq : ∀ t : ℝ, 0 < t → psi t m = psi t n → t = g := by
    intro t ht htie
    apply (Hval_strictMonoOn hm' hn').injOn ht hg.1
    rw [← log_ratio hm' hn' ht, ← log_ratio hm' hn' hg.1,htie,he,
      div_self (psi_pos ht (hm'.trans hn')).ne',div_self (psi_pos hg.1 (hm'.trans hn')).ne']
  refine ⟨g,⟨?_,?_⟩,he,uniq,?_⟩
  · have h0 : 0 < point k p := by unfold point; positivity
    rcases lt_trichotomy (point k p) g with a|a|a
    · exact a
    · rw [a,he] at hl
      exact (lt_irrefl _ hl).elim
    · exact (hl.not_ge ((smaller_index_wins hm' hn' h0 hg he).mpr a).le).elim
  · exact (smaller_index_wins hm' hn' (by unfold point; positivity) hg he).mp hu
  · unfold point
    push_cast
    ring

end DyadicCheck
#print axioms DyadicCheck.cell_ok
#print axioms DyadicCheck.sound
```

## Kernel-checked example for the first threshold

For indices 1 and 2, the first positive crossing lies strictly between

    0.283775526169967795924507
    0.283775526169967795924509

The proof below verifies a depth-80 certificate by kernel reduction. The axiom audit gives only propext, Classical.choice and Quot.sound. The displayed interval has width 2 × 10^(-24) and separates the two close decimal examples in PR #392. Compile Dyadic.lean to Dyadic.olean first. The following optional Python helper searches for certificates. It uses integer square roots and bounded retries, and can return inconclusive. The Lean theorem checks the actual example independently of this script.

```python
"""Find dyadic certificates for DyadicCheck.sound. Only integer arithmetic."""
from math import isqrt
from argparse import ArgumentParser

def mid(a, b):
    return isqrt(a[0]*b[0]), isqrt(a[1]*b[1])+1

def sign(m, n, boxes):
    a, b, c, d = boxes
    if m*a[1]+n*d[1] < n*c[0]+m*b[0]:
        return -1
    if n*c[1]+m*b[1] < m*a[0]+n*d[0]:
        return 1
    return 0

def initial(m, n, s):
    return [(s,s)]*4, [(s//x, s//x+1) for x in (m,m+1,n,n+1)]

def accepts(m,n,s,k,p):
    if not (0<m<n and s>0 and k>0 and 0<p<1<<k):
        return False
    left,right = initial(m,n,s)
    for j in reversed(range(k)):
        middle = list(map(mid,left,right))
        if (p >> j)&1:
            left = middle
        else:
            right = middle
    return sign(m,n,left)<0 and sign(m,n,right)>0

def find(m,n,bits):
    if not 0<m<n or bits<1:
        raise ValueError("Expected 0 < m < n and a positive bit count")
    precision = bits + 5*n.bit_length()+24
    for _ in range(6):
        s = 1<<precision
        left,right = initial(m,n,s)
        p = 0
        for k in range(1,bits+2*n.bit_length()+16):
            middle = list(map(mid,left,right))
            z = sign(m,n,middle)
            if not z:
                break
            p = p*2 + (z<0)
            if z < 0:
                left = middle
            else:
                right = middle
            if k>=bits and p>0 and accepts(m,n,s,k,p):
                return m,n,s,k,p
        precision *= 2
    raise ArithmeticError("Inconclusive. Increase the precision or depth budget.")

def describe(cert):
    m,n,s,k,p = cert
    if not accepts(*cert):
        raise ValueError("Rejected certificate")
    # Exact terminating decimals for a dyadic cell.
    def decimal(j):
        return "0."+str(j*5**k).zfill(k) if j<1<<k else "1"
    return (f"DyadicCheck.accepts {m} {n} {s} {k} {p} = true\n"
            f"{decimal(p)} < g < {decimal(p+1)}")

if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--bits", type=int, default=80)
    args=parser.parse_args()
    print(describe(find(args.m,args.n,args.bits)))

```

Save the following Lean file as FirstInterval.lean.

```lean
import Dyadic
namespace DyadicCheck
open LuriaCrossExt
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem first_check :
    accepts 1 2 20769187434139310514121985316880384 80 343063560561600968343318 = true := by
  decide +kernel

theorem first_interval :
    ∃ g : ℝ, 283775526169967795924507 / 10^24 < g ∧
      g < 283775526169967795924509 / 10^24 ∧
      psi g 1 = psi g 2 ∧ (∀ t : ℝ, 0 < t → psi t 1 = psi t 2 → t = g) := by
  obtain ⟨g,⟨hl,hu⟩,he,hi,_⟩ := sound first_check
  refine ⟨g,lt_trans ?_ hl,lt_trans hu ?_,?_,?_⟩
  · norm_num [point]
  · norm_num [point]
  · simpa using he
  · simpa using hi
end DyadicCheck
#print axioms DyadicCheck.first_interval
```

## Effect of rounding at every bisection depth

The integer checker also admits an error bound. At depth k, base x and endpoint t in [0,1], either outward endpoint of the box differs from s times x^(-t) by at most

    (k+1) x x^(-t).

Thus the relative error is at most (k+1)x/s. The proof uses the homogeneity of the geometric mean. If both input boxes are within a common multiplicative allowance then their geometric mean inherits that allowance. Rounding the square root enlarges the allowance by at most x since x x^(-t) ≥ 1. This leads to an explicit sufficient precision condition in separate, and eventually_accepts proves that any cell with strictly correct endpoint signs passes at every sufficiently large scale. In particular, an initially inconclusive scale need not be trusted.

Compile this block as ErrorBound.lean after Dyadic.lean.

```lean
import Dyadic
namespace DyadicCheck
open LuriaCrossExt Real Filter Topology

/-- Relative error with an unscaled allowance of (k+1)x. -/
def Tight (s x k : ℕ) (g : ℝ) (a : Box) : Prop :=
  ((s:ℝ) - ((k:ℝ)+1)*x) * (x:ℝ)^(-g) ≤ a.lo ∧
  (a.hi:ℝ) ≤ ((s:ℝ) + ((k:ℝ)+1)*x) * (x:ℝ)^(-g)

theorem weaken {s x k : ℕ} {g : ℝ} {a : Box} (h : Tight s x k g a) :
    Tight s x (k+1) g a := by
  unfold Tight
  push_cast
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) x])
    (by positivity)) h.1, h.2.trans (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) x]) (by positivity))⟩

theorem mid_tight {s x k : ℕ} (hx : 0 < x) {g h : ℝ} (hg : g ≤ 1) (hh : h ≤ 1)
    {a b : Box} (ha : Tight s x k g a) (hb : Tight s x k h b) :
    Tight s x (k+1) ((g+h)/2) (mid a b) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  let y := (x:ℝ)^(-((g+h)/2))
  have hy : 0 < y := by unfold y; positivity
  have hxy : 1 ≤ x*y := by
    have hu : (x:ℝ)^(-(1:ℝ)) ≤ y :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_neg hx'.le,Real.rpow_one] at hu
    simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hx').mp hu
  have iden (t : ℝ) : (t*y)^2 = (t*(x:ℝ)^(-g))*(t*(x:ℝ)^(-h)) := by
    unfold y
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le, mul_mul_mul_comm,
        ← Real.rpow_add hx', show -((g+h)/2)*((2:ℕ):ℝ) = -g + -h by push_cast; ring, sq]
  let r := ((k:ℝ)+1)*x
  have low : (s-r)*y ≤ ((mid a b).lo:ℝ)+1 := by
    by_cases hp : 0 ≤ (s:ℝ)-r
    · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      rw [iden]
      have hs : (a.lo:ℝ)*b.lo < (((mid a b).lo:ℝ)+1)^2 := by
        exact_mod_cast Nat.lt_succ_sqrt' (a.lo*b.lo)
      exact (mul_le_mul ha.1 hb.1 (mul_nonneg hp (by positivity)) (by positivity)).trans hs.le
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hy.le) (by positivity)
  have high : ((mid a b).hi:ℝ) ≤ (s+r)*y + 1 := by
    change ((Nat.sqrt (a.hi*b.hi)+1:ℕ):ℝ) ≤ _
    push_cast
    apply add_le_add_left
    have hp : 0 < (s:ℝ)+r := by unfold r; positivity
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [iden]
    have hs : (Nat.sqrt (a.hi*b.hi):ℝ)^2 ≤ (a.hi:ℝ)*b.hi := by
      exact_mod_cast Nat.sqrt_le' (a.hi*b.hi)
    exact hs.trans (mul_le_mul ha.2 hb.2 (by positivity) (mul_nonneg hp.le (by positivity)))
  unfold r at low high
  unfold Tight
  push_cast
  change ((s:ℝ) - (k+1+1:ℝ)*x)*y ≤ _ ∧ _ ≤ ((s:ℝ)+(k+1+1:ℝ)*x)*y
  constructor <;> linarith only [low,high,hxy]
theorem cell_tight (s x : ℕ) (hx : 0 < x) (k p : ℕ) (hp : p < 2^k) :
    Tight s x k (point k p) (cell s x k p).1 ∧
    Tight s x k (point k (p+1)) (cell s x k p).2 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero] at hp
    have h : p = 0 := by omega
    subst p
    have hx' : (0:ℝ) < x := by exact_mod_cast hx
    constructor
    · simp [Tight,cell,point]
    · simp only [cell,Tight,point,Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add,pow_zero,div_one,
        Real.rpow_neg hx'.le, Real.rpow_one, one_mul, ← div_eq_mul_inv]
      have hl : (s:ℝ) < ((↑(s/x):ℝ)+1)*x := by
        exact_mod_cast (Nat.lt_mul_div_succ s hx).trans_eq (Nat.mul_comm _ _)
      have hu : (↑(s/x):ℝ)*x ≤ s := by exact_mod_cast Nat.div_mul_le_self s x
      rw [div_le_iff₀ hx',le_div_iff₀ hx']
      constructor <;> linarith only [hl,hu]
  | succ k ih =>
    rw [pow_succ] at hp
    obtain ⟨ha,hb⟩ := ih (p/2) (by omega)
    have hpt (q : ℕ) (hq : q ≤ 2^k) : point k q ≤ 1 := by
      unfold point
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hq)
    have hm := mid_tight hx (hpt _ (by omega : p/2 ≤ 2^k)) (hpt _ (by omega : p/2+1 ≤ 2^k)) ha hb
    have he (q : ℕ) : point (k+1) (2*q) = point k q := by
      unfold point
      push_cast
      rw [pow_succ]
      ring
    have ho (q : ℕ) : point (k+1) (2*q+1) = (point k q + point k (q+1))/2 := by
      unfold point
      push_cast
      rw [pow_succ]
      ring
    rw [cell]
    by_cases h : p%2=0
    · simp only [if_pos h]
      rw [show point (k+1) p = point k (p/2) by rw [← he];congr 1;omega,
          show point (k+1) (p+1) = (point k (p/2) + point k (p/2+1))/2 by rw [← ho];congr 1;omega]
      exact ⟨weaken ha,hm⟩
    · simp only [if_neg h]
      rw [show point (k+1) p = (point k (p/2) + point k (p/2+1))/2 by rw [← ho];congr 1;omega,
          show point (k+1) (p+1) = point k (p/2+1) by rw [← he];congr 1;omega]
      exact ⟨hm,weaken hb⟩


noncomputable def loss (k x : ℕ) (t : ℝ) :=
  ((k:ℝ)+1)*x*(x:ℝ)^(-t)

noncomputable def budget (k m n : ℕ) (t : ℝ) :=
  (m:ℝ)*(loss k m t + loss k (m+1) t) + (n:ℝ)*(loss k n t + loss k (n+1) t)

theorem sharp {s x k : ℕ} {t : ℝ} {a : Box} (h : Tight s x k t a) :
    s * (x:ℝ)^(-t) - loss k x t ≤ a.lo ∧
    (a.hi:ℝ) ≤ s * (x:ℝ)^(-t) + loss k x t := by
  simpa only [Tight,loss,sub_mul,add_mul] using h

theorem separate {s m n k : ℕ} {t : ℝ} {a b c d : Box}
    (ha : Tight s m k t a) (hb : Tight s (m+1) k t b)
    (hc : Tight s n k t c) (hd : Tight s (n+1) k t d)
    (h : budget k m n t < s*(psi t n - psi t m)) : less m n a b c d = true := by
  have h1 := mul_le_mul_of_nonneg_left (sharp ha).2 (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_left (sharp hb).1 (Nat.cast_nonneg (α := ℝ) m)
  have h3 := mul_le_mul_of_nonneg_left (sharp hc).1 (Nat.cast_nonneg (α := ℝ) n)
  have h4 := mul_le_mul_of_nonneg_left (sharp hd).2 (Nat.cast_nonneg (α := ℝ) n)
  push_cast at h2 h4
  unfold budget psi at h
  have e : (m:ℝ)*a.hi + n*d.hi < (n:ℝ)*c.lo + m*b.lo := by
    linarith only [h1,h2,h3,h4,h]
  unfold less
  exact decide_eq_true (by exact_mod_cast e)

theorem eventually_accepts {m n k p : ℕ} (hm : 0 < m) (hn : m < n) (hp : 0 < p)
    (hk : p < 2^k) (hl : psi (point k p) m < psi (point k p) n)
    (hu : psi (point k (p+1)) n < psi (point k (p+1)) m) :
    ∀ᶠ s : ℕ in atTop, accepts m n s k p = true := by
  have aux (a b : ℕ) (t : ℝ) (he : psi t a < psi t b) :
      ∀ᶠ s : ℕ in atTop, budget k a b t < s*(psi t b - psi t a) := by
    have ht : Tendsto (fun s : ℕ => (s:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_gt_atTop
      (budget k a b t / (psi t b - psi t a)))] with s hs
    exact (div_lt_iff₀ (sub_pos.mpr he)).mp hs
  filter_upwards [eventually_gt_atTop 0, aux _ _ _ hl, aux _ _ _ hu] with s hs h1 h2
  have A := cell_tight s m hm k p hk
  have B := cell_tight s (m+1) (by omega) k p hk
  have C := cell_tight s n (by omega) k p hk
  have D := cell_tight s (n+1) (by omega) k p hk
  simp only [accepts, Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hm,hn,hs,hp,hk⟩,separate A.1 B.1 C.1 D.1 h1⟩,separate C.2 D.2 A.2 B.2 h2⟩
end DyadicCheck
#print axioms DyadicCheck.cell_tight
#print axioms DyadicCheck.eventually_accepts
```

## Existence and uniqueness of arbitrarily fine certificates

For every pair of positive integer indices m < n, at every sufficiently large depth k there is exactly one cell number p for which the checker accepts at every sufficiently large scale s. The accepted interval contains the unique positive root and has exact width 2^(-k). In fact any k with 2^k times the root at least one suffices.

The proof joins the two independent arguments in this note. A crossing cannot be dyadic because the earlier radical argument rules out all rational exponents. Taking the floor of 2^k times the root therefore puts it strictly inside a cell. Strict endpoint signs imply eventual acceptance by the rounding estimate. Soundness and disjoint interiors give uniqueness. This is a completeness theorem for certificates. It does not promise that a particular bounded search will find one within a preset resource limit.

Compile ErrorBound.lean to ErrorBound.olean. Save the earlier ThresholdArithmetic block containing rational_distinct as ArithmeticLite.lean, replacing its first import line by the following imports, then compile to ArithmeticLite.olean. The proof below is Complete.lean.

```lean
import CrossLite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
```

```lean
import ErrorBound
import ArithmeticLite

namespace DyadicCheck
open Real LuriaCrossExt Filter Topology

theorem irrational_root {m n : ℕ} (hm : 0 < m) (hn : m < n) {g : ℝ}
    (hg : 0 < g) (he : psi g m = psi g n) : Irrational g := by
  rintro ⟨r,hr⟩
  subst g
  exact ThresholdArithmetic.rational_distinct m n hm hn r (Rat.cast_pos.mp hg) he

theorem disjoint {k p q : ℕ} {g : ℝ}
    (hp : g ∈ Set.Ioo (point k p) (point k (p+1)))
    (hq : g ∈ Set.Ioo (point k q) (point k (q+1))) : p = q := by
  have hmono : Monotone (point k) := fun _ _ hab =>
    div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  rcases lt_trichotomy p q with h|h|h
  · exact ((hp.2.trans_le (hmono h)).not_ge hq.1.le).elim
  · exact h
  · exact ((hq.2.trans_le (hmono h)).not_ge hp.1.le).elim

theorem exact_cell {m n : ℕ} (hm : 0 < m) (hn : m < n) {g : ℝ}
    (hg : g ∈ Set.Ioo (0:ℝ) 1) (he : psi g m = psi g n) (k : ℕ)
    (hk : 1 ≤ g * (2:ℝ)^k) :
    ∀ᶠ s : ℕ in atTop, accepts m n s k ⌊g * (2:ℝ)^k⌋₊ = true := by
  let p := ⌊g * (2:ℝ)^k⌋₊
  have hp : 0 < p := Nat.floor_pos.mpr hk
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) < n := by exact_mod_cast hn
  have hi := irrational_root hm hn hg.1 he
  have hl : (p:ℝ) ≤ g * (2:ℝ)^k := Nat.floor_le (by linarith)
  have hp' : p < 2^k := by
    have h := hl.trans_lt (mul_lt_mul_of_pos_right hg.2 (by positivity : 0 < (2:ℝ)^k))
    rw [one_mul] at h
    exact_mod_cast h
  have ht : point k p < g := by
    refine lt_of_le_of_ne ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr hl) ?_
    intro h
    apply hi
    refine ⟨(p:ℚ)/2^k,?_⟩
    push_cast
    exact h
  have hu : g < point k (p+1) := by
    unfold point
    rw [lt_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hpos : 0 < point k p := by unfold point; positivity
  apply eventually_accepts hm hn hp hp'
  · apply lt_of_le_of_ne
    · exact le_of_not_gt fun h => ht.not_ge ((smaller_index_wins hm' hn' hpos hg he).mp h).le
    · intro e
      have hh := Hval_strictMonoOn hm' hn' hpos hg.1 ht
      rw [← log_ratio hm' hn' hpos, ← log_ratio hm' hn' hg.1, he, e,
        div_self (psi_pos hpos (hm'.trans hn')).ne',
        div_self (psi_pos hg.1 (hm'.trans hn')).ne'] at hh
      exact lt_irrefl _ hh
  · exact (smaller_index_wins hm' hn' (hg.1.trans hu) hg he).mpr hu

theorem complete {m n : ℕ} (hm : 0 < m) (hn : m < n) :
    ∀ᶠ k : ℕ in atTop, ∃! p : ℕ, ∀ᶠ s : ℕ in atTop, accepts m n s k p = true := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) < n := by exact_mod_cast hn
  obtain ⟨g,hg,he,_⟩ := single_crossing hm' hn'
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop (1/g))] with k hk
  have h : 1 ≤ g*(2:ℝ)^k := by rw [mul_comm]; exact (div_le_iff₀ hg.1).mp hk
  have ha := exact_cell hm hn hg he k h
  refine ⟨_,ha,?_⟩
  intro q hq
  obtain ⟨s,hs⟩ := (ha.and hq).exists
  obtain ⟨u,hu,_,uu,_⟩ := sound hs.1
  obtain ⟨v,hv,_,vv,_⟩ := sound hs.2
  rw [← uu g hg.1 he] at hu
  rw [← vv g hg.1 he] at hv
  exact disjoint hv hu
end DyadicCheck
#print axioms DyadicCheck.irrational_root
#print axioms DyadicCheck.exact_cell
#print axioms DyadicCheck.complete
```

## Total executable solver for every requested depth

This final step removes both the requirement of guessing a cell number and the minimum depth condition. For any positive integer pair m < n and any natural k, including zero, the executable Lean function

    DyadicCheck.solve m n k

returns a natural p such that the unique positive crossing is strictly between p/2^k and (p+1)/2^k. In particular p may be zero. The width is exactly 2^(-k). The theorem DyadicCheck.correct proves this for the actual recursive function. The algorithm can be evaluated in Lean, for example with the command `#eval DyadicCheck.solve 1 2 20`, which returns 297560.

At each node the test asks for the sign at the midpoint, a positive dyadic rational. By irrational_root equality is impossible. Whichever sign holds, the bound in separate guarantees that a sufficiently large scale resolves it. Nat.find searches over successively doubled scales, using resolution as its termination proof. The starting scale is a speed heuristic. No bound on runtime is claimed. The optional bounded Python helper above remains a distinct certificate generator.

Compile Complete.lean to Complete.olean and use this block as Solver.lean.

```lean
import Complete
/-! Executable total bisection with an adaptive precision search at each midpoint. -/
namespace DyadicCheck
open LuriaCrossExt Filter Topology

def leftSign (m n s k p : ℕ) : Bool :=
  less m n (cell s m k p).1 (cell s (m+1) k p).1 (cell s n k p).1 (cell s (n+1) k p).1

theorem leftSign_ok {m n s k p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : p < 2^k)
    (h : leftSign m n s k p = true) : psi (point k p) m < psi (point k p) n :=
  less_ok (cell_ok s m hm k p hp).1 (cell_ok s (m+1) (by omega) k p hp).1
    (cell_ok s n hn k p hp).1 (cell_ok s (n+1) (by omega) k p hp).1 h

/-- Increase the exponent of the precision scale on each retry. -/
def scale (m n k r : ℕ) := 2^(k+16+4*(m.log2+n.log2)+r)

theorem sign_exists {m n k p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : p < 2^k)
    (h : psi (point k p) m < psi (point k p) n) :
    ∃ r, leftSign m n (scale m n k r) k p = true := by
  have ht : Tendsto (fun r : ℕ => (scale m n k r : ℝ)) atTop atTop := by
    have ha : Tendsto (fun r : ℕ => k+16+4*(m.log2+n.log2)+r) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    simpa [scale,Function.comp_def] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp ha
  obtain ⟨r,hr⟩ := (ht.eventually (eventually_gt_atTop
    (budget k m n (point k p) / (psi (point k p) n - psi (point k p) m)))).exists
  let s := scale m n k r
  exact ⟨r,separate (cell_tight s m hm k p hp).1 (cell_tight s (m+1) (by omega) k p hp).1
    (cell_tight s n hn k p hp).1 (cell_tight s (n+1) (by omega) k p hp).1
    ((div_lt_iff₀ (sub_pos.mpr h)).mp hr)⟩

def resolved (m n k p r : ℕ) : Bool :=
  leftSign m n (scale m n k r) k p || leftSign n m (scale m n k r) k p

theorem resolution {m n k p : ℕ} (hm : 0 < m) (hn : m < n) (hp : 0 < p) (hk : p < 2^k) :
    ∃ r, resolved m n k p r = true := by
  have hi : psi (point k p) m ≠ psi (point k p) n := by
    intro h
    have hir := irrational_root hm hn (show 0 < point k p by unfold point; positivity) h
    apply hir
    refine ⟨(p:ℚ)/2^k,?_⟩
    push_cast
    rfl
  rcases hi.lt_or_gt with h|h
  · obtain ⟨r,hr⟩ := sign_exists hm (hm.trans hn) hk h
    exact ⟨r,by simp [resolved,hr]⟩
  · obtain ⟨r,hr⟩ := sign_exists (hm.trans hn) hm hk h
    rw [show scale n m k r = scale m n k r by unfold scale; rw [Nat.add_comm n.log2 m.log2]] at hr
    exact ⟨r,by simp [resolved,hr]⟩

def test (m n k p : ℕ) : Bool :=
  if h : 0 < m ∧ m < n ∧ 0 < p ∧ p < 2^k then
    leftSign m n (scale m n k (Nat.find (resolution h.1 h.2.1 h.2.2.1 h.2.2.2))) k p
  else false

theorem test_ok {m n k p : ℕ} (hm : 0 < m) (hn : m < n) (hp : 0 < p) (hk : p < 2^k) :
    if test m n k p then psi (point k p) m < psi (point k p) n
    else psi (point k p) n < psi (point k p) m := by
  have hh := Nat.find_spec (resolution hm hn hp hk)
  rw [resolved,Bool.or_eq_true] at hh
  unfold test
  rw [dif_pos (show 0 < m ∧ m < n ∧ 0 < p ∧ p < 2^k from ⟨hm,hn,hp,hk⟩)]
  split
  next h => exact leftSign_ok hm (hm.trans hn) hk h
  next h => exact leftSign_ok (hm.trans hn) hm hk (hh.resolve_left h)

def solve (m n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let a := 2 * solve m n k
    if test m n (k+1) (a+1) then a+1 else a

theorem solve_lt (m n k : ℕ) : solve m n k < 2^k := by
  induction k with
  | zero => simp [solve]
  | succ k ih =>
    rw [solve, pow_succ]
    split <;> omega


theorem contains {m n : ℕ} (hm : 0 < m) (hn : m < n) {g : ℝ}
    (hg : g ∈ Set.Ioo (0:ℝ) 1) (he : psi g m = psi g n) (k : ℕ) :
    point k (solve m n k) < g ∧ g < point k (solve m n k+1) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => simpa [solve,point] using hg
  | succ k ih =>
    let q := solve m n k
    have hq := solve_lt m n k
    have hp : 0 < 2*q+1 := Nat.succ_pos _
    have hk : 2*q+1 < 2^(k+1) := by rw [pow_succ]; unfold q; omega
    have htest := test_ok hm hn hp hk
    have pos : 0 < point (k+1) (2*q+1) := by unfold point; positivity
    have even (a : ℕ) : point (k+1) (2*a) = point k a := by
      unfold point
      push_cast
      rw [pow_succ]
      ring
    have odd : point (k+1) (2*q+1+1) = point k (q+1) := by
      rw [show 2*q+1+1=2*(q+1) by omega, even]
    rw [solve]
    by_cases ht : test m n (k+1) (2*q+1) = true
    · rw [if_pos ht] at htest ⊢
      rw [odd]
      refine ⟨?_,ih.2⟩
      rcases lt_trichotomy (point (k+1) (2*q+1)) g with h|h|h
      · exact h
      · rw [h,he] at htest
        exact (lt_irrefl _ htest).elim
      · exact (htest.not_ge ((smaller_index_wins hm' hn' pos hg he).mpr h).le).elim
    · rw [if_neg ht] at htest ⊢
      rw [even]
      exact ⟨ih.1,(smaller_index_wins hm' hn' pos hg he).mp htest⟩

theorem correct {m n : ℕ} (hm : 0 < m) (hn : m < n) (k : ℕ) :
    ∃ g : ℝ, 0 < g ∧ psi g m = psi g n ∧
      (∀ t : ℝ, 0 < t → psi t m = psi t n → t = g) ∧
      point k (solve m n k) < g ∧ g < point k (solve m n k+1) ∧
      point k (solve m n k+1) - point k (solve m n k) = 1/(2:ℝ)^k := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) < n := by exact_mod_cast hn
  obtain ⟨g,hg,he,_⟩ := single_crossing hm' hn'
  obtain ⟨hl,hu⟩ := contains hm hn hg he k
  refine ⟨g,hg.1,he,?_,hl,hu,?_⟩
  · intro t ht htie
    apply (Hval_strictMonoOn hm' hn').injOn ht hg.1
    rw [← log_ratio hm' hn' ht, ← log_ratio hm' hn' hg.1,htie,he,
      div_self (psi_pos ht (hm'.trans hn')).ne',div_self (psi_pos hg.1 (hm'.trans hn')).ne']
  · unfold point
    push_cast
    ring

end DyadicCheck
#print axioms DyadicCheck.test_ok
#print axioms DyadicCheck.correct
```

## A short bracket for locating the mode

For any real m>0 the positive crossing of m and m+1 satisfies

    1/(2(m+1)) < g < 1/(2m).

This weaker consequence of the more precise integer estimates in #392 also works at noninteger arguments. The following direct proof uses the chord inequality in ConvexLite and the upper bound from #794. It avoids series expansions.

Write F(x) = x log(1+1/x). Its logarithmic derivative lies strictly between (1/x - 1/(x+1))/2 and 1/(x(2x+1)). The inequalities follow from the usual lower and upper rational estimates for log(1+1/x) proved below. Applying monotonicity on [m,n] yields U-L < 2D and 4mD < U+L. At n=m+1, the strict decrease of (2x+1) log(1+1/x) gives (2m+3)L < (2m+1)U, so D/(D+L) exceeds 1/(2(m+1)). The upper inequality follows directly from 2D/(L+U).

Consequently the adjacent integer cutoffs separate the peaks into a pair of candidates near 1/(2g). Save this block as HalfIndex.lean after compiling ConvexLite.lean.

```lean
import ConvexLite
namespace HalfIndex
open LuriaCrossExt CrossingBounds Real Set
noncomputable section

theorem log_lower {x : ℝ} (hx : 0 < x) :
    2/(2*x+1) < log (1+1/x) := by
  let f := fun u : ℝ => log (1+u) - 2*u/(2+u)
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f
      (u^2/((1+u)*(2+u)^2)) u := by
    have i := hasDerivAt_id' u
    apply HasDerivAt.congr_deriv (((i.const_add 1).log (by positivity : (1:ℝ)+u ≠ 0)).sub
      ((i.const_mul 2).div (i.const_add 2) (by positivity : (2:ℝ)+u ≠ 0)))
    field_simp
    ring
  have hi : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Ici,mem_Ioi] at hu
    rw [(hd u hu.le).deriv]
    positivity
  have h := hi (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity : (0:ℝ) ≤ 1/x)) (by positivity)
  have h0 : f 0 = 0 := by norm_num [f]
  rw [h0] at h
  unfold f at h
  rw [sub_pos,show 2*(1/x)/(2+1/x)=2/(2*x+1) by field_simp] at h
  exact h

theorem log_upper {x : ℝ} (hx : 0 < x) :
    log (1+1/x) < (2*x+1)/(2*x*(x+1)) := by
  have hh : 0 < log (1+1/x) := log_pos (by linarith [one_div_pos.mpr hx])
  have h := Real.self_lt_sinh_iff.mpr hh
  rw [sinh_eq,exp_neg,exp_log (by positivity)] at h
  apply h.trans_eq
  field_simp
  ring

theorem a_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt aVal (-(1/(x*(x+1)))) x := by
  have h := ((hasDerivAt_inv hx.ne').const_add (1:ℝ)).log (by positivity : 1+x⁻¹ ≠ 0)
  unfold aVal
  simp only [one_div]
  apply HasDerivAt.congr_deriv h
  field_simp

def rate (x : ℝ) := (aVal x - 1/(x+1))/(x*aVal x)

theorem fnpos {x : ℝ} (hx : 0 < x) : 0 < Fnval x := mul_pos hx (aVal_pos hx)

theorem fn_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => log (Fnval u)) (rate x) x :=
  (hasDerivAt_Fnval x hx).log (fnpos hx).ne'

theorem rate_lower {x : ℝ} (hx : 0 < x) :
    1/x - 1/(x+1) < 2*rate x := by
  have ha := aVal_pos hx
  have ht : 2/(2*x+1) < aVal x := log_lower hx
  unfold rate
  field_simp at ht ⊢
  nlinarith only [ht]

theorem rate_upper {x : ℝ} (hx : 0 < x) :
    rate x < 1/(x*(2*x+1)) := by
  have ha := aVal_pos hx
  have ht : aVal x < (2*x+1)/(2*x*(x+1)) := log_upper hx
  unfold rate
  field_simp at ht ⊢
  nlinarith only [ht]

theorem D_eq {m n : ℝ} (hm : 0 < m) (hn : m < n) :
    DVal m n = log (Fnval n) - log (Fnval m) :=
  Real.log_div (fnpos (hm.trans hn)).ne' (fnpos hm).ne'

theorem lower_D {m n : ℝ} (hm : 0 < m) (hn : m < n) :
    UVal m n - LVal m n < 2*DVal m n := by
  let f := fun x => 2*log (Fnval x) - log x + log (x+1)
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (2*rate x - 1/x + 1/(x+1)) x := by
    have h := hasDerivAt_id' x
    exact (((fn_deriv hx).const_mul 2).sub (h.log hx.ne')).add
      ((h.add_const 1).log (by positivity : x+1 ≠ 0))
  have hi : StrictMonoOn f (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(hd x hp).deriv]
    linarith only [rate_lower hp]
  have hs := hi hm (hm.trans hn) hn
  unfold f at hs
  unfold UVal LVal
  rw [D_eq hm hn,log_div (hm.trans hn).ne' hm.ne',log_div (by linarith) (by positivity)]
  linarith only [hs]

theorem upper_D {m n : ℝ} (hm : 0 < m) (hn : m < n) :
    4*m*DVal m n < UVal m n + LVal m n := by
  let f := fun x => 4*m*log (Fnval x) - log x - log (x+1)
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (4*m*rate x - 1/x - 1/(x+1)) x := by
    have h := hasDerivAt_id' x
    exact (((fn_deriv hx).const_mul (4*m)).sub (h.log hx.ne')).sub
      ((h.add_const 1).log (by positivity : x+1 ≠ 0))
  have hi : StrictAntiOn f (Ici m) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x hx =>
      (hd x (hm.trans_le hx)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    have hp := hm.trans hx
    rw [(hd x hp).deriv]
    have he : 4*m*rate x < 1/x + 1/(x+1) := by
      calc
        _ < 4*m*(1/(x*(2*x+1))) := mul_lt_mul_of_pos_left (rate_upper hp) (by positivity)
        _ ≤ 4*x*(1/(x*(2*x+1))) := by gcongr
        _ < _ := by field_simp; nlinarith
    linarith only [he]
  have hs := hi (mem_Ici.mpr le_rfl) (mem_Ici.mpr hn.le) hn
  unfold f at hs
  unfold UVal LVal
  rw [D_eq hm hn,log_div (hm.trans hn).ne' hm.ne',log_div (by linarith) (by positivity)]
  linarith only [hs]

theorem weighted_log_strict :
    StrictAntiOn (fun x => (2*x+1)*aVal x) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => (2*t+1)*aVal t)
      (2*aVal x - (2*x+1)/(x*(x+1))) x := by
    apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).const_mul 2).add_const 1).mul (a_deriv hx))
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hd x hp).deriv]
  have ht : aVal x < (2*x+1)/(2*x*(x+1)) := log_upper hp
  field_simp at ht ⊢
  linarith only [ht]

theorem root_bounds {m g : ℝ} (hm : 0 < m) (hg : g ∈ Ioo (0:ℝ) 1)
    (he : psi g m = psi g (m+1)) :
    1/(2*(m+1)) < g ∧ g < 1/(2*m) := by
  have hn := lt_add_one m
  have hL := LVal_pos hm hn
  have hU := UVal_pos hm hn
  have hD := DVal_pos hm hn
  constructor
  · refine lt_trans ?_ (chord hm hn hg he)
    have hh := weighted_log_strict hm (hm.trans hn) hn
    have hu : aVal m = UVal m (m+1) := by
      unfold aVal UVal
      rw [add_div, div_self hm.ne']
    have hl : aVal (m+1) = LVal m (m+1) := by
      unfold aVal LVal
      rw [add_div (m+1) 1, div_self (by positivity : m+1 ≠ 0)]
    dsimp only at hh
    rw [hu,hl] at hh
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hh,mul_lt_mul_of_pos_left (lower_D hm hn) (by positivity : 0 < 2*m+1)]
  · obtain ⟨r,hr,_,hu,_,hb⟩ := single_crossing hm hn
    rw [hu g hg he]
    refine hb.trans ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [upper_D hm hn]

theorem gamma_bracket (i : ℕ) :
    1/(2*((i:ℝ)+2)) < gamma i ∧ gamma i < 1/(2*((i:ℝ)+1)) := by
  have hm : (0:ℝ) < i+1 := by positivity
  have hn : (i:ℝ)+1 < i+2 := by linarith
  obtain ⟨r,hr,he,_⟩ := single_crossing hm hn
  have eq : r = gamma i := (Classical.choose_spec (gamma_i_unique i)).2 _ ⟨hr.1,he⟩
  rw [← eq]
  have h := root_bounds hm hr (by rw [show (i:ℝ)+1+1=i+2 by ring];exact he)
  rwa [show (i:ℝ)+1+1=i+2 by ring] at h

#print axioms HalfIndex.gamma_bracket
end
end HalfIndex
```

## An executable exact mode for any positive rational exponent

RationalPeak.peak takes a positive rational r and returns the unique positive integer maximizing the original sequence. The Lean theorem RationalPeak.unique_peak gives strict comparison against every other positive integer. This implements a variant of the two-candidate strategy of @dhirabhishek in #392 using the bracket above, a different starting integer, and adaptive separation by dyadic bisection.

Set a = max(1, floor(1/(2r))). The adjacent cutoff bounds place the maximizing argument in {a,a+1}. Compare r with the crossing for a and a+1 by computing successively finer dyadic enclosures. That crossing is irrational, so the comparison terminates. If r is below the crossing return a+1. Otherwise return a. The number of distinct adjacent pairs tested is one. The required precision depends on the input, and this implementation prioritizes the proof over speed.

The Lean evaluations of peak at 2837755261699677/10^16 and 2837755261699678/10^16 return 2 and 1, respectively. These are the two inputs from #392.

Compile the Solver and HalfIndex files first. Use the earlier CrossingOrder block with its import changed from CrossBase to CrossLite and save it as OrderLite.lean. Then use GridMode with its import changed from CrossingOrder to OrderLite and save it as GridLite.lean. Compile both in order before compiling the following RationalPeak.lean. This keeps a single copy of the #794 definitions in the import graph.

```lean
import Solver
import HalfIndex
import GridLite
/-! Computing the integer maximizer at any positive rational exponent. -/
namespace RationalPeak
open Filter LuriaCrossExt DyadicCheck CrossingOrder HalfIndex

def base (r : ℚ) : ℕ := max 1 ⌊1/(2*r)⌋₊

def lo (m n k : ℕ) := (solve m n k : ℚ)/2^k
def hi (m n k : ℕ) := ((solve m n k:ℚ)+1)/2^k

theorem bounds {m n : ℕ} (hm : 0 < m) (hn : m < n)
    {g : ℝ} (hg : g ∈ Set.Ioo (0:ℝ) 1) (he : psi g m = psi g n) (k : ℕ) :
    (lo m n k : ℝ) < g ∧ g < (hi m n k : ℝ) ∧
    (hi m n k : ℝ) - lo m n k = 1 / (2:ℝ)^k := by
  obtain ⟨hl,hu⟩ := contains hm hn hg he k
  unfold lo hi
  unfold point at hl hu
  push_cast at hl hu ⊢
  exact ⟨hl,hu,by ring⟩

def outside (m n : ℕ) (r : ℚ) (k : ℕ) := r ≤ lo m n k ∨ hi m n k ≤ r

instance (m n k : ℕ) (r : ℚ) : Decidable (outside m n r k) := by
  unfold outside
  infer_instance

theorem separates {m n : ℕ} (hm : 0 < m) (hn : m < n) (r : ℚ) :
    ∃ k, outside m n r k := by
  obtain ⟨g,hg,he,_⟩ := single_crossing (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast hn : (m:ℝ) < n)
  have hne : (r:ℝ) ≠ g := fun h => irrational_root hm hn hg.1 he ⟨r,h⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne))
    (by norm_num : (1:ℝ)/2 < 1)
  rw [div_pow,one_pow] at hk
  obtain ⟨hl,hu,hw⟩ := bounds hm hn hg he k
  refine ⟨k,?_⟩
  unfold outside
  by_contra! h
  have h1 : (lo m n k:ℝ) < r := by exact_mod_cast h.1
  have h2 : (r:ℝ) < hi m n k := by exact_mod_cast h.2
  exact hk.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

def right (m n : ℕ) (r : ℚ) : Bool :=
  if h : 0 < m ∧ m < n then
    decide (r ≤ lo m n (Nat.find (separates h.1 h.2 r)))
  else false

theorem right_iff {m n : ℕ} (hm : 0 < m) (hn : m < n) (r : ℚ)
    {g : ℝ} (hg : g ∈ Set.Ioo (0:ℝ) 1) (he : psi g m = psi g n) :
    right m n r = true ↔ (r:ℝ) < g := by
  unfold right
  rw [dif_pos (show 0 < m ∧ m < n from ⟨hm,hn⟩),decide_eq_true_eq]
  let k := Nat.find (separates hm hn r)
  have hs : outside m n r k := Nat.find_spec (separates hm hn r)
  have h := bounds hm hn hg he k
  constructor
  · intro hr
    exact (show (r:ℝ) ≤ lo m n k by exact_mod_cast hr).trans_lt h.1
  intro hr
  exact hs.resolve_right fun hh => hr.not_ge
    (h.2.1.le.trans (show (hi m n k:ℝ) ≤ r by exact_mod_cast hh))

def peak (r : ℚ) : ℕ :=
  let a := base r
  if right a (a+1) r then a+1 else a

noncomputable def integers : Grid where
  x i := (i:ℝ)+1
  pos i := by positivity
  inc := by intro i j hij; exact add_lt_add_left (by exact_mod_cast hij) _
  away := tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem cut_gamma (i : ℕ) : integers.cut i = gamma i := by
  rw [gamma_eq]
  unfold Grid.cut
  simp only [integers,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]

theorem base_bounds {r : ℚ} (hr : 0 < r) :
    1 ≤ base r ∧ 1/(2*(r:ℝ)) < (base r:ℝ)+1 ∧
    (1 < base r → (base r:ℝ) ≤ 1/(2*(r:ℝ))) := by
  have h0 : 0 < 1/(2*r) := by positivity
  have hh : 1/(2*r) < (base r:ℚ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left
      (Nat.cast_le.mpr (le_max_right 1 _)) _)
  refine ⟨le_max_left ..,by exact_mod_cast hh,?_⟩
  intro hb
  have ha : base r = ⌊1/(2*r)⌋₊ := by unfold base at *;omega
  rw [ha]
  exact_mod_cast Nat.floor_le h0.le


theorem first_range {r : ℚ} (hr : 0 < r) :
    let i := integers.first r (Rat.cast_pos.mpr hr)
    base r ≤ i+1 ∧ i ≤ base r := by
  let i := integers.first r (Rat.cast_pos.mpr hr)
  obtain ⟨ha,hl,hu⟩ := base_bounds hr
  have hp : (0:ℝ) < r := Rat.cast_pos.mpr hr
  constructor
  · change base r ≤ i+1
    by_contra! h
    have hh : i+2 ≤ base r := h
    have hx : (i:ℝ)+2 ≤ base r := by exact_mod_cast hh
    have hz := hx.trans (hu (by omega))
    rw [le_div_iff₀ (by positivity)] at hz
    have hf : integers.cut i ≤ r := integers.first_spec hp
    rw [cut_gamma] at hf
    have hg := (gamma_bracket i).1.trans_le hf
    rw [div_lt_iff₀ (by positivity)] at hg
    linarith only [hg,hz]
  · rw [integers.first_le_iff,cut_gamma]
    apply le_of_lt
    refine (gamma_bracket _).2.trans ?_
    rw [div_lt_iff₀ (by positivity)] at hl ⊢
    linarith only [hl]

theorem index_eq {r : ℚ} (hr : 0 < r) :
    peak r = integers.first r (Rat.cast_pos.mpr hr) + 1 := by
  let a := base r
  have ha : 1 ≤ a := (base_bounds hr).1
  let i := integers.first r (Rat.cast_pos.mpr hr)
  obtain ⟨hl,hu⟩ := first_range hr
  change a ≤ i+1 at hl
  change i ≤ a at hu
  have eq : integers.x (a-1) = (a:ℝ) := by
    change ((a-1:ℕ):ℝ)+1=a
    rw [Nat.cast_sub ha,Nat.cast_one,sub_add_cancel]
  have eq' : integers.x (a-1+1) = ((a+1:ℕ):ℝ) := by
    rw [Nat.sub_add_cancel ha]
    simp [integers]
  have he := integers.cut_tie (a-1)
  rw [eq,eq'] at he
  have hg : integers.cut (a-1) ∈ Set.Ioo (0:ℝ) 1 :=
    (spec (integers.pos _) (integers.inc (Nat.lt_succ_self _))).1
  have htest := right_iff ha (Nat.lt_succ_self a) r hg he
  have hfirst : i ≤ a-1 ↔ integers.cut (a-1) ≤ r :=
    integers.first_le_iff (Rat.cast_pos.mpr hr) _
  change (if right a (a+1) r then a+1 else a) = i+1
  split
  next h =>
    have hh := mt hfirst.mp (htest.mp h).not_ge
    omega
  next h =>
    have hh := hfirst.mpr (le_of_not_gt (mt htest.mpr h))
    omega

theorem unique_peak {r : ℚ} (hr : 0 < r) :
    1 ≤ peak r ∧ ∀ n : ℕ, 1 ≤ n → n ≠ peak r →
      psi r n < psi r (peak r) := by
  have hp : (0:ℝ) < r := Rat.cast_pos.mpr hr
  let i := integers.first r hp
  have he : peak r = i+1 := index_eq hr
  have top : ∀ k, psi r (integers.x k) ≤ psi r (integers.x i) :=
    (integers.maximizers hp i).mpr (Or.inl rfl)
  have ha : 1 ≤ peak r := by omega
  refine ⟨ha,?_⟩
  intro n hn hne
  have hh := top (n-1)
  have h1 : integers.x (n-1) = n := by
    change ((n-1:ℕ):ℝ)+1=n
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
  have h2 : integers.x i = (peak r:ℝ) := by rw [he];simp [integers]
  rw [h1,h2] at hh
  refine lt_of_le_of_ne hh ?_
  rcases lt_or_gt_of_ne hne with h|h
  · exact ThresholdArithmetic.rational_distinct n (peak r) hn h r hr
  · exact (ThresholdArithmetic.rational_distinct (peak r) n ha h r hr).symm

end RationalPeak
#print axioms RationalPeak.right_iff
#print axioms RationalPeak.index_eq
#print axioms RationalPeak.unique_peak
```

## Direct comparison near the input

FastPeak.lean implements the same mode rule without computing all intervening bits of the crossing. At precision k, consider the cell containing the rational r. Compare only its two endpoints to the crossing using the certified dyadic sign test, with the trivial outcomes at zero and at or beyond one. If the two answers agree, monotonicity fixes the answer for r. Otherwise double the depth and repeat, starting at eight bits. The distance between r and the irrational crossing is positive, so eventually the cell is too small to contain both. This proves termination. The exact variable-precision tests still use no approximation of the logarithm.

The theorem fastPeak_correct verifies this implementation for every positive rational input. Separate Lean evaluations returned 2 and 1 on the close pair from #392, 10^60 at 1/(2 × 10^60), and 10^60 + 1 at 1/(2 × 10^60 + 2). They also returned 2 and 1 at the two endpoints of the narrow first-threshold bracket above. Compile RationalPeak.lean to RationalPeak.olean before running this block.

```lean
import RationalPeak
namespace RationalPeak
open LuriaCrossExt DyadicCheck

/-- Include the two trivial branches at zero and at or beyond one. -/
def before (m n k p : ℕ) := decide (p = 0) || test m n k p

theorem before_iff {m n : ℕ} (hm : 0 < m) (hn : m < n)
    {g : ℝ} (hg : g ∈ Set.Ioo (0:ℝ) 1) (he : psi g m = psi g n) (k p : ℕ) :
    before m n k p = true ↔ point k p < g := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) < n := by exact_mod_cast hn
  by_cases hp : p = 0
  · simp [before,hp,point,hg.1]
  simp only [before,Bool.or_eq_true,decide_eq_true_eq,hp,false_or]
  by_cases hk : p < 2^k
  · have h := test_ok hm hn (Nat.pos_of_ne_zero hp) hk
    have ht : 0 < point k p := by unfold point;positivity
    split at h
    next ht' =>
      refine iff_of_true ht' ?_
      rcases lt_trichotomy (point k p) g with h'|h'|h'
      · exact h'
      · rw [h',he] at h
        exact (lt_irrefl _ h).elim
      · exact (h.not_ge ((smaller_index_wins hm' hn' ht hg he).mpr h').le).elim
    next ht' =>
      exact iff_of_false ht' ((smaller_index_wins hm' hn' ht hg he).mp h).not_gt
  · have hl : 1 ≤ point k p := by
      unfold point
      exact (one_le_div (by positivity)).mpr (by exact_mod_cast le_of_not_gt hk)
    exact iff_of_false (by simp [test,hk]) (hg.2.trans_le hl).not_gt

def bin (r : ℚ) (k : ℕ) := ⌊r*2^k⌋₊
def depth (j : ℕ) := 8*2^j

def agreed (m n : ℕ) (r : ℚ) (j : ℕ) : Bool :=
  let k := depth j
  before m n k (bin r k) == before m n k (bin r k+1)

theorem encloses {r : ℚ} (hr : 0 < r) (k : ℕ) :
    point k (bin r k) ≤ r ∧ (r:ℝ) < point k (bin r k + 1) ∧
    point k (bin r k + 1) - point k (bin r k) = (1/2:ℝ)^k := by
  unfold point bin
  constructor
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.floor_le (show (0:ℚ) ≤ r*2^k by positivity))
  constructor
  · rw [lt_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    exact_mod_cast Nat.lt_floor_add_one (r*2^k)
  · push_cast
    rw [div_pow,one_pow]
    ring

theorem agree_exists {m n : ℕ} (hm : 0 < m) (hn : m < n) {r : ℚ} (hr : 0 < r) :
    ∃ j, agreed m n r j = true := by
  obtain ⟨g,hg,he,_⟩ := single_crossing (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast hn : (m:ℝ) < n)
  have hne : (r:ℝ) ≠ g := fun h => irrational_root hm hn hg.1 he ⟨r,h⟩
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne))
    (by norm_num : (1:ℝ)/2 < 1)
  have hd : j ≤ depth j := by
    unfold depth
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  have h := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hd) hj
  obtain ⟨hl,hu,hw⟩ := encloses hr (depth j)
  refine ⟨j,?_⟩
  simp only [agreed,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  rw [before_iff hm hn hg he,before_iff hm hn hg he]
  rcases hne.lt_or_gt with lt|gt
  · rw [abs_of_neg (sub_neg.mpr lt)] at h
    exact iff_of_true (hl.trans_lt lt) (by linarith)
  · rw [abs_of_pos (sub_pos.mpr gt)] at h
    exact iff_of_false (not_lt.mpr (by linarith)) (gt.trans hu).not_gt

def fastRight (m n : ℕ) (r : ℚ) : Bool :=
  if h : 0 < m ∧ m < n ∧ 0 < r then
    let k := depth (Nat.find (agree_exists h.1 h.2.1 h.2.2))
    before m n k (bin r k)
  else false

theorem fastRight_eq {m n : ℕ} (hm : 0 < m) (hn : m < n) {r : ℚ} (hr : 0 < r) :
    fastRight m n r = right m n r := by
  obtain ⟨g,hg,he,_⟩ := single_crossing (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast hn : (m:ℝ) < n)
  let j := Nat.find (agree_exists hm hn hr)
  let k := depth j
  have hs : agreed m n r j = true := Nat.find_spec (agree_exists hm hn hr)
  have ha : before m n k (bin r k) = before m n k (bin r k+1) := by
    simpa only [agreed,beq_iff_eq] using hs
  obtain ⟨hl,hu,_⟩ := encloses hr k
  unfold fastRight
  rw [dif_pos (show 0 < m ∧ m < n ∧ 0 < r from ⟨hm,hn,hr⟩)]
  change before m n k (bin r k) = right m n r
  apply Bool.eq_iff_iff.mpr
  rw [right_iff hm hn r hg he]
  constructor
  · rw [ha,before_iff hm hn hg he]
    exact fun h => hu.trans h
  · rw [before_iff hm hn hg he]
    exact fun h => hl.trans_lt h

def fastPeak (r : ℚ) : ℕ :=
  let a := base r
  if fastRight a (a+1) r then a+1 else a

theorem fastPeak_correct {r : ℚ} (hr : 0 < r) :
    1 ≤ fastPeak r ∧ ∀ n : ℕ, 1 ≤ n → n ≠ fastPeak r →
      psi r n < psi r (fastPeak r) := by
  have hh : fastPeak r = peak r := by
    unfold fastPeak peak
    simp only [fastRight_eq (base_bounds hr).1 (Nat.lt_succ_self (base r)) hr]
  rw [hh]
  exact unique_peak hr

end RationalPeak
#print axioms RationalPeak.fastPeak_correct
```
