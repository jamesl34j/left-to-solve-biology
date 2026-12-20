# Random-Edge on acyclic unique-sink cubes

For a vertex v of an acyclic unique-sink orientation of an n-cube, let E(v) be the expected number of steps to the sink when each step chooses a uniformly random outgoing edge. Here is my **computer-assisted estimate**, conditional on the cited mathematical inputs and the finite computations below.

| Starting condition | Bound for every n |
|---|---:|
| Any vertex | E(v) ≤ 1.5795^n |
| Exactly one outgoing edge | E(v) ≤ 1.50415^n |

The main comparison gives 1.5797 for arbitrary starts. The final refinement of the six- and seven-dimensional estimates lowers this to 1.5795 without changing the forced-start estimate. The bounds are exponential. The subexponential question remains open. All results concern the abstract walk in [statement proposal #12](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/12).

This is an addendum to [the complete earlier argument at 1009c13d](https://github.com/jamesl34j/left-to-solve-biology/blob/1009c13ddedfaca7646a6460e5ad923438a83fad/notes/random-edge-auso-semismooth-fitness-landscape/jamesl34j-1.md). I call that revision Note26 below. Use its equations (I)–(VIII), notation, baseline estimates and proofs except where the following sections replace them. The earlier estimates were 1.583 and 1.5054. The new work changes the stopping tests, retains the pivot bit in the information estimate, and takes advantage of the fees already excluded by the starting vertices. It also uses the two consecutive vertices and square estimate from [@sturdy4days, desk #15048](https://github.com/sturdy4days/left-to-solve-biology/blob/9df6d88750f3b58cfb81ece437b95d012612c40c/notes/random-edge-auso-semismooth-fitness-landscape/sturdy4days-1.md).

The main checks to review are the symmetry rule and cached candidates in the search, the pivot cancellation, and the time-dependent correction from the omitted fees. Two traversal implementations agree at each depth. They use the same mathematical coverage argument. The complete claim above needs independent review.

## What Lean checks

The self-contained proof in the review queue uses the coordinate-based statement from [#12 at 60baa706](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/12). Check that its statement has SHA256 `b64c9073d6a6f8601ecc3777f06af1811ebd7fd5f85205df8e1e33dde4618e50`. Place the candidate at `proofs/random-edge-auso-semismooth-fitness-landscape.lean` alongside this statement in the biology repository, and run its guard with the pinned toolchain.

[Candidate #15862](https://github.com/jamesl34j/left-to-solve-biology/blob/649c5b72c53ee78f9d8ab9efeea4c1147f435cd6/proofs/random-edge-auso-semismooth-fitness-landscape.lean) proves **1.62852^n** at every start and **1.54606^n** at a start with one outgoing edge. Its proof file has SHA256 `74f6ea942d1c21a08a1a24879a309cf89cc5d98de19cd78c34d29f50cc537079`. The guard accepted this exact statement and reported only propext, Classical.choice and Quot.sound. This proof is independent of the numerical entropy estimates in the rest of the note.

The argument refines [@0thomas's proof integrated in #696](https://github.com/jamesl34j/left-to-solve-biology/commit/c59640d211d71932fbd96822e80d63965bf91533) and [the first version of this argument](https://github.com/jamesl34j/left-to-solve-biology/commit/bb169d5e28128883e7969d7385946bf3379a3333) from #15859. In a topological sweep the mass at a vertex consists of its original share plus contributions arriving along previously processed incoming edges. EarlyFlow.incoming_count bounds their number. If an early vertex has outdegree f, every strict superset of its outmap occurs earlier. EarlyFlow.near_top counts these supersets to obtain f ≥ n−2 during the steps we use. EarlyFlow.first_sibling also gives f = n−1 for an immediate successor while the required outmaps of size n−1 are still present.

EarlyFlow.key_after keeps a lower bound on each remaining family size. On the first step every family still has at least d−1 members, where d is the initial outdegree. If this step removes a vertex outside the original set of successors, the smallest original family cannot shrink. This improves the available adjustment in the next step. The first contribution to a vertex outside the original successors comes along just one edge. The proof uses this sharper bound before switching to a bound from all possible incoming edges.

The following are the six cases requiring extra savings. EarlyFlow.purse specifies the target still to be collected at each step depending on whether the relevant outmaps are protected. EarlyFlow.charge uses exact arithmetic on the resulting mass intervals, with a completed square when the endpoint alone is insufficient. EarlyFlow.earlyR adds up the estimates. Outside these cases the original form of the comparison with updated prices suffices.

| n | d | Transfers after the first successor | Total saving used |
|---:|---:|---:|---:|
| 5 | 4 | 2 | .053 |
| 6 | 4 | 2 | .030 |
| 6 | 5 | 4 | .064 |
| 8 | 6 | 2 | .044 |
| 8 | 7 | 4 | .060 |
| 8 | 8 | 2 | .015 |

For [statement proposal #1166](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1166) at 4bf920eb, [the alternate proof](https://github.com/jamesl34j/left-to-solve-biology/blob/ae7eb930440bd116e5ba3763856f3de35a2ec604/proofs/random-edge-auso-semismooth-fitness-landscape.lean) transfers the same uniform estimate through RelTransfer.sameWalk to the relation model and its supremum. The two proposals use different representations of the same walk. Both candidates are available for independent verification by a different contributor. Only one proof file is needed for the statement ultimately selected.

## Terminal rows

As in [the preceding notation](https://github.com/jamesl34j/left-to-solve-biology/blob/1009c13ddedfaca7646a6460e5ad923438a83fad/notes/random-edge-auso-semismooth-fitness-landscape/jamesl34j-1.md#terminal-rows-and-notation), Q bounds the excess of the potential over accumulated fees at the stopping suffix. The following counts include one copy of the common prefix when a traversal is split across workers. The rows in dimensions six and nine are reused from Note26. The dimension-five bound 9.698 also comes from that revision.

| Dimension | Q | Visits in each traversal | Greatest suffix size |
|---:|---:|---:|---:|
| 6 | −1.59 | 1,467,797,461 | 28 |
| 7 | −1.91 | 36,886,864,728 | 34 |
| 8 | −1.675 | 5,879,357,062 | 30 |
| 9 | −1.36 | 493,247,259 | 25 |
| 10 | −.85 | 6,203,692 | 21 |

For the seven-dimensional search, the traversal checks a peak of at most 39. The small-dimension proof uses the cap on the potential from FinalPeaks27.py, based on the suffix size and its fees. It needs no assumption that 39 is below the target. The same distinction applies in dimension eight.

## Faster terminal traversal in dimensions seven and eight

We use the integer potential test of Suffix21.c at Q = −1.91000 for n=7 and Q = −1.67500 for n=8. The respective suffix searches are Deep27Suffix.c and Twin27.c. Their separate replays are Deep27Replay.c and Mirror27.c. We describe each pair by the n=8 filenames below. The ordering key is still (outdegree, Hamming weight, binary label). After translating the sink to zero, take a lexicographically least sequence of keys over coordinate permutations and reverse topological orders. Each insertion x has a nonempty set D of directions toward occupied neighbors, exactly its outmap. At most one new bit can occur since x has an occupied neighbor. New bits appear in increasing order, since interchanging the first one out of order with a smaller unused bit would improve the sequence. The face of x spanned by D is occupied except for x, since x is its unique source. No occupied label agrees with x on all D bits, since x is the sink of the complementary face and the occupied set is closed. Every key after the last occupied neighbor must be smaller than x’s key. Otherwise move x to just before a larger key in that interval.

**Additional symmetry.** Suppose bits i < j each occur in exactly one occupied label, respectively p + 2^i and p + 2^j, with both bits clear in p. Then x cannot have bit j set and i clear. Indeed each exceptional label has only p as an occupied neighbor, since all other neighbors would also contain its exceptional bit. Both point to p, which was occupied at the first use of each bit. Swapping i and j therefore preserves the occupied directed graph. Transport the whole orientation and order by this swap, then restore the occupied labels to their original order. This is possible since the graph there is unchanged and the set remains closed. The next key now has unchanged outdegree and weight but a smaller label, a contradiction. Twin27.c tracks bits occurring exactly once and the parent at their first use. Mirror27.c keeps a bitset of positions for each bit and compares the unique labels directly. This test rejects a choice only at the current step.

**Candidate list in Twin27.c.** Store the admissible candidates of degree at least two before the additional symmetry test. On adding A, rebuild the candidates adjacent to A using their full outgoing faces and the agreement test. The key test is automatic since A is their last neighbor. For nonneighbors the occupied-neighbor set is unchanged, so the outmap, key and rounded expectation are unchanged. Retain previous candidates if the key exceeds A’s and A does not agree on all their outgoing bits. The full face was already present, and A is the only new key to check. Conversely, for an actual next choice x not adjacent to A, its entire outgoing face except x was already present before A. Every vertex there is reached from x via an occupied neighbor, and those neighbors were already occupied before A. Thus the list never misses the next choice of a minimizing order. The symmetry test is deliberately omitted when building this list because a symmetry can disappear at a subsequent insertion.

A degree-one candidate must use a new bit. If its direction had appeared already, occupied labels would include both values and the agreement test would fail. The parent can be any occupied vertex up to the key test. Scan backward through possible parents, including the first vertex of degree at least two encountered, and stop there. Every earlier parent would leave a larger intervening key. The remaining checks and numerical bounds are as in Suffix21.c. Mirror27.c uses the alternative search and enclosures of Replay21.c, recomputing candidate tests directly.

## Integer check used by the two traversals

Here is a check on how the earlier Suffix21 enclosures carry over. Write S=10¹⁰, A=10⁹ and U=2²⁰. The integer e is obtained by adding A to an upward-rounded mean of earlier integer values. At depth h its associated expectation satisfies (e−h)/A ≤ E ≤ e/A by induction. This also holds for a cached candidate because the cache keeps it only while the neighboring set is unchanged.

The logarithm table uses the first 18 odd powers through degree 35. For the reduced argument the series ratio lies in [0,1/3]. The initial scaled ratio loses less than one unit and each recurrent power loses less than two, since the error is bounded by the preceding error divided by nine plus 2/3+1. Each summand loses fewer than five units and the omitted tail costs less than one. Thus 100 units suffice for the reduced logarithm. The grid truncation adds at most S/2¹⁹. Subtracting the value at U cancels exactly 20 copies of the same lower bound for log 2. For every integer mass b≥U used by the programs, the resulting integer ℓ gives

    ℓ ≤ S log(b/U) ≤ ℓ + ERR,    ERR = 6401 + floor(S/2¹⁹).

For each nonsink mass b the integer checks imply E log 2 ≤ log(b/U) ≤ E log 2 + 1/25000. The exponential routine merely proposes b. Let w=b/U and a=24999/25000. The actual weight lies in [aw,w], and its logarithm is at least log w − 1/25000. The sink is exact.

The accumulated H is a lower bound in units US on the sum of w log w and the edge terms b(wᵢ,wⱼ), using b(x,y) = (x+y)log(x+y)−x log x−y log y. For actual weights, each edge term is at least a times its surrogate by homogeneity and monotonicity. For a vertex, the actual weight times its logarithm is at least aw(log w−1/25000), also when the latter is negative. Thus with surrogate total W and H normalized by US the actual normalized sum is at least a(H/W−1/25000) whenever the bracket is nonnegative. This gives the gap upper bound after subtraction from log W. Finally the weight threshold and reciprocal term use aW as the lower bound on the actual total. The different integer rearrangements in the replay and the first traversal implement the same strict sufficient test.

## A two-parameter bound for the pivot

Use the notation of the grouped opening, with h > 0. Keep the pivot bit τ as well as the groups K and H′. The notation τ = 0 means agreement with v, and τ = 1 means agreement with y. Let M denote the event of agreement with y on H′ and N the event of agreement on K. These are disjoint since y's outmap is K ∪ H′. Also N forces τ = 1 since v's outmap is K ∪ {i}. Set

    m = Pr(M),  f = Pr(N),  r = 1−m−f,
    y₀ = Pr(M,τ=0),  x₀ = Pr(neither,τ=0).

For a list of random variables let its gap be joint entropy minus the sum of their conditional entropies given the other variables. Coarsening one variable cannot increase this quantity. The loss in joint entropy equals the loss in that variable's conditional entropy, and the remaining conditional entropies can only increase. In particular, deleting outside bits is allowed.

Treat K and H′ as single variables temporarily. The gap of the retained bits is their three-variable gap with τ, plus the expected internal gaps on K and H′ conditional on the other two variables. Coarsen the three-variable gap to J, the gap of M,N,τ. The other internal gaps are nonnegative by the chain rule. Keep only the internal-gap contributions on (M,τ=0), (M,τ=1) and (N,τ=1). The same missing patterns and geometric means as in (V) give, for arbitrary p₀,p₁,q in [0,1),

    D_B ≥ J + kY λ(p₀) + kZ λ(p₁) + hU λ(q)
          − y₀ λ(p₀^k) − (m−y₀) λ(p₁^k) − f λ(q^h).

Here Y comes from the other siblings of y in the first branch, Z from the K successors of y in the second, and U from the H′ successors in the third. The probabilities used in these geometric means are still normalized by the full weight of B.

Write b(u,v) for (u+v)log(u+v)−u log u−v log v with 0 log 0 = 0. Since J = I(M;N,τ)+I(N;τ | M), direct expansion gives

    J = b(m,1−m) + b(r,f)
        − b(y₀,x₀) − b(m−y₀,r−x₀) − b(r−x₀,f).

Choose B₀,C₀ strictly between zero and one, and let A₀ = 1−(1−B₀)C₀. Apply −b(u,v) ≥ u log a + v log(1−a) with a = A₀,B₀,C₀ respectively to the three negative terms. The coefficients of x₀ cancel because 1−A₀ = (1−B₀)C₀. Choose

    p₀^k = 1 − (B₀/A₀)(1−p₁^k).

This is in (0,1) and gives λ(p₀^k)−λ(p₁^k) = log(A₀/B₀), exactly canceling the y₀ term as well. Thus

    D_B ≥ kY λ(p₀) + kZ λ(p₁) + hU λ(q) + E(m,f),

    E(m,f) = −m log m −r log r −f log f
        + m log[B₀(1−p₁^k)] + r log(1−A₀)
        + f log[(1−C₀)(1−q^h)].

The function E is concave in (m,f). For computation let f=(1−m)w, with 0 ≤ w ≤ 1. This parametrizes the entire probability triangle, including m=1. For each variable m,w separately the map to (m,f) is affine, so E is separately concave. Its minimum on any (m,w) rectangle is attained at a corner. Set X = (t/2)[λ(p₁)^k λ(q)^h]^(1/t). By (III), kZ λ(p₁)+hU λ(q) ≥ xX. Add ν times the nonpositive left side of (IV) minus its right side and use xY^k=R^s. This gives

    D_B ≥ sR [(λ(p₀)+νF)^k (X+νd)]^(1/s) + min E − νV,

using the minimum of E over the four corners. The checker uses rational B₀,C₀,p₁ and z=q^h. It rounds the kth root for p₀ and the hth root for q downwards for the two positive slope terms, keeping the exact z in E.

For the mass comparison in A use δ = 1/42, 1/384, 1/4096, 1/4096 in dimensions 6 through 9 respectively. Indeed, let v₀ be one plus the target in the previous dimension. The exponent T−1−v₀ is at least 3.82, 7, 11, 11 respectively. Hence 3δ·2^(T−1−v₀) ≥ 1, enough by W_A ≥ s·2^(E(v)−1) and the forced first move bound. The sink again has probability ≤δ/2. For a degree-two direct opening use η = 1/28, 1/256, 1/2048 in dimensions 6 through 8 by W_A ≥ w(v), since 2^4.82 ≥28.

There is also a small change to the earlier mass estimate. A double recipient with degree one sends half its mass to distance three, so the loss is at most δ/2. At a sink it is at most δ/2 as well. Hence each double costs at most δ/6 after the multiplicity-three bound. One can use (IV) as written with V = 1+[binom(s,2)+4]δ/6. The script checks R ≤ .283 instead of .29. This keeps the late row available at the new six-dimensional target.

For the pivot lines at s = 4, use the earlier refined count with α = 2/3. Equivalently, charge every double recipient 2/3 per occurrence and every single recipient one. For j of the three possible doubles involving y this gives

    d_j = 1 + (t/2)(2/3)^(j/t) − V,
    F_j = 1 + (2/3)^((6−j)/6).

Indeed let D₀ be the number of all double recipients, a₀ the number of the last three siblings with degree ≤ 1, and p the number with degree ≤ 2. Each of the six sibling pairs directs at least one edge to its intervening corner. Thus there are 6+D₀ internal edges from the four siblings. Counting their possible internal degrees gives both D₀ ≤ 6−2a₀ and D₀ ≤ 6−p. Only the last two siblings can have degree below two, so a₀≤2. The combined low-degree cost is at most (D₀/6+a₀/2)δ ≤4δ/3, which is covered by the same V = 1+5δ/3 above. For a sibling of degree r use r′=max(2,r) and multiplier r′/2 times the r′th root of the product of its outgoing coefficients. The usual AM–GM estimate applies for r≥2. For r=1 and outgoing coefficient a the maximum deficit is (√a−a/2)δ≤δ/2. At a sink it is at most δ/2. The product of the three multipliers is at least

    (3/2)^(3−p) (2/3)^((2D₀−j)/2) ≥ (2/3)^((6−j)/2).

Adding one to each multiplier and taking the geometric mean gives F_j by Hölder. Keep one common pivot line by taking the minimum over j=0,1,2,3 of the four pivot slopes. Their subtracted costs are identical.

## Changes to the opening and insertion checks

Use (I)–(VIII) and the preceding reverse entropy argument with the new terminal rows. Put b=1.5797, c=1.50415, T₆=b⁶ and T₇=b⁷. Rounding c⁹−1 and c¹⁰−1 down to thousandths gives T₈=38.411 and T₉=58.280. As before, the calculations of fees, entropy and openings are computer-assisted, outside Lean.

| n | Suffix length cap | Cap on Φ(H) | Time origin | Q′ | δ | η |
|---|---:|---:|---:|---:|---:|---:|
| 6 | 28 | 9.69 | 7.32 | −1.56 | 1/42 | 1/28 |
| 7 | 42 | 13.45 | 13.45 | −1.91 | 1/384 | 1/256 |
| 8 | 51 | 20.40 | 20.40 | −1.675 | 1/4096 | 1/2048 |
| 9 | 51 | 31 | 31 | −1.36 | 1/4096 | — |

In dimension six use the actual last depth 28. In every row extend from the terminal suffix to H with all singleton outmaps and W ≥ 100. FinalPeaks27.py checks the cap against the largest-fees estimate, the crossing of W = 100 and the last singleton estimate. Only dimension six needs an initial allowance. At time at most 2.37 interpolation between J₂ and J₃ costs at most .030, giving Q′ = −1.59+.030. In every row (Tₙ−1)L exceeds the cap. The length caps are used in the fee estimate, so it suffices to verify the terminal price and length.

Take v₀=1+Tₙ₋₁ with T₅=9.698. The lower bounds on Tₙ−1−v₀ are 3.82, 7, 11 and 11 respectively. Thus the singleton bounds δ for grouped openings and η for the square hold as before. In particular 3·2^3.82 ≥ 42 and 2^4.82 ≥ 28.

### One more time row

In dimension seven add θ(t)Z(D) to J(D,t), where θ(t)=min(1,max(0,t−4)). In Boost27c.py the dictionary boost gives the nonzero knot values of Z, in thousandths on both axes. This leaves the initial allowance unchanged. The functions G=P+J₄ and G+Z are nondecreasing.

For an insertion of degree d let x,y be the old and new gaps and z the log increment of W. Check

    z Z(y)                ≤ F_d − z + G(x) − G(y),
    Z(y) − (1−z) Z(x)     ≤ F_d − z + G(x) − G(y).

Indeed 0 ≤ z < 1. Through t=4−z the old calculation applies. At t=4 and 5−z the displayed inequalities suffice. At t=5 and thereafter the second suffices by Z(x) ≥ 0. Interpolate between consecutive breakpoints. For y ≤ .28 the old check alone works since Z(y) is zero. At an opening with the late row, use θ(T₇ L − log(2R) − 13.45) as a lower bound on θ. On an interval for R evaluate this bound at the right endpoint.

### How omitted fees restrict the last insertions

In dimensions eight and nine put

    R_A = Cₙ(0) − Σ_{u∈A} F_deg(u),     Uₙ = Cₙ(2) − F₂,     τ_A = Uₙ − R_A.

Inserting a vertex of degree d increases τ by F_d. Just before this insertion all supersets of its outmap are missing. Immediately afterwards R_A ≥ Cₙ(d)−F_d. Consequently an insertion into positive τ after H has degree at least three. In dimension eight an insertion of degree three must end by τ = 2.36358 − .62870 = 1.73488.

For positive τ we use

    log W_A + G(D_A) + Z(D_A,τ_A) ≤ Q′ + Cₙ(0) − R_A.                 (IX)

Here Z is a new nonnegative correction, zero at nonpositive times. The function G+Z is increasing in the gap, bounded by 2, and has time slopes in [0,1]. To enter this estimate, note that Q′+Cₙ(0)−Uₙ−F₃ exceeds the time origin by at least 6. Thus (IX) follows directly whenever τ ≥ −F₃ and log W is at most the origin plus four. This includes H if needed. For an insertion into positive τ the preceding suffix has τ ≥ −F₃. If that time was nonpositive, either the direct comparison or (I) with G applies. Otherwise use induction.

For the step ending at fee time t check

    Z(y,t) − Z(x,t−F_d) ≤ F_d − z + G(x) − G(y).

In both dimensions FeeBoost.py gives one choice, a linear ramp from zero to the tabulated values in thousandths over [0,1.95], constant thereafter. The two tests above for the fifth time row work with z replaced on the left by F_d/1.95. For y ≤ .06 the old calculation suffices.

In dimension eight RowsHigh.py gives a second choice. The twelve times are in units of 10⁻⁵. The initial row is zero. Each later row lists values at the first 49 positive J knots through 4, in units of 10⁻⁶. Take zero at all other knots. Interpolate first in the gap, then in time, continuing constantly at both ends. For fixed gaps check the breakpoints in t and t−F_d, including the cutoff 1.73488 for degree three. At other degrees both terms are constant by the final time plus F_d.

Either choice proves (IX), so their pointwise maximum also works. At an opening replace R_A by its lower bound Cₙ(s)+Cₙ₋₁(t) from (II), or Cₙ(s) in a direct comparison. This is conservative because R_A+Z(D,Uₙ−R_A) is nondecreasing in R_A by the time slope bound. For nonpositive τ the usual late-row argument gives (IX) with Z=0. The lower bound on the gap can be used throughout by monotonicity of G+Z.

### Verification

All three scripts reuse the ratio and gap enclosures from Tail23check.py. For r in [r₀,r₁] substitute the upper bounds log(1+r₁) for z and (x+A)/(1+r₀) for y. This is conservative by monotonicity in gap and time. At each time test the result is piecewise linear in x. Check both endpoints and the crossings of the grid by either gap, rounding x down and y up. Five units of 10⁻¹² cover the interpolation errors. Each of P,J₄,Z rounds down by less than a unit, and rounding down a subtracted value is safe. At degree eight the original J check still applies since D ≤ 8L < 5.55 in dimension nine.

| Script | Degrees | Boxes in order |
|---|---|---|
| Boost27c.py, original J | 8 | 161 |
| Boost27c.py, extra row | 2–7 | 4958, 137, 245, 255, 535, 299 |
| FeeBoost.py | 3–8 | 593, 327, 285, 561, 299, 119 |
| RowsHigh.py | 3–7 | 2537, 2263, 1945, 3845, 493 |

## A terminal estimate in dimension ten

For n = 10, start from the two nine-dimensional enumeration programs in the [prior calculation](https://github.com/jamesl34j/left-to-solve-biology/blob/1009c13ddedfaca7646a6460e5ad923438a83fad/notes/random-edge-auso-semismooth-fitness-landscape/jamesl34j-1.md#nine-cube-replay-and-previous-eight-cube-benchmark). I increased each vertex array to 1,024 entries and each frontier to 16 words. The key in the second traversal compares degree, Hamming weight and label in that order. Its multiplier 16,384 exceeds the maximum lower component 10·1,024 + 1,023. Set F₁₀ = 0. The full outmap can occur only at the global source, which is never strictly after the starting vertex. None of the enumerated partial cubes has 1,024 vertices either, so the face condition precludes degree ten during this search. The largest processed position is 20, well within the single word used for position sets. All other coverage and rounding arguments are unchanged.

Both programs stop with Q = −.85. Each visits 6,203,692 prefixes and reaches depth 21. The depth histograms agree, including 34 visits and 34 stops in the final row. A start within a stopping suffix has expectation at most 20 by acyclicity. For an earlier start of degree s the ordinary opening comparison in the reverse entropy argument gives

    E ≤ 1 + [−.85 + C₁₀(0) − C₁₀(s) + B_s] / log 2.

The maximum over 1 ≤ s ≤ 10 occurs at s = 5 and is at most 86.348656. Ten27.py checks this with a positive 24-term partial sum for log 2 as denominator. We use 86.35. The ordinary bound of 131 for n = 11 and the proof for n ≥ 12 from the prior calculation still apply. For n = 11 put F₁₀ = .2 again. Its value cancels from the two sums for n = 10.

For a vertex with just one outgoing coordinate, the unique step enters the opposite facet and the path then stays there. Apply the previous dimension's bound in that facet and add one. The final comparisons test this inequality in every small dimension and then use the same geometric tail ratio for both constants.

## Finite comparisons

Keep the following files in one directory. Use twoopen.py from the pinned #15048 note with LF endings, alongside Tail23check.py, Better22.py and Entropy21unified.py from the earlier note. The new inputs are Boost27c.py, FeeBoost.py, RowsHigh.py, FinalPeaks27.py and Final27.py. Check the three insertion programs as described separately. The peak and opening scripts import their tables and require the terminal search results.

```sh
python3 -IB FinalPeaks27.py
python3 -IB Final27.py
```

The defaults are b = 1.5797, Q₇ = −1.91, c = 1.50415 and Q₈ = −1.675. They give T₈ = 38.411 and T₉ = 58.280 by rounding c⁹−1 and c¹⁰−1 down to thousandths. For nine dimensions the 5.55 cutoff on the entropy gap suffices. Subtracting just one conditional bit entropy from the joint entropy leaves the joint entropy of the other eight bits, at most 8 log 2. The peak comparison uses suffix caps of 28, 42, 51 and 51 vertices in dimensions six through nine, respectively.

| n | Ordinary starting degrees | Grouped starting degrees | Direct cuts |
|---|---|---|---|
| 6 | 1 | 3, 4 | 2, 5, 6 |
| 7 | 1 | 3, 4, 5 | 2, 6, 7 |
| 8 | 1 | 3, 4, 5 | 2, 6, 7, 8 |
| 9 | 1, 2, 3, 8, 9 | 4, 5 | 6, 7 |

A sink is immediate. Each grouped degree s uses all t from s−1 through n−1. For degrees five through eight using direct cuts, (A) gives respective R bounds .132, .103, .084 and .069. In particular degree eight in dimension eight uses this cut. Use B_s for the ordinary starting degrees listed.

Apply the original grouped inequalities first with the revised mass allowance. For h > 0 the script can subdivide further in (m,w), with f=(1−m)w, and use the pivot lines. Each such subdivision covers the entire original m interval and all w in [0,1]. On each R interval use its lower endpoint for the entropy gap and its upper endpoint for log R and the time-dependent correction. Floating-point proposals can affect the subdivision. All accepted comparisons use the integer and rational checks, and failure to complete the cover triggers an assertion.

The combined run checks 57 profiles of grouped and direct comparisons, 200 boxes and 8,241 R intervals. The checked upper bounds in dimensions ten and eleven round up to 86.348656 and 130.295975. The table uses the simpler targets 86.35 and 131.

## Refinement to b = 1.5795

Only dimensions six and seven change. In dimension six move the time origin to 7.65. At time at most 2.04 the initial allowance is .009, so Q′ = −1.581. Where the opening used G, the guaranteed time T₆L−log(2R)−7.65 is at least three. Use this lower bound at the right R endpoint to interpolate between J₃ and J₄, stopping at J₄.

In dimension seven set both cap and origin to 13.42. Use T₇−1−v₀ ≥ 6.99, δ=1/380 and η=1/252. In addition to the fifth time row, use (IX) with τ_A=1.04−R_A, but prove the positive-time estimate only for gaps through .4. ShortFee.py uses times 0,.2,…,1, with the same units as RowsHigh.py on the first 24 positive knots, zero elsewhere. Above .4 the correction vanishes, so (I) suffices at the opening. Take the larger of the two certified corrections.

Indeed Q′+C₇(0)−1.04 > 13.42+4.19+G(.4), and G+Z is nondecreasing with Z(.4,t)=0. This covers H directly. A first failure at new gap y ≤ .4 would therefore require log W_new > 13.42+4.19. The old time exceeds 4.19−z > 3. For old gap x ≤ .4 use induction if the old fee time is positive. Otherwise use G by (I) or direct comparison, since the previous budget is smaller by at most F₃ < .19. For x > .4, (I) allows a shortfall from G of at most .17 max(0,z−.19), since J₄−J₃ ≤ .17. ShortFee.py subtracts this penalty for x ≥ .4 and clips the upper bound on y at .4. The threshold is a grid knot and the stricter test at equality covers both sides. This gives (IX) by the previous argument.

After the main checks, run `python -IB ShortFee.py` and `python -IB Extra27.py` in fresh processes. The former takes 2295, 1177, 1133 and 261 boxes at degrees three through six. The latter checks 25 profiles, 94 boxes and 4,129 intervals for R. It rechecks the final comparisons with c unchanged. The previous checks in dimensions eight and nine still apply because the upper bound on mass passed from dimension seven has only decreased.

## Lean support for the conditional calculation

For the auxiliary files, use the Stage23 and Cut24 modules from [the previous build](https://github.com/jamesl34j/left-to-solve-biology/blob/1009c13ddedfaca7646a6460e5ad923438a83fad/notes/random-edge-auso-semismooth-fitness-landscape/jamesl34j-1.md#how-to-build-the-new-lean-statements) on Lean 4.33.1. Compile Cut24.lean before Pivot27.lean. Bounds27.lean imports Stage23 directly. Log27.lean imports Mathlib. Stop27.lean needs Log27 and Cut24. Compile Swap27.lean after ReverseOrder, then Order27.lean.

* Log27.table, Log27.entropy and Log27.opening enclose the three logarithm recurrences at scales 10¹⁰, 10¹² and 10¹⁹. The errors in units of those scales are bounded by 91, 85 and 121. Log27.shifted treats the signed binary exponent in Entropy21unified.py. Log27.diagonal and Log27.grid justify subtracting the sink value and using ERR=25474 for the 19-bit table. Here k is the binary exponent after subtracting the exponent of the sink mass.
* Stop27.enclosure converts the two weight comparisons to real logarithm bounds. Stop27.edge and Stop27.entropy justify the rounded contribution of the edges and vertices. For every closed set with those inputs, Stop27.stop proves the threshold and the potential bound. Its W is the surrogate total in units of U. The charge, logarithm, gap and quotient inputs are in real units, after division by S. Take F to be the fee total plus Q.
* Swap27.exists_best chooses a least key sequence over both reverse orders and coordinate permutations. Swap27.symmetry proves the additional rejection rule above. The score uses the degree, Hamming weight and label, with multipliers D and H chosen so that each earlier component dominates the sum of the later ones, for example H=2^n and D=(n+1)2^n. The programs use the equivalent rank ordering within each degree.
* Order27.no_skip moves a ready vertex earlier in this same minimizing order. It implies the key comparison for a cached vertex that was already ready. Order27.single and Order27.fresh prove that a degree-one candidate uses the smallest unused bit. Order27.sink_first locates the sink. Order27.last_neighbor and Order27.cache show that, at every cut after the last occupied neighbor and up to the insertion, the mask, face, agreement, size and ordering tests hold. The proof uses ReverseOrder.outward and ReverseOrder.inward on the closed prefix.
* Pivot27.cancel proves the scalar elimination of the two split masses after the entropy inequality has been supplied. In the pivot argument, d, e and g in this lemma are 1−p₀ᵏ, 1−p₁ᵏ and 1−qʰ.
* Pivot27.rectangle proves the four-corner lower bound on the entropy score, including zero masses. Pivot27.supporting_line gives both weighted AM–GM steps and the addition of the mass constraint. Use exact positive coefficients in the inequality and any certified nonnegative lower roots. When h=0 set the unused coefficient and mass to one.
* Bounds27.general and Bounds27.forced derive the two all-dimensions estimates from the finite inequalities in Bounds27.Checked. This explicit assumption covers dimensions five through eleven.

These lemmas leave the probability model and chain rule applications, the mass and fee arguments, the connection between these abstract statements and the programs, and the certification of the numerical inputs to the mathematical and computational checks described here.

## Reproducing this revision

Use Python 3.10 or later with assertions enabled. In a fresh directory, save the raw Markdown files from [Note26](https://raw.githubusercontent.com/jamesl34j/left-to-solve-biology/1009c13ddedfaca7646a6460e5ad923438a83fad/notes/random-edge-auso-semismooth-fitness-landscape/jamesl34j-1.md) as Note26.md and [desk #15048](https://raw.githubusercontent.com/sturdy4days/left-to-solve-biology/9df6d88750f3b58cfb81ece437b95d012612c40c/notes/random-edge-auso-semismooth-fitness-landscape/sturdy4days-1.md) as Sturdy24.md. Save the raw file of this revision as Note27.md. Preserve LF line endings. Copy Unpack27.py from the source section. It checks the two pinned hashes, then extracts source files into the current directory.

```sh
set -e
python3 -IB Unpack27.py
python3 -IB ReproduceBoth24.py --generate
python3 -IB Ten27.py --generate
clang -O3 -std=c11 -ftrapv Dim10Suffix27.c -lm -o suffix10
clang -O3 -std=c11 -ftrapv Dim10Replay27.c -lm -o replay10
./suffix10 > Dim10Suffix27.log
./replay10 > Dim10Replay27.log
python3 -IB Ten27.py
```

Next run the dimension-seven and dimension-eight searches below. To reproduce the reused inputs, follow [the earlier verification instructions](https://github.com/jamesl34j/left-to-solve-biology/blob/1009c13ddedfaca7646a6460e5ad923438a83fad/notes/random-edge-auso-semismooth-fitness-landscape/jamesl34j-1.md#reproducing-this-revision), including the n = 6 and n = 9 rows, the dimension-five computation and the reverse entropy potential. The previous n = 7 and n = 8 rows are superseded here. The time and fee checks and both rounds of comparisons use the following commands.

```sh
python3 -IB Boost27c.py
python3 -IB FeeBoost.py
python3 -IB RowsHigh.py
python3 -IB FinalPeaks27.py
python3 -IB Final27.py
python3 -IB ShortFee.py
python3 -IB Extra27.py
```


### Checking the opening comparisons without optimization

The following deterministic replay can replace the Final27.py and Extra27.py runs. Run the time and fee checks above, including ShortFee.py. Then run

```sh
python3 -IB Fixed27.py main
python3 -IB Fixed27.py extra
```

Each @ row in the corresponding text file specifies n, s, t, two m endpoints and optionally two w endpoints. The following lines supply proposals, with (p,z,ν) in units of 10⁻⁴, or (p₁,z,ν,B₀,C₀) in units of 10⁻¹⁰. A three-entry proposal in a pivot box uses the older inequality on the entire m interval. The text files contain no claimed values of the slopes or costs.

Fixed27.py recomputes the lines with integer roots and rational logarithm bounds. It lets the original recursive partition generate all required keys. A missing box forces the original subdivision or an assertion failure at the depth limit. All boxes listed must be visited and certified. The subdivision of R is still checked from zero up to the applicable top endpoint. The direct cases keep their original lines. I removed redundant lines and ran without numerical optimization. This changes the partition of R. The first replay used 453 lines over 200 boxes and checked 13,992 intervals across 57 profiles. The second used 217 lines over 94 boxes and checked 6,279 intervals across 25 profiles. Both gave the same conclusions as the runs with optimization.

### Replaying the two largest terminal rows

After extracting the source blocks, keep Deep27Suffix.c, Deep27Replay.c, JoinDeep27.py, Twin27.c, Mirror27.c and Check27.py together. With Clang and Python 3.10 or later, no fast-math and assertions enabled, run

```sh
clang -O3 -march=native -std=c11 -ftrapv Deep27Suffix.c -lm -o suffix7
clang -O3 -march=native -std=c11 -ftrapv Deep27Replay.c -lm -o replay7
i=0
while [ "$i" -lt 96 ]
do
  ./suffix7 "$i" 96 > "Deep27Suffix-$i.log" || exit 1
  ./replay7 "$i" 96 > "Deep27Replay-$i.log" || exit 1
  i=$((i+1))
done
python3 -IB JoinDeep27.py
clang -O3 -march=native -std=c11 Twin27.c -lm -o twin
clang -O3 -march=native -std=c11 -ftrapv Mirror27.c -lm -o mirror
./twin > Twin27.log
for i in 0 1 2 3 4 5 6 7 8 9 10 11
do
  ./mirror "$i" 12 > "Mirror27-$i.log" || exit 1
done
python3 -IB Check27.py
```

On Windows omit -lm. Shards can run independently within each traversal. The shard index is the residue of a sequential counter over depth-ten visits. Distinct search orders can assign a subtree to different shards in the two traversals. Each checker therefore counts the common prefix once through depth nine, sums the disjoint subtrees from depth ten on, and compares total visits and potential stops at each depth. Agreement is a computational cross-check. Both programs use the same mathematical ordering and symmetry arguments.

## Credits and scope

I used Codex (GPT-6), Lean 4.33.1 with Mathlib, Python and Clang. This revision extends the entropy method of @darbybailey, the early cube computations of @joshbuva and the mathematical refinements of @sturdy4days and @0thomas, with statement work by @ChaloupeMusic and @bigdegenenergy. The earlier proofs, original attributions and correction of the Five22 transition count are preserved at [the cited revision](https://github.com/jamesl34j/left-to-solve-biology/blob/1009c13ddedfaca7646a6460e5ad923438a83fad/notes/random-edge-auso-semismooth-fitness-landscape/jamesl34j-1.md). The same [CC BY-SA 4.0 terms](https://creativecommons.org/licenses/by-sa/4.0/) apply. All logs and line counts describe local runs. The proof queue and the research note have separate review requirements.

## Source files

### Unpack27.py

```python
"""In a fresh folder with Note26.md, Sturdy24.md, Note27.md, run
python3 -IB Unpack27.py. Extracts text only. No downloads or execution.
"""
from pathlib import Path
from hashlib import sha256
import re
assert __debug__
def read(filename,digest=None):
    data=Path(filename).read_bytes()
    if digest:
        assert sha256(data).hexdigest()==digest, filename
    return data.decode('utf-8').replace('\r','')
def get(src,key,name):
    marker='\n'+key+' '+name+'\n'
    assert src.count(marker)==1, name
    data=(src.split(marker)[1].split('```',1)[1].split('\n',1)[1].split('\n```',1)[0].rstrip()+'\n').encode()
    path=Path(name)
    if path.exists(): assert path.read_bytes()==data, name
    else: path.write_bytes(data)
    print(name,sha256(data).hexdigest())
old=read('Note26.md','d65c7bbc672215e84077d2b6833474d46cd11f13a7dd6e3505f59898853d9eb4')
other=read('Sturdy24.md','32d1f71a8329e39b3a0beb0a6686d567d3b26c0ed5acb8f4a54fcef450cd052e')
for f in ['Suffix21.c','Replay21.c','Entropy21unified.py','Tail23check.py','Better22.py','ReproduceBoth24.py']:
    get(old,'###',f)
get(other,'##','twoopen.py')
new=read('Note27.md')
for f in ['Deep27Suffix.c','Deep27Replay.c','JoinDeep27.py','Twin27.c','Mirror27.c',
          'Check27.py','Ten27.py','Boost27c.py','FeeBoost.py','RowsHigh.py',
          'ShortFee.py','Extra27.py','FinalPeaks27.py','Final27.py',
          'Fixed27.py','Fixed27-main.txt','Fixed27-extra.txt',
          'Log27.lean','Stop27.lean','Pivot27.lean','Bounds27.lean','Swap27.lean','Order27.lean']:
    get(new,'###',f)
```

### Deep27Suffix.c

```c
/* Twin27.c. Independent traversal for the Q8 = -1.675 terminal check.
   Reuses the integer arithmetic of Suffix21.c. Compile with
   clang -O3 -march=native -std=c11 Twin27.c -lm, no fast-math.
   No headers are needed on the pinned Windows toolchain. */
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
#define GRID 19
#define M (1<<GRID)
#define ACC 1000000000LL
#define LIM 70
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
static long long cursor;
static int part,parts;
extern int atoi(const char *);
static int n,N,need;
static I threshold;
static const int price[]={0,80630,37020,14658,5780,2288,894,390,200};
static const int grid[]={0,3,6,9,12,15,18,21,25,28,32,35,40,45,50,55,60,65,70,75,80,85,90,100,120,150,190,240,300,400,600};
static const int val[]={0,2546,5444,8357,11587,13785,15757,17568,19807,21940,28130,32396,39507,45662,50991,59024,61043,77277,79167,81014,82794,84689,86374,89724,95982,104575,114785,125983,137690,154652,182651};
static int ord[NN],used[NN],v[LIM],key[LIM];

static I calls[LIM],done[LIM],total;

#define MAXW 500000000000000000LL
#define SCALE 100000LL
#define WIDTH 25000LL
/* D is an upper endpoint measured in S units. Interpolate upward. */
static I pot(I D){
    if(D<=0)return 0;
    CHECK(D<=6*S);
    int j=0;
    while(D>grid[j+1]*(S/100))j++;
    I dx=(grid[j+1]-grid[j])*(S/100);
    I dy=(val[j+1]-val[j])*(S/SCALE);
    return val[j]*(S/SCALE)+(I)(((Z)(D-grid[j]*(S/100))*dy+dx-1)/dx);
}
static int enough(I fee,I W,Z H){
    if((Z)W*(WIDTH-1)*3<(Z)20*UNIT*WIDTH)return 0;
    I hi=lower(W)-rootlog+ERR;
    CHECK(H>0&&H<(Z)W*100*S);
    I h=(I)(H/W)-S/WIDTH;
    if(h<0)return 0;
    I D=hi-h*(WIDTH-1)/WIDTH;
    I bill=(fee+need)*(S/SCALE)-hi-pot(D);
    return (Z)bill*W*10 >= (Z)11*S*UNIT+(Z)11*S*UNIT/(WIDTH-1)+1;
}
typedef struct { int a,b,key; I E; } Candidate;
static Candidate pool[LIM][NN];
static int count[LIM];
/* shadows[b][c] represents all labels agreeing with c on the b bits. */
static Mask taken[CH], shadows[NN][NN][CH];
static int seen(int a,int b){
    const Mask *s=shadows[b][a&b];
    Mask occ=0;
    for(int i=0;i<CH;i++)occ|=s[i]&taken[i];
    return occ!=0;
}
static int build(int h,int axes){
    Candidate *row=pool[h];
    int A=v[h-1], cap=key[h-1], top=0;
    /* A is the most recently occupied vertex. Old candidates of degree
       at least two keep the same key, outmap and estimate off its
       neighborhood. Discard them if the key or agreement tests fail. */
    if(h>1){
        const Candidate *old=pool[h-1];
        for(int j=0;j<count[h-1];j++){
            Candidate c=old[j];
            if(c.key<cap)continue;
            int diff=c.a^A;
            if((diff&(diff-1)) && (diff&c.b))row[top++]=c;
        }
        /* Rebuild old-axis neighbors from scratch. */
        for(int x=axes;x;x&=x-1){
            int a=A^(x&-x);
            if(used[a])continue;
            int b=0; I sum=0;
            for(int j=1;j<N;j*=2)if(used[a^j]){b|=j;sum+=e[a^j];}
            int d=__builtin_popcount(b);
            if(d==1||(1<<d)>h+1)continue;
            if(seen(a,b))continue;
            int t=b;
            while(t&&used[a^t])t=(t-1)&b;
            if(t)continue;
            row[top++]=(Candidate){a,b,d*NN+ord[a],ACC+(sum+d-1)/d};
        }
    }
    count[h]=top;
    /* Only the next unused axis can serve an outdegree-one candidate.
       When a parent precedes a vertex of degree >= 2, the latter's key
       would veto that candidate, so stop after trying that vertex. */
    if(axes+1<N){
        int fresh=axes+1,r=0;
        for(int j=h-1;j>=0;j--){
            int a=v[j]|fresh;
            int k=NN+ord[a];
            if(k>=r)row[top++]=(Candidate){a,fresh,k,ACC+e[v[j]]};
            if(key[j]>=2*NN)break;
            if(key[j]>r)r=key[j];
        }
    }
    CHECK(top<NN);
    return top;
}
static int anchor[NN];
static void visit(int h,int axes,int once,I fee,I W,Z H,I peak){
    if(h==10 && (cursor++ % parts)!=part)return;
    calls[h]++;total++;
    if(total%100000000==0){
        printf("progress n=%d calls=%lld\n",n,total);fflush(0);
    }
    CHECK(peak<=threshold);
    if(h>=4&&enough(fee,W,H)){done[h]++;return;}
    CHECK(h<LIM-1);
    int top=build(h,axes);
    for(int ix=0;ix<top;ix++){
        Candidate c=pool[h][ix];
        int a=c.a,b=c.b,d=__builtin_popcount(b);
        int fresh=a&~axes,ok=1;
        /* Two axes found just once in the occupied set, introduced
           at the same parent, can still be exchanged. Reject the
           larger image at this step only. Keep the full pool above. */
        {
            if(fresh)anchor[fresh]=fresh^a;
            for(int j=once&a;j&&ok;j&=j-1){
                int high=j&-j;
                for(int u=once&~a&(high-1);u;u&=u-1)
                    if(anchor[u&-u]==anchor[high]){ok=0;break;}
            }
            if(!ok)continue;
        }
        key[h]=c.key;
        e[a]=c.E;
        CHECK(!used[a] && d);
        double guess=UNIT*1.000016*exp(0.6931471805599453*e[a]/ACC);
        CHECK(guess>0 && guess<5.1e17);
        w[a]=(I)guess+1;
        CHECK(w[a]>=UNIT && w[a]<=MAXW-W);
        lw[a]=lower(w[a])-rootlog;
        CHECK((Z)lw[a]*ACC>=(Z)(ln2+100)*e[a]);
        CHECK((Z)(lw[a]+ERR-S/WIDTH)*ACC<=(Z)ln2*(e[a]-h));
        Z inc=(Z)w[a]*lw[a];
        for(int t=b;t;t&=t-1){
            int y=a^(t&-t);I l=w[y]+w[a];
            inc+=(Z)l*(lower(l)-rootlog)-(Z)w[a]*(lw[a]+ERR)-(Z)w[y]*(lw[y]+ERR);
        }
        used[a]=1;v[h]=a;
        taken[a/64]|=B(a);
        visit(h+1,axes|a,(once&~a)|fresh,fee+price[d],
              W+w[a],H+inc,peak>e[a]?peak:e[a]);
        taken[a/64]^=B(a);
        used[a]=0;
    }
}
static void run(int dim,int goal,I bound){
    n=dim;N=1<<n;need=goal;threshold=bound;
    for(int j=0;j<LIM;j++)calls[j]=done[j]=0;
    total=0;int z=0;
    for(int j=0;j<=n;j++)for(int a=0;a<N;a++)if(__builtin_popcount(a)==j){ord[a]=z;z++;}
    for(int i=0;i<N;i++)for(int d=1;d<N;d++)shadows[d][i&d][i/64]|=B(i);
    used[0]=1;taken[0]=1;w[0]=UNIT;e[0]=0;lw[0]=0;rootlog=lower(UNIT);
    printf("checking n=%d Q=%d bound=%lld\n",n,need,threshold);fflush(0);
    visit(1,0,0,0,UNIT,0,0);
    for(int j=1;j<LIM;j++)if(calls[j])printf("size=%d visits=%lld stop=%lld\n",j,calls[j],done[j]);
    printf("PASS n=%d total=%lld\n",n,total);fflush(0);
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    part=atoi(argv[1]);parts=atoi(argv[2]);
    if(part<0||part>=parts||parts>256)return 2;
    printf("shard=%d of=%d cut=10\n",part,parts);
    ln2=unitlog(2,1);
    for(int i=0;i<M;i++)table[i]=unitlog(M+i,M);
    run(7,-191000,39000000000LL);
    return 0;
}
```

### Deep27Replay.c

```c
static long long cursor;
static int part,parts;
extern int atoi(const char *);
/* Mirror27.c. Replay of Twin27.c using Replay21.c and position bitsets.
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
#define COUNT 524288
#define ERR (6401+Q/COUNT)
#define BIT(k) (1ULL<<((k)%64))
#define MAX 52

static N lg[2*COUNT+1], offset;
static N approx(N x){
    ASSERT(x>=ONE);
    unsigned shift=44-__builtin_clzll((Bits)x);
    return lg[x>>shift]+(shift+19)*lg[2*COUNT];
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
static int n,dim,goal;
static N limit;
static const int fee[]={0,80630,37020,14658,5780,2288,894,390,200};
static int list[MAX],key[MAX],dir[MAX];
static unsigned mask[256],taken[256];
static Bits times[256],pos[256];
/* pos[b] holds the positions of all occupied labels containing bit b.
   Require two singleton supports before testing their two labels. */
static int smaller(int a,int axes){
    int missing=((1<<axes)-1)&~a;
    for(int t=a;t;t&=t-1){
        int hi=t&-t;Bits x=pos[hi];
        if(!x || (x&(x-1)))continue;
        for(int q=missing&(hi-1);q;q&=q-1){
            int lo=q&-q;Bits y=pos[lo];
            if(!y || (y&(y-1)))continue;
            if((list[__builtin_ctzll(x)]^list[__builtin_ctzll(y)])==(hi|lo))
                return 1;
        }
    }
    return 0;
}
static N E[256],mass[256],lmass[256];
static N visited[MAX],ended[MAX],total;
static double slack;
static const N knots[]={0,3,6,9,12,15,18,21,25,28,32,35,40,45,50,55,60,65,70,75,80,85,90,100,120,150,190,240,300,400,600}, prices[]={0,2546,5444,8357,11587,13785,15757,17568,19807,21940,28130,32396,39507,45662,50991,59024,61043,77277,79167,81014,82794,84689,86374,89724,95982,104575,114785,125983,137690,154652,182651};
static N interpolate(N x){
    if(x<=0)return 0;
    int j=1;
    ASSERT(x<=6*Q);
    while(x>knots[j]*(Q/100))j++;
    N hi=knots[j]*(Q/100), lo=knots[j-1]*(Q/100);
    Big num=((Big)(hi-x)*prices[j-1]+(Big)(x-lo)*prices[j])*(Q/100000);
    return (N)((num+hi-lo-1)/(hi-lo));
}
static void search(int h,struct Layer state){
    if(h==10 && (cursor++ % parts)!=part)return;
    visited[h]++;total++;
    if(total%100000000==0){
        printf("audit n=%d visited=%lld\n",n,total);fflush(0);
    }
    ASSERT(state.worst<=limit);
    if(h>=4 && (Big)state.mass*3*24999 >= (Big)ONE*500000){
        N m=state.mass,l=approx(m)-offset+ERR,r=(N)(state.value/m)-400000;
        ASSERT(r>0);
        N t=l-r+(r+24999)/25000;
        N charge=l+interpolate(t);
        N rem=(state.fee+goal)*(Q/100000)-charge;
        if((Big)rem*10*m*24999>(Big)11*Q*ONE*25000){
            double W=(double)m/ONE,gap=log(W)-state.direct/m;
            int j=1;
            while(gap*100>knots[j]){j++;ASSERT(j<31);}
            double cost=(prices[j-1]+(prices[j]-prices[j-1])*
                (100*gap-knots[j-1])/(knots[j]-knots[j-1]))/1e5;
            double margin=(state.fee+goal)/1e5-log(W)-cost-1.1/W;
            ASSERT(gap>=-1e-9 && margin>=-1e-9);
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
            if(!valid || inside!=(1<<d) || smaller(a,state.axes))continue;
            /* Cross-check Szabo-Welzl separation for the two full outmaps. */
            for(int j=0;j<h;j++)ASSERT((list[j]^a)&(dir[j]^D));
            N sum=0;
            for(int b=D;b;b&=b-1){
                int u=a^(b&-b);
                ASSERT(taken[u]);sum+=E[u];
            }
            E[a]=F+sum/d+(sum%d!=0);
            struct Layer z=state;
            double guess=exp(0.6931471805599453*E[a]/F)*(ONE*1.000016);
            ASSERT(guess>0 && guess<5.1e17);
            N A=mass[a]=(N)guess+1;
            ASSERT(A>=ONE && A<=500000000000000000LL-z.mass);
            N la=lmass[a]=approx(A)-offset;
            ASSERT((Big)la*F>=(Big)(lg[2*COUNT]+100)*E[a]);
            ASSERT((Big)(la+ERR-400000)*F<=(Big)lg[2*COUNT]*(E[a]-h));
            z.mass+=A; z.fee+=fee[d];
            z.value+=(Big)A*((1-d)*la-d*ERR);
            z.direct+=A*log((double)A/ONE);
            for(int b=D;b;b&=b-1){
                int u=a^(b&-b);N B=mass[u];
                z.value+=(Big)(A+B)*(approx(A+B)-offset)-(Big)B*(lmass[u]+ERR);
                z.direct+=A*log(1.+(double)B/A)+B*log(1.+(double)A/B);
            }
            if(E[a]>z.worst)z.worst=E[a];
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
            for(int b=a;b;b&=b-1)pos[b&-b]|=BIT(h);
            search(h+1,z);
            for(int b=a;b;b&=b-1)pos[b&-b]^=BIT(h);
            for(int b=1;b<dim;b<<=1){
                int u=a^b;
                if(taken[u])continue;
                mask[u]^=b;times[u]^=BIT(h);
            }
            taken[a]=0;
        }
    }
}
static void check(int size,int g,N target){
    dim=1<<size;n=size;goal=g;limit=target;
    for(int i=0;i<dim;i++){mask[i]=taken[i]=times[i]=0;E[i]=0;}
    for(int i=0;i<MAX;i++)visited[i]=ended[i]=0;
    total=0;slack=1000;
    struct Layer z={0};
    for(int b=1;b<dim;b<<=1){
        mask[b]=b;times[b]=1;z.available[b/64]|=BIT(b);
    }
    taken[0]=1;z.mass=mass[0]=ONE;lmass[0]=0;
    z.value=0;z.direct=0;
    printf("begin n=%d\n",n);fflush(0);
    search(1,z);
    for(int j=1;j<MAX;j++)if(visited[j])
        printf("size=%d calls=%lld stop=%lld\n",j,visited[j],ended[j]);
    printf("REPLAY n=%d total=%lld least_margin=%.11g\n",n,total,slack);fflush(0);
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    part=atoi(argv[1]);parts=atoi(argv[2]);
    if(part<0||part>=parts||parts>256)return 2;
    printf("shard=%d of=%d cut=10\n",part,parts);
    grid();
    check(7,-191000,39000000000LL);
    return 0;
}
```

### JoinDeep27.py

```python
"""Check that the two traversals describe one identical search.
Usage: python -IB JoinDeep27.py [directory containing the logs]
"""
from pathlib import Path
import sys,re,hashlib
root=Path(sys.argv[1] if len(sys.argv)>1 else '.')
if not __debug__: raise RuntimeError('Do not disable Python assertions')
def join(kind):
    logs=sorted(root.glob(prefix+kind+'-*.log'))
    assert logs,kind
    tables={}
    for name in logs:
        rows=name.read_text('utf-8-sig').splitlines()
        head=re.fullmatch(r'shard=(\d+) of=(\d+) cut=10',rows[0])
        i,m=map(int,head.groups())
        assert i not in tables and m==len(logs) and 0<=i<m<=256
        assert name.name==f'{prefix}{kind}-{i}.log'
        assert rows[1]==(check if kind=='Suffix' else f'begin n={n}')
        data={}
        for row in rows[2:-1]:
            if re.fullmatch(rf'(?:progress n={n} calls|audit n={n} visited)=\d+',row):continue
            hit=re.fullmatch(r'size=(\d+) (?:visits|calls)=(\d+) stop=(\d+)',row)
            assert hit,row
            h,v,z=map(int,hit.groups())
            assert h==1+len(data) and 0<=z<=v and v>0
            data[h]=(v,z)
        assert data[1]==(1,0)
        stop=re.fullmatch(rf'(?:PASS|REPLAY) n={n} total=(\d+)(?: least_margin=[.eE+0-9-]+)?',rows[-1])
        assert stop and int(stop.group(1))==sum(p for p,q in data.values()),name
        assert max(data)<=limit
        tables[i]=data
    tab={}
    for h in range(1,1+max(map(max,tables.values()))):
        vs=[t.get(h,(0,0)) for t in tables.values()]
        if h<10:
            assert len(set(vs))==1
            tab[h]=vs[0]
        else:
            if h==10:
                assert max(v[0] for v in vs)-min(v[0] for v in vs)<=1
            tab[h]=tuple(map(sum,zip(*vs)))
    assert tab[max(tab)][0]==tab[max(tab)][1]
    print(kind,len(logs),'shards',sum(r for r,z in tab.values()),'visits')
    return tab
for n,prefix,q,limit,peak in [(7,'Deep27',191000,42,39000000000)]:
    check=f'checking n={n} Q=-{q} bound={peak}'
    a=join('Suffix')
    b=join('Replay')
    assert a==b
    for d,(r,z) in a.items():print(d,r,z)
    print('Agreement in dimension',n,'visits',sum(r for r,z in a.values()),'depth',max(a))
```

### Ten27.py

```python
"""Ten-cube check. Put Dim10{Suffix,Replay}27.log in this folder.
Generate the C files via --generate from the pinned Dim9 files.
Python 3.10+, use -IB. The two logs must agree at every depth."""
import sys,re,hashlib
from pathlib import Path
from fractions import Fraction as R
from math import comb
assert __debug__
D=Path(__file__).resolve().parent
def generate(k):
    base=(D/f'Dim9{k}25.c').read_text(encoding='utf8')
    ans=(base.replace('#define NN 512','#define NN 1024').replace('#define CH 8','#define CH 16')
         .replace('[512]','[1024]').replace('available[8]','available[16]')
         .replace('d*8192+__builtin_popcount(a)*512','d*16384+__builtin_popcount(a)*1024')
         .replace('390,200,100};','390,200,100,0};')
         .replace('9,-136000,61000000000LL','10,-85000,39000000000LL'))
    assert '10,-85000,39000000000LL' in ans
    print(k,hashlib.sha256(ans.encode()).hexdigest())
    (D/f'Dim10{k}27.c').write_text(ans,encoding='utf8',newline='\n')
def read(k):
    lines=(D/f'Dim10{k}27.log').read_text('utf-8-sig').splitlines()
    assert lines[0]==('checking n=10 Q=-85000 bound=39000000000' if k=='Suffix' else 'begin n=10')
    a=[]
    for row in lines[1:-1]:
        hit=re.fullmatch(r'size=(\d+) (?:visits|calls)=(\d+) stop=(\d+)',row)
        assert hit,row
        h,v,t=map(int,hit.groups())
        assert h==1+len(a) and v>0 and 0<=t<=v
        a.append((v,t))
    assert re.fullmatch(r'(?:PASS|REPLAY) n=10 total=6203692(?: least_margin=[.eE+0-9-]+)?',lines[-1])
    assert len(a)==21 and sum(u for u,v in a)==6203692 and a[-1]==(34,34)
    return a
if sys.argv[1:]==['--generate']:
    generate('Suffix')
    generate('Replay')
    raise SystemExit
assert sys.argv[1:]==[] and read('Suffix')==read('Replay')
F=[R(x,100000) for x in (0,80630,37020,14658,5780,2288,894,390,200,100,0)]
B=[R(x,1000) for x in (0,0,-1100,-1869,-2268,-2520,-2720,-2900,-3000,-3100,-3200)]
def C(s): return sum(comb(10-s,i)*F[s+i] for i in range(11-s))
L=sum(R(2,(2*i+1)*3**(2*i+1)) for i in range(24)) # positive partial sum for log 2
cap,d=max((1+(C(0)-C(s)+B[s]-R(85,100))/L,s) for s in range(1,11))
assert cap < R(8635,100)
print('n 10, visited 6203692, depth 21, maximizing degree',d,'bound x 1e6 rounded up', (cap*10**6).__ceil__())
```

### Twin27.c

```c
/* Twin27.c. Independent traversal for the Q8 = -1.675 terminal check.
   Reuses the integer arithmetic of Suffix21.c. Compile with
   clang -O3 -march=native -std=c11 Twin27.c -lm, no fast-math.
   No headers are needed on the pinned Windows toolchain. */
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
#define GRID 19
#define M (1<<GRID)
#define ACC 1000000000LL
#define LIM 70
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
static int n,N,need;
static I threshold;
static const int price[]={0,80630,37020,14658,5780,2288,894,390,200};
static const int grid[]={0,3,6,9,12,15,18,21,25,28,32,35,40,45,50,55,60,65,70,75,80,85,90,100,120,150,190,240,300,400,600};
static const int val[]={0,2546,5444,8357,11587,13785,15757,17568,19807,21940,28130,32396,39507,45662,50991,59024,61043,77277,79167,81014,82794,84689,86374,89724,95982,104575,114785,125983,137690,154652,182651};
static int ord[NN],used[NN],v[LIM],key[LIM];

static I calls[LIM],done[LIM],total;

#define MAXW 500000000000000000LL
#define SCALE 100000LL
#define WIDTH 25000LL
/* D is an upper endpoint measured in S units. Interpolate upward. */
static I pot(I D){
    if(D<=0)return 0;
    CHECK(D<=6*S);
    int j=0;
    while(D>grid[j+1]*(S/100))j++;
    I dx=(grid[j+1]-grid[j])*(S/100);
    I dy=(val[j+1]-val[j])*(S/SCALE);
    return val[j]*(S/SCALE)+(I)(((Z)(D-grid[j]*(S/100))*dy+dx-1)/dx);
}
static int enough(I fee,I W,Z H){
    if((Z)W*(WIDTH-1)*3<(Z)20*UNIT*WIDTH)return 0;
    I hi=lower(W)-rootlog+ERR;
    CHECK(H>0&&H<(Z)W*100*S);
    I h=(I)(H/W)-S/WIDTH;
    if(h<0)return 0;
    I D=hi-h*(WIDTH-1)/WIDTH;
    I bill=(fee+need)*(S/SCALE)-hi-pot(D);
    return (Z)bill*W*10 >= (Z)11*S*UNIT+(Z)11*S*UNIT/(WIDTH-1)+1;
}
typedef struct { int a,b,key; I E; } Candidate;
static Candidate pool[LIM][NN];
static int count[LIM];
/* shadows[b][c] represents all labels agreeing with c on the b bits. */
static Mask taken[CH], shadows[NN][NN][CH];
static int seen(int a,int b){
    const Mask *s=shadows[b][a&b];
    Mask occ=0;
    for(int i=0;i<CH;i++)occ|=s[i]&taken[i];
    return occ!=0;
}
static int build(int h,int axes){
    Candidate *row=pool[h];
    int A=v[h-1], cap=key[h-1], top=0;
    /* A is the most recently occupied vertex. Old candidates of degree
       at least two keep the same key, outmap and estimate off its
       neighborhood. Discard them if the key or agreement tests fail. */
    if(h>1){
        const Candidate *old=pool[h-1];
        for(int j=0;j<count[h-1];j++){
            Candidate c=old[j];
            if(c.key<cap)continue;
            int diff=c.a^A;
            if((diff&(diff-1)) && (diff&c.b))row[top++]=c;
        }
        /* Rebuild old-axis neighbors from scratch. */
        for(int x=axes;x;x&=x-1){
            int a=A^(x&-x);
            if(used[a])continue;
            int b=0; I sum=0;
            for(int j=1;j<N;j*=2)if(used[a^j]){b|=j;sum+=e[a^j];}
            int d=__builtin_popcount(b);
            if(d==1||(1<<d)>h+1)continue;
            if(seen(a,b))continue;
            int t=b;
            while(t&&used[a^t])t=(t-1)&b;
            if(t)continue;
            row[top++]=(Candidate){a,b,d*NN+ord[a],ACC+(sum+d-1)/d};
        }
    }
    count[h]=top;
    /* Only the next unused axis can serve an outdegree-one candidate.
       When a parent precedes a vertex of degree >= 2, the latter's key
       would veto that candidate, so stop after trying that vertex. */
    if(axes+1<N){
        int fresh=axes+1,r=0;
        for(int j=h-1;j>=0;j--){
            int a=v[j]|fresh;
            int k=NN+ord[a];
            if(k>=r)row[top++]=(Candidate){a,fresh,k,ACC+e[v[j]]};
            if(key[j]>=2*NN)break;
            if(key[j]>r)r=key[j];
        }
    }
    CHECK(top<NN);
    return top;
}
static int anchor[NN];
static void visit(int h,int axes,int once,I fee,I W,Z H,I peak){
    calls[h]++;total++;
    if(total%500000000==0){
        printf("progress n=%d calls=%lld\n",n,total);fflush(0);
    }
    CHECK(peak<=threshold);
    if(h>=4&&enough(fee,W,H)){done[h]++;return;}
    CHECK(h<LIM-1);
    int top=build(h,axes);
    for(int ix=0;ix<top;ix++){
        Candidate c=pool[h][ix];
        int a=c.a,b=c.b,d=__builtin_popcount(b);
        int fresh=a&~axes,ok=1;
        /* Two axes found just once in the occupied set, introduced
           at the same parent, can still be exchanged. Reject the
           larger image at this step only. Keep the full pool above. */
        {
            if(fresh)anchor[fresh]=fresh^a;
            for(int j=once&a;j&&ok;j&=j-1){
                int high=j&-j;
                for(int u=once&~a&(high-1);u;u&=u-1)
                    if(anchor[u&-u]==anchor[high]){ok=0;break;}
            }
            if(!ok)continue;
        }
        key[h]=c.key;
        e[a]=c.E;
        CHECK(!used[a] && d);
        double guess=UNIT*1.000016*exp(0.6931471805599453*e[a]/ACC);
        CHECK(guess>0 && guess<5.1e17);
        w[a]=(I)guess+1;
        CHECK(w[a]>=UNIT && w[a]<=MAXW-W);
        lw[a]=lower(w[a])-rootlog;
        CHECK((Z)lw[a]*ACC>=(Z)(ln2+100)*e[a]);
        CHECK((Z)(lw[a]+ERR-S/WIDTH)*ACC<=(Z)ln2*(e[a]-h));
        Z inc=(Z)w[a]*lw[a];
        for(int t=b;t;t&=t-1){
            int y=a^(t&-t);I l=w[y]+w[a];
            inc+=(Z)l*(lower(l)-rootlog)-(Z)w[a]*(lw[a]+ERR)-(Z)w[y]*(lw[y]+ERR);
        }
        used[a]=1;v[h]=a;
        taken[a/64]|=B(a);
        visit(h+1,axes|a,(once&~a)|fresh,fee+price[d],
              W+w[a],H+inc,peak>e[a]?peak:e[a]);
        taken[a/64]^=B(a);
        used[a]=0;
    }
}
static void run(int dim,int goal,I bound){
    n=dim;N=1<<n;need=goal;threshold=bound;
    for(int j=0;j<LIM;j++)calls[j]=done[j]=0;
    total=0;int z=0;
    for(int j=0;j<=n;j++)for(int a=0;a<N;a++)if(__builtin_popcount(a)==j){ord[a]=z;z++;}
    for(int i=0;i<N;i++)for(int d=1;d<N;d++)shadows[d][i&d][i/64]|=B(i);
    used[0]=1;taken[0]=1;w[0]=UNIT;e[0]=0;lw[0]=0;rootlog=lower(UNIT);
    printf("checking n=%d Q=%d bound=%lld\n",n,need,threshold);fflush(0);
    visit(1,0,0,0,UNIT,0,0);
    for(int j=1;j<LIM;j++)if(calls[j])printf("size=%d visits=%lld stop=%lld\n",j,calls[j],done[j]);
    printf("PASS n=%d total=%lld\n",n,total);fflush(0);
}
int main(void){
    ln2=unitlog(2,1);
    for(int i=0;i<M;i++)table[i]=unitlog(M+i,M);
    run(8,-167500,39900000000LL);
    return 0;
}
```

### Mirror27.c

```c
static long long cursor;
static int part,parts;
extern int atoi(const char *);
/* Mirror27.c. Replay of Twin27.c using Replay21.c and position bitsets.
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
#define COUNT 524288
#define ERR (6401+Q/COUNT)
#define BIT(k) (1ULL<<((k)%64))
#define MAX 52

static N lg[2*COUNT+1], offset;
static N approx(N x){
    ASSERT(x>=ONE);
    unsigned shift=44-__builtin_clzll((Bits)x);
    return lg[x>>shift]+(shift+19)*lg[2*COUNT];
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
static int n,dim,goal;
static N limit;
static const int fee[]={0,80630,37020,14658,5780,2288,894,390,200};
static int list[MAX],key[MAX],dir[MAX];
static unsigned mask[256],taken[256];
static Bits times[256],pos[256];
/* pos[b] holds the positions of all occupied labels containing bit b.
   Require two singleton supports before testing their two labels. */
static int smaller(int a,int axes){
    int missing=((1<<axes)-1)&~a;
    for(int t=a;t;t&=t-1){
        int hi=t&-t;Bits x=pos[hi];
        if(!x || (x&(x-1)))continue;
        for(int q=missing&(hi-1);q;q&=q-1){
            int lo=q&-q;Bits y=pos[lo];
            if(!y || (y&(y-1)))continue;
            if((list[__builtin_ctzll(x)]^list[__builtin_ctzll(y)])==(hi|lo))
                return 1;
        }
    }
    return 0;
}
static N E[256],mass[256],lmass[256];
static N visited[MAX],ended[MAX],total;
static double slack;
static const N knots[]={0,3,6,9,12,15,18,21,25,28,32,35,40,45,50,55,60,65,70,75,80,85,90,100,120,150,190,240,300,400,600}, prices[]={0,2546,5444,8357,11587,13785,15757,17568,19807,21940,28130,32396,39507,45662,50991,59024,61043,77277,79167,81014,82794,84689,86374,89724,95982,104575,114785,125983,137690,154652,182651};
static N interpolate(N x){
    if(x<=0)return 0;
    int j=1;
    ASSERT(x<=6*Q);
    while(x>knots[j]*(Q/100))j++;
    N hi=knots[j]*(Q/100), lo=knots[j-1]*(Q/100);
    Big num=((Big)(hi-x)*prices[j-1]+(Big)(x-lo)*prices[j])*(Q/100000);
    return (N)((num+hi-lo-1)/(hi-lo));
}
static void search(int h,struct Layer state){
    if(h==10 && (cursor++ % parts)!=part)return;
    visited[h]++;total++;
    if(total%100000000==0){
        printf("audit n=%d visited=%lld\n",n,total);fflush(0);
    }
    ASSERT(state.worst<=limit);
    if(h>=4 && (Big)state.mass*3*24999 >= (Big)ONE*500000){
        N m=state.mass,l=approx(m)-offset+ERR,r=(N)(state.value/m)-400000;
        ASSERT(r>0);
        N t=l-r+(r+24999)/25000;
        N charge=l+interpolate(t);
        N rem=(state.fee+goal)*(Q/100000)-charge;
        if((Big)rem*10*m*24999>(Big)11*Q*ONE*25000){
            double W=(double)m/ONE,gap=log(W)-state.direct/m;
            int j=1;
            while(gap*100>knots[j]){j++;ASSERT(j<31);}
            double cost=(prices[j-1]+(prices[j]-prices[j-1])*
                (100*gap-knots[j-1])/(knots[j]-knots[j-1]))/1e5;
            double margin=(state.fee+goal)/1e5-log(W)-cost-1.1/W;
            ASSERT(gap>=-1e-9 && margin>=-1e-9);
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
            if(!valid || inside!=(1<<d) || smaller(a,state.axes))continue;
            /* Cross-check Szabo-Welzl separation for the two full outmaps. */
            for(int j=0;j<h;j++)ASSERT((list[j]^a)&(dir[j]^D));
            N sum=0;
            for(int b=D;b;b&=b-1){
                int u=a^(b&-b);
                ASSERT(taken[u]);sum+=E[u];
            }
            E[a]=F+sum/d+(sum%d!=0);
            struct Layer z=state;
            double guess=exp(0.6931471805599453*E[a]/F)*(ONE*1.000016);
            ASSERT(guess>0 && guess<5.1e17);
            N A=mass[a]=(N)guess+1;
            ASSERT(A>=ONE && A<=500000000000000000LL-z.mass);
            N la=lmass[a]=approx(A)-offset;
            ASSERT((Big)la*F>=(Big)(lg[2*COUNT]+100)*E[a]);
            ASSERT((Big)(la+ERR-400000)*F<=(Big)lg[2*COUNT]*(E[a]-h));
            z.mass+=A; z.fee+=fee[d];
            z.value+=(Big)A*((1-d)*la-d*ERR);
            z.direct+=A*log((double)A/ONE);
            for(int b=D;b;b&=b-1){
                int u=a^(b&-b);N B=mass[u];
                z.value+=(Big)(A+B)*(approx(A+B)-offset)-(Big)B*(lmass[u]+ERR);
                z.direct+=A*log(1.+(double)B/A)+B*log(1.+(double)A/B);
            }
            if(E[a]>z.worst)z.worst=E[a];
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
            for(int b=a;b;b&=b-1)pos[b&-b]|=BIT(h);
            search(h+1,z);
            for(int b=a;b;b&=b-1)pos[b&-b]^=BIT(h);
            for(int b=1;b<dim;b<<=1){
                int u=a^b;
                if(taken[u])continue;
                mask[u]^=b;times[u]^=BIT(h);
            }
            taken[a]=0;
        }
    }
}
static void check(int size,int g,N target){
    dim=1<<size;n=size;goal=g;limit=target;
    for(int i=0;i<dim;i++){mask[i]=taken[i]=times[i]=0;E[i]=0;}
    for(int i=0;i<MAX;i++)visited[i]=ended[i]=0;
    total=0;slack=1000;
    struct Layer z={0};
    for(int b=1;b<dim;b<<=1){
        mask[b]=b;times[b]=1;z.available[b/64]|=BIT(b);
    }
    taken[0]=1;z.mass=mass[0]=ONE;lmass[0]=0;
    z.value=0;z.direct=0;
    printf("begin n=%d\n",n);fflush(0);
    search(1,z);
    for(int j=1;j<MAX;j++)if(visited[j])
        printf("size=%d calls=%lld stop=%lld\n",j,visited[j],ended[j]);
    printf("REPLAY n=%d total=%lld least_margin=%.11g\n",n,total,slack);fflush(0);
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    part=atoi(argv[1]);parts=atoi(argv[2]);
    if(part<0||part>=parts||parts>256)return 2;
    printf("shard=%d of=%d cut=10\n",part,parts);
    grid();
    check(8,-167500,39900000000LL);
    return 0;
}
```

### Check27.py

```python
"""Compare full Twin27.log with a complete set of Mirror27-<id>.log shards.

Run with Python 3.10 or later, assertions enabled. Do not concatenate
logs. Shards cover distinct subtrees at depth 10 and duplicate the
shallower prefixes. The two programs enumerate in different orders.
"""
import re
import sys
from pathlib import Path

assert __debug__
PARTS = int(sys.argv[1]) if len(sys.argv) == 2 else 12
assert 1 <= PARTS <= 256 and len(sys.argv) <= 2
root = Path(__file__).resolve().parent

def parse(i=None):
    replay = i is not None
    name = 'Mirror27-%d.log' % i if replay else 'Twin27.log'
    lines = (root / name).read_text(encoding='utf-8-sig').splitlines()
    if replay:
        assert lines.pop(0) == f'shard={i} of={PARTS} cut=10'
        assert lines.pop(0) == 'begin n=8'
    else:
        assert lines.pop(0) == 'checking n=8 Q=-167500 bound=39900000000'
    kind = 'calls' if replay else 'visits'
    step = 100_000_000 if replay else 500_000_000
    prefix = 'audit n=8 visited=' if replay else 'progress n=8 calls='
    multiples = 0
    while lines[0].startswith(prefix):
        multiples += 1
        assert lines.pop(0) == prefix + str(step * multiples)
    table = {}
    for line in lines[:-1]:
        m = re.fullmatch(rf'size=(\d+) {kind}=(\d+) stop=(\d+)', line)
        assert m, line
        h, count, ended = map(int, m.groups())
        assert h == len(table)+1 and count > 0 and 0 <= ended <= count
        table[h] = count, ended
    total = sum(x for x,y in table.values())
    assert multiples == total // step
    assert 10 <= len(table) <= 51 and table[1] == (1,0)
    if replay:
        assert re.fullmatch(rf'REPLAY n=8 total={total} least_margin=[0-9.e+-]+',lines[-1])
    else:
        assert lines[-1] == f'PASS n=8 total={total}'
    return table

full = parse()
shards = [parse(i) for i in range(PARTS)]
assert max(map(len, shards)) == len(full)
for h, pair in full.items():
    if h < 10:
        assert all(s[h] == pair for s in shards)
    else:
        assert tuple(sum(s.get(h,(0,0))[k] for s in shards) for k in (0,1)) == pair
    print(h,*pair)
assert full[len(full)][0] == full[len(full)][1]
print('Agreed on',sum(x for x,y in full.values()),'visits, maximum size',len(full))
```

### FinalPeaks27.py

```python
"""Check the changed terminal and initial bounds. Keep Tail23check.py and its imports beside this file."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Tail23check as a
from fractions import Fraction as R
from math import comb
assert __debug__ and len(sys.argv) in (1,5)
b,q7,c,q8=map(R,sys.argv[1:] if len(sys.argv)==5 else ("1.5797","-1.91","1.50415","-1.675"))
assert 1<b<2 and 1<c<2 and q7<=R(-1702,1000) and q8<=R(-1558,1000)
t8=R(int((c**9-1)*1000),1000)
t9=R(int((c**10-1)*1000),1000)
for n,size,q,k,u,t in [
 (6,28,-1590,969,732,b**6),
 (7,42 if q7<=R(-19,10) else 35,q7*1000,1345,1345,b**7),
 (8,51,q8*1000,2040,2040,t8),
 (9,51,-1360,3100,3100,t9)]:
    cap=R(k,100)
    fee=sum(sorted([a.F[d] for d in range(1,n+1) for _ in range(comb(n,d))],reverse=True)[:size-1])
    assert R(fee,a.S)+R(q,1000)<=cap
    assert R(a.loghi(201*a.S)+a.P[-1]+a.ceil(a.K,100),a.S)<=cap
    assert R(a.b22.total(n-1,0)+a.F[1],a.S)+R(q,1000)<=cap
    assert cap<(t-1)*R(a.L,a.S)
    i,r=divmod(k-u,100)
    assert all((100-r)*x+r*y<=(a.S*3 if n==6 else 0)
               for x,y in zip(a.J[i],a.J[i+1]))
    print(n,'peak and initial allowance verified')
```

### Boost27c.py

```python
"""A fifth row for n=7,8. Check also J4 at d=8 for n=9. Put beside Tail23check.py."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Tail23check as t
from Tail23check import S,G,Dmax,loghi,ceil,potential,adj
boost={300:2,320:14,350:32,370:47,400:70,425:76,450:65,470:59,500:45,525:34,550:23,570:16}
J=t.J[-1]
Z=[boost.get(i*1000//S,0)*(S//1000) for i in G]
assert __debug__ and S==10**12
def check():
 vals=[potential(x)+a+b for x,a,b in zip(G,J,Z)]
 assert all(v<w for v,w in zip(vals,vals[1:]))
 assert max(Z)<S
 t.boxes(8)
 saved=t.increase,t.gain
 try:
  t.increase,t.gain=increase,{}
  for d in range(2,8):t.boxes(d)
 finally:
  t.increase,t.gain=saved
def increase(A,r,s,D,bill):
 den=S+r
 assert Dmax+A<=7*S
 # For D'<=.28 use earlier row and Z>=0.
 D=max(D,0,28*den//100-A)
 if D>Dmax:return True
 z=loghi(S+s)
 def at(x,y):
  # Each interpolation rounds down by less than 1/S.
  a,b=adj(x,Z),adj(y,Z)
  slack=bill+potential(x)+adj(x,J)-potential(y)-adj(y,J)-5
  return z*b<=S*slack and S*(b-a)+z*a<=S*slack
 if not at(D,ceil((D+A)*S,den)) or not at(Dmax,ceil((Dmax+A)*S,den)):return False
 for x in G:
  if D<x<Dmax and not at(x,ceil((x+A)*S,den)):return False
  q=x*den-S*A
  if D*S<q<Dmax*S and not at(q//S,x):return False
 return True
if __name__=='__main__':check()
```

### FeeBoost.py

```python
"""Extra fee phase for n=8 or 9. Tested independently of the fifth time phase."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Tail23check as t
from Tail23check import S,G,Dmax,loghi,ceil,potential,adj,F
raw={70:1,75:2,90:4,100:6,110:8,120:8,130:8,150:7,155:6,160:5,170:8,180:10,200:13,210:13,230:13,250:13,270:14,280:16,300:22,320:32,350:52,370:66,400:90,425:83,450:73,470:65,500:50,525:38,550:26,570:16}
T=195*S//100
J=t.J[-1]
Z=[raw.get(i*1000//S,0)*(S//1000) for i in G]
assert __debug__ and S==10**12
def check():
 vals=[potential(x)+a+b for x,a,b in zip(G,J,Z)]
 assert all(v<w for v,w in zip(vals,vals[1:]))
 assert max(Z)<S
 saved=t.increase,t.gain
 try:
  t.increase,t.gain=increase,{}
  for d in range(3,9):t.boxes(d)
 finally:
  t.increase,t.gain=saved
def increase(A,r,s,D,bill):
 den=S+r
 assert Dmax+A<=7*S
 D=max(D,0,6*den//100-A)
 if D>Dmax:return True
 z=bill+loghi(S+s)
 assert z in F[3:9] and z<T
 def at(x,y):
  a,b=adj(x,Z),adj(y,Z)
  slack=bill+potential(x)+adj(x,J)-potential(y)-adj(y,J)-5
  ok=z*b<=T*slack and T*(b-a)+z*a<=T*slack
  if not ok and s-r<10:raise ValueError((x/S,y/S,z/S,r/S,a/S,b/S,slack/S))
  return ok
 if not at(D,ceil((D+A)*S,den)) or not at(Dmax,ceil((Dmax+A)*S,den)):return False
 for x in G:
  if D<x<Dmax and not at(x,ceil((x+A)*S,den)):return False
  q=x*den-S*A
  if D*S<q<Dmax*S and not at(q//S,x):return False
 return True
if __name__=='__main__':check()
```

### RowsHigh.py

```python
"""Interpolation in total omitted fees after all degree-two insertions in n=8."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Tail23check as t
from Tail23check import S,G,Dmax,loghi,ceil,potential,adj,F
from bisect import bisect_right
from functools import cache
from fractions import Fraction as R
times=[0,20000,40000,60000,80000,100000,120000,140000,160000,173488,185000,198500]
raw=[
 [691,195,1784,2645,5305,6007,7200,8818,6759,991,1314,103,3038,4545,8422,6722,2157,1570,3572,6086,12371,19946,31053,38531,47563,53833,58323,61621,52534,40986,29216,19865,4265,3584,4405,5103,5207,5332,5509,5119,5130,4966,4852,4022,3907,3670,3291,2772,1854],
 [1359,332,1966,2756,6912,9133,11550,13858,13761,10849,7453,7771,4090,5797,8430,10369,7706,7121,4467,7838,14003,26201,47154,61784,82022,97017,86242,77752,59837,45803,32800,23326,7714,7124,7833,8521,8373,8390,8472,7987,7935,7726,7415,6251,5789,5154,4380,3513,2206],
 [1835,431,2094,2783,7189,9142,12326,15501,16297,15637,15269,14499,15804,13877,10964,10369,10311,10930,10860,8729,15417,26201,50290,70576,101219,101548,88545,79783,61834,47599,34559,25071,9436,8828,9519,10117,9872,9841,9873,9256,9166,8970,8546,7169,6469,5614,4667,3681,2273],
 [2145,505,2186,2914,7226,9179,12374,15732,16297,16730,16701,16387,18325,20345,23242,19529,13021,11451,14131,16635,22940,27875,51242,70724,107402,102421,89402,80626,62658,48304,35239,25738,10090,9470,10149,10760,10467,10409,10415,9713,9614,9438,8960,7480,6674,5736,4734,3717,2285],
 [2342,565,2256,2956,7336,9277,12536,15783,16297,16902,16825,16387,18325,20981,24918,25606,20841,19279,14838,16995,25034,35460,53634,72363,107812,102728,89701,80919,62942,48534,35459,25952,10298,9673,10347,10982,10668,10599,10593,9856,9753,9590,9091,7572,6729,5765,4748,3724,2288],
 [2470,617,2314,3025,7379,9316,12603,15877,16316,17071,16872,16387,18438,20981,24918,25744,26463,25808,24317,22206,25482,36823,61005,75830,110102,102822,89792,81007,63026,48601,35521,26012,10356,9730,10402,11050,10728,10655,10645,9896,9792,9635,9128,7596,6742,5771,4751,3726,2288],
 [2559,665,2365,3076,7430,9385,12659,15922,16357,17147,16957,16387,18545,20981,24918,25851,26463,25938,29649,31548,37225,38196,61005,82497,115026,102848,89817,81032,63050,48618,35538,26028,10371,9744,10416,11066,10744,10670,10659,9907,9802,9646,9138,7602,6745,5773,4752,3726,2288],
 [2627,711,2412,3079,7534,9416,12708,15986,16417,17198,17002,16387,18547,21321,24918,25948,26463,25939,29649,31548,38753,47212,64225,82497,116737,102855,89823,81038,63056,48622,35542,26032,10375,9748,10419,11069,10749,10674,10662,9909,9804,9649,9141,7604,6746,5773,4752,3726,2288],
 [2663,740,2442,3100,7574,9416,12731,16036,16423,17218,17026,16387,18596,21334,24918,26020,26463,25939,29649,31548,38980,51268,72421,87468,117204,102855,89823,81038,63056,48622,35542,26032,10375,9748,10419,11069,10749,10674,10662,9909,9804,9649,9141,7604,6746,5773,4752,3726,2288],
 [2663,962,3922,5242,9069,11974,14114,18010,18345,18265,19061,19026,20075,22638,27928,26284,28689,28458,30637,33295,41557,52175,77076,95394,119219,105316,92666,83975,65634,51070,37915,28321,12471,11278,11163,11069,10749,10674,10662,9909,9804,9649,9141,7604,6746,5773,4752,3726,2288],
 [2663,1754,4176,5863,11226,13721,17067,19536,21050,21102,20323,20039,22871,24486,29368,26824,29217,30507,33949,34652,43571,53927,78703,99733,120426,106453,93330,84273,65634,51070,37915,28321,12471,11278,11163,11069,10749,10674,10662,9909,9804,9649,9141,7604,6746,5773,4752,3726,2288]
]
rows=[[0]*len(G)]+[[0]+[v*10**6 for v in r]+[0]*(len(G)-50) for r in raw]
J=t.J[-1]
assert __debug__ and S==10**12
def shape(t0):
 if t0<=0:return (0,0,1)
 if t0>=times[-1]:return (len(times)-2,1,1)
 i=bisect_right(times,t0)-1
 return (i,t0-times[i],times[i+1]-times[i])
def fee_row(value):
 q=value*10**5
 assert q==int(q)
 i,a,b=shape(int(q))
 return [R(x*(b-a)+a*y,b) for x,y in zip(rows[i],rows[i+1])]

def check():
 last=[0]*len(G)
 assert times==sorted(set(times)) and times[0]==0 and len(times)==len(rows)
 for i,row in enumerate(rows):
  assert max(row)<=190*S//1000
  if i:assert max(v-u for v,u in zip(row,last))<=(times[i]-times[i-1])*10**7
  assert len(row)==len(G) and all(v>=u for v,u in zip(row,last))
  vals=[potential(x)+a+b for x,a,b in zip(G,J,row)]
  assert all(v<w for v,w in zip(vals,vals[1:]))
  assert vals[-1]<2*S
  last=row
 saved=t.increase,t.gain
 try:
  t.increase,t.gain=increase,{}
  for d in range(3,8):t.boxes(d)
 finally:
  t.increase,t.gain=saved
@cache
def points(f):
 assert f in F[3:8] and f%10**7==0
 hi=173488 if f==F[3] else times[-1]+f//10**7
 q=f//10**7
 result=[]
 for ts in sorted(set(times+[v+q for v in times]+[hi])):
  if ts>hi:continue
  i,b,s=shape(ts-q)
  j,d,u=shape(ts)
  result.append((i,(s-b)*u,b*u,j,(u-d)*s,d*s,s*u,ts))
 return result
def increase(A,r,s,D,bill):
 den=S+r
 assert Dmax+A<=7*S
 D=max(D,0,-A)
 if D>Dmax:return True
 z=bill+loghi(S+s)
 pars=points(z)
 def at(x,y):
  slack=bill+potential(x)+adj(x,J)-potential(y)-adj(y,J)-5
  if slack>190*S//1000:return True
  a=[adj(x,row) for row in rows]
  b=[adj(y,row) for row in rows]
  for i,u,v,j,w,h,q,ts in pars:
   if b[j]*w+b[j+1]*h>a[i]*u+a[i+1]*v+q*slack:
    if s-r<10:raise ValueError((x/S,y/S,z/S,r/S,ts,slack/S))
    return False
  return True
 if not at(D,ceil((D+A)*S,den)) or not at(Dmax,ceil((Dmax+A)*S,den)):return False
 for x in G:
  if D<x<Dmax and not at(x,ceil((x+A)*S,den)):return False
  q=x*den-S*A
  if D*S<q<Dmax*S and not at(q//S,x):return False
 return True
if __name__=='__main__':check()
```

### Final27.py

```python
"""Grouped openings with a pivot-bit correction. Python 3.10+, python -IB Final27.py [b Q7 c Q8].
Requires the terminal rows, FinalPeaks27.py, Boost27c.py, FeeBoost.py and RowsHigh.py.
Keep the pinned twoopen.py from sturdy4days next to this file (LF).
Only hints() and pivot_hints() use floats. Every selected line is recomputed with bounds.
"""
from pathlib import Path
import sys, hashlib
here=Path(__file__).resolve().parent
assert hashlib.sha256((here/'twoopen.py').read_bytes()).hexdigest()=='0c5eb030ec35ff651d912ec8e269637341798daf800627b5c8840f61025fc617'
sys.path.insert(0,str(here))
import twoopen as a
from twoopen import F,comb,prod,charge,lo,hi,root,rootlo,Q,L,potential,fees,B
assert __debug__ and len(sys.argv) in (1,5)
b,q7,c,q8=map(F,sys.argv[1:] if len(sys.argv)==5 else ("1.5797","-1.91","1.50415","-1.675"))
assert 1<b<2 and 1<c<2 and q7<=F(-1702,1000) and q8<=F(-1558,1000)
t8=F(int((c**9-1)*1000),1000)
t9=F(int((c**10-1)*1000),1000)
from Boost27c import Z,S
from twoopen import G,value
import Boost27c
assert [i*S//1000 for i in G]==Boost27c.G
assert [j*999*S//10**10 for j in a.J]==Boost27c.J

from math import log1p,log,exp
a.bud[8]=q8
a.bud[9]=F(-136,100)
a.start[9]=a.peak[9]=F(31)
a.start[8]=a.peak[8]=F(204,10)
import FeeBoost as fb
import RowsHigh as rows
assert rows.J==fb.J and rows.G==fb.G and rows.S==S
assert a.bud[7]==F(-167,100)
a.bud[7]=q7
a.start[6]=F(732,100)
a.bud[6]=F(-156,100)
a.start[7]=a.peak[7]=F(1345,100)
a.peak[6]=F(969,100)
# The fee phase starts late enough to use J4 or the trivial bound 2.
assert fb.J==Boost27c.J and fb.G==Boost27c.G and S==fb.S and fb.T>0
assert all(0<=x<fb.T for x in fb.Z)
assert 10**5*(charge(8,2)-fees[2]-charge(8,3)+fees[3])==173488
assert all(fees[d]<=fees[3] for d in range(3,9))
assert max(potential(F(g,1000),True)+F(z,S) for g,z in zip(G,fb.Z))<=2
for dim in (8,9):
 omitted=charge(dim,2)-fees[2]+fees[3]
 assert a.bud[dim]+charge(dim,0)-omitted>=a.start[dim]+4+2
target={6:b**6,7:b**7,8:t8,9:t9}
def delta(n):return F(1,{6:42,7:384,8:4096,9:4096}[n])
assert __debug__ and a.bud[6]==F(-156,100) and a.bud[7]==q7
def lam(p,upper=False):
 assert 0<=p<1
 return (hi if upper else lo)(p.denominator,p.denominator-p.numerator)
def kl(m,z):
 if m>=z:return 0
 r=(1-m)/(1-z)
 value=(1-m)*hi(r.numerator,r.denominator)
 if m:
  r=z/m
  value-=m*lo(r.numerator,r.denominator)
 return value

def mass(n,s,t):
 assert s in (3,4,5) and s-1<=t<n
 U=1+F(comb(s,2)+4,6)*delta(n)
 H=F(5,3)
 d=1+F(t,2)*rootlo(F(2,3)**(s-1),t)-U
 assert d>0
 return U,H,d

def line(n,s,t,l,u,p,z,v):
 k=s-1
 h=t-k
 assert 0<p<1 and v>=0 and 0<=l<=u<=1
 assert 0<=z<1 and (h>0 or (z==0 and l==u==1))
 U,H,d=mass(n,s,t)
 A=lam(p)
 C=lam(rootlo(z,h)) if h else 0
 cost=max(r*lam(p**k,True)+kl(r,z) for r in (l,u))
 Y=A+int(Q*v*H)
 X=t*root(A**k*C**h,t)//2+int(Q*v*d)
 return s*root(Y**k*X,s),(cost+Q*v*U).__ceil__()

# Untrusted search for convenient supporting lines.
def nm(f,x,b,scale,num=80):
 def g(x):
  x=tuple(max(y[0],min(y[1],v)) for y,v in zip(b,x))
  return f(*x),x
 points=[g(x)]
 n=len(x)
 for i in range(n):
  y=list(x)
  y[i]+=scale[i]
  points.append(g(y))
 for j in range(num):
  points.sort()
  a=points[0];d=points[-1]
  if j>20 and d[0]-a[0]<1e-11:break
  center=tuple(sum(w[1][i] for w in points[:-1])/n for i in range(n))
  def step(t):
   return g([c+t*(c-u) for c,u in zip(center,d[1])])
  z=step(1)
  if z<a:z=min(z,step(2))
  elif z>=points[-2]:
   y=step(.5 if z<d else -.5)
   if y>=min(z,d):
    points=[a]+[g([(c+v)/2 for c,v in zip(a[1],z[1])]) for z in points[1:]]
    continue
   z=y
  points[-1]=z
 return min(points)


def hints(n,s,t,left,right,R):
 k=s-1
 h=t-k
 l,u=float(left),float(right)
 V,H,d=map(float,mass(n,s,t))
 def optimal(p,z,v):
  if not h:z=0
  A=-log1p(-p)
  C=-log1p(-z**(1/h)) if h else 0
  def kl(r):
   if r>=z:return 0
   return (r*log(r/z) if r else 0.)+(1-r)*log((1-r)/(1-z))
  term=-log1p(-p**k)
  cost=max(r*term+kl(r) for r in (l,u))
  Y=A+v*H
  X=t/2*(A**k*C**h)**(1/t)+v*d
  return cost+v*V - s*(Y**k*X)**(1/s)*R
 grid=((.0001,.9999),(.0001,.9999),(0,40))
 out=min(nm(optimal,(p0,z0,v0),grid,(.1,.04*u+.03,.15),70) for p0,z0,v0 in [(.65,max(.4,min(.98,l+.02)),.01),(.45,max(.6,min(.96,l+.06)),.2)])
 p,z,v=(F(int(x*10000),10000) for x in out[1])
 return p,z if h else F(0),v

# Pivot dual on m in [l,u] and f/(1-m) in [a0,b0].
# At m=1 any value of the second parameter gives f=r=0.
def corners(l,u,a0,b0):
 for m in (l,u):
  for w in (a0,b0):
   yield m,(1-m)*w,(1-m)*(1-w)

def pivot_slope(n,s,t,Y0,X0,v):
 if s!=4:
  V,H,d=mass(n,s,t)
  return s*root((Y0+int(Q*v*H))**(s-1)*(X0+int(Q*v*d)),s)
 # Sharper recipient count at s=4. Use the smallest of the four slopes.
 V=mass(n,s,t)[0]
 out=[]
 for j in range(4):
  H=1+rootlo(F(2,3)**(6-j),6)
  d=1+F(t,2)*rootlo(F(2,3)**j,t)-V
  assert d>0
  out.append(s*root((Y0+int(Q*v*H))**3*(X0+int(Q*v*d)),s))
 return min(out)

def pivot_line(n,s,t,l,u,a0,b0,p,z,v,b,c):
 k=s-1
 h=t-k
 assert h>0 and 0<=l<=u<=1 and 0<=a0<=b0<=1
 assert 0<p<1 and 0<z<1 and v>=0 and 0<b<1 and 0<c<1
 U,H,d=mass(n,s,t)
 # p denotes p1, z denotes q^h. Quantize p0 and q downwards.
 A=1-(1-b)*c
 Y=lam(rootlo(1-b*(1-p**k)/A,k))
 X=t*root(lam(p)**k*lam(rootlo(z,h))**h,t)//2
 weights=(b*(1-p**k),(1-c)*(1-z),1-A)
 def cost(triple):
  return sum(x*(lam(1-y,True)-lam(1-x)) for x,y in zip(triple,weights) if x)
 worst=max(cost(T) for T in corners(l,u,a0,b0))
 return pivot_slope(n,s,t,Y,X,v),(worst+Q*v*U).__ceil__()

def pivot_hints(n,s,t,l,u,a0,b0,R):
 k=s-1
 h=t-k
 V,H,d=map(float,mass(n,s,t))
 rates=[(H,d)]
 if s==4:rates=[(1+(2/3)**((6-j)/6),1+t/2*(2/3)**(j/t)-V) for j in range(4)]
 pts=[(*T,sum(x*log(x) for x in T if x)) for T in corners(float(l),float(u),float(a0),float(b0))]
 def opt(p,z,v,b,c):
  A=1-(1-b)*c
  Y=-log1p(-(1-b*(1-p**k)/A)**(1/k))
  X=t/2*((-log1p(-p))**k*(-log1p(-z**(1/h)))**h)**(1/t)
  M=log(b*(1-p**k))
  F0=log((1-c)*(1-z))
  R0=log((1-b)*c)
  cost=max(a-x*M-y*F0-r*R0 for x,y,r,a in pts)
  return cost+v*V-s*min((Y+v*H1)**k*(X+v*d1) for H1,d1 in rates)**(1/s)*R
 m,w=float((l+u)/2),float((a0+b0)/2)
 f=(1-m)*w
 eps=.000001
 bounds=((eps,1-eps),(.0001,18.),(0.,40.),(.0001,18.),(eps,1-eps))
 start=(.61,min(14.,-log(max(.0000001,.6*(1-m)))),.001,-log(max(.0000001,1-m/(1-f))),1-w)
 def cv(p,z,v,b,c):
  return p,1-exp(-z),v,1-exp(-b),c
 out=nm(lambda *args:opt(*cv(*args)),start,bounds,(.06,.48,.12,.4,.06),146)
 return [F(int(x*10**10),10**10) for x in cv(*out[1])]

def pivot_group(n,s,t,cap,top,l,u):
 todo=[(l,u,F(0),F(1))]
 count=leaves=0
 while todo:
  l,u,a0,b0=todo.pop()
  z=cover(cap,top,True,set(),(n,s,t,l,u,a0,b0))
  if z:
   count+=1
   leaves+=z
   continue
  assert max(u-l,b0-a0)<=1 and max(u-l,b0-a0)>F(1,1024),(n,s,t,l,u,a0,b0)
  if u-l>=(b0-a0)*(1-l):
   w=(l+u)/2
   todo.extend([(l,w,a0,b0),(w,u,a0,b0)])
  else:
   w=(a0+b0)/2
   todo.extend([(l,u,a0,w),(l,u,w,b0)])
 return count,leaves

def cover(cap,top,late,lines,profile=None,n=0,s=0,optimize=True):
 if profile:n,s,t=profile[:3]
 thetaFee=0
 curr=None
 if n>=8 and late:
  Rfees=charge(n,s)+(charge(n-1,t) if profile else 0)
  if n==8:curr=rows.fee_row(charge(n,2)-fees[2]-Rfees)
  thetaFee=min(F(1),max(F(0),(charge(n,2)-fees[2]-Rfees)*S/fb.T))
 pending=[(F(0),top,0)]
 leaves=0
 while pending:
  x,y,h=pending.pop()
  p,q=x.numerator,x.denominator
  def accepts(y=y):
   D=F(max([0]+[u*p-v*q for u,v in lines]),Q*q)
   T=potential(D,late)
   if (profile and profile[0]==7) or (n==7 and late):
    dim=profile[0] if profile else n
    theta=min(F(1),max(F(0),target[dim]*L+F(lo(y.denominator,2*y.numerator),Q)-a.start[dim]-4))
    T+=theta*value(G,Z,1000*D)/S
   if thetaFee:T+=max(thetaFee*value(G,fb.Z,1000*D),value(G,curr,1000*D) if curr else F(0))/S
   return -F(lo(y.denominator,y.numerator),Q)-T<cap
  if not optimize and x and not accepts(x):return 0
  if optimize and not accepts() and profile:
   if len(profile)==7:
    lines.add(pivot_line(*profile,*pivot_hints(*profile,float(x))))
   else:
    lines.add(line(*profile,*hints(*profile,float(x))))
   if x and not accepts(x) and len(profile)==7:
    old=profile[:5]
    lines.add(line(*old,*hints(*old,float(x))))
   if x and not accepts(x):return 0
  if accepts():
   leaves+=1
   continue
  if h>=18:return 0
  m=(x+y)/2
  pending.extend([(x,m,h+1),(m,y,h+1)])
 return leaves

def grouped(n,s,t,cap):
 k=s-1
 assert k<=t<n
 assert s in (3,4,5)
 # For the crude R bound only, charge 2/3 to every internal edge.
 H=F(5,3)
 U=1+F(comb(s,2)+4,6)*delta(n)
 d=1+F(t,2)*rootlo(F(2,3)**k,t)-U
 top=F(283,1000)
 assert (s*top)**s*d*H**k>=U**s
 todo=[(F(0 if t>k else 1),F(1))]
 count=leaves=0
 while todo:
  l,u=todo.pop()
  z=cover(cap+charge(n-1,t),top,True,set(),(n,s,t,l,u))
  if z:
   count+=1
   leaves+=z
   continue
  if t>k and u-l<=F(1,16):
   c,lvs=pivot_group(n,s,t,cap+charge(n-1,t),top,l,u)
   count+=c
   leaves+=lvs
   continue
  assert u-l>F(1,4096),(n,s,t,l,u)
  todo.extend([(l,(l+u)/2),((l+u)/2,u)])
 return count,leaves

def starts():
 # For each n the weight of a singleton is at most 2^v.
 # Require 3 delta 2^(target[n]-1-v) >= 1 for s>=3.
 for n,v,r in [(6,1+F(9698,1000),3),(7,1+target[6],7),(8,1+target[7],11),(9,1+target[8],11)]:
  assert target[n]-1-r>=v
  if n==6:assert target[n]-1-v>=F(382,100) and 3**100*2**382>=42**100 and 2**482>=28**100
  else: assert delta(n)*3*2**r>=1
 T=F(21,10)
 assert 1+2/T<=T and 1+(1+1/T)**2/T<=T
 profiles=leaves=boxes=0
 for n in (6,7,8,9):
  assert (target[n]-1)*L>a.peak[n] and target[n]*L+F(lo(500,283),Q)>a.start[n]+4
  for s in range(1,n+1):
   cap=(target[n]-1)*L-a.bud[n]-charge(n,0)+charge(n,s)
   if s==1 or (n==9 and s not in (4,5,6,7)):
    assert B[s]<cap
    continue
   if s in (3,4) or (7<=n<=9 and s==5):
    for t in range(s-1,n):
     c,l=grouped(n,s,t,cap)
     print(n,s,t,c,l,flush=True)
     boxes+=c
     leaves+=l
     profiles+=1
    continue
   if s==2:
    eta=F(1,{6:28,7:256,8:2048}[n])
    assert eta==F(1,28) if n==6 else eta>=F(1,2**{7:8,8:12}[n])
    M=T*(1+3*eta/2)/(1+T)
    top=F(1,2)
   else:
    top=F({5:132,6:103,7:84,8:69}[s],1000)
    assert (2*s*top)**s*prod(4+max(1,i)for i in range(s))>=F(802,100)**s
    M=F(1)
   nodes=cover(cap,top,s!=2,a.direct(s,M),n=n,s=s)
   assert nodes,(n,s)
   profiles+=1
   leaves+=nodes
 assert profiles==57
 print('profiles, boxes, R leaves:',profiles,boxes,leaves)

def finish():
 assert a.bud[8]==q8 and 8*hi(2,1)<F(555,100)*Q
 assert all(x>=0 for x in fees)
 assert L>0 and 10*hi(2,1)<=F(694,100)*Q
 slopes=[F(y-x,1000*(v-u)) for x,y,u,v in zip(a.P,a.P[1:],a.grid,a.grid[1:])]
 assert min(slopes)>=0 and max(slopes)<=F(13,4)
 # The ordinary insertion estimate for degree 10 in dimension 11.
 assert 101*hi(101,100)+hi(100,1)<F(57,10)*Q
 assert F(1,100)+F(13,4)*F(57,1000)<F(1,5)
 assert 10*a.C>F(57,10)*Q and lo(11,1)>2*Q
 assert fees[-1]==0 and len(fees)==11
 fees[-1:]=[F(1,5),F(0)]
 B.append(-2)
 # Ordinary openings in dimensions 10-11. In dimension 10 the fee
 # change at the full outmap cancels exactly in the two sums.
 for n,t,q in [(10,F(8635,100),F(-85,100)),(11,F(131),F(5583,10000))]:
  target[n]=t
  u,s=max((1+(q+charge(n,0)-charge(n,d)+B[d])/L,d) for d in range(1,n+1))
  assert u<t and len(fees)==12
  print(n,s,'maximum less than or equal to', (u*10**6).__ceil__(),'/ 1000000')
 target.update({0:0,1:1,2:2,3:F(15,4),4:F(6029,1000),5:F(9698,1000)})

 for n in range(12):
  assert target[n]<=b**n and target[n]+1<=c**(n+1)
 tail=F(694,1000)*F(37,5)/5*(12+F(199,200))*F(5,4)**12
 assert tail<=b**12 and tail+1<=c**13
 assert F(5,4)*(13+F(199,200))<=min(b,c)*(12+F(199,200))
 print('Passed finite comparisons and tail ratios.',b,c)
if __name__=='__main__':
 starts()
 finish()
```

### ShortFee.py

```python
"""Interpolation in total omitted fees after all degree-two insertions in n=7."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Tail23check as t
from Tail23check import S,G,Dmax,loghi,ceil,potential,adj,F
from bisect import bisect_right
from functools import cache
from fractions import Fraction as R
times=[0,20000,40000,60000,80000,100000]
raw=[
 [696,197,1803,2674,5361,6084,7260,8913,3527,1931,1328,105,3070,4913,8510,6794,2182,1585,3610,6150,12501,20156,31380,19987],
 [1376,335,1988,2754,7038,9215,11697,14127,13469,7696,5996,5385,4610,5443,8644,10257,10649,5923,5090,7921,14306,26667,35836,20618],
 [1859,432,2116,2842,7224,9254,12402,15741,16491,15981,15390,14701,14619,14006,13921,10424,10649,9860,13015,11641,15634,28446,35837,20629],
 [2173,503,2207,2905,7351,9308,12546,15913,16491,16573,16992,16650,18641,20660,23479,21788,14436,11627,14091,16412,21537,28446,35837,20629],
 [2372,560,2275,2976,7415,9371,12609,16015,16491,17048,17109,16650,18641,20818,25551,25952,26177,21996,16379,17749,25328,36686,35837,20629]
]
rows=[[0]*len(G)]+[[0]+[v*10**6 for v in r]+[0]*(len(G)-25) for r in raw]
J=t.J[-1]
assert __debug__ and S==10**12
def shape(t0):
 if t0<=0:return (0,0,1)
 if t0>=times[-1]:return (len(times)-2,1,1)
 i=bisect_right(times,t0)-1
 return (i,t0-times[i],times[i+1]-times[i])
def fee_row(value):
 q=value*10**5
 assert q==int(q)
 i,a,b=shape(int(q))
 return [R(x*(b-a)+a*y,b) for x,y in zip(rows[i],rows[i+1])]

def check():
 last=[0]*len(G)
 assert times==sorted(set(times)) and times[0]==0 and len(times)==len(rows)
 for i,row in enumerate(rows):
  assert max(row)<=190*S//1000
  if i:assert max(v-u for v,u in zip(row,last))<=(times[i]-times[i-1])*10**7
  assert len(row)==len(G) and all(v>=u for v,u in zip(row,last))
  vals=[potential(x)+a+b for x,a,b in zip(G,J,row)]
  assert all(v<w for v,w in zip(vals,vals[1:]))
  assert vals[-1]<2*S
  last=row
 saved=t.increase,t.gain
 try:
  t.increase,t.gain=increase,{}
  for d in range(3,7):t.boxes(d)
 finally:
  t.increase,t.gain=saved
@cache
def points(f):
 assert f in F[3:8] and f%10**7==0
 hi=times[-1]+f//10**7
 q=f//10**7
 result=[]
 for ts in sorted(set(times+[v+q for v in times]+[hi])):
  if ts>hi:continue
  i,b,s=shape(ts-q)
  j,d,u=shape(ts)
  result.append((i,(s-b)*u,b*u,j,(u-d)*s,d*s,s*u,ts))
 return result
def increase(A,r,s,D,bill):
 den=S+r
 assert Dmax+A<=7*S
 D=max(D,0,-A)
 if D>Dmax:return True
 z=bill+loghi(S+s)
 pars=points(z)
 def at(x,y):
  y=min(y,4*S//10)
  penalty=ceil(17*max(0,loghi(S+s)-19*S//100),100) if x>=4*S//10 else 0
  slack=bill-penalty+potential(x)+adj(x,J)-potential(y)-adj(y,J)-5
  if slack>190*S//1000:return True
  a=[adj(x,row) for row in rows]
  b=[adj(y,row) for row in rows]
  for i,u,v,j,w,h,q,ts in pars:
   if b[j]*w+b[j+1]*h>a[i]*u+a[i+1]*v+q*slack:
    if s-r<10:raise ValueError((x/S,y/S,z/S,r/S,ts,slack/S))
    return False
  return True
 if not at(D,ceil((D+A)*S,den)) or not at(Dmax,ceil((Dmax+A)*S,den)):return False
 for x in G:
  if D<x<Dmax and not at(x,ceil((x+A)*S,den)):return False
  q=x*den-S*A
  if D*S<q<Dmax*S and not at(q//S,x):return False
 return True
if __name__=='__main__':check()
```

### Extra27.py

```python
"""Optional tightening of Final27.py. Run the main proof first, then
python -IB ShortFee.py and python -IB Extra27.py in fresh processes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
assert __debug__ and len(sys.argv)==1
import Final27 as main
from Final27 import (F,L,Q,lo,hi,comb,prod,G,S,Z,fees,B,a,target,charge,
                     rows,value,potential,grouped,pivot_line,pivot_hints,line,hints)
import ShortFee as short
b=F(15795,10000)
assert main.q7==F(-191,100) and main.b==F(15797,10000)
assert main.c==F(150415,100000)
assert short.G==rows.G and short.S==S and short.J==rows.J
def delta(n):return F(1,{6:42,7:380,8:4096,9:4096}[n])
def changes():
 main.delta=delta
 main.cover=cover
 main.b=b
 target.update({6:b**6,7:b**7})
 a.start[6]=F(765,100)
 a.bud[6]=F(-1581,1000)
 a.start[7]=a.peak[7]=F(1342,100)
 t=short.t
 for n,size,q in ((6,28,F(-159,100)),(7,42,main.q7)):
  K=a.peak[n]
  fee=sum(sorted([t.F[d] for d in range(1,n+1) for _ in range(comb(n,d))],reverse=True)[:size-1])
  assert F(fee,S)+q<=K
  assert F(t.loghi(201*S)+t.P[-1]+t.ceil(t.K,100),S)<=K
  assert F(t.b22.total(n-1,0)+t.F[1],S)+q<=K
  offset=K-a.start[n]
  i=int(offset)
  assert all(F(x+(y-x)*(offset-i),S)<=a.bud[n]-q for x,y in zip(t.J[i],t.J[i+1]))
 U=F(104,100)
 assert U<charge(7,2)-fees[2] and fees[3]==max(fees[3:7])
 assert all(v==0 for r in short.rows for v,x in zip(r,t.G) if 5*x>=2*S)
 assert max(v-w for v,w in zip(t.J[4],t.J[3]))<=17*S//100
 assert fees[3]<F(19,100) and hi(2,1)<Q
 assert a.bud[7]+charge(7,0)-U>a.start[7]+F(419,100)+potential(F(2,5),True)

def cover(cap,top,late,lines,profile=None,n=0,s=0,optimize=True):
 if profile:n,s,t=profile[:3]
 assert n in (6,7)
 if n==7 and late:curr7=short.fee_row(F(104,100)-charge(n,s)-(charge(n-1,t) if profile else 0))
 pending=[(F(0),top,0)]
 leaves=0
 while pending:
  x,y,h=pending.pop()
  p,q=x.numerator,x.denominator
  def accepts(y=y):
   D=F(max([0]+[u*p-v*q for u,v in lines]),Q*q)
   T=potential(D,late)
   if n==7 and late:
    theta=min(F(1),max(F(0),target[7]*L+F(lo(y.denominator,2*y.numerator),Q)-a.start[7]-4))
    T+=max(theta*value(G,Z,1000*D),value(G,curr7,1000*D))/S
   if n==6 and late:
    theta=min(F(1),max(F(0),target[6]*L+F(lo(y.denominator,2*y.numerator),Q)-a.start[6]-3))
    T-=(1-theta)*(value(G,rows.J,1000*D)-value(G,rows.t.J[3],1000*D))/S
   return -F(lo(y.denominator,y.numerator),Q)-T<cap
  if not optimize and x and not accepts(x):return 0
  if optimize and not accepts() and profile:
   if len(profile)==7:
    lines.add(pivot_line(*profile,*pivot_hints(*profile,float(x))))
   else:
    lines.add(line(*profile,*hints(*profile,float(x))))
   if x and not accepts(x) and len(profile)==7:
    old=profile[:5]
    lines.add(line(*old,*hints(*old,float(x))))
   if x and not accepts(x):return 0
  if accepts():
   leaves+=1
   continue
  if h>=18:return 0
  m=(x+y)/2
  pending.extend([(x,m,h+1),(m,y,h+1)])
 return leaves

def starts():
 # For each n the weight of a singleton is at most 2^v.
 # Require 3 delta 2^(target[n]-1-v) >= 1 for s>=3.
 for n,v,r in [(6,1+F(9698,1000),3),(7,1+target[6],6),(8,1+target[7],11),(9,1+target[8],11)]:
  assert target[n]-1-r>=v
  if n==6:assert target[n]-1-v>=F(382,100) and 3**100*2**382>=42**100 and 2**482>=28**100
  elif n==7:assert target[n]-1-v>=F(699,100) and 3**100*2**699>=380**100 and 2**799>=252**100
  else: assert delta(n)*3*2**r>=1
 T=F(21,10)
 assert 1+2/T<=T and 1+(1+1/T)**2/T<=T
 profiles=leaves=boxes=0
 for n in (6,7):
  assert (target[n]-1)*L>a.peak[n] and target[n]*L+F(lo(500,283),Q)>a.start[n]+(3 if n==6 else 4)
  for s in range(1,n+1):
   cap=(target[n]-1)*L-a.bud[n]-charge(n,0)+charge(n,s)
   if s==1:
    assert B[s]<cap
    continue
   if s in (3,4) or (n==7 and s==5):
    for t in range(s-1,n):
     c,l=grouped(n,s,t,cap)
     boxes+=c
     leaves+=l
     profiles+=1
    continue
   if s==2:
    eta=F(1,{6:28,7:252}[n])
    M=T*(1+3*eta/2)/(1+T)
    top=F(1,2)
   else:
    top=F({5:132,6:103,7:84,8:69}[s],1000)
    assert (2*s*top)**s*prod(4+max(1,i)for i in range(s))>=F(802,100)**s
    M=F(1)
   nodes=cover(cap,top,s!=2,a.direct(s,M),n=n,s=s)
   assert nodes,(n,s)
   profiles+=1
   leaves+=nodes
 assert profiles==25
 print('profiles, boxes, R leaves:',profiles,boxes,leaves)


if __name__=='__main__':
 changes()
 starts()
 main.finish()
```

### Fixed27.py

```python
"""Deterministic replay from plain-text rational proposals.
Use python3 -IB Fixed27.py main and then python3 -IB Fixed27.py extra.
Every profile key is supplied by the original recursive partition.
An absent key forces subdivision. Every supplied key must be used.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
assert __debug__ and len(sys.argv)==2 and sys.argv[1] in ('main','extra')
mode=sys.argv.pop()
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import Final27 as base
if mode=='extra':
    import Extra27 as case
    case.changes()
else:
    case=base
table={}
for row in (here/('Fixed27-'+mode+'.txt')).read_text('ascii').splitlines():
    fields=row.split()
    if fields[0]=='@':
        key=tuple(map(int,fields[1:4]))+tuple(map(F,fields[4:]))
        assert len(key) in (5,7) and key not in table
        table[key]=[]
    else:
        values=list(map(int,fields))
        assert len(values)==3 or (len(values)==5 and len(key)==7)
        table[key].append(values)
assert len(table)==(200 if mode=='main' else 94)
original=base.cover
names=set()
used=0
def exact(cap,top,late,lines,profile=None,n=0,s=0):
    global used
    if profile is None:
        return original(cap,top,late,lines,None,n,s,False)
    assert not lines and late
    if profile not in table:return 0
    assert profile not in names
    names.add(profile)
    for values in table[profile]:
        if len(values)==3:
            line=base.line(*profile[:5],*(F(x,10**4) for x in values))
        else:
            line=base.pivot_line(*profile,*(F(x,10**10) for x in values))
        lines.add(line)
    used+=len(lines)
    answer=original(cap,top,late,lines,profile,n,s,False)
    assert answer>0,profile
    return answer
base.cover=case.cover=exact
case.starts()
base.finish()
assert names==set(table)
print(mode,len(names),'boxes using',used,'lines')
```

### Fixed27-main.txt

```text
@ 6 3 2 1 1
2694 0 0
@ 6 3 3 31/32 1 0 1
5099 9870 0
6081306992 9911075043 618812793 9744964768 2585344647
@ 6 3 3 61/64 31/32 1/2 1
5867919182 9663977301 406670 9723826436 2332404456
5334354161 9628813324 0 9675129092 2216607500
@ 6 3 3 15/16 61/64 1/2 1
5811557254 9394962324 21969588 9576412878 2631264911
@ 6 3 3 61/64 31/32 0 1/2
5799548736 9908978251 239125179 9564117762 4551263033
5297308166 9874082992 15851603 9487460879 4955619356
@ 6 3 3 15/16 61/64 1/4 1/2
5305032789 9729825152 4210709 9426766608 4428902993
5480718882 9709576788 443184277 9482320139 4595713802
@ 6 3 3 15/16 61/64 0 1/4
5626483946 9922570646 0 9307574952 5470002147
@ 6 3 3 7/8 15/16 1/2 1
6852363917 9221981217 11275978715 9336125398 2160575634
4393927575 7688077610 1809295 9419969178 3462284305
@ 6 3 3 29/32 15/16 1/4 1/2
6050035216 9626501878 366599000 9335013014 4865942053
5130205172 9553668402 16077215 9246647873 4934819046
@ 6 3 3 29/32 15/16 0 1/4
5725338681 9825783382 6314476 9263406641 7241235839
@ 6 3 3 7/8 29/32 1/4 1/2
5704570288 9348104464 1680064 8954129476 5117615452
@ 6 3 3 7/8 29/32 0 1/4
5843030968 9722363309 0 8860347137 7119074688
@ 6 3 3 13/16 7/8
6267 8995 0
5579 8875 0
@ 6 3 3 3/4 13/16
6049 8447 0
@ 6 3 3 1/2 3/4
7150 7754 0
5537 7045 0
@ 6 3 3 0 1/2
8089 4121 0
@ 6 3 4 31/32 1 0 1
6225455715 9985700602 3748165704 9886516361 1118962648
4934 9865 0
@ 6 3 4 15/16 31/32 0 1
4704 9632 0
6923773164 9948534657 13546304680 9610898441 1172242811
5403 9669 0
@ 6 3 4 7/8 15/16 1/2 1
3901690037 7736081391 276828 9348847136 3314989862
6430971263 9288206757 5845338955 9359210441 2173391516
5930020356 9183128949 1889887960 9369840327 2447529368
@ 6 3 4 29/32 15/16 0 1/2
4591731365 9705817657 730763 8910215337 5158414736
9626290809 9999999570 388951885694 9628620506 3056779643
6148217158 9800056799 899493394 8919522306 4253544694
@ 6 3 4 7/8 29/32 1/4 1/2
4394126835 9255925168 957 8890158167 5308105314
6823687227 9682699030 7921824007 8856062112 3624345045
@ 6 3 4 7/8 29/32 0 1/4
6831214194 9971410547 2130490619 8544263051 5445557217
5615236374 9828818549 0 8682878819 5527724792
@ 6 3 4 13/16 7/8 1/2 1
5386694031 4506979384 400000000000 9628282081 935614890
4280711617 5726647901 26637 8735346970 3450725316
@ 6 3 4 13/16 7/8 1/4 1/2
4184735489 8226060220 0 8548107456 5453670289
6822984922 9467914041 6280924317 8583258303 3881799422
@ 6 3 4 13/16 7/8 0 1/4
9396068323 9999999143 36184581807 8041726560 6028875482
5708326186 9695627385 93673392 8359323738 6379215506
@ 6 3 4 3/4 13/16
5150 8298 0
8481 9282 399944
6599 8599 0
@ 6 3 4 1/2 3/4
5624 7080 0
8962 8930 400000
7263 7813 0
@ 6 3 4 0 1/2
8784 5227 9
@ 6 3 5 3/4 1
4987 8861 0
6337 9185 8294
@ 6 3 5 1/2 3/4
6380 7397 0
7759 8091 2926
@ 6 3 5 0 1/2
9998 8821 400000
6722 2597 0
@ 6 4 3 1 1
8216 0 26881
5336 0 0
@ 6 4 4 1/2 1
7002 7929 0
7820 8458 14892
5273 6914 0
@ 6 4 4 0 1/2
9198 5300 0
@ 6 4 5 1/2 1
7390 8176 1604
9999 9999 400000
5938 7288 0
@ 6 4 5 0 1/2
9262 5489 0
@ 7 3 2 1 1
@ 7 3 3 3/4 1
5555 8999 0
@ 7 3 3 1/2 3/4
6453 7429 0
@ 7 3 3 0 1/2
8080 4108 0
@ 7 3 4 31/32 1 0 1
4757 9860 0
9335579708 9999999842 399540024690 9999836779 58462115
@ 7 3 4 15/16 31/32 0 1
4704 9632 0
7977936005 9990100567 399465631798 9458829465 9583651432
5403 9669 0
@ 7 3 4 7/8 15/16 1/2 1
3866316144 7792699137 6676774 9347779744 3287675321
6365118363 9264491140 11280524836 9383826170 2301021881
@ 7 3 4 29/32 15/16 0 1/2
4576463427 9682761153 30163138 8890963714 5336229228
9711495179 9999999846 398843040733 9455834082 4009256616
@ 7 3 4 7/8 29/32 1/4 1/2
4395756052 9253627544 0 8890753315 5316987839
7380914290 9948715265 22695773334 8931381757 3841913363
@ 7 3 4 7/8 29/32 0 1/4
7042885697 9994508908 5704165870 8615336260 5668520304
5640137483 9831410193 9621 8676208352 5470008776
@ 7 3 4 13/16 7/8 1/2 1
5269721878 7192449711 0 8692932123 3360950194
6303867145 8632633811 9219987652 9050632552 2647517870
@ 7 3 4 13/16 7/8 1/4 1/2
4198333092 8292528251 6125390 8502599587 5317571318
6908085733 9486329922 13327571462 8591270799 3812561689
@ 7 3 4 13/16 7/8 0 1/4
4939129726 9641027160 55595146 8263523494 6621883836
7642765037 9846499250 278244321894 8840907078 7876052699
@ 7 3 4 3/4 13/16
5150 8298 0
7175 8807 10865
@ 7 3 4 1/2 3/4
5624 7080 0
7831 8135 7416
@ 7 3 4 0 1/2
8790 5236 0
@ 7 3 5 7/8 1
5175 9476 0
6569 9639 17977
@ 7 3 5 3/4 7/8
5594 8648 0
6915 8942 12646
@ 7 3 5 1/2 3/4
6378 7397 0
7724 8071 7453
@ 7 3 5 0 1/2
9998 8799 400000
6722 2597 0
@ 7 3 6 1/2 1
5253 7626 113
9425 9712 400000
@ 7 3 6 0 1/2
9998 8996 400000
7456 3336 0
@ 7 4 3 1 1
6623 0 0
9996 0 400000
@ 7 4 4 255/256 1 0 1
8932442151 9999995399 400000000000 9999998941 8359140792
6376059456 9999800992 8407655 9995394148 414194947
@ 7 4 4 127/128 255/256 1/2 1
7504713963 9999996826 15635326725 9995837026 6057795
5823389623 9951901893 11471294 9940786018 1688070422
@ 7 4 4 127/128 255/256 0 1/2
7063615441 2081737017 400000000000 9978925927 4918419725
5983191155 9998106975 0 9922669523 3655074457
6761676900 9999963029 0 9912653755 3122374644
@ 7 4 4 253/256 127/128 3/4 1
7295380280 9997532025 15069193736 9973792029 99664312
5799323469 9909656626 1078454 9937242038 1301947751
@ 7 4 4 253/256 127/128 1/2 3/4
10000 999950 400000000000 9969496047 9999990000
6882206782 9970815679 28694741 9915696394 1743190258
6158727993 9934947684 53765 9890361267 2601348322
@ 7 4 4 63/64 253/256 3/4 1
7242317832 9969388558 11624854385 9959303541 735026194
10000 999950 400000000000 8512738797 10000
5708444819 9652372479 281573 9912242981 1734999358
@ 7 4 4 63/64 253/256 1/2 3/4
7341467434 9995696552 14145888065 9907800297 1873943948
5774438293 9898430601 290374 9857429100 2963865083
@ 7 4 4 253/256 127/128 0 1/2
10000 999950 400000000000 9936793161 9999990000
5862631208 9981307069 5922 9863466655 3538594453
6605914214 9995990406 678179 9874964528 3216328580
@ 7 4 4 63/64 253/256 1/4 1/2
7604414718 9999994113 20896650598 9861705424 3628224574
6075565487 9942260810 190972 9821080318 3525667965
@ 7 4 4 63/64 253/256 0 1/4
7746264790 9999999847 24845691614 9824961805 5525185905
6164450259 9999192901 18873 9806189456 5048180539
@ 7 4 4 31/32 63/64 1/2 1
8228744265 9994842097 396987217077 9847925017 742266336
5717396115 9724840459 757 9835461253 2943931272
6979557875 9783373148 1248671350 9868722797 2920720977
@ 7 4 4 251/256 63/64 1/4 1/2
7472724838 9999648540 16970716401 9822611543 3573657155
6003713744 9913147234 11030 9774501991 3939315039
@ 7 4 4 125/128 251/256 3/8 1/2
9128924702 9946629530 400000000000 9849783403 3953052496
7019571161 9924717309 876432045 9746548718 3187018848
6119915786 9881564933 0 9756290523 3848688164
@ 7 4 4 125/128 251/256 1/4 3/8
7565919151 9999945910 18874273505 9765080893 4572327872
6073784805 9904535254 2970384 9745504037 4534537959
@ 7 4 4 125/128 63/64 0 1/4
7754436651 9999999847 23935573798 9754224187 5818929135
5856779012 9968239024 277796 9705988480 5072088013
@ 7 4 4 249/256 125/128 3/8 1/2
9716734405 9999999847 400000000000 9999999847 9999990000
5714187825 9665493574 14227 9723171907 4199890349
6798736391 9866636644 16061544 9746484499 3737713600
@ 7 4 4 249/256 125/128 1/4 3/8
7482742712 9999347372 16270542803 9721604630 4520208505
5804026453 9882022247 145231 9692987583 4593639647
@ 7 4 4 31/32 249/256 1/4 1/2
7238893924 9940685872 10221474901 9699845869 3459255195
7864585526 5651064868 28022273377 7998633698 110760436
5941618902 9829512344 0 9665951434 4627331965
@ 7 4 4 31/32 125/128 0 1/4
7700151282 9999996140 21406019476 9670084324 5786495996
6085724435 9953711481 3119499 9629122089 5423883381
@ 7 4 4 15/16 31/32 1/2 1
7035233849 9587530905 6573883683 9705811637 2594980440
10000 999950 400000000000 6427336477 10000
6319560956 9236561110 0 9657937552 3168546422
@ 7 4 4 61/64 31/32 1/4 1/2
8963409043 9999999847 399998079541 9652397453 4071492932
5775916188 9773560343 3737511 9568359994 4695376440
6774455442 9816533991 10173294 9561559553 4136919463
@ 7 4 4 123/128 31/32 1/8 1/4
9663912512 9994022782 396757048960 9255022694 1444663053
5874164553 9877636005 0 9602472508 5810375599
6952793760 9957790851 35348 9523717959 5084626467
@ 7 4 4 123/128 31/32 0 1/8
7893769156 9999999845 24528344742 9616371611 7702883546
6176737670 9994574851 0 9534063234 6669224534
@ 7 4 4 61/64 123/128 1/8 1/4
7510111543 9997051614 14502275229 9488126448 5642208830
6157221805 9859120598 15345764 9521682639 5661979422
@ 7 4 4 61/64 123/128 0 1/8
7890420145 9999999846 25305445953 9499039769 7397488183
5935849566 9969547987 82838 9463056545 6708877652
@ 7 4 4 15/16 61/64 1/4 1/2
7174322471 9752187019 7285216732 9485308985 4475389348
10000 999950 400000000000 9999999847 7461474813
6278447296 9595216444 524696 9435930186 5239428469
@ 7 4 4 121/128 61/64 1/8 1/4
2464824233 9997080935 400000000000 7684391683 6397556355
5805760766 9801986685 0 9433088221 6065064057
6551786861 9852930656 12388211 9435452457 5348947468
@ 7 4 4 121/128 61/64 0 1/8
7943188305 9999999847 24531477859 9422241322 7403808316
5919047966 9944605016 335638 9402143905 6737202972
@ 7 4 4 15/16 121/128 1/8 1/4
7414708820 9954363399 10490648644 9300952873 5551516907
10000 999950 400000000000 9516209795 9999990000
5765538569 9770585215 0 9366655502 6144728671
@ 7 4 4 15/16 121/128 0 1/8
7915841887 9999998547 22763197123 9329006793 7354252395
5918334473 9929578218 2870850 9323581942 6795883542
@ 7 4 4 7/8 15/16 1/2 1
6996564096 8507034993 2724686290 9347026921 3306419017
7932989489 8924819663 381231723530 9359351172 1200874864
4431314047 4086606167 5271332 9377211916 3003270469
@ 7 4 4 29/32 15/16 1/4 1/2
10000 1199868967 400000000000 6650218351 1193450025
5584719926 8424366009 15185 9253552936 5243227151
6652482698 9303590676 4017410 9394947254 6573666840
@ 7 4 4 59/64 15/16 1/8 1/4
7393640086 9911232020 9382768392 9223764982 5513523845
10000 999950 400000000000 6081942473 2175139430
5817508060 9676507374 1099642 9252611958 6559508421
@ 7 4 4 59/64 15/16 0 1/8
7858485402 9999897615 18771099651 9152036976 7295623591
5961074575 9889380295 53362749 9269703612 7552649416
@ 7 4 4 29/32 59/64 1/8 1/4
10000 999950 400000000000 6306001525 1838603704
6968331254 9700302831 0 9048770870 5816462363
6215151062 9620097494 3735 9067598455 6426008474
@ 7 4 4 29/32 59/64 0 1/8
7837611761 9998710611 15885186191 8971503421 7236419186
6002788384 9810617937 74781570 9200704424 8263573321
@ 7 4 4 7/8 29/32 1/4 1/2
7290974091 9311194381 4563100382 8905035263 5149230638
8051887530 9793959173 399893666319 9113722942 2816426885
5068536748 6318030091 418 8912123942 5421993438
@ 7 4 4 7/8 29/32 0 1/4
9931826613 9999865700 400000000000 9109277926 4567110511
5965731695 9660487672 24689397 8840753192 7352314525
6757693348 9644552332 281837734 9014044501 7736622993
6195489307 9691838299 730896 8847384783 7170866138
@ 7 4 4 13/16 7/8
7944 9092 6892
8260 9247 54545
6374 8800 0
@ 7 4 4 3/4 13/16
9998 9904 400000
8326 8540 5264
6423 8282 0
@ 7 4 4 1/2 3/4
9998 9691 400000
8804 8005 3443
6867 7107 0
@ 7 4 4 0 1/2
9998 6986 0
8144 3219 0
@ 7 4 5 15/16 1
9999 9999 400000
7406 9812 7815
6352 9736 0
@ 7 4 5 7/8 15/16
9999 9999 400000
6322 9288 0
7548 9453 5461
@ 7 4 5 3/4 7/8
9999 9999 400000
6551 8588 0
7813 8940 3511
@ 7 4 5 1/2 3/4
8595 8157 10634
9998 9912 400000
7217 7291 0
@ 7 4 5 0 1/2
9998 7303 0
7001 1895 0
@ 7 4 6 1/2 1
8070 8625 400000
7336 8142 10246
6029 7340 0
@ 7 4 6 0 1/2
9998 7572 400000
9322 5684 0
@ 7 5 4 1 1
8172 0 11719
6772 0 0
@ 7 5 5 0 1
9403 7818 400000
7621 3374 0
@ 7 5 6 0 1
9985 9941 397098
6308 1583 0
@ 8 3 2 1 1
@ 8 3 3 0 1
4761 2266 0
@ 8 3 4 1/2 1
5483 7741 64
5769 7884 2688
@ 8 3 4 0 1/2
8790 5236 0
@ 8 3 5 1/2 1
6151 8075 11059
5420 7710 738
@ 8 3 5 0 1/2
9998 8797 400000
6722 2597 0
@ 8 3 6 1/2 1
5234 7617 188
9425 9712 400000
@ 8 3 6 0 1/2
7456 3336 0
@ 8 3 7 0 1
5268 2775 0
6207 3853 14029
@ 8 4 3 1 1
9996 0 400000
4046 0 0
@ 8 4 4 255/256 1 0 1
7700353272 9999999836 30298288841 9996741230 1189508529
6172087628 9999528182 291140 9990402713 468588228
@ 8 4 4 127/128 255/256 1/2 1
7639180827 9999998068 27928423886 9999337518 7310897
5829782132 9952156699 183775 9941682167 1701855669
@ 8 4 4 127/128 255/256 0 1/2
7761388749 9999999840 31947114644 9935964902 3485484680
6145807152 9999108811 666 9913154486 3110147045
@ 8 4 4 63/64 127/128 1/2 1
9140230742 9999999838 400000000000 9986264486 6841862794
5776723393 9876350094 403838 9904808332 2449138185
6476390984 9893292287 41490985 9901878254 2137409567
@ 8 4 4 253/256 127/128 0 1/2
7738183014 9999999847 30770021386 9905502398 3760892831
5862631208 9981307069 5922 9863466655 3538594453
@ 8 4 4 63/64 253/256 1/4 1/2
7670408514 9999998214 28121010419 9865015139 3681514200
5808156588 9931911543 31769 9815561194 3838437720
@ 8 4 4 63/64 253/256 0 1/4
7758503508 9999999820 33253445503 9820190326 6456517760
5956760125 9997836236 0 9808499603 5096324673
@ 8 4 4 31/32 63/64 1/2 1
7143978317 9816429929 11381767464 9816690980 2002491590
7954582903 9982886849 399790134704 9934112802 601955443
5713457728 9717522334 131277 9832527497 2964397661
@ 8 4 4 125/128 63/64 1/4 1/2
7425796223 9997820665 19496552099 9788084709 3587936680
5794707155 9894968180 272063 9764786837 4297114597
@ 8 4 4 125/128 63/64 0 1/4
7785700587 9999999847 30656758431 9757422471 5858331118
5855038923 9967662700 215626 9713284008 5169532915
@ 8 4 4 31/32 125/128 1/4 1/2
7280493795 9959651137 14579030974 9707960351 3519655864
10000 3236346603 273113677939 7456068932 912615006
5851726493 9833683818 28886456 9710659980 4911234922
@ 8 4 4 31/32 125/128 0 1/4
7767156918 9999998865 28807012642 9675512544 5856777898
5845054820 9947281914 153403 9620738660 5685866141
@ 8 4 4 15/16 31/32 1/2 1
7134206879 9614681831 9748391788 9658190225 2182946037
8060438288 9742556186 397295892190 9652464546 1666102557
5517119020 8296595548 12181 9663708646 3219173678
@ 8 4 4 61/64 31/32 1/4 1/2
8285136787 9999290793 396475467545 9619806729 4431428744
5722642063 9650492061 1187413 9615357837 5293904427
6472094191 9805681915 298794 9584158893 4403412609
@ 8 4 4 123/128 31/32 1/8 1/4
7647286992 9999895387 23734970027 9586976143 5783691181
5814695230 9876182367 202528 9596920355 5760441796
@ 8 4 4 123/128 31/32 0 1/8
7877937719 9999999847 31144593472 9587565830 7443132991
5963809160 9988996724 119114 9535078254 6678743651
@ 8 4 4 61/64 123/128 1/8 1/4
7563757502 9998453939 20097089604 9497174978 5724884107
5856640310 9837653558 189868 9534500131 6061458611
@ 8 4 4 61/64 123/128 0 1/8
7887835731 9999999660 30830794576 9495389336 6955019756
5937035832 9970270368 194441 9460673686 6695042167
@ 8 4 4 15/16 61/64 1/4 1/2
7225923971 9777088849 10703123091 9465625899 4131649210
8429140945 9987414769 392730453835 9656900174 4936907456
6062377653 9529367200 2121 9425355352 5153515193
@ 8 4 4 121/128 61/64 1/8 1/4
7503943857 9991069348 17303734714 9406147304 5676840231
5823738228 9794169315 1978417 9420147362 6102606208
@ 8 4 4 121/128 61/64 0 1/8
7967962678 9999999847 31489261177 9421421297 7442201536
5918115813 9944471309 351889 9402031711 6733354965
@ 8 4 4 15/16 121/128 1/8 1/4
7460228502 9969799250 15075862097 9313680643 5635137677
5753984745 9754628601 3110705 9378050696 6350933480
@ 8 4 4 15/16 121/128 0 1/8
7988620465 9999999633 30724836935 9336880566 7418745979
5915560940 9929317718 3022536 9324360757 6806584078
@ 8 4 4 7/8 15/16 1/2 1
7813829472 9286468278 399853023128 9543642158 2810960108
6137596543 7023570384 3541 9332564400 3245376722
@ 8 4 4 29/32 15/16 1/4 1/2
7230249538 9651832757 9407542129 9304250869 4578428116
7809970060 9755315115 391582563543 9292265844 4376511878
5582459582 8409432745 36491 9250415469 5255749374
@ 8 4 4 59/64 15/16 1/8 1/4
7418550585 9918777230 13018823626 9217509599 5624672132
10000 232968951 400000000000 9471273441 9999990000
5786214574 9702985424 23803320 9250133407 6361098502
@ 8 4 4 59/64 15/16 0 1/8
7922911142 9999960561 25672773136 9164911332 7379005607
5969847811 9889284427 52996386 9270702230 7556696285
@ 8 4 4 29/32 59/64 1/8 1/4
10000 999950 400000000000 6306001525 1838603704
6988506227 9705552258 1759406 9048010984 5771233300
6214832989 9619557270 179 9067119191 6428092514
@ 8 4 4 117/128 59/64 0 1/8
7934230769 9999772467 24372768397 9059244694 7332379744
6154720086 9890101927 0 9105012052 7151244152
@ 8 4 4 29/32 117/128 0 1/8
7896405623 9999362844 22261539339 8983563058 7288242402
6236281851 9815914975 32050106 9047321612 7976196515
@ 8 4 4 7/8 29/32 1/4 1/2
7295768560 9329534515 7228402115 8937200446 5156342164
8417691097 9746569528 398667193471 9135575319 6326048033
5068299775 6315997234 0 8911979613 5421519587
@ 8 4 4 57/64 29/32 0 1/4
7474914342 9837681048 11739628289 8975878386 6008103086
10000 1877255834 400000000000 6031167623 2361985236
5833049642 9681547987 1924195 8900549195 7330594142
@ 8 4 4 7/8 57/64 0 1/4
9469514951 9999890263 399988531540 8817655303 6445765194
6025847796 9643524245 15669805 8735945975 7278063536
7153418971 9733201667 4500449 8701484177 6607984620
@ 8 4 4 13/16 7/8 0 1
7897959491 8416477037 48275499945 8435601429 4896339521
7658 8997 0
6198 8770 0
@ 8 4 4 3/4 13/16
8443 8632 18231
8240 8499 2350
5872 8179 0
@ 8 4 4 1/2 3/4
8788 8021 5216
9129 8439 400000
6867 7107 0
@ 8 4 4 0 1/2
9998 6986 0
6710 1646 0
@ 8 4 5 31/32 1 0 1
7475887223 9987620193 29685096811 9892908785 1036327301
7190618774 9952389598 9618501325 9787743381 1832454230
5852 9851 0
@ 8 4 5 15/16 31/32 1/2 1
5966068464 9445192276 295666 9643363322 2796832963
7079999437 9626835886 9780297217 9613363985 1930407426
7057289419 9546817256 24725957056 9751316335 3204925026
7258968750 9628682720 14380406803 9660925048 2035144064
@ 8 4 5 61/64 31/32 0 1/2
7490381029 9992976248 20769543763 9559758996 3528200420
6550155973 9883941409 22812 9390367931 4323030780
5683470166 9837076225 16326070 9408484403 5242042899
@ 8 4 5 15/16 61/64 1/4 1/2
6018808402 9677137304 493777 9384966690 4700480916
7224029527 9807434492 12264193718 9370975459 3406273784
7408763551 9927655715 23468475762 9408005179 3527063898
@ 8 4 5 15/16 61/64 0 1/4
8178919370 9999999846 41149900217 9354212115 5898449371
7470390895 9998854011 8068834668 9270179181 5359705915
5476650878 9876269295 20119360 9277737315 6189439786
@ 8 4 5 7/8 15/16 1/2 1
7358147275 9190679477 67106224044 9481978850 2819397863
7120796468 9214918344 10328779607 9326535114 2251954306
4667272019 5364070815 4441585 9328521607 3233331048
@ 8 4 5 29/32 15/16 1/4 1/2
6056488992 9535612728 37485956 9192064667 4923714911
7139490300 9702398359 10609514086 9130050890 3642314334
7306445714 9710232661 17879069909 9181090641 3739188020
@ 8 4 5 29/32 15/16 0 1/4
7794994197 9996654081 22410058464 8966953287 5657161043
7279686431 9932463427 3443718501 8972248663 5165077815
5874313400 9825409164 32491891 9041892544 6333980988
@ 8 4 5 7/8 29/32 1/4 1/2
5912517738 8568567222 0 8810517975 5072127168
7245118337 9538465756 9221858121 8938009431 4231013576
7415606988 9572387470 32488040639 8975268392 4136971904
@ 8 4 5 7/8 29/32 0 1/4
9153858497 9999999847 398562613413 8957204699 7723307291
7386537240 9869385461 5976229328 8750917152 5271206354
5885654715 9721036039 30790658 8743283272 6779082856
@ 8 4 5 13/16 7/8 1/2 1
10000 999950 400000000000 7324660414 1997090585
3713040456 2029234998 2817290 8781251020 3912049387
7107445091 7627773474 15614640090 8699898584 3129986243
@ 8 4 5 13/16 7/8 1/4 1/2
7318461379 9228446296 6866854072 8510443737 4664031915
7549378992 9369116488 28337987465 8670621955 4446864245
4856849333 5694067967 0 8516680580 5359096565
@ 8 4 5 13/16 7/8 0 1/4
7571715917 9797117960 11550399602 8397078320 5454670496
8054974003 9930133021 48412727327 8272258743 5782726005
5566726015 9484539015 26306603 8296657982 7415527825
@ 8 4 5 3/4 13/16 1/2 1
7077531895 2052246031 397304549637 8308473340 5137478555
7005605189 4856086344 276752 7882891310 3282793827
@ 8 4 5 3/4 13/16 0 1/2
7877820192 9384970916 29956705975 7873248720 5363437685
7812570912 9320033785 11184292557 7899537394 5650724524
5974 8199 0
@ 8 4 5 11/16 3/4 0 1
7050 7768 0
8473 8012 913
8109591065 8090762973 67420108719 6613194783 3571331047
@ 8 4 5 5/8 11/16
9076 7665 10587
9160 7884 65421
7432 7186 0
@ 8 4 5 1/2 5/8
9640 7227 4025
9998 9363 400000
6025 6223 0
@ 8 4 5 0 1/2
9998 7303 0
7001 1895 0
@ 8 4 6 7/8 1
6414 9471 0
7116 9574 2495
7533 9635 20571
@ 8 4 6 3/4 7/8
6845 8662 0
7895 8967 14993
8046 9020 36100
@ 8 4 6 1/2 3/4
8997 8531 400000
7523 7461 0
8202 7901 2
@ 8 4 6 0 1/2
9998 7572 400000
7284 2167 0
@ 8 4 7 1/2 1
4888 6709 0
6460 7596 0
7448 8213 25507
@ 8 4 7 0 1/2
9998 7639 400000
7537 2438 0
@ 8 5 4 1 1
8206 0 17869
6772 0 0
@ 8 5 5 1/2 1
6177 6908 0
7981 8184 5101
8146 8318 24259
@ 8 5 5 0 1/2
9998 6353 0
7480 1712 0
@ 8 5 6 1/2 1
9469 9482 400000
6321 6997 0
7791 8035 0
@ 8 5 6 0 1/2
9998 6594 0
7623 1862 0
@ 8 5 7 0 1
9553 8337 400000
7136 2585 0
@ 9 4 3 1 1
6623 0 0
@ 9 4 4 0 1
6959 3370 0
9992 9969 400000
@ 9 4 5 0 1
9998 9996 400000
6002 2162 0
@ 9 4 6 0 1
7983 4952 368825
6059 2225 0
@ 9 4 7 0 1
8517 6179 399987
5537 1697 24
@ 9 4 8 0 1
8618 6401 399930
5772 1921 0
@ 9 5 4 1 1
9153 0 400000
6066 0 0
@ 9 5 5 0 1
9403 7818 400000
6159 1439 0
@ 9 5 6 0 1
7674 1 400000
6353 1627 0
@ 9 5 7 0 1
9553 8337 400000
4644 465 0
@ 9 5 8 0 1
9268 7386 400000
4718 495 0
```

### Fixed27-extra.txt

```text
@ 6 3 2 1 1
2694 0 0
@ 6 3 3 31/32 1 0 1
8376586632 9999939133 52336321618 9984038562 37993388
5099 9870 0
@ 6 3 3 15/16 31/32 0 1
6395 9722 2096
5093 9653 0
@ 6 3 3 7/8 15/16 1/2 1
6852363917 9221981217 11275978715 9336125398 2160575634
4393927575 7688077610 1809295 9419969178 3462284305
@ 6 3 3 29/32 15/16 0 1/2
6246832413 9765911921 4936749 9073345992 5026025930
5482595016 9694331392 152595 9054744713 5639811673
@ 6 3 3 7/8 29/32 0 1/2
7799353753 9819455619 22932190649 8948761860 4125726963
5185089859 9474177768 233637 8752099184 6276226046
@ 6 3 3 3/4 7/8
5462 8621 0
6549 8854 0
@ 6 3 3 1/2 3/4
7150 7754 0
@ 6 3 3 0 1/2
8089 4121 0
@ 6 3 4 15/16 1
6301 9808 4509
5351 9753 0
@ 6 3 4 7/8 15/16
6734 9474 7653
6398 9434 2733
5181 9304 0
@ 6 3 4 13/16 7/8
4930 8777 0
6373 9014 3
6926 9126 6040
@ 6 3 4 3/4 13/16
7174 8806 4768
5859 8451 0
@ 6 3 4 1/2 3/4
5624 7080 0
8962 8930 400000
6928 7644 0
@ 6 3 4 0 1/2
8784 5227 9
@ 6 3 5 3/4 1
4987 8861 0
6337 9185 8294
@ 6 3 5 1/2 3/4
7759 8091 2926
4499 6635 0
@ 6 3 5 0 1/2
9998 8821 400000
6722 2597 0
@ 6 4 3 1 1
8216 0 26881
5336 0 0
@ 6 4 4 1/2 1
7002 7929 0
7820 8458 14892
5273 6914 0
@ 6 4 4 0 1/2
9198 5300 0
@ 6 4 5 1/2 1
7390 8176 1604
9999 9999 400000
4495 6507 0
@ 6 4 5 0 1/2
9262 5489 0
@ 7 3 2 1 1
@ 7 3 3 7/8 1
5544 9520 0
@ 7 3 3 3/4 7/8
6207 8777 0
@ 7 3 3 1/2 3/4
5535 7044 0
@ 7 3 3 0 1/2
8080 4108 0
@ 7 3 4 31/32 1 0 1
4757 9860 0
9335579708 9999999842 399540024690 9999836779 58462115
@ 7 3 4 15/16 31/32 1/2 1
7021744095 9965441024 24307214314 9886747848 708913429
5065542795 9550482327 127840 9627496981 2317732740
@ 7 3 4 15/16 31/32 0 1/2
4622270713 9835671304 1272 9247489967 4662402129
6287104839 9974722257 4766152447 9409982842 3534809910
@ 7 3 4 7/8 15/16 1/2 1
3866316144 7792699137 6676774 9347779744 3287675321
6365118363 9264491140 11280524836 9383826170 2301021881
@ 7 3 4 29/32 15/16 1/4 1/2
8650192319 9999997193 55297505542 9268976545 4013988617
5227459670 9628486276 1881145 9136237067 4202875541
@ 7 3 4 29/32 15/16 0 1/4
7887293392 9999999831 14918548328 9027157461 5936854839
5221755155 9865593283 9884327 9027029446 5682414698
@ 7 3 4 7/8 29/32 1/4 1/2
4395756052 9253627544 0 8890753315 5316987839
7380294739 9948040547 22597054474 8931971401 3848562559
@ 7 3 4 7/8 29/32 0 1/4
7042450144 9994491286 5697594318 8615217616 5668051595
5235482597 9808235162 1196856 8664901624 5766327790
@ 7 3 4 13/16 7/8 1/2 1
5269721878 7192449711 0 8692932123 3360950194
6331751821 8645302317 9140960056 9053219434 2634719854
@ 7 3 4 13/16 7/8 1/4 1/2
4159187248 8211547397 1354888 8496279076 5389483917
6976421086 9505338464 13328281690 8577527858 3701396141
@ 7 3 4 13/16 7/8 0 1/4
4939129726 9641027160 55595146 8263523494 6621883836
7633494462 9895419751 275158986435 8909657749 7304396790
@ 7 3 4 3/4 13/16
7176 8807 10845
5504 8371 0
@ 7 3 4 1/2 3/4
5624 7080 0
7838 8139 7536
6088 7273 0
@ 7 3 4 0 1/2
8790 5236 0
@ 7 3 5 7/8 1
5175 9476 0
9366 9998 400000
@ 7 3 5 3/4 7/8
5594 8648 0
6917 8943 12619
@ 7 3 5 1/2 3/4
6378 7397 0
7724 8071 7453
@ 7 3 5 0 1/2
9998 8799 400000
6722 2597 0
@ 7 3 6 1/2 1
5252 7626 112
9425 9712 400000
@ 7 3 6 0 1/2
9998 8997 400000
7456 3336 0
@ 7 4 3 1 1
6623 0 0
9996 0 400000
@ 7 4 4 255/256 1 0 1
8932442151 9999995399 400000000000 9999998941 8359140792
5982421529 9999004535 32957 9984771773 613591846
6743343711 9999953579 18677 9999369595 685885900
@ 7 4 4 127/128 255/256 1/2 1
9991448611 9999898213 400000000000 8382653407 9999990000
5823389623 9951901893 11471294 9940786018 1688070422
6963043568 9993431545 3432367 9975962876 639473459
7175150051 9998919122 3605800515 9991266145 300288585
@ 7 4 4 127/128 255/256 0 1/2
7794237447 9999999847 27191389870 9927168219 4384106959
5941377728 9998020108 2291218 9919208241 3588164853
@ 7 4 4 63/64 127/128 1/2 1
7259135671 9978819627 11660112262 9952401720 1004997762
8603607934 9999999755 400000000000 9999997296 223826173
5803386027 9881326407 5876 9891287415 2093525344
6474920859 9893319044 42290194 9901693774 2134020119
@ 7 4 4 253/256 127/128 0 1/2
10000 999950 400000000000 9936793161 9999990000
5862631208 9981307069 5922 9863466655 3538594453
7306966155 9999983990 5239146921 9883795912 3368879666
@ 7 4 4 63/64 253/256 1/4 1/2
10000 999950 400000000000 9917363485 9999990000
5808473000 9931882600 26949 9815585507 3839760136
6944987914 9988020449 151617 9829867961 3130539140
7177381389 9998444304 3238020250 9839436644 3290233989
@ 7 4 4 63/64 253/256 0 1/4
7710081692 9999999846 23737058433 9847434093 5820616762
5978137045 9998207717 0 9809060157 5123718299
@ 7 4 4 31/32 63/64 1/2 1
7378214713 9849922826 38456444691 9825488176 1799166420
5717396115 9724840459 757 9835461253 2943931272
6777586760 9795355939 388762 9820494231 2218023406
6980795047 9784227223 1274706472 9867646587 2895554365
@ 7 4 4 125/128 63/64 1/4 1/2
7374876976 9995961944 14077201514 9782484487 3528212520
5788209971 9895984577 198430 9761440998 4238887692
6500395655 9915542725 2034536 9749465080 3626063625
@ 7 4 4 125/128 63/64 0 1/4
9723215334 9999999791 400000000000 9999163720 5209658507
5856779012 9968239024 277796 9705988480 5072088013
7090929010 9999223415 9071419 9708944585 5073094820
@ 7 4 4 31/32 125/128 1/4 1/2
8715540057 9999998291 400000000000 9748776042 4435374208
5754034588 9835686994 34314433 9707185344 4882122654
7096894341 9896482322 3327907404 9678636340 3521553389
6652047714 9880265537 12932 9678028267 3876390901
@ 7 4 4 31/32 125/128 0 1/4
7698436367 9999996027 21308068199 9669580666 5772799198
5854105857 9948190398 569814 9623744343 5662292475
@ 7 4 4 15/16 31/32 1/2 1
7193403238 9543044087 23848479852 9780748618 3427950312
6319560956 9236561110 0 9657937552 3168546422
6699485449 9431567000 0 9667049098 2988348846
@ 7 4 4 61/64 31/32 1/4 1/2
8963409043 9999999847 399998079541 9652397453 4071492932
5775916188 9773560343 3737511 9568359994 4695376440
6459981197 9799692561 873432 9596655131 4550591422
7097800349 9840680693 2970673550 9594592160 3987359288
@ 7 4 4 123/128 31/32 1/8 1/4
9663912512 9994022782 396757048960 9255022694 1444663053
5874164553 9877636005 0 9602472508 5810375599
7181136986 9985240580 1796232130 9532315575 5224263115
@ 7 4 4 123/128 31/32 0 1/8
7888056902 9999999837 25393435963 9609105615 7416506226
5962641275 9989184319 32859 9535325404 6682584294
@ 7 4 4 61/64 123/128 1/8 1/4
7509476507 9997032520 14452124327 9488039352 5641225540
5831184540 9839746708 1498564 9528457335 5999519039
@ 7 4 4 61/64 123/128 0 1/8
7891681134 9999999844 27719619970 9479733520 7164917258
5935849566 9969547987 82838 9463056545 6708877652
@ 7 4 4 15/16 61/64 1/4 1/2
7396604331 9792317597 36717028427 9469149562 3977370244
5652856634 9195700125 0 9432343534 5181324234
6820953386 9706424157 977543 9426672580 4635458708
@ 7 4 4 121/128 61/64 1/8 1/4
7454163886 9985095781 12234870618 9395000109 5592183059
2464824233 9997080935 400000000000 7684391683 6397556355
5805760766 9801986685 0 9433088221 6065064057
@ 7 4 4 121/128 61/64 0 1/8
7940259253 9999999846 24662227547 9420544895 7424872257
5918765306 9944510527 342119 9402206741 6736379658
@ 7 4 4 15/16 121/128 1/8 1/4
7414278558 9954169140 10448631834 9300831370 5550663037
10000 999950 400000000000 9516209795 9999990000
5765538569 9770585215 0 9366655502 6144728671
@ 7 4 4 15/16 121/128 0 1/8
7915633856 9999998527 22668078999 9329254125 7353218058
5917259333 9929783065 2815612 9322665296 6786754862
@ 7 4 4 7/8 15/16 1/2 1
7935811800 8932979868 381129494789 9360282644 1206213030
6554592184 7649263549 241504 9321279300 3228402193
@ 7 4 4 29/32 15/16 1/4 1/2
7409593989 9687579455 34177706467 9295674414 4281719834
5584719926 8424366009 15185 9253552936 5243227151
6626671622 9394394541 22565813 9393323214 6250086009
@ 7 4 4 59/64 15/16 1/8 1/4
7392097486 9911004154 9300249611 9225314797 5531617092
8869263866 9999998357 398339962962 9307255097 6174431055
5817508060 9676507374 1099642 9252611958 6559508421
@ 7 4 4 59/64 15/16 0 1/8
7857764414 9999896694 18699367806 9151436352 7288784830
5957526099 9889396151 53425710 9269384745 7552243010
@ 7 4 4 29/32 59/64 1/8 1/4
8739599352 9999805093 398638309450 9108370448 6331303439
7149211146 9724072597 12675402 9057807473 5637747873
6215151062 9620097494 3735 9067598455 6426008474
@ 7 4 4 29/32 59/64 0 1/8
7836734455 9998701715 15835701028 8971375214 7236239534
6002788384 9810617937 74781570 9200704424 8263573321
@ 7 4 4 7/8 29/32 1/4 1/2
7300068401 9307739450 4507635345 8904038610 5159499487
8051887530 9793959173 399893666319 9113722942 2816426885
5507092897 7017291186 116630 8897553374 5316599274
@ 7 4 4 7/8 29/32 0 1/4
8791586498 9994017711 387547270667 9229853627 7079924852
7103653932 9792489439 190473 8874213852 6360565344
5930796651 9683563536 34749 8805605204 7149122838
@ 7 4 4 13/16 7/8 0 1
7612 8993 0
7652895678 8457839899 26578642455 8175833021 4577200967
6198 8770 0
@ 7 4 4 3/4 13/16
8609 8732 51064
8168 8460 0
6423 8282 0
@ 7 4 4 1/2 3/4
9998 9691 400000
8804 8005 3443
6867 7107 0
@ 7 4 4 0 1/2
9998 6986 0
8144 3219 0
@ 7 4 5 15/16 1
8477 9968 400000
6170 9723 0
7524 9821 12759
7082 9789 73
@ 7 4 5 7/8 15/16
8253 9574 400000
6322 9288 0
7589 9459 7338
@ 7 4 5 3/4 7/8
8416 9161 400000
6551 8588 0
7896 8968 7371
@ 7 4 5 1/2 3/4
8596 8158 10660
9998 9912 400000
7217 7291 0
@ 7 4 5 0 1/2
9998 7303 0
7001 1895 0
@ 7 4 6 1/2 1
6217 7451 0
7494 8244 22463
7130 8010 2500
5841 7232 0
@ 7 4 6 0 1/2
9998 7575 400000
9322 5684 0
@ 7 5 4 1 1
8172 0 11665
6772 0 0
@ 7 5 5 0 1
9403 7818 400000
7621 3374 0
@ 7 5 6 0 1
8783 5936 383332
7036 2452 0
```

### Log27.lean

```lean
import Mathlib

/- Integer lower envelopes for the three short logarithm series.
The recurrence uses real expressions with natural floors to specify
nonnegative integer division. No floating point arithmetic is used. -/
namespace Log27
open Finset Real
noncomputable section

def down (x : ℝ) : ℝ := ↑⌊x⌋₊

lemma trunc (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ down x ∧ down x ≤ x ∧ x ≤ down x + 1 :=
  ⟨Nat.cast_nonneg _, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩

def oddPower (S t : ℝ) : ℕ → ℝ
  | 0 => t
  | i + 1 => down (oddPower S t i * (t / S)^2)

lemma advance {w x u z S : ℝ}
    (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ S)
    (he : x ≤ w + 2) (hu : 0 ≤ u) (huz : u ≤ z)
    (hz : z ≤ 1 / 3) (hgap : S * (z - u) ≤ 1) :
    0 ≤ down (w*u^2) ∧ down (w*u^2) ≤ x*z^2 ∧ x*z^2 ≤ down (w*u^2) + 2 := by
  obtain ⟨h0, h1, h2⟩ := trunc (w*u^2) (by positivity)
  have hz2 : z^2 ≤ (1 / 3 : ℝ)^2 := pow_le_pow_left₀ (hu.trans huz) hz 2
  have ha := mul_le_mul_of_nonneg_right (show x-w ≤ 2 by linarith) (sq_nonneg z)
  have hb := (mul_le_mul_of_nonneg_right (hwx.trans hx) (sub_nonneg.mpr huz)).trans hgap
  have hc := mul_le_mul_of_nonneg_right hb (add_nonneg (hu.trans huz) hu)
  refine ⟨h0, h1.trans (mul_le_mul hwx (pow_le_pow_left₀ hu huz 2)
    (sq_nonneg _) (hw.trans hwx)), ?_⟩
  linarith only [ha, hz2, hc, huz, hz, h2]

lemma powers {S z : ℝ} (hS : 0 < S) (hz0 : 0 ≤ z) (hz : z ≤ 1 / 3) (i : ℕ) :
    let w := oddPower S (down (S*z)) i
    let x := S * z^(2*i+1)
    0 ≤ w ∧ w ≤ x ∧ x ≤ w + 2 := by
  obtain ⟨h0,h1,h2⟩ := trunc (S*z) (by positivity)
  have hu : down (S*z) / S ≤ z := (div_le_iff₀ hS).mpr (by linarith)
  have hg : S * (z - down (S*z) / S) ≤ 1 := by
    rw [mul_sub, mul_div_cancel₀ _ hS.ne']
    linarith
  induction i with
  | zero =>
    simp only [oddPower, Nat.mul_zero, zero_add, pow_one]
    exact ⟨h0,h1,by linarith⟩
  | succ i ih =>
    have hxs : S * z^(2*i+1) ≤ S := mul_le_of_le_one_right hS.le
      (pow_le_one₀ hz0 (by linarith))
    have hs := advance ih.1 ih.2.1 hxs ih.2.2 (div_nonneg h0 hS.le) hu hz hg
    rw [show 2 * (i + 1) + 1 = 2*i+1+2 by omega, pow_add, ← mul_assoc]
    exact hs

/-- d=1 rounds after doubling. d=2 doubles the rounded quotient. -/
def part (S z d : ℝ) (i : ℕ) : ℝ :=
  d * down (2 * oddPower S (down (S*z)) i / (2 * i + 1) / d)

def series (S z d : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, part S z d i

lemma term {S z d : ℝ} (hS : 0 < S) (hz0 : 0 ≤ z) (hz : z ≤ 1 / 3)
    (hd : 0 < d) (i : ℕ) :
    part S z d i ≤ 2*S*(z^(2*i+1)/(2*i+1)) ∧
    2*S*(z^(2*i+1)/(2*i+1)) ≤ part S z d i + (4 + d) := by
  obtain ⟨h0,h1,h2⟩ := powers hS hz0 hz i
  let w := oddPower S (down (S*z)) i
  let k : ℝ := 2 * (i : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  have hw : 0 ≤ w := h0
  obtain ⟨_,hl,hr⟩ := trunc (2*w/k/d) (by positivity)
  have hL := (le_div_iff₀ hk).mp ((le_div_iff₀ hd).mp hl)
  have hR := (div_le_iff₀ hk).mp ((div_le_iff₀ hd).mp hr)
  change d * down (2*w/k/d) ≤ 2*S*(z^(2*i+1)/k) ∧
    2*S*(z^(2*i+1)/k) ≤ d * down (2*w/k/d) + (4 + d)
  change w ≤ _ at h1
  change _ ≤ w + 2 at h2
  have hk1 : 1 ≤ k := by unfold k; simp
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hk).mpr
    linarith only [h1, hL]
  · apply (div_le_iff₀ hk).mpr
    linarith only [h2, hR, hk1]

lemma bound {S z d : ℝ} (hS : 0 < S) (hz0 : 0 ≤ z) (hz : z ≤ 1 / 3)
    (hd : 0 < d) (n : ℕ)
    (tail : 2*S*((1/3 : ℝ)^(2*n+1)/(1-(1/3 : ℝ)^2)) ≤ 1) :
    series S z d n ≤ S * log ((1+z)/(1-z)) ∧
    S * log ((1+z)/(1-z)) ≤ series S z d n + n * (4+d) + 1 := by
  have hz1 : z < 1 := by linarith
  have hz2 : z^2 ≤ (1 / 3 : ℝ)^2 := pow_le_pow_left₀ hz0 hz 2
  have hle := div_le_div₀ (by positivity) (pow_le_pow_left₀ hz0 hz (2*n+1))
    (show 0 < 1-(1/3 : ℝ)^2 by norm_num)
    (show 1-(1/3 : ℝ)^2 ≤ 1-z^2 by linarith)
  have ht := (mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*S by positivity)).trans tail
  have hl := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div hz0 hz1 n)
    (show 0 ≤ 2*S by positivity)
  have hr := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add hz0 hz1 n)
    (show 0 ≤ 2*S by positivity)
  have hsum1 := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => (term hS hz0 hz hd i).1)
  have hsum2 := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => (term hS hz0 hz hd i).2)
  rw [← Finset.mul_sum] at hsum1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum2
  unfold series
  exact ⟨by linarith only [hsum1, hl], by linarith only [ht, hsum2, hr]⟩

def lower (S d p q : ℝ) (n : ℕ) := series S ((p-q)/(p+q)) d n

theorem ratio {p q S d : ℝ} (hq : 0 < q) (hp : q ≤ p) (hp' : p ≤ 2*q)
    (hS : 0 < S) (hd : 0 < d) (n : ℕ)
    (tail : 2*S*((1/3 : ℝ)^(2*n+1)/(1-(1/3 : ℝ)^2)) ≤ 1) :
    lower S d p q n ≤ S * log (p/q) ∧
    S * log (p/q) ≤ lower S d p q n + n * (4+d) + 1 := by
  have h : 0 < p+q := by linarith
  have hl : 0 ≤ (p-q)/(p+q) := div_nonneg (by linarith) h.le
  have hu : (p-q)/(p+q) ≤ 1/3 := (div_le_iff₀ h).mpr (by linarith)
  have hr : (1+(p-q)/(p+q))/(1-(p-q)/(p+q)) = p/q := by
    apply (div_eq_iff (show 1-(p-q)/(p+q) ≠ 0 by linarith)).mpr
    field_simp
    ring
  have result := bound hS hl hu hd n tail
  rw [hr] at result
  exact result

theorem table {p q : ℝ} (hq : 0 < q) (hp : q ≤ p) (hp' : p ≤ 2*q) :
    lower (10^10) 1 p q 18 ≤ 10^10 * log (p/q) ∧
    10^10 * log (p/q) ≤ lower (10^10) 1 p q 18 + 91 := by
  have h := ratio (S := 10^10) (d := 1) hq hp hp' (by norm_num) (by norm_num) 18 (by norm_num)
  exact ⟨h.1, h.2.trans (by push_cast; linarith)⟩

theorem entropy {p q : ℝ} (hq : 0 < q) (hp : q ≤ p) (hp' : p ≤ 2*q) :
    lower (10^12) 2 p q 14 ≤ 10^12 * log (p/q) ∧
    10^12 * log (p/q) ≤ lower (10^12) 2 p q 14 + 85 := by
  have h := ratio (S := 10^12) (d := 2) hq hp hp' (by norm_num) (by norm_num) 14 (by norm_num)
  exact ⟨h.1, h.2.trans (by push_cast; linarith)⟩

theorem opening {p q : ℝ} (hq : 0 < q) (hp : q ≤ p) (hp' : p ≤ 2*q) :
    lower (10^19) 1 p q 24 ≤ 10^19 * log (p/q) ∧
    10^19 * log (p/q) ≤ lower (10^19) 1 p q 24 + 121 := by
  have h := ratio (S := 10^19) (d := 1) hq hp hp' (by norm_num) (by norm_num) 24 (by norm_num)
  exact ⟨h.1, h.2.trans (by push_cast; linarith)⟩

/-- Table lookup after removing the power of two common to both arguments.
Here k is the difference of the two binary exponents. -/
def approx (k : ℕ) (p : ℝ) : ℝ :=
  k * lower (10^10) 1 2 1 18 + lower (10^10) 1 p 524288 18

theorem grid {k : ℕ} (hk : k ≤ 63) {p x : ℝ}
    (hp : 524288 ≤ p) (hp' : p ≤ 2 * 524288)
    (hx : p / 524288 ≤ x) (hx' : x ≤ (p+1) / 524288) :
    approx k p ≤ 10^10 * log (2^k * x) ∧
    10^10 * log (2^k * x) ≤ approx k p + 25474 := by
  have h0 : 0 < p/524288 := by linarith
  have h1 := h0.trans_le hx
  have hlog := Real.log_le_log h0 hx
  have hg := Real.log_le_sub_one_of_pos (div_pos h1 h0)
  rw [Real.log_div h1.ne' h0.ne'] at hg
  have hdiv : x / (p/524288) ≤ 1 + 1 / 524288 := by
    apply (div_le_iff₀ h0).mpr
    linarith only [hp, hx']
  obtain ⟨a,b⟩ := table (p := 2) (q := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [div_one] at a b
  obtain ⟨c,d⟩ := table (by norm_num) hp hp'
  have hk' : (k : ℝ) ≤ 63 := by exact_mod_cast hk
  have hA := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k)
  have hB := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg k)
  rw [Real.log_mul (by positivity) h1.ne', Real.log_pow]
  unfold approx
  norm_num at hA hB c d ⊢
  exact ⟨by linarith only [hA,c,hlog], by linarith only [hB,d,hk',hg,hdiv]⟩

/-- The sink mantissa contributes zero exactly. -/
theorem diagonal {S d p : ℝ} (n : ℕ) : lower S d p p n = 0 := by
  have z (i : ℕ) : oddPower S (down (S*0)) i = 0 := by
    induction i with
    | zero => simp [oddPower, down]
    | succ i hi =>
      rw [oddPower, hi]
      simp [down]
  have z' (i : ℕ) : part S 0 d i = 0 := by
    unfold part
    rw [z]
    simp [down]
  simp [lower, series, z']

/-- Exact error allowance for a signed binary exponent in Entropy21unified. -/
theorem shifted {p q : ℝ} (hq : 0 < q) (hp : q ≤ p) (hp' : p ≤ 2*q) (n : ℤ) :
    let a := lower (10^12) 2 p q 14 + n * lower (10^12) 2 2 1 14
    a + min (n : ℝ) 0 * 200 ≤ 10^12 * log ((p/q)*2^n) ∧
    10^12 * log ((p/q)*2^n) ≤ a + 200 + max (n : ℝ) 0 * 200 := by
  have hr : 0 < p/q := div_pos (hq.trans_le hp) hq
  obtain ⟨a,b⟩ := entropy (p := 2) (q := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [div_one] at a b
  obtain ⟨c,d⟩ := entropy hq hp hp'
  rw [Real.log_mul hr.ne' (by positivity), Real.log_zpow]
  by_cases hn : 0 ≤ (n : ℝ)
  · have hA := mul_le_mul_of_nonneg_left a hn
    have hB := mul_le_mul_of_nonneg_left b hn
    rw [min_eq_right hn, max_eq_left hn]
    norm_num at hA hB c d ⊢
    exact ⟨by linarith only [hA,c], by linarith only [hB,d,hn]⟩
  · have h := le_of_not_ge hn
    have hA := mul_le_mul_of_nonpos_left a h
    have hB := mul_le_mul_of_nonpos_left b h
    rw [min_eq_left h, max_eq_right h]
    norm_num at hA hB c d ⊢
    exact ⟨by linarith only [hB,c,h], by linarith only [hA,d]⟩

end
end Log27

#print axioms Log27.table
#print axioms Log27.entropy
#print axioms Log27.opening
#print axioms Log27.grid
#print axioms Log27.diagonal
#print axioms Log27.shifted
```

### Pivot27.lean

```lean
import Cut24

/-!
The entropy expression after coarsening to the pivot and two indicator
bits. These are scalar inequalities. Identifying the distribution in
the cube and certifying the numerical line choices are separate steps.
-/
noncomputable section
namespace Pivot27
open Real

def bin (a b : ℝ) := (a+b)*log (a+b) - a*log a - b*log b

theorem cross (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hp' : p < 1) :
    bin a b ≤ -a*log p - b*log (1-p) := by
  rcases (add_nonneg ha hb).eq_or_lt with he | h
  · have x : a = 0 := by linarith
    have y : b = 0 := by linarith
    simp [bin,x,y]
  have g := sub_pos.mpr hp'
  have u := Cut24.tangent ha (mul_pos h hp)
  have v := Cut24.tangent hb (mul_pos h g)
  rw [log_mul h.ne' hp.ne'] at u
  rw [log_mul h.ne' g.ne'] at v
  unfold bin
  linarith only [u,v]

def joint (m f r y x : ℝ) :=
  bin m (1-m) + bin r f - bin y x - bin (m-y) (r-x) - bin (r-x) f

def score (m f r u v w : ℝ) :=
  -(m*log m) - f*log f - r*log r + m*log u + f*log v + r*log w

/- B and C are the two free choices. A and the first cut weight
are constrained so both unknown split masses cancel. -/
set_option maxHeartbeats 900000 in
theorem cancel (m f r y x A B C d e g : ℝ)
    (hf : 0 ≤ f) (total : m+f+r = 1)
    (hy : 0 ≤ y) (hy' : y ≤ m) (hx : 0 ≤ x) (hx' : x ≤ r)
    (ha : 0 < A) (ha' : A < 1) (hb : 0 < B) (hb' : B < 1)
    (hc : 0 < C) (hc' : C < 1)
    (hd : 0 < d) (he : 0 < e) (hg : 0 < g)
    (matchX : 1-A = (1-B)*C) (matchY : A*d = B*e) :
    score m f r (B*e) ((1-C)*g) (1-A) ≤
      joint m f r y x + y*log d + (m-y)*log e + f*log g := by
  have u := cross _ _ A hy hx ha ha'
  have v := cross _ _ B (sub_nonneg.mpr hy') (sub_nonneg.mpr hx') hb hb'
  have w := cross _ _ C (sub_nonneg.mpr hx') hf hc hc'
  have xt := congrArg log matchX
  have yt := congrArg log matchY
  rw [log_mul (sub_pos.mpr hb').ne' hc.ne'] at xt
  rw [log_mul ha.ne' hd.ne',log_mul hb.ne' he.ne'] at yt
  have z : bin m (1-m) + bin r f = -(m*log m) - f*log f - r*log r := by
    unfold bin
    rw [show m+(1-m) = 1 by ring,show r+f = 1-m by linarith,log_one]
    ring
  unfold score joint
  rw [z,log_mul hb.ne' he.ne',log_mul (sub_pos.mpr hc').ne' hg.ne']
  linarith only [u,v,w,congrArg (fun a : ℝ => x*a) xt,
    congrArg (fun a : ℝ => r*a) xt,congrArg (fun a : ℝ => y*a) yt]

theorem mix (u v w m f r a b c t s : ℝ)
    (hm : 0 ≤ m) (hf : 0 ≤ f) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t+s=1) :
    t * score m f r u v w + s * score a b c u v w ≤
      score (t*m+s*a) (t*f+s*b) (t*r+s*c) u v w := by
  have j (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      t * (-(x*log x)) + s * (-(y*log y)) ≤ -((t*x+s*y)*log (t*x+s*y)) := by
    have z := concaveOn_negMulLog.2 (show x ∈ Set.Ici (0:ℝ) from hx)
      (show y ∈ Set.Ici (0:ℝ) from hy) ht hs h
    simpa only [smul_eq_mul,negMulLog_eq_neg] using z
  unfold score
  linarith only [j m a hm ha,j f b hf hb,j r c hr hc]

def onBox (u v w m a : ℝ) :=
  score m ((1-m)*a) ((1-m)*(1-a)) u v w

theorem interpolate (u v w z m a m' a' t s : ℝ)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hm' : m' ∈ Set.Icc (0:ℝ) 1) (ha' : a' ∈ Set.Icc (0:ℝ) 1)
    (share : m=m' ∨ a=a') (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t+s=1)
    (lo : z ≤ onBox u v w m a) (hi : z ≤ onBox u v w m' a') :
    z ≤ onBox u v w (t*m+s*m') (t*a+s*a') := by
  have p := mix u v w m _ _ m' _ _ t s hm.1
    (mul_nonneg (sub_nonneg.mpr hm.2) ha.1)
    (mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr ha.2)) hm'.1
    (mul_nonneg (sub_nonneg.mpr hm'.2) ha'.1)
    (mul_nonneg (sub_nonneg.mpr hm'.2) (sub_nonneg.mpr ha'.2)) ht hs h
  have j := add_le_add (mul_le_mul_of_nonneg_left lo ht) (mul_le_mul_of_nonneg_left hi hs)
  rw [← add_mul,h,one_mul] at j
  refine (j.trans p).trans_eq ?_
  unfold onBox
  have st : s = 1-t := by linarith
  rcases share with rfl | rfl <;> rw [st] <;> congr 1 <;> ring

theorem weights {a x b : ℝ} (h : x ∈ Set.Icc a b) :
    ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ t+s = 1 ∧ t*a+s*b = x := by
  obtain ⟨lo,hi⟩ := h
  rcases (lo.trans hi).eq_or_lt with e|e
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have pos := sub_pos.mpr e
  refine ⟨(b-x)/(b-a),(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hi) pos.le,
    div_nonneg (sub_nonneg.mpr lo) pos.le,?_,?_⟩ <;> field_simp <;> ring

theorem rectangle (u v w z m a l h j k : ℝ)
    (lm : 0 ≤ l) (hm : h ≤ 1) (ja : 0 ≤ j) (ka : k ≤ 1)
    (mx : m ∈ Set.Icc l h) (ax : a ∈ Set.Icc j k)
    (ll : z ≤ onBox u v w l j) (lh : z ≤ onBox u v w l k)
    (hl : z ≤ onBox u v w h j) (hh : z ≤ onBox u v w h k) :
    z ≤ onBox u v w m a := by
  have L : l ∈ Set.Icc (0:ℝ) 1 := ⟨lm,mx.1.trans (mx.2.trans hm)⟩
  have H : h ∈ Set.Icc (0:ℝ) 1 := ⟨lm.trans (mx.1.trans mx.2),hm⟩
  have J : j ∈ Set.Icc (0:ℝ) 1 := ⟨ja,ax.1.trans (ax.2.trans ka)⟩
  have K : k ∈ Set.Icc (0:ℝ) 1 := ⟨ja.trans (ax.1.trans ax.2),ka⟩
  have A : a ∈ Set.Icc (0:ℝ) 1 := ⟨ja.trans ax.1,ax.2.trans ka⟩
  obtain ⟨t,s,ht,hs,sum,e⟩ := weights ax
  have p := interpolate u v w z l j l k t s L J L K (Or.inl rfl) ht hs sum ll lh
  have q := interpolate u v w z h j h k t s H J H K (Or.inl rfl) ht hs sum hl hh
  rw [e,← add_mul,sum,one_mul] at p q
  obtain ⟨t',s',ht',hs',sum',e'⟩ := weights mx
  have r := interpolate u v w z l a h a t' s' L A H A (Or.inr rfl) ht' hs' sum' p q
  rwa [e',← add_mul,sum',one_mul] at r

/-- Weighted AM–GM in the form used by the integer root checks.
The exponents are counts and need not both be positive. -/
theorem power_bound (k h : ℕ) (x a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hp : x^(k+h) ≤ a^k*b^h) :
    ((k:ℝ)+h)*x ≤ (k:ℝ)*a+(h:ℝ)*b := by
  rcases hx.eq_or_lt with eq|pos
  · rw [← eq,mul_zero]
    positivity
  have t := log_le_log (pow_pos pos (k+h)) hp
  rw [log_mul (pow_pos ha k).ne' (pow_pos hb h).ne',log_pow,log_pow,log_pow,
    Nat.cast_add] at t
  have u := Cut24.tangent pos.le ha
  have v := Cut24.tangent pos.le hb
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg h),mul_le_mul_of_nonneg_left t pos.le]

/- Both weighted AM–GM steps for the pivot and grouped openings.
Here r is a lower root for the first step and l a lower root
for the line slope before multiplication by k+1. -/
set_option maxHeartbeats 1500000 in
theorem supporting_line (k h : ℕ) (R x Y Z U a b e D M F d V v r l : ℝ)
    (hR : 0 < R) (hx : 0 < x) (hy : 0 < Y) (hz : 0 < Z) (hu : 0 < U)
    (hb : 0 < b) (he : 0 < e)
    (prod1 : x*Y^k = R^(k+1)) (prod2 : Z^k*U^h = (x/2)^(k+h))
    (entropy : M + (k:ℝ)*Y*a + (k:ℝ)*Z*b + (h:ℝ)*U*e ≤ D)
    (mass : d*x + F*k*Y ≤ V) (mult : 0 ≤ v)
    (pos1 : 0 < a+v*F) (pos2 : 0 < ((k:ℝ)+h)*r/2+v*d)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (root1 : r^(k+h) ≤ b^k*e^h)
    (root2 : l^(k+1) ≤ (a+v*F)^k*(((k:ℝ)+h)*r/2+v*d)) :
    ((k:ℝ)+1)*R*l + M - v*V ≤ D := by
  have first := power_bound k h (r*(x/2)) (b*Z) (e*U)
    (mul_pos hb hz) (mul_pos he hu) (by positivity) (by
      rw [mul_pow,mul_pow,mul_pow,← prod2]
      exact (mul_le_mul_of_nonneg_right root1 (by positivity : 0 ≤ Z^k*U^h)).trans_eq (by ring))
  have second := power_bound k 1 (l*R) ((a+v*F)*Y) ((((k:ℝ)+h)*r/2+v*d)*x)
    (mul_pos pos1 hy) (mul_pos pos2 hx) (by positivity) (by
      rw [mul_pow,mul_pow,pow_one,← prod1]
      exact (mul_le_mul_of_nonneg_right root2 (by positivity : 0 ≤ x*Y^k)).trans_eq (by ring))
  rw [Nat.cast_one] at second
  linarith only [entropy,first,second,mul_le_mul_of_nonneg_left mass mult]

end Pivot27
end

#print axioms Pivot27.cancel
#print axioms Pivot27.rectangle
#print axioms Pivot27.supporting_line
```

### Bounds27.lean

```lean
import Stage23

namespace Bounds27
open Finset Real SuffixAUSO Bio.RandomEdgeAUSO

theorem growth (n : ℕ) (hn : 11 ≤ n) :
    log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n ≤ (15795/10000:ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h2 : log 2 ≤ 694/1000 := by linarith only [log_two_lt_d9]
    have he : exp 2 ≤ 37/5 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2,
        show exp 1 * exp 1 = exp 1 ^ 2 from (sq _).symm]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul h2 he (exp_pos _).le (by norm_num)) (by norm_num))
      (by positivity)) (by positivity)) ?_
    norm_num
  | succ n hn ih =>
    have nh : (11:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*(15795/10000) := by
      linarith only [nh]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ log 2 * exp 2 / 5 * (5/4:ℝ)^n by positivity)]


theorem outside {n : ℕ} (O : AUSO n) (x : Cube n) (r : n ≤ 4 ∨ 11 ≤ n) :
    expSteps O x ≤ (15795/10000:ℝ)^n := by
  rcases r with h|h
  · interval_cases n
    · exact (expSteps_le_pow_sub_one O x).trans (by norm_num)
    · exact (expSteps_le_pow_sub_one O x).trans (by norm_num)
    · exact (Three22.square O x).trans (by norm_num)
    · exact (Three22.three O x).trans (by norm_num)
    exact (Four23.four O x).trans (by norm_num)
  exact (TiltNumbers.all_dimensions O x).trans (growth n h)


theorem after_twelve (n : ℕ) (hn : 12 ≤ n) :
    1 + log 2 * exp 2 / 5 * ((n:ℝ)+199/200) * (5/4:ℝ)^n ≤ (150415/100000:ℝ)^(n+1) := by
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
    have en : (12:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ (5/4:ℝ),pow_succ (150415/100000:ℝ) (n+1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    have a : ((n:ℝ)+1+199/200)*(5/4) ≤ ((n:ℝ)+199/200)*(150415/100000) := by
      linarith only [en]
    linarith only [mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ log 2 * exp 2 / 5 * (5/4:ℝ)^n by positivity)]


noncomputable def limits : ℕ → ℝ
  | 5 => 9698/1000
  | 6 => (15795/10000:ℝ)^6
  | 7 => (15795/10000:ℝ)^7
  | 8 => 38411/1000
  | 9 => 58280/1000
  | 10 => 8635/100
  | 11 => 131
  | _ => 0

def Checked : Prop :=
  ∀ m, 5 ≤ m → m ≤ 11 → ∀ (P : AUSO m) (v : Cube m), expSteps P v ≤ limits m

theorem general (h : Checked) {n : ℕ} (O : AUSO n) (x : Cube n) :
    expSteps O x ≤ (15795/10000:ℝ)^n := by
  by_cases hs : n ≤ 4 ∨ 11 ≤ n
  · exact outside O x hs
  refine (h n (by omega) (by omega) O x).trans ?_
  have lo : 5 ≤ n := by omega
  have hi : n ≤ 10 := by omega
  interval_cases n <;> norm_num [limits]

theorem forced (z : Checked) {n : ℕ} (O : AUSO n) (x : Cube n)
    (h : (outIdx O x).card = 1) : expSteps O x ≤ (150415/100000:ℝ)^n := by
  cases n with
  | zero =>
    have hu := (Finset.card_le_univ (outIdx O x)).trans_eq (Fintype.card_fin 0)
    omega
  | succ n =>
    obtain ⟨P,v,e⟩ := FacetWalk.reduce O x h
    rw [e]
    by_cases small : n ≤ 4
    · interval_cases n
      · exact (add_le_add (le_refl (1:ℝ)) (expSteps_le_pow_sub_one P v)).trans (by norm_num)
      · exact (add_le_add (le_refl (1:ℝ)) (expSteps_le_pow_sub_one P v)).trans (by norm_num)
      · exact (add_le_add (le_refl (1:ℝ)) (Three22.square P v)).trans (by norm_num)
      · exact (add_le_add (le_refl (1:ℝ)) (Three22.three P v)).trans (by norm_num)
      exact (add_le_add (le_refl (1:ℝ)) (Four23.four P v)).trans (by norm_num)
    by_cases ub : n ≤ 11
    · have lb : 5 ≤ n := by omega
      refine (add_le_add (le_refl (1:ℝ)) (z n lb ub P v)).trans ?_
      interval_cases n <;> norm_num [limits]
    exact (add_le_add (le_refl (1:ℝ)) (TiltNumbers.all_dimensions P v)).trans
      (after_twelve n (by omega))
end Bounds27

#print axioms Bounds27.outside
#print axioms Bounds27.general
#print axioms Bounds27.forced
```

### Stop27.lean

```lean
import Cut24
import Log27

/- From a per-vertex logarithm enclosure and a terminal bill to the
actual real-valued potential from Nested159. The tree traversal and
the implementation of the integer operations are separate checks. -/
namespace Stop27
open Real Finset Nested159 Bio.RandomEdgeAUSO SuffixAUSO ReverseOrder SiblingWalk
noncomputable section
variable {n : ℕ} {O : AUSO n} {B : Finset (Cube n)}

/-- Monotonicity and homogeneity together by cross entropy. -/
theorem scale {x y X Y a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y)
    (ha : 0 ≤ a) (hl : a*x ≤ X) (hr : a*y ≤ Y) :
    a * mixing x y ≤ mixing X Y := by
  have hp := add_pos hx hy
  have hP := add_pos hX hY
  have h1 := Cut24.tangent hx.le (div_pos (mul_pos hp hX) hP)
  have h2 := Cut24.tangent hy.le (div_pos (mul_pos hp hY) hP)
  rw [Real.log_div (by positivity) hP.ne', Real.log_mul hp.ne' hX.ne'] at h1
  rw [Real.log_div (by positivity) hP.ne', Real.log_mul hp.ne' hY.ne'] at h2
  have h3 : (x+y)*X/(X+Y) + (x+y)*Y/(X+Y) = x+y := by
    rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ hP.ne']
  have h4 : mixing x y ≤ x*(log (X+Y)-log X) + y*(log (X+Y)-log Y) := by
    unfold mixing
    linarith only [h1,h2,h3]
  refine le_trans (mul_le_mul_of_nonneg_left h4 ha) ?_
  have hl' := mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr (Real.log_le_log hX (show X ≤ X+Y by linarith)))
  have hr' := mul_le_mul_of_nonneg_right hr
    (sub_nonneg.mpr (Real.log_le_log hY (show Y ≤ X+Y by linarith)))
  unfold mixing
  linarith only [hl', hr']

def eps : ℝ := 1/25000
def alpha : ℝ := 1-eps
theorem alpha_pos : 0 < alpha := by norm_num [alpha,eps]

/-- The two scaled comparisons made before accepting a weight. -/
theorem enclosure {E e h t L w : ℝ} (hE : 0 ≤ E)
    (he : E ≤ e/1000000000) (hh : (e-h)/1000000000 ≤ E) (hh' : 0 ≤ e-h)
    (ht : t ≤ 10000000000 * log w)
    (ht' : 10000000000 * log w ≤ t + 25474)
    (hL : L ≤ 10000000000 * log 2) (hL' : 10000000000 * log 2 ≤ L+100)
    (low : (L+100)*e ≤ t*1000000000)
    (high : (t+25474-400000)*1000000000 ≤ L * (e-h)) :
    log w - eps ≤ log 2 * E ∧ log 2 * E ≤ log w := by
  have hl : 0 ≤ log 2 := (Real.log_pos (by norm_num)).le
  have he' : 0 ≤ e := by linarith
  unfold eps
  constructor
  · have a := mul_le_mul_of_nonneg_right hL hh'
    have b := mul_le_mul_of_nonneg_left hh hl
    linarith only [a,b,high,ht']
  · have a := mul_le_mul_of_nonneg_right hL' he'
    have b := mul_le_mul_of_nonneg_left he hl
    linarith only [a,b,low,ht]

structure Good (w l : Cube n → ℝ) (O : AUSO n) (v : Cube n) : Prop where
  pos : 0 < w v
  steps : 0 ≤ expSteps O v
  low : l v ≤ log (w v)
  near : log (w v) - eps ≤ log 2 * expSteps O v
  upper : log 2 * expSteps O v ≤ log (w v)

variable {w l : Cube n → ℝ} {v : Cube n}

theorem Good.mass (g : Good w l O v) :
    alpha * w v ≤ weight O v ∧ weight O v ≤ w v := by
  have hp := g.pos
  unfold weight
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-eps)) hp.le
    rw [show -eps + 1 = alpha by unfold alpha; ring] at h
    refine h.trans ?_
    conv_lhs => rhs; rw [← Real.exp_log hp]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [g.near])
  · exact (Real.exp_le_exp.mpr g.upper).trans_eq (Real.exp_log hp)

theorem Good.vertex (g : Good w l O v) :
    alpha*(w v * l v - eps * w v) ≤ weight O v * log (weight O v) := by
  have h : log (weight O v) = log 2 * expSteps O v := by rw [weight, Real.log_exp]
  have hn : 0 ≤ log (weight O v) := by
    rw [h]
    exact mul_nonneg (Real.log_pos (by norm_num)).le g.steps
  have hu : l v - eps ≤ log (weight O v) := by linarith only [g.low, g.near,h]
  have a := mul_le_mul_of_nonneg_left hu (mul_pos alpha_pos g.pos).le
  have b := mul_le_mul_of_nonneg_right g.mass.1 hn
  linarith only [a,b]

def est (O : AUSO n) (w l : Cube n → ℝ) (e : Cube n → Fin n → ℝ) (x : Cube n) :=
  w x * l x + ∑ i ∈ outIdx O x, e x i

def actual (O : AUSO n) (x : Cube n) :=
  weight O x * log (weight O x) +
    ∑ i ∈ outIdx O x, mixing (weight O x) (weight O (flipAt x i))

theorem edge {x y L H K : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : L ≤ log (x+y)) (hu : log x ≤ H) (hv : log y ≤ K) :
    (x+y)*L-x*H-y*K ≤ mixing x y := by
  unfold mixing
  exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hl (add_nonneg hx hy))
    (mul_le_mul_of_nonneg_left hu hx)) (mul_le_mul_of_nonneg_left hv hy)

variable {e : Cube n → Fin n → ℝ}

theorem entropy (h : Closed O B) (good : ∀ x ∈ B, Good w l O x)
    (he : ∀ x ∈ B, ∀ i ∈ outIdx O x, e x i ≤ mixing (w x) (w (flipAt x i))) :
    alpha * ((∑ x ∈ B, est O w l e x) - eps * ∑ x ∈ B, w x) ≤
      ∑ x ∈ B, actual O x := by
  rw [Finset.mul_sum B w eps, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [est, actual, add_sub_right_comm, mul_add, Finset.mul_sum]
  refine add_le_add (good x hx).vertex (Finset.sum_le_sum fun i hi => ?_)
  have gx := good x hx
  have gy := good _ (h _ hx _ hi)
  exact le_trans (mul_le_mul_of_nonneg_left (he _ hx _ hi) alpha_pos.le)
    (scale gx.pos gy.pos (Real.exp_pos _) (Real.exp_pos _) alpha_pos.le gx.mass.1 gy.mass.1)

/-- Certificate values use unscaled units. The interpolation upper
bound at D and the lower quotient r are rounded outwards. -/
theorem stop {P : ℝ → ℝ} (mono : Monotone P)
    (h : Closed O B) (good : ∀ x ∈ B, Good w l O x)
    (he : ∀ x ∈ B, ∀ i ∈ outIdx O x, e x i ≤ mixing (w x) (w (flipAt x i)))
    {W L r D V F : ℝ} (hw : W = ∑ x ∈ B, w x)
    (large : 20/3 ≤ alpha * W) (hi : log W ≤ L)
    (hr : 0 ≤ r) (hr' : (r + eps)*W ≤ ∑ x ∈ B, est O w l e x)
    (hd : L - alpha*r ≤ D) (hv : P D ≤ V)
    (bill : 1.1 ≤ (F-L-V) * (alpha * W)) :
    20/3 ≤ total O B ∧ phi O P B ≤ F := by
  have hlow : alpha * W ≤ total O B := by
    rw [hw,Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => (good x hx).mass.1
  have hupp : total O B ≤ W := by
    rw [hw]
    exact Finset.sum_le_sum fun x hx => (good x hx).mass.2
  have hw' : 0 < alpha * W := by linarith only [large]
  have ht := hw'.trans_le hlow
  have logle := (Real.log_le_log ht hupp).trans hi
  have inc : alpha*r * total O B ≤ ∑ x ∈ B, actual O x := by
    refine le_trans (mul_le_mul_of_nonneg_left hupp (mul_nonneg alpha_pos.le hr)) ?_
    refine le_trans ?_ (entropy h good he)
    rw [← hw,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr']) alpha_pos.le
  have hg : gap O B ≤ D := by
    have z := (le_div_iff₀ ht).mpr inc
    change log (total O B) - (∑ x ∈ B, actual O x) / total O B ≤ D
    linarith only [z,logle,hd]
  have hp := (mono hg).trans hv
  have hx : 1.1 / total O B ≤ F-L-V :=
    (div_le_div_of_nonneg_left (by norm_num) hw' hlow).trans ((div_le_iff₀ hw').mpr bill)
  refine ⟨large.trans hlow, ?_⟩
  unfold phi
  linarith only [hp,hx,logle]

end
end Stop27
#print axioms Stop27.enclosure
#print axioms Stop27.edge
#print axioms Stop27.stop
```

### Swap27.lean

```lean
import ReverseOrder
/- The symmetry deletion used by the terminal traversals.
An order assigns each vertex its position starting from zero.
No orientation is required to have the coordinate symmetry. -/
namespace Swap27
open Finset Bio.RandomEdgeAUSO SuffixAUSO
noncomputable section
variable {n : ℕ} {O : AUSO n}

abbrev Pos (n : ℕ) := Cube n ≃ Fin (2^n)
abbrev Ax (n : ℕ) := Equiv.Perm (Fin n)
def Valid (O : AUSO n) (r : Pos n) :=
  ∀ x, ∀ i ∈ outIdx O x, r (flipAt x i) < r x

def score (D H : ℕ) (O : AUSO n) (p : Ax n) (v : Cube n) :=
  D * (outIdx O v).card +
    ∑ i, if v i = globalSink O i then 0 else H + 2^(p i).val

def code (D H : ℕ) (O : AUSO n) (p : Ax n) (r : Pos n) :
    Lex (Fin (2^n) → ℕ) :=
  toLex fun k => score D H O p (r.symm k)

def Best (D H : ℕ) (O : AUSO n) (p : Ax n) (r : Pos n) :=
  Valid O r ∧ ∀ (q : Ax n) (s : Pos n), Valid O s → code D H O p r ≤ code D H O q s

theorem exists_best (D H : ℕ) (O : AUSO n) : ∃ p r, Best D H O p r := by
  classical
  let r : Pos n := (topoEquiv O).symm.trans Fin.revPerm
  have hr : Valid O r := by
    intro x i hi
    change Fin.rev (topoRank O (flipAt x i)) < Fin.rev (topoRank O x)
    have a := topoRank_lt_of_orient O ((mem_outIdx_iff O x i).mp hi)
    exact Fin.rev_lt_rev.mpr a
  let T := univ.filter (fun z : Ax n × Pos n => Valid O z.2)
  have h : (Equiv.refl _, r) ∈ T := mem_filter.mpr ⟨mem_univ _,hr⟩
  obtain ⟨⟨p,s⟩,mem,lo⟩ := exists_min_image T (fun z => code D H O z.1 z.2) ⟨_,h⟩
  exact ⟨p,s,(mem_filter.mp mem).2,fun q a ha =>
    lo (q,a) (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

/-- Before position t, coordinate i differs from the sink at x alone. -/
structure Once (O : AUSO n) (r : Pos n) (t : Fin (2^n)) (x : Cube n) (i : Fin n) : Prop where
  before : r x < t
  bit : x i ≠ globalSink O i
  only : ∀ w, r w < t → w i ≠ globalSink O i → w = x

variable {p : Ax n} {r : Pos n} {t : Fin (2^n)} {i j : Fin n} {x y : Cube n}

theorem Once.adj (a : Once O r t x i) {d : Fin n} (h : r (flipAt x d) < t) :
    d = i := by
  by_contra hn
  have hv : flipAt x d i ≠ globalSink O i := by
    rw [flipAt_ne_coord _ (Ne.symm hn)]
    exact a.bit
  exact flipAt_ne _ _ (a.only _ h hv)

theorem Once.sole (a : Once O r t x i) (hr : Valid O r) :
    outIdx O x = {i} := by
  have sub (d : Fin n) (hd : d ∈ outIdx O x) : d = i :=
    a.adj ((hr x d hd).trans a.before)
  have h : (outIdx O x).card ≠ 0 := by
    intro e
    exact a.bit (congrFun ((card_outIdx_eq_zero_iff O x).mp e) i)
  obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact eq_singleton_iff_unique_mem.mpr ⟨(sub d hd) ▸ hd,sub⟩

theorem Once.parent (a : Once O r t x i) (hr : Valid O r) :
    r (flipAt x i) < r x :=
  hr _ _ (by rw [a.sole hr]; simp)

theorem Once.no_incoming (a : Once O r t x i) (hr : Valid O r)
    {w : Cube n} (hw : r w < t) {d : Fin n} (hd : d ∈ outIdx O w) :
    flipAt w d ≠ x := by
  intro he
  have e : flipAt x d = w := by rw [← he, flipAt_involutive]
  have eq := a.adj (d := d) (by rw [e]; exact hw)
  have h := a.parent hr
  rw [← eq,e] at h
  have h' := hr w d hd
  rw [he] at h'
  exact (lt_asymm h h')

theorem replace_pos (a : Once O r t x i) (b : Once O r t y j)
    (hr : Valid O r) (same : flipAt x i = flipAt y j) :
    Valid O ((Equiv.swap x y).trans r) := by
  have ax := a.parent hr
  have by' := b.parent hr
  rw [← same] at by'
  have z : Equiv.swap x y (flipAt x i) = flipAt x i :=
    Equiv.swap_apply_of_ne_of_ne (flipAt_ne _ _) (by rw [same]; exact flipAt_ne _ _)
  intro w d hd
  simp only [Equiv.trans_apply]
  by_cases ex : w = x
  · subst w
    rw [a.sole hr,mem_singleton] at hd
    subst d
    rw [z,Equiv.swap_apply_left]
    exact by'
  by_cases ey : w = y
  · subst w
    rw [b.sole hr,mem_singleton] at hd
    subst d
    rw [← same,z,Equiv.swap_apply_right]
    exact ax
  rw [Equiv.swap_apply_of_ne_of_ne ex ey]
  by_cases e : r w < t
  · rw [Equiv.swap_apply_of_ne_of_ne (a.no_incoming hr e hd) (b.no_incoming hr e hd)]
    exact hr _ _ hd
  by_cases hx : flipAt w d = x
  · rw [hx,Equiv.swap_apply_left]
    exact b.before.trans_le (le_of_not_gt e)
  by_cases hy : flipAt w d = y
  · rw [hy,Equiv.swap_apply_right]
    exact a.before.trans_le (le_of_not_gt e)
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  exact hr _ _ hd

theorem Once.iff_here (a : Once O r t x i) (w : Cube n) (hw : r w < t) :
    w i ≠ globalSink O i ↔ w = x :=
  ⟨a.only _ hw,by rintro rfl; exact a.bit⟩

theorem keep (a : Once O r t x i) (b : Once O r t y j)
    (hr : Valid O r) (same : flipAt x i = flipAt y j)
    (p : Ax n) (w : Cube n) (hw : r w < t) (D H : ℕ) :
    score D H O ((Equiv.swap i j).trans p) (Equiv.swap x y w) = score D H O p w := by
  let s := Equiv.swap x y
  have pair : ∀ k, k ≠ i → k ≠ j → x k = y k := by
    intro k hi hj
    have h := congrFun same k
    rwa [flipAt_ne_coord _ hi,flipAt_ne_coord _ hj] at h
  have hs : r (s w) < t := by
    by_cases e : w = x
    · simpa [s,e] using b.before
    by_cases f : w = y
    · simpa [s,f] using a.before
    simpa [s,Equiv.swap_apply_of_ne_of_ne e f]
  have out : (outIdx O (s w)).card = (outIdx O w).card := by
    by_cases e : w = x
    · simp [s,e,a.sole hr,b.sole hr]
    by_cases f : w = y
    · simp [s,f,a.sole hr,b.sole hr]
    simp [s,Equiv.swap_apply_of_ne_of_ne e f]
  have bits (k : Fin n) : s w k ≠ globalSink O k ↔
      w (Equiv.swap i j k) ≠ globalSink O (Equiv.swap i j k) := by
    by_cases e : k = i
    · subst k
      rw [Equiv.swap_apply_left,a.iff_here _ hs,b.iff_here _ hw]
      exact ⟨fun h => s.injective (h.trans (Equiv.swap_apply_right x y).symm),
        fun h => by rw [h]; exact Equiv.swap_apply_right _ _⟩
    by_cases f : k = j
    · subst k
      rw [Equiv.swap_apply_right,b.iff_here _ hs,a.iff_here _ hw]
      exact ⟨fun h => s.injective (h.trans (Equiv.swap_apply_left x y).symm),
        fun h => by rw [h]; exact Equiv.swap_apply_left _ _⟩
    rw [Equiv.swap_apply_of_ne_of_ne e f]
    by_cases ex : w = x
    · simp [s,ex,pair k e f]
    by_cases ey : w = y
    · simp [s,ey,pair k e f]
    simp [s,Equiv.swap_apply_of_ne_of_ne ex ey]
  unfold score
  rw [out, ← Equiv.sum_comp (Equiv.swap i j)
    (fun k => if w k = globalSink O k then 0 else H+2^(p k).val)]
  congr 1
  apply sum_congr rfl
  intro k _
  have eq := not_iff_not.mp (bits k)
  simp only [Equiv.trans_apply, show Equiv.swap x y w = s w from rfl, eq]

theorem improve {v : Cube n} (p : Ax n) (D H : ℕ)
    (lt : (p i).val < (p j).val)
    (lo : v i = globalSink O i) (hi : v j ≠ globalSink O j) :
    score D H O ((Equiv.swap i j).trans p) v < score D H O p v := by
  let q := (Equiv.swap i j).trans p
  unfold score
  apply Nat.add_lt_add_left
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _
    (fun k => if v k = globalSink O k then 0 else H+2^(p k).val) (mem_univ j)]
  have other : (∑ k ∈ univ.erase j, if v k = globalSink O k then 0 else H+2^(q k).val) =
      ∑ k ∈ univ.erase j, if v k = globalSink O k then 0 else H+2^(p k).val := by
    apply sum_congr rfl
    intro k hk
    by_cases e : k = i
    · simp [e,lo]
    simp only [q,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne e (mem_erase.mp hk).1]
  rw [other,if_neg hi,if_neg hi,show q j = p i by simp [q]]
  exact Nat.add_lt_add_left (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) _) _

theorem symmetry {D H : ℕ} (best : Best D H O p r)
    (a : Once O r t x i) (b : Once O r t y j) (same : flipAt x i = flipAt y j)
    (lt : (p i).val < (p j).val) (hi : r.symm t j ≠ globalSink O j) :
    r.symm t i ≠ globalSink O i := by
  intro lo
  have h := best.2 ((Equiv.swap i j).trans p) _ (replace_pos a b best.1 same)
  apply not_lt_of_ge h
  refine ⟨t,?_,?_⟩
  · intro k hk
    exact keep a b best.1 same p (r.symm k) (by simpa using hk) D H
  have ex : r.symm t ≠ x := fun e => by
    have ht := a.before
    rw [← e,Equiv.apply_symm_apply] at ht
    exact lt_irrefl _ ht
  have ey : r.symm t ≠ y := fun e => by
    have ht := b.before
    rw [← e,Equiv.apply_symm_apply] at ht
    exact lt_irrefl _ ht
  change score D H O _ (Equiv.swap x y (r.symm t)) < score D H O p (r.symm t)
  rw [Equiv.swap_apply_of_ne_of_ne ex ey]
  exact improve p D H lt lo hi

end
end Swap27

#print axioms Swap27.exists_best
#print axioms Swap27.symmetry
```

### Order27.lean

```lean
import Swap27

namespace Order27
open Finset Bio.RandomEdgeAUSO SuffixAUSO Swap27 ReverseOrder
noncomputable section
variable {m n D H : ℕ} {O : AUSO n} {p : Ax n} {r : Pos n}

/-- Move b to position a while preserving the order of the other positions. -/
def shift (a b i : Fin m) : Fin m :=
  if i = b then a else if h : a ≤ i ∧ i < b then ⟨i.val + 1, by omega⟩ else i

theorem increasing {a b i j : Fin m} (lt : i < j) (hi : i ≠ b) (hj : j ≠ b) :
    shift a b i < shift a b j := by
  unfold shift
  split_ifs <;> simp only [Fin.lt_def] <;> omega

theorem away {a b i : Fin m} (h : a ≤ b) (hi : i ≠ b) : shift a b i ≠ a := by
  unfold shift
  split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega

def move (a b : Fin m) (h : a ≤ b) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (shift a b) (Finite.injective_iff_bijective.mp (by
    intro i j he
    by_cases hi : i = b
    · by_contra e
      have hj : j ≠ b := by omega
      exact away h hj (he.symm.trans (by simp [shift,hi]))
    by_cases hj : j = b
    · exact (away h hi (he.trans (by simp [shift,hj]))).elim
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((increasing lt hi hj).ne he).elim
    · exact eq
    exact ((increasing gt hj hi).ne he.symm).elim))

theorem no_skip (best : Best D H O p r) (v : Cube n) (a : Fin (2^n))
    (h : a ≤ r v) (ready : ∀ i ∈ outIdx O v, r (flipAt v i) < a) :
    score D H O p (r.symm a) ≤ score D H O p v := by
  let s := r.trans (move _ _ h)
  have moved : s v = a := by
    change shift a (r v) (r v) = _
    simp [shift]
  have prior (w : Cube n) (hw : r w < a) : s w = r w := by
    change shift a (r v) (r w) = _
    simp [shift, (hw.trans_le h).ne, not_le.mpr hw]
  have valid : Valid O s := by
    intro x i hi
    have z := best.1 _ _ hi
    by_cases e : x = v
    · subst x
      rw [moved, prior _ (ready i hi)]
      exact ready i hi
    by_cases f : flipAt x i = v
    · rw [f,moved]
      rw [f] at z
      change a < shift a (r v) (r x)
      unfold shift
      split_ifs <;> omega
    exact increasing z (fun eq => f (r.injective eq)) (fun eq => e (r.injective eq))
  by_contra! lt
  apply not_lt_of_ge (best.2 p s valid)
  refine ⟨a,?_,?_⟩
  · intro k hk
    change score D H O p (s.symm k) = score D H O p (r.symm k)
    rw [show s.symm k = r.symm k by
      apply s.injective
      rw [s.apply_symm_apply, prior _ (by simpa using hk), r.apply_symm_apply]]
  change score D H O p (s.symm a) < score D H O p (r.symm a)
  rw [show s.symm a = v by exact s.symm_apply_eq.mpr moved.symm]
  exact lt

def occupied (r : Pos n) (t : Fin (2^n)) : Finset (Cube n) :=
  univ.filter fun z => r z < t

@[simp] theorem mem_occupied {v : Cube n} {t : Fin (2^n)} :
    v ∈ occupied r t ↔ r v < t := by simp [occupied]

theorem closed (hr : Valid O r) (t : Fin (2^n)) : Closed O (occupied r t) :=
  fun _ hx _ hi => mem_occupied.mpr ((hr _ _ hi).trans (mem_occupied.mp hx))

theorem ready (hr : Valid O r) (v : Cube n) : Ready O (occupied r (r v)) v :=
  ⟨by simp, fun i hi => mem_occupied.mpr (hr _ _ hi)⟩

theorem single (hr : Valid O r) {v : Cube n} {i : Fin n} (one : outIdx O v = {i})
    (sink : globalSink O ∈ occupied r (r v)) :
    v i ≠ globalSink O i ∧ ¬ Used (globalSink O) (occupied r (r v)) i := by
  have off (x : Cube n) (hx : x ∈ occupied r (r v)) : x i ≠ v i := by
    obtain ⟨k,hk,ne⟩ := inward (closed hr _) (ready hr v).1 x hx
    rw [one,mem_singleton] at hk
    exact hk ▸ ne
  refine ⟨Ne.symm (off _ sink), ?_⟩
  rintro ⟨w,hw,diff⟩
  have h1 := off w hw
  have h2 := off _ sink
  revert diff h1 h2
  cases w i <;> cases v i <;> cases globalSink O i <;> decide

theorem fresh (best : Best D H O p r) (v : Cube n)
    (sink : globalSink O ∈ occupied r (r v)) {i j : Fin n}
    (hi : ¬ Used (globalSink O) (occupied r (r v)) i)
    (hj : ¬ Used (globalSink O) (occupied r (r v)) j)
    (diff : v i ≠ globalSink O i) :
    (p i).val ≤ (p j).val := by
  by_contra! lt
  have hj' := novel sink (ready best.1 v) hi diff hj
    (show i ≠ j by rintro rfl; exact lt_irrefl _ lt)
  let q := (Equiv.swap j i).trans p
  apply not_lt_of_ge (best.2 q r best.1)
  refine ⟨r v,?_,?_⟩
  · intro k hk
    change score D H O q (r.symm k) = score D H O p (r.symm k)
    have mem : r.symm k ∈ occupied r (r v) := by simpa using hk
    unfold score
    congr 1
    apply sum_congr rfl
    intro l _
    by_cases a : r.symm k l = globalSink O l
    · simp [a]
    have li : l ≠ i := by rintro rfl; exact hi ⟨_,mem,a⟩
    have lj : l ≠ j := by rintro rfl; exact hj ⟨_,mem,a⟩
    simp only [q, Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne lj li]
  change score D H O q (r.symm (r v)) < score D H O p (r.symm (r v))
  rw [r.symm_apply_apply]
  exact improve p D H lt hj' diff

/-- At any cut after the final outgoing neighbour and before v,
the face, degree, exclusion and key tests already hold. -/
theorem cache (best : Best D H O p r) (v : Cube n) (a : Fin (2^n))
    (h : a ≤ r v) (past : ∀ i ∈ outIdx O v, r (flipAt v i) < a) :
    (∀ i, flipAt v i ∈ occupied r a ↔ i ∈ outIdx O v) ∧
    2^(outIdx O v).card ≤ (occupied r a).card + 1 ∧
    (∀ u ∈ occupied r a, ∃ i ∈ outIdx O v, u i ≠ v i) ∧
    (∀ u, u ≠ v → (∀ i ∉ outIdx O v, u i = v i) → u ∈ occupied r a) ∧
    score D H O p (r.symm a) ≤ score D H O p v := by
  have hr : Ready O (occupied r a) v :=
    ⟨fun e => not_lt_of_ge h (mem_occupied.mp e), fun i hi => mem_occupied.mpr (past i hi)⟩
  have hc := closed best.1 a
  exact ⟨exact_mask hc hr, face_size hc hr, inward hc hr.1, outward hc hr,
    no_skip best v a h past⟩

/-- Every nonsink has a last earlier neighbour. Beyond it the
candidate can be carried across any number of intervening steps. -/
theorem last_neighbor (hr : Valid O r) (v : Cube n) (hv : v ≠ globalSink O) :
    ∃ j ∈ outIdx O v, r (flipAt v j) < r v ∧
      ∀ a, r (flipAt v j) < a → ∀ i ∈ outIdx O v, r (flipAt v i) < a := by
  have h0 : (outIdx O v).card ≠ 0 := mt (card_outIdx_eq_zero_iff O v).mp hv
  obtain ⟨j,hj,h⟩ := exists_max_image (outIdx O v) (fun i => r (flipAt v i))
    (card_pos.mp (Nat.pos_of_ne_zero h0))
  exact ⟨j,hj,hr _ _ hj,fun _ ha i hi => (h i hi).trans_lt ha⟩

theorem sink_first (hr : Valid O r) (v : Cube n) (hv : v ≠ globalSink O) :
    globalSink O ∈ occupied r (r v) := by
  let a : Fin (2^n) := ⟨0,by positivity⟩
  let s := r.symm a
  have eq : r s = a := r.apply_symm_apply _
  have ht : (outIdx O s).card = 0 := by
    by_contra nz
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
    have hz := hr _ _ hi
    rw [eq] at hz
    exact Nat.not_lt_zero _ hz
  have same := (card_outIdx_eq_zero_iff O s).mp ht
  rw [mem_occupied,← same,eq]
  apply lt_of_le_of_ne (show a ≤ r v from Nat.zero_le _)
  intro e
  exact hv ((r.injective (e.symm.trans eq.symm)).trans same)

end
end Order27
#print axioms Order27.no_skip
#print axioms Order27.single
#print axioms Order27.fresh
#print axioms Order27.cache
#print axioms Order27.last_neighbor
#print axioms Order27.sink_first
```
