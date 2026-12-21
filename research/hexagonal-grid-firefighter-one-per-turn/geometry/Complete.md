# A necessary split of the moving fronts on the honeycomb

A partial result for [one protection per turn on the honeycomb](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). This is an unconditional necessary condition on every successful play, even with arbitrary advance placement. It does not prove the whole conjecture.

Use the triple coordinates of [PR #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346) (@TheBeems) on the two layers x+y+z=b in {0,1}, adding a unit at b=0, subtracting one at b=1. The origin burns at time 0. In cyclic order use six signed directions

    0 = +x,  1 = −z,  2 = +y,  3 = −x,  4 = +z,  5 = −y.

For positive directions i write m_i(t) for the greatest value of that coordinate over all vertices burnt through turn t, and H_i(t) for the greatest value of 2 times that coordinate minus b. For negative directions take the maxima of the respective negatives. Put W(t) equal to the sum of the six m_i(t). Call a direction active at t if H_i(t) > H_i(t−1), so the increase is one. A **split triple** consists of exactly three active directions, two of which are opposite.

**Theorem.** Suppose t is the first turn with at most two active directions. Then t exists in any finite containment. At t the active set consists of two directions at cyclic distance one or two. At some strictly earlier turn a split triple occurred. More precisely, for some opposite pair Q, let N_Q(u) count the active directions outside Q at turn u. Then

    Σ_{u<t} (N_Q(u)−2) ≤ 0.

Equivalently, the number of split triples containing Q up to t−1 is at least the sum of (N_Q(u)−2)_+ over that interval. This sum is positive already at turn 1. The same conclusions about an earlier split and first pair apply to every play that ever has a turn with at most two active directions. Thus avoiding split triples forces at least three active directions every turn and W(u) ≥ (3u−1)/2 at every positive u.

The moving-front idea follows [Feldheim–Hod](https://arxiv.org/abs/1005.1694), combined with the signed honeycomb fans in PR #346. The part used below beyond counting one fixed collection of fans is the simultaneous assignment at each new turn. A direction that has stopped cannot carry its old assigned mass across a later revival.

## Forward assignment

Write U_i(t) for the newly burnt vertices on direction i's new extremal layer if it is active, and the empty set otherwise. All members have b congruent to t modulo 2. A vertex may belong to several U_i. At time t, assign any subset of their union to directions containing the assigned vertices, at most once per vertex. Write p_i(t) for these numbers. Put

    e_i(t)=m_i(t)−m_i(t−1).

For an active direction this is 1 for a positive direction on an odd turn or a negative direction on an even turn, and 0 otherwise. Inactive directions have e_i=0. This follows because H_i is 2m_i or 2m_i−1 on positive directions, and 2m_i or 2m_i+1 on negative ones. On an active direction the final digit is fixed by b.

For each i take the set V_i of all forward neighbors of U_i(t), meaning those increasing its height by one, regardless of protection. Then |V_i| ≥ |U_i(t)|+e_i(t). Indeed an active layer has either one translating step, or, in the e_i=1 case, two translating steps. Their union adds at least one member to a nonempty finite set. Every such neighbor is first exposed at t+1, since its height is two above H_i(t−1).

For every subset S of directions,

    |⋃_{i in S} V_i| ≥ |⋃_{i in S} U_i(t)| + Σ_{i in S} e_i(t).

To see this, a vertex v in several V_i has just one possible predecessor among all vertices burnt through t. In fact every neighbor that is burnt through t must step from v by decreasing every one of those heights. For two different directions there is at most one such edge. For a positive and a negative of distinct axes it must use the positive axis when coming to v by addition, the negative when coming by subtraction. For two positives it can only be a subtraction towards v on the third axis, and two negatives are the reverse. Opposites cannot both increase. Thus all overlap at the new vertex can be charged to one predecessor in the corresponding U_i sets.

For that predecessor w, let k be its number of old memberships in S. There are at most three, since opposite directions cannot both include w. When k=2, the pair shares at most one outgoing step. Three old memberships of the same sign are impossible. Each of their heights would be at least one, but their sum at any one vertex is either b or −b. So k=3 has mixed signs. For two positives and one negative, at layer b=0 the two shared edges each carry a pair, and at b=1 the only shared edge carries a triple. Reversing signs interchanges the layers. The overlap, counted as multiplicity minus one on each edge and summed, is at most k−1. Subtracting overlaps proves the union inequality.

Hence Hall's matching theorem assigns p_i(t)+e_i(t) distinct forward candidates to each i simultaneously. Any assigned protected candidate is charged to i once and discarded. Every unprotected assigned candidate burns at t+1 and belongs to U_i(t+1), giving the next assignment. A later charge cannot hit the same guard by first exposure.

At time 1 assign all three neighbors of the origin to eligible directions, before dropping protected ones. A positive step along one axis belongs to that positive direction and the two negative directions on the other axes. Thus any set J of at most two directions can be avoided entirely in this initial assignment. Write c_i for the numbers assigned and d_i(t) for cumulative charges, including initial ones. We obtain

    p_i(t) + d_i(t) = c_i + m_i(t−1),   Σ d_i(t) ≤ t.

The inequality uses one protection per turn regardless of when those protections were placed. In particular

    Σ p_i(t) ≥ 3 + W(t−1) − t.                           (1)

If i was inactive at some s with 1 ≤ s < t then p_i(s)=0, and monotonicity of d_i gives p_i(t) ≤ m_i(t−1)−m_i(s). This also holds with s=0 when c_i=0.

## Bounds at the first sparse turn

At turn 1 at least two neighbors burn. All three negative and at least two positive directions are active. If t is the first sparse turn, at time t−1 the heights sum to at least 3(t−1)+2. The height sum is at most 2W(t−1)+3. Thus (1) yields Σp_i(t) ≥ (t+2)/2. Below write m_i=m_i(t−1) and b=t mod 2. Choose c_i=0 on all active directions at t.

Every m_i ≤ floor(t/2), excluding zero or one active direction. If an active direction is positive, the number of possible new sites is at most

    m_{i−1}(t)+m_{i+1}(t)−m_i + 1.                       (2)

Indeed its coordinate is m_i+b, and the other coordinates sum to −m_i with the indicated lower bounds. For a negative direction the corresponding upper bound is

    m_{i−1}(t)+m_{i+1}(t)−m_i.                           (3)

Its coordinate is −m_i−(1−b), leaving sum m_i+1 under the indicated upper bounds. In an opposite pair J all adjacent directions are inactive. Thus (2) and (3) bound Σp_i by W(t−1)−2Σ_{i in J}m_i+1. Combining with (1) gives Σ_{i in J}m_i ≤ (t−2)/2, contrary to p_i ≤ m_i.

For the remaining pairs we prove

    Σ p_i(t) ≤ 1 + Σ_{i in Q} m_i                       (4)

for some opposite pair Q.

**Adjacent active pair.** Take 0,1 without loss of generality. Exactly one of their extents increases, so (2),(3) total m_5 + m_2 + 2. The two ranges counted there share their corner, at the specified x and z extrema, with y determined by b. Each range is nonempty by activity and contains that endpoint. Distinct assignments cost at least one from the sum. Use Q={2,5}.

**Pair at distance two.** Name the active directions i,k, with j between them, and let l be i's other neighbor (opposite k). For each of i,k take the last preceding inactive date, or zero if none. Order them so that k has the later date s, allowing equality. Then

    p_k(t) ≤ m_k−m_k(s).

Direction i has advanced continuously after s, hence H_j(t)−H_i(t) ≤ H_j(s)−H_i(s). Pointwise the signed height difference j minus i is twice the signed coordinate for k, so by evaluating at a maximizer for j at s the latter difference is at most 2m_k(s). This also works at zero. For positive i we have H_i(t)=2m_i+b and H_j(t)≥2m_j. Consequently m_j−m_i ≤ m_k(s) by integrality. For negative i we have H_i(t)=2m_i+2−b and H_j(t)≥2m_j−1, giving m_j−m_i ≤ m_k(s)+1. As both adjacent directions j,l are now inactive, (2) or (3) yields

    p_i(t) ≤ m_l + m_k(s) + 1.

Adding proves (4) with Q={k,l}.

Finally (1) and (4) give Σ_{i outside Q}m_i ≤ t−2. Among these four directions two are positive and two negative, so their heights through t−1 total at most 2(t−2)+2. This gives the claimed calendar sum by telescoping. Before t, a date with N_Q<2 must have both members of Q and just one further active direction. At turn 1 at least three directions outside Q advance. This proves the theorem.

## Finite extension by six heights

For every choice of cyclic adjacent pair, let F be the sum of the four extents m_i outside the pair. There is no cost in fixing the excluded pair as {0,1} because any such pair represents one positive and one negative coordinate on different axes, and axes can be permuted while preserving the chosen root. Here F = max(y)+max(−x)+max(z)+max(−y). The finite check below proves F ≥ 60 by turn 109. All extents refer to the complete burn through a date, even after a stop. The result therefore applies to the final region of every containment.

The dynamic program relaxes the rules of the fire. It keeps one record per possible vector of six H_i at each date, retaining **lower** bounds on six charges. Programs counting full histories or simulating each defence separately are unnecessary here. In each transition the active mask ranges over every subset of directions whose old height has parity opposite to the turn number. In a real play, every fresh height has the parity b of the turn. A height increases by exactly one when active and is unchanged otherwise. Before setting a new height vector g from h, recover the old m_i by rounding h_i/2 upwards for a positive direction and downwards for a negative direction.

**Layer capacity.** At color b, define s_i = 1 on positive directions and −1 otherwise. For a vertex of that color inside the six new height bounds let q_i denote its signed coordinate. Then

    q_i ≤ M_i = floor((g_i + s_i b)/2).

For an active direction i its new sites must satisfy equality. With j=i+1, k=i−1 (indices modulo six), fixing q_i=M_i leaves the condition q_j+q_k=M_i−s_i b and the two integer intervals [−M_{j+3}, M_j], [−M_{k+3}, M_k]. Hence the total number n_i of possible candidates before any restrictions on paths is one plus the minimum of

    M_j+M_k−M_i+s_i b,
    M_i+M_{i+2}+M_{i+4}−s_i b,
    M_j+M_{j+3},
    M_k+M_{k+3}.

A nonpositive count makes an active direction impossible. For an inactive direction take n_i=0. For adjacent active directions their two ranges share a corner. On one axis both signed levels at issue are fixed at their upper endpoints, leaving the signed coordinate on the third axis between the values at witnesses for these two maxima. Thus the remaining coordinate is allowed. At a vertex shared by r of the ranges, at most r−1 of these adjacent pairs coincide there. Indeed the six directions are a cycle and simultaneous membership of all six is impossible, since opposite heights cannot increase at one vertex. The union of all ranges consequently has size at most Σ n_i minus the number of adjacent active pairs. Combine this with (1) to reject a transition unless

    3 + Σ (m_i−n_i) + number of adjacent active pairs ≤ t.

**Historical charges.** For each direction store a lower bound r_i on d_i−c_i valid for **every** initial assignment and the assignments produced by the forward theorem. Initially use −3 on each. Since charges d_i never decrease and p_i(t)≤n_i, replace r_i with max(r_i,m_i−n_i). For the set S of i with updated r_i ≥ 0 the sum of d_i over S is at least Σ_{i in S} r_i plus the initial c_i assigned to S. We are free to choose that initial assignment retrospectively, because this history of heights and capacity bounds is independent of the assignment. Each initial neighbor can be assigned to S if its triple of eligible directions intersects S, even if it is guarded at turn 1. Let tab[S] count those neighbors. Reject unless

    Σ_{i in S} r_i + tab[S] ≤ t.

**Aggregation.** On merging records with the same new height vector, take the minimum of the updated bounds in each direction independently. This can admit spurious transitions but never removes the record of an actual play. Drop any record whose F has already reached 60, as all extents are nondecreasing. Induction then shows that every legal play with F still below GOAL retains a record. Emptying the table proves the stated bound.

The quantities in the program are integers. Six-entry keys are compared exactly by the map even if hashes collide. Height entries are between 0 and 122. The signed lower bounds are between −3 and 61. Auxiliary diagnostics include the minimum active count, total extent W, smallest excess over twice the turn number outside an opposite pair, and minimum F before the threshold cut. Only exhaustion of the table certifies the stated threshold. No claim about the unrestricted problem follows from this finite bound alone.

In the 60-unit calculation, turn 41 has the largest retained table, 10,107,667 records. The last nonempty table has one record at turn 108. The table empties at turn 109 after 8,106,914,888 mask checks in all. The minimum F column gives at least ceil(t/2)+5 on every turn from 12 to 109 inclusive. Earlier discards also satisfy this bound, since they already have F at least 60. Every nonempty retained row has at least three active directions. Thus at a sparse turn (at most two active directions), F must already be at least 60 for **each** adjacent pair omitted. The same conclusion holds for sparse turns after 109 by monotonicity.

### An early bound on all six directions

The first sparse turn t, if it exists, is at least **63**. In particular W(u) ≥ (3u−1)/2 through turn 62.

To check this, take the first sparse pair as above and keep m_i at time t−1. For an adjacent pair i,j, the two assigned counts are at most m_i+m_j. By (1), the sum of the other four extents is at most t−3. These four extents are unchanged at t, so t≥63.

For a pair at distance two, write m_i in cyclic order with 0,2 the active pair, temporarily allowing both positive or both negative. Put S=m_0+m_2 and let L be the largest of the four adjacent sums along the chain 5,0,1,2,3. The active directions have no active neighbors. By (2),(3) and p_i≤m_i on the pair,

    p_0+p_2 ≤ min(S,2m_1+m_3+m_5−S+2) ≤ min(S,4L−3S+2) ≤ L.

The last inequality follows by splitting at S≤L. Omitting an adjacent pair attaining L, exactly one potentially growing extent remains, so W(t−1)−L ≥ 59. By (1), t≥62.

At t=62 equality would be required and the two active directions would have to be negative since only their extents can grow on an even turn. In this case (3) has no additive unit, so equality forces S=L and all four adjacent sums equal to L. In particular m_0=m_1=m_2=m_3=m_5=m and 3m+m_4=59. Both assigned counts must equal m. At least one of these negative directions increased its extent at turn 2. Indeed if all three sites burn on turn 1 then each negative direction has two distinct opportunities on turn 2, with six sites in all and only two payments. If two sites burn on turn 1 then each negative direction has at least one opportunity on turn 2, in disjoint sets, with at most one payment left. A direction that gained such an extent cannot have been inactive on any later turn before t. Its assigned count would otherwise have lost at least one by the last-inactivity inequality. Its first height was one at turn 1, so this forces m=30 at turn 61, contradicting 3m+m_4=59.

### Replay

The replay below finished in 7 minutes 4 seconds on one core under Ubuntu 24.04 with g++ 13.3.0. A separate implementation using the four-way minimum in place of the interval endpoints agreed on the table size and number of masks for all 109 turns. As a small control, direct grid calculations over 663,054 reachable prefixes through five turns and 140 seeded random 50-turn plays checked all 64 forward subset inequalities at every step. These are local consistency checks, not independent sign-off.

To reproduce the calculation, compile and run the following C++17 listing. It uses the equivalent endpoint expression for n_i. Its seven output columns are turn, retained records, masks tried, minimum active count, minimum W, minimum excess of the other four heights over twice the date among all choices of opposite pair, and minimum F before dropping successful records. A minimum over no retained records is printed as 7 or 999. Compile with the listed compiler flag -DTARGET=40 for the smaller check. Any nonzero exit is inconclusive.

```cpp
// Replay for the four signed coordinate extents outside an adjacent pair.
// Compile with g++ -std=c++17 -O3 Replay.cpp -o replay
// By default the target is 60. To run a shorter check use -DTARGET=40.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>

#ifndef TARGET
#define TARGET 60
#endif
using Vec = std::array<std::int8_t, 6>;
struct Hash {
    std::size_t operator()(const Vec& h) const {
        std::uint64_t key = 0;
        for (int i : h) key = (key << 7) | i;
        return (key * 11400714819323198485ull) >> 8;
    }
};
using Table = std::unordered_map<Vec, Vec, Hash>;

int main() {
    std::array<int, 64> initial{}, corners{}, population{};
    for (int bits = 0; bits < 64; ++bits) {
        for (int i = 0; i < 6; ++i) {
            int self = 1 << i;
            int next = 1 << ((i + 1) % 6);
            int prev = 1 << ((i + 5) % 6);
            if (i % 2 == 0 && (bits & (self | next | prev))) ++initial[bits];
            if ((bits & self) && (bits & next)) ++corners[bits];
            if (bits & self) ++population[bits];
        }
    }

    Table current;
    current[Vec{}].fill(-3);
    std::uint64_t total = 0;
    for (int t = 1; t <= 122; ++t) {
        int b = t % 2;
        Table after;
        after.reserve(current.size() * 27 / 20 + 100);
        std::uint64_t tried = 0;
        int few = 7, smallW = 999, excess = 999, smallF = 999;
        for (const auto& [old, prior] : current) {
            int eligible = 0;
            Vec m;
            for (int i = 0; i < 6; ++i) {
                m[i] = (old[i] + (i % 2 == 0)) / 2;
                if (old[i] % 2 != b) eligible |= 1 << i;
            }

            // Include the empty mask as well as all nonempty submasks.
            for (int a = eligible; a >= 0; a = a ? (a - 1) & eligible : -1) {
                ++tried;
                Vec g, M, debt;
                for (int i = 0; i < 6; ++i) {
                    g[i] = old[i] + ((a >> i) & 1);
                    int sb = (i % 2 == 0) ? b : -b;
                    M[i] = (2 + g[i] + sb) / 2 - 1;  // floor even at -1/2
                }
                bool possible = true;
                int cost = 0, S = 0, now = 3 + corners[a];
                for (int i = 0; i < 6; ++i) {
                    int n = 0;
                    if ((a >> i) & 1) {
                        int j = (i + 1) % 6, k = (i + 5) % 6;
                        int sum = M[i] - ((i % 2 == 0) ? b : -b);
                        int lo = std::max(-int(M[(j+3)%6]), sum - M[k]);
                        int hi = std::min(int(M[j]), sum + M[(k+3)%6]);
                        n = hi - lo + 1;
                        if (n < 1) { possible = false; break; }
                    }
                    now += m[i] - n;
                    debt[i] = std::max(int(prior[i]), m[i] - n);
                    if (debt[i] >= 0) {
                        cost += debt[i];
                        S |= 1 << i;
                    }
                }
                if (!possible || now > t || cost + initial[S] > t) continue;
                int F = (g[2]+1)/2 + g[3]/2 + (g[4]+1)/2 + g[5]/2;
                smallF = std::min(smallF, F);
                if (F >= TARGET) continue;

                few = std::min(few, population[a]);
                smallW = std::min(smallW, F + (g[0]+1)/2 + g[1]/2);
                int H = g[0]+g[1]+g[2]+g[3]+g[4]+g[5];
                for (int i = 0; i < 3; ++i)
                    excess = std::min(excess, H - g[i] - g[i+3] - 2*t);
                auto [it, fresh] = after.emplace(g, debt);
                if (!fresh) for (int i = 0; i < 6; ++i)
                    it->second[i] = std::min(it->second[i], debt[i]);
            }
        }
        total += tried;
        std::cout << t << ' ' << after.size() << ' ' << tried << ' '
                  << few << ' ' << smallW << ' ' << excess << ' ' << smallF << std::endl;
        if (after.empty()) {
            std::cout << "Certified target " << TARGET << " by turn " << t
                      << " after " << total << " mask checks.\n";
            return 0;
        }
        current.swap(after);
    }
    std::cerr << "Did not empty the state table.\n";
    return 1;
}
```
