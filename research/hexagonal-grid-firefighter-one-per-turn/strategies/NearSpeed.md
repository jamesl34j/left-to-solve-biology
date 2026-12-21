# A speed obstruction for bounded-strip escapes on the honeycomb

A long, sufficiently fast escape inside a narrow strip can be converted into a finite containment with the same one-protection-per-turn budget. The conversion allows holes, lagging fires and irregular front shapes. Even a finite observation suffices at a more demanding threshold.

Use triples of integers (x,y,z) of sum ε equal to 0 or 1. Edges add one coordinate unit from type 0 to type 1. Write s=x+y and call the types A(x,s), B(x,s) respectively. The three neighbours of A(x,s) are B(x,s), B(x,s+1), B(x+1,s+1). The origin of type A burns at time zero, and each turn protects at most one unburnt vertex before the spread. Exactly one move can always be allowed since additional protections only help.

## Results

Let t_n be the first time an A at x=n burns. All the following tests assume x=N>0 is reached at such a time t_N. Set H=t_N−2N and D₀ = floor(3H/2)+20W, where W≥2 is an integer. A strip of width W means that s lies in some interval of W consecutive integers. For the turn count t_N use the play before any changes made in this note.

1. **Infinite strip test.** If the ever-burnt set lies in this strip and N≥5000 W²(D₀+1), finite containment is possible. Thus if one-per-turn containment is impossible then every escape along such a strip toward positive x satisfies

       liminf t_n/n ≥ 2 + 1/(7500 W²).

2. **Finite strip test.** If only the sites burnt through t_N are known to lie in the strip, N≥1,100,000 W⁵(D₀+1) suffices for finite containment. No assumption on the future is needed.

The constants are deliberately generous. This is a sufficient condition for changing a play, not an example meeting the tests. The unrestricted question remains open. The argument uses the intrinsic deadline observation of thatoneguy006 (desk #1722, also TheBeems PR #346) and the spiral geometry of Dean et al. (arXiv:2010.05060, §2.4). The new steps are a regular-strip extraction, a schedule for a ragged front and a way to seal other simultaneous fires within a finite observation.

## A paid interval on each transverse row

In test 1 let C be the set ever burnt. In test 2 take just the burnt set through t_N. Write T for intrinsic distance in C from the root. This is the actual burn time: each burn has a predecessor, and each path within C spreads at unit speed. Every exterior neighbour of C has deadline one plus the least T of its neighbours in C. At most j such deadlines are ≤j for each j under consideration, because the adjacent earlier burns require protection. Here j ranges over all turns for test 1, and through t_N for test 2. Conversely, sorting these obligations by deadline meets each through the indicated horizon. This suffices to realize those burns because the assigned defences are outside C. If necessary use only the obligations due by the horizon.

The function φ=2x−ε changes by exactly one along an edge. Any path to a higher level crosses all intermediate levels. Thus t_n≥2n and t_{n+1}≥t_n+2. For each 1≤n≤N−10W consider the infinite path at x=n, in the order

    ..., B(n,j), A(n,j), B(n,j+1), A(n,j+1), ...

Starting at an A attaining t_n, walk on each side to the first sites outside C. We find two distinct guards due by t_n+2W+1≤t_N. There are at most H+20W rows with more guards due by t_N. Remove those rows and the at most floor(H/2) rows where t_n−2n increased strictly from the preceding row, starting t_0=0. The remaining runs have constant t_n−2n, with exactly two guards per row due through t_N. There are at most D₀+1 runs.

On each remaining row the interval of C between the two guards has times ≤t_n+2W. Every other site of C on this row has T>t_N−2W−1. Otherwise walking from that site away from the interval produces a third guard due through t_N. This distinction allows for later entry to other parts of the row.

Fix a run. A shortest path to its last A attaining the first time must advance by one in φ on every step from the first row's A onwards. Its A labels increase by zero or one per pair of steps. Drop the first row and let k_n be the path's A label on the preceding row. The path gives A(n−1,k_n) and B(n,k_n+1) followed by A(n,k_n) or A(n,k_n+1). Discard the at most W−1 rows where this last step changes the label. All sites on this part of the path are in the early intervals by their times.

Let b_n be the smallest early B label and u_n the largest early A label. On adjacent rows following the dropped first row these are nondecreasing, even across path label changes. Indeed A(n,u_n) touches B(n+1,u_n+1), and B(n+1,b_{n+1}) touches A(n,b_{n+1}−1). These neighbours are in the adjacent early interval or one of its two guards by the time bounds. The largest B label allowed in that interval or its guards is u_{n+1}+1, and the smallest A label allowed on row n is b_n−1. Hence u_n≤u_{n+1} and b_n≤b_{n+1}.

Thus after the drops above each run splits into at most 3W subruns with k_n,b_n,u_n constant. Indeed the k_n changes have all been accounted for by the removed rows, and each of the other labels changes at most W−1 times. Translate s so b=1 and put w=u+1. Then 1≤w≤W+1: each row contains both A and B with labels 1,...,w−1 and possibly A(n,0) and B(n,w). We also have a fixed pair A(n,k), B(n,k+1) throughout. When w=1 these are exactly A(n,0), B(n,1).

## Stabilizing the times

Consider a subrun [p,q]. We discard at most 10W rows and split the remainder into at most three bands on which the offsets T(v)−2n of all nonoptional sites are constant. For w=1 we include both required sites. The argument follows.

On every complete track A(n,j), B(n,j+1), in particular j=1,...,w−2 and j=k, all these offsets stabilize by p+2W. In fact, for m=p and n≥m+2W on the track,

    T(A(n,j)) = min_r (T(A(m,r)) + 2(n−m) + 2 max(0,r−j)),
    T(B(n,j+1)) = T(A(n,j))−1,

where r ranges over the early A labels on row m. The lower bounds follow from crossing some A on that row and applying the two 1-Lipschitz clocks φ and ψ=2(x−s)+ε. The crossing must use an early A, by the times. To realize the bounds when r>j walk down on row m to label j, then use the track. When r≤j advance x and raise s one per step pair until reaching j, then use the track. These ascending intermediate labels are present by the row description, including for j=0 or w−1 on complete tracks. The last B on the route is B(n,j+1). This argument also works on shorter intervals where the required track links used by the path are present.

For w≥2 at most two nonoptional sites remain on each row.

* If B(n,1) was not covered, then k≠0 and A(n,1) has stable offset (for w=2 this uses k=1). Set m=p+2W and let r be the first row from m onwards missing A(r,0) in its early interval. Strictly before r, for n≥m+2W the above formula from m on the lower track gives a constant B(n,1) offset. If no omission occurs this covers the whole remaining part. Strictly after r the B(n,1) offset equals the A(n,1) offset plus one, for n≤q−4W. Indeed the alternating chain B(i,1), A(i,0) to the right of r cannot be entered on the left through the missing A. A shortest path cannot enter at the right end by the earliest arrival times, or through any late site beyond an early interval. Thus it enters via some A(i,1). The clock ψ gives at least 2(n−i)+1 more steps from there, with equality available using i=n.
* If A(n,w−1) was not covered, then k≠w−1 and B(n,w−1) has stable offset (for w=2 this uses k=0). Use the same m and split at the first missing B(r,w). Strictly before r the track formula applies as above. To its right the chain of A(i,w−1) for i≥r linked by B(i,w) for i>r can be entered only from some B(i,w−1), again for the times in question. The clock φ gives at least 2(n−i)+1 further steps, so this offset is the B(n,w−1) offset plus one.

Keeping only [p+4W,q−4W] and dropping any of the at most two splitting rows costs at most 10W rows as claimed, with an empty retained interval allowed.

## Choosing a band and a moment

Take D=100W in test 1, D=11000 W⁴ in test 2. Retain as candidate centres all rows at least D rows from both ends of a stabilized band. Including the first row and the path label changes, the loss per run is at most

    W + 3W (10W + 6D) ≤ 22WD.

Thus at least N−10W−D₀−22WD(D₀+1) centres remain. This exceeds N/2 under either stated threshold.

Each centre n gives the time t=T(A(n,w−1)), with t_n≤t≤t_n+2W. These times are distinct by stabilization within a band and the margins between different bands. In test 1 take any centre. In test 2 choose one where at most 13W sites throughout the graph burn newly at t. Indeed the strip contains at most 2W(t_N+1) sites in the range |φ|≤t_N (even allowing both types on every level), and t_N≤3N by the threshold. Average over the retained times.

## Opening the missing sites

Within the central part of the chosen band, on rows within D/2 of the selected centre, open each missing A(x,0) or B(x,w), which is one of the two guards. Transfer that protection to B(x,0) or A(x,w) respectively. If a new target belongs to C it was a late site and is now deleted. Keep T labels on all retained sites. Label a new A(x,0) by T(B(x,1))+1 and a new B(x,w) by T(A(x−1,w−1))+1. For w=1 no opening is needed. These assigned times are the old deadlines: the two retained neighbours have labels one less and one more by stabilization, and the third neighbour is the new target. The opened sites are pairwise nonadjacent. All labels remain 1-Lipschitz.

Keep every old obligation except the opened sites with its original date, even if redundant. Give each transferred guard the label of the opening plus one. No other contact with that guard is earlier: any other neighbour belonging to C is a late site outside the early intervals. If the target already was an obligation count it only once. The sufficient dates still have cumulative counts ≤j by the one-for-one transfers to later dates. No external neighbour of the modified region lacks an obligation, and the dates suffice by induction with the 1-Lipschitz labels. Old arrival times through t_N−2W−2 are unchanged because no shortest path to such a site used a deleted vertex. Each opening is reached at its label by the earlier neighbour. An optional site already present in an early interval has exactly the same time by that same neighbour calculation. This regularizes the band without any assumption about what happens outside it.

## Freeing consecutive turns

Recenter x at n. Write T for the labels from now on. On the regularized interior A(x,s), 0≤s<w, have T=2x+h_s with h_{w−1}=t. The two-step paths to A(x+1,s+1) and across one row show h_s≥h_{s+1}≥h_s−2. Put d_s=(h_s−t)/2 and d=d_0, so 0≤d≤w−1. Differences are even by parity. All local new burns at t are

    A(−d_s,s), 0≤s<w,

and satisfy −d≤x≤0, x−s≤−d. In test 2 at most 13W new burns at t lie outside the band, since opening sites has changed no early arrivals there. The unmodified margins of the band have none at t by their first arrival bounds and the 2W transverse time bound. All such burns are to the left of the band by the first arrival times on the right.

Use a window of L=40W turns in test 1 and L=5000 W⁴ turns in test 2. We have t+L<t_N−2W−2 by the band margins. The sufficient dates of the upper guards A(x,w) are t+2x via B(x,w), reached from A(x−1,w−1). Those of the lower guards B(x,0) are t+2(x+d)+1 via A(x,0). Both calculations include transferred guards. Discard precisely the duties on these two rails with dates t+1,...,t+L, exactly one per turn in the window. All discarded targets are strictly to the right of the cut introduced below.

Every remaining obligation due through t+L can be paid by t. Indeed all earlier cumulative constraints hold and the total through t+L is at most t. Sorting meets the dates. Later payments, if needed, can resume on turn t+L+1 under the same sorting since the total due by j>t+L is at most j−L. Unused turns can be skipped. Up to time t the previous dynamics still hold, since no discarded duty was needed earlier. At t we have the upper rail through A(0,w) and lower through B(−d−1,0) locally, in particular from x=−10w−2 to those endpoints.

## Spending the window on a spiral

Set a=w−d, b=w, c=2w−d and e=4w−2d. Start at A(0,w) and take these four legs sequentially. On a leg starting at A(X,S) take the indicated pairs in order through i=1,...,length. Skip the final A of the last leg and stop at the preceding B.

    length   first                                  second
      a      B(X+i,   S+1−i)                        A(X+i,   S−i)
      b      B(X+1−i, S+2−2i)                       A(X−i,   S−2i)
      c      B(X+1−2i,S+1−i)                        A(X−2i,  S−i)
      e      B(X+1−i, S+i)                          A(X−i,   S+i)

The three bends are A(a,d), A(−d,d−2w), A(d−4w,2d−4w). The final B is B(3d−8w+1,0), already protected. A move hitting a protected site may be skipped. This takes at most 16w≤24W turns.

The four clocks, in order, are

    2x−ε,     2(x−s)+ε+2d,     −2s+ε,     −2x+ε−2d.

Each is 1-Lipschitz on edges and nonpositive on the displayed wave at t. Substitution gives clock j equal to r at the r-th requested site after t when on leg j, counting all legs together. Thus future spread cannot beat a requested protection. Only the displayed wave can cause nearby new burns: earlier burns have no unburnt unprotected neighbours at t, and a simultaneous wave outside the band cannot reach the spiral or the cut within the window. Nor is any requested vertex already burnt at t. Clocks 1 and 2 are nonpositive on local old burns, since an A burnt at t−m has both clocks ≤−m by h_s, and a B has an earlier A neighbour. Clock 3 is nonpositive on all local strip sites. Leg 4 lies at s<0 except its already protected endpoint.

## Checking the barrier

Draw A(x,s) at (x,s) and B(x,s) at (x−1/3,s−2/3). Two sites sharing a face may be joined straight across it without crossing any graph edge except at endpoints (when adjacent use their edge). Each consecutive pair of the spiral is adjacent or opposite on a face: their displacement from A to B in triples is a unit vector or a permutation of (1,1,−1). Consecutive guards along either horizontal rail also share a face.

The four legs are straight, joining

    (0,w), (a,d), (−d,d−2w), (d−4w,2d−4w), (3d−8w+2/3,−2/3).

Continue to the left on the two rails of heights w and −2/3 as far as the artificial cut at drawing abscissa −M−1/2 with M=10w. The vertical segment there closes a simple polygon. Leg 1 has nonnegative x and height at least d, leg 2 descends to d−2w<−1 while receding to x=−d, and legs 3 and 4 lie successively farther left below height −2/3 except at the endpoint of leg 4. Each horizontal rail meets only its attached leg.

Every burnt site to the right of the cut at t is inside the polygon. There are none beyond the local band by the first arrival bound on high rows. The A heights lie in [0,w−1], with x≤0 and x≤s−d. The right edge at height s≤d has abscissa a+(s−d)/2, strictly farther right; at d≤s<w it has abscissa w−s>0. For B, clocks 1 and 2 imply drawing coordinates x'≤−1/3 by integrality and x'−s'≤−d−1/6, with 0<s'<w. This gives the same inclusion.

The only edges crossing the cut are A(−M−1,s) to B(−M,s+1). The right endpoint lies inside exactly for 0≤s<w. Both endpoints in those cases have already burnt by t, since their coordinates are far enough left in the full band. Thus a future new burn spreading from inside cannot reach a new site on the left. It cannot cross any real side, as those guards are protected on time. A future new burn spreading from the left cannot reach the cut during the window because the entire wave on the left is beyond the band margin. Hence throughout the window the left side retains the old lower bounds and obligations, and the right cannot escape. This uses only the fact that each new burn has a neighbour newly burnt one turn earlier. The polygon contains fewer than 300w² graph sites by its coordinate ranges.

## Dealing with all remaining fires

**Test 1.** After the spiral protect every A(−M−1,s) outside 0≤s<w belonging to the modified region. There are at most W, since the old C is in a strip and the extra opened A sites have s=0. These late sites cannot burn within the window. Also choose a row well to the left of anything reachable by time t+L, and there protect all A sites belonging to the modified region, at most W more. Both payments fit in L. Retain on the left the modified region with these sites removed, restricted to the root side of the far-left cut. Resume the scheduled payments on the left. Any later duties on the right can be omitted. At the near cut the only possible crossings from this region now lead inside the polygon to sites already burnt at t, and crossings from its interior meet only old burns on the left. Thus arrivals from the right can never accelerate the remaining left dynamics. The obligations prevent any other exits, including past the far-left cut since every such step passes an A on that row. This traps the fire in a finite set.

**Test 2.** For each of the at most 13W new burns to the left at t, take an interval of integer x values of radius R=40W²+1 around its row. Merge overlapping or adjacent intervals. For each remaining [p,q] pay to guard the A sites of the observed strip on rows p−1 and q, at most 26W² protections in total. These rows are far from the changed sites around the spiral. Skip any already burnt or protected target. A path of new burns uses neither. No new burn can reach a cut site from the left-side wave before all moves are complete, since 24W+26W²<R, and the wave inside the polygon cannot reach the left. Through the window all new burns on the left stay within the observed strip by the old obligations and time bounds. The entire left wave at t is farther than L from the regularized part, so no opening affects the observed-strip restriction on its subsequent paths. Thus no path of new burns escapes its interval through the protected ends. Every crossing of an interval end uses the indicated A row.

There are at most 2W·13W·(2R+1) possible sites for new burns on the left and fewer than 300w² on the right. This sum is strictly below L=5000 W⁴ for W≥2. Since a noncontained fire must add at least one site per turn, it has stopped within the window, before any assumption about later spread is needed.
