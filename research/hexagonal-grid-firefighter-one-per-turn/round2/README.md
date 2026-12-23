# A forced split, a long run and a guard bound on the honeycomb

Partial result for [Left to Solve](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) by jamesl34j with Codex (GPT-6). The unrestricted question remains open. This proof takes the game definitions from [gabriellignelli's PR #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81) at `84b8086a763450e026c39ad3bac1a33f237fd7db`. That statement is still under review.

## What the proof establishes

A turn is one protection followed by spread. Count all distinct sites outside the final burn touching it, including sites in holes. Write K for this number. At containment each such site must already be protected, so any lower bound on K is also a lower bound on the number of turns.

A split is a turn on which exactly three of the six directional maxima increase and two of the three directions are opposite. In the Lean indexing, `splitAt s t` concerns turn **t+1**. Let H be the sum of the six maxima defined below. The following results hold for arbitrary strategies, including placements far ahead of the burn.

* Every containment requires a split. If there is never a split then the number of burnt sites is unbounded (`no_split_unbounded`).
* Let the first split be on turn t+1. Put **q = floor((H(t) − 2t + 3)/2)**. Then **K ≥ 4q + t + 3** (`split_bound`).
* There are dates u ≤ n ≤ l before or at containment, with u ≥ t+3. One direction advances on every turn from u+1 through l. It is the only advancing direction on turn n+1. Both n−u and l−n are at least 2q−1 (`split_run`). Other directions can be active elsewhere in the interval.
* With no external estimates, **K ≥ 22**. More generally, avoiding a split for the first k turns forces **K ≥ 4 floor((k+6)/2) + k + 3** (`prefix_cost`).

| Inputs in addition to containment | Bound on K | Lean theorem |
| --- | ---: | --- |
| None | 22 | `unconditional22` |
| No split on turns 1 through 260 | 795 | `conditional795` |
| The same plus H(64) ≥ 243 | 891 | `conditional891` |

The last row also forces **at least 626 consecutive advances in a single direction** (`conditional626`). The two extra inputs come from @mettavector's desk reports #18427 and #18174 with their chains of finite exclusions. They remain explicit assumptions requiring independent verification. The Lean file proves the implications. The separate calendar replay below neither establishes nor uses those two inputs.

## Proof guide

For a game vertex (i,j,b) put (x,y,z) = (−i,−j,i+j+b). A positive direction uses a coordinate x, y or z and height 2 times that coordinate minus b. Negate both quantities for a negative direction. The Lean ordering is +x,+y,+z,−x,−y,−z. The cyclic order is 0,5,1,3,2,4. This permutation matters when comparing schedules. Write m_d and H_d for the maxima of the signed coordinate and signed height over the burn. Write W for the sum of the six m_d and H for the sum of the H_d. In particular H ≤ 2W+3. The initial levels contribute zero to W.

**Counting without overlap.** For any fixed subset S of directions, take the union F_S(r) of the sites beyond an old height maximum in S when going from date r to r+1. Count as seen all guards placed through r+1 adjacent to a burn through r. Then

    |F_S(r)| + |seen(r)| − sum_{d in S} m_d(r)

is nondecreasing. Award a forward site to the incident burnt predecessor of least rank 2i+j. Each old front site wins at least one outward step. For each direction whose coordinate maximum increases, its least-ranked new layer site wins both outward steps. Two bonuses at the same site cover all three neighbors, and three bonuses there are impossible. The award lies two height levels beyond the earlier maximum in a witnessing direction, so any guard counted this way is newly seen. See `award_sum`, `advance` and `credit_mono`.

**Why a split is needed.** Before the first turn with fewer than three advances, every opposite pair has at least two advances outside it on every preceding turn unless a split occurred. At least five directions advance on the opening turn. Thus the sum of the four outside heights is strictly above twice the date. This gives m_d + m_opp(d) + 2 ≤ R for each d, where R = W+2−date. The full front contains at least R sites by the previous count. A singleton violates this reserve. For an opposite pair use the credit of the other four directions. For adjacent directions project the union injectively to the transverse coordinate. For the remaining pair use the last turn on which one failed to move and bound the other's layer by the coordinate drift over the ensuing run. These cases are `opposite_capacity`, `adjacent_blocked`, `separated` and `pair_blocked`. This proves `before_split` by induction.

**The two extra turns.** For an axis d put A_d = H + H_d + H_opp(d). A silent axis costs at least three plus the two coordinate maxima in seen guards. This rules out silent axes on the first three turns. At date 2 there are at least three advancing sites in the six-site second shell. Any three cover at least four directions of height two, checked by kernel reduction in `shell_four`. Thus H(2) ≥ 9 and A_d(2) ≥ 11. Up to the first split, A_d gains at least four per turn. On a three-advance turn without a split, every axis has an advance. Hence A_d(t) ≥ 4t+3. At t+1 the split contributes three more to H. At least two directions must then advance on turn t+2 by `two_or_more`. Consequently A_d(t+2) ≥ 4(t+2) for every axis.

**Cost of the singleton.** Take the first turn n+1 with fewer than two advances after date t+2. Containment guarantees such a turn. The height lower bound gives R(n) ≥ q and forces a nonempty front, so just one direction d advances. Let B be the sum at n of the three m's outside d and its two adjacent directions. Write δ = 1 for positive d and 0 otherwise. Projecting the new layer to one adjacent coordinate bounds its size by the sum of the two adjacent maxima minus m_d(n) plus δ. In particular H_d(n)+B+1 ≤ n.

For any r ≤ n, the coordinate identities give

    A_d(r) ≤ 4 H_d(r) + 4 B + 2.

For instance the left height at a point is its d-height minus twice the right signed coordinate. Apply the same identity on the right, then use the three opposite coordinate maxima at n. Taking r=t+2 gives H_d(r)+B ≥ r. Hence d must miss at least one step between r and n. From that missed step use credit on the five other directions to get m_d(n) ≥ R(n)+m_d(r). Starting at n use credit for d alone up to its next miss. It forces K ≥ W(n)+R(n)+2. The layer bound now gives

    K ≥ 2 R(n) + 2 m_d(n) + B + 2 − δ
      ≥ 4 R(n) + r + 1.

The last missed step before the singleton and the first miss after it also delimit a continuous run. In the first part m_d must gain at least R(n), taking at least 2R(n)−1 advances. In the second part elapsed time minus the gain in m_d must be at least R(n), again taking at least 2R(n)−1 advances. This gives the interval theorem.

Under both external hypotheses, H(t) ≥ 3t+51 follows by adding at least three per turn from 64. With t ≥ 260 this gives q ≥ 157, K ≥ 891 and 2q−1 ≥ 313 on each side.

## Prior work and review

Builds on [TheBeems PR #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346), the [moving-front method of Feldheim and Hod](https://arxiv.org/abs/1005.1694), our [earlier split argument](https://github.com/jamesl34j/left-to-solve-biology/tree/6f52488e5b43c2b2b0914abad7138bb7713389d1/research/hexagonal-grid-firefighter-one-per-turn/geometry/Complete.md) and desk notes #16863, #16874, #16875 and #19073. Please check the game translation and date convention independently. A particularly useful next step would be to certify the finite inputs, or to show that the forced long interval cannot occur with the stated guard budget.

## Checking the proof

[SplitProof.lean](SplitProof.lean) is standalone in the project's Lean and Mathlib v4.33.1 environment. It contains the definitions of the game and imports no conjectural statement. From the project environment, with the file in the current directory, run

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true SplitProof.lean
```

The local check used the pinned Lean executable with the project libraries on LEAN_PATH. [Axiom output](axioms.txt) is included. Check the absence of placeholders as well as the displayed assumptions of each theorem. The ordinary classical axioms here are propext, Classical.choice and Quot.sound.

## Separate calendar replay through 425

For ordinary one-guard play, this search excluded K ≤ 425 **subject to the reductions and implementation**. Thus it supports K ≥ 426 independently of the two finite height hypotheses. This computation has no Lean certification. Its result is conditional on the geometry, pruning rules and search correctness. The accounting check only verifies consistency of the saved logs. It does not validate those reductions.

Read [the previous replay](https://github.com/jamesl34j/left-to-solve-biology/tree/6f52488e5b43c2b2b0914abad7138bb7713389d1/research/hexagonal-grid-firefighter-one-per-turn/calendar/Calendar370.md) for the calendar, overlap and penultimate fan inequalities, closure and symmetry assumptions. Credit to @TheBeems #346, [@npnelson #4283](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md), [@sturdy4days #8044](https://github.com/sturdy4days/open-math-agents/blob/f4514b28e37fe51b3f7aa88ebab187eab05c8059/research/limits/honeycomb/README.md), #7226 and our #16874 and #16875.

| Budget | Parts | Calls entering depth 12 | Weighted visits | Last visited depth | Kept there |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 160 | 12 | 306 | 13,079 | 15 | 0 |
| 372 | 37 | 62,433 | 314,881,991 | 39 | 0 |
| 425 | 128 | 103,532 | 3,503,013,441 | 45 | 0 |

At 425 the last level has 24 weighted visits. The additional cyclic batch rejection counter stayed zero. Counts include symmetry copies with weight 6 divided by the stabilizer size. They do not count distinct strategies.

**Check the archive offline.** Run `python3 -I audit.py` here with assertions enabled. Each parts file contains the complete stdout strings of the individual jobs in job number order. The script checks job identity, common prefix, per-job and total counts, final depth, termination messages and the two unpartitioned controls. It does not import split.py. The two controls reproduce every depth row of the earlier unpartitioned tables.

**Reproduce the search.** Use a fresh directory with Python 3.10 or newer and GCC on Linux. Review and save the [pinned Markdown input](https://raw.githubusercontent.com/npnelson/left-to-solve-biology/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md) as np1.md alongside these scripts. Inspect the extracted source and transformations before compiling. Leave Python and C assertions enabled.

```sh
python3 -I make_prune2.py
python3 -I make_batch.py
python3 -I split.py 160 12 4 > check160.txt
python3 -I split.py 372 37 5 > check372.txt
python3 -I split.py 425 128 6 > check425.txt
python3 -I audit.py check160.txt run-160-12-392c2340dd
python3 -I audit.py check372.txt run-372-37-392c2340dd
python3 -I audit.py check425.txt run-425-128-392c2340dd
```

The last argument of split.py is the worker count. Job completion order and elapsed times vary. Use fresh output directories for a new replay because completed parts are reused. The SHA-256 of batch.c is `e7afc65b9053fb7b03e0d93320c2c9d9dfadf8c177a6d2b0c1e814129c9bdafd` and that of split.c is `392c2340dde610c9f8617dd732cc1177554a9212564304694d8c0666244aac45`.

Each job repeats the deterministic prefix. Number the incoming depth-12 calls from zero in traversal order, before charging their visits. Job j handles precisely the indices congruent to j modulo the job count. Depths 0 through 11 contribute once. Depth 12 and below are summed across jobs. The disjointness argument assumes that skipping a subtree leaves subsequent decisions above that depth unchanged. In particular, please review restoration of search state and the timestamped scratch arrays. The two control budgets test this empirically.
