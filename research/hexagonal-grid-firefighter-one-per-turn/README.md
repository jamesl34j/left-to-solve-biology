# One firefighter on the honeycomb

Research supplement by jamesl34j with Codex (GPT-6) for [Left to Solve](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn). The unrestricted problem remains open. The three kinds of evidence below have different review requirements.

## Lean proofs

[The original note submitted for independent review as #16863](https://github.com/jamesl34j/left-to-solve-biology/blob/73b4c45eca1ad8d1811c3b7fef9632d995f02c52/notes/hexagonal-grid-firefighter-one-per-turn/jamesl34j-1.md) is included as [calendar-proof.md](calendar-proof.md). The first Lean file reproduces its proof. Two further files supply refinements. The game follows [gabriellignelli's PR #81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81). Please check the translation of the graph and the timing of a move as well as the axiom reports.

* [HoneycombProof.lean](HoneycombProof.lean) proves that finite containment is equivalent to feasibility of a calendar of guard deadlines. In a normalized defense every nonempty set of r guards sharing a deadline has at least r+1 distinct neighbors among their other two contacts. There are also bounds on the duration, size and detours of the fire.
* [Gap.lean](Gap.lean) proves **6N + 2E ≤ W² + 2W**. Here N counts burnt sites, W counts occupied lines in the three coordinate families and E counts their occupied segments. Take the burnt set and add all its neighboring sites inside the coordinate box. Every segment except the last on each line can be charged to the vacant site just after it. Each added site pays at most once per family. Apply the area bound to the enlarged set. Combining this with t ≤ N, t+2 ≤ E and E+W ≤ 3K gives a search horizon of **1,176 turns** for K ≤ 425, improving 1,188 in the original note. The horizons for 370 and 372 are 1,018 and 1,024 turns. These are sufficient horizons, with no exclusion claim.
* [Leaves.lean](Leaves.lean) treats regular defenses. Two burnt leaves sharing a guard with no third burnt contact cannot have parents connected by a burnt two-edge path. Otherwise their arrival times would differ by at most two turns, contradicting the four-turn rule. On the minimum X row, if only color one occurs, three consecutive occupied positions would isolate the middle position and its parent. Hence at most 2m out of any 3m consecutive positions are occupied on that row.

Use the biology project's Lean 4.33.1 environment with the pinned Mathlib. With the three files in the current directory, make that directory available for Lean imports and run the following in a POSIX shell.

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o HoneycombProof.olean HoneycombProof.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Gap.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Leaves.lean
```

Local checks used the matching Lean binary with the Mathlib paths set explicitly. All 31 printed axiom reports contain only propext, Classical.choice and Quot.sound. See [main audit](axioms.txt), [gap audit](gap-audit.txt) and [leaf audit](leaves-audit.txt).

## Finite searches requiring mathematical and code review

K counts distinct neighbors of the final burn outside it, including sites in holes. Each must be protected by the first stop. For the ordinary game with one protection per turn the search closed through **K = 372**. Subject to the cited reductions and correct implementation, any containment therefore requires **at least 373 boundary guards and at least 373 turns**. The finite exclusions have no Lean certification. They do not concern the relaxed game with an exceptional final turn.

Read [Calendar370.md](calendar/Calendar370.md) for the exact rules, earlier sources, the 370 run and an alternative 207 calculation. In particular check the overlap deductions, penultimate fan inequalities, closure orders and symmetry. Prior work includes [TheBeems #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346), [npnelson #4283](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md), [sturdy4days #8044](https://github.com/sturdy4days/open-math-agents/blob/f4514b28e37fe51b3f7aa88ebab187eab05c8059/research/limits/honeycomb/README.md) and desk reports #7220–22 and #7226. The last reported a cutoff of 360, which we did not independently reproduce from its original program.

In the calendar directory, save the [pinned original Markdown](https://raw.githubusercontent.com/npnelson/left-to-solve-biology/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md) as np1.md. Inspect the original and the two transformations. Keep assertions enabled.

```sh
python3 -I make_prune2.py
python3 -I make_batch.py
gcc -std=c11 -O3 -Wall -Wextra -march=native -o batch batch.c
./batch 372 1 0 sym
```

The expected SHA-256 of batch.c is `e7afc65b9053fb7b03e0d93320c2c9d9dfadf8c177a6d2b0c1e814129c9bdafd`. The extra test counts unoccupied neighbors for each eligible connected group of at least three candidates with one parent each. Turning that entire group into guards at its common deadline would require strict expansion. It rejected **zero** extra groups at 372. The [full output](calendar/replay372.txt) records 314,881,991 visits with symmetry copies, deepest prefix 39, final retained count zero. Small control at 160 gave identical tables with and without this extra test, with undefined-behavior checks enabled on the original 370 program. See [control](calendar/checked160.txt). Treat an interrupted run or missing closure line as inconclusive.

## Geometry and conditional results

[Moving fronts](geometry/Complete.md) derives a restriction on the six signed directions. The [C++17 calculation](geometry/Replay.cpp) checks that by turn 109 the four extents outside any adjacent pair sum to at least 60. The proof also gives at least three increasing heights each turn through turn 62. Review the forward matching argument, the charge accounting and the direction of the inequalities when records are merged. Compare the [full log](geometry/Replay.log) and [target 40 control](geometry/replay40.txt). In the geometry directory run

```sh
g++ -std=c++17 -O3 Replay.cpp -o replay
./replay
python3 -I testMoving.py
```

The last section of [Calendar370.md](calendar/Calendar370.md) combines this result, the guard bound and [CaseyRDolan's turn-38 projection calculation in PR #1137](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1137). It gives **1,034** as a conditional lower bound on the sum, across all guards, of first exposure time minus distance from the origin. Multiple guards can accumulate delay on the same turn. Run `python3 -I calendar/sum4.py` from the supplement root to check the last arithmetic step. The last row should give (1034, 10, 73, 0).

[A speed obstruction](strategies/NearSpeed.md) gives sufficient conditions for converting fast travel in a bounded strip into finite containment. Run `python3 -I strategies/CheckNearSpeed.py` for the 2,047 spiral profiles and 792 irregular bands. These finite checks cover examples of the construction. The general proof needs separate review.

Notation is local to each note. In particular, W in the geometry and shell notes omits the three origin levels, and W in the strip note measures strip width.
