# Černý conjecture: computer search for long reset words

The [Černý conjecture](https://www.proofatlas.ai/open-problems/#problem-cerny-conjecture) (Černý, 1964) states that every synchronizing deterministic automaton with $n$ states has a reset word of length at most $(n-1)^2$.

**Proved.** No new theorem. The searches below found no automaton whose shortest reset word is longer than $(n-1)^2$.

**Open.** The conjecture for all $n$.

## Searches

Every program computes the reset threshold exactly, by breadth-first search on the subsets of states, for automata with at most 20 states and at most 4 letters.

* **Controls.** The Černý automata $C_n$ reach $(n-1)^2$ exactly for $n=4,\dots,14$.
* **Families.** Random automata; one permutation letter with a letter of defect one; actions of $\mathrm{PSL}_2(p)$ with an idempotent or a defect-one letter; strongly irreducible synchronizing automata with $k=2,3,4$ letters and $n=8,\dots,13$; an $n$-cycle with a swap-and-merge letter, and two cycles with a bridge letter and a merge letter, for $n=13,14$; automata with letters of defect two, by an evolutionary beam search.
* **Outcome.** More than $3.5$ million exact evaluations, none above $(n-1)^2$.

These are finite searches in small families. They give no bound for other automata.

## Programs

| File | Content |
|---|---|
| [reset_threshold.c](experiments/reset_threshold.c) | Exact reset threshold, the controls $C_4,\dots,C_{14}$, random search |
| [permutation_search.c](experiments/permutation_search.c) | Permutation letters with a defect-one letter, including $\mathrm{PSL}_2(p)$ actions |
| [irreducible.c](experiments/irreducible.c) | Strongly irreducible synchronizing automata |
| [beam_search.c](experiments/beam_search.c) | Sweeps over cycle, bridge, swap and merge constructions |
| [multi_defect.c](experiments/multi_defect.c) | Evolutionary beam search over automata with letters of defect one and two |
| [parallel_search.sh](experiments/parallel_search.sh) | Runs the random search for several sizes in parallel |
