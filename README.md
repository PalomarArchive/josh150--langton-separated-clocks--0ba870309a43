# Optimal separated clocks for cyclic Langton ants

**AI-assisted research draft · Unrefereed · 16 December 2026**

**[How the Ant Remembers Home](paper/How-the-ant-remembers-home-expanded.pdf)** · Illustrated introduction, expanded edition (PDF, 15 pages)

[Manuscript](paper/MANUSCRIPT.md) · [Sources and overlap with earlier work](paper/SOURCES.md) · [Verification log](verification/verification.log)

How small can a clock be if it scores the ant's pose separately from the whole board? We require at least one unit of gain on every move staying in an $n$ by $n$ square, for every coloring and pose in a fixed arrival class. The board score can depend jointly on all cells.

For a fixed cyclic word with positive right and left fractions $p,q$, the infimum of the range is

$$
M_n=\Theta_W\left(\frac{\lambda^n}{\sqrt n}\right),
\qquad \lambda=\sqrt{1+\frac{2}{pq}}.
$$

For RL and LR we give exact head and board minima, attained together for every square size. On odd squares the centered clock of [imfinn](https://github.com/imfinn/langton-two-black) attains these prices. On even squares one can average its four central translates. We also characterize when every range-minimizing field for a fixed feasible head is a sum of site scores.

The range gives an upper bound on the number of internal moves. The lower bounds here concern the certificates themselves. The results do not establish the growth rate of an ant started on a blank grid.

## Prior work and disclosure

[Hao Ke](https://www.kehao.me/papers/langtons-ant-clock/) developed exponential clocks and proved forced additivity for a [constant-increment model](https://doi.org/10.5281/zenodo.23844710). [imfinn's earlier Lean work](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareClockBarrier.lean) already gives the classical order barrier with arbitrary board terms. We claim no priority for that result.

AI agents generated the mathematics and Lean proofs under human direction. Codex drafted this text. Claude reviewed earlier versions and contributed mathematical results. This work has no independent human referee report. Compilation and kernel replay verify formal statements under their definitions and dependencies. Novelty, significance and correspondence with the intended model require separate assessment. See [attribution details](paper/SOURCES.md).

## Repository guide

- [paper/](paper/) contains the manuscript and source comparisons.
- [Lean/Core/](Lean/Core/) defines the model and proves the additive bounds and even-square theorem.
- [Lean/Odd/](Lean/Odd/) proves the odd-square theorem.
- [Lean/Separated/](Lean/Separated/) develops the nonlinear reduction and rigidity criterion.
- [Lean/Exact/](Lean/Exact/) combines both parities and compares the centered clocks.
- [scripts/](scripts/) runs the checks. [verification/](verification/) contains the axiom audit, kernel replay and recorded log.

## Companion software

[StepBound](https://github.com/josh150/stepbound) (planned repository) is a Python command-line tool for exploring these clocks on finite register machines. Its 10×10 RRRLL ant example lets you compare a separated clock with a ranking whose pose score also depends on the current cell’s color. You can check both saved certificates using only Python’s standard library.

The Lean proofs in this repository do not verify StepBound’s implementation or its certificate checker.

## Review map

| Review question | Start here |
|---|---|
| What are the moves and states? | [Specification.lean](Lean/Core/Specification.lean), [Nonlinear.lean](Lean/Separated/Nonlinear.lean) |
| Why is the sharp rate valid for arbitrary fields? | [Solution.lean](Lean/Core/Solution.lean), [Transfer.lean](Lean/Separated/Transfer.lean), especially `Nonlinear.sharp` |
| What are the exact results? | [OddSpec.lean](Lean/Odd/OddSpec.lean), [Closed.lean](Lean/Exact/Closed.lean), [Combined.lean](Lean/Exact/Combined.lean), [Transfer.lean](Lean/Separated/Transfer.lean) |
| How does the earlier construction compare? | [Comparison.lean](Lean/Exact/Comparison.lean), [§5 of the manuscript](paper/MANUSCRIPT.md#5-which-clock-attains-these-prices) |
| Does the rigidity proof cover arbitrary phases? | [Rigidity.lean](Lean/Separated/Rigidity.lean), [AntRigidity.lean](Lean/Separated/AntRigidity.lean), especially `Rigidity.cyclic` |

In the rigidity files `low` is the least nonnegative feasible potential, equivalently the heaviest ending-walk weight for the finite ant graphs. `pinned` tests equality with the complementary reverse envelope. `exactSite` asks whether each successor step has an arc tight for the least potential. Sections 2 and 6 explain the graph interpretation. The formal statements do not require enumerating walks.

## Reproduce

With elan, Git, a POSIX shell and Python 3 available, the toolchain file selects Lean 4.24.0. The manifest pins mathlib and dependencies. From this directory run

```sh
lake exe cache get
lake env ./scripts/check.sh
python3 scripts/check_centers.py
python3 scripts/check_examples.py
```

The script builds the project from source in a fresh subdirectory of `.build/`, prints axiom lists and replays 32 targets across 41 modules with Lean's kernel. Each invocation leaves its own build tree. The recorded run used the same pinned Lean and existing compiled mathlib dependencies via PATH and LEAN_PATH. For optional module checking, set LEAN4LEAN to the absolute path of a compatible binary before running the script.

[The recorded run](verification/verification.log) additionally checked 434 declarations across 16 extension modules with [Lean4Lean](https://github.com/digama0/lean4lean/tree/4faf51403bc4cb35cf6666d91fc9c938ae46d3aa) against loaded imports, using a local Lean 4.24 compatibility build. This module check trusts the imports. Earlier Comparator checks on the original additive project do not cover the extensions. No claim of full independent re-verification is made.

The centered-clock script checks both component prices and 698,880 internal turns on sides 1 through 64. The example script checks an interacting three-phase field optimum and the five-phase total optimum. For LRR the single L comparison at each site sums to the lower bound four on the field range. The five-phase lower bound is in §6.

Check the source snapshot before building with `shasum -a 256 -c SHA256SUMS`.

**Paper-only details** include the parity limits, the direct walk interpretation, the example optimality arguments, and mapping the earlier implementation to the formal table equations. Some proofs in the manuscript use face weights where Lean uses reflected local inequalities. Those proofs share the same conclusions.
