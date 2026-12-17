# Optimal separated clocks for cyclic Langton ants

**AI-assisted research draft · Unrefereed · 16 December 2026**

**[How the Ant Remembers Home](paper/How-the-ant-remembers-home-expanded.pdf)** · Illustrated introduction, expanded edition (PDF, 15 pages)

[Manuscript](paper/MANUSCRIPT.md) · [Sources and overlap with earlier work](paper/SOURCES.md) · [Verification log](verification/palomar.log)

How small can a clock be if it scores the ant's pose separately from the whole board? We require at least one unit of gain on every move staying in an $n$ by $n$ square, for every coloring and pose in a fixed arrival class. The board score can depend jointly on all cells.

For a fixed cyclic word with positive right and left fractions $p,q$, the infimum of the range is

$$
M_n=\Theta_W\left(\frac{\lambda^n}{\sqrt n}\right),
\qquad \lambda=\sqrt{1+\frac{2}{pq}}.
$$

For RL and LR we give exact head and board minima, attained together for every square size. On odd squares the centered clock of [imfinn](https://github.com/imfinn/langton-two-black) attains these prices. On even squares one can average its four central translates. We also characterize when every range-minimizing field for a fixed feasible head is a sum of site scores.

The range gives an upper bound on the number of internal moves. The lower bounds here concern the certificates themselves. The results do not establish the growth rate of an ant started on a blank grid.

## Four claims for review

Start with [Challenge.lean](Challenge.lean). It gives the complete statements
using only Mathlib imports. [AntSolution.lean](AntSolution.lean) supplies proofs
under the same names. [comparator.json](comparator.json) selects the four
results and [formalization.yaml](formalization.yaml) records sources,
authorship, automation and scope. This snapshot is prepared for review.
It makes no claim of Palomar registration.

1. **Growth.** `AntClock.growth` proves finiteness at every size and the
   displayed two-sided estimate for every side of at least six. The
   constants may depend on the word. They work for both choices of
   arrival parity. At each cell the permitted axis alternates with the
   parity of the sum of its coordinates.
2. **Exact binary prices.** `AntClock.binary` gives one test for every
   positive side. For RL and LR, a pose budget and a board budget are
   jointly feasible exactly when each reaches the stated threshold.
   The odd and even formulas use the same weighted binomial sum.
   Both minima can be achieved by a single clock.
3. **Register reduction.** `AntClock.registers` fixes the pose or control
   score. A rule can inspect and change one register and must apply
   regardless of every other register. Each register can have its own
   nonempty finite alphabet. Whenever a whole-memory score works, one
   table per register suffices without increasing its range. This extends
   the argument of §2. In [Registers.lean](Lean/Separated/Registers.lean),
   `AntRegisters.specialize` proves that reading and rewriting the old
   cell gives exactly the internal ant rules. The growth proof retains
   the original direct reduction in [Nonlinear.lean](Lean/Separated/Nonlinear.lean).
4. **Rigidity.** `AntClock.rigidity` asks when *every* optimal board
   score must be additive. For a common finite alphabet, encode each
   required local increase as a weighted directed edge. When each
   local system is feasible, the least global range is the sum of the
   local prices. Every minimizer is additive exactly when either all
   sites have coincident lower and upper envelopes, or at most one
   site allows different potential shapes up to translation. This
   criterion is proved for general local graphs. The cyclic ant
   specialization appears in [AntRigidity.lean](Lean/Separated/AntRigidity.lean).

The last two claims distinguish the existence of an additive optimum
from the stronger assertion that no interacting optimum is possible.
The heterogeneous extension applies to the existence result. The
rigidity statement uses a common alphabet.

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

This branch uses Lean and Mathlib 4.37.0. The manifest pins dependency
commits. Start with a fresh checkout, Elan, Git, a POSIX shell and Python 3.
Check the source inventory before building.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get $(grep -h '^public import Mathlib' Challenge.lean Lean/*/*.lean Lean/Core/R4/*.lean | cut -d' ' -f3 | sort -u)
lake build
lake env ./scripts/check.sh
python3 scripts/check_centers.py
python3 scripts/check_examples.py
```

The four intentional `sorry` warnings belong only to the independent
Challenge. The Solution does not import it. The separate source rebuild
in `scripts/check.sh` excludes the Challenge and replays 39 targets from
43 modules, including proof bodies in private module data. The
[earlier Lean 4.24 run](verification/verification.log) is retained as
historical evidence for the original development.

For the local sandboxed comparison, use Linux with Bubblewrap in a fresh
checkout. Run the cache command above, then run

```sh
./scripts/check-palomar.sh
```

The script uses the bundled Comparator and requests con-ron and NanoDa
in addition to Lean's kernel. The extra kernel paths exist only in a
temporary configuration. The registry controls its own verification
environment. See the [local comparison record](verification/comparator.log)
for the tested configuration. Machine checks cannot establish that the
stated model captures the intended question or resolve authorship and priority.

The centered-clock script checks both component prices and 698,880 internal turns on sides 1 through 64. The example script checks an interacting three-phase field optimum and the five-phase total optimum. For LRR the single L comparison at each site sums to the lower bound four on the field range. The five-phase lower bound is in §6.

**Paper-only details** include the parity limits, the direct walk interpretation, the example optimality arguments, and mapping the earlier implementation to the formal table equations. Some proofs in the manuscript use face weights where Lean uses reflected local inequalities. Those proofs share the same conclusions.
