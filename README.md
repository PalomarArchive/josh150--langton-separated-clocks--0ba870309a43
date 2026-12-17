# Optimal separated clocks for cyclic Langton ants

**AI-assisted research draft · Unrefereed · 16 December 2026**

**[How the Ant Remembers Home](paper/How-the-ant-remembers-home-expanded.pdf)** · Illustrated introduction for general readers, revised edition (PDF, 15 pages)

[Manuscript](paper/MANUSCRIPT.md) · [Sources and overlap with earlier work](paper/SOURCES.md) · [Verification log](verification/palomar.log)

How small can a clock be if it scores the ant's pose separately from the whole board? We require at least one unit of gain on every move staying in an $n$ by $n$ square, for every coloring and pose in a fixed arrival class. The board score can depend jointly on all cells.

For the classical two-phase ant, imfinn already established the order of growth of the best separated clock. We ask how that order depends on the turn word and exactly how much range the pose and board each require in the classical case.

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

A pose specifies a cell and an incoming heading. Choose whether the arrival
axis is vertical on cells of even coordinate sum. On odd cells it switches
axes. Both directions along the allowed axis count, even if the preceding
cell was outside. Every allowed pose pairs with every coloring, including
states about to exit. An internal move reads the old cell, turns, advances
that cell's phase cyclically and steps to an adjacent cell inside the square.
Counting the first step out adds one. The empty square has budget zero by
the empty-pose convention. On side one constant scores suffice.

1. **Growth.** `AntClock.growth` proves finiteness at every size and the
   displayed two-sided estimate for every side of at least six. The
   two positive constants may depend on the word and work for both
   arrival classes. The clock can depend on the class and the side.
2. **Exact binary prices.** `AntClock.binary` gives one test for every
   positive side. For RL and LR, a pose budget and a board budget are
   jointly feasible exactly when each reaches the stated threshold.
   The odd and even formulas use the same weighted binomial sum.
   Both minima can be achieved by a single clock.
3. **Supporting register reduction.** `AntClock.registers` applies standard
   difference constraints to finitely many independent registers. It fixes
   the score on an arbitrary set of controls, which can be infinite.
   A rule inspects and updates one register and must apply in every
   assignment of the other registers. Each register can have its own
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

Here feasibility means that a real potential satisfies every local
difference inequality. The graph may have infinitely many weights on the
same ordered pair. The lower envelope is the pointwise least nonnegative
feasible potential. Its maximum is the local price. The upper envelope
subtracts the lower envelope for reversed edges from that price. A site is
forced if **all** feasible potentials have the same differences, even without
a range cap.

The last two claims distinguish the existence of an additive optimum
from the stronger assertion that no interacting optimum is possible.
The heterogeneous extension applies to the existence result. The
rigidity statement uses a common alphabet.

### Exact binary thresholds

Write $N=n+1$ for the physical side in `AntClock.binary`, and let
$S_k=\sum_{j=0}^k 4^j\binom{k}{j}^2$. For $k\ge 0$ the thresholds are

| Side $N$ | Minimum pose range | Minimum board range |
|---|---|---|
| $2k+1$ | $2(S_k-1)$ | $S_{k+1}-1-4(k+1)^2$ |
| $2k+2$ | $S_{k+1}-S_k-2$ | $(S_{k+2}-S_{k+1})/2-1-(2k+3)^2$ |

For either word and either class, one clock achieves both entries in its
row. For example, side two requires pose range 2 and board range 4.
The theorem makes no claim of uniqueness or simultaneous attainment for
longer words.

## Prior work and disclosure

[Hao Ke](https://www.kehao.me/papers/langtons-ant-clock/) developed exponential clocks and proved forced additivity for a [constant-increment model](https://doi.org/10.5281/zenodo.23844710). For either arrival class, imfinn's [SquareClockBarrier](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareClockBarrier.lean#L279-L324) gives classical lower bounds on **both pose and total range**, allowing arbitrary board scores. The [centered clock](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareTimeClock.lean) gives matching order. We claim no priority for those results. Our binary comparison determines the exact simultaneous component thresholds.

To match conventions, encode a phase by the negation of its turn bit.
Upstream true means left, and the upstream horizontal parity flag is the
complement of our vertical flag. Extend a finite board by false outside
the square. Restriction recovers the original coloring. See the
[state correspondence and coefficient argument](paper/SOURCES.md#imfinn).

The [initial project snapshot](https://github.com/josh150/langton-separated-clocks/commit/b963550442e85f7870bfa06ff5e691fd81a0d8e3) presented the manuscript and Lean
proofs together. This revision adds the register extension, its ant
specialization and the four-statement comparison. The origin designation
in the metadata refers to the project as a whole. Priority remains open.

Josh Miller designed Wander, an experiment in which AI agents could choose what to investigate. With no assigned task, Claude Opus 5.5 explored Langton’s ants and singled out unusually slow walks. Those observations prompted the question of how long a clock can allow an ant to stay in a square. The slow rules also appear in earlier public data.

Miller directed the follow-up research. GPT-6.3 Astra in OpenAI Codex developed mathematical arguments, generated Lean proofs and drafted the manuscript. Anthropic’s Claude Fable 5.2 reviewed the work and contributed arguments and counterexamples. This work has no independent human referee report. Compilation and kernel replay verify formal statements under their definitions and dependencies. Novelty, significance and correspondence with the intended model require separate assessment. See [attribution details](paper/SOURCES.md).

## Repository guide

- [paper/](paper/) contains the manuscript and source comparisons.
- [Lean/Core/](Lean/Core/) defines the model and proves the additive bounds and even-square theorem.
- [Lean/Odd/](Lean/Odd/) proves the odd-square theorem.
- [Lean/Separated/](Lean/Separated/) develops the nonlinear reduction and rigidity criterion.
- [Lean/Exact/](Lean/Exact/) combines both parities and compares the centered clocks.
- [scripts/](scripts/) runs the checks. [verification/](verification/) contains the axiom audit, kernel replay and recorded log.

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

To reproduce the optional Lean4Lean check in the verification log, replace
the `lake env ./scripts/check.sh` line above with

```sh
LEAN4LEAN="$(lean --print-prefix)/bin/lean4lean" lake env ./scripts/check.sh
```

This uses Lean 4.37's `leanexport` to pass the 19 named results in
[AuditResults.lean](verification/AuditResults.lean) and their dependencies
to Lean4Lean. They include the register reduction and all four Palomar
claims. This check covers the exported declarations only.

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

The centered-clock script checks 698,880 internal turns on sides 1 through
64 and compares the witnesses with the component formulas. The example
script checks the gains, field ranges and interactions of the LRR and
LRLRR witnesses. The lower bounds establishing optimality are given in
§6 of the manuscript.

### Manual Palomar preflight

The [Palomar preflight workflow](.github/workflows/palomar-preflight.yml)
runs only on manual request. It calls Palomar’s full mechanical verifier
with read-only repository access. It declares that the person running it is
a responsible author or maintainer of the formalization. Run it only if
that describes you.

1. In GitHub, open **Actions → Palomar preflight → Run workflow**.
2. Select `main`. Leave **commit** blank to check the selected branch’s tip
   at dispatch, or enter a full 40-character Git SHA for a published commit
   in this repository. Use the exact SHA intended for submission.
3. Choose **Run workflow**. Check the run summary and report artifact for
   the intended commit and a mechanical result of `status: pass`.

Runs are public. The check does not submit, register or request editorial
review. When updating the [pinned verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/371b10270cd842146ac1d535cfa756092da526ff),
keep the workflow’s `uses` revision and `pipeline_commit` identical.

### Scope of verification

Lean proves the growth estimate by compressing arbitrary fields, folding
local inequalities, estimating a central recurrence and bounding an explicit
clock. The manuscript gives an alternative argument using weighted faces
and marked paths. The four claims above are the full Comparator selection.

Separate Lean proofs cover the register interpretation of ant moves, the
cyclic criterion, binary additivity at optimality and conditional averaging
identities. The signed correspondence with upstream code, the parity limits,
the walk interpretation and the small examples' optimality arguments rely
on written proofs. The finite tests check particular witnesses.
