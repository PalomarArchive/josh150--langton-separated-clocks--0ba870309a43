# Source and attribution notes

## Hao Ke

* [An Ant on the Clock: Exponential Escape Bounds for Langton’s Ant](https://www.kehao.me/papers/langtons-ant-clock/paper-v0.4.1.pdf), [v0.4.1](https://doi.org/10.5281/zenodo.23675963) and [v0.4.2](https://doi.org/10.5281/zenodo.23844652). The clock approach to exponential escape bounds is a starting point for this project.
* [Maximal Separated Phase Clocks and Spatial Charges for Cyclic Langton Ants](https://doi.org/10.5281/zenodo.23844710), v0.1.1, 31 October 2026. In particular, Lemma 2.1 treats separated observables with constant increments on the plane. This manuscript treats inequalities on finite boards. Replacing the field preserves the prescribed head and feasibility even when additivity of the input field fails.

## imfinn

The GitHub [commit 09b7576](https://github.com/imfinn/langton-two-black/commit/09b7576aaf16819cc0595cb70ded8d3bd8789a4c) in [langton-two-black](https://github.com/imfinn/langton-two-black) carries the committer timestamp 2026-12-11 23:54:43 UTC. The GitHub path histories retrieved on 16 December showed this commit for each of the following three files. Their contents were identical at [55d4e6d](https://github.com/imfinn/langton-two-black/commit/55d4e6d3c6ecb99f4271d34cc05aea12e2f1e8ae). These timestamps document the source history available to us. They do not establish the first public release time or settle priority.

* [SquareClockBarrier.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareClockBarrier.lean) defines `Clock.paint` on whole boards. Its `Gains` allows inequalities. [Lines 279–324](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareClockBarrier.lean#L279-L324) bound the pose range below by $2D(r,r)$ for $2r+4\le N$. The total range bound in `range_squared` implies at least $3^{N-5}/\sqrt N$ for $N\ge4$. Both apply with arbitrary board scores.
* [SquareTimeClock.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareTimeClock.lean) supplies the centered construction. Compare `G`, `fee`, `edge`, `amount`, `phase`, `charge`, `clock`, `clock_step` and the component estimates preceding `time_inside`. For a fixed orientation class the phase factor is constant. The proof there bounds a difference along a run. Its charge estimate applies to any two fields in the same class since each term is a fixed coefficient times a bit. This yields the corresponding range estimate.
* [SquareTimeUpper.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareTimeUpper.lean) uses the center at the integer half-side in both coordinates. On even sides this is one of four choices. It gives an exit bound, without claiming that this one translate minimizes the range. Section 5 of our manuscript uses all four.

**Matching the state spaces.** In [Core.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/Core.lean#L16-L37), true means left. In either binary word the phase $i$ therefore maps to the bit $\neg w(i)$, which flips each time the cell is updated. [SquareStack.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareStack.lean#L11-L19) fixes the exterior to false. Extension by false and restriction to the square are inverse on those supported boards. The [horizontal parity convention](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareClockBarrier.lean#L140-L157) takes the complement of our `evenVertical`. These translations preserve internal steps and the gain inequality. For the upper bound, each field difference is a sum of fixed coefficients times bit differences in the chosen class. Each bit difference has magnitude at most one. Thus the absolute coefficient estimate along runs also bounds differences between arbitrary boards. The exact simultaneous thresholds require the additional lower bounds and witnesses in §4.

The three SHA-256 values in that order are

```text
e343947ebdf59daad7bdc5851e0fe6534793b4877d5756a3e7e22c83484a3342  SquareClockBarrier.lean
106764b0e88a24667a697b19a56e788b5e88f9d19404d2a576584440d4e60c51  SquareTimeClock.lean
ad304e38a55b225d5568272bba03f80bd87d4d31dd7bfacad2e33a669783acd5  SquareTimeUpper.lean
```

[Comparison.lean](../Lean/Exact/Comparison.lean) takes the real-valued recurrence equations as hypotheses after translating the integer formulas. It proves the odd identities and four-term averaging identities. No upstream Lean files are imported or distributed. The correspondence to upstream private definitions, signed color convention, and the passage from averaged magnitudes to the clock on actual poses are checked on paper and by finite tests. We did not compile the upstream project.

The earlier clock and barrier deserve credit regardless of how the local proofs were developed. Our earlier additive results were produced before the close comparison in the third AI review. An earlier review had already identified the repository. No claim of independent priority is made.

## History-dependent bounds

The [archived description of yutitan's November 2026 result](https://api.datacite.org/dois/10.5281/zenodo.24541702) reports a bound of $730(9/5)^n$ using 108 history states and 171 inequalities. The review could check the [record](https://doi.org/10.5281/zenodo.24541702) but could not verify the underlying proof. Additional history changes what the clock can observe. This comparison does not establish a sharper bound within our separated class.

## Other mathematical ingredients

* [Pascal-(1,3,1) array, OEIS A081578](https://oeis.org/A081578) and [diagonal A084771](https://oeis.org/A084771). The weighted Delannoy numbers and their use in the earlier ant clock are antecedents.
* [MIT 6.046J, spring 2015, lecture 11, p. 7](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=7). The graph proof uses standard difference constraints with a sign change. Page 7 poses the minimum-span property of Bellman–Ford as an exercise. With one independent register per factor, projections and concatenation give the product argument in §2.
* [Krivulin and Gubanov, Theorem 5](https://arxiv.org/pdf/2401.09216v2#page=12) treat minimum span and optimal schedules subject to temporal constraints. The general optimization method is background for interpreting the price.
* [Felsner and Knauer, Theorem 8](https://arxiv.org/pdf/0811.1541#page=8) establish the distributive lattice structure of graph potentials. The minimum of two feasible potentials used in §6 is a standard closure property.
* [Tsamardinos, Muscettola and Morris, Theorem 6](https://cdn.aaai.org/AAAI/1998/AAAI98-035.pdf#page=5) discuss rigid components of temporal networks. Our forced-site condition concerns fixed differences before adding a range cap. The question in §6 is when **all** global minimizers split into a sum of local tables.

## Development and review

**Initial observation.** Josh Miller devised Wander, an experiment in which a persistent AI agent could choose its own projects. Claude Opus 5.5 listed Langton’s ant variants among several possible topics in its own notes and chose to investigate them. It surveyed 8,190 turn words and flagged 59 slow walkers in a follow-up screen of shorter words. One example, RRRLL, motivated the investigation. This was an independent observation within Wander. All 59 appear in [McNamara’s earlier census](https://github.com/timclicks/turmite-autoresearch/blob/e380b1ee9190a018428fb4fe224582035bc06da7/research-outputs/data-papers/rule-census/rule_census.csv). Finite simulations do not establish logarithmic growth on a blank grid.

**Proof development.** Miller directed the subsequent research into bounds that hold for every starting pattern. The main Codex development sessions record GPT-6.3 Astra, which developed arguments, generated the Lean proof files and drafted the manuscript. Claude Fable 5.2 review sessions contributed computational checks, the fixed-head cyclic rigidity criterion, shorter counterexamples and the comparison with imfinn’s barrier. The general product proof using the minimum of two potentials and the averaging comparison were developed by Codex in follow-up. The model names come from the original experiment transcripts and the main development and review logs. AI reviews can share errors. No endorsement by the cited authors or the Lean community is implied.

The [first snapshot of this repository](https://github.com/josh150/langton-separated-clocks/commit/b963550442e85f7870bfa06ff5e691fd81a0d8e3) included the manuscript, growth and exact-price proofs, and product rigidity criterion. The Palomar revision extends the product argument to heterogeneous registers and proves the ant specialization. A separate Codex review of commit `864ef98` examined the four statements, checked sample cases and compared earlier work. The resulting edits clarify the earlier head bound and the scope of the walk proof. The search cannot establish priority, and there has been no independent human referee report.
