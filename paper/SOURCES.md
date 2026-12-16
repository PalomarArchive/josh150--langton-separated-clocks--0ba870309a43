# Source and attribution notes

## Hao Ke

* [An Ant on the Clock: Exponential Escape Bounds for Langton’s Ant](https://www.kehao.me/papers/langtons-ant-clock/paper-v0.4.1.pdf), v0.4.1. The clock approach to exponential escape bounds is a starting point for this project.
* [Maximal Separated Phase Clocks and Spatial Charges for Cyclic Langton Ants](https://doi.org/10.5281/zenodo.23844710), v0.1.1, 31 October 2026. In particular, Lemma 2.1 treats separated observables with constant increments on the plane. This manuscript treats inequalities on finite boards. Replacing the field preserves the prescribed head and feasibility even when additivity of the input field fails.

## imfinn

The GitHub [commit 09b7576](https://github.com/imfinn/langton-two-black/commit/09b7576aaf16819cc0595cb70ded8d3bd8789a4c) in [langton-two-black](https://github.com/imfinn/langton-two-black) carries the committer timestamp 2026-12-11 23:54:43 UTC. The GitHub path histories retrieved on 16 December showed this commit for each of the following three files. Their contents were identical at [55d4e6d](https://github.com/imfinn/langton-two-black/commit/55d4e6d3c6ecb99f4271d34cc05aea12e2f1e8ae). These timestamps document the source history available to us. They do not establish the first public release time or settle priority.

* [SquareClockBarrier.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareClockBarrier.lean) defines `Clock.paint` on whole boards. Its `Gains` allows inequalities and `range_squared` gives the classical lower bound. This already covers nonlinear board scores at the level of growth order.
* [SquareTimeClock.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareTimeClock.lean) supplies the centered construction. Compare `G`, `fee`, `edge`, `amount`, `phase`, `charge`, `clock`, `clock_step` and the component estimates preceding `time_inside`. For a fixed orientation class the phase factor is constant. The proof there bounds a difference along a run. Its charge estimate applies to any two fields in the same class since each term is a fixed coefficient times a bit. This yields the corresponding range estimate.
* [SquareTimeUpper.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareTimeUpper.lean) uses the center at the integer half-side in both coordinates. On even sides this is one of four choices. It gives an exit bound, without claiming that this one translate minimizes the range. Section 5 of our manuscript uses all four.

The three SHA-256 values in that order are

```text
e343947ebdf59daad7bdc5851e0fe6534793b4877d5756a3e7e22c83484a3342  SquareClockBarrier.lean
106764b0e88a24667a697b19a56e788b5e88f9d19404d2a576584440d4e60c51  SquareTimeClock.lean
ad304e38a55b225d5568272bba03f80bd87d4d31dd7bfacad2e33a669783acd5  SquareTimeUpper.lean
```

[Comparison.lean](../Lean/Exact/Comparison.lean) takes the real-valued recurrence equations as hypotheses after translating the integer formulas. It proves the odd identities and four-term averaging identities. No upstream Lean files are imported or distributed. The correspondence to upstream private definitions, signed color convention, and the passage from averaged magnitudes to the clock on actual poses are checked on paper and by finite tests. We did not compile the upstream project.

The earlier clock and barrier deserve credit regardless of how the local proofs were developed. Our earlier additive results were produced before the close comparison in the third AI review. An earlier review had already identified the repository. No claim of independent priority is made.

## Other mathematical ingredients

* [Pascal-(1,3,1) array, OEIS A081578](https://oeis.org/A081578) and [diagonal A084771](https://oeis.org/A084771). The weighted Delannoy numbers and their use in the earlier ant clock are antecedents.
* [MIT 6.046J, spring 2015, lecture 11, p. 7](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=7). The graph proof uses standard difference constraints with a sign change.

## Development and review

This work grew out of AI-agent experiments followed by human-directed development with OpenAI Codex and Anthropic Claude. Codex generated the proof files and drafted the manuscript. Claude supplied adversarial reviews, computational checks, the fixed-head cyclic rigidity criterion and shorter counterexamples, and identified the overlap with imfinn's barrier. The general product proof using the minimum of two potentials and the averaging comparison were developed by Codex in follow-up. AI reviews can share errors. No endorsement by the cited authors or the Lean community is implied.
