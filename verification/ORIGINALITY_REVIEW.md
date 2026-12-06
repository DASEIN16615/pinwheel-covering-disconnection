# Originality & Scope Review (V2)

- **Baseline Reference**: Sotiris Kanellopoulos, *Finite Pinwheel Covering*, [`arXiv:2607.28574v4`](https://arxiv.org/abs/2607.28574) (Section 6 Open Question on $k \ge 3$ disconnection, Oct 2026).
- **Review Status**: Pending independent human peer review.

## Key Advances (V2 Dichotomy)
1. **All-$k \ge 2, m \le 2$ Disconnection via Adjacent Double-Block Peeling**: Eliminates the $k=3$ case explosion via two track-dominance inequalities and a 2-step adjacent-block peeling lemma (`Theorem 1-V2`).
2. **Sharp Fixed-$L$ Barrier at $k=3, m=3, n=8$ (`Theorem 4`)**: Demonstrates that any schedule reassignment keeping $L = \{i : f_i \ge n\}$ fixed fails on an explicit realizable instance at $n = 8$ ($0/216$ disconnected completions valid), whereas Fixed-$L$ suffices for all $n \le 7$; thus proving global coupling between $L$ and $M$ is necessary for $m \ge 3$.
3. **Exhaustive Empirical & Negative-Control Suite**: Confirms zero counterexamples to the full conjecture across $10{,}310$ instances at $k=3, n \le 7$ and $316$ instances at $k=4, n \le 5$, plus negative controls `NC1`–`NC3`.

## Explicit Limitations
- The general disconnection conjecture for $k \ge 3, m \ge 3$ remains open.
- Lemma 2, Lemmas 3a–3b, and Theorem 1-V2 are formalized at the abstract counting/peeling core level in Lean 4 (Option B boundary; full `ValidSchedule` glue checked by Python/OR-Tools).
