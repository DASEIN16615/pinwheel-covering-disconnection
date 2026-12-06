# All-$k$ Disconnection via Double-Block Peeling and a Sharp Fixed-$L$ Barrier for Finite Pinwheel Covering

Pure **Lean 4 (`v4.14.0`)** formalization (zero Mathlib) and **OR-Tools CP-SAT** / brute-force verification artifact targeting Section 6 of Sotiris Kanellopoulos, *Finite Pinwheel Covering* ([`arXiv:2607.28574v4`](https://arxiv.org/abs/2607.28574)).

> **Status**: Preprint & verified artifact (**Pending independent human peer review**). Clean-room `lake build` (`-DwarningAsError=true`), `Audit.lean` (**11/11** standard-axiom theorems), `verify.py`, `local_cert_audit.py --check`, `pdflatex` (4 pages, 0 Overfull hbox), and `SHA256SUMS` all pass locally.

## Main Results & Honest Scope

1. **All-$k \ge 2, m \le 2$ Disconnection (Theorem 1)**: Adjacent Double-Block Peeling proves the Disconnection Property for every $k \ge 2$ and every $n \ge 1$ whenever $m = |\{i : f_i < n\}| \le 2$.
2. **Sharp Fixed-$L$ Barrier (Theorem 4)**: Fixed-$L$ reassignment succeeds for $k=3, m=3, n \le 7$, but fails abruptly at $n = 8$ ($0/216$ disconnected assignments valid). Resolving general $k \ge 3, m \ge 3$ requires moving large tasks $L$ and remains **open**.
3. **Option B Formalization Boundary**: Lean 4 proves Lemma 1 and Theorem 2 end-to-end over `ValidSchedule`, Theorems 3–4 completely over explicit free-block formulations, and Lemma 2 / Lemmas 3a–3b / Theorem 1-V2 over their abstract counting and arbitrary-$k$ peeling cores (with the finite-set glue checked via `experiments/verify.py` and `experiments/local_cert_audit.py`).

## Repository Structure

- `formalization/` — Lean `v4.14.0` sources (`PinwheelCovering.lean`, `Audit.lean`, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`).
- `experiments/` — Self-contained PEP 723 Python scripts (`verify.py`, `local_cert_audit.py`, `mvd_obstruction_hunter.py`).
- `verification/` — Formal scope audit (`FORMAL_VERIFICATION.md`), originality review (`ORIGINALITY_REVIEW.md`), deterministic audit JSON (`cert_audit.json`), and kernel log (`lean_audit.log`).
- `paper/` — LaTeX manuscript (`source.tex`) and compiled PDF (`manuscript.pdf`).
- `.github/workflows/verify.yml` — Clean-room Ubuntu CI verifying `SHA256SUMS`, forbidden-token scan, Lean build, exact 11-theorem standard-axiom check, and Python/OR-Tools replay.

## Quick Reproduction

```bash
# 1. Verify file checksums
sha256sum -c SHA256SUMS

# 2. Lean 4 kernel build & axiom audit (v4.14.0, zero Mathlib)
cd formalization
lake build
lake env lean -DwarningAsError=true Audit.lean

# 3. Independent Python & OR-Tools CP-SAT checks (PEP 723 self-contained via uv)
cd ../experiments
uv run local_cert_audit.py --check
uv run verify.py
```

## AI Research & Accountability Disclosure

See `AI_RESEARCH_DISCLOSURE.md` and `CITATION.cff`. No AI system is listed as an author; Chengyuan Liu coordinated scope, adversarial verification, and release checks.
