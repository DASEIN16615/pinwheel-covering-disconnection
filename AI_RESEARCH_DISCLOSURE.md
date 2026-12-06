# AI Research & Verification Disclosure

This artifact was developed through a human-coordinated, multi-agent research and formal verification workflow:

1. **Human Coordinator**: Chengyuan Liu (Capital Normal University, Beijing, China; `1251001017@cnu.edu.cn`) — defined verification gates, enforced Option B formalization boundary disclosure (separating end-to-end `ValidSchedule` proofs from abstract counting/peeling cores), ran local clean-room Lean 4 / CP-SAT / LaTeX builds, and manages repository release.
2. **AI-Assisted Research & Verification**: AI agents conducted baseline alignment (`arXiv:2607.28574v4` Section 6), OR-Tools CP-SAT exhaustive checks (`verify.py`, `mvd_obstruction_hunter.py`), Lean `v4.14.0` core formalization (`formalization/PinwheelCovering.lean`, 11 audited declarations), and manuscript drafting (`paper/source.tex`).
3. **Adversarial Verification**: All artifacts are verified in clean-room rebuilds (`lake build`, `Audit.lean`, `local_cert_audit.py --check`, `verify.py`, `pdflatex`) without external Mathlib dependencies.
