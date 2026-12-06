# Formal Verification & Semantic Alignment Report (V2)

- **Toolchain**: `leanprover/lean4:v4.14.0` (pure Lean 4 Core; **zero** Mathlib or external dependencies; `-DwarningAsError=true`).
- **Verification Status**: **VERIFIED** — Clean-room `lake build` and `lake env lean -DwarningAsError=true Audit.lean` exited `0` with zero warnings; all **11/11** audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (or no axioms), with zero `sorry`, `admit`, `axiom`, or `native_decide`.

## 1. Option B Formalization Scope (Honest Boundary Disclosure)

| Theorem / Lemma | Lean 4 Declaration (`formalization/PinwheelCovering.lean`) | Scope & Boundary |
| :--- | :--- | :--- |
| **Lemma 1** ($\forall k \ge 2, n \ge 1$ large-freq disconnection) | `lemma_A_large_freq_disconnected` | **End-to-end** over `ValidSchedule`. |
| **Theorem 2** ($\max_i f_i \le n$ periodic disconnection) | `periodicSchedule`, `theorem_4_periodic_is_disconnected` | **End-to-end** over `ValidSchedule`. |
| **Theorem 3 (NC1)** ($n=5, m=2, k=3$ necessity of Lemma 2) | `theorem_5_nc1_lemma_B_necessary` | **Complete** over explicit $n=5$ free-block formulation. |
| **Theorem 4** ($n=8, m=3, k=3$ Fixed-$L$ Barrier) | `theorem_fixed_L_barrier_n8_m3_k3` | **Complete** over explicit $n=8$ free-block formulation. |
| **Lemma 2** (Free-slot left-shift $s_{r+1,t} \le s_{r,t}+n$) | `lemma_B_pigeonhole_free_count`, `lemma_B_slot_bound` | **Abstract counting core** (glue layer verified via CP-SAT UNSAT in `local_cert_audit.py`). |
| **Lemmas 3a–3b** (Track dominance $\forall k \ge 2$) | `lemma_track0_forward_dominance`, `lemma_track1_backward_dominance` | **Abstract arithmetic core** over sorted tracks. |
| **Theorem 1-V2** (All-$k \ge 2, m \le 2$ peeling) | `theorem_peeling_step_all_k_m2` (+ legacy `theorem_3_k3_m2_disconnection`, `non_vacuity_witness_thm3`) | **Arbitrary-$k$ peeling core** (full `ValidSchedule` extraction/re-insertion verified across 5,188 random schedules in `local_cert_audit.py` and 7,470 tests in `verify.py`). |

## 2. Out-of-Kernel Components & Negative Controls
- Extracting sorted residual slots from `ValidSchedule` and reinserting peeled blocks back into `ValidSchedule` remains out of the Lean kernel and is tested programmatically (`verify.py`, `local_cert_audit.py`).
- General disconnection for $k \ge 3$ and $m \ge 3$ (when large tasks $L$ are allowed to move) remains **open**; Theorem 4 proves Fixed-$L$ local reassignment fails abruptly at $n = 8, m = 3, k = 3$ ($0/216$ disconnected free-slot assignments valid).
