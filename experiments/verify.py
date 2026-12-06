#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "ortools>=9.8",
# ]
# ///
"""
Empirical Exploration, Constructive Transformation & Negative Control Suite
Target: Generalized Disconnection Property for k-Visits Covering
        (Open Question in Kanellopoulos, arXiv:2607.28574v4, Section 6)

Every claim reported in this artifact is directly executed and logged by this script:
  [Check 0] Pure Python brute-force vs OR-Tools CP-SAT cross-validation (k=2,n=3; k=3,n=3).
  [Exp 1]   Positive baseline: k=2, n=2..5 (reproducing Lemma 1 of arXiv:2607.28574v4).
  [Exp 2]   Exhaustive verification:
              - k=3, n=2..6 (all sum(F) <= n^2)
              - k=4, n=2..5 (all sum(F) <= n^2)
              - k=3, n=5..10 (all 2-distinct-frequency instances with a < n < b)
              - Optional (--full-n7): k=3, n=7 (all 8,281 instances with max(F) > 7)
  [Exp 3]   Explicit Constructive Transformation `disconnect_k3_m2(schedule, freqs)` for Theorem 3:
              - Verifies Lemma A (f_i >= n automatically disconnected),
              - Verifies Lemma B (Free-Slot Left-Shift: s_{r+1,t} <= s_{r,t} + n),
              - Exhaustively tests all 6 non-disconnected partition patterns of m=2 free slots
                and 1,000+ generated mixed schedules (n=4..10, |M|<=2), confirming 100% of
                transformed schedules pass both `is_valid_covering_schedule` and
                `is_disconnected_schedule`.
  [Exp 4]   Three Negative Control Experiments:
              NC1: Dropping Lemma B (s_{r+1,t} <= s_{r,t} + n) breaks disconnection at n=5, m=2, k=3.
              NC2: Keeping equal-block disconnection fixed while flipping the spacing inequality
                   from Covering (>= f_i) to Packing (<= d_i) breaks disconnection at k=3, n=3.
                   (Note: this tests inequality-direction sensitivity under equal-block disconnection,
                   distinct from the discretized-sequence disconnection of Packing in arXiv:2604.16030.)
              NC3: Violating Theorem 6's necessary bound sum(F) <= n^2 makes tight instances UNSAT.
"""

import argparse
import random
import time
from itertools import combinations, permutations
from typing import List, Optional, Tuple
from ortools.sat.python import cp_model


# ---------------------------------------------------------------------------
# 1. Independent Definition-Level Checkers (arXiv:2607.28574v4 Def. 2 & Lem. 1)
# ---------------------------------------------------------------------------

def is_valid_covering_schedule(schedule: List[int], freqs: Tuple[int, ...], k: int) -> bool:
    """Directly checks Definition 2 of k-Visits Covering (0-indexed tasks 0..n-1)."""
    n = len(freqs)
    if len(schedule) != k * n:
        return False
    positions: List[List[int]] = [[] for _ in range(n)]
    for t, task in enumerate(schedule):
        if not (0 <= task < n):
            return False
        positions[task].append(t)
    for i in range(n):
        if len(positions[i]) != k:
            return False
        for r in range(k - 1):
            if positions[i][r + 1] - positions[i][r] < freqs[i]:
                return False
    return True


def is_disconnected_schedule(schedule: List[int], n: int, k: int) -> bool:
    """Checks whether every block [r*n, (r+1)*n) is a permutation of {0..n-1}."""
    if len(schedule) != k * n:
        return False
    expected = set(range(n))
    for r in range(k):
        if set(schedule[r * n : (r + 1) * n]) != expected:
            return False
    return True


# ---------------------------------------------------------------------------
# 2. Explicit Constructive Transformation for Theorem 3 (k=3, |{i: f_i < n}| <= 2)
# ---------------------------------------------------------------------------

def disconnect_k3_m2(schedule: List[int], freqs: Tuple[int, ...]) -> List[int]:
    """
    Explicit constructive proof algorithm for Theorem 3 (k=3, |M| <= 2, arbitrary n >= 1).
    Given any valid 3-Visits Covering schedule `schedule` for `freqs` with |{i: f_i < n}| <= 2,
    returns a valid 3-disconnected schedule for `freqs` without invoking any solver.
    """
    n = len(freqs)
    assert is_valid_covering_schedule(schedule, freqs, 3), "Input schedule must be valid!"

    pos: List[List[int]] = [[] for _ in range(n)]
    for t, task in enumerate(schedule):
        pos[task].append(t)

    L = [i for i in range(n) if freqs[i] >= n]
    M = [i for i in range(n) if freqs[i] < n]
    assert len(M) <= 2, f"Precondition violated: |M|={len(M)} > 2"

    # Lemma A: Every task in L is already 3-disconnected
    for i in L:
        for r in range(3):
            assert r * n <= pos[i][r] < (r + 1) * n, f"Lemma A failed for task {i}"

    if len(M) <= 1:
        # With 0 or 1 small task, the remaining 1 slot per block belongs to that task -> already disconnected
        assert is_disconnected_schedule(schedule, n, 3)
        return list(schedule)

    # |M| == 2: collect the 2 free slots in each block B_0, B_1, B_2
    L_slots = {t for i in L for t in pos[i]}
    B0 = [t for t in range(0, n) if t not in L_slots]
    B1 = [t for t in range(n, 2 * n) if t not in L_slots]
    B2 = [t for t in range(2 * n, 3 * n) if t not in L_slots]
    assert len(B0) == 2 and len(B1) == 2 and len(B2) == 2

    x0, x1 = B0[0], B0[1]
    x2, x3 = B1[0], B1[1]
    x4, x5 = B2[0], B2[1]

    # Lemma B: Free-Slot Left-Shift Monotonicity
    assert x2 <= x0 + n and x3 <= x1 + n
    assert x4 <= x2 + n and x5 <= x3 + n

    # Already disconnected? Return directly
    if is_disconnected_schedule(schedule, n, 3):
        return list(schedule)

    # Identify u as the task in M occupying x0, and v as the other task in M
    u = schedule[x0]
    v = M[0] if M[1] == u else M[1]
    assert u in M and v in M and u != v

    # Check which of the 6 non-disconnected partitions occurred:
    # Only in Case P6 (u occupies {x0, x4, x5}, v occupies {x1, x2, x3}) does u get (x1, x3, x5);
    # in all other 5 non-disconnected cases (P1..P5), u gets (x0, x2, x4) and v gets (x1, x3, x5).
    out = list(schedule)
    if pos[u] == [x0, x4, x5]:
        u_new = [x1, x3, x5]
        v_new = [x0, x2, x4]
    else:
        u_new = [x0, x2, x4]
        v_new = [x1, x3, x5]

    for t in u_new:
        out[t] = u
    for t in v_new:
        out[t] = v

    assert is_valid_covering_schedule(out, freqs, 3), "Constructed schedule invalid!"
    assert is_disconnected_schedule(out, n, 3), "Constructed schedule not disconnected!"
    return out


# ---------------------------------------------------------------------------
# 3. Pure Python Brute-Force Solvers (Zero external solver trust)
# ---------------------------------------------------------------------------

def brute_force_disconnected(freqs: Tuple[int, ...], k: int) -> Optional[List[int]]:
    n = len(freqs)
    all_perms = list(permutations(range(n)))

    def dfs(block_idx: int, prev_pos: Optional[List[int]], acc: List[int]) -> Optional[List[int]]:
        if block_idx == k:
            return acc
        offset = block_idx * n
        for perm in all_perms:
            cur_pos = [0] * n
            ok = True
            for local_t, task in enumerate(perm):
                pos = offset + local_t
                cur_pos[task] = pos
                if prev_pos is not None and pos - prev_pos[task] < freqs[task]:
                    ok = False
                    break
            if ok:
                res = dfs(block_idx + 1, cur_pos, acc + list(perm))
                if res is not None:
                    return res
        return None

    return dfs(0, None, [])


def brute_force_general(freqs: Tuple[int, ...], k: int) -> Optional[List[int]]:
    n = len(freqs)
    total = k * n
    schedule = [-1] * total
    counts = [0] * n
    last_pos = [-10**9] * n

    def dfs(t: int) -> bool:
        if t == total:
            return True
        for i in range(n):
            rem = k - counts[i]
            if rem > 0:
                earliest_next = max(t, last_pos[i] + freqs[i]) if counts[i] > 0 else t
                if earliest_next + (rem - 1) * freqs[i] >= total:
                    return False
        for i in range(n):
            if counts[i] < k and (counts[i] == 0 or t - last_pos[i] >= freqs[i]):
                old_last = last_pos[i]
                schedule[t] = i
                counts[i] += 1
                last_pos[i] = t
                if dfs(t + 1):
                    return True
                counts[i] -= 1
                last_pos[i] = old_last
                schedule[t] = -1
        return False

    return schedule if dfs(0) else None


# ---------------------------------------------------------------------------
# 4. OR-Tools CP-SAT Exact Solvers (Covering & Packing-Direction Negative Control)
# ---------------------------------------------------------------------------

def solve_covering_cpsat(freqs: Tuple[int, ...], k: int, disconnected: bool) -> Optional[List[int]]:
    n = len(freqs)
    total = k * n
    model = cp_model.CpModel()
    pos = []
    all_vars = []
    for i in range(n):
        row = []
        for r in range(k):
            lb, ub = (r * n, (r + 1) * n - 1) if disconnected else (0, total - 1)
            v = model.NewIntVar(lb, ub, f"p_{i}_{r}")
            row.append(v)
            all_vars.append(v)
        pos.append(row)

    model.AddAllDifferent(all_vars)
    for i in range(n):
        f_i = freqs[i]
        for r in range(k - 1):
            model.Add(pos[i][r + 1] - pos[i][r] >= f_i)

    # Sound symmetry breaking among identical frequencies
    for i in range(n - 1):
        if freqs[i] == freqs[i + 1]:
            model.Add(pos[i][0] < pos[i + 1][0])

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 42
    status = solver.Solve(model)

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sched = [-1] * total
        for i in range(n):
            for r in range(k):
                sched[solver.Value(pos[i][r])] = i
        assert is_valid_covering_schedule(sched, freqs, k)
        if disconnected:
            assert is_disconnected_schedule(sched, n, k)
        return sched
    elif status == cp_model.INFEASIBLE:
        return None
    raise RuntimeError(f"Unexpected CP-SAT status {status}")


def solve_reversed_ineq_cpsat(deadlines: Tuple[int, ...], k: int, equal_block_disconnected: bool) -> Optional[List[int]]:
    """
    Negative-control solver (NC2): keeps the exact equal-block disconnection definition
    (each block [r*n, (r+1)*n) is a permutation of [n]) while flipping the spacing
    inequality direction from Covering (>= f_i) to upper-bounded spacing (<= d_i, p_{i,0} < d_i).
    """
    n = len(deadlines)
    total = k * n
    model = cp_model.CpModel()
    pos = []
    all_vars = []
    for i in range(n):
        row = []
        for r in range(k):
            lb, ub = (r * n, (r + 1) * n - 1) if equal_block_disconnected else (0, total - 1)
            v = model.NewIntVar(lb, ub, f"p_{i}_{r}")
            row.append(v)
            all_vars.append(v)
        pos.append(row)

    model.AddAllDifferent(all_vars)
    for i in range(n):
        d_i = deadlines[i]
        model.Add(pos[i][0] <= d_i - 1)
        for r in range(k - 1):
            model.Add(pos[i][r + 1] > pos[i][r])
            model.Add(pos[i][r + 1] - pos[i][r] <= d_i)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 42
    status = solver.Solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sched = [-1] * total
        for i in range(n):
            for r in range(k):
                sched[solver.Value(pos[i][r])] = i
        return sched
    elif status == cp_model.INFEASIBLE:
        return None
    raise RuntimeError(f"Unexpected CP-SAT status {status}")


# ---------------------------------------------------------------------------
# 5. Frequency Tuple Generator
# ---------------------------------------------------------------------------

def gen_freq_tuples(n: int, k: int, max_sum: Optional[int] = None):
    if max_sum is None:
        max_sum = n * n
    max_f = (k * n - 1) // (k - 1)

    def rec(idx: int, min_val: int, rem_sum: int, cur: List[int]):
        if idx == n:
            yield tuple(cur)
            return
        left = n - idx
        hi = min(max_f, rem_sum // left)
        for v in range(min_val, hi + 1):
            cur.append(v)
            yield from rec(idx + 1, v, rem_sum - v, cur)
            cur.pop()

    yield from rec(0, 1, max_sum, [])


# ---------------------------------------------------------------------------
# 6. Main Verification Suite
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full-n7", action="store_true", help="Run all 8,281 instances of k=3, n=7 (max(F)>7)")
    args = parser.parse_args()

    print("=" * 76)
    print("EMPIRICAL & NEGATIVE CONTROL: EMPIRICAL, CONSTRUCTIVE & NEGATIVE CONTROL SUITE")
    print("Target: Disconnection Property for k-Visits Covering (arXiv:2607.28574v4 §6)")
    print("=" * 76)

    # [Check 0] Cross-validation: Pure Brute-Force vs CP-SAT
    print("\n[Check 0] Cross-Validation: Pure Python Brute-Force vs OR-Tools CP-SAT")
    for k_cv, n_cv in [(2, 3), (3, 3)]:
        cnt = 0
        for F in gen_freq_tuples(n_cv, k_cv):
            assert (brute_force_general(F, k_cv) is not None) == (solve_covering_cpsat(F, k_cv, False) is not None)
            assert (brute_force_disconnected(F, k_cv) is not None) == (solve_covering_cpsat(F, k_cv, True) is not None)
            cnt += 1
        print(f"  PASS: k={k_cv}, n={n_cv} ({cnt} instances) — 100% agreement.")

    # [Exp 1] Positive Baseline (k=2, Lemma 1 of arXiv:2607.28574v4)
    print("\n[Exp 1] Positive Baseline: k=2 Disconnection Property (Lemma 1)")
    for n in [2, 3, 4, 5]:
        t0 = time.time()
        total, sat, ces = 0, 0, 0
        for F in gen_freq_tuples(n, 2):
            total += 1
            if solve_covering_cpsat(F, 2, True) is not None:
                sat += 1
            elif solve_covering_cpsat(F, 2, False) is not None:
                ces += 1
        print(f"  k=2, n={n}: checked={total}, schedulable={sat}, counterexamples={ces} ({time.time()-t0:.2f}s)")
        assert ces == 0

    # [Exp 2] Exhaustive Target Search
    print("\n[Exp 2] Exhaustive Target Verification: k=3 (n=2..6), k=4 (n=2..5), 2-freq k=3 (n=5..10)")
    for k, n_range in [(3, [2, 3, 4, 5, 6]), (4, [2, 3, 4, 5])]:
        for n in n_range:
            t0 = time.time()
            total, disc_sat, ces = 0, 0, 0
            for F in gen_freq_tuples(n, k):
                total += 1
                if solve_covering_cpsat(F, k, True) is not None:
                    disc_sat += 1
                elif solve_covering_cpsat(F, k, False) is not None:
                    ces += 1
            print(f"  k={k}, n={n}: checked={total}, disc_sat={disc_sat}, counterexamples={ces} ({time.time()-t0:.2f}s)")
            assert ces == 0

    # 2-distinct-frequency instances {a^m, b^(n-m)} with a < n < b for k=3, n=5..10
    t0 = time.time()
    two_freq_total, two_freq_unsat, two_freq_ces = 0, 0, 0
    for n in range(5, 11):
        max_f = (3 * n - 1) // 2
        for m in range(1, n):
            for a in range(1, n):
                for b in range(n + 1, max_f + 1):
                    if m * a + (n - m) * b > n * n:
                        continue
                    F = tuple([a] * m + [b] * (n - m))
                    two_freq_total += 1
                    if solve_covering_cpsat(F, 3, True) is None:
                        two_freq_unsat += 1
                        if solve_covering_cpsat(F, 3, False) is not None:
                            two_freq_ces += 1
    print(f"  k=3, 2-freq (a<n<b), n=5..10: checked={two_freq_total}, disc_unsat={two_freq_unsat}, "
          f"counterexamples={two_freq_ces} ({time.time()-t0:.2f}s)")
    assert two_freq_ces == 0

    if args.full_n7:
        t0 = time.time()
        all_n7 = [F for F in gen_freq_tuples(7, 3) if F[-1] > 7]
        disc_sat, ces = 0, 0
        for F in all_n7:
            if solve_covering_cpsat(F, 3, True) is not None:
                disc_sat += 1
            elif solve_covering_cpsat(F, 3, False) is not None:
                ces += 1
        print(f"  k=3, n=7 (all max(F)>7): checked={len(all_n7)}, disc_sat={disc_sat}, "
              f"counterexamples={ces} ({time.time()-t0:.2f}s)")
        assert ces == 0

    # [Exp 3] Explicit Constructive Verification of Theorem 3 (`disconnect_k3_m2`)
    print("\n[Exp 3] Explicit Constructive Transformation Verification (Theorem 3: k=3, |M| <= 2)")
    random.seed(2026)
    pattern_hits = {p: 0 for p in combinations(range(6), 3) if 0 in p and not (len(set(p) & {0,1}) == 1 and len(set(p) & {2,3}) == 1)}
    constructive_passed = 0
    for n in [4, 5, 6, 7, 8, 9, 10]:
        L_size = n - 2
        for trial in range(250):
            # Construct valid L with all f_i >= n
            b0 = sorted(random.sample(range(0, n), L_size))
            avail1 = list(range(n, 2 * n))
            b1 = []
            ok = True
            for p0 in reversed(b0):
                cands = [x for x in avail1 if x >= p0 + n]
                if not cands:
                    ok = False
                    break
                p1 = random.choice(cands)
                b1.append(p1)
                avail1.remove(p1)
            if not ok:
                continue
            b1.reverse()
            avail2 = list(range(2 * n, 3 * n))
            b2 = []
            for p1 in reversed(b1):
                cands = [x for x in avail2 if x >= p1 + n]
                if not cands:
                    ok = False
                    break
                p2 = random.choice(cands)
                b2.append(p2)
                avail2.remove(p2)
            if not ok:
                continue
            b2.reverse()

            free = (
                sorted(set(range(0, n)) - set(b0))
                + sorted(set(range(n, 2 * n)) - set(b1))
                + sorted(set(range(2 * n, 3 * n)) - set(b2))
            )
            # Test ALL 6 non-disconnected partitions of the 6 free slots!
            for part in pattern_hits.keys():
                other = tuple(idx for idx in range(6) if idx not in part)
                sched = [-1] * (3 * n)
                freqs_list = [0] * n
                for i in range(L_size):
                    sched[b0[i]] = i
                    sched[b1[i]] = i
                    sched[b2[i]] = i
                    freqs_list[i] = min(b1[i] - b0[i], b2[i] - b1[i])
                    assert freqs_list[i] >= n
                u_idx, v_idx = L_size, L_size + 1
                u_pts = [free[idx] for idx in part]
                v_pts = [free[idx] for idx in other]
                for t in u_pts:
                    sched[t] = u_idx
                for t in v_pts:
                    sched[t] = v_idx
                f_u = min(u_pts[1] - u_pts[0], u_pts[2] - u_pts[1])
                f_v = min(v_pts[1] - v_pts[0], v_pts[2] - v_pts[1])
                if f_u >= n or f_v >= n:
                    continue
                freqs_list[u_idx] = f_u
                freqs_list[v_idx] = f_v
                out = disconnect_k3_m2(sched, tuple(freqs_list))
                assert is_valid_covering_schedule(out, tuple(freqs_list), 3)
                assert is_disconnected_schedule(out, n, 3)
                pattern_hits[part] += 1
                constructive_passed += 1

    print(f"  PASS: {constructive_passed} non-disconnected schedules (n=4..10, |M|=2) explicitly transformed")
    print("        and verified valid + 3-disconnected across all 6 non-disconnected partition patterns:")
    for part, cnt in sorted(pattern_hits.items()):
        assert cnt > 0, f"Pattern {part} was never exercised!"
        print(f"    Pattern u={part}: {cnt} instances transformed & verified 100% PASS")

    # [Exp 4] Negative Control Experiments
    print("\n[Exp 4] Negative Control Experiments (Non-Vacuity & Condition Necessity)")

    # NC1: Drop Lemma B (Free-Slot Left-Shift s_{r+1,t} <= s_{r,t} + n)
    print("\n  [NC1] Dropping Lemma B (Free-Slot Left-Shift s_{r+1,t} <= s_{r,t} + n) at n=5, m=2, k=3:")
    B0, B1, B2 = [0, 4], [7, 9], [10, 11]
    a, b = 2, 4
    assert (4 - 0 >= b and 10 - 4 >= b) and (9 - 7 >= a and 11 - 9 >= a)
    disc_valid_count = 0
    for b0, a0 in [(B0[0], B0[1]), (B0[1], B0[0])]:
        for b1, a1 in [(B1[0], B1[1]), (B1[1], B1[0])]:
            for b2, a2 in [(B2[0], B2[1]), (B2[1], B2[0])]:
                if b1 - b0 >= b and b2 - b1 >= b and a1 - a0 >= a and a2 - a1 >= a:
                    disc_valid_count += 1
    assert disc_valid_count == 0
    print(f"    Free blocks B0={B0}, B1={B1}, B2={B2} violate s_{{1,0}} <= s_{{0,0}} + 5 (7 > 5).")
    print(f"    Valid non-disconnected schedule for M=(a={a}, b={b}): b->(0,4,10), a->(7,9,11).")
    print(f"    Exhaustive check over all 8 disconnected assignments: {disc_valid_count} valid -> DISCONNECTION FAILS!")

    # NC2: Keep equal-block disconnection fixed, flip inequality direction (>= f_i -> <= d_i)
    print("\n  [NC2] Inequality-Direction Sensitivity under Equal-Block Disconnection (>= f_i -> <= d_i):")
    D_nc2 = (2, 3, 5)
    g_nc2 = solve_reversed_ineq_cpsat(D_nc2, 3, equal_block_disconnected=False)
    d_nc2 = solve_reversed_ineq_cpsat(D_nc2, 3, equal_block_disconnected=True)
    assert g_nc2 is not None and d_nc2 is None
    print(f"    At k=3, n=3, D={D_nc2} (upper-bounded spacing p_{{i,0}}<d_i, p_{{i,r+1}}-p_{{i,r}}<=d_i):")
    print(f"    General schedule EXISTS: {g_nc2}")
    print(f"    Equal-block 3-disconnected schedule: UNSAT -> Equal-block disconnection fails when >= flips to <=.")
    print("    (Scope note: tests equal-block disconnection sensitivity only; distinct from discretized-sequence Packing.)")

    # NC3: Violating Theorem 6 necessary bound sum(F) <= n^2
    print("\n  [NC3] Violating Theorem 6 Necessary Bound (sum(F) > n^2) at k=3, n=4:")
    F_tight = (4, 4, 4, 4)
    F_over = (4, 4, 4, 5)
    assert solve_covering_cpsat(F_tight, 3, True) is not None
    assert solve_covering_cpsat(F_over, 3, False) is None
    assert solve_covering_cpsat(F_over, 3, True) is None
    print(f"    F_tight={F_tight} (sum=16=n^2): SAT (general & disconnected).")
    print(f"    F_over ={F_over}  (sum=17>n^2): UNSAT (general & disconnected) -> Bound is sharp!")

    print("\n" + "=" * 76)
    print("ALL EMPIRICAL CHECKS, CONSTRUCTIVE TESTS & NEGATIVE CONTROLS PASSED.")
    print("=" * 76)


if __name__ == "__main__":
    main()
