#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "ortools>=9.8",
# ]
# ///
"""
MVD Prototype: Abstract Fixed-Grid Obstruction Hunter
------------------------------------------------------------------
Tests whether Lemma 2 (Free-Slot Left-Shift: s_{r+1,t} <= s_{r,t} + n) ALONE
guarantees disconnection on the fixed residual grid left by large tasks L:
  - Test A: k=4, m=2 (n = 4..8)
  - Test B: k=3, m=3 (n = 4..8)
  - Schedule Realizability Check: verifies whether any discovered abstract
    obstruction can be realized by actual large tasks L (f_i >= n) in a valid
    3-Visits Covering schedule, establishing a sharp Fixed-L Barrier Theorem.
"""

from itertools import permutations
from ortools.sat.python import cp_model
import time


def hunt_abstract_obstruction(k: int, m: int, n: int, time_limit: float = 15.0):
    model = cp_model.CpModel()
    s = [[model.NewIntVar(r * n, (r + 1) * n - 1, f"s_{r}_{t}") for t in range(m)] for r in range(k)]
    for r in range(k):
        for t in range(m - 1):
            model.Add(s[r][t] < s[r][t + 1])
    # Lemma 2: Free-Slot Left-Shift Monotonicity
    for r in range(k - 1):
        for t in range(m):
            model.Add(s[r + 1][t] <= s[r][t] + n)

    f = [model.NewIntVar(1, n - 1, f"f_{i}") for i in range(m)]
    for i in range(m - 1):
        model.Add(f[i] <= f[i + 1])

    flat = [s[r][t] for r in range(k) for t in range(m)]
    km = k * m
    idx = [[model.NewIntVar(0, km - 1, f"idx_{i}_{j}") for j in range(k)] for i in range(m)]
    model.AddAllDifferent([idx[i][j] for i in range(m) for j in range(k)])
    pos = [[model.NewIntVar(0, k * n - 1, f"pos_{i}_{j}") for j in range(k)] for i in range(m)]
    for i in range(m):
        for j in range(k):
            model.AddElement(idx[i][j], flat, pos[i][j])
        for j in range(k - 1):
            model.Add(idx[i][j] < idx[i][j + 1])
            model.Add(pos[i][j + 1] - pos[i][j] >= f[i])

    # Forbid all (m!)^k disconnected assignments
    perms = list(permutations(range(m)))

    def enum_disc(r, acc):
        if r == k:
            yield acc
            return
        for p in perms:
            yield from enum_disc(r + 1, acc + (p,))

    for assignment in enum_disc(0, ()):
        viols = []
        for i in range(m):
            for r in range(k - 1):
                v = model.NewBoolVar("v")
                model.Add(s[r + 1][assignment[r + 1][i]] - s[r][assignment[r][i]] < f[i]).OnlyEnforceIf(v)
                viols.append(v)
        model.AddBoolOr(viols)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    t0 = time.time()
    st = solver.Solve(model)
    dt = time.time() - t0
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        s_val = [[solver.Value(s[r][t]) for t in range(m)] for r in range(k)]
        f_val = tuple(solver.Value(f[i]) for i in range(m))
        p_val = [[solver.Value(pos[i][j]) for j in range(k)] for i in range(m)]
        return ("FOUND", dt, s_val, f_val, p_val)
    elif st == cp_model.INFEASIBLE:
        return ("INFEASIBLE", dt, None, None, None)
    return (solver.StatusName(st), dt, None, None, None)


def brute_force_verify_obstruction(S, F_M, n):
    """Independent zero-solver verification of all (3!)^3 = 216 disconnected assignments."""
    m = len(F_M)
    k = len(S)
    # Verify Lemma 2
    for r in range(k - 1):
        for t in range(m):
            assert S[r + 1][t] <= S[r][t] + n
    # Count valid disconnected assignments
    perms = list(permutations(range(m)))
    valid_disc = 0
    for p0 in perms:
        for p1 in perms:
            for p2 in perms:
                ok = True
                for i in range(m):
                    if S[1][p1[i]] - S[0][p0[i]] < F_M[i] or S[2][p2[i]] - S[1][p1[i]] < F_M[i]:
                        ok = False
                        break
                if ok:
                    valid_disc += 1
    return valid_disc


def main():
    print("=== MVD TEST A: k=4, m=2 under Lemma 2 ===")
    for n in [4, 5, 6, 7, 8]:
        status, dt, s_val, f_val, p_val = hunt_abstract_obstruction(4, 2, n)
        print(f"  k=4, m=2, n={n}: {status} ({dt:.2f}s)")

    print("\n=== MVD TEST B: k=3, m=3 under Lemma 2 ===")
    for n in [4, 5, 6, 7, 8]:
        status, dt, s_val, f_val, p_val = hunt_abstract_obstruction(3, 3, n)
        print(f"  k=3, m=3, n={n}: {status} ({dt:.2f}s)")
        if status == "FOUND":
            valid_disc = brute_force_verify_obstruction(s_val, f_val, n)
            print(f"    Grid S = {s_val}")
            print(f"    Small freqs F_M = {f_val}")
            print(f"    Non-disconnected schedule = {p_val}")
            print(f"    Brute-force check over all 216 disconnected assignments: {valid_disc} valid!")
            assert valid_disc == 0
            # Verify realizability by real large tasks L (f_i >= n)
            L0 = [t for t in range(0, n) if t not in s_val[0]]
            L1 = [t for t in range(n, 2 * n) if t not in s_val[1]]
            L2 = [t for t in range(2 * n, 3 * n) if t not in s_val[2]]
            L_freqs = [min(L1[i] - L0[i], L2[i] - L1[i]) for i in range(n - 3)]
            assert all(f >= n for f in L_freqs)
            print(f"    Realized by {n-3} large tasks L with freqs {L_freqs} (all >= {n})!")
            break


if __name__ == "__main__":
    main()
