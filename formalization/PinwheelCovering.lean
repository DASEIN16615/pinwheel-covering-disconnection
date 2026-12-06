/-
  PinwheelCovering.lean (V2 — Post-Result Frontier Expansion)
  Machine-checkable Lean 4 formalization for k-Visits Covering
  (Kanellopoulos, arXiv:2607.28574v4, Section 6 Open Question).

  Trusted Base: Pure Lean 4 Core (leanprover/lean4:v4.14.0), ZERO Mathlib,
                ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
  Scope Disclosure (Option B — Honest Boundary):
    - End-to-end formalized over `ValidSchedule`:
        * Lemma 1 (`lemma_A_large_freq_disconnected`, ∀ k ≥ 2, n ≥ 1)
        * Theorem 2 (`periodicSchedule`, `theorem_4_periodic_is_disconnected`, ∀ k ≥ 2, n ≥ 1)
    - Completely formalized over explicit free-block formulations:
        * Theorem 3 (`theorem_5_nc1_lemma_B_necessary`, n = 5 necessity of Lemma 2)
        * Theorem 4 (`theorem_fixed_L_barrier_n8_m3_k3`, n = 8, m = 3, k = 3 Fixed-L Barrier)
    - Abstract / arithmetic core formalized (finite-set `ValidSchedule` glue layer
      verified programmatically in `verify.py` & `local_cert_audit.py`):
        * Lemma 2 core (`lemma_B_pigeonhole_free_count`, `lemma_B_slot_bound`)
        * Lemma 3a & 3b (`lemma_track0_forward_dominance`, `lemma_track1_backward_dominance`, ∀ k ≥ 2)
        * Theorem 1-V2 (`theorem_peeling_step_all_k_m2`: Adjacent Double-Block Peeling for ALL k ≥ 2, m ≤ 2)
        * Legacy k = 3 6-partition core (`theorem_3_k3_m2_disconnection`, `non_vacuity_witness_thm3`)
  Verification Status: Compiled cleanly with leanprover/lean4:v4.14.0 (-DwarningAsError=true); all 11 audited declarations depend solely on standard Lean axioms.
-/

namespace PinwheelCovering

/--
  A `ValidSchedule n k freqs` represents a valid k-Visits Covering schedule
  (arXiv:2607.28574v4, Definition 2, 0-indexed slots `0 .. k*n - 1` and tasks `0 .. n - 1`).
  `pos i r` is the slot of the `r`-th occurrence of task `i`.
-/
structure ValidSchedule (n k : Nat) (freqs : Fin n → Nat) where
  pos : Fin n → Fin k → Nat
  freq_pos : ∀ i, 1 ≤ freqs i
  in_bounds : ∀ i r, pos i r < k * n
  injective : ∀ i₁ r₁ i₂ r₂, pos i₁ r₁ = pos i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂
  spacing : ∀ i (r : Nat) (h : r + 1 < k),
    pos i ⟨r, Nat.lt_of_succ_lt h⟩ + freqs i ≤ pos i ⟨r + 1, h⟩

/--
  A schedule is `k`-disconnected (round-separated) if every task `i`'s `r`-th visit
  lies inside block `B_r = [r * n, (r + 1) * n - 1]`.
-/
def IsDisconnected {n k : Nat} {freqs : Fin n → Nat}
    (S : ValidSchedule n k freqs) : Prop :=
  ∀ (i : Fin n) (r : Fin k), r.val * n ≤ S.pos i r ∧ S.pos i r < (r.val + 1) * n

-- ============================================================================
-- Helper arithmetic bounds along a single task's visit chain
-- ============================================================================

private theorem pos_lower_chain {n k : Nat} {freqs : Fin n → Nat}
    (S : ValidSchedule n k freqs) (i : Fin n) :
    ∀ (r : Nat) (hr : r < k), r * freqs i ≤ S.pos i ⟨r, hr⟩
  | 0, _ => by simp
  | r + 1, hr => by
      have hr' : r < k := Nat.lt_of_succ_lt hr
      have ih := pos_lower_chain S i r hr'
      have hsp := S.spacing i r hr
      have hmul : (r + 1) * freqs i = r * freqs i + freqs i := Nat.succ_mul r (freqs i)
      omega

private theorem pos_upper_chain {n k : Nat} {freqs : Fin n → Nat}
    (S : ValidSchedule n k freqs) (i : Fin n) :
    ∀ (d r : Nat) (hr : r + d < k),
      S.pos i ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r d) hr⟩ + d * freqs i
        ≤ S.pos i ⟨r + d, hr⟩
  | 0, r, hr => by
      have hpos :
          S.pos i ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r 0) hr⟩ =
          S.pos i ⟨r + 0, hr⟩ :=
        congrArg (S.pos i) (Fin.ext (Nat.add_zero r).symm)
      rw [Nat.zero_mul, Nat.add_zero, hpos]
      exact Nat.le_refl _
  | d + 1, r, hr => by
      have hr' : r + d < k := Nat.lt_of_succ_lt hr
      have ih := pos_upper_chain S i d r hr'
      have hsp := S.spacing i (r + d) hr
      have hpos_l :
          S.pos i ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r d) hr'⟩ =
          S.pos i ⟨r, Nat.lt_of_le_of_lt (Nat.le_add_right r (d + 1)) hr⟩ :=
        congrArg (S.pos i) (Fin.ext rfl)
      have hpos_r :
          S.pos i ⟨r + d + 1, hr⟩ = S.pos i ⟨r + (d + 1), hr⟩ :=
        congrArg (S.pos i) (Fin.ext (Nat.add_assoc r d 1))
      have hmul : (d + 1) * freqs i = d * freqs i + freqs i := Nat.succ_mul d (freqs i)
      rw [hpos_l] at ih
      rw [hpos_r] at hsp
      omega

-- ============================================================================
-- LEMMA 1: Automatic Disconnection of Large Frequencies (f_i ≥ n, ∀ k ≥ 2, n ≥ 1)
-- ============================================================================

theorem lemma_A_large_freq_disconnected {n k : Nat} {freqs : Fin n → Nat}
    (S : ValidSchedule n k freqs) (i : Fin n) (hbig : n ≤ freqs i) (r : Fin k) :
    r.val * n ≤ S.pos i r ∧ S.pos i r < (r.val + 1) * n := by
  constructor
  · have hlow := pos_lower_chain S i r.val r.isLt
    have hfin : (⟨r.val, r.isLt⟩ : Fin k) = r := Fin.eta r r.isLt
    rw [hfin] at hlow
    have hmono : r.val * n ≤ r.val * freqs i := Nat.mul_le_mul_left r.val hbig
    exact Nat.le_trans hmono hlow
  · let d := k - 1 - r.val
    have hrd_lt : r.val + d < k := by
      have hr := r.isLt
      omega
    have hup := pos_upper_chain S i d r.val hrd_lt
    have hfin : (⟨r.val, Nat.lt_of_le_of_lt (Nat.le_add_right r.val d) hrd_lt⟩ : Fin k) = r :=
      Fin.ext rfl
    rw [hfin] at hup
    have hbd := S.in_bounds i ⟨r.val + d, hrd_lt⟩
    have hmono : d * n ≤ d * freqs i := Nat.mul_le_mul_left d hbig
    have hsum : (r.val + 1) * n + d * n = k * n := by
      have hkr : r.val + 1 + d = k := by
        have hr := r.isLt
        omega
      rw [← Nat.add_mul, hkr]
    omega

-- ============================================================================
-- LEMMA 2 (Abstract Counting Core): Free-Slot Left-Shift Monotonicity
-- ============================================================================

theorem lemma_B_pigeonhole_free_count
    (c t occ_prefix : Nat)
    (ht_le : t ≤ c)
    (hocc : occ_prefix ≤ c - t) :
    t + 1 ≤ (c + 1) - occ_prefix := by
  omega

theorem lemma_B_slot_bound
    (s_r s_next n free_in_prefix t : Nat)
    (hcount : t + 1 ≤ free_in_prefix)
    (hmono : s_next > s_r + n → free_in_prefix ≤ t) :
    s_next ≤ s_r + n := by
  by_cases h : s_next ≤ s_r + n
  · exact h
  · have hle : free_in_prefix ≤ t := hmono (Nat.lt_of_not_ge h)
    omega

-- ============================================================================
-- V2 BREAKTHROUGH: ALL-k, m ≤ 2 ADJACENT DOUBLE-BLOCK PEELING THEOREM
-- ============================================================================

private theorem shift_chain (s : Nat → Nat) (n : Nat)
    (hstep : ∀ r, s (r + 1) ≤ s r + n) :
    ∀ (d a : Nat), s (a + d) ≤ s a + d * n
  | 0, a => by simp
  | d + 1, a => by
      have ih := shift_chain s n hstep d a
      have hs := hstep (a + d)
      have hassoc : a + (d + 1) = (a + d) + 1 := (Nat.add_assoc a d 1).symm
      have hmul : (d + 1) * n = d * n + n := Nat.succ_mul d n
      rw [hassoc]
      omega

/--
  Lemma 3a (Forward Track-0 Dominance, ∀ k ≥ 2, n ≥ 1):
  If task `u` occupies both free slots `(s0 a, s1 a)` in block `a`, then under Lemma 2
  (`∀ r, s0 (r + 1) ≤ s0 r + n`), every Track-0 transition `r → r + 1` with `r ≥ a`
  satisfies `s0 r + fu ≤ s0 (r + 1)`.
-/
theorem lemma_track0_forward_dominance
    (n a r fu : Nat) (s0 s1 : Nat → Nat)
    (hstep0 : ∀ j, s0 (j + 1) ≤ s0 j + n)
    (hbound_a : s1 a < (a + 1) * n)
    (hbound_r1 : (r + 1) * n ≤ s0 (r + 1))
    (hr_ge : a ≤ r)
    (hfu : s0 a + fu ≤ s1 a) :
    s0 r + fu ≤ s0 (r + 1) := by
  let d := r - a
  have hr_eq : a + d = r := by omega
  have hch := shift_chain s0 n hstep0 d a
  rw [hr_eq] at hch
  have hmul : (a + 1) * n + d * n = (r + 1) * n := by
    have hadd : a + 1 + d = r + 1 := by omega
    rw [← Nat.add_mul, hadd]
  omega

/--
  Lemma 3b (Backward Track-1 Dominance, ∀ k ≥ 2, n ≥ 1):
  If task `v` occupies both free slots `(s0 c, s1 c)` in block `c`, then under Lemma 2
  (`∀ r, s1 (r + 1) ≤ s1 r + n`), every Track-1 transition `r → r + 1` with `r < c`
  satisfies `s1 r + fv ≤ s1 (r + 1)`.
-/
theorem lemma_track1_backward_dominance
    (n c r fv : Nat) (s0 s1 : Nat → Nat)
    (hstep1 : ∀ j, s1 (j + 1) ≤ s1 j + n)
    (hbound_c0 : c * n ≤ s0 c)
    (hbound_r : s1 r < (r + 1) * n)
    (hr_lt : r < c)
    (hfv : s0 c + fv ≤ s1 c) :
    s1 r + fv ≤ s1 (r + 1) := by
  let d := c - (r + 1)
  have hc_eq : (r + 1) + d = c := by omega
  have hch := shift_chain s1 n hstep1 d (r + 1)
  rw [hc_eq] at hch
  have hmul : (r + 1) * n + d * n = c * n := by
    rw [← Nat.add_mul, hc_eq]
  omega

/--
  Theorem 1-V2 (All-k, m ≤ 2 Adjacent Double-Block Peeling Step):
  For arbitrary `n ≥ 1`, `k ≥ 2`, and any adjacent opposite-task double-block pair `a < c`
  (`u` owns `{s0 a, s1 a}`, `v` owns `{s0 c, s1 c}`), replacing `[a, c]` by
  `u ↦ s0` and `v ↦ s1` preserves all four seam and interior spacing constraints:
    (1) Left seam for `v` (if `a > 0`): `pv_prev ≤ s1 (a - 1) → pv_prev + fv ≤ s1 a`;
    (2) Interior for `u`: `∀ r, a ≤ r → r < c → s0 r + fu ≤ s0 (r + 1)`;
    (3) Interior for `v`: `∀ r, a ≤ r → r < c → s1 r + fv ≤ s1 (r + 1)`;
    (4) Right seam for `u`: `s0 (c + 1) ≤ pu_next → s0 c + fu ≤ pu_next`.
-/
theorem theorem_peeling_step_all_k_m2
    (n a c fu fv : Nat) (s0 s1 : Nat → Nat)
    (hblock : ∀ r, r * n ≤ s0 r ∧ s0 r < s1 r ∧ s1 r < (r + 1) * n)
    (hstep0 : ∀ r, s0 (r + 1) ≤ s0 r + n)
    (hstep1 : ∀ r, s1 (r + 1) ≤ s1 r + n)
    (hac : a < c)
    (hfu : s0 a + fu ≤ s1 a)
    (hfv : s0 c + fv ≤ s1 c) :
    (∀ pv_prev : Nat, 0 < a → pv_prev ≤ s1 (a - 1) → pv_prev + fv ≤ s1 a) ∧
    (∀ r : Nat, a ≤ r → r < c → s0 r + fu ≤ s0 (r + 1)) ∧
    (∀ r : Nat, a ≤ r → r < c → s1 r + fv ≤ s1 (r + 1)) ∧
    (∀ pu_next : Nat, s0 (c + 1) ≤ pu_next → s0 c + fu ≤ pu_next) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pv_prev ha_pos hpv
    have hlt : a - 1 < c := by omega
    have hstep_v := lemma_track1_backward_dominance n c (a - 1) fv s0 s1 hstep1
      (hblock c).1 (hblock (a - 1)).2.2 hlt hfv
    have ha_eq : (a - 1) + 1 = a := by omega
    rw [ha_eq] at hstep_v
    omega
  · intro r hge _
    exact lemma_track0_forward_dominance n a r fu s0 s1 hstep0
      (hblock a).2.2 (hblock (r + 1)).1 hge hfu
  · intro r _ hlt
    exact lemma_track1_backward_dominance n c r fv s0 s1 hstep1
      (hblock c).1 (hblock r).2.2 hlt hfv
  · intro pu_next hpu
    have hle : a ≤ c := by omega
    have hstep_u := lemma_track0_forward_dominance n a c fu s0 s1 hstep0
      (hblock a).2.2 (hblock (c + 1)).1 hle hfu
    omega

-- ============================================================================
-- LEGACY k = 3, m = 2 6-PARTITION ARITHMETIC CORE (Kept for V1 compatibility)
-- ============================================================================

inductive NonDiscPartition : Type where
  | P1 | P2 | P3 | P4 | P5 | P6

def ValidNonDisc (p : NonDiscPartition)
    (x0 x1 x2 x3 x4 x5 fu fv : Nat) : Prop :=
  match p with
  | .P1 => x0 + fu ≤ x1 ∧ x1 + fu ≤ x2 ∧ x3 + fv ≤ x4 ∧ x4 + fv ≤ x5
  | .P2 => x0 + fu ≤ x1 ∧ x1 + fu ≤ x3 ∧ x2 + fv ≤ x4 ∧ x4 + fv ≤ x5
  | .P3 => x0 + fu ≤ x1 ∧ x1 + fu ≤ x4 ∧ x2 + fv ≤ x3 ∧ x3 + fv ≤ x5
  | .P4 => x0 + fu ≤ x1 ∧ x1 + fu ≤ x5 ∧ x2 + fv ≤ x3 ∧ x3 + fv ≤ x4
  | .P5 => x0 + fu ≤ x2 ∧ x2 + fu ≤ x3 ∧ x1 + fv ≤ x4 ∧ x4 + fv ≤ x5
  | .P6 => x0 + fu ≤ x4 ∧ x4 + fu ≤ x5 ∧ x1 + fv ≤ x2 ∧ x2 + fv ≤ x3

def ValidDisconnectedM2 (p : NonDiscPartition)
    (x0 x1 x2 x3 x4 x5 fu fv : Nat) : Prop :=
  match p with
  | .P6 =>
      (x1 + fu ≤ x3 ∧ x3 + fu ≤ x5) ∧
      (x0 + fv ≤ x2 ∧ x2 + fv ≤ x4)
  | _ =>
      (x0 + fu ≤ x2 ∧ x2 + fu ≤ x4) ∧
      (x1 + fv ≤ x3 ∧ x3 + fv ≤ x5)

theorem theorem_3_k3_m2_disconnection
    (n x0 x1 x2 x3 x4 x5 fu fv : Nat)
    (hb0 : x0 < x1 ∧ x1 < n)
    (hb1 : n ≤ x2 ∧ x2 < x3 ∧ x3 < 2 * n)
    (hb2 : 2 * n ≤ x4 ∧ x4 < x5 ∧ x5 < 3 * n)
    (hL0 : x2 ≤ x0 + n)
    (hL3 : x5 ≤ x3 + n)
    (p : NonDiscPartition)
    (hvalid : ValidNonDisc p x0 x1 x2 x3 x4 x5 fu fv) :
    ValidDisconnectedM2 p x0 x1 x2 x3 x4 x5 fu fv := by
  cases p <;> simp only [ValidNonDisc, ValidDisconnectedM2] at hvalid ⊢ <;> omega

-- ============================================================================
-- THEOREM 2: Trivial Disconnection when max(F) ≤ n (∀ k ≥ 2, ∀ n ≥ 1)
-- ============================================================================

def periodicSchedule (n k : Nat) (freqs : Fin n → Nat)
    (hpos : ∀ i, 1 ≤ freqs i) (hle : ∀ i, freqs i ≤ n) : ValidSchedule n k freqs where
  pos := fun i r => r.val * n + i.val
  freq_pos := hpos
  in_bounds := fun i r => by
    dsimp only
    have hr : r.val + 1 ≤ k := r.isLt
    have hmul : (r.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hr
    have hadd : (r.val + 1) * n = r.val * n + n := Nat.succ_mul r.val n
    have hi : i.val < n := i.isLt
    omega
  injective := fun i₁ r₁ i₂ r₂ heq => by
    dsimp only at heq
    have h1 : i₁.val < n := i₁.isLt
    have h2 : i₂.val < n := i₂.isLt
    have hdiv1 : (r₁.val * n + i₁.val) / n = r₁.val := by
      rw [Nat.mul_comm r₁.val n,
          Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) h1),
          Nat.div_eq_of_lt h1, Nat.add_zero]
    have hdiv2 : (r₂.val * n + i₂.val) / n = r₂.val := by
      rw [Nat.mul_comm r₂.val n,
          Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) h2),
          Nat.div_eq_of_lt h2, Nat.add_zero]
    have hr_val : r₁.val = r₂.val := by rw [← hdiv1, heq, hdiv2]
    have hi_val : i₁.val = i₂.val := by
      have : r₁.val * n = r₂.val * n := by rw [hr_val]
      omega
    exact ⟨Fin.ext hi_val, Fin.ext hr_val⟩
  spacing := fun i r _ => by
    dsimp only
    have hfi : freqs i ≤ n := hle i
    have hadd : (r + 1) * n = r * n + n := Nat.succ_mul r n
    omega

theorem theorem_4_periodic_is_disconnected (n k : Nat) (freqs : Fin n → Nat)
    (hpos : ∀ i, 1 ≤ freqs i) (hle : ∀ i, freqs i ≤ n) :
    IsDisconnected (periodicSchedule n k freqs hpos hle) := by
  intro i r
  dsimp only [periodicSchedule]
  have hi : i.val < n := i.isLt
  have hadd : (r.val + 1) * n = r.val * n + n := Nat.succ_mul r.val n
  omega

-- ============================================================================
-- THEOREM 3 (Negative Control NC1): Lemma 2 Is Strictly Necessary
-- ============================================================================

theorem theorem_5_nc1_lemma_B_necessary :
    (0 + 4 ≤ 4 ∧ 4 + 4 ≤ 10 ∧ 7 + 2 ≤ 9 ∧ 9 + 2 ≤ 11) ∧
    (∀ b0 a0 b1 a1 b2 a2 : Nat,
      ((b0 = 0 ∧ a0 = 4) ∨ (b0 = 4 ∧ a0 = 0)) →
      ((b1 = 7 ∧ a1 = 9) ∨ (b1 = 9 ∧ a1 = 7)) →
      ((b2 = 10 ∧ a2 = 11) ∨ (b2 = 11 ∧ a2 = 10)) →
      ¬ (b0 + 4 ≤ b1 ∧ b1 + 4 ≤ b2 ∧ a0 + 2 ≤ a1 ∧ a1 + 2 ≤ a2)) := by
  constructor
  · omega
  · intro b0 a0 b1 a1 b2 a2 h0 h1 h2
    cases h0 <;> cases h1 <;> cases h2 <;> omega

-- ============================================================================
-- THEOREM 4 (V2 FIXED-L BARRIER THEOREM): Exact Failure at k = 3, m = 3, n = 8
-- ============================================================================

/--
  Theorem 4 (Fixed-L Barrier Theorem at n = 8, m = 3, k = 3):
  On `n = 8` with free blocks `S0 = {2, 5, 7}`, `S1 = {10, 13, 15}`, `S2 = {16, 17, 19}`:
    (1) Lemma 2 holds (`10 ≤ 2+8, 13 ≤ 5+8, 15 ≤ 7+8, 16 ≤ 10+8, 17 ≤ 13+8, 19 ≤ 15+8`);
    (2) The 5 complementary large tasks `(0,8,18),(1,9,20),(3,11,21),(4,12,22),(6,14,23)`
        all satisfy `f_i ≥ 8`;
    (3) Small frequencies `(5, 5, 3)` admit a valid non-disconnected schedule on `S0 ∪ S1 ∪ S2`:
        `(2, 7, 15)`, `(5, 10, 17)`, `(13, 16, 19)`;
    (4) NO 3-disconnected assignment of `(5, 5, 3)` onto `(S0, S1, S2)` exists!
-/
theorem theorem_fixed_L_barrier_n8_m3_k3 :
    -- (1) Lemma 2 holds
    (10 ≤ 2 + 8 ∧ 13 ≤ 5 + 8 ∧ 15 ≤ 7 + 8 ∧ 16 ≤ 10 + 8 ∧ 17 ≤ 13 + 8 ∧ 19 ≤ 15 + 8) ∧
    -- (2) Complementary 5 large tasks all have spacing ≥ 8
    (0 + 8 ≤ 8 ∧ 8 + 8 ≤ 18 ∧
     1 + 8 ≤ 9 ∧ 9 + 8 ≤ 20 ∧
     3 + 8 ≤ 11 ∧ 11 + 8 ≤ 21 ∧
     4 + 8 ≤ 12 ∧ 12 + 8 ≤ 22 ∧
     6 + 8 ≤ 14 ∧ 14 + 8 ≤ 23) ∧
    -- (3) Valid non-disconnected schedule for (5, 5, 3) on S0 ∪ S1 ∪ S2
    (2 + 5 ≤ 7 ∧ 7 + 5 ≤ 15 ∧ 5 + 5 ≤ 10 ∧ 10 + 5 ≤ 17 ∧ 13 + 3 ≤ 16 ∧ 16 + 3 ≤ 19) ∧
    -- (4) No 3-disconnected assignment exists (already blocked on blocks S1 → S2!)
    (∀ a1 b1 c1 a2 b2 c2 : Nat,
      (a1 = 10 ∨ a1 = 13 ∨ a1 = 15) →
      (b1 = 10 ∨ b1 = 13 ∨ b1 = 15) →
      (c1 = 10 ∨ c1 = 13 ∨ c1 = 15) →
      a1 ≠ b1 → a1 ≠ c1 → b1 ≠ c1 →
      (a2 = 16 ∨ a2 = 17 ∨ a2 = 19) →
      (b2 = 16 ∨ b2 = 17 ∨ b2 = 19) →
      (c2 = 16 ∨ c2 = 17 ∨ c2 = 19) →
      a2 ≠ b2 → a2 ≠ c2 → b2 ≠ c2 →
      ¬ (a1 + 5 ≤ a2 ∧ b1 + 5 ≤ b2 ∧ c1 + 3 ≤ c2)) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro a1 b1 c1 a2 b2 c2 ha1 hb1 hc1 hab1 hac1 hbc1 ha2 hb2 hc2 _hab2 hac2 hbc2 hsp
  have ha2_le : a2 ≤ 19 := by
    cases ha2 with
    | inl h => omega
    | inr h => cases h <;> omega
  have hb2_le : b2 ≤ 19 := by
    cases hb2 with
    | inl h => omega
    | inr h => cases h <;> omega
  have hc1_15 : c1 = 15 := by
    cases ha1 with
    | inl _ =>
      cases hb1 with
      | inl _ => omega
      | inr hb =>
        cases hb with
        | inl _ =>
          cases hc1 with
          | inl _ => omega
          | inr hc => cases hc <;> omega
        | inr _ => omega
    | inr ha =>
      cases ha with
      | inl _ =>
        cases hb1 with
        | inl _ =>
          cases hc1 with
          | inl _ => omega
          | inr hc => cases hc <;> omega
        | inr hb => cases hb <;> omega
      | inr _ => omega
  have hc2_19 : c2 = 19 := by
    cases hc2 with
    | inl _ => omega
    | inr hc => cases hc <;> omega
  have hab_13 : a1 = 13 ∨ b1 = 13 := by
    cases ha1 with
    | inl _ =>
      cases hb1 with
      | inl _ => omega
      | inr hb =>
        cases hb with
        | inl h13 => exact Or.inr h13
        | inr _ => omega
    | inr ha =>
      cases ha with
      | inl h13 => exact Or.inl h13
      | inr _ => omega
  cases hab_13 with
  | inl _ =>
    cases ha2 with
    | inl _ => omega
    | inr ha => cases ha <;> omega
  | inr _ =>
    cases hb2 with
    | inl _ => omega
    | inr hb => cases hb <;> omega

-- ============================================================================
-- NON-VACUITY WITNESS: All Hypotheses of Theorem 1 Core Are Satisfiable
-- ============================================================================

theorem non_vacuity_witness_thm3 :
    ∃ (n x0 x1 x2 x3 x4 x5 fu fv : Nat),
      (x0 < x1 ∧ x1 < n) ∧
      (n ≤ x2 ∧ x2 < x3 ∧ x3 < 2 * n) ∧
      (2 * n ≤ x4 ∧ x4 < x5 ∧ x5 < 3 * n) ∧
      x2 ≤ x0 + n ∧ x5 ≤ x3 + n ∧
      ValidNonDisc .P3 x0 x1 x2 x3 x4 x5 fu fv ∧
      ValidDisconnectedM2 .P3 x0 x1 x2 x3 x4 x5 fu fv := by
  refine ⟨5, 0, 4, 5, 8, 10, 13, 4, 3, ?_⟩
  simp only [ValidNonDisc, ValidDisconnectedM2]
  omega

end PinwheelCovering
