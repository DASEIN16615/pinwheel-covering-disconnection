/-
  Audit.lean (V2)
  Zero-axiom and signature audit script for PinwheelCovering.lean.
  Run via `lake env lean -DwarningAsError=true Audit.lean`.
  Every theorem must depend ONLY on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  — or NO axioms at all — with zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`).
-/

import PinwheelCovering

open PinwheelCovering

#check @lemma_A_large_freq_disconnected
#check @lemma_B_pigeonhole_free_count
#check @lemma_B_slot_bound
#check @lemma_track0_forward_dominance
#check @lemma_track1_backward_dominance
#check @theorem_peeling_step_all_k_m2
#check @theorem_3_k3_m2_disconnection
#check @theorem_4_periodic_is_disconnected
#check @theorem_5_nc1_lemma_B_necessary
#check @theorem_fixed_L_barrier_n8_m3_k3
#check @non_vacuity_witness_thm3

#print axioms lemma_A_large_freq_disconnected
#print axioms lemma_B_pigeonhole_free_count
#print axioms lemma_B_slot_bound
#print axioms lemma_track0_forward_dominance
#print axioms lemma_track1_backward_dominance
#print axioms theorem_peeling_step_all_k_m2
#print axioms theorem_3_k3_m2_disconnection
#print axioms theorem_4_periodic_is_disconnected
#print axioms theorem_5_nc1_lemma_B_necessary
#print axioms theorem_fixed_L_barrier_n8_m3_k3
#print axioms non_vacuity_witness_thm3
