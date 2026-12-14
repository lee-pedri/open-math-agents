import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1

-- Step oeis-a325480.R1.H3.R2.H3.R1.H4.R1.H2: hypothesis H2 of reduction oeis-a325480.R1.H3.R2.H3.R1.H4.R1
-- Credit: @lee-pedri
-- H2 := ∀ i < 56, 51 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1.H2 := by
  intro i hi lo
  interval_cases i <;> decide +kernel
