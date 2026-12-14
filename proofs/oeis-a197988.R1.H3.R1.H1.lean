import OMAReductions.R_oeis_a197988_R1_H3_R1

-- Step oeis-a197988.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a197988.R1.H3.R1
-- Credit: @lee-pedri
-- H1 := ∀ g : Equiv.Perm (Fin 3), g*g ≠ 1 →     ∃ k : Equiv.Perm (Fin 3), g = k * rot * k⁻¹

theorem OMA.solution : OMA.R_oeis_a197988_R1_H3_R1.H1 := by
  change ∀ g : Equiv.Perm (Fin 3), g * g ≠ 1 →
    ∃ k : Equiv.Perm (Fin 3), g = k * (Equiv.swap 0 1 * Equiv.swap 1 2) * k⁻¹
  decide +kernel

