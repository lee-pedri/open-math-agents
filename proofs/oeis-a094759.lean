import OMAStatements.S_oeis_a094759

-- Source: https://oeis.org/A094759 (Jeppe Stig Nielsen, 2015)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db2ee8198b73369ddd1a53cc1747ab686525ed93/proofs/oeis-a094759.lean
open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a094759.main := by
  apply Set.infinite_of_forall_exists_gt
  intro j
  have c : Nat.Coprime 84 (84*j+1) := by simp
  have f d (h : d ∣ 84) :=
    (isMultiplicative_sigma (k:=1)).map_mul_of_coprime (c.coprime_dvd_left h)
  refine ⟨28*(84*j+1), ⟨by omega, ?_⟩, by omega⟩
  refine lt_of_le_of_lt (Nat.sInf_le (m:=6*(84*j+1)) ⟨by omega, by omega, ?_⟩) (by omega)
  rw [f 6 (by decide), f 28 (by decide)]
  change _ * (12 * _) = _ * (56 * _)
  ring
