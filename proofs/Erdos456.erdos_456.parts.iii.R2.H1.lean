import OMAReductions.R_Erdos456_erdos_456_parts_iii_R2

-- Step Erdos456.erdos_456.parts.iii.R2.H1: hypothesis H1 of reduction Erdos456.erdos_456.parts.iii.R2
-- Credit: @AssamTx
-- H1 := ∀ q : ℕ, q.Prime → 3 ≤ q → m (q - 1) = q

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R2.H1 := by
  intro q hq h
  unfold Erdos456.m
  refine IsLeast.csInf_eq ⟨⟨hq.pos, by rw [Nat.totient_prime hq]⟩, ?_⟩
  rintro k ⟨hk, hd⟩
  have := Nat.le_of_dvd (Nat.totient_pos.mpr hk) hd
  have hl := Nat.totient_le k
  have ht := Nat.totient_lt k (by omega)
  omega
