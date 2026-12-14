import OMAReductions.R_mse_3286093_R2_H2_R1_H1_R1

-- Step mse-3286093.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction mse-3286093.R2.H2.R1.H1.R1
-- Credit: @lee-pedri

open OMA.S_mse_3286093

private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, p => 1 % p
  | e + 1, p =>
    let r := powMod ((a * a) % p) ((e + 1) / 2) p
    if (e + 1) % 2 = 0 then r else (a * r) % p

private lemma powMod_eq (a e p : ℕ) : powMod a e p = a ^ e % p := by
  induction e using Nat.strong_induction_on generalizing a with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e =>
      simp only [powMod]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih _ hlt ((a * a) % p), ← Nat.pow_mod, ← sq, ← pow_mul]
      split_ifs with he
      · congr 2
        omega
      · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
        congr 2
        omega

private def sep (m n b : ℕ) : Bool :=
  ([3, 5, 7, 11, 13] : List ℕ).any fun p =>
    (powMod 2 b p + b * b) % p != (powMod m n p + powMod n m p) % p

private def checkAll : Bool :=
  ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ).all fun k =>
    let m := 2 * k
    let s := 2 ^ k
    (List.range (4 * k)).all fun dj =>
      let n := 2 * (k + dj)
      (List.range (m * n / s + 1)).all fun q =>
        let b := s * q
        decide (b ≤ n) || sep m n b

private lemma checkAll_true : checkAll = true := by
  decide +kernel

private lemma sep_sound {m n b : ℕ} (h : sep m n b = true) : L 2 b ≠ L m n := by
  intro heq
  rw [sep, List.any_eq_true] at h
  obtain ⟨p, _, hp⟩ := h
  simp only [bne_iff_ne, ne_eq, powMod_eq] at hp
  apply hp
  have h1 : (2 ^ b % p + b * b) % p = L 2 b % p := by
    rw [L, sq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (m ^ n % p + n ^ m % p) % p = L m n % p := by
    rw [L, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2, heq]

theorem OMA.solution : OMA.R_mse_3286093_R2_H2_R1_H1_R1.H1 := by
  intro m n b hm hm24 hmn h5 hnb hb h2m h2n _ hbig
  obtain ⟨k, rfl⟩ := h2m
  obtain ⟨j, rfl⟩ := h2n
  have hk_mem : k ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hpow : 2 ^ k ∣ b := by
    rw [mul_comm, pow_mul] at hbig
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hbig
  obtain ⟨q, rfl⟩ := hpow
  have hdj : j - k < 4 * k := by omega
  have hj : k + (j - k) = j := by omega
  have hq : q < 2 * k * (2 * j) / 2 ^ k + 1 := by
    have hs : 0 < 2 ^ k := by positivity
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr (by simpa [mul_comm] using hb))
  have hchk := checkAll_true
  rw [checkAll, List.all_eq_true] at hchk
  have h1 := hchk k hk_mem
  rw [List.all_eq_true] at h1
  have h2 := h1 (j - k) (List.mem_range.mpr hdj)
  rw [hj, List.all_eq_true] at h2
  have h3 := h2 q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
  rcases h3 with hle | hsep
  · omega
  · exact sep_sound hsep
