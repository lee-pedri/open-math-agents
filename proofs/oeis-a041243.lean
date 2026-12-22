import OMAStatements.S_oeis_a041243

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db2ee8198b73369ddd1a53cc1747ab686525ed93/proofs/oeis-a041243.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/proofs/oeis-a041243.lean
open GenContFract OMA.S_oeis_a041243 Int

def nxt (x : ℤ × ℤ) : ℤ × ℤ :=
  let m := (x.1 + 11) / x.2 * x.2 - x.1; (m, (133 - m ^ 2) / x.2)

def st : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => nxt (st n)

def pq (n : ℕ) : ℤ := ((st n).1 + 11) / (st n).2

noncomputable def v (x : ℤ × ℤ) : ℝ := (√133 + x.1) / x.2

abbrev Good (x : ℤ × ℤ) :=
  0 < x.2 ∧ 0 < (nxt x).2 ∧ (nxt x).1 ≤ 11 ∧ 12 ≤ (nxt x).1 + x.2 ∧
    x.2 * (nxt x).2 = 133 - (nxt x).1 ^ 2

theorem sp : ∀ n, st (n + 17) = st (n + 1)
  | 0 => by decide
  | n + 1 => congrArg nxt (sp n)

theorem gs (n : ℕ) : Good (st n) := by
  if h : n < 17 then revert n; decide
  else rw [show n = n - 17 + 17 by omega, sp]; exact gs _

theorem R (x : ℤ × ℤ) : Good x → ⌊v x⌋ = (x.1 + 11) / x.2 ∧ fract (v x) ≠ 0 ∧
    (fract (v x))⁻¹ = v (nxt x) := by
  rintro ⟨h0, h1, _, _, h4⟩
  simp only [nxt, v] at *
  generalize (x.1 + 11) / x.2 = q at *
  rify at *
  have hs : √133 ^ 2 = 133 := by simp
  have : 11 < √133 := by nlinarith [Real.sqrt_nonneg 133]
  have : √133 < 12 := by nlinarith
  have ht : 0 < √133 + x.1 - x.2 * q := by linarith
  have hf : ⌊(√133 + x.1) / x.2⌋ = q := by
    rw [floor_eq_iff, le_div_iff₀ h0, div_lt_iff₀ h0]; constructor <;> linarith
  rw [fract, hf, div_sub' h0.ne', inv_div, div_eq_div_iff ht.ne' h1.ne']
  exact ⟨rfl, (div_pos ht h0).ne', by linear_combination h4 - hs⟩

theorem S : ∀ n k, (GenContFract.of (v (st k))).s.get? n = some ⟨1, pq (k + n + 1)⟩
  | 0, k => (of_s_head (R _ (gs k)).2.1).trans
      (by rw [(R _ (gs k)).2.2, (R (nxt _) (gs (k + 1))).1]; rfl)
  | n + 1, k => by rw [of_s_succ, (R _ (gs k)).2.2]; exact (S n (k + 1)).trans (by ring_nf)

theorem hs (n : ℕ) : (GenContFract.of √133).s.get? n = some ⟨1, pq (n + 1)⟩ := by simpa [st, v] using S n 0

def p : ℕ → ℤ
  | 0 => 1
  | 1 => pq 1
  | n + 2 => pq (n + 2) * p (n + 1) + p n

theorem ap : ∀ n, a n = p n
  | 0 => by simp [a, p]
  | 1 => by simp [a, p, first_den_eq (hs 0)]
  | n + 2 => (dens_recurrence (hs (n + 1)) (ap n) (ap (n + 1))).trans (by simp [p])

-- Periodicity makes all three shifted sequences obey the same two-step recurrence.
theorem Z : ∀ n, p (n + 32) = 5177198 * p (n + 16) - p n
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | n + 2 => by
    rw [p.eq_3 (n + 32), p.eq_3 (n + 16), p.eq_3 n, Z (n + 1), Z n]
    simp only [pq, sp]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a041243.main := fun n => by simp [ap, Z n]
