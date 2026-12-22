import OMAReductions.R_oeis_a308394_R1_H2_R1_H1_R1

-- Reduction oeis-a308394.R1.H2.R1.H1.R1.H2.R1
-- Credit: @lee-pedri
-- Source: https://oeis.org/A308394
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed979c3eea5f2b4be639d68a6102511d31a03df4/reductions/oeis-a308394.R1.H2.R1.H1.R1.lean
-- The parent handles exponent eight by lifting to p^4. Here a lift to p^6
-- controls two more exponents and constrains all remaining solutions.

namespace OMA.R_oeis_a308394_R1_H2_R1_H1_R1_H2_R1

private theorem rising {x y : ℕ} (h : x ≤ y) : x^3 + y ≤ y^3 + x := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hy : 1 ≤ y := by omega
  have hsq : 1 ≤ y^2 := one_le_pow₀ hy
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le h
  subst y
  nlinarith only [Nat.mul_le_mul_left z hsq, Nat.zero_le (z*((x+z)*x+x^2))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem gaps :
    ∀ k < 512, 0 < k → ∀ d < 2,
      let p := 8*k+1
      let M := p^(14+2*d)
      let t := Nat.nthRoot.go 1 M 40 (p^6)
      t^3 + p < M + t ∧ M + (t+1) < (t+1)^3 + p := by
  decide +kernel

private theorem residue {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (ha : Even a) (h : p^a + q = q^3 + p) :
    p % 8 = 1 := by
  have po : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have qo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have sq (x : ℕ) (hx : x % 2 = 1) : x^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hc : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases hc with e | e | e | e <;> rw [e]
  obtain ⟨b, hb⟩ := ha
  have hp8 : p^a % 8 = 1 := by
    rw [hb, ← two_mul, pow_mul, Nat.pow_mod, sq p po, one_pow]
    decide
  have hq8 : q^3 % 8 = q % 8 := by
    rw [pow_succ, Nat.mul_mod, sq q qo, one_mul, Nat.mod_mod]
  have eq := congrArg (· % 8) h
  simp only [Nat.add_mod (p^a) q 8, Nat.add_mod (q^3) p 8, hp8, hq8] at eq
  omega

private theorem sign_root {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 0 < a) (h : p^a + q = q^3 + p) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (q : ZMod p) = (e : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have eq := congrArg (fun m : ℕ => (m : ZMod p)) h
  push_cast at eq
  rw [ZMod.natCast_self, zero_pow ha.ne', zero_add, add_zero] at eq
  have nz : (q : ZMod p) ≠ 0 := fun hz =>
    hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp hz))
  have prod : (q : ZMod p) * ((q - 1) * (q + 1)) = 0 := by linear_combination -eq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz) with h₁ | h₂
  · exact ⟨1, Or.inl rfl, by simpa using sub_eq_zero.mp h₁⟩
  · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination h₂⟩

private theorem size {p q a : ℕ} (hp : 4096 ≤ p) (hpq : p < q)
    (ha : a ≤ 16) (h : p^a + q = q^3 + p) : 200*q < p^6 := by
  have hq : 2 ≤ q := by omega
  have hq2 : 2 ≤ q^2 := by nlinarith
  have step : q^3 < 2*p^16 := by
    nlinarith only [h, show 0 < p by omega, Nat.mul_le_mul_left q hq2,
      Nat.pow_le_pow_right (by omega : 0 < p) ha]
  by_contra! low
  have h1 : 16000000 ≤ p^2 := by nlinarith
  nlinarith only [Nat.pow_le_pow_left low 3, step, Nat.mul_le_mul_right (p^16) h1]

private theorem estimate {P e : ℤ} (hP : 4096 ≤ P) (he : e = 1 ∨ e = -1) :
    let T := 128*e-64*P-48*e*P^2-64*P^3-105*e*P^4-192*P^5;
    -256*P^5 ≤ T ∧ T < 0 := by
  have p0 : 0 < P := by omega
  have b (i : ℕ) : 4096 * P^i ≤ P^(i+1) := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have b1 := b 1
  have b2 := b 2
  have b3 := b 3
  have b4 := b 4
  norm_num at b1 b2 b3 b4
  dsimp
  rcases he with rfl | rfl <;> constructor <;>
    linarith only [hP, b1, b2, b3, b4]

-- The degree-five Taylor polynomial of a root of Y^3 - Y + P,
-- scaled by 128. The following identity certifies its precision.
private theorem approx (P e : ℤ) (he : e = 1 ∨ e = -1) :
    let T := 128*e-64*P-48*e*P^2-64*P^3-105*e*P^4-192*P^5
    P^6 ∣ T^3-128^2*T+128^3*P := by
  refine ⟨12300288*e + 6715392*P + 6235776*e*P^2 + 5122880*P^3 -
    2448*e*P^4 - 17360064*P^5 - 14207481*e*P^6 - 13428288*P^7 -
    11612160*e*P^8 - 7077888*P^9, ?_⟩
  rcases he with rfl | rfl <;> ring

-- The complementary factor is 2^15 modulo p, hence invertible modulo p^6.
private theorem lift_root {p q a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : 6 ≤ a) (h : p^a + q = q^3 + p) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hr : (q : ZMod p) = (e : ZMod p)) :
    let P : ℤ := p
    let T := 128*e-64*P-48*e*P^2-64*P^3-105*e*P^4-192*P^5
    P^6 ∣ 128*(q : ℤ) - T := by
  intro P T
  let X := 128*(q : ℤ)
  let D := X^2 + X*T + T^2 - 128^2
  have hx : P^6 ∣ X^3-128^2*X+128^3*P := by
    have eq : P^a + (q : ℤ) = (q : ℤ)^3 + P := by dsimp [P]; exact_mod_cast h
    rw [show X^3-128^2*X+128^3*P = 128^3*P^a by
      dsimp [X]; linear_combination -128^3*eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow P ha) _
  have hd : ¬ P ∣ D := by
    intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hd
    have dx : (X : ZMod p) = 128*(e : ZMod p) := by simp [X, hr]
    have dt : (T : ZMod p) = 128*(e : ZMod p) := by simp [T, P]
    have val : (D : ZMod p) = (2 : ZMod p)^15 := by
      dsimp [D]
      push_cast
      rw [dx, dt]
      rcases he with rfl | rfl <;> norm_num
    rw [val] at hz
    let : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      exact hp2.not_ge (Nat.le_of_dvd (by decide) hdiv)
    exact pow_ne_zero 15 h2 hz
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 6 hd
  change P^6 ∣ (X-T)*D
  rw [show (X-T)*D = (X^3-128^2*X+128^3*P) - (T^3-128^2*T+128^3*P) by
    dsimp [D]; ring]
  exact dvd_sub hx (approx P e he)

private theorem large_base {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hbig : 4096 ≤ p) (lo : 6 ≤ a) (hi : a ≤ 16)
    (h : p^a + q = q^3 + p) : False := by
  obtain ⟨e, he, hr⟩ := sign_root hp hq hpq (by omega) h
  let P : ℤ := p
  let T := 128*e-64*P-48*e*P^2-64*P^3-105*e*P^4-192*P^5
  have hd : P^6 ∣ 128*(q : ℤ) - T := lift_root hp (by omega) lo h he hr
  have hP : 4096 ≤ P := by dsimp [P]; exact_mod_cast hbig
  have ht : -256*P^5 ≤ T ∧ T < 0 := estimate hP he
  have small : 200*(q : ℤ) < P^6 := by dsimp [P]; exact_mod_cast size hbig hpq hi h
  have gap : 4096*P^5 ≤ P^6 := by
    rw [show P^6 = P*P^5 by ring]
    exact mul_le_mul_of_nonneg_right hP (by positivity)
  have lower := Int.le_of_dvd (show 0 < 128*(q : ℤ) - T by omega) hd
  linarith

/-- The two new even exponents, uniformly for all odd prime bases. -/
theorem no_fourteen_or_sixteen {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (ha : a = 14 ∨ a = 16)
    (h : p^a + q = q^3 + p) : False := by
  by_cases hbig : 4096 ≤ p
  · exact large_base hp hq hpq hbig (by omega) (by omega) h
  have ev : Even a := by rcases ha with rfl | rfl <;> decide
  have h8 := residue hp hq hp2 hpq ev h
  obtain ⟨d, hd, rfl⟩ : ∃ d < 2, a = 14 + 2*d := by
    rcases ha with h₁ | h₂
    · exact ⟨0, by decide, h₁⟩
    · exact ⟨1, by decide, h₂⟩
  have hg := gaps (p/8) (by omega) (by omega) d hd
  rw [show 8*(p/8)+1 = p by omega] at hg
  let t := Nat.nthRoot.go 1 (p^(14+2*d)) 40 (p^6)
  rcases le_or_gt q t with hl | hr
  · have hm := rising hl
    change t^3 + p < p^(14+2*d) + t ∧ _ at hg
    omega
  · have hm := rising (show t+1 ≤ q from hr)
    change _ ∧ p^(14+2*d) + (t+1) < (t+1)^3 + p at hg
    omega

/-- Positive root modulo p, with the lift fixed modulo p^6. -/
def H1 : Prop :=
  ∀ p q a : ℕ, p.Prime → q.Prime → 2 < p → p < q → 20 ≤ a →
    Even a → a.Coprime 3 → p % 8 = 1 →
    let P : ℤ := p
    P^6 ∣ 128*(q : ℤ) - (128 - 64*P - 48*P^2 - 64*P^3 - 105*P^4 - 192*P^5) →
    p^a + q = q^3 + p → False

/-- Negative root modulo p, with the other lift modulo p^6. -/
def H2 : Prop :=
  ∀ p q a : ℕ, p.Prime → q.Prime → 2 < p → p < q → 20 ≤ a →
    Even a → a.Coprime 3 → p % 8 = 1 →
    let P : ℤ := p
    P^6 ∣ 128*(q : ℤ) - (-128 - 64*P + 48*P^2 - 64*P^3 + 105*P^4 - 192*P^5) →
    p^a + q = q^3 + p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R1_H2_R1_H1_R1.H2 := by
  intro plus minus p q a hp hq h2 hpq ha ev hc h
  by_cases small : a < 20
  · have ne : a ≠ 18 := by rintro rfl; exact (by decide : ¬ Nat.Coprime 18 3) hc
    exact no_fourteen_or_sixteen hp hq h2 hpq (by obtain ⟨k, hk⟩ := ev; omega) h
  have h8 := residue hp hq h2 hpq ev h
  obtain ⟨e, he, hr⟩ := sign_root hp hq hpq (by omega) h
  have hd := lift_root hp h2 (by omega) h he hr
  rcases he with rfl | rfl
  · refine plus p q a hp hq h2 hpq (by omega) ev hc h8 ?_ h
    simpa using hd
  · refine minus p q a hp hq h2 hpq (by omega) ev hc h8 ?_ h
    simpa [sub_neg_eq_add, neg_mul, mul_neg] using hd

end OMA.R_oeis_a308394_R1_H2_R1_H1_R1_H2_R1
