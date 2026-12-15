import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R3
import Mathlib

-- Reduction Erdos242.erdos_242.variants.schinzel_generalization.R3.H2.R1 of step Erdos242.erdos_242.variants.schinzel_generalization.R3.H2
-- Credit: @lee-pedri

open Filter Finset

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H2_R1

/-- Erdos-Straus for all sufficiently large primes p = 1 (mod 24). -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → p % 24 = 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ ((4 : ℕ) / p : ℚ) = 1 / x + 1 / y + 1 / z

/-- For every prime p = 1 (mod 24), some positive power p^k admits a 3-unit-fraction sum for 4/p^k. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 = 1 → ∃ k : ℕ, 1 ≤ k ∧
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ ((4 : ℕ) / (p ^ k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z

lemma scale_rep {d m x y z : ℕ} (hm : 1 ≤ m) (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (heq : ((4 : ℕ) / d : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x' y' z' : ℕ, 1 ≤ x' ∧ x' < y' ∧ y' < z' ∧
      ((4 : ℕ) / (d * m : ℕ) : ℚ) = 1 / x' + 1 / y' + 1 / z' := by
  refine ⟨m * x, m * y, m * z, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  push_cast at heq ⊢
  calc
    (4 : ℚ) / ((d : ℚ) * (m : ℚ)) = ((4 : ℚ) / d) / m := by ring
    _ = (1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) / m := by rw [heq]
    _ = 1 / ((m : ℚ) * x) + 1 / ((m : ℚ) * y) + 1 / ((m : ℚ) * z) := by field_simp

lemma rep_even {k : ℕ} (hk : 2 ≤ k) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ ((4 : ℕ) / (2 * k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨k, k + 1, k * (k + 1), by omega, by omega, by nlinarith, ?_⟩
  have h1 : (k : ℚ) ≠ 0 := by positivity
  have h2 : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma rep_mod4_eq3 {k : ℕ} :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      ((4 : ℕ) / (4 * k + 3 : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  let m := (k + 1) * (4 * k + 3)
  have hm3 : 3 ≤ m := by dsimp [m]; nlinarith
  refine ⟨k + 1, m + 1, m * (m + 1), by omega, by dsimp [m]; nlinarith, by nlinarith, ?_⟩
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  have h3 : (((k : ℚ) + 1) * (4 * k + 3) + 1) ≠ 0 := by positivity
  dsimp [m]
  push_cast
  field_simp
  ring

lemma rep_mod3_eq0 {k : ℕ} (hk : 1 ≤ k) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ ((4 : ℕ) / (3 * k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨k, 3 * k + 1, 3 * k * (3 * k + 1), by omega, by omega, by nlinarith, ?_⟩
  have h1 : (k : ℚ) ≠ 0 := by positivity
  have h2 : (3 * (k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma rep_mod8_eq5 {k : ℕ} :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      ((4 : ℕ) / (8 * k + 5 : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨2 * k + 2, (k + 1) * (8 * k + 5), 2 * (k + 1) * (8 * k + 5),
    by omega, by nlinarith, by nlinarith, ?_⟩
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (8 * (k : ℚ) + 5) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma rep_mod24_eq17 {k : ℕ} :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      ((4 : ℕ) / (24 * k + 17 : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨6 * (k + 1), (k + 1) * (24 * k + 17), 6 * (k + 1) * (24 * k + 17),
    by omega, by nlinarith, by nlinarith, ?_⟩
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (24 * (k : ℚ) + 17) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma rep_of_mod24_ne1 {n : ℕ} (hn : 3 ≤ n) (hmod : n % 24 ≠ 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ ((4 : ℕ) / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  by_cases h2 : n % 2 = 0
  · have hEq : n = 2 * (n / 2) := by omega
    rw [hEq]
    exact rep_even (by omega)
  by_cases h4 : n % 4 = 3
  · have hEq : n = 4 * (n / 4) + 3 := by omega
    rw [hEq]
    exact rep_mod4_eq3
  by_cases h3 : n % 3 = 0
  · have hEq : n = 3 * (n / 3) := by omega
    rw [hEq]
    exact rep_mod3_eq0 (by omega)
  by_cases h8 : n % 8 = 5
  · have hEq : n = 8 * (n / 8) + 5 := by omega
    rw [hEq]
    exact rep_mod8_eq5
  · have hEq : n = 24 * (n / 24) + 17 := by omega
    rw [hEq]
    exact rep_mod24_eq17

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3.H2 := by
  classical
  intro h1 h2
  obtain ⟨P, hP⟩ := h1
  let kfun : ℕ → ℕ := fun p =>
    if hp : p.Prime ∧ p % 24 = 1 then Classical.choose (h2 p hp.1 hp.2) else 1
  let S : Finset ℕ := (Finset.range P).filter (fun p => p.Prime ∧ p % 24 = 1)
  let B : ℕ := ∏ p ∈ S, p ^ kfun p
  dsimp [OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3.H2]
  rw [Filter.eventually_atTop]
  refine ⟨max 4 (B + 1), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnB : B < n := lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_right _ _) hn)
  by_cases hmod : n % 24 ≠ 1
  · exact rep_of_mod24_ne1 (by omega) hmod
  push Not at hmod
  by_cases hbad : ∃ p ∈ n.primeFactors, p % 24 ≠ 1
  · obtain ⟨p, hp, hpmod⟩ := hbad
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hprime.two_le
      by_contra hlt
      have hp_eq : p = 2 := by omega
      rw [hp_eq] at hdvd
      omega
    obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := rep_of_mod24_ne1 hp3 hpmod
    obtain ⟨m, rfl⟩ := hdvd
    have hm : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      omega
    exact scale_rep hm hx hxy hyz heq
  push Not at hbad
  by_cases hbig : ∃ p ∈ n.primeFactors, P ≤ p
  · obtain ⟨p, hp, hpP⟩ := hbig
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := hP p hprime hpP (hbad p hp)
    obtain ⟨m, rfl⟩ := hdvd
    have hm : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      omega
    exact scale_rep hm hx hxy hyz heq
  push Not at hbig
  have hsub : n.primeFactors ⊆ S := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hbig p hp, Nat.prime_of_mem_primeFactors hp, hbad p hp⟩
  have hex : ∃ p ∈ n.primeFactors, kfun p ≤ n.factorization p := by
    by_contra hall
    push Not at hall
    have hprod_le : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) ≤ ∏ p ∈ S, p ^ kfun p := by
      calc
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p)
            ≤ ∏ p ∈ n.primeFactors, p ^ kfun p := by
              apply Finset.prod_le_prod'
              intro p hp
              exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (le_of_lt (hall p hp))
        _ ≤ ∏ p ∈ S, p ^ kfun p := by
              apply Finset.prod_le_prod_of_subset_of_one_le' hsub
              intro p hp _
              rw [Finset.mem_filter] at hp
              exact Nat.one_le_pow _ _ hp.2.1.pos
    have hself : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      have hfac := Nat.factorization_prod_pow_eq_self (show n ≠ 0 by omega)
      simpa [Finsupp.prod, Nat.support_factorization] using hfac
    rw [hself] at hprod_le
    exact not_lt_of_ge hprod_le hnB
  obtain ⟨p, hp, hk_le⟩ := hex
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpmod : p % 24 = 1 := hbad p hp
  have hspec := Classical.choose_spec (h2 p hprime hpmod)
  have hkfun_eq : kfun p = Classical.choose (h2 p hprime hpmod) := by
    simp [kfun, hprime, hpmod]
  rw [hkfun_eq] at hk_le
  have hdvd : p ^ Classical.choose (h2 p hprime hpmod) ∣ n := by
    exact (hprime.pow_dvd_iff_le_factorization (show n ≠ 0 by omega)).mpr hk_le
  obtain ⟨_, x, y, z, hx, hxy, hyz, heq⟩ := hspec
  obtain ⟨m, hm_eq⟩ := hdvd
  have hm : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  rw [hm_eq]
  exact scale_rep hm hx hxy hyz heq

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H2_R1
