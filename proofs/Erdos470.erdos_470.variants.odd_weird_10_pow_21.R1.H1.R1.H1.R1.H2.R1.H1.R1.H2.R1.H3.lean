import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Proof of Erdos 470 odd weird H3 subgoal. -/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @lee-pedri

namespace H3Proof

open Finset ArithmeticFunction

/- ### Part 1: Computable interval-merging subset-sum checker -/

def insertIv (lo hi : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(lo, hi)]
  | (a, b) :: rest =>
    if hi + 1 < a then (lo, hi) :: (a, b) :: rest
    else if b + 1 < lo then (a, b) :: insertIv lo hi rest
    else insertIv (min lo a) (max hi b) rest

def addDiv (d : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ivs.foldl (fun acc iv => insertIv (iv.1 + d) (iv.2 + d) acc) ivs

def subsetIvs (ds : List ℕ) : List (ℕ × ℕ) :=
  ds.foldl (fun acc d => addDiv d acc) [(0, 0)]

def isSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isSortedStrict (b :: rest)

def sortInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: rest => if x ≤ a then x :: a :: rest else a :: sortInsert x rest

def sortList : List ℕ → List ℕ
  | [] => []
  | a :: rest => sortInsert a (sortList rest)

def divsFrom (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.foldl (fun acc pe =>
    acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun k => d * pe.1 ^ k))) [1]

def checkB0 (p3 p4 p5 p6 : ℕ) : Bool :=
  let b0 := 75 * p3 * p4 * p5 * p6
  let P0 := 124 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) - b0
  let ds := (sortList (divsFrom [(3, 1), (5, 2), (p3, 1), (p4, 1), (p5, 1), (p6, 1)])).filter (· < b0)
  isSortedStrict ds &&
  ds.all (fun d => d < b0 && b0 % d == 0) &&
  (subsetIvs ds).any (fun iv => iv.1 ≤ 18 && P0 - 18 ≤ iv.2)

def checkU0 (a b c : ℕ) : Bool :=
  let u0 := 75 * a * b * c
  let ds := (sortList (divsFrom [(3, 1), (5, 2), (a, 1), (b, 1), (c, 1)])).filter (· ≤ 170)
  isSortedStrict ds &&
  ds.all (fun d => 0 < d && u0 % d == 0) &&
  (subsetIvs ds).any (fun iv => iv.1 ≤ 100 && 170 ≤ iv.2)

def checkSupportCov (p3 p4 p5 p6 : ℕ) : Bool :=
  checkB0 p3 p4 p5 p6 &&
  checkU0 p4 p5 p6 && checkU0 p3 p5 p6 && checkU0 p3 p4 p6 && checkU0 p3 p4 p5

def supports19 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (17, 19, 23, 29, 31),
    (17, 19, 23, 31, 37),
    (17, 19, 23, 37, 41),
    (17, 19, 23, 41, 43),
    (17, 19, 23, 43, 47),
    (17, 19, 23, 47, 53),
    (17, 19, 23, 53, 59),
    (17, 19, 23, 59, 61),
    (17, 19, 23, 61, 67),
    (17, 19, 29, 31, 37),
    (17, 19, 29, 37, 41),
    (17, 19, 29, 41, 43),
    (17, 19, 29, 43, 47),
    (17, 19, 31, 37, 41),
    (17, 19, 31, 41, 43),
    (17, 19, 31, 43, 47),
    (17, 23, 29, 31, 37),
    (17, 23, 29, 37, 41),
    (19, 23, 29, 31, 37) ]

set_option maxHeartbeats 4000000 in
lemma all_supports_cov :
    supports19.all (fun t => checkSupportCov t.1 t.2.1 t.2.2.1 t.2.2.2.1) = true := by
  decide +kernel

/- ### Part 2: Soundness of interval-merging subset-sum checker -/

def SubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ d ∈ s, d = x

def ValidIv (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ x, iv.1 ≤ x → x ≤ iv.2 → SubsetSum S x

lemma validIv_insertIv (S : Finset ℕ) (lo hi : ℕ) (ivs : List (ℕ × ℕ))
    (hnew : ∀ x, lo ≤ x → x ≤ hi → SubsetSum S x)
    (hivs : ValidIv S ivs) : ValidIv S (insertIv lo hi ivs) := by
  induction ivs generalizing lo hi with
  | nil =>
    intro iv hiv x hx1 hx2
    simp only [insertIv, List.mem_singleton] at hiv
    subst hiv
    exact hnew x hx1 hx2
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [insertIv]
    split_ifs with h1 h2
    · intro iv hiv x hx1 hx2
      rcases List.mem_cons.mp hiv with rfl | hmem
      · exact hnew x hx1 hx2
      · exact hivs iv hmem x hx1 hx2
    · intro iv hiv x hx1 hx2
      rcases List.mem_cons.mp hiv with rfl | hmem
      · exact hivs (a, b) (List.mem_cons_self ..) x hx1 hx2
      · exact ih lo hi hnew (fun iv' h' => hivs iv' (List.mem_cons_of_mem _ h')) iv hmem x hx1 hx2
    · apply ih (min lo a) (max hi b)
      · intro x hx1 hx2
        by_cases hle : x ≤ hi
        · by_cases hlo : lo ≤ x
          · exact hnew x hlo hle
          · exact hivs (a, b) (List.mem_cons_self ..) x (by omega) (by omega)
        · exact hivs (a, b) (List.mem_cons_self ..) x (by omega) (by omega)
      · exact fun iv' h' => hivs iv' (List.mem_cons_of_mem _ h')

lemma subsetSum_mono {S T : Finset ℕ} (hST : S ⊆ T) {x : ℕ} (hx : SubsetSum S x) :
    SubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans hST, hsum⟩

lemma validIv_mono {S T : Finset ℕ} (hST : S ⊆ T) {ivs : List (ℕ × ℕ)} (h : ValidIv S ivs) :
    ValidIv T ivs :=
  fun iv hiv x hx1 hx2 => subsetSum_mono hST (h iv hiv x hx1 hx2)

lemma validIv_addDiv (S : Finset ℕ) (d : ℕ) (hd : d ∉ S) (ivs : List (ℕ × ℕ))
    (hivs : ValidIv S ivs) : ValidIv (insert d S) (addDiv d ivs) := by
  unfold addDiv
  have hbase : ValidIv (insert d S) ivs := validIv_mono (Finset.subset_insert d S) hivs
  suffices hgen : ∀ (l acc : List (ℕ × ℕ)), (∀ iv ∈ l, ∀ x, iv.1 ≤ x → x ≤ iv.2 → SubsetSum S x) →
      ValidIv (insert d S) acc →
      ValidIv (insert d S) (l.foldl (fun acc iv => insertIv (iv.1 + d) (iv.2 + d) acc) acc) by
    exact hgen ivs ivs hivs hbase
  intro l
  induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons iv rest ih =>
    intro acc hl hacc
    apply ih
    · exact fun iv' h' => hl iv' (List.mem_cons_of_mem _ h')
    · apply validIv_insertIv
      · intro x hx1 hx2
        have hsub := hl iv (List.mem_cons_self ..) (x - d) (by omega) (by omega)
        rcases hsub with ⟨s, hs, hsum⟩
        refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
        have hdns : d ∉ s := fun h => hd (hs h)
        rw [Finset.sum_insert hdns, hsum]
        omega
      · exact hacc

lemma validIv_foldl_addDiv : ∀ (ds : List ℕ) (S : Finset ℕ) (ivs : List (ℕ × ℕ)),
    ds.Nodup → (∀ d ∈ ds, d ∉ S) → ValidIv S ivs →
    ValidIv (S ∪ ds.toFinset) (ds.foldl (fun acc d => addDiv d acc) ivs)
  | [], S, ivs, _, _, hivs => by
    simpa using hivs
  | d :: rest, S, ivs, hnd, hdisj, hivs => by
    rw [List.nodup_cons] at hnd
    have hdS : d ∉ S := hdisj d (List.mem_cons_self ..)
    have hstep : ValidIv (insert d S) (addDiv d ivs) := validIv_addDiv S d hdS ivs hivs
    have hdisj' : ∀ x ∈ rest, x ∉ insert d S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hS
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hS
    have hrec := validIv_foldl_addDiv rest (insert d S) (addDiv d ivs) hnd.2 hdisj' hstep
    have heq : insert d S ∪ rest.toFinset = S ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [heq] at hrec
    exact hrec

lemma validIv_subsetIvs (ds : List ℕ) (hnd : ds.Nodup) :
    ValidIv ds.toFinset (subsetIvs ds) := by
  have h0 : ValidIv ∅ [(0, 0)] := by
    intro iv hiv x hx1 hx2
    simp only [List.mem_singleton] at hiv
    subst hiv
    have hx : x = 0 := by omega
    subst hx
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  have h := validIv_foldl_addDiv ds ∅ [(0, 0)] hnd (by simp) h0
  simpa [subsetIvs] using h

lemma isSortedStrict_head_lt : ∀ (a : ℕ) (l : List ℕ),
    isSortedStrict (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by simp at hx
  | a, b :: rest, h, x, hx => by
    simp only [isSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (isSortedStrict_head_lt b rest h.2 x hmem)

lemma isSortedStrict_nodup : ∀ (l : List ℕ), isSortedStrict l = true → l.Nodup
  | [] => fun _ => List.nodup_nil
  | [_] => fun _ => List.nodup_singleton _
  | a :: b :: rest => fun h => by
    rw [List.nodup_cons]
    refine ⟨?_, isSortedStrict_nodup (b :: rest) ?_⟩
    · intro hmem
      have hlt := isSortedStrict_head_lt a (b :: rest) h a hmem
      omega
    · simp only [isSortedStrict, Bool.and_eq_true] at h
      exact h.2

lemma checkB0_sound (p3 p4 p5 p6 : ℕ) (h : checkB0 p3 p4 p5 p6 = true) :
    let b0 := 75 * p3 * p4 * p5 * p6
    let P0 := 124 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) - b0
    ∀ y, 18 ≤ y → y ≤ P0 - 18 → SubsetSum b0.properDivisors y := by
  intro b0 P0 y hy1 hy2
  unfold checkB0 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨hsort, hdivs⟩, ⟨iv, hiv_mem, hiv1, hiv2⟩⟩
  set ds := (sortList (divsFrom [(3, 1), (5, 2), (p3, 1), (p4, 1), (p5, 1), (p6, 1)])).filter (· < b0)
  have hnd : ds.Nodup := isSortedStrict_nodup ds hsort
  have hval := validIv_subsetIvs ds hnd iv hiv_mem y (le_trans hiv1 hy1) (le_trans hy2 hiv2)
  have hsub : ds.toFinset ⊆ b0.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have ⟨hlt, hmod⟩ := hdivs d hd
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩
  exact subsetSum_mono hsub hval

lemma checkU0_sound (a b c : ℕ) (hu0 : 0 < 75 * a * b * c) (h : checkU0 a b c = true) :
    ∀ y, 100 ≤ y → y ≤ 170 → SubsetSum (75 * a * b * c).divisors y := by
  intro y hy1 hy2
  unfold checkU0 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨hsort, hdivs⟩, ⟨iv, hiv_mem, hiv1, hiv2⟩⟩
  set u0 := 75 * a * b * c
  set ds := (sortList (divsFrom [(3, 1), (5, 2), (a, 1), (b, 1), (c, 1)])).filter (· ≤ 170)
  have hnd : ds.Nodup := isSortedStrict_nodup ds hsort
  have hval := validIv_subsetIvs ds hnd iv hiv_mem y (le_trans hiv1 hy1) (le_trans hy2 hiv2)
  have hsub : ds.toFinset ⊆ u0.divisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have ⟨_, hmod⟩ := hdivs d hd
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, hu0.ne'⟩
  exact subsetSum_mono hsub hval

/- ### Part 3: Inductive lifting of proper-divisor coverage -/

def PropSum (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

def PropCovers (m L : ℕ) : Prop :=
  ∀ y : ℕ, L ≤ y → y ≤ PropSum m - L → SubsetSum m.properDivisors y

lemma sigma_eq_propSum_add (m : ℕ) : sigma 1 m = PropSum m + m := by
  rw [sigma_one_apply, PropSum, Nat.sum_divisors_eq_sum_properDivisors_add_self]

lemma propSum_mono_dvd {a m : ℕ} (hm : 0 < m) (hdvd : a ∣ m) : PropSum a ≤ PropSum m := by
  apply Finset.sum_le_sum_of_subset
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  exact ⟨hd.1.trans hdvd, lt_of_lt_of_le hd.2 (Nat.le_of_dvd hm hdvd)⟩

lemma sigma_ge_75 {m : ℕ} (hm : 0 < m) (h75 : 75 ∣ m) : 124 * m ≤ 75 * sigma 1 m := by
  rcases h75 with ⟨c, rfl⟩
  have hc : 0 < c := Nat.pos_of_mul_pos_left hm
  have hsub : (75 : ℕ).divisors.image (· * c) ⊆ (75 * c).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨mul_dvd_mul_right hd.1 c, hm.ne'⟩
  have hsum : ∑ x ∈ (75 : ℕ).divisors.image (· * c), x ≤ sigma 1 (75 * c) := by
    rw [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hc hab)] at hsum
  rw [← Finset.sum_mul] at hsum
  have h75s : ∑ d ∈ (75 : ℕ).divisors, d = 124 := by decide
  rw [h75s] at hsum
  calc 124 * (75 * c) = 75 * (124 * c) := by ring
    _ ≤ 75 * sigma 1 (75 * c) := Nat.mul_le_mul_left 75 hsum

lemma properDivisors_mul_prime {m p k u : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hm_eq : m = p ^ k * u) (hpu : ¬ p ∣ u) :
    (m * p).properDivisors = u.divisors ∪ (m.properDivisors).image (p * ·) ∧
    Disjoint u.divisors ((m.properDivisors).image (p * ·)) := by
  have hu0 : u ≠ 0 := by
    intro h; subst h; simp at hm_eq; omega
  have hmp0 : m * p ≠ 0 := Nat.mul_ne_zero hm.ne' hp.ne_zero
  have hdisj : Disjoint u.divisors ((m.properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hdu hdi
    rcases Finset.mem_image.mp hdi with ⟨d', _, rfl⟩
    rw [Nat.mem_divisors] at hdu
    exact hpu ((dvd_mul_right p d').trans hdu.1)
  refine ⟨?_, hdisj⟩
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hd_dvd, hd_lt⟩
    by_cases hpd : p ∣ d
    · right
      rcases hpd with ⟨d', rfl⟩
      refine ⟨d', ⟨?_, ?_⟩, rfl⟩
      · exact (mul_dvd_mul_iff_left hp.ne_zero).mp (by rwa [mul_comm m p] at hd_dvd)
      · exact lt_of_mul_lt_mul_left (by rwa [mul_comm m p] at hd_lt) (Nat.zero_le p)
    · left
      refine ⟨?_, hu0⟩
      have hcop : Nat.Coprime d (p ^ (k + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right (k + 1)
      have hdvd' : d ∣ p ^ (k + 1) * u := by
        convert hd_dvd using 1
        rw [hm_eq]; ring
      exact hcop.dvd_of_dvd_mul_left hdvd'
  · rintro (⟨hdu, _⟩ | ⟨d', ⟨hd'm, hd'lt⟩, rfl⟩)
    · have hum : u ∣ m := ⟨p ^ k, by rw [hm_eq, mul_comm]⟩
      refine ⟨hdu.trans (hum.trans (dvd_mul_right m p)), ?_⟩
      have hle : d ≤ m := Nat.le_of_dvd hm (hdu.trans hum)
      have h1 : m < m * p := lt_mul_of_one_lt_right hm hp.one_lt
      exact lt_of_le_of_lt hle h1
    · refine ⟨?_, ?_⟩
      · rw [mul_comm m p]; exact mul_dvd_mul_left p hd'm
      · rw [mul_comm m p]; exact Nat.mul_lt_mul_of_pos_left hd'lt hp.pos

lemma propSum_mul_prime {m p k u : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hm_eq : m = p ^ k * u) (hpu : ¬ p ∣ u) :
    PropSum (m * p) = sigma 1 u + p * PropSum m := by
  rcases properDivisors_mul_prime hp hm hm_eq hpu with ⟨heq, hdisj⟩
  unfold PropSum
  rw [heq, Finset.sum_union hdisj, ← sigma_one_apply]
  rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp.pos hab)]
  rw [← Finset.mul_sum]

lemma propCovers_mul_prime {m p k u : ℕ} (hp : p.Prime) (hp_lo : 17 ≤ p) (hp_hi : p ≤ 61)
    (hm : 0 < m) (h75 : 75 ∣ m) (hk : 1 ≤ k) (hm_eq : m = p ^ k * u) (hpu : ¬ p ∣ u)
    (hP_big : 1300 ≤ PropSum m)
    (hcov_m : PropCovers m 18)
    (hcov_u : ∀ r, 100 ≤ r → r ≤ 170 → SubsetSum u.divisors r) :
    PropCovers (m * p) 18 := by
  rcases properDivisors_mul_prime hp hm hm_eq hpu with ⟨hpd_eq, hdisj⟩
  have hP_eq : PropSum (m * p) = sigma 1 u + p * PropSum m :=
    propSum_mul_prime hp hm hm_eq hpu
  -- Bound sigma 1 u <= PropSum m
  have hsig_u : sigma 1 u ≤ PropSum m := by
    have hcop : Nat.Coprime (p ^ k) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left k
    have hsig_m : sigma 1 m = sigma 1 (p ^ k) * sigma 1 u := by
      rw [hm_eq]; exact isMultiplicative_sigma.map_mul_of_coprime hcop
    have hsig_pk : p + 1 ≤ sigma 1 (p ^ k) := by
      rw [sigma_apply_prime_pow hp]
      have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        omega
      have hle := Finset.sum_le_sum_of_subset (f := fun j => p ^ (j * 1)) h01
      simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), mul_one, pow_zero, pow_one] at hle
      simp only [mul_one]
      linarith
    have h75_ineq : 124 * m ≤ 75 * sigma 1 m := sigma_ge_75 hm h75
    have hsig_add : sigma 1 m = PropSum m + m := sigma_eq_propSum_add m
    have h18u : 18 * sigma 1 u ≤ sigma 1 m := by
      calc 18 * sigma 1 u ≤ (p + 1) * sigma 1 u := Nat.mul_le_mul_right _ (by omega)
        _ ≤ sigma 1 (p ^ k) * sigma 1 u := Nat.mul_le_mul_right _ hsig_pk
        _ = sigma 1 m := hsig_m.symm
    omega
  -- Helper: coverage up to M := (PropSum m - 18) * p + 100
  have hcov_low : ∀ y, 18 ≤ y → y ≤ (PropSum m - 18) * p + 100 →
      SubsetSum (m * p).properDivisors y := by
    intro y hy1 hy2
    by_cases hle : y ≤ PropSum m - 18
    · have hsub_m : m.properDivisors ⊆ (m * p).properDivisors := by
        intro d hd
        rw [Nat.mem_properDivisors] at hd ⊢
        exact ⟨hd.1.trans (dvd_mul_right m p),
          lt_of_lt_of_le hd.2 (Nat.le_mul_of_pos_right m hp.pos)⟩
      exact subsetSum_mono hsub_m (hcov_m y hy1 hle)
    · have hy_ge : 18 * p + 100 ≤ y := by omega
      set rem := (y - 100) % p
      set r := 100 + rem
      set t := (y - 100) / p
      have hrem_lt : rem < p := Nat.mod_lt _ hp.pos
      have hr1 : 100 ≤ r := by omega
      have hr2 : r ≤ 170 := by omega
      have ht1 : 18 ≤ t := by
        have : 18 * p ≤ y - 100 := by omega
        exact (Nat.le_div_iff_mul_le hp.pos).mpr this
      have ht2 : t ≤ PropSum m - 18 := by
        have h1 : y - 100 ≤ (PropSum m - 18) * p := by omega
        exact (Nat.div_le_iff_le_mul_add_pred hp.pos).mpr (le_trans (by rw [mul_comm]; exact h1) (Nat.le_add_right _ _))
      have hy_decomp : r + p * t = y := by
        have hdiv : p * t + rem = y - 100 := Nat.div_add_mod (y - 100) p
        omega
      rcases hcov_u r hr1 hr2 with ⟨su, hsu, hsum_u⟩
      rcases hcov_m t ht1 ht2 with ⟨sm, hsm, hsum_m⟩
      refine ⟨su ∪ sm.image (p * ·), ?_, ?_⟩
      · rw [hpd_eq]
        exact Finset.union_subset_union hsu (Finset.image_subset_image hsm)
      · have hdisj_s : Disjoint su (sm.image (p * ·)) :=
          hdisj.mono hsu (Finset.image_subset_image hsm)
        rw [Finset.sum_union hdisj_s, hsum_u]
        rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp.pos hab)]
        rw [← Finset.mul_sum, hsum_m, hy_decomp]
  -- Complement symmetry covers the full range
  intro y hy1 hy2
  by_cases hlow : y ≤ (PropSum m - 18) * p + 100
  · exact hcov_low y hy1 hlow
  · have hmid : PropSum (m * p) ≤ 2 * ((PropSum m - 18) * p + 100) := by
      rw [hP_eq]
      have hP18 : 18 ≤ PropSum m := by omega
      have hsub : (PropSum m - 18) * p + 18 * p = p * PropSum m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hP18, mul_comm]
      have h17P : 17 * PropSum m ≤ p * PropSum m := Nat.mul_le_mul_right _ hp_lo
      omega
    have hy'1 : 18 ≤ PropSum (m * p) - y := by omega
    have hy'2 : PropSum (m * p) - y ≤ (PropSum m - 18) * p + 100 := by omega
    rcases hcov_low (PropSum (m * p) - y) hy'1 hy'2 with ⟨s, hs, hsum⟩
    refine ⟨(m * p).properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have hadd := Finset.sum_sdiff hs (f := id)
    simp only [id_eq] at hadd
    have hPdef : ∑ d ∈ (m * p).properDivisors, d = PropSum (m * p) := rfl
    omega

/- ### Part 4: Prime factorization & narrowing to the 19 supports -/

lemma sigma_prime_pow_mul_pred_lt (p e : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ e) < p * p ^ e := by
  rw [sigma_apply_prime_pow hp]
  have h1 : 1 ≤ p := hp.one_lt.le
  have hsum : (p - 1) * ∑ j ∈ Finset.range (e + 1), p ^ (j * 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, mul_one]
      have hpow : p ^ (k + 1 + 1) = p ^ (k + 1) * p := pow_succ p (k + 1)
      have hsub : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
        calc (p - 1) * p ^ (k + 1) + p ^ (k + 1)
            = (p - 1 + 1) * p ^ (k + 1) := by ring
          _ = p * p ^ (k + 1) := by rw [Nat.sub_add_cancel h1]
          _ = p ^ (k + 1) * p := mul_comm _ _
      omega
  rw [pow_succ'] at hsum
  omega

lemma frac_mono {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 1 ≤ b := by omega
  zify [ha.le, hb]
  nlinarith

def nextPrime (p : ℕ) : ℕ :=
  if p < 31 then 31
  else if p < 37 then 37
  else if p < 41 then 41
  else if p < 43 then 43
  else if p < 47 then 47
  else if p < 53 then 53
  else if p < 59 then 59
  else if p < 61 then 61
  else 67

lemma nextPrime_le_of_prime_gt (p q : ℕ) (hp29 : 29 ≤ p) (hp : p ≤ 61) (hq : q.Prime) (hgt : p < q) :
    nextPrime p ≤ q := by
  by_contra hlt
  push Not at hlt
  have hcheck : ∀ p' ≤ 61, 29 ≤ p' → ∀ q' < nextPrime p', p' < q' → ¬ q'.Prime := by decide +kernel
  exact hcheck p hp hp29 q hlt hgt hq

lemma prime_ge_17_of_not_small {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) :
    17 ≤ p := by
  by_contra hlt
  push Not at hlt
  have hcheck : ∀ p' < 17, p'.Prime → p' = 2 ∨ p' = 3 ∨ p' = 5 ∨ p' = 7 ∨ p' = 11 ∨ p' = 13 := by
    decide
  rcases hcheck p hlt hp with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

lemma prime_gap_23 {p : ℕ} (hp : p.Prime) (h : 23 < p) : 29 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 29, 23 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_29 {p : ℕ} (hp : p.Prime) (h : 29 < p) : 31 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 31, 29 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_31 {p : ℕ} (hp : p.Prime) (h : 31 < p) : 37 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 37, 31 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_37 {p : ℕ} (hp : p.Prime) (h : 37 < p) : 41 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 41, 37 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_41 {p : ℕ} (hp : p.Prime) (h : 41 < p) : 43 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 43, 41 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_17 {p : ℕ} (hp : p.Prime) (h : 17 < p) : 19 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 19, 17 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_19 {p : ℕ} (hp : p.Prime) (h : 19 < p) : 23 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 23, 19 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_61 {p : ℕ} (hp : p.Prime) (h : 61 < p) : 67 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 67, 61 < x → ¬ x.Prime) p hlt h hp

lemma prime_gap_67 {p : ℕ} (hp : p.Prime) (h : 67 < p) : 71 ≤ p := by
  by_contra hlt; push Not at hlt
  exact (by decide : ∀ x < 71, 67 < x → ¬ x.Prime) p hlt h hp

lemma abundancy_mono {a3 a4 a5 a6 aq b3 b4 b5 b6 bq : ℕ}
    (ha3 : 1 < a3) (ha4 : 1 < a4) (ha5 : 1 < a5) (ha6 : 1 < a6) (haq : 1 < aq)
    (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (hq : aq ≤ bq)
    (h_ab : 75 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (bq - 1) <
            62 * b3 * b4 * b5 * b6 * bq) :
    75 * (a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1) * (aq - 1) <
    62 * a3 * a4 * a5 * a6 * aq := by
  have m3 := frac_mono ha3 h3
  have m4 := frac_mono ha4 h4
  have m5 := frac_mono ha5 h5
  have m6 := frac_mono ha6 h6
  have mq := frac_mono haq hq
  have hprod :
      (b3 * b4 * b5 * b6 * bq) * ((a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1) * (aq - 1)) ≤
      (a3 * a4 * a5 * a6 * aq) * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (bq - 1)) := by
    calc (b3 * b4 * b5 * b6 * bq) * ((a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1) * (aq - 1))
        = (b3 * (a3 - 1)) * (b4 * (a4 - 1)) * (b5 * (a5 - 1)) * (b6 * (a6 - 1)) * (bq * (aq - 1)) := by ring
      _ ≤ (a3 * (b3 - 1)) * (a4 * (b4 - 1)) * (a5 * (b5 - 1)) * (a6 * (b6 - 1)) * (aq * (bq - 1)) := by
          gcongr
      _ = (a3 * a4 * a5 * a6 * aq) * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (bq - 1)) := by ring
  have hb3p : 0 < b3 := by omega
  have hb4p : 0 < b4 := by omega
  have hb5p : 0 < b5 := by omega
  have hb6p : 0 < b6 := by omega
  have hbqp : 0 < bq := by omega
  have hpos : 0 < b3 * b4 * b5 * b6 * bq := by positivity
  have h1 : (b3 * b4 * b5 * b6 * bq) * (75 * (a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1) * (aq - 1)) <
            (b3 * b4 * b5 * b6 * bq) * (62 * a3 * a4 * a5 * a6 * aq) := by
    calc (b3 * b4 * b5 * b6 * bq) * (75 * (a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1) * (aq - 1))
        = 75 * ((b3 * b4 * b5 * b6 * bq) * ((a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1) * (aq - 1))) := by ring
      _ ≤ 75 * ((a3 * a4 * a5 * a6 * aq) * ((b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (bq - 1))) :=
          Nat.mul_le_mul_left 75 hprod
      _ = (a3 * a4 * a5 * a6 * aq) * (75 * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) * (bq - 1)) := by ring
      _ < (a3 * a4 * a5 * a6 * aq) * (62 * b3 * b4 * b5 * b6 * bq) :=
          Nat.mul_lt_mul_of_pos_left h_ab (by positivity)
      _ = (b3 * b4 * b5 * b6 * bq) * (62 * a3 * a4 * a5 * a6 * aq) := by ring
  exact Nat.lt_of_mul_lt_mul_left h1

lemma classify_support_19 (p3 p4 p5 p6 q : ℕ)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hq : q.Prime)
    (h17 : 17 ≤ p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h6q : p6 < q)
    (h_ab : 75 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (q - 1) <
            62 * p3 * p4 * p5 * p6 * q) :
    (p3, p4, p5, p6, nextPrime p6) ∈ supports19 ∧ nextPrime p6 ≤ q := by
  have hp3_le : p3 ≤ 19 := by
    by_contra hgt; push Not at hgt
    have h3 : 23 ≤ p3 := prime_gap_19 hp3 hgt
    have h4 : 29 ≤ p4 := prime_gap_23 hp4 (by omega)
    have h5 : 31 ≤ p5 := prime_gap_29 hp5 (by omega)
    have h6 : 37 ≤ p6 := prime_gap_31 hp6 (by omega)
    have hq' : 41 ≤ q := prime_gap_37 hq (by omega)
    have hbad := abundancy_mono (a3 := 23) (a4 := 29) (a5 := 31) (a6 := 37) (aq := 41)
      (by omega) (by omega) (by omega) (by omega) (by omega) h3 h4 h5 h6 hq' h_ab
    omega
  have hp4_le : p4 ≤ 23 := by
    by_contra hgt; push Not at hgt
    have h4 : 29 ≤ p4 := prime_gap_23 hp4 hgt
    have h5 : 31 ≤ p5 := prime_gap_29 hp5 (by omega)
    have h6 : 37 ≤ p6 := prime_gap_31 hp6 (by omega)
    have hq' : 41 ≤ q := prime_gap_37 hq (by omega)
    have hbad := abundancy_mono (a3 := 17) (a4 := 29) (a5 := 31) (a6 := 37) (aq := 41)
      (by omega) (by omega) (by omega) (by omega) (by omega) h17 h4 h5 h6 hq' h_ab
    omega
  have hp5_le : p5 ≤ 31 := by
    by_contra hgt; push Not at hgt
    have h4 : 19 ≤ p4 := prime_gap_17 hp4 (by omega)
    have h5 : 37 ≤ p5 := prime_gap_31 hp5 hgt
    have h6 : 41 ≤ p6 := prime_gap_37 hp6 (by omega)
    have hq' : 43 ≤ q := prime_gap_41 hq (by omega)
    have hbad := abundancy_mono (a3 := 17) (a4 := 19) (a5 := 37) (a6 := 41) (aq := 43)
      (by omega) (by omega) (by omega) (by omega) (by omega) h17 h4 h5 h6 hq' h_ab
    omega
  have hp6_le : p6 ≤ 61 := by
    by_contra hgt; push Not at hgt
    have h4 : 19 ≤ p4 := prime_gap_17 hp4 (by omega)
    have h5 : 23 ≤ p5 := prime_gap_19 hp5 (by omega)
    have h6 : 67 ≤ p6 := prime_gap_61 hp6 hgt
    have hq' : 71 ≤ q := prime_gap_67 hq (by omega)
    have hbad := abundancy_mono (a3 := 17) (a4 := 19) (a5 := 23) (a6 := 67) (aq := 71)
      (by omega) (by omega) (by omega) (by omega) (by omega) h17 h4 h5 h6 hq' h_ab
    omega
  have hp6_ge29 : 29 ≤ p6 := by
    have h4 : 19 ≤ p4 := prime_gap_17 hp4 (by omega)
    have h5 : 23 ≤ p5 := prime_gap_19 hp5 (by omega)
    exact prime_gap_23 hp6 (by omega)
  have hqmin_le : nextPrime p6 ≤ q := nextPrime_le_of_prime_gt p6 q hp6_ge29 hp6_le hq h6q
  have h_ab' : 75 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (nextPrime p6 - 1) <
               62 * p3 * p4 * p5 * p6 * nextPrime p6 :=
    abundancy_mono hp3.one_lt hp4.one_lt hp5.one_lt hp6.one_lt
      (by unfold nextPrime; split_ifs <;> omega)
      le_rfl le_rfl le_rfl le_rfl hqmin_le h_ab
  refine ⟨?_, hqmin_le⟩
  have hfin : ∀ a3 ∈ [17, 19], ∀ a4 ∈ [19, 23], ∀ a5 ∈ [23, 29, 31],
      ∀ a6 ∈ [29, 31, 37, 41, 43, 47, 53, 59, 61],
      a3 < a4 → a4 < a5 → a5 < a6 →
      75 * (a3 - 1) * (a4 - 1) * (a5 - 1) * (a6 - 1) * (nextPrime a6 - 1) <
      62 * a3 * a4 * a5 * a6 * nextPrime a6 →
      (a3, a4, a5, a6, nextPrime a6) ∈ supports19 := by
    decide +kernel
  have hm3 : p3 ∈ ([17, 19] : List ℕ) := by
    have h : ∀ x ≤ 19, 17 ≤ x → x.Prime → x ∈ ([17, 19] : List ℕ) := by decide +kernel
    exact h p3 hp3_le h17 hp3
  have hp4_19 : 19 ≤ p4 := prime_gap_17 hp4 (by omega)
  have hm4 : p4 ∈ ([19, 23] : List ℕ) := by
    have h : ∀ x ≤ 23, 19 ≤ x → x.Prime → x ∈ ([19, 23] : List ℕ) := by decide +kernel
    exact h p4 hp4_le hp4_19 hp4
  have hm5 : p5 ∈ ([23, 29, 31] : List ℕ) := by
    have h : ∀ x ≤ 31, 23 ≤ x → x.Prime → x ∈ ([23, 29, 31] : List ℕ) := by decide +kernel
    exact h p5 hp5_le (prime_gap_19 hp5 (by omega)) hp5
  have hm6 : p6 ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) := by
    have h : ∀ x ≤ 61, 29 ≤ x → x.Prime → x ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) := by
      decide +kernel
    exact h p6 hp6_le hp6_ge29 hp6
  exact hfin p3 hm3 p4 hm4 p5 hm5 p6 hm6 h34 h45 h56 h_ab'

/- ### Part 5: Verified 862-node DFS across the 12 supports without 31 -/

def remProd : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * remProd ps

def remPredProd : List ℕ → ℕ
  | [] => 1
  | p :: ps => (p - 1) * remPredProd ps

def checkLeaf (b sb : ℕ) : Bool :=
  if sb < 2 * b && Nat.gcd sb (2 * b) < 18 then
    let D := 2 * b - sb
    let r := sb % D
    let emin := if r == 0 then D else r
    18 ≤ emin
  else true

def dfsExp (dfsNext : ℕ → ℕ → Bool) (qmin p : ℕ) (ps : List ℕ)
    (b sb pe spe : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if 10 ^ 21 ≤ b * pe * remProd ps * qmin then true
    else
      let okCur := if spe % 3 == 0 then true else dfsNext (b * pe) (sb * spe)
      okCur && dfsExp dfsNext qmin p ps b sb (pe * p) (spe + pe * p) fuel

def dfsPrimes (qmin : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], b, sb =>
    if 10 ^ 21 ≤ b * qmin then true
    else if sb * qmin ≤ 2 * b * (qmin - 1) then true
    else checkLeaf b sb
  | p :: ps, b, sb =>
    if 10 ^ 21 ≤ b * remProd (p :: ps) * qmin then true
    else if sb * remProd (p :: ps) * qmin ≤ 2 * b * remPredProd (p :: ps) * (qmin - 1) then true
    else dfsExp (dfsPrimes qmin ps) qmin p ps b sb p (1 + p) 20

def supports12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  supports19.filter (fun t => t.1 != 31 && t.2.1 != 31 && t.2.2.1 != 31 && t.2.2.2.1 != 31)

set_option maxHeartbeats 4000000 in
lemma all_dfs_12 :
    supports12.all (fun t => dfsPrimes t.2.2.2.2 [t.1, t.2.1, t.2.2.1, t.2.2.2.1] 75 124) = true := by
  decide +kernel

lemma prod_pows_ge_remProd : ∀ (ps es : List ℕ),
    ps.length = es.length → (∀ p ∈ ps, 0 < p) → (∀ e ∈ es, 1 ≤ e) →
    remProd ps ≤ (List.zipWith (· ^ ·) ps es).prod
  | [], [], _, _, _ => by simp [remProd]
  | p :: ps, e :: es, hlen, hps, hes => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hp0 : 0 < p := hps p (List.mem_cons_self ..)
    have he1 : 1 ≤ e := hes e (List.mem_cons_self ..)
    have hpow : p ≤ p ^ e := by
      cases e with
      | zero => omega
      | succ k => rw [pow_succ']; exact Nat.le_mul_of_pos_right p (Nat.pow_pos hp0 (n := k))
    have hrec := prod_pows_ge_remProd ps es hlen
      (fun x hx => hps x (List.mem_cons_of_mem _ hx))
      (fun x hx => hes x (List.mem_cons_of_mem _ hx))
    simp only [remProd, List.zipWith_cons_cons, List.prod_cons]
    exact Nat.mul_le_mul hpow hrec

lemma prod_sigma_mul_pred_lt : ∀ (ps es : List ℕ),
    ps.length = es.length → (∀ p ∈ ps, p.Prime) →
    remPredProd ps * (List.zipWith (fun p e => sigma 1 (p ^ e)) ps es).prod ≤
    remProd ps * (List.zipWith (· ^ ·) ps es).prod
  | [], [], _, _ => by simp [remProd, remPredProd]
  | p :: ps, e :: es, hlen, hps => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have h1 := (sigma_prime_pow_mul_pred_lt p e hp).le
    have hrec := prod_sigma_mul_pred_lt ps es hlen (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    simp only [remPredProd, remProd, List.zipWith_cons_cons, List.prod_cons]
    calc (p - 1) * remPredProd ps * (sigma 1 (p ^ e) * (List.zipWith (fun p e => sigma 1 (p ^ e)) ps es).prod)
        = ((p - 1) * sigma 1 (p ^ e)) * (remPredProd ps * (List.zipWith (fun p e => sigma 1 (p ^ e)) ps es).prod) := by ring
      _ ≤ (p * p ^ e) * (remProd ps * (List.zipWith (· ^ ·) ps es).prod) := Nat.mul_le_mul h1 hrec
      _ = p * remProd ps * (p ^ e * (List.zipWith (· ^ ·) ps es).prod) := by ring

lemma sigma_prime_pow_step (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) + p ^ (e + 1) := by
  rw [sigma_apply_prime_pow hp, sigma_apply_prime_pow hp, Finset.sum_range_succ]
  simp

lemma dfsExp_sound (dfsNext : ℕ → ℕ → Bool) (qmin p : ℕ) (ps : List ℕ)
    (hp : p.Prime) (b sb : ℕ) :
    ∀ (fuel k e : ℕ), 1 ≤ k → k ≤ e → e - k < fuel →
      dfsExp dfsNext qmin p ps b sb (p ^ k) (sigma 1 (p ^ k)) fuel = true →
      b * p ^ e * remProd ps * qmin < 10 ^ 21 →
      ¬ 3 ∣ sigma 1 (p ^ e) →
      dfsNext (b * p ^ e) (sb * sigma 1 (p ^ e)) = true
  | 0, _, _, _, _, hlt, _, _, _ => by omega
  | fuel + 1, k, e, hk1, hke, hlt, hok, hbound, hndvd3 => by
    unfold dfsExp at hok
    have hpk_le : p ^ k ≤ p ^ e := Nat.pow_le_pow_right hp.pos hke
    have hbound_k : ¬ (10 ^ 21 ≤ b * p ^ k * remProd ps * qmin) := by
      have : b * p ^ k * remProd ps * qmin ≤ b * p ^ e * remProd ps * qmin := by gcongr
      omega
    rw [if_neg hbound_k] at hok
    simp only [Bool.and_eq_true] at hok
    rcases eq_or_lt_of_le hke with rfl | hklt
    · have hmod : ¬ (sigma 1 (p ^ k) % 3 == 0) := by
        simp only [beq_iff_eq]
        exact fun hm => hndvd3 (Nat.dvd_of_mod_eq_zero hm)
      have h1 := hok.1
      rw [if_neg hmod] at h1
      exact h1
    · have hrec := dfsExp_sound dfsNext qmin p ps hp b sb fuel (k + 1) e (by omega) (by omega)
        (by omega)
      have h2 := hok.2
      rw [← pow_succ, ← sigma_prime_pow_step p k hp] at h2
      exact hrec h2 hbound hndvd3

lemma dfsPrimes_sound (qmin : ℕ) (hqmin : 1 < qmin) :
    ∀ (ps es : List ℕ) (b sb : ℕ),
      1 ≤ b →
      (hlen : ps.length = es.length) →
      (∀ p ∈ ps, p.Prime ∧ 17 ≤ p) →
      (∀ e ∈ es, 1 ≤ e) →
      (∀ i (hi : i < ps.length), ¬ 3 ∣ sigma 1 ((ps[i]'hi) ^ (es[i]'(hlen ▸ hi)))) →
      let bF := b * (List.zipWith (· ^ ·) ps es).prod
      let sbF := sb * (List.zipWith (fun p e => sigma 1 (p ^ e)) ps es).prod
      bF * qmin < 10 ^ 21 →
      2 * bF * (qmin - 1) < sbF * qmin →
      dfsPrimes qmin ps b sb = true →
      checkLeaf bF sbF = true
  | [], [], b, sb, _, _, _, _, _, hbound, hab, hok => by
    simp only [List.zipWith_nil_left, List.prod_nil, mul_one] at hbound hab ⊢
    unfold dfsPrimes at hok
    rw [if_neg (by omega), if_neg (by omega)] at hok
    exact hok
  | p :: ps, e :: es, b, sb, hb_pos, hlen, hps, hes, hndvd3, hbound, hab, hok => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ⟨hp, hp17⟩ := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, q.Prime ∧ 17 ≤ q := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have he1 : 1 ≤ e := hes e (List.mem_cons_self ..)
    have hes' : ∀ x ∈ es, 1 ≤ x := fun x hx => hes x (List.mem_cons_of_mem _ hx)
    have hprod_ge := prod_pows_ge_remProd (p :: ps) (e :: es) (by simp [hlen]) (fun q hq => (hps q hq).1.pos) hes
    have hbound1 : ¬ (10 ^ 21 ≤ b * remProd (p :: ps) * qmin) := by
      have hle : b * remProd (p :: ps) * qmin ≤
          b * (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod * qmin := by gcongr
      omega
    have hsig_le := prod_sigma_mul_pred_lt (p :: ps) (e :: es) (by simp [hlen])
      (fun q hq => (hps q hq).1)
    have hab1 : ¬ (sb * remProd (p :: ps) * qmin ≤ 2 * b * remPredProd (p :: ps) * (qmin - 1)) := by
      intro hle
      have hP : 0 < (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod := by
        apply List.prod_pos
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        simp only [List.getElem_zipWith]
        exact Nat.pow_pos (hps _ (List.getElem_mem _)).1.pos
      have hQ : 0 < remPredProd (p :: ps) := by
        have aux : ∀ l : List ℕ, (∀ q ∈ l, 2 ≤ q) → 0 < remPredProd l := by
          intro l hl; induction l with
          | nil => simp [remPredProd]
          | cons a t ih =>
            simp only [remPredProd]
            have ha := hl a (List.mem_cons_self ..)
            have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            exact Nat.mul_pos (by omega) ht
        exact aux (p :: ps) (fun q hq => (hps q hq).1.two_le)
      have hstep1 :
          remPredProd (p :: ps) * (2 * (b * (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod) * (qmin - 1)) <
          remPredProd (p :: ps) * (sb * (List.zipWith (fun p e => sigma 1 (p ^ e)) (p :: ps) (e :: es)).prod * qmin) :=
        Nat.mul_lt_mul_of_pos_left hab hQ
      have hstep2 :
          remPredProd (p :: ps) * (sb * (List.zipWith (fun p e => sigma 1 (p ^ e)) (p :: ps) (e :: es)).prod * qmin) ≤
          (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod * (sb * remProd (p :: ps) * qmin) := by
        calc remPredProd (p :: ps) * (sb * (List.zipWith (fun p e => sigma 1 (p ^ e)) (p :: ps) (e :: es)).prod * qmin)
            = sb * qmin * (remPredProd (p :: ps) * (List.zipWith (fun p e => sigma 1 (p ^ e)) (p :: ps) (e :: es)).prod) := by ring
          _ ≤ sb * qmin * (remProd (p :: ps) * (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod) :=
              Nat.mul_le_mul_left _ hsig_le
          _ = (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod * (sb * remProd (p :: ps) * qmin) := by ring
      have hstep3 :
          (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod * (sb * remProd (p :: ps) * qmin) ≤
          remPredProd (p :: ps) * (2 * (b * (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod) * (qmin - 1)) := by
        calc (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod * (sb * remProd (p :: ps) * qmin)
            ≤ (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod * (2 * b * remPredProd (p :: ps) * (qmin - 1)) :=
              Nat.mul_le_mul_left _ hle
          _ = remPredProd (p :: ps) * (2 * (b * (List.zipWith (· ^ ·) (p :: ps) (e :: es)).prod) * (qmin - 1)) := by ring
      omega
    unfold dfsPrimes at hok
    rw [if_neg hbound1, if_neg hab1] at hok
    have hpe_lt : e - 1 < 20 := by
      by_contra hge; push Not at hge
      have he21 : 21 ≤ e := by omega
      have hpow17 : 10 ^ 21 ≤ 17 ^ 21 := by decide
      have hpow_le : 17 ^ 21 ≤ p ^ e :=
        le_trans (Nat.pow_le_pow_left hp17 21) (Nat.pow_le_pow_right hp.pos he21)
      have hrem_pos : 1 ≤ remProd ps := by
        have aux : ∀ l : List ℕ, (∀ q ∈ l, 1 ≤ q) → 1 ≤ remProd l := by
          intro l hl; induction l with
          | nil => simp [remProd]
          | cons a t ih =>
            simp only [remProd]
            have ha := hl a (List.mem_cons_self ..)
            have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            nlinarith
        exact aux ps (fun q hq => by have := (hps' q hq).2; omega)
      have hrem_le : remProd ps ≤ (List.zipWith (· ^ ·) ps es).prod :=
        prod_pows_ge_remProd ps es hlen (fun q hq => (hps' q hq).1.pos) hes'
      have hfull_ge : p ^ e ≤ b * (p ^ e * (List.zipWith (· ^ ·) ps es).prod) * qmin := by
        have h1 : 1 ≤ b * (List.zipWith (· ^ ·) ps es).prod * qmin :=
          Nat.mul_pos (Nat.mul_pos hb_pos (le_trans hrem_pos hrem_le)) (by omega)
        calc p ^ e = p ^ e * 1 := (mul_one _).symm
          _ ≤ p ^ e * (b * (List.zipWith (· ^ ·) ps es).prod * qmin) := Nat.mul_le_mul_left _ h1
          _ = b * (p ^ e * (List.zipWith (· ^ ·) ps es).prod) * qmin := by ring
      simp only [List.zipWith_cons_cons, List.prod_cons] at hbound
      omega
    have hbound_e : b * p ^ e * remProd ps * qmin < 10 ^ 21 := by
      have hrem_le : remProd ps ≤ (List.zipWith (· ^ ·) ps es).prod :=
        prod_pows_ge_remProd ps es hlen (fun q hq => (hps' q hq).1.pos) hes'
      simp only [List.zipWith_cons_cons, List.prod_cons] at hbound
      calc b * p ^ e * remProd ps * qmin
          ≤ b * p ^ e * (List.zipWith (· ^ ·) ps es).prod * qmin := by gcongr
        _ = b * (p ^ e * (List.zipWith (· ^ ·) ps es).prod) * qmin := by ring
        _ < 10 ^ 21 := hbound
    have hsig1 : sigma 1 (p ^ 1) = 1 + p := by
      rw [sigma_apply_prime_pow hp]; simp [Finset.sum_range_succ]
    have hok' : dfsExp (dfsPrimes qmin ps) qmin p ps b sb (p ^ 1) (sigma 1 (p ^ 1)) 20 = true := by
      rw [hsig1, pow_one]; exact hok
    have hndvd_p : ¬ 3 ∣ sigma 1 (p ^ e) := hndvd3 0 (Nat.zero_lt_succ _)
    have hnext := dfsExp_sound (dfsPrimes qmin ps) qmin p ps hp b sb 20 1 e le_rfl he1 hpe_lt hok'
      hbound_e hndvd_p
    have hndvd' : ∀ i (hi : i < ps.length), ¬ 3 ∣ sigma 1 ((ps[i]'hi) ^ (es[i]'(hlen ▸ hi))) :=
      fun i hi => hndvd3 (i + 1) (Nat.succ_lt_succ hi)
    have hrec := dfsPrimes_sound qmin hqmin ps es (b * p ^ e) (sb * sigma 1 (p ^ e))
      (Nat.mul_pos hb_pos (Nat.pow_pos hp.pos)) hlen hps' hes' hndvd'
    simp only [List.zipWith_cons_cons, List.prod_cons] at hbound hab ⊢
    have hmul_b : b * p ^ e * (List.zipWith (· ^ ·) ps es).prod =
                  b * (p ^ e * (List.zipWith (· ^ ·) ps es).prod) := by ring
    have hmul_sb : sb * sigma 1 (p ^ e) * (List.zipWith (fun p e => sigma 1 (p ^ e)) ps es).prod =
                   sb * (sigma 1 (p ^ e) * (List.zipWith (fun p e => sigma 1 (p ^ e)) ps es).prod) := by ring
    rw [hmul_b, hmul_sb] at hrec
    exact hrec hbound hab hnext

/- ### Part 6: Factorization helpers & lifting over 4 prime exponents -/

lemma lift_one_prime {m0 p : ℕ} (hp : p.Prime) (hp_lo : 17 ≤ p) (hp_hi : p ≤ 61)
    (hm0 : 0 < m0) (h75 : 75 ∣ m0) (hp_dvd : p ∣ m0) (hP_big : 1300 ≤ PropSum m0)
    (hcov_m0 : PropCovers m0 18)
    (hcov_u0 : ∀ r, 100 ≤ r → r ≤ 170 → SubsetSum (m0 / p ^ (m0.factorization p)).divisors r) :
    ∀ a : ℕ, PropCovers (m0 * p ^ a) 18 := by
  intro a
  induction a with
  | zero => simpa using hcov_m0
  | succ k ih =>
    set m := m0 * p ^ k
    have hm_pos : 0 < m := Nat.mul_pos hm0 (Nat.pow_pos hp.pos)
    have h75m : 75 ∣ m := h75.trans (dvd_mul_right m0 (p ^ k))
    have hPm_big : 1300 ≤ PropSum m :=
      le_trans hP_big (propSum_mono_dvd hm_pos (dvd_mul_right m0 (p ^ k)))
    set k0 := m0.factorization p
    set u0 := m0 / p ^ k0
    have hk0_pos : 1 ≤ k0 := Nat.Prime.factorization_pos_of_dvd hp hm0.ne' hp_dvd
    have hm0_eq : m0 = p ^ k0 * u0 := by
      have hdvd : p ^ k0 ∣ m0 := Nat.ordProj_dvd m0 p
      exact (Nat.mul_div_cancel' hdvd).symm
    have hpu0 : ¬ p ∣ u0 := by
      intro hdvd
      have : p ^ (k0 + 1) ∣ m0 := by
        rw [hm0_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ k0) hdvd
      have hle := (hp.pow_dvd_iff_le_factorization hm0.ne').mp this
      omega
    have hm_eq : m = p ^ (k0 + k) * u0 := by
      change m0 * p ^ k = p ^ (k0 + k) * u0
      rw [hm0_eq, pow_add]; ring
    have heq_succ : m0 * p ^ (k + 1) = m * p := by
      change m0 * p ^ (k + 1) = (m0 * p ^ k) * p
      rw [pow_succ]; ring
    rw [heq_succ]
    exact propCovers_mul_prime hp hp_lo hp_hi hm_pos h75m (by omega) hm_eq hpu0 hPm_big ih hcov_u0

lemma lift_four_primes {p3 p4 p5 p6 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h17 : 17 ≤ p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h61 : p6 ≤ 61)
    (hcov : checkSupportCov p3 p4 p5 p6 = true)
    (a3 a4 a5 a6 : ℕ) :
    PropCovers (75 * p3 * p4 * p5 * p6 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) 18 := by
  unfold checkSupportCov at hcov
  simp only [Bool.and_eq_true] at hcov
  rcases hcov with ⟨⟨⟨⟨hB0, hU3⟩, hU4⟩, hU5⟩, hU6⟩
  have hp3_pos : 0 < p3 := hp3.pos
  have hp4_pos : 0 < p4 := hp4.pos
  have hp5_pos : 0 < p5 := hp5.pos
  have hp6_pos : 0 < p6 := hp6.pos
  set b0 := 75 * p3 * p4 * p5 * p6
  have hb0_pos : 0 < b0 := by positivity
  -- Compute PropSum b0 = 124 * (p3+1)*(p4+1)*(p5+1)*(p6+1) - b0
  have hcop3_5 : Nat.Coprime 3 25 := by decide
  have hcop75_p : ∀ q, q.Prime → 17 ≤ q → Nat.Coprime 75 q := by
    intro q hq hq17
    have h3q : Nat.Coprime 3 q := (Nat.coprime_primes (by decide) hq).mpr (by omega)
    have h5q : Nat.Coprime 5 q := (Nat.coprime_primes (by decide) hq).mpr (by omega)
    have : 75 = 3 * 5 ^ 2 := by norm_num
    rw [this]; exact h3q.mul_left (h5q.pow_left 2)
  have hsig_b0 : sigma 1 b0 = 124 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
    have c1 : Nat.Coprime (75 * p3 * p4 * p5) p6 := by
      refine ((hcop75_p p6 hp6 (by omega)).mul_left ?_).mul_left ?_ |>.mul_left ?_
      · exact (Nat.coprime_primes hp3 hp6).mpr (by omega)
      · exact (Nat.coprime_primes hp4 hp6).mpr (by omega)
      · exact (Nat.coprime_primes hp5 hp6).mpr (by omega)
    have c2 : Nat.Coprime (75 * p3 * p4) p5 := by
      refine ((hcop75_p p5 hp5 (by omega)).mul_left ?_).mul_left ?_
      · exact (Nat.coprime_primes hp3 hp5).mpr (by omega)
      · exact (Nat.coprime_primes hp4 hp5).mpr (by omega)
    have c3 : Nat.Coprime (75 * p3) p4 := by
      refine (hcop75_p p4 hp4 (by omega)).mul_left ?_
      exact (Nat.coprime_primes hp3 hp4).mpr (by omega)
    have c4 : Nat.Coprime 75 p3 := hcop75_p p3 hp3 h17
    have h75s : sigma 1 75 = 124 := by decide
    have hsp : ∀ q, q.Prime → sigma 1 q = q + 1 := fun q hq => by
      simpa [pow_one, Finset.sum_range_succ, add_comm] using sigma_apply_prime_pow (k := 1) (i := 1) hq
    show sigma 1 (75 * p3 * p4 * p5 * p6) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime c1,
        isMultiplicative_sigma.map_mul_of_coprime c2,
        isMultiplicative_sigma.map_mul_of_coprime c3,
        isMultiplicative_sigma.map_mul_of_coprime c4,
        h75s, hsp p3 hp3, hsp p4 hp4, hsp p5 hp5, hsp p6 hp6]
  have hPb0 : PropSum b0 = 124 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) - b0 := by
    have := sigma_eq_propSum_add b0; omega
  have hcov_b0 : PropCovers b0 18 := by
    intro y hy1 hy2
    rw [hPb0] at hy2
    exact checkB0_sound p3 p4 p5 p6 hB0 y hy1 hy2
  have hPb0_big : 1300 ≤ PropSum b0 := by
    have h75b : 75 ∣ b0 := ⟨p3 * p4 * p5 * p6, by ring⟩
    have hge := sigma_ge_75 hb0_pos h75b
    have hadd := sigma_eq_propSum_add b0
    have hb0_ge : 75 * 17 * 18 * 19 * 20 ≤ b0 := by
      show 75 * 17 * 18 * 19 * 20 ≤ 75 * p3 * p4 * p5 * p6; gcongr <;> omega
    omega
  -- Helper: if u0 | u and u > 0, then u0.divisors ⊆ u.divisors
  have div_sub : ∀ {u0 u : ℕ}, u ≠ 0 → u0 ∣ u → u0.divisors ⊆ u.divisors := by
    intro u0 u hu hdvd d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨hd.1.trans hdvd, hu⟩
  -- Step 1: lift p3
  have hcov1 : PropCovers (b0 * p3 ^ a3) 18 := by
    apply lift_one_prime hp3 (by omega) (by omega) hb0_pos
      ⟨p3 * p4 * p5 * p6, by ring⟩ ⟨75 * p4 * p5 * p6, by ring⟩ hPb0_big hcov_b0
    intro r hr1 hr2
    have h3_u : 75 * p4 * p5 * p6 ∣ b0 / p3 ^ (b0.factorization p3) := by
      have hcop : Nat.Coprime p3 (75 * p4 * p5 * p6) := by
        refine (hcop75_p p3 hp3 h17).symm.mul_right ?_ |>.mul_right ?_ |>.mul_right ?_
        · exact (Nat.coprime_primes hp3 hp4).mpr (by omega)
        · exact (Nat.coprime_primes hp3 hp5).mpr (by omega)
        · exact (Nat.coprime_primes hp3 hp6).mpr (by omega)
      have hb0_eq : b0 = p3 * (75 * p4 * p5 * p6) := by ring
      have hfp : b0.factorization p3 = 1 := by
        rw [hb0_eq, Nat.factorization_mul hp3.ne_zero (by positivity)]
        simp [hp3.factorization_self, Nat.factorization_eq_zero_of_not_dvd (hp3.coprime_iff_not_dvd.mp hcop)]
      rw [hfp, pow_one, hb0_eq, Nat.mul_div_cancel_left _ hp3.pos]
    have hu_ne : b0 / p3 ^ (b0.factorization p3) ≠ 0 := by
      have hdvd : p3 ^ (b0.factorization p3) ∣ b0 := Nat.ordProj_dvd b0 p3
      exact (Nat.div_pos (Nat.le_of_dvd hb0_pos hdvd) (Nat.pow_pos hp3.pos)).ne'
    exact subsetSum_mono (div_sub hu_ne h3_u) (checkU0_sound p4 p5 p6 (by positivity) hU3 r hr1 hr2)
  -- Step 2: lift p4
  set m1 := b0 * p3 ^ a3
  have hm1_pos : 0 < m1 := Nat.mul_pos hb0_pos (Nat.pow_pos hp3.pos)
  have hcov2 : PropCovers (m1 * p4 ^ a4) 18 := by
    apply lift_one_prime hp4 (by omega) (by omega) hm1_pos
      ⟨p3 * p4 * p5 * p6 * p3 ^ a3, by change b0 * p3 ^ a3 = _; ring⟩
      ⟨75 * p3 * p5 * p6 * p3 ^ a3, by change b0 * p3 ^ a3 = _; ring⟩
      (le_trans hPb0_big (propSum_mono_dvd hm1_pos (dvd_mul_right b0 _))) hcov1
    intro r hr1 hr2
    have h4_u : 75 * p3 * p5 * p6 ∣ m1 / p4 ^ (m1.factorization p4) := by
      have hcop : Nat.Coprime p4 (75 * p3 * p5 * p6 * p3 ^ a3) := by
        refine (((hcop75_p p4 hp4 (by omega)).symm.mul_right
          ((Nat.coprime_primes hp4 hp3).mpr (by omega))).mul_right
          ((Nat.coprime_primes hp4 hp5).mpr (by omega))).mul_right
          ((Nat.coprime_primes hp4 hp6).mpr (by omega)) |>.mul_right
          (((Nat.coprime_primes hp4 hp3).mpr (by omega)).pow_right a3)
      have hm1_eq : m1 = p4 * (75 * p3 * p5 * p6 * p3 ^ a3) := by change b0 * p3 ^ a3 = _; ring
      have hfp : m1.factorization p4 = 1 := by
        rw [hm1_eq, Nat.factorization_mul hp4.ne_zero (by positivity)]
        simp [hp4.factorization_self, Nat.factorization_eq_zero_of_not_dvd (hp4.coprime_iff_not_dvd.mp hcop)]
      rw [hfp, pow_one, hm1_eq, Nat.mul_div_cancel_left _ hp4.pos]
      exact dvd_mul_right _ _
    have hu_ne : m1 / p4 ^ (m1.factorization p4) ≠ 0 := by
      have hdvd : p4 ^ (m1.factorization p4) ∣ m1 := Nat.ordProj_dvd m1 p4
      exact (Nat.div_pos (Nat.le_of_dvd hm1_pos hdvd) (Nat.pow_pos hp4.pos)).ne'
    exact subsetSum_mono (div_sub hu_ne h4_u) (checkU0_sound p3 p5 p6 (by positivity) hU4 r hr1 hr2)
  -- Step 3: lift p5
  set m2 := m1 * p4 ^ a4
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hp4.pos)
  have hcov3 : PropCovers (m2 * p5 ^ a5) 18 := by
    apply lift_one_prime hp5 (by omega) (by omega) hm2_pos
      ⟨p3 * p4 * p5 * p6 * p3 ^ a3 * p4 ^ a4, by change b0 * p3 ^ a3 * p4 ^ a4 = _; ring⟩
      ⟨75 * p3 * p4 * p6 * p3 ^ a3 * p4 ^ a4, by change b0 * p3 ^ a3 * p4 ^ a4 = _; ring⟩
      (le_trans hPb0_big (propSum_mono_dvd hm2_pos ⟨p3 ^ a3 * p4 ^ a4, by change b0 * p3 ^ a3 * p4 ^ a4 = _; ring⟩))
      hcov2
    intro r hr1 hr2
    have h5_u : 75 * p3 * p4 * p6 ∣ m2 / p5 ^ (m2.factorization p5) := by
      have hcop : Nat.Coprime p5 (75 * p3 * p4 * p6 * p3 ^ a3 * p4 ^ a4) := by
        refine (((((hcop75_p p5 hp5 (by omega)).symm.mul_right
          ((Nat.coprime_primes hp5 hp3).mpr (by omega))).mul_right
          ((Nat.coprime_primes hp5 hp4).mpr (by omega))).mul_right
          ((Nat.coprime_primes hp5 hp6).mpr (by omega))).mul_right
          (((Nat.coprime_primes hp5 hp3).mpr (by omega)).pow_right a3)).mul_right
          (((Nat.coprime_primes hp5 hp4).mpr (by omega)).pow_right a4)
      have hm2_eq : m2 = p5 * (75 * p3 * p4 * p6 * p3 ^ a3 * p4 ^ a4) := by
        change b0 * p3 ^ a3 * p4 ^ a4 = _; ring
      have hfp : m2.factorization p5 = 1 := by
        rw [hm2_eq, Nat.factorization_mul hp5.ne_zero (by positivity)]
        simp [hp5.factorization_self, Nat.factorization_eq_zero_of_not_dvd (hp5.coprime_iff_not_dvd.mp hcop)]
      rw [hfp, pow_one, hm2_eq, Nat.mul_div_cancel_left _ hp5.pos]
      exact ⟨p3 ^ a3 * p4 ^ a4, by ring⟩
    have hu_ne : m2 / p5 ^ (m2.factorization p5) ≠ 0 := by
      have hdvd : p5 ^ (m2.factorization p5) ∣ m2 := Nat.ordProj_dvd m2 p5
      exact (Nat.div_pos (Nat.le_of_dvd hm2_pos hdvd) (Nat.pow_pos hp5.pos)).ne'
    exact subsetSum_mono (div_sub hu_ne h5_u) (checkU0_sound p3 p4 p6 (by positivity) hU5 r hr1 hr2)
  -- Step 4: lift p6
  set m3 := m2 * p5 ^ a5
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hp5.pos)
  apply lift_one_prime hp6 (by omega) (by omega) hm3_pos
    ⟨p3 * p4 * p5 * p6 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by change b0 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 = _; ring⟩
    ⟨75 * p3 * p4 * p5 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by change b0 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 = _; ring⟩
    (le_trans hPb0_big (propSum_mono_dvd hm3_pos ⟨p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by change b0 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 = _; ring⟩))
    hcov3
  intro r hr1 hr2
  have h6_u : 75 * p3 * p4 * p5 ∣ m3 / p6 ^ (m3.factorization p6) := by
    have hcop : Nat.Coprime p6 (75 * p3 * p4 * p5 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
      refine ((((((hcop75_p p6 hp6 (by omega)).symm.mul_right
        ((Nat.coprime_primes hp6 hp3).mpr (by omega))).mul_right
        ((Nat.coprime_primes hp6 hp4).mpr (by omega))).mul_right
        ((Nat.coprime_primes hp6 hp5).mpr (by omega))).mul_right
        (((Nat.coprime_primes hp6 hp3).mpr (by omega)).pow_right a3)).mul_right
        (((Nat.coprime_primes hp6 hp4).mpr (by omega)).pow_right a4)).mul_right
        (((Nat.coprime_primes hp6 hp5).mpr (by omega)).pow_right a5)
    have hm3_eq : m3 = p6 * (75 * p3 * p4 * p5 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
      change b0 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 = _; ring
    have hfp : m3.factorization p6 = 1 := by
      rw [hm3_eq, Nat.factorization_mul hp6.ne_zero (by positivity)]
      simp [hp6.factorization_self, Nat.factorization_eq_zero_of_not_dvd (hp6.coprime_iff_not_dvd.mp hcop)]
    rw [hfp, pow_one, hm3_eq, Nat.mul_div_cancel_left _ hp6.pos]
    exact ⟨p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
  have hu_ne : m3 / p6 ^ (m3.factorization p6) ≠ 0 := by
    have hdvd : p6 ^ (m3.factorization p6) ∣ m3 := Nat.ordProj_dvd m3 p6
    exact (Nat.div_pos (Nat.le_of_dvd hm3_pos hdvd) (Nat.pow_pos hp6.pos)).ne'
  exact subsetSum_mono (div_sub hu_ne h6_u) (checkU0_sound p3 p4 p5 (by positivity) hU6 r hr1 hr2)

lemma four_sorted_of_card_four (S : Finset ℕ) (hcard : S.card = 4) :
    ∃ p3 p4 p5 p6 : ℕ, p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ S = {p3, p4, p5, p6} := by
  have hlen : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hcard]
  have hsorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  match hl : S.sort (· ≤ ·) with
  | [p3, p4, p5, p6] =>
    rw [hl] at hsorted hnd
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨p3, p4, p5, p6, by omega, by omega, by omega, ?_⟩
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hl]
    simp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen

lemma checkLeaf_contradiction (b q sb : ℕ)
    (hsig_lt_2b : sb < 2 * b)
    (hgcd_lt_18 : Nat.gcd sb (2 * b) < 18)
    (hE_pos : (0 : ℤ) < (sb : ℤ) * ((q : ℤ) + 1) - 2 * ((b : ℤ) * (q : ℤ)))
    (hE_lt_18 : (sb : ℤ) * ((q : ℤ) + 1) - 2 * ((b : ℤ) * (q : ℤ)) < 18)
    (hleaf_ok : checkLeaf b sb = true) : False := by
  unfold checkLeaf at hleaf_ok
  have hcond : (sb < 2 * b && Nat.gcd sb (2 * b) < 18) = true := by
    simp [hsig_lt_2b, hgcd_lt_18]
  rw [if_pos hcond] at hleaf_ok
  set D := 2 * b - sb
  have hD_pos : 0 < D := by omega
  have hE_nat : (sb : ℤ) * ((q : ℤ) + 1) - 2 * ((b : ℤ) * (q : ℤ)) =
      (sb : ℤ) - (q : ℤ) * (D : ℤ) := by
    have hD_cast : (D : ℤ) = 2 * (b : ℤ) - (sb : ℤ) := by omega
    rw [hD_cast]; ring
  set Enat := ((sb : ℤ) * ((q : ℤ) + 1) - 2 * ((b : ℤ) * (q : ℤ))).toNat
  have hEnat_cast : (Enat : ℤ) = (sb : ℤ) * ((q : ℤ) + 1) - 2 * ((b : ℤ) * (q : ℤ)) :=
    Int.toNat_of_nonneg (by omega)
  have hEnat_pos : 0 < Enat := by omega
  have hEnat_lt_18 : Enat < 18 := by omega
  have hEnat_eq : sb = Enat + q * D := by
    have : (sb : ℤ) = (Enat : ℤ) + (q : ℤ) * (D : ℤ) := by linarith
    exact_mod_cast this
  have hmod_eq : sb % D = Enat % D := by
    rw [hEnat_eq, Nat.add_mul_mod_self_right]
  simp only [decide_eq_true_eq] at hleaf_ok
  by_cases hrem0 : sb % D = 0
  · simp only [hrem0, beq_self_eq_true, ↓reduceIte] at hleaf_ok
    have hD_dvd_E : D ∣ Enat := Nat.dvd_of_mod_eq_zero (by rw [← hmod_eq, hrem0])
    have hD_le_E : D ≤ Enat := Nat.le_of_dvd hEnat_pos hD_dvd_E
    omega
  · have hbeq : (sb % D == 0) = false := beq_false_of_ne hrem0
    rw [hbeq] at hleaf_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hleaf_ok
    have hle : Enat % D ≤ Enat := Nat.mod_le Enat D
    omega

end H3Proof

open Finset ArithmeticFunction H3Proof

set_option maxHeartbeats 1600000 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro b q hv3_le h5_dvd hv5 hcard7 h7 h11 h13 hb1 hq hq3 hcop hq_gt
  dsimp only
  intro hn_lt hn_odd hn_ab hdef h3_dvd_n _ hnot_E hG_dvd hE_pos hLG
  exfalso
  have hb0 : b ≠ 0 := by omega
  have hb_pos : 0 < b := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  -- Step 1: Deduce 3 | b, v3(b) = 1, and extract the 4 primes 17 <= p3 < p4 < p5 < p6 < q
  have h5_mem : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5_dvd, hb0⟩
  have h5_lt_q : 5 < q := hq_gt 5 h5_mem
  have h3_dvd_b : 3 ∣ b := by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3_dvd_n with h3b | h3q
    · exact h3b
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h3q; omega
  have hv3 : b.factorization 3 = 1 := by
    have hge := Nat.Prime.factorization_pos_of_dvd (by decide) hb0 h3_dvd_b
    omega
  have h3_mem : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd_b, hb0⟩
  have hq_not_mem : q ∉ b.primeFactors := by
    intro hmem
    have hqb := (Nat.mem_primeFactors.mp hmem).2.1
    have := hq.coprime_iff_not_dvd.mp hcop.symm
    exact this hqb
  have hpf_mul : (b * q).primeFactors = insert q b.primeFactors := by
    rw [Nat.primeFactors_mul hb0 hq0, hq.primeFactors, Finset.union_comm, Finset.singleton_union]
  have hb_card : b.primeFactors.card = 6 := by
    rw [hpf_mul, Finset.card_insert_of_notMem hq_not_mem] at hcard7
    omega
  set S := b.primeFactors \ {3, 5}
  have h35_sub : ({3, 5} : Finset ℕ) ⊆ b.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS_card : S.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h35_sub, hb_card, Finset.card_pair (by omega : (3 : ℕ) ≠ 5)]
  rcases four_sorted_of_card_four S hS_card with ⟨p3, p4, p5, p6, h34, h45, h56, hS_eq⟩
  have hpf_eq : b.primeFactors = {3, 5, p3, p4, p5, p6} := by
    have hu : b.primeFactors = {3, 5} ∪ S := (Finset.union_sdiff_of_subset h35_sub).symm
    rw [hu, hS_eq]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmem_S : ∀ p ∈ ({p3, p4, p5, p6} : Finset ℕ), p ∈ b.primeFactors ∧ p ≠ 3 ∧ p ≠ 5 := by
    intro p hp
    have : p ∈ S := by rw [hS_eq]; exact hp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
    exact ⟨this.1, fun h => this.2 (Or.inl h), fun h => this.2 (Or.inr h)⟩
  have hb_odd : Odd b := (Nat.odd_mul.mp hn_odd).1
  have hq_odd : Odd q := (Nat.odd_mul.mp hn_odd).2
  have hnot2_b : ¬ 2 ∣ b := by
    intro h2; rcases hb_odd with ⟨k, hk⟩; omega
  have hprime_info : ∀ p ∈ ({p3, p4, p5, p6} : Finset ℕ), p.Prime ∧ p ∣ b ∧ 17 ≤ p ∧ p < q := by
    intro p hp
    rcases hmem_S p hp with ⟨hpf, hne3, hne5⟩
    rcases Nat.mem_primeFactors.mp hpf with ⟨hpr, hdvd, _⟩
    have h17 : 17 ≤ p := prime_ge_17_of_not_small hpr
      (fun h => hnot2_b (h ▸ hdvd)) hne3 hne5
      (fun h => h7 (h ▸ hdvd)) (fun h => h11 (h ▸ hdvd)) (fun h => h13 (h ▸ hdvd))
    exact ⟨hpr, hdvd, h17, hq_gt p hpf⟩
  rcases hprime_info p3 (by simp) with ⟨hp3, h3d, h17, _⟩
  rcases hprime_info p4 (by simp) with ⟨hp4, h4d, _, _⟩
  rcases hprime_info p5 (by simp) with ⟨hp5, h5d, _, _⟩
  rcases hprime_info p6 (by simp) with ⟨hp6, h6d, _, h6q⟩
  -- Express b and sigma 1 b in terms of prime powers
  set e3 := b.factorization p3
  set e4 := b.factorization p4
  set e5 := b.factorization p5
  set e6 := b.factorization p6
  have he3 : 1 ≤ e3 := Nat.Prime.factorization_pos_of_dvd hp3 hb0 h3d
  have he4 : 1 ≤ e4 := Nat.Prime.factorization_pos_of_dvd hp4 hb0 h4d
  have he5 : 1 ≤ e5 := Nat.Prime.factorization_pos_of_dvd hp5 hb0 h5d
  have he6 : 1 ≤ e6 := Nat.Prime.factorization_pos_of_dvd hp6 hb0 h6d
  have hb_prod : b = 75 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * p6 ^ e6))) := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hfac
    rw [Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_singleton] at hfac
    rw [hv3, hv5] at hfac
    change 3 ^ 1 * (5 ^ 2 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * p6 ^ e6)))) = b at hfac
    linarith
  have hcop_all : ∀ a c, a.Prime → c.Prime → a ≠ c → ∀ u v, Nat.Coprime (a ^ u) (c ^ v) :=
    fun a c ha hc hne u v => ((Nat.coprime_primes ha hc).mpr hne).pow u v
  have hcop75_pow : ∀ p, p.Prime → 17 ≤ p → ∀ e, Nat.Coprime 75 (p ^ e) := by
    intro p hp hp17 e
    have : 75 = 3 ^ 1 * 5 ^ 2 := by norm_num
    rw [this]
    exact (hcop_all 3 p (by decide) hp (by omega) 1 e).mul_left
      (hcop_all 5 p (by decide) hp (by omega) 2 e)
  have hsig_b : sigma 1 b = 124 * (sigma 1 (p3 ^ e3) * (sigma 1 (p4 ^ e4) *
      (sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6)))) := by
    have c6 : Nat.Coprime (p5 ^ e5) (p6 ^ e6) := hcop_all p5 p6 hp5 hp6 (by omega) e5 e6
    have c5 : Nat.Coprime (p4 ^ e4) (p5 ^ e5 * p6 ^ e6) :=
      (hcop_all p4 p5 hp4 hp5 (by omega) e4 e5).mul_right (hcop_all p4 p6 hp4 hp6 (by omega) e4 e6)
    have c4 : Nat.Coprime (p3 ^ e3) (p4 ^ e4 * (p5 ^ e5 * p6 ^ e6)) :=
      (hcop_all p3 p4 hp3 hp4 (by omega) e3 e4).mul_right
        ((hcop_all p3 p5 hp3 hp5 (by omega) e3 e5).mul_right
          (hcop_all p3 p6 hp3 hp6 (by omega) e3 e6))
    have c3 : Nat.Coprime 75 (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * p6 ^ e6))) :=
      (hcop75_pow p3 hp3 h17 e3).mul_right
        ((hcop75_pow p4 hp4 (by omega) e4).mul_right
          ((hcop75_pow p5 hp5 (by omega) e5).mul_right (hcop75_pow p6 hp6 (by omega) e6)))
    have h75s : sigma 1 75 = 124 := by decide
    rw [hb_prod,
        isMultiplicative_sigma.map_mul_of_coprime c3,
        isMultiplicative_sigma.map_mul_of_coprime c4,
        isMultiplicative_sigma.map_mul_of_coprime c5,
        isMultiplicative_sigma.map_mul_of_coprime c6,
        h75s]
  have hsig_bq : sigma 1 (b * q) = sigma 1 b * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hsq : sigma 1 q = q + 1 := by
      simpa [pow_one, Finset.sum_range_succ, add_comm] using sigma_apply_prime_pow (k := 1) (i := 1) hq
    rw [hsq]
  -- Limiting abundancy inequality -> one of the 19 supports
  have h2bq_lt : 2 * (b * q) < sigma 1 (b * q) := by omega
  have h_ab : 75 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (q - 1) <
              62 * p3 * p4 * p5 * p6 * q := by
    have s3 := sigma_prime_pow_mul_pred_lt p3 e3 hp3
    have s4 := sigma_prime_pow_mul_pred_lt p4 e4 hp4
    have s5 := sigma_prime_pow_mul_pred_lt p5 e5 hp5
    have s6 := sigma_prime_pow_mul_pred_lt p6 e6 hp6
    have sq : (q - 1) * (q + 1) < q * q := by
      have hq1 : 1 ≤ q := hq.one_lt.le
      have h1 : (q - 1) * (q + 1) + 1 = q * q := by
        calc (q - 1) * (q + 1) + 1 = (q - 1) * q + (q - 1) + 1 := by ring
          _ = (q - 1) * q + q := by omega
          _ = (q - 1 + 1) * q := by ring
          _ = q * q := by rw [Nat.sub_add_cancel hq1]
      omega
    have hPpos : 0 < p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * q := by positivity
    have hmul :
        2 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * q) *
          (75 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (q - 1)) <
        2 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * q) *
          (62 * p3 * p4 * p5 * p6 * q) := by
      calc 2 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * q) *
             (75 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (q - 1))
          = (2 * (b * q)) * ((p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (q - 1)) := by
              rw [hb_prod]; ring
        _ < sigma 1 (b * q) * ((p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (q - 1)) :=
              Nat.mul_lt_mul_of_pos_right h2bq_lt (by
                have h3 : 0 < p3 - 1 := by have := hp3.two_le; omega
                have h4 : 0 < p4 - 1 := by have := hp4.two_le; omega
                have h5 : 0 < p5 - 1 := by have := hp5.two_le; omega
                have h6 : 0 < p6 - 1 := by have := hp6.two_le; omega
                have hq' : 0 < q - 1 := by have := hq.two_le; omega
                positivity)
        _ = 124 * ((p3 - 1) * sigma 1 (p3 ^ e3)) * ((p4 - 1) * sigma 1 (p4 ^ e4)) *
              ((p5 - 1) * sigma 1 (p5 ^ e5)) * ((p6 - 1) * sigma 1 (p6 ^ e6)) *
              ((q - 1) * (q + 1)) := by
              rw [hsig_bq, hsig_b]; ring
        _ < 124 * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) * (p5 * p5 ^ e5) * (p6 * p6 ^ e6) * (q * q) := by
              gcongr
        _ = 2 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * q) * (62 * p3 * p4 * p5 * p6 * q) := by
              ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  rcases classify_support_19 p3 p4 p5 p6 q hp3 hp4 hp5 hp6 hq h17 h34 h45 h56 h6q h_ab with
    ⟨hsupp_mem, hqmin_le⟩
  have hcov_supp : checkSupportCov p3 p4 p5 p6 = true :=
    (List.all_eq_true.mp all_supports_cov) (p3, p4, p5, p6, nextPrime p6) hsupp_mem
  have hp6_le_61 : p6 ≤ 61 := by
    have hall : supports19.all (fun t => t.2.2.2.1 ≤ 61) = true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp hall) _ hsupp_mem)
  -- Step 2 & 3: Prove PropCovers b 18 via lift_four_primes
  have hb_lift_eq : b = 75 * p3 * p4 * p5 * p6 *
      p3 ^ (e3 - 1) * p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ (e6 - 1) := by
    rw [hb_prod]
    have hp3e : p3 * p3 ^ (e3 - 1) = p3 ^ e3 := by
      rw [← pow_succ', Nat.sub_add_cancel he3]
    have hp4e : p4 * p4 ^ (e4 - 1) = p4 ^ e4 := by
      rw [← pow_succ', Nat.sub_add_cancel he4]
    have hp5e : p5 * p5 ^ (e5 - 1) = p5 ^ e5 := by
      rw [← pow_succ', Nat.sub_add_cancel he5]
    have hp6e : p6 * p6 ^ (e6 - 1) = p6 ^ e6 := by
      rw [← pow_succ', Nat.sub_add_cancel he6]
    calc 75 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * p6 ^ e6)))
        = 75 * ((p3 * p3 ^ (e3 - 1)) * ((p4 * p4 ^ (e4 - 1)) *
            ((p5 * p5 ^ (e5 - 1)) * (p6 * p6 ^ (e6 - 1))))) := by
            rw [hp3e, hp4e, hp5e, hp6e]
      _ = 75 * p3 * p4 * p5 * p6 *
            p3 ^ (e3 - 1) * p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ (e6 - 1) := by ring
  have hcov_b : PropCovers b 18 := by
    rw [hb_lift_eq]
    exact lift_four_primes hp3 hp4 hp5 hp6 h17 h34 h45 h56 hp6_le_61 hcov_supp
      (e3 - 1) (e4 - 1) (e5 - 1) (e6 - 1)
  -- Step 4: Apply L = 18, g = 18 hypothesis in H3 to get E < 18 and G < 18
  have hPb_ge : 7000 ≤ PropSum b := by
    have h75b : 75 ∣ b := ⟨p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * p6 ^ e6)), hb_prod⟩
    have hge := sigma_ge_75 hb_pos h75b
    have hadd := sigma_eq_propSum_add b
    have hb_ge : 75 * 17 * 18 * 19 * 20 ≤ b := by
      rw [hb_lift_eq]
      have h1 : 1 ≤ p3 ^ (e3 - 1) * p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ (e6 - 1) :=
        Nat.succ_le_of_lt (by have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; positivity)
      have h2 : 75 * 17 * 18 * 19 * 20 ≤ 75 * p3 * p4 * p5 * p6 := by gcongr <;> omega
      calc 75 * 17 * 18 * 19 * 20 ≤ (75 * p3 * p4 * p5 * p6) * 1 := by omega
        _ ≤ (75 * p3 * p4 * p5 * p6) * (p3 ^ (e3 - 1) * p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ (e6 - 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = 75 * p3 * p4 * p5 * p6 * p3 ^ (e3 - 1) * p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ (e6 - 1) := by
            ring
    omega
  have hb_def : b.Deficient := by
    apply hdef b
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_mul_right b q, lt_mul_of_one_lt_right hb_pos hq.one_lt⟩
  have hPb_lt_b : PropSum b < b := by
    simpa [Nat.Deficient, PropSum] using hb_def
  have h4_dvd_sigb : 4 ∣ sigma 1 b := by
    rw [hsig_b]
    exact ⟨31 * (sigma 1 (p3 ^ e3) * (sigma 1 (p4 ^ e4) * (sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6)))), by ring⟩
  have h2_le_b_sub_P : 2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ) := by
    have hP_cast : (∑ d ∈ b.properDivisors, (d : ℤ)) = (PropSum b : ℤ) := by
      simp [PropSum]
    rw [hP_cast]
    have hsig_add := sigma_eq_propSum_add b
    rcases h4_dvd_sigb with ⟨k, hk⟩
    rcases hb_odd with ⟨m, hm⟩
    omega
  have hR_of_nat : ∀ y : ℕ, SubsetSum b.properDivisors y →
      ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = (y : ℤ) := by
    intro y ⟨s, hs, hsum⟩
    exact ⟨s, hs, by rw [← Nat.cast_sum, hsum]⟩
  have hR_cov : ∀ y : ℤ, 18 ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - 18 →
      ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = y := by
    intro y hy1 hy2
    have hP_cast : (∑ d ∈ b.properDivisors, (d : ℤ)) = (PropSum b : ℤ) := by simp [PropSum]
    rw [hP_cast] at hy2
    have hy_nat := hcov_b y.toNat (by omega) (by omega)
    have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
    rw [← hy_eq]
    exact hR_of_nat y.toNat hy_nat
  have hR_gap : ∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ b.properDivisors, (d : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ k - 18 < i ∧ i ≤ k := by
    intro k hk1 hk2
    have hP_cast : (∑ d ∈ b.properDivisors, (d : ℤ)) = (PropSum b : ℤ) := by simp [PropSum]
    rw [hP_cast] at hk2
    by_cases h1 : k < 18
    · exact ⟨0, ⟨∅, Finset.empty_subset _, by simp⟩, by omega, by omega⟩
    · by_cases h2 : k ≤ (PropSum b : ℤ) - 18
      · exact ⟨k, hR_cov k (by omega) (by rw [hP_cast]; exact h2), by omega, le_rfl⟩
      · exact ⟨(PropSum b : ℤ) - 18,
          hR_cov ((PropSum b : ℤ) - 18) (by omega) (by rw [hP_cast]), by omega, by omega⟩
  have hP_cast : (∑ d ∈ b.properDivisors, (d : ℤ)) = (PropSum b : ℤ) := by simp [PropSum]
  have ⟨hE_lt_18, hG_lt_18⟩ := hLG 18 18 (by omega) (by omega)
    (by rw [hP_cast]; omega) h2_le_b_sub_P hR_cov hR_gap
  -- Step 5a: Eliminate 31 | b
  have h31_dvd_sigb : 31 ∣ sigma 1 b := by
    rw [hsig_b]
    exact ⟨4 * (sigma 1 (p3 ^ e3) * (sigma 1 (p4 ^ e4) * (sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6)))), by ring⟩
  have hnot31_b : ¬ 31 ∣ b := by
    intro h31b
    have h31_gcd : 31 ∣ Nat.gcd (sigma 1 b) (2 * b) :=
      Nat.dvd_gcd h31_dvd_sigb (dvd_mul_of_dvd_right h31b 2)
    have hgcd_pos : 0 < Nat.gcd (sigma 1 b) (2 * b) :=
      Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (by decide) hb_pos)
    have hle := Nat.le_of_dvd hgcd_pos h31_gcd
    omega
  have hne31_3 : p3 ≠ 31 := fun h => hnot31_b (h ▸ h3d)
  have hne31_4 : p4 ≠ 31 := fun h => hnot31_b (h ▸ h4d)
  have hne31_5 : p5 ≠ 31 := fun h => hnot31_b (h ▸ h5d)
  have hne31_6 : p6 ≠ 31 := fun h => hnot31_b (h ▸ h6d)
  -- Step 5b: Eliminate 3 | sigma 1 b
  have hnot3_sigb : ¬ 3 ∣ sigma 1 b := by
    intro h3sig
    have h3_gcd : 3 ∣ Nat.gcd (sigma 1 b) (2 * b) :=
      Nat.dvd_gcd h3sig (dvd_mul_of_dvd_right h3_dvd_b 2)
    have h3_dvd_E : (3 : ℤ) ∣ ((sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) :=
      (Int.natCast_dvd_natCast.mpr h3_gcd).trans hG_dvd
    -- E ≡ 2 (mod 4)
    have hE_mod4 : ((sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) % 4 = 2 := by
      rw [hsig_bq]
      rcases h4_dvd_sigb with ⟨k, hk⟩
      rcases hb_odd with ⟨mb, hmb⟩
      rcases hq_odd with ⟨mq, hmq⟩
      rw [hk, hmb, hmq]
      have h4eq : ((4 * k * (2 * mq + 1 + 1) : ℕ) : ℤ) - 2 * (((2 * mb + 1) * (2 * mq + 1) : ℕ) : ℤ) =
          4 * ((k : ℤ) * (2 * (mq : ℤ) + 2) - 2 * (mb : ℤ) * (mq : ℤ) - (mb : ℤ) - (mq : ℤ)) - 2 := by
        push_cast; ring
      rw [h4eq]
      omega
    have hE_eq_6 : (sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ) = 6 := by
      rcases h3_dvd_E with ⟨t, ht⟩
      omega
    apply hnot_E
    refine ⟨{1, 5}, ?_, ?_⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      rcases hd with rfl | rfl
      · exact ⟨one_dvd b, hb0⟩
      · exact ⟨h5_dvd, hb0⟩
    · rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 5), hE_eq_6]
      norm_num
  have hnot3_p3 : ¬ 3 ∣ sigma 1 (p3 ^ e3) := fun h => hnot3_sigb (by
    rw [hsig_b]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  have hnot3_p4 : ¬ 3 ∣ sigma 1 (p4 ^ e4) := fun h => hnot3_sigb (by
    rw [hsig_b]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _) _)
  have hnot3_p5 : ¬ 3 ∣ sigma 1 (p5 ^ e5) := fun h => hnot3_sigb (by
    rw [hsig_b]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _) _) _)
  have hnot3_p6 : ¬ 3 ∣ sigma 1 (p6 ^ e6) := fun h => hnot3_sigb (by
    rw [hsig_b]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _) _) _)
  -- Step 6: Apply the verified 862-node DFS across the 12 remaining supports
  have hsupp12_mem : (p3, p4, p5, p6, nextPrime p6) ∈ supports12 := by
    unfold supports12
    rw [List.mem_filter]
    refine ⟨hsupp_mem, ?_⟩
    simp [hne31_3, hne31_4, hne31_5, hne31_6]
  have hdfs_ok : dfsPrimes (nextPrime p6) [p3, p4, p5, p6] 75 124 = true :=
    (List.all_eq_true.mp all_dfs_12) _ hsupp12_mem
  have hqmin_gt1 : 1 < nextPrime p6 := by unfold nextPrime; split_ifs <;> omega
  have hleaf := dfsPrimes_sound (nextPrime p6) hqmin_gt1 [p3, p4, p5, p6] [e3, e4, e5, e6] 75 124
    (by omega)
    (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨hp3, h17⟩
        · exact ⟨hp4, by omega⟩
        · exact ⟨hp5, by omega⟩
        · exact ⟨hp6, by omega⟩)
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> assumption)
    (by intro i hi
        match i with
        | 0 => exact hnot3_p3
        | 1 => exact hnot3_p4
        | 2 => exact hnot3_p5
        | 3 => exact hnot3_p6
        | _ + 4 => simp at hi)
  have hbF_eq : 75 * (List.zipWith (· ^ ·) [p3, p4, p5, p6] [e3, e4, e5, e6]).prod = b := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil, mul_one]
    exact hb_prod.symm
  have hsbF_eq : 124 * (List.zipWith (fun p e => sigma 1 (p ^ e)) [p3, p4, p5, p6] [e3, e4, e5, e6]).prod =
      sigma 1 b := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil, mul_one]
    exact hsig_b.symm
  rw [hbF_eq, hsbF_eq] at hleaf
  have hb_qmin_lt : b * nextPrime p6 < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left b hqmin_le) hn_lt
  have hab_qmin : 2 * b * (nextPrime p6 - 1) < sigma 1 b * nextPrime p6 := by
    have h1 : 2 * b * q < sigma 1 b * (q + 1) := by rw [← hsig_bq, mul_assoc]; exact h2bq_lt
    have h2 : (q - 1) * (q + 1) < q * q := by
      have hq1 : 1 ≤ q := hq.one_lt.le
      have hsq : (q - 1) * (q + 1) + 1 = q * q := by
        calc (q - 1) * (q + 1) + 1 = (q - 1) * q + (q - 1) + 1 := by ring
          _ = (q - 1) * q + q := by omega
          _ = (q - 1 + 1) * q := by ring
          _ = q * q := by rw [Nat.sub_add_cancel hq1]
      omega
    have h3 : 2 * b * (q - 1) < sigma 1 b * q := by
      have hmul : q * (2 * b * (q - 1)) < q * (sigma 1 b * q) := by
        calc q * (2 * b * (q - 1)) = (2 * b * q) * (q - 1) := by ring
          _ < (sigma 1 b * (q + 1)) * (q - 1) :=
              Nat.mul_lt_mul_of_pos_right h1 (by have := hq.two_le; omega)
          _ = sigma 1 b * ((q - 1) * (q + 1)) := by ring
          _ < sigma 1 b * (q * q) := by
              have hsb_pos : 0 < sigma 1 b := by omega
              exact Nat.mul_lt_mul_of_pos_left h2 hsb_pos
          _ = q * (sigma 1 b * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hmono := frac_mono hqmin_gt1 hqmin_le
    have hmul2 : q * (2 * b * (nextPrime p6 - 1)) < q * (sigma 1 b * nextPrime p6) := by
      calc q * (2 * b * (nextPrime p6 - 1))
          = 2 * b * (q * (nextPrime p6 - 1)) := by ring
        _ ≤ 2 * b * (nextPrime p6 * (q - 1)) := Nat.mul_le_mul_left _ hmono
        _ = nextPrime p6 * (2 * b * (q - 1)) := by ring
        _ < nextPrime p6 * (sigma 1 b * q) := Nat.mul_lt_mul_of_pos_left h3 (by omega)
        _ = q * (sigma 1 b * nextPrime p6) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul2
  have hleaf_ok := hleaf hb_qmin_lt hab_qmin hdfs_ok
  -- Extract E_min >= 18 from checkLeaf b (sigma 1 b) = true
  have hsig_lt_2b : sigma 1 b < 2 * b := by
    have := sigma_eq_propSum_add b; omega
  have hgcd_lt_18 : Nat.gcd (sigma 1 b) (2 * b) < 18 := by omega
  have hE_rw : (sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ) =
      (sigma 1 b : ℤ) * ((q : ℤ) + 1) - 2 * ((b : ℤ) * (q : ℤ)) := by
    rw [hsig_bq]; push_cast; ring
  exact checkLeaf_contradiction b q (sigma 1 b) hsig_lt_2b hgcd_lt_18
    (hE_rw ▸ hE_pos) (hE_rw ▸ hE_lt_18) hleaf_ok
