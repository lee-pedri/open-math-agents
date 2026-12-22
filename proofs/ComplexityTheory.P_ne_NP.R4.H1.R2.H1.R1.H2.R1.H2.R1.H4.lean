import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H4:
-- Fix the random tape in the circuit without increasing gate count and pull back
-- bit-prediction errors on distinct balanced primes to full factoring errors.
-- Credit: @lee-pedri

namespace OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4

def gateStep (w : List Bool) (p : ℕ × ℕ) : List Bool :=
  w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]

def remapWire (n k : ℕ) (r : Fin k → Bool) (w : ℕ) : ℕ :=
  if h1 : w < n + 4 then w
  else if h2 : w < n + 4 + k then
    if r ⟨w - (n + 4), by omega⟩ then 1 else 0
  else w - k

def specializeCircuit (n k : ℕ) (r : Fin k → Bool) (g : List (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) × ℕ :=
  (g.1.map (fun p => (remapWire n k r p.1, remapWire n k r p.2)), remapWire n k r g.2)

lemma foldl_gateStep_spec (n k : ℕ) (r : Fin k → Bool) (gs : List (ℕ × ℕ)) :
    ∀ (w w' : List Bool),
      w.length = w'.length + k →
      n + 4 ≤ w'.length →
      (∀ idx, w[idx]?.getD false = w'[remapWire n k r idx]?.getD false) →
      let wf := gs.foldl gateStep w
      let wf' := (gs.map (fun p => (remapWire n k r p.1, remapWire n k r p.2))).foldl gateStep w'
      wf.length = wf'.length + k ∧
      n + 4 ≤ wf'.length ∧
      (∀ idx, wf[idx]?.getD false = wf'[remapWire n k r idx]?.getD false) := by
  induction gs with
  | nil =>
    intro w w' hlen hge hrel
    exact ⟨hlen, hge, hrel⟩
  | cons p ps ih =>
    intro w w' hlen hge hrel
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · simp only [gateStep, List.length_append, List.length_singleton]
      omega
    · simp only [gateStep, List.length_append, List.length_singleton]
      omega
    · intro idx
      have hb : (!(w[p.1]?.getD false && w[p.2]?.getD false)) =
          (!(w'[remapWire n k r p.1]?.getD false && w'[remapWire n k r p.2]?.getD false)) := by
        rw [hrel p.1, hrel p.2]
      dsimp only [gateStep]
      rw [← hb]
      set b := !(w[p.1]?.getD false && w[p.2]?.getD false)
      by_cases hlt : idx < w.length
      · have hlt' : remapWire n k r idx < w'.length := by
          unfold remapWire
          split_ifs with h1 h2 h3 <;> omega
        rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt']
        exact hrel idx
      · by_cases heq : idx = w.length
        · have hrm : remapWire n k r idx = w'.length := by
            unfold remapWire
            have h1 : ¬ idx < n + 4 := by omega
            have h2 : ¬ idx < n + 4 + k := by omega
            simp only [h1, h2, ↓reduceDIte]
            omega
          rw [hrm, heq]
          simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        · have hgt : w.length < idx := by omega
          have hrm : w'.length < remapWire n k r idx := by
            unfold remapWire
            have h1 : ¬ idx < n + 4 := by omega
            have h2 : ¬ idx < n + 4 + k := by omega
            simp only [h1, h2, ↓reduceDIte]
            omega
          have hnone1 : (w ++ [b])[idx]? = none :=
            List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
          have hnone2 : (w' ++ [b])[remapWire n k r idx]? = none :=
            List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
          rw [hnone1, hnone2]

lemma specializeCircuit_run (n k : ℕ) (r : Fin k → Bool) (g : List (ℕ × ℕ) × ℕ)
    (x : List Bool) (hx : x.length = n + 2) :
    (g.1.foldl gateStep (false :: true :: (x ++ List.ofFn r)))[g.2]?.getD false =
    ((specializeCircuit n k r g).1.foldl gateStep (false :: true :: x))[(specializeCircuit n k r g).2]?.getD false := by
  have hbase := foldl_gateStep_spec n k r g.1
    (false :: true :: (x ++ List.ofFn r))
    (false :: true :: x)
    (by simp only [List.length_cons, List.length_append, List.length_ofFn, hx]; omega)
    (by simp only [List.length_cons, hx]; omega)
    (by
      intro idx
      have happ : false :: true :: (x ++ List.ofFn r) = (false :: true :: x) ++ List.ofFn r := rfl
      have hlen0 : (false :: true :: x).length = n + 4 := by
        simp only [List.length_cons, hx]
      rw [happ]
      unfold remapWire
      split_ifs with h1 h2 h3
      · rw [List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_right (by omega), hlen0]
        have hlt : idx - (n + 4) < k := by omega
        rw [List.getElem?_ofFn, dif_pos hlt]
        simp only [Option.getD_some, List.getElem?_cons_succ, List.getElem?_cons_zero, h3]
      · rw [List.getElem?_append_right (by omega), hlen0]
        have hlt : idx - (n + 4) < k := by omega
        rw [List.getElem?_ofFn, dif_pos hlt]
        have hfalse : r ⟨idx - (n + 4), hlt⟩ = false := Bool.eq_false_iff.mpr h3
        simp only [Option.getD_some, List.getElem?_cons_zero, hfalse]
      · have hnone1 : ((false :: true :: x) ++ List.ofFn r)[idx]? = none :=
          List.getElem?_eq_none (by simp only [List.length_append, hlen0, List.length_ofFn]; omega)
        have hnone2 : (false :: true :: x)[idx - k]? = none :=
          List.getElem?_eq_none (by omega)
        rw [hnone1, hnone2])
  exact hbase.2.2 g.2

def bitValue (bs : List Bool) : ℕ :=
  bs.foldl (fun j b => 2 * j + cond b 1 0) 0

def splitOperands (bs : List Bool) : ℕ × ℕ :=
  let m := bs.length / 2
  (2 ^ m + bitValue (bs.take m), 2 ^ m + bitValue ((bs.drop m).take m))

lemma foldl_bitValue (acc : ℕ) (bs : List Bool) :
    bs.foldl (fun j b => 2 * j + cond b 1 0) acc = acc * 2 ^ bs.length + bitValue bs := by
  induction bs generalizing acc with
  | nil => simp [bitValue]
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons, bitValue]
    rw [ih (2 * acc + cond b 1 0), ih (2 * 0 + cond b 1 0)]
    rw [pow_succ]
    ring

lemma bitValue_cons (b : Bool) (t : List Bool) :
    bitValue (b :: t) = cond b 1 0 * 2 ^ t.length + bitValue t := by
  unfold bitValue
  rw [List.foldl_cons, Nat.mul_zero, Nat.zero_add, foldl_bitValue]
  rfl

lemma bitValue_lt (bs : List Bool) : bitValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitValue]
  | cons b t ih =>
    rw [bitValue_cons, List.length_cons, pow_succ]
    cases b <;> simp only [cond_false, cond_true, zero_mul, one_mul, zero_add] <;> omega

lemma bitValue_inj {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (hval : bitValue bs₁ = bitValue bs₂) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons => simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [bitValue_cons, bitValue_cons, hlen] at hval
      have h1 := bitValue_lt t₁
      have h2 := bitValue_lt t₂
      rw [hlen] at h1
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · simp only [cond_false, cond_true, zero_mul, one_mul, zero_add] at hval; omega
        · simp only [cond_false, cond_true, zero_mul, one_mul, zero_add] at hval; omega
        · rfl
      subst hb
      have ht : bitValue t₁ = bitValue t₂ := by
        cases b₁ <;> simp only [cond_false, cond_true, zero_mul, one_mul, zero_add] at hval <;> omega
      rw [ih hlen ht]

lemma bitValue_surj (m : ℕ) : ∀ x < 2 ^ m, ∃ bs : List Bool, bs.length = m ∧ bitValue bs = x := by
  induction m with
  | zero =>
    intro x hx
    refine ⟨[], rfl, ?_⟩
    simp only [bitValue, List.foldl_nil]
    omega
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    by_cases hlt : x < 2 ^ m
    · obtain ⟨t, htlen, htval⟩ := ih x hlt
      refine ⟨false :: t, by simp [htlen], ?_⟩
      rw [bitValue_cons, htlen, htval]
      simp
    · obtain ⟨t, htlen, htval⟩ := ih (x - 2 ^ m) (by omega)
      refine ⟨true :: t, by simp [htlen], ?_⟩
      rw [bitValue_cons, htlen, htval]
      simp only [cond_true, one_mul]
      omega

lemma out_mul_ne_of_testBit_ne {a b i : ℕ} (ha : a.Prime) (hb : b.Prime)
    (heqBit : a.testBit i = b.testBit i) (bs : List Bool)
    (hne : (splitOperands bs).1.testBit i ≠ a.testBit i) :
    (splitOperands bs).1 * (splitOperands bs).2 ≠ a * b := by
  intro hmul
  dsimp only [splitOperands] at hmul hne
  set m := bs.length / 2
  set u := 2 ^ m + bitValue (bs.take m)
  set v := 2 ^ m + bitValue ((bs.drop m).take m)
  by_cases hm : m = 0
  · have hu : u = 1 := by simp [u, hm, bitValue]
    have hv : v = 1 := by simp [v, hm, bitValue]
    rw [hu, hv, one_mul] at hmul
    have ha2 := ha.two_le
    have hb2 := hb.two_le
    nlinarith
  · have h2m : 2 ≤ 2 ^ m := by
      have hm1 : 1 ≤ m := by omega
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
    have hu2 : 2 ≤ u := by omega
    have hv2 : 2 ≤ v := by omega
    have hdvd : a ∣ u * v := ⟨b, hmul⟩
    rcases ha.dvd_mul.mp hdvd with hdu | hdv
    · obtain ⟨q, hq⟩ := hdu
      have hqb : q * v = b := by
        have h1 : a * (q * v) = a * b := by
          calc
            a * (q * v) = (a * q) * v := by ring
            _ = u * v := by rw [← hq]
            _ = a * b := hmul
        exact Nat.eq_of_mul_eq_mul_left ha.pos h1
      have hvb : v ∣ b := ⟨q, by rw [← hqb, mul_comm]⟩
      rcases hb.eq_one_or_self_of_dvd v hvb with hv1 | hveq
      · omega
      · have hq1 : q = 1 := by
          have : q * b = 1 * b := by
            calc
              q * b = q * v := by rw [hveq]
              _ = b := hqb
              _ = 1 * b := (one_mul b).symm
          exact Nat.eq_of_mul_eq_mul_right hb.pos this
        have hua : u = a := by rw [hq, hq1, mul_one]
        exact hne (by rw [hua])
    · obtain ⟨q, hq⟩ := hdv
      have hqb : u * q = b := by
        have h1 : a * (u * q) = a * b := by
          calc
            a * (u * q) = u * (a * q) := by ring
            _ = u * v := by rw [← hq]
            _ = a * b := hmul
        exact Nat.eq_of_mul_eq_mul_left ha.pos h1
      have hub : u ∣ b := ⟨q, hqb.symm⟩
      rcases hb.eq_one_or_self_of_dvd u hub with hu1 | hueq
      · omega
      · exact hne (by rw [hueq, heqBit])

lemma splitOperands_bounds (n : ℕ) (z : Fin n → Bool) :
    2 ^ (n / 2) ≤ (splitOperands (List.ofFn z)).1 ∧
    (splitOperands (List.ofFn z)).1 < 2 * 2 ^ (n / 2) ∧
    2 ^ (n / 2) ≤ (splitOperands (List.ofFn z)).2 ∧
    (splitOperands (List.ofFn z)).2 < 2 * 2 ^ (n / 2) := by
  dsimp only [splitOperands]
  rw [List.length_ofFn]
  have h1 : bitValue ((List.ofFn z).take (n / 2)) < 2 ^ (n / 2) := by
    have hlt := bitValue_lt ((List.ofFn z).take (n / 2))
    have hlen : ((List.ofFn z).take (n / 2)).length = n / 2 := by
      simp only [List.length_take, List.length_ofFn]
      omega
    rwa [hlen] at hlt
  have h2 : bitValue (((List.ofFn z).drop (n / 2)).take (n / 2)) < 2 ^ (n / 2) := by
    have hlt := bitValue_lt (((List.ofFn z).drop (n / 2)).take (n / 2))
    have hlen : (((List.ofFn z).drop (n / 2)).take (n / 2)).length = n / 2 := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    rwa [hlen] at hlt
  omega

lemma mem_pairs_iff (j : ℕ) (p : ℕ × ℕ) :
    p ∈ ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).offDiag ↔
      p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
      2 ^ j ≤ p.1 ∧ p.1 < 2 * 2 ^ j ∧ 2 ^ j ≤ p.2 ∧ p.2 < 2 * 2 ^ j := by
  simp only [Finset.mem_offDiag, Finset.mem_sdiff, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨⟨h1lt, h1p⟩, h1ge⟩, ⟨⟨h2lt, h2p⟩, h2ge⟩, hne⟩
    exact ⟨h1p, h2p, hne, by by_contra h; exact h1ge ⟨by omega, h1p⟩, h1lt,
      by by_contra h; exact h2ge ⟨by omega, h2p⟩, h2lt⟩
  · rintro ⟨h1p, h2p, hne, h1ge, h1lt, h2ge, h2lt⟩
    exact ⟨⟨⟨h1lt, h1p⟩, fun h => by omega⟩, ⟨⟨h2lt, h2p⟩, fun h => by omega⟩, hne⟩

lemma fiber_card_eq (n : ℕ) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ ((2 * 2 ^ (n / 2)).primesBelow \ (2 ^ (n / 2)).primesBelow).offDiag) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => splitOperands (List.ofFn x) ∈ S)).card =
      S.card * 2 ^ (n - 2 * (n / 2)) := by
  classical
  let j := n / 2
  have h2j : 2 * j ≤ n := by omega
  let T : Finset ((ℕ × ℕ) × (Fin (n - 2 * j) → Bool)) := S ×ˢ Finset.univ
  have hcardT : T.card = S.card * 2 ^ (n - 2 * j) := by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [← hcardT]
  refine Finset.card_bij
    (fun (x : Fin n → Bool) _ =>
      (splitOperands (List.ofFn x), fun t : Fin (n - 2 * j) => x ⟨2 * j + t.val, by omega⟩))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ heq
    have hop : splitOperands (List.ofFn x₁) = splitOperands (List.ofFn x₂) :=
      congrArg Prod.fst heq
    have htail : (fun t : Fin (n - 2 * j) => x₁ ⟨2 * j + t.val, by omega⟩) =
        (fun t : Fin (n - 2 * j) => x₂ ⟨2 * j + t.val, by omega⟩) :=
      congrArg Prod.snd heq
    have h1eq : bitValue ((List.ofFn x₁).take j) = bitValue ((List.ofFn x₂).take j) := by
      have h := congrArg Prod.fst hop
      simp only [splitOperands, List.length_ofFn] at h
      dsimp only [j]
      omega
    have h2eq : bitValue (((List.ofFn x₁).drop j).take j) =
        bitValue (((List.ofFn x₂).drop j).take j) := by
      have h := congrArg Prod.snd hop
      simp only [splitOperands, List.length_ofFn] at h
      dsimp only [j]
      omega
    have hlen1 : ((List.ofFn x₁).take j).length = ((List.ofFn x₂).take j).length := by
      simp only [List.length_take, List.length_ofFn]
    have hlen2 : (((List.ofFn x₁).drop j).take j).length =
        (((List.ofFn x₂).drop j).take j).length := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
    have htake1 : (List.ofFn x₁).take j = (List.ofFn x₂).take j := bitValue_inj hlen1 h1eq
    have htake2 : ((List.ofFn x₁).drop j).take j = ((List.ofFn x₂).drop j).take j :=
      bitValue_inj hlen2 h2eq
    funext u
    by_cases hu1 : u.val < j
    · have h := congrArg (fun l : List Bool => l[u.val]?) htake1
      simp only [List.getElem?_take_of_lt hu1, List.getElem?_ofFn, dif_pos u.isLt,
        Option.some.injEq] at h
      exact h
    · by_cases hu2 : u.val < 2 * j
      · have hidx : u.val - j < j := by omega
        have h := congrArg (fun l : List Bool => l[u.val - j]?) htake2
        simp only [List.getElem?_take_of_lt hidx, List.getElem?_drop, List.getElem?_ofFn] at h
        have hsum : j + (u.val - j) = u.val := by omega
        simp only [hsum, dif_pos u.isLt, Option.some.injEq] at h
        exact h
      · have h := congrFun htail ⟨u.val - 2 * j, by omega⟩
        have hsum : (⟨2 * j + (u.val - 2 * j), by omega⟩ : Fin n) = u := by
          ext; dsimp only; omega
        simpa only [hsum] using h
  · intro ⟨⟨a, b⟩, tail⟩ hmem
    have hab : (a, b) ∈ S := (Finset.mem_product.mp hmem).1
    have hpair := (mem_pairs_iff j (a, b)).mp (hS hab)
    obtain ⟨bs₁, hbs₁len, hbs₁val⟩ := bitValue_surj j (a - 2 ^ j) (by omega)
    obtain ⟨bs₂, hbs₂len, hbs₂val⟩ := bitValue_surj j (b - 2 ^ j) (by omega)
    let L : List Bool := bs₁ ++ bs₂ ++ List.ofFn tail
    have hLlen : L.length = n := by
      simp only [L, List.length_append, List.length_ofFn, hbs₁len, hbs₂len]
      omega
    let x : Fin n → Bool := fun u => L[u.val]'(by omega)
    have hxList : List.ofFn x = L := by
      apply List.ext_getElem
      · simp [hLlen]
      · intro idx hi _
        simp [x]
    have htake1 : L.take j = bs₁ := by
      dsimp only [L]
      rw [List.append_assoc, List.take_left' hbs₁len]
    have htake2 : (L.drop j).take j = bs₂ := by
      dsimp only [L]
      rw [List.append_assoc, List.drop_left' hbs₁len, List.take_left' hbs₂len]
    have hop : splitOperands (List.ofFn x) = (a, b) := by
      rw [hxList]
      dsimp only [splitOperands]
      rw [hLlen]
      change (2 ^ j + bitValue (L.take j), 2 ^ j + bitValue ((L.drop j).take j)) = (a, b)
      rw [htake1, htake2, hbs₁val, hbs₂val]
      ext <;> dsimp only <;> omega
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hop]
      exact hab
    · refine Prod.ext hop ?_
      funext t
      have hidx : 2 * j + t.val = (bs₁ ++ bs₂).length + t.val := by
        simp only [List.length_append, hbs₁len, hbs₂len]
        omega
      dsimp only [x, L]
      rw [List.getElem_append_right (by simp [hbs₁len, hbs₂len]; omega)]
      have hsub : 2 * j + t.val - (bs₁ ++ bs₂).length = t.val := by
        simp only [List.length_append, hbs₁len, hbs₂len]
        omega
      simp only [List.getElem_ofFn, hsub]

end OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1.H4 := by
  classical
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1.H4
  dsimp only
  intro n k i d t hhard g hg F hF
  let pairs := ((2 * 2 ^ (n / 2)).primesBelow \ (2 ^ (n / 2)).primesBelow).offDiag
  have hLHS :
      (@Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).1
          let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).2
          a.Prime ∧ b.Prime ∧ a ≠ b)
        (fun _ => Classical.propDecidable _) Finset.univ).card =
      ∑ _r : Fin k → Bool, pairs.card * 2 ^ (n - 2 * (n / 2)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    trans (Finset.univ.filter (fun x : Fin n → Bool =>
        let bs := List.ofFn x
        let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).1
        let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).2
        a.Prime ∧ b.Prime ∧ a ≠ b)).card
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      by_cases h :
          (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).1.Prime ∧
          (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).2.Prime ∧
          (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).1 ≠
          (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).2
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    · have hset :
          (Finset.univ.filter (fun x : Fin n → Bool =>
            let bs := List.ofFn x
            let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).1
            let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).2
            a.Prime ∧ b.Prime ∧ a ≠ b)) =
          (Finset.univ.filter (fun x : Fin n → Bool =>
            OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x) ∈ pairs)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs,
          OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.mem_pairs_iff]
        have hb := OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands_bounds n x
        tauto
      rw [hset]
      exact OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.fiber_card_eq n pairs Finset.Subset.rfl
  have hRHS :
      (@Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).1
          let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).2
          let out := OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (F (a * b) z.2)
          a.Prime ∧ b.Prime ∧ a ≠ b ∧ out.1 * out.2 ≠ a * b)
        (fun _ => Classical.propDecidable _) Finset.univ).card =
      ∑ r : Fin k → Bool,
        (Finset.univ.filter (fun x : Fin n → Bool =>
          let bs := List.ofFn x
          let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).1
          let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).2
          let out := OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (F (a * b) r)
          a.Prime ∧ b.Prime ∧ a ≠ b ∧ out.1 * out.2 ≠ a * b)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).1
    let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).2
    let out := OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (F (a * b) r)
    by_cases h : a.Prime ∧ b.Prime ∧ a ≠ b ∧ out.1 * out.2 ≠ a * b
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  change (@Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
        let bs := List.ofFn z.1
        let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).1
        let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).2
        a.Prime ∧ b.Prime ∧ a ≠ b)
      (fun _ => Classical.propDecidable _) Finset.univ).card ≤
    n ^ d * (@Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
        let bs := List.ofFn z.1
        let a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).1
        let b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands bs).2
        let out := OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (F (a * b) z.2)
        a.Prime ∧ b.Prime ∧ a ≠ b ∧ out.1 * out.2 ≠ a * b)
      (fun _ => Classical.propDecidable _) Finset.univ).card
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  let gr := OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.specializeCircuit n k r g
  have hgrlen : gr.1.length ≤ n ^ t := by
    simpa [gr, OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.specializeCircuit] using hg
  have hstep := hhard gr hgrlen
  let errSet : Finset (ℕ × ℕ) :=
    pairs.filter (fun z => z.1.testBit i = z.2.testBit i ∧
      (gr.1.foldl OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.gateStep
        (false :: true :: List.ofFn (fun u : Fin (n + 2) => (z.1 * z.2).testBit u.val)))[gr.2]?.getD false ≠
        z.1.testBit i)
  have hstep' : pairs.card ≤ n ^ d * errSet.card := hstep
  have hmul : pairs.card * 2 ^ (n - 2 * (n / 2)) ≤
      n ^ d * (errSet.card * 2 ^ (n - 2 * (n / 2))) := by
    calc
      pairs.card * 2 ^ (n - 2 * (n / 2))
          ≤ (n ^ d * errSet.card) * 2 ^ (n - 2 * (n / 2)) :=
        Nat.mul_le_mul_right _ hstep'
      _ = n ^ d * (errSet.card * 2 ^ (n - 2 * (n / 2))) := Nat.mul_assoc _ _ _
  refine hmul.trans (Nat.mul_le_mul_left _ ?_)
  rw [← OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.fiber_card_eq n errSet (Finset.filter_subset _ _)]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have herr := Finset.mem_filter.mp hx
  have hpair := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.mem_pairs_iff (n / 2) _).mp herr.1
  rcases hpair with ⟨ha, hb, hne, hage, halt, hbge, hblt⟩
  refine ⟨ha, hb, hne, ?_⟩
  set a := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).1
  set b := (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (List.ofFn x)).2
  have hab_lt : a * b < 2 ^ (n + 2) := by
    have hmul_lt : a * b < (2 * 2 ^ (n / 2)) * (2 * 2 ^ (n / 2)) :=
      Nat.mul_lt_mul'' halt hblt
    have hpow : (2 * 2 ^ (n / 2)) * (2 * 2 ^ (n / 2)) ≤ 2 ^ (n + 2) := by
      have h1 : (2 * 2 ^ (n / 2)) * (2 * 2 ^ (n / 2)) = 2 ^ (2 * (n / 2) + 2) := by
        rw [show 2 * (n / 2) + 2 = (n / 2 + 1) + (n / 2 + 1) by omega, pow_add, pow_succ]
        ring
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le hmul_lt hpow
  have hrunEq := OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.specializeCircuit_run n k r g
    (List.ofFn (fun u : Fin (n + 2) => (a * b).testBit u.val))
    (by simp)
  have hspec := hF (a * b) hab_lt r
  have hbitne : (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (F (a * b) r)).1.testBit i ≠
      a.testBit i := by
    have hpred := herr.2.2
    rw [← hrunEq] at hpred
    change (g.1.foldl OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.gateStep
      (false :: true :: (List.ofFn (fun u : Fin (n + 2) => (a * b).testBit u.val) ++ List.ofFn r)))[g.2]?.getD false =
      (OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.splitOperands (F (a * b) r)).1.testBit i at hspec
    rw [← hspec]
    exact hpred
  exact OMA.Proof_R4_H1_R2_H1_R1_H2_R1_H2_R1_H4.out_mul_ne_of_testBit_ne ha hb herr.2.1 (F (a * b) r) hbitne
