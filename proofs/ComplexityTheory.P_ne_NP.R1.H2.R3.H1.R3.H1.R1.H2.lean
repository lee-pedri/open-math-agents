import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H2:
-- Polynomial-time TM2 machine closure for the indexed sampler wrapping a polytime map f.
-- Credit: @lee-pedri

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PneNPR1H2R3H1R3H1R1H2

private lemma bitEncode_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma len_bitEncode_list (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons]
    simp [ih]
    omega

private lemma bitEncode_append (a b : List Bool) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, bitEncode_cons, bitEncode_cons, ih]
    rfl

private lemma bitEncode_concat (ls : List Bool) (b : Bool) :
    bitEncode (ls ++ [b]) = bitEncode ls ++ [true, b, false] := by
  rw [bitEncode_append]
  rfl

private lemma head?_drop_eq_getElem? (l : List Bool) (k : ℕ) :
    (l.drop k).head? = l[k]? := by
  induction k generalizing l with
  | zero =>
    cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons b r =>
      simpa using ih r

private def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ s => pushCount s + 1
  | .peek _ _ s => pushCount s
  | .pop _ _ s => pushCount s
  | .load _ s => pushCount s
  | .branch _ s₁ s₂ => max (pushCount s₁) (pushCount s₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (stmt : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k : K, List (Γ k)) (k : K),
      ((TM2.stepAux stmt v S).stk k).length ≤ (S k).length + pushCount stmt := by
  induction stmt with
  | push k0 f s ih =>
    intro v S k
    dsimp only [TM2.stepAux, pushCount]
    have h1 := ih v (update S k0 (f v :: S k0)) k
    by_cases hk : k = k0
    · subst hk; simp only [update_self, List.length_cons] at h1; omega
    · simp only [update_of_ne hk] at h1; omega
  | peek k0 f s ih =>
    intro v S k; exact ih (f v (S k0).head?) S k
  | pop k0 f s ih =>
    intro v S k
    dsimp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k0).head?) (update S k0 (S k0).tail) k
    by_cases hk : k = k0
    · subst hk; simp only [update_self, List.length_tail] at h1; omega
    · simp only [update_of_ne hk] at h1; omega
  | load f s ih =>
    intro v S k; exact ih (f v) S k
  | branch f s₁ s₂ ih₁ ih₂ =>
    intro v S k
    dsimp only [TM2.stepAux, pushCount]
    cases f v
    · exact (ih₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    intro v S k; simp [TM2.stepAux, pushCount]
  | halt =>
    intro v S k; simp [TM2.stepAux, pushCount]

private def maxPush (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup (fun lbl : M.Λ => pushCount (M.m lbl))

private lemma iter_none {α : Type*} (step : α → Option α) (m : ℕ) :
    (flip bind step)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iter_stk_len (M : FinTM2) (steps : ℕ) :
    ∀ (cfg cfg' : M.Cfg),
      (flip bind M.step)^[steps] (some cfg) = some cfg' →
      ∀ k : M.K, (cfg'.stk k).length ≤ (cfg.stk k).length + steps * maxPush M := by
  induction steps with
  | zero =>
    intro cfg cfg' h k
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; simp
  | succ s ih =>
    intro cfg cfg' h k
    rw [Function.iterate_succ_apply] at h
    rcases cfg with ⟨cl, cv, cstk⟩
    cases cl with
    | none =>
      have hnone : flip bind M.step (some ⟨none, cv, cstk⟩) = none := rfl
      erw [hnone] at h
      rw [iter_none] at h
      cases h
    | some lbl =>
      have hstep : flip bind M.step (some ⟨some lbl, cv, cstk⟩) =
          some (TM2.stepAux (M.m lbl) cv cstk) := rfl
      rw [hstep] at h
      have h1 := ih _ _ h k
      have h2 := stepAux_stk_len (M.m lbl) cv cstk k
      have h3 : pushCount (M.m lbl) ≤ maxPush M := by
        letI := M.ΛFin
        exact Finset.le_sup (f := fun l : M.Λ => pushCount (M.m l)) (Finset.mem_univ lbl)
      calc (cfg'.stk k).length
          ≤ ((TM2.stepAux (M.m lbl) cv cstk).stk k).length + s * maxPush M := h1
        _ ≤ ((cstk k).length + pushCount (M.m lbl)) + s * maxPush M :=
            Nat.add_le_add_right h2 _
        _ ≤ ((cstk k).length + maxPush M) + s * maxPush M :=
            Nat.add_le_add_right (Nat.add_le_add_left h3 _) _
        _ = (cstk k).length + (s + 1) * maxPush M := by ring

private lemma poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private inductive Aux
  | inp | out | cap | sRev | sFwd | half | xRev | xRev2 | tRev
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .out, .cap, .sRev, .sFwd, .half, .xRev, .xRev2, .tRev},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph
  | readHead | readTail | revTail | splitX | scanT | revX2 | idxDrop | drainSRev
  | encX | postM | catT | catFX | takeCap | drainCap | drainSFwd | encOut
  deriving DecidableEq

private instance : Fintype Ph :=
  ⟨{.readHead, .readTail, .revTail, .splitX, .scanT, .revX2, .idxDrop, .drainSRev,
    .encX, .postM, .catT, .catFX, .takeCap, .drainCap, .drainSFwd, .encOut},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private abbrev Reg : Type := Bool × Bool × Bool × Option Bool

private def reg0 : Reg := (false, false, false, none)

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M s₁) (lS M s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .postM)

private def setTmp {σ : Type} (v : σ × Reg) (o : Option Bool) : σ × Reg :=
  (v.1, v.2.1, v.2.2.1, v.2.2.2.1, o)

private def prg (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | .inl l => lS M (M.m l)
  | .inr .readHead =>
    .push (.inl .cap) (fun _ => true) <|
      .pop (.inl .inp) setTmp <|
      .branch (fun v => v.2.2.2.2 == some true)
        (.pop (.inl .inp) setTmp <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .cap) (fun _ => true) <|
         .load (fun v => (v.1, v.2.2.2.2.getD false, false, false, none)) <|
         .goto fun _ => .inr .readTail)
        (.load (fun v => (v.1, false, false, false, none)) <|
         .goto fun _ => .inr .readTail)
  | .inr .readTail =>
    .pop (.inl .inp) setTmp <|
      .branch (fun v => v.2.2.2.2 == some true)
        (.pop (.inl .inp) setTmp <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .sRev) (fun v => v.2.2.2.2.getD false) <|
         .push (.inl .cap) (fun _ => true) <|
         .branch (fun v => v.2.2.2.1)
           (.push (.inl .half) (fun _ => true) <|
            .load (fun v => (v.1, v.2.1, v.2.2.1, false, none)) <|
            .goto fun _ => .inr .readTail)
           (.load (fun v => (v.1, v.2.1, v.2.2.1, true, none)) <|
            .goto fun _ => .inr .readTail))
        (.load (fun v => (v.1, v.2.1, v.2.2.1, false, none)) <|
         .goto fun _ => .inr .revTail)
  | .inr .revTail =>
    .pop (.inl .sRev) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.push (.inl .sFwd) (fun v => v.2.2.2.2.getD false) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .revTail)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .splitX)
  | .inr .splitX =>
    .pop (.inl .half) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.pop (.inl .sFwd) setTmp <|
         .push (.inl .xRev) (fun v => v.2.2.2.2.getD false) <|
         .push (.inl .xRev2) (fun v => v.2.2.2.2.getD false) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .splitX)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .scanT)
  | .inr .scanT =>
    .pop (.inl .sFwd) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.push (.inl .tRev) (fun v => v.2.2.2.2.getD false) <|
         .branch (fun v => v.2.2.2.2.getD false)
           (.push (.inl .half) (fun _ => true) <|
            .load (fun v => setTmp v none) <|
            .goto fun _ => .inr .scanT)
           (.load (fun v => setTmp v none) <|
            .goto fun _ => .inr .scanT))
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .revX2)
  | .inr .revX2 =>
    .pop (.inl .xRev2) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.push (.inl .sRev) (fun v => v.2.2.2.2.getD false) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .revX2)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .idxDrop)
  | .inr .idxDrop =>
    .pop (.inl .half) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.pop (.inl .sRev) (fun v _ => v) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .idxDrop)
        (.pop (.inl .sRev) setTmp <|
         .load (fun v => (v.1, v.2.1, v.2.2.2.2.getD false, false, none)) <|
         .goto fun _ => .inr .drainSRev)
  | .inr .drainSRev =>
    .pop (.inl .sRev) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .drainSRev)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .encX)
  | .inr .encX =>
    .pop (.inl .xRev) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.push (.inr M.k₀) (fun _ => eIn.symm false) <|
         .push (.inr M.k₀) (fun v => eIn.symm (v.2.2.2.2.getD false)) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .encX)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inl M.main)
  | .inr .postM =>
    .pop (.inr M.k₁) (fun v o => setTmp v (o.map eOut)) <|
      .branch (fun v => v.2.2.2.2 == some true)
        (.pop (.inr M.k₁) (fun v o => setTmp v (o.map eOut)) <|
         .pop (.inr M.k₁) (fun v _ => v) <|
         .push (.inl .xRev) (fun v => v.2.2.2.2.getD false) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .postM)
        (.push (.inl .sFwd) (fun v => v.2.1) <|
         .push (.inl .sFwd) (fun v => v.2.2.1) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .catT)
  | .inr .catT =>
    .pop (.inl .tRev) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.push (.inl .sFwd) (fun v => v.2.2.2.2.getD false) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .catT)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .catFX)
  | .inr .catFX =>
    .pop (.inl .xRev) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.push (.inl .sFwd) (fun v => v.2.2.2.2.getD false) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .catFX)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .takeCap)
  | .inr .takeCap =>
    .pop (.inl .cap) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.pop (.inl .sFwd) setTmp <|
         .branch (fun v => v.2.2.2.2.isSome)
           (.push (.inl .sRev) (fun v => v.2.2.2.2.getD false) <|
            .load (fun v => setTmp v none) <|
            .goto fun _ => .inr .takeCap)
           (.load (fun v => setTmp v none) <|
            .goto fun _ => .inr .drainCap))
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .drainCap)
  | .inr .drainCap =>
    .pop (.inl .cap) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .drainCap)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .drainSFwd)
  | .inr .drainSFwd =>
    .pop (.inl .sFwd) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .drainSFwd)
        (.load (fun v => setTmp v none) <|
         .goto fun _ => .inr .encOut)
  | .inr .encOut =>
    .pop (.inl .sRev) setTmp <|
      .branch (fun v => v.2.2.2.2.isSome)
        (.push (.inl .out) (fun _ => false) <|
         .push (.inl .out) (fun v => v.2.2.2.2.getD false) <|
         .push (.inl .out) (fun _ => true) <|
         .load (fun v => setTmp v none) <|
         .goto fun _ => .inr .encOut)
        (.load (fun v => (v.1, reg0)) <|
         .halt)

private def N (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := .inr .readHead
    σ := M.σ × Reg
    initialState := (M.initialState, reg0)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M eIn eOut }

private def mk (M : FinTM2)
    (i o c sr sf h xr xr2 tr : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) :
    ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .out => o
  | .inl .cap => c
  | .inl .sRev => sr
  | .inl .sFwd => sf
  | .inl .half => h
  | .inl .xRev => xr
  | .inl .xRev2 => xr2
  | .inl .tRev => tr
  | .inr k => ms k

private lemma upd_inp (M : FinTM2) (i o c sr sf h xr xr2 tr i' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .inp) i' =
    mk M i' o c sr sf h xr xr2 tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_out (M : FinTM2) (i o c sr sf h xr xr2 tr o' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .out) o' =
    mk M i o' c sr sf h xr xr2 tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_cap (M : FinTM2) (i o c sr sf h xr xr2 tr c' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .cap) c' =
    mk M i o c' sr sf h xr xr2 tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_sRev (M : FinTM2) (i o c sr sf h xr xr2 tr sr' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .sRev) sr' =
    mk M i o c sr' sf h xr xr2 tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_sFwd (M : FinTM2) (i o c sr sf h xr xr2 tr sf' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .sFwd) sf' =
    mk M i o c sr sf' h xr xr2 tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_half (M : FinTM2) (i o c sr sf h xr xr2 tr h' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .half) h' =
    mk M i o c sr sf h' xr xr2 tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_xRev (M : FinTM2) (i o c sr sf h xr xr2 tr xr' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .xRev) xr' =
    mk M i o c sr sf h xr' xr2 tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_xRev2 (M : FinTM2) (i o c sr sf h xr xr2 tr xr2' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .xRev2) xr2' =
    mk M i o c sr sf h xr xr2' tr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_tRev (M : FinTM2) (i o c sr sf h xr xr2 tr tr' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inl .tRev) tr' =
    mk M i o c sr sf h xr xr2 tr' ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_inr (M : FinTM2) (i o c sr sf h xr xr2 tr : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) (k : M.K) (val : List (M.Γ k)) :
    update (mk M i o c sr sf h xr xr2 tr ms) (.inr k) val =
    mk M i o c sr sf h xr xr2 tr (update ms k val) := by
  funext s
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
  all_goals try simp [mk, update]
  by_cases hs : s = k
  · subst hs; simp [mk, update]
  · simp [mk, update, hs]

private def lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (c tr : List Bool) (r : Reg) (cfg : M.Cfg) : (N M eIn eOut).Cfg :=
  { l := match cfg.l with
         | some lbl => some (.inl lbl)
         | none => some (.inr .postM)
    var := (cfg.var, r)
    stk := mk M [] [] c [] [] [] [] [] tr cfg.stk }

private lemma stepAux_lS (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (c tr : List Bool) (r : Reg) (stmt : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)),
      TM2.stepAux (lS M stmt) (v, r) (mk M [] [] c [] [] [] [] [] tr S) =
        lC M eIn eOut c tr r (TM2.stepAux stmt v S) := by
  induction stmt with
  | push k f s ih =>
    intro v S
    dsimp only [lS, TM2.stepAux, mk]
    rw [upd_inr]
    exact ih v (update S k (f v :: S k))
  | peek k f s ih =>
    intro v S
    dsimp only [lS, TM2.stepAux, mk]
    exact ih (f v (S k).head?) S
  | pop k f s ih =>
    intro v S
    dsimp only [lS, TM2.stepAux, mk]
    rw [upd_inr]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f s ih =>
    intro v S
    dsimp only [lS, TM2.stepAux]
    exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    intro v S
    dsimp only [lS, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    intro v S; rfl
  | halt =>
    intro v S; rfl

private lemma iter_lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (c tr : List Bool) (r : Reg) (steps : ℕ) :
    ∀ (cfg cfg' : M.Cfg),
      (flip bind M.step)^[steps] (some cfg) = some cfg' →
      (flip bind (N M eIn eOut).step)^[steps] (some (lC M eIn eOut c tr r cfg)) =
        some (lC M eIn eOut c tr r cfg') := by
  induction steps with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    subst h; rfl
  | succ s ih =>
    intro cfg cfg' h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨cl, cv, cstk⟩
    cases cl with
    | none =>
      have hnone : flip bind M.step (some ⟨none, cv, cstk⟩) = none := rfl
      erw [hnone] at h
      rw [iter_none] at h
      cases h
    | some lbl =>
      have hstepM : flip bind M.step (some ⟨some lbl, cv, cstk⟩) =
          some (TM2.stepAux (M.m lbl) cv cstk) := rfl
      have hstepN : flip bind (N M eIn eOut).step
          (some (lC M eIn eOut c tr r ⟨some lbl, cv, cstk⟩)) =
          some (lC M eIn eOut c tr r (TM2.stepAux (M.m lbl) cv cstk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M eIn eOut c tr r (M.m lbl) cv cstk)
      rw [hstepM] at h
      rw [hstepN]
      exact ih _ cfg' h

private lemma run_readHead (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (s : List Bool) :
    flip bind (N M eIn eOut).step
      (some { l := some (.inr .readHead), var := (M.initialState, reg0),
              stk := mk M (bitEncode s) [] [] [] [] [] [] [] [] (fun _ => []) }) =
    some { l := some (.inr .readTail), var := (M.initialState, s.headD false, false, false, none),
           stk := mk M (bitEncode s.tail) []
             (List.replicate (if s = [] then 1 else 2) true) [] [] [] [] [] [] (fun _ => []) } := by
  cases s with
  | nil =>
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      reg0, setTmp, mk]
    simp only [upd_cap, upd_inp, bitEncode, List.map_nil, List.flatten_nil, List.head?_nil,
      List.tail_nil, List.headD_nil, ite_true, List.replicate_one, BEq.rfl, reduceCtorEq,
      cond_false]
    rfl
  | cons a r =>
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      reg0, setTmp, mk]
    rw [bitEncode_cons]
    simp only [upd_cap, upd_inp, mk, List.head?_cons, List.tail_cons, BEq.rfl, cond_true,
      Option.getD_some, List.headD_cons, reduceCtorEq, ite_false]
    rfl

private lemma run_readTail (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb : Bool) (ls : List Bool) :
    ∀ (c h : ℕ) (acc : List Bool) (par : Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .readTail), var := (M.initialState, hb, false, par, none),
                stk := mk M (bitEncode ls) [] (List.replicate c true) acc []
                  (List.replicate h true) [] [] [] (fun _ => []) }) =
      some { l := some (.inr .revTail), var := (M.initialState, hb, false, false, none),
             stk := mk M [] [] (List.replicate (c + ls.length) true) (ls.reverse ++ acc) []
               (List.replicate (h + (ls.length + par.toNat) / 2) true) [] [] [] (fun _ => []) } := by
  induction ls with
  | nil =>
    intro c h acc par
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, List.reverse_nil,
      List.nil_append]
    have hz : par.toNat / 2 = 0 := by cases par <;> decide
    rw [hz, Nat.add_zero]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    rw [bitEncode_nil]
    simp only [upd_inp, mk, List.head?_nil, List.tail_nil, reduceCtorEq, cond_false]
    rfl
  | cons b r ih =>
    intro c h acc par
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    cases par with
    | false =>
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .readTail), var := (M.initialState, hb, false, false, none),
                  stk := mk M (bitEncode (b :: r)) [] (List.replicate c true) acc []
                    (List.replicate h true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .readTail), var := (M.initialState, hb, false, true, none),
                 stk := mk M (bitEncode r) [] (List.replicate (c + 1) true) (b :: acc) []
                   (List.replicate h true) [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          setTmp, mk]
        rw [bitEncode_cons]
        simp only [upd_inp, upd_sRev, upd_cap, mk, List.head?_cons, List.tail_cons, BEq.rfl,
          cond_true, cond_false, Option.getD_some, List.replicate_succ]
        rfl
      rw [h1, ih (c + 1) h (b :: acc) true]
      have hc : c + 1 + r.length = c + (r.length + 1) := by omega
      have hh : h + (r.length + Bool.toNat true) / 2 =
          h + (r.length + 1 + Bool.toNat false) / 2 := by
        simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero]
      rw [hc, hh, List.reverse_cons, List.append_assoc, List.singleton_append]
    | true =>
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .readTail), var := (M.initialState, hb, false, true, none),
                  stk := mk M (bitEncode (b :: r)) [] (List.replicate c true) acc []
                    (List.replicate h true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .readTail), var := (M.initialState, hb, false, false, none),
                 stk := mk M (bitEncode r) [] (List.replicate (c + 1) true) (b :: acc) []
                   (List.replicate (h + 1) true) [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          setTmp, mk]
        rw [bitEncode_cons]
        simp only [upd_inp, upd_sRev, upd_cap, upd_half, mk, List.head?_cons, List.tail_cons,
          BEq.rfl, cond_true, Option.getD_some, List.replicate_succ]
        rfl
      rw [h1, ih (c + 1) (h + 1) (b :: acc) false]
      have hc : c + 1 + r.length = c + (r.length + 1) := by omega
      have hh : h + 1 + (r.length + Bool.toNat false) / 2 =
          h + (r.length + 1 + Bool.toNat true) / 2 := by
        simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero]
        omega
      rw [hc, hh, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revTail (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb : Bool) (c h : List Bool) (ls : List Bool) :
    ∀ (acc : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .revTail), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c ls acc h [] [] [] (fun _ => []) }) =
      some { l := some (.inr .splitX), var := (M.initialState, hb, false, false, none),
             stk := mk M [] [] c [] (ls.reverse ++ acc) h [] [] [] (fun _ => []) } := by
  induction ls with
  | nil =>
    intro acc
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [upd_sRev, mk, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    intro acc
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .revTail), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c (b :: r) acc h [] [] [] (fun _ => []) }) =
        some { l := some (.inr .revTail), var := (M.initialState, hb, false, false, none),
               stk := mk M [] [] c r (b :: acc) h [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_sRev, upd_sFwd, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      rfl
    rw [h1, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_splitX (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb : Bool) (c : List Bool) (k : ℕ) :
    ∀ (l a : List Bool), k ≤ l.length →
      (flip bind (N M eIn eOut).step)^[k + 1]
        (some { l := some (.inr .splitX), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c [] l (List.replicate k true) a a [] (fun _ => []) }) =
      some { l := some (.inr .scanT), var := (M.initialState, hb, false, false, none),
             stk := mk M [] [] c [] (l.drop k) []
               ((l.take k).reverse ++ a) ((l.take k).reverse ++ a) [] (fun _ => []) } := by
  induction k with
  | zero =>
    intro l a _
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [List.replicate_zero, upd_half, mk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, List.drop_zero, List.take_zero, List.reverse_nil,
      List.nil_append]
    rfl
  | succ k ih =>
    intro l a hle
    cases l with
    | nil => simp at hle
    | cons b r =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .splitX), var := (M.initialState, hb, false, false, none),
                  stk := mk M [] [] c [] (b :: r) (List.replicate (k + 1) true) a a []
                    (fun _ => []) }) =
          some { l := some (.inr .splitX), var := (M.initialState, hb, false, false, none),
                 stk := mk M [] [] c [] r (List.replicate k true) (b :: a) (b :: a) []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          setTmp, mk]
        simp only [List.replicate_succ, upd_half, upd_sFwd, upd_xRev, upd_xRev2, mk,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
        rfl
      rw [h1, ih r (b :: a) (by simp at hle; omega)]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma run_scanT (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb : Bool) (c xr xr2 : List Bool) (ls : List Bool) :
    ∀ (cnt : ℕ) (acc : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .scanT), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c [] ls (List.replicate cnt true) xr xr2 acc (fun _ => []) }) =
      some { l := some (.inr .revX2), var := (M.initialState, hb, false, false, none),
             stk := mk M [] [] c [] [] (List.replicate (cnt + ls.count true) true)
               xr xr2 (ls.reverse ++ acc) (fun _ => []) } := by
  induction ls with
  | nil =>
    intro cnt acc
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [upd_sFwd, mk, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.count_nil, Nat.add_zero, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    intro cnt acc
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    cases b with
    | false =>
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .scanT), var := (M.initialState, hb, false, false, none),
                  stk := mk M [] [] c [] (false :: r) (List.replicate cnt true) xr xr2 acc
                    (fun _ => []) }) =
          some { l := some (.inr .scanT), var := (M.initialState, hb, false, false, none),
                 stk := mk M [] [] c [] r (List.replicate cnt true) xr xr2 (false :: acc)
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          setTmp, mk]
        simp only [upd_sFwd, upd_tRev, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
          Option.getD_some, cond_true, cond_false]
        rfl
      rw [h1, ih cnt (false :: acc)]
      have hcnt : (false :: r).count true = r.count true := by simp [List.count_cons]
      rw [hcnt, List.reverse_cons, List.append_assoc, List.singleton_append]
    | true =>
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .scanT), var := (M.initialState, hb, false, false, none),
                  stk := mk M [] [] c [] (true :: r) (List.replicate cnt true) xr xr2 acc
                    (fun _ => []) }) =
          some { l := some (.inr .scanT), var := (M.initialState, hb, false, false, none),
                 stk := mk M [] [] c [] r (List.replicate (cnt + 1) true) xr xr2 (true :: acc)
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          setTmp, mk]
        simp only [upd_sFwd, upd_tRev, upd_half, mk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true, List.replicate_succ]
        rfl
      rw [h1, ih (cnt + 1) (true :: acc)]
      have hc : cnt + 1 + r.count true = cnt + (true :: r).count true := by
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
      rw [hc, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revX2 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb : Bool) (c h xr tr : List Bool) (ls : List Bool) :
    ∀ (acc : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .revX2), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c acc [] h xr ls tr (fun _ => []) }) =
      some { l := some (.inr .idxDrop), var := (M.initialState, hb, false, false, none),
             stk := mk M [] [] c (ls.reverse ++ acc) [] h xr [] tr (fun _ => []) } := by
  induction ls with
  | nil =>
    intro acc
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [upd_xRev2, mk, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    intro acc
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .revX2), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c acc [] h xr (b :: r) tr (fun _ => []) }) =
        some { l := some (.inr .revX2), var := (M.initialState, hb, false, false, none),
               stk := mk M [] [] c (b :: acc) [] h xr r tr (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_xRev2, upd_sRev, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      rfl
    rw [h1, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_idxDrop (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb : Bool) (c xr tr : List Bool) (k : ℕ) :
    ∀ (l : List Bool),
      (flip bind (N M eIn eOut).step)^[k + 1]
        (some { l := some (.inr .idxDrop), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c l [] (List.replicate k true) xr [] tr (fun _ => []) }) =
      some { l := some (.inr .drainSRev),
             var := (M.initialState, hb, (l[k]?).getD false, false, none),
             stk := mk M [] [] c (l.drop k).tail [] [] xr [] tr (fun _ => []) } := by
  induction k with
  | zero =>
    intro l
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [List.replicate_zero, upd_half, upd_sRev, mk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, List.drop_zero]
    rw [← head?_drop_eq_getElem? l 0, List.drop_zero]
    rfl
  | succ k ih =>
    intro l
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .idxDrop), var := (M.initialState, hb, false, false, none),
                stk := mk M [] [] c l [] (List.replicate (k + 1) true) xr [] tr (fun _ => []) }) =
        some { l := some (.inr .idxDrop), var := (M.initialState, hb, false, false, none),
               stk := mk M [] [] c l.tail [] (List.replicate k true) xr [] tr (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [List.replicate_succ, upd_half, upd_sRev, mk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true]
      rfl
    rw [h1, ih l.tail]
    have hdrop : l.tail.drop k = l.drop (k + 1) := by
      cases l <;> simp
    have hget : l.tail[k]? = l[k + 1]? := by
      rw [← head?_drop_eq_getElem?, ← head?_drop_eq_getElem?, hdrop]
    rw [hdrop, hget]

private lemma run_drainSRev (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (c xr tr : List Bool) (ls : List Bool) :
    (flip bind (N M eIn eOut).step)^[ls.length + 1]
      (some { l := some (.inr .drainSRev), var := (M.initialState, hb, ib, false, none),
              stk := mk M [] [] c ls [] [] xr [] tr (fun _ => []) }) =
    some { l := some (.inr .encX), var := (M.initialState, hb, ib, false, none),
           stk := mk M [] [] c [] [] [] xr [] tr (fun _ => []) } := by
  induction ls with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [upd_sRev, mk, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | cons b r ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainSRev), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c (b :: r) [] [] xr [] tr (fun _ => []) }) =
        some { l := some (.inr .drainSRev), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] c r [] [] xr [] tr (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_sRev, mk, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      rfl
    rw [h1, ih]

private lemma run_encX (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (c tr : List Bool) (ls : List Bool) :
    ∀ (dst : List (M.Γ M.k₀)),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .encX), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] [] [] ls.reverse [] tr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
      some { l := some (.inl M.main), var := (M.initialState, hb, ib, false, none),
             stk := mk M [] [] c [] [] [] [] [] tr
               (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                 ((bitEncode ls).map eIn.symm ++ dst)) } := by
  induction ls using List.reverseRecOn with
  | nil =>
    intro dst
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [List.reverse_nil, upd_xRev, mk, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, bitEncode, List.map_nil, List.flatten_nil, List.nil_append]
    rfl
  | append_singleton ls b ih =>
    intro dst
    rw [List.length_append, List.length_singleton, Nat.add_right_comm, Function.iterate_succ_apply]
    have hrev : (ls ++ [b]).reverse = b :: ls.reverse := by simp
    rw [hrev]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .encX), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] [] [] (b :: ls.reverse) [] tr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inr .encX), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] c [] [] [] ls.reverse [] tr
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                   (eIn.symm true :: eIn.symm b :: eIn.symm false :: dst)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_xRev, upd_inr, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true, update_self, update_idem]
      rfl
    rw [h1, ih]
    rw [bitEncode_concat, List.map_append]
    simp [List.append_assoc]

private lemma run_postM (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (c tr : List Bool) (ls : List Bool) :
    ∀ (acc : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .postM), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] [] [] acc [] tr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁
                    ((bitEncode ls).map eOut.symm)) }) =
      some { l := some (.inr .catT), var := (M.initialState, hb, ib, false, none),
             stk := mk M [] [] c [] [ib, hb] [] (ls.reverse ++ acc) [] tr (fun _ => []) } := by
  induction ls with
  | nil =>
    intro acc
    have hupd0 : update (fun s : M.K => ([] : List (M.Γ s))) M.k₁ [] = fun _ => [] := by
      funext s; by_cases hs : s = M.k₁
      · subst hs; simp [update]
      · simp [update, hs]
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    rw [bitEncode_nil]
    simp only [List.map_nil, upd_inr, upd_sFwd, mk, update_self, update_idem,
      List.head?_nil, List.tail_nil, Option.map_none, reduceCtorEq, cond_false,
      List.reverse_nil, List.nil_append, hupd0]
    rfl
  | cons b r ih =>
    intro acc
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .postM), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] [] [] acc [] tr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁
                    ((bitEncode (b :: r)).map eOut.symm)) }) =
        some { l := some (.inr .postM), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] c [] [] [] (b :: acc) [] tr
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁
                   ((bitEncode r).map eOut.symm)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      rw [bitEncode_cons]
      simp only [List.map_cons, upd_inr, upd_xRev, mk, update_self, update_idem, List.head?_cons,
        List.tail_cons, Option.map_some, Equiv.apply_symm_apply, BEq.rfl, cond_true,
        Option.getD_some]
      rfl
    rw [h1, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_catT (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (c xr : List Bool) (ls : List Bool) :
    ∀ (acc : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .catT), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] acc [] xr [] ls (fun _ => []) }) =
      some { l := some (.inr .catFX), var := (M.initialState, hb, ib, false, none),
             stk := mk M [] [] c [] (ls.reverse ++ acc) [] xr [] [] (fun _ => []) } := by
  induction ls with
  | nil =>
    intro acc
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [upd_tRev, mk, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    intro acc
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .catT), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] acc [] xr [] (b :: r) (fun _ => []) }) =
        some { l := some (.inr .catT), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] c [] (b :: acc) [] xr [] r (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_tRev, upd_sFwd, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      rfl
    rw [h1, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_catFX (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (c : List Bool) (ls : List Bool) :
    ∀ (acc : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .catFX), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] acc [] ls [] [] (fun _ => []) }) =
      some { l := some (.inr .takeCap), var := (M.initialState, hb, ib, false, none),
             stk := mk M [] [] c [] (ls.reverse ++ acc) [] [] [] [] (fun _ => []) } := by
  induction ls with
  | nil =>
    intro acc
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [upd_xRev, mk, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    intro acc
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .catFX), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] c [] acc [] (b :: r) [] [] (fun _ => []) }) =
        some { l := some (.inr .catFX), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] c [] (b :: acc) [] r [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_xRev, upd_sFwd, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      rfl
    rw [h1, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_takeCap (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (k : ℕ) :
    ∀ (l acc : List Bool),
      ∃ (st cRem : ℕ) (sfRem : List Bool),
        st ≤ k + 1 ∧ cRem ≤ k ∧ sfRem.length ≤ l.length ∧
        (flip bind (N M eIn eOut).step)^[st]
          (some { l := some (.inr .takeCap), var := (M.initialState, hb, ib, false, none),
                  stk := mk M [] [] (List.replicate k true) acc l [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainCap), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] (List.replicate cRem true) ((l.take k).reverse ++ acc) sfRem
                 [] [] [] [] (fun _ => []) } := by
  induction k with
  | zero =>
    intro l acc
    refine ⟨1, 0, l, le_rfl, le_rfl, le_rfl, ?_⟩
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [List.replicate_zero, upd_cap, mk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, List.take_zero, List.reverse_nil, List.nil_append]
    rfl
  | succ k ih =>
    intro l acc
    cases l with
    | nil =>
      refine ⟨1, k, [], by omega, by omega, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [List.replicate_succ, upd_cap, upd_sFwd, mk, List.head?_cons, List.tail_cons,
        List.head?_nil, List.tail_nil, Option.isSome_some, Option.isSome_none, cond_true,
        cond_false, List.take_nil, List.reverse_nil, List.nil_append]
      rfl
    | cons b r =>
      obtain ⟨st, cRem, sfRem, hst, hcRem, hsfRem, hrun⟩ := ih r (b :: acc)
      refine ⟨st + 1, cRem, sfRem, by omega, by omega, by simp; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .takeCap), var := (M.initialState, hb, ib, false, none),
                  stk := mk M [] [] (List.replicate (k + 1) true) acc (b :: r) [] [] [] []
                    (fun _ => []) }) =
          some { l := some (.inr .takeCap), var := (M.initialState, hb, ib, false, none),
                 stk := mk M [] [] (List.replicate k true) (b :: acc) r [] [] [] []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          setTmp, mk]
        simp only [List.replicate_succ, upd_cap, upd_sFwd, upd_sRev, mk, List.head?_cons,
          List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
        rfl
      rw [h1, hrun]
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_drainCap (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (sr sf : List Bool) (k : ℕ) :
    (flip bind (N M eIn eOut).step)^[k + 1]
      (some { l := some (.inr .drainCap), var := (M.initialState, hb, ib, false, none),
              stk := mk M [] [] (List.replicate k true) sr sf [] [] [] [] (fun _ => []) }) =
    some { l := some (.inr .drainSFwd), var := (M.initialState, hb, ib, false, none),
           stk := mk M [] [] [] sr sf [] [] [] [] (fun _ => []) } := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [List.replicate_zero, upd_cap, mk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false]
    rfl
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainCap), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] (List.replicate (k + 1) true) sr sf [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .drainCap), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] (List.replicate k true) sr sf [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [List.replicate_succ, upd_cap, mk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true]
      rfl
    rw [h1, ih]

private lemma run_drainSFwd (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (sr : List Bool) (ls : List Bool) :
    (flip bind (N M eIn eOut).step)^[ls.length + 1]
      (some { l := some (.inr .drainSFwd), var := (M.initialState, hb, ib, false, none),
              stk := mk M [] [] [] sr ls [] [] [] [] (fun _ => []) }) =
    some { l := some (.inr .encOut), var := (M.initialState, hb, ib, false, none),
           stk := mk M [] [] [] sr [] [] [] [] [] (fun _ => []) } := by
  induction ls with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      setTmp, mk]
    simp only [upd_sFwd, mk, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | cons b r ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainSFwd), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] [] [] sr (b :: r) [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainSFwd), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] [] [] sr r [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_sFwd, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      rfl
    rw [h1, ih]

private lemma run_encOut (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hb ib : Bool) (ls : List Bool) :
    ∀ (dst : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .encOut), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] dst [] ls.reverse [] [] [] [] [] (fun _ => []) }) =
      some (haltList (N M eIn eOut) (bitEncode ls ++ dst)) := by
  induction ls using List.reverseRecOn with
  | nil =>
    intro dst
    dsimp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip, Bind.bind, Option.bind,
      FinTM2.step, TM2.step, N, prg, TM2.stepAux, setTmp, mk]
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ _)
    funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  | append_singleton ls b ih =>
    intro dst
    rw [List.length_append, List.length_singleton, Nat.add_right_comm, Function.iterate_succ_apply]
    have hrev : (ls ++ [b]).reverse = b :: ls.reverse := by simp
    rw [hrev]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .encOut), var := (M.initialState, hb, ib, false, none),
                stk := mk M [] dst [] (b :: ls.reverse) [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .encOut), var := (M.initialState, hb, ib, false, none),
               stk := mk M [] (true :: b :: false :: dst) [] ls.reverse [] [] [] [] []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        setTmp, mk]
      simp only [upd_sRev, upd_out, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      rfl
    rw [h1, ih, bitEncode_concat, List.append_assoc]
    rfl

end OMA.PneNPR1H2R3H1R3H1R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1.H2 := by
  intro f hf
  obtain ⟨M⟩ := hf
  let M' := OMA.PneNPR1H2R3H1R3H1R1H2.N M.tm M.inputAlphabet M.outputAlphabet
  let B := OMA.PneNPR1H2R3H1R3H1R1H2.maxPush M.tm
  let Q : Polynomial ℕ :=
    Polynomial.C (3 * B + 1) * M.time + Polynomial.C 16 * Polynomial.X + Polynomial.C 25
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Q
    outputsFun := fun s => ?_
  }⟩
  set x := s.tail.take (s.tail.length / 2)
  set t := s.tail.drop (s.tail.length / 2)
  set hb := s.headD false
  set ib := (x[t.count true]?).getD false
  set full := (f x ++ t) ++ [ib, hb]
  set res := full.take (s.length + 1)
  have hcap_len : (if s = [] then 1 else 2) + s.tail.length = s.length + 1 := by
    cases s with
    | nil => rfl
    | cons _ _ => simp; omega
  have hL : (bitEncode s).length = 3 * s.length :=
    OMA.PneNPR1H2R3H1R3H1R1H2.len_bitEncode_list s
  have hLx : (bitEncode x).length = 3 * x.length :=
    OMA.PneNPR1H2R3H1R3H1R1H2.len_bitEncode_list x
  have h_ex : ∃ steps ≤ Q.eval (bitEncode s).length,
      (flip bind M'.step)^[steps] (some (initList M' (bitEncode s))) =
        some (haltList M' (bitEncode res)) := by
    have hinit : initList M' (bitEncode s) =
        { l := some (.inr .readHead), var := (M.tm.initialState, OMA.PneNPR1H2R3H1R3H1R1H2.reg0),
          stk := OMA.PneNPR1H2R3H1R3H1R1H2.mk M.tm (bitEncode s) [] [] [] [] [] [] [] []
            (fun _ => []) } := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext k
      rcases k with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
    have h1 := OMA.PneNPR1H2R3H1R3H1R1H2.run_readHead M.tm M.inputAlphabet M.outputAlphabet s
    have hhb : s.headD false = hb := rfl
    rw [hhb] at h1
    have h2 := OMA.PneNPR1H2R3H1R3H1R1H2.run_readTail M.tm M.inputAlphabet M.outputAlphabet
      hb s.tail (if s = [] then 1 else 2) 0 [] false
    simp only [hcap_len, List.append_nil, Bool.toNat_false, Nat.add_zero, Nat.zero_add] at h2
    have h3 := OMA.PneNPR1H2R3H1R3H1R1H2.run_revTail M.tm M.inputAlphabet M.outputAlphabet
      hb (List.replicate (s.length + 1) true) (List.replicate (s.tail.length / 2) true)
      s.tail.reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
    have h4 := OMA.PneNPR1H2R3H1R3H1R1H2.run_splitX M.tm M.inputAlphabet M.outputAlphabet
      hb (List.replicate (s.length + 1) true) (s.tail.length / 2) s.tail [] (Nat.div_le_self _ _)
    have hx_eq : s.tail.take (s.tail.length / 2) = x := rfl
    have ht_eq : s.tail.drop (s.tail.length / 2) = t := rfl
    simp only [List.append_nil, hx_eq, ht_eq] at h4
    have h5 := OMA.PneNPR1H2R3H1R3H1R1H2.run_scanT M.tm M.inputAlphabet M.outputAlphabet
      hb (List.replicate (s.length + 1) true) x.reverse x.reverse t 0 []
    simp only [Nat.zero_add, List.append_nil] at h5
    have h6 := OMA.PneNPR1H2R3H1R3H1R1H2.run_revX2 M.tm M.inputAlphabet M.outputAlphabet
      hb (List.replicate (s.length + 1) true) (List.replicate (t.count true) true)
      x.reverse t.reverse x.reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h6
    have h7 := OMA.PneNPR1H2R3H1R3H1R1H2.run_idxDrop M.tm M.inputAlphabet M.outputAlphabet
      hb (List.replicate (s.length + 1) true) x.reverse t.reverse (t.count true) x
    have hib_eq : (x[t.count true]?).getD false = ib := rfl
    rw [hib_eq] at h7
    have h8 := OMA.PneNPR1H2R3H1R3H1R1H2.run_drainSRev M.tm M.inputAlphabet M.outputAlphabet
      hb ib (List.replicate (s.length + 1) true) x.reverse t.reverse (x.drop (t.count true)).tail
    have hupd0 : update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] = fun _ => [] := by
      funext k; by_cases hk : k = M.tm.k₀
      · subst hk; simp [update]
      · simp [update, hk]
    have h9 := OMA.PneNPR1H2R3H1R3H1R1H2.run_encX M.tm M.inputAlphabet M.outputAlphabet
      hb ib (List.replicate (s.length + 1) true) t.reverse x []
    rw [hupd0] at h9
    simp only [List.append_nil] at h9
    obtain ⟨⟨sM, hrunM⟩, hsM⟩ := M.outputsFun x
    change sM ≤ M.time.eval (bitEncode x).length at hsM
    have hfx_bound : (f x).length ≤ x.length + sM * B := by
      have hlen_step := OMA.PneNPR1H2R3H1R3H1R1H2.iter_stk_len M.tm sM _ _ hrunM M.tm.k₁
      change ((haltList M.tm ((bitEncode (f x)).map M.outputAlphabet.invFun)).stk M.tm.k₁).length ≤
          ((initList M.tm ((bitEncode x).map M.inputAlphabet.invFun)).stk M.tm.k₁).length +
            sM * B at hlen_step
      have h_out_len : ((haltList M.tm ((bitEncode (f x)).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
          3 * (f x).length := by
        simp [haltList, OMA.PneNPR1H2R3H1R3H1R1H2.len_bitEncode_list]
      have h_in_len : ∀ k : M.tm.K,
          ((initList M.tm ((bitEncode x).map M.inputAlphabet.invFun)).stk k).length ≤
            3 * x.length := by
        intro k
        dsimp only [initList]
        by_cases hkk : k = M.tm.k₀
        · subst hkk
          simp [OMA.PneNPR1H2R3H1R3H1R1H2.len_bitEncode_list]
        · rw [dif_neg hkk]
          simp
      have h_in_k1 := h_in_len M.tm.k₁
      rw [h_out_len] at hlen_step
      omega
    have hrunMN := OMA.PneNPR1H2R3H1R3H1R1H2.iter_lC M.tm M.inputAlphabet M.outputAlphabet
      (List.replicate (s.length + 1) true) t.reverse (hb, ib, false, none) sM _ _ hrunM
    have hinitM :
        ({ l := some (.inl M.tm.main), var := (M.tm.initialState, hb, ib, false, none),
           stk := OMA.PneNPR1H2R3H1R3H1R1H2.mk M.tm [] [] (List.replicate (s.length + 1) true)
             [] [] [] [] [] t.reverse
             (update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀
               ((bitEncode x).map M.inputAlphabet.symm)) } : M'.Cfg) =
        OMA.PneNPR1H2R3H1R3H1R1H2.lC M.tm M.inputAlphabet M.outputAlphabet
          (List.replicate (s.length + 1) true) t.reverse
          (hb, ib, false, none) (initList M.tm ((bitEncode x).map M.inputAlphabet.invFun)) := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext k
      rcases k with (_ | _ | _ | _ | _ | _ | _ | _ | _) | k
      all_goals try rfl
      by_cases hk : k = M.tm.k₀
      · subst hk
        simp [OMA.PneNPR1H2R3H1R3H1R1H2.mk, update, initList]
      · simp [OMA.PneNPR1H2R3H1R3H1R1H2.mk, update, initList, hk]
    have hhaltM :
        OMA.PneNPR1H2R3H1R3H1R1H2.lC M.tm M.inputAlphabet M.outputAlphabet
          (List.replicate (s.length + 1) true) t.reverse
          (hb, ib, false, none) (haltList M.tm ((bitEncode (f x)).map M.outputAlphabet.invFun)) =
        ({ l := some (.inr .postM), var := (M.tm.initialState, hb, ib, false, none),
           stk := OMA.PneNPR1H2R3H1R3H1R1H2.mk M.tm [] [] (List.replicate (s.length + 1) true)
             [] [] [] [] [] t.reverse
             (update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₁
               ((bitEncode (f x)).map M.outputAlphabet.symm)) } : M'.Cfg) := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext k
      rcases k with (_ | _ | _ | _ | _ | _ | _ | _ | _) | k
      all_goals try rfl
      by_cases hk : k = M.tm.k₁
      · subst hk
        simp [OMA.PneNPR1H2R3H1R3H1R1H2.mk, update, haltList]
      · simp [OMA.PneNPR1H2R3H1R3H1R1H2.mk, update, haltList, hk]
    have h10 := OMA.PneNPR1H2R3H1R3H1R1H2.run_postM M.tm M.inputAlphabet M.outputAlphabet
      hb ib (List.replicate (s.length + 1) true) t.reverse (f x) []
    simp only [List.append_nil] at h10
    have h11 := OMA.PneNPR1H2R3H1R3H1R1H2.run_catT M.tm M.inputAlphabet M.outputAlphabet
      hb ib (List.replicate (s.length + 1) true) (f x).reverse t.reverse [ib, hb]
    simp only [List.length_reverse, List.reverse_reverse] at h11
    have h12 := OMA.PneNPR1H2R3H1R3H1R1H2.run_catFX M.tm M.inputAlphabet M.outputAlphabet
      hb ib (List.replicate (s.length + 1) true) (f x).reverse (t ++ [ib, hb])
    simp only [List.length_reverse, List.reverse_reverse] at h12
    have hfull_eq : f x ++ (t ++ [ib, hb]) = full := (List.append_assoc (f x) t [ib, hb]).symm
    rw [hfull_eq] at h12
    obtain ⟨stCap, cRem, sfRem, hstCap, hcRem, hsfRem, h13⟩ :=
      OMA.PneNPR1H2R3H1R3H1R1H2.run_takeCap M.tm M.inputAlphabet M.outputAlphabet
        hb ib (s.length + 1) full []
    have hres_eq : full.take (s.length + 1) = res := rfl
    simp only [List.append_nil, hres_eq] at h13
    have h14 := OMA.PneNPR1H2R3H1R3H1R1H2.run_drainCap M.tm M.inputAlphabet M.outputAlphabet
      hb ib res.reverse sfRem cRem
    have h15 := OMA.PneNPR1H2R3H1R3H1R1H2.run_drainSFwd M.tm M.inputAlphabet M.outputAlphabet
      hb ib res.reverse sfRem
    have h16 := OMA.PneNPR1H2R3H1R3H1R1H2.run_encOut M.tm M.inputAlphabet M.outputAlphabet
      hb ib res []
    simp only [List.append_nil] at h16
    refine ⟨(res.length + 1) + (sfRem.length + 1) + (cRem + 1) + stCap +
        ((f x).length + 1) + (t.length + 1) + ((f x).length + 1) + sM +
        (x.length + 1) + ((x.drop (t.count true)).tail.length + 1) + (t.count true + 1) +
        (x.length + 1) + (t.length + 1) + (s.tail.length / 2 + 1) +
        (s.tail.length + 1) + (s.tail.length + 1) + 1, ?_, ?_⟩
    · set L := (bitEncode s).length
      have htail_le : s.tail.length ≤ s.length := by cases s <;> simp
      have hx_le : x.length ≤ s.length := by
        dsimp only [x]
        rw [List.length_take]
        omega
      have ht_le : t.length ≤ s.length := by
        dsimp only [t]
        rw [List.length_drop]
        omega
      have hcnt_le : t.count true ≤ t.length := List.count_le_length
      have hdrop_le : (x.drop (t.count true)).tail.length ≤ x.length := by
        rw [List.length_tail, List.length_drop]
        omega
      have hres_le : res.length ≤ s.length + 1 := by
        dsimp only [res]
        rw [List.length_take]
        omega
      have hfull_len : full.length = (f x).length + t.length + 2 := by
        dsimp only [full]
        simp [List.length_append]
        omega
      have hLx_le : (bitEncode x).length ≤ L := by omega
      have hsM_le : sM ≤ M.time.eval L :=
        le_trans hsM (OMA.PneNPR1H2R3H1R3H1R1H2.poly_mono M.time hLx_le)
      have hfx_le : (f x).length ≤ s.length + M.time.eval L * B :=
        le_trans hfx_bound (Nat.add_le_add hx_le (Nat.mul_le_mul_right B hsM_le))
      have hQ : Q.eval L = (3 * B + 1) * M.time.eval L + 16 * L + 25 := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
      rw [hQ]
      have h3B : (3 * B + 1) * M.time.eval L = 3 * (M.time.eval L * B) + M.time.eval L := by ring
      omega
    · rw [hinit, Function.iterate_add_apply, Function.iterate_one]
      erw [h1]
      rw [Function.iterate_add_apply]; erw [h2]
      rw [Function.iterate_add_apply]; erw [h3]
      rw [Function.iterate_add_apply]; erw [h4]
      rw [Function.iterate_add_apply]; erw [h5]
      rw [Function.iterate_add_apply]; erw [h6]
      rw [Function.iterate_add_apply]; erw [h7]
      rw [Function.iterate_add_apply]; erw [h8]
      rw [Function.iterate_add_apply]; erw [h9]
      rw [Function.iterate_add_apply]; erw [hinitM, hrunMN, hhaltM]
      rw [Function.iterate_add_apply]; erw [h10]
      rw [Function.iterate_add_apply]; erw [h11]
      rw [Function.iterate_add_apply]; erw [h12]
      rw [Function.iterate_add_apply]; erw [h13]
      rw [Function.iterate_add_apply]; erw [h14]
      rw [Function.iterate_add_apply]; erw [h15]
      exact h16
  refine ⟨⟨Classical.choose h_ex, ?_⟩, (Classical.choose_spec h_ex).1⟩
  have hspec := (Classical.choose_spec h_ex).2
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode s) = bitEncode s := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode res) = bitEncode res := List.map_id _
  exact (congrArg (fun l : List Bool =>
    (flip bind M'.step)^[Classical.choose h_ex] (some (initList M' l))) hin).trans
    (hspec.trans (congrArg (fun l => some (haltList M' l)) hout.symm))
