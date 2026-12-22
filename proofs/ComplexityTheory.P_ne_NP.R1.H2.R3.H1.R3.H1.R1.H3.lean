import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1

/-!
Step `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H3`:
Polynomial-time TM2 machine closure for assembling selector outputs across unary position tags.
Credit: @lee-pedri
-/

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PneNPR1H2R3H1R3H1R1H3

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
        let _ := M.ΛFin
        exact Finset.le_sup (f := fun l : M.Λ => pushCount (M.m l)) (Finset.mem_univ lbl)
      calc (cfg'.stk k).length
          ≤ ((TM2.stepAux (M.m lbl) cv cstk).stk k).length + s * maxPush M := h1
        _ ≤ ((cstk k).length + pushCount (M.m lbl)) + s * maxPush M :=
            Nat.add_le_add_right h2 _
        _ ≤ ((cstk k).length + maxPush M) + s * maxPush M :=
            Nat.add_le_add_right (Nat.add_le_add_left h3 _) _
        _ = (cstk k).length + (s + 1) * maxPush M := by ring

private inductive Aux
  | inp | out | yRev | yTmp | done | doneTmp | rem | remTmp | resRev
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .out, .yRev, .yTmp, .done, .doneTmp, .rem, .remTmp, .resRev},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph
  | readY | loop | encFalse | encTrue | restDone | restRem | encY | restY
  | postM | drainK1 | drainDone | drainYRev | encOut
  deriving DecidableEq

private instance : Fintype Ph :=
  ⟨{.readY, .loop, .encFalse, .encTrue, .restDone, .restRem, .encY, .restY,
    .postM, .drainK1, .drainDone, .drainYRev, .encOut},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M s₁) (lS M s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .postM)

private def prg (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .inl l => lS M (M.m l)
  | .inr .readY =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .yRev) (fun v => v.2.getD false) <|
         .push (.inl .rem) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .readY)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .loop)
  | .inr .loop =>
    .peek (.inl .rem) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encFalse)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainDone)
  | .inr .encFalse =>
    .pop (.inl .rem) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .remTmp) (fun _ => true) <|
         .push (.inr M.k₀) (fun _ => eIn.symm false) <|
         .push (.inr M.k₀) (fun _ => eIn.symm false) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encFalse)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encTrue)
  | .inr .encTrue =>
    .pop (.inl .done) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .doneTmp) (fun _ => true) <|
         .push (.inr M.k₀) (fun _ => eIn.symm false) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encTrue)
        (.pop (.inl .remTmp) (fun v _ => v) <|
         .push (.inl .done) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restDone)
  | .inr .restDone =>
    .pop (.inl .doneTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .done) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restDone)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restRem)
  | .inr .restRem =>
    .pop (.inl .remTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .rem) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restRem)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encY)
  | .inr .encY =>
    .pop (.inl .yRev) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .yTmp) (fun v => v.2.getD false) <|
         .push (.inr M.k₀) (fun _ => eIn.symm false) <|
         .push (.inr M.k₀) (fun v => eIn.symm (v.2.getD false)) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encY)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restY)
  | .inr .restY =>
    .pop (.inl .yTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .yRev) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restY)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inl M.main)
  | .inr .postM =>
    .pop (.inr M.k₁) (fun v o => (v.1, o.map eOut)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inr M.k₁) (fun v o => (v.1, o.map eOut)) <|
         .pop (.inr M.k₁) (fun v _ => v) <|
         .push (.inl .resRev) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainK1)
        (.push (.inl .resRev) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainK1)
  | .inr .drainK1 =>
    .pop (.inr M.k₁) (fun v o => (v.1, o.map fun _ => true)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainK1)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .loop)
  | .inr .drainDone =>
    .pop (.inl .done) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainDone)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainYRev)
  | .inr .drainYRev =>
    .pop (.inl .yRev) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainYRev)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encOut)
  | .inr .encOut =>
    .pop (.inl .resRev) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .out) (fun _ => false) <|
         .push (.inl .out) (fun v => v.2.getD false) <|
         .push (.inl .out) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encOut)
        (.load (fun v => (v.1, none)) <|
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
    main := .inr .readY
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M eIn eOut }

private def mk (M : FinTM2)
    (i o yr yt dn dt rm rt rr : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) :
    ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .out => o
  | .inl .yRev => yr
  | .inl .yTmp => yt
  | .inl .done => dn
  | .inl .doneTmp => dt
  | .inl .rem => rm
  | .inl .remTmp => rt
  | .inl .resRev => rr
  | .inr k => ms k

private lemma upd_inp (M : FinTM2) (i o yr yt dn dt rm rt rr i' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .inp) i' =
    mk M i' o yr yt dn dt rm rt rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_out (M : FinTM2) (i o yr yt dn dt rm rt rr o' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .out) o' =
    mk M i o' yr yt dn dt rm rt rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_yRev (M : FinTM2) (i o yr yt dn dt rm rt rr yr' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .yRev) yr' =
    mk M i o yr' yt dn dt rm rt rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_yTmp (M : FinTM2) (i o yr yt dn dt rm rt rr yt' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .yTmp) yt' =
    mk M i o yr yt' dn dt rm rt rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_done (M : FinTM2) (i o yr yt dn dt rm rt rr dn' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .done) dn' =
    mk M i o yr yt dn' dt rm rt rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_doneTmp (M : FinTM2) (i o yr yt dn dt rm rt rr dt' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .doneTmp) dt' =
    mk M i o yr yt dn dt' rm rt rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_rem (M : FinTM2) (i o yr yt dn dt rm rt rr rm' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .rem) rm' =
    mk M i o yr yt dn dt rm' rt rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_remTmp (M : FinTM2) (i o yr yt dn dt rm rt rr rt' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .remTmp) rt' =
    mk M i o yr yt dn dt rm rt' rr ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_resRev (M : FinTM2) (i o yr yt dn dt rm rt rr rr' : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inl .resRev) rr' =
    mk M i o yr yt dn dt rm rt rr' ms := by
  funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma upd_inr (M : FinTM2) (i o yr yt dn dt rm rt rr : List Bool)
    (ms : ∀ k : M.K, List (M.Γ k)) (k : M.K) (val : List (M.Γ k)) :
    update (mk M i o yr yt dn dt rm rt rr ms) (.inr k) val =
    mk M i o yr yt dn dt rm rt rr (update ms k val) := by
  funext s
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
  all_goals try simp [mk, update]
  by_cases hs : s = k
  · subst hs; simp [mk, update]
  · simp [mk, update, hs]

private def lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rm rr : List Bool) (cfg : M.Cfg) : (N M eIn eOut).Cfg :=
  { l := match cfg.l with
         | some lbl => some (.inl lbl)
         | none => some (.inr .postM)
    var := (cfg.var, none)
    stk := mk M [] [] yr [] dn [] rm [] rr cfg.stk }

private lemma stepAux_lS (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rm rr : List Bool) (stmt : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)),
      TM2.stepAux (lS M stmt) (v, none) (mk M [] [] yr [] dn [] rm [] rr S) =
        lC M eIn eOut yr dn rm rr (TM2.stepAux stmt v S) := by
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
    (yr dn rm rr : List Bool) (steps : ℕ) :
    ∀ (cfg cfg' : M.Cfg),
      (flip bind M.step)^[steps] (some cfg) = some cfg' →
      (flip bind (N M eIn eOut).step)^[steps] (some (lC M eIn eOut yr dn rm rr cfg)) =
        some (lC M eIn eOut yr dn rm rr cfg') := by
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
          (some (lC M eIn eOut yr dn rm rr ⟨some lbl, cv, cstk⟩)) =
          some (lC M eIn eOut yr dn rm rr (TM2.stepAux (M.m lbl) cv cstk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M eIn eOut yr dn rm rr (M.m lbl) cv cstk)
      rw [hstepM] at h
      rw [hstepN]
      exact ih _ cfg' h

private lemma run_readY (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (ls : List Bool) :
    ∀ (acc : List Bool) (k : ℕ),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .readY), var := (M.initialState, none),
                stk := mk M (bitEncode ls) [] acc [] [] [] (List.replicate k true) [] []
                  (fun _ => []) }) =
      some { l := some (.inr .loop), var := (M.initialState, none),
             stk := mk M [] [] (ls.reverse ++ acc) [] [] []
               (List.replicate (k + ls.length) true) [] [] (fun _ => []) } := by
  induction ls with
  | nil =>
    intro acc k
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    rw [bitEncode_nil]
    simp only [upd_inp, mk, List.head?_nil, List.tail_nil, List.reverse_nil, List.nil_append,
      Nat.add_zero]
    rfl
  | cons b r ih =>
    intro acc k
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .readY), var := (M.initialState, none),
                stk := mk M (bitEncode (b :: r)) [] acc [] [] [] (List.replicate k true) [] []
                  (fun _ => []) }) =
        some { l := some (.inr .readY), var := (M.initialState, none),
               stk := mk M (bitEncode r) [] (b :: acc) [] [] []
                 (List.replicate (k + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      rw [bitEncode_cons]
      simp only [upd_inp, upd_yRev, upd_rem, mk, List.head?_cons, List.tail_cons, BEq.rfl,
        cond_true, Option.getD_some, List.replicate_succ]
      rfl
    rw [h1, ih (b :: acc) (k + 1)]
    have hk : k + 1 + r.length = k + (r.length + 1) := by omega
    rw [hk, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_loop_zero (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rr : List Bool) :
    flip bind (N M eIn eOut).step
      (some { l := some (.inr .loop), var := (M.initialState, none),
              stk := mk M [] [] yr [] dn [] [] [] rr (fun _ => []) }) =
    some { l := some (.inr .drainDone), var := (M.initialState, none),
           stk := mk M [] [] yr [] dn [] [] [] rr (fun _ => []) } := by
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
  rfl

private lemma run_loop_succ (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rr : List Bool) (k : ℕ) :
    flip bind (N M eIn eOut).step
      (some { l := some (.inr .loop), var := (M.initialState, none),
              stk := mk M [] [] yr [] dn [] (List.replicate (k + 1) true) [] rr (fun _ => []) }) =
    some { l := some (.inr .encFalse), var := (M.initialState, none),
           stk := mk M [] [] yr [] dn [] (List.replicate (k + 1) true) [] rr (fun _ => []) } := by
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
  simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, cond_true]
  rfl

private lemma run_encFalse (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rr : List Bool) (m : ℕ) :
    ∀ (rt : ℕ) (dst : List (M.Γ M.k₀)),
      (flip bind (N M eIn eOut).step)^[m + 1]
        (some { l := some (.inr .encFalse), var := (M.initialState, none),
                stk := mk M [] [] yr [] dn [] (List.replicate m true) (List.replicate rt true) rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
      some { l := some (.inr .encTrue), var := (M.initialState, none),
             stk := mk M [] [] yr [] dn [] [] (List.replicate (rt + m) true) rr
               (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                 ((bitEncode (List.replicate m false)).map eIn.symm ++ dst)) } := by
  induction m with
  | zero =>
    intro rt dst
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [List.replicate_zero, upd_rem, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, Nat.add_zero]
    rw [bitEncode_nil]
    simp only [List.map_nil, List.nil_append]
    rfl
  | succ m ih =>
    intro rt dst
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .encFalse), var := (M.initialState, none),
                stk := mk M [] [] yr [] dn [] (List.replicate (m + 1) true)
                  (List.replicate rt true) rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inr .encFalse), var := (M.initialState, none),
               stk := mk M [] [] yr [] dn [] (List.replicate m true)
                 (List.replicate (rt + 1) true) rr
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                   (eIn.symm true :: eIn.symm false :: eIn.symm false :: dst)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [List.replicate_succ, upd_rem, upd_remTmp, upd_inr, mk, List.head?_cons,
        List.tail_cons, Option.isSome_some, cond_true, update_self, update_idem]
      rfl
    rw [h1, ih (rt + 1)]
    have hrt : rt + 1 + m = rt + (m + 1) := by omega
    rw [hrt, List.replicate_succ', bitEncode_concat, List.map_append]
    simp [List.append_assoc]

private lemma run_encTrue (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr rr : List Bool) (kRem : ℕ) (m : ℕ) :
    ∀ (dt : ℕ) (dst : List (M.Γ M.k₀)),
      (flip bind (N M eIn eOut).step)^[m + 1]
        (some { l := some (.inr .encTrue), var := (M.initialState, none),
                stk := mk M [] [] yr [] (List.replicate m true) (List.replicate dt true) []
                  (List.replicate (kRem + 1) true) rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
      some { l := some (.inr .restDone), var := (M.initialState, none),
             stk := mk M [] [] yr [] (List.replicate 1 true) (List.replicate (dt + m) true) []
               (List.replicate kRem true) rr
               (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                 ((bitEncode (List.replicate m true)).map eIn.symm ++ dst)) } := by
  induction m with
  | zero =>
    intro dt dst
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [List.replicate_zero, List.replicate_succ, upd_done, upd_remTmp, mk, List.head?_nil,
      List.tail_nil, List.tail_cons, Option.isSome_none, cond_false, Nat.add_zero]
    rw [bitEncode_nil]
    simp only [List.map_nil, List.nil_append]
    rfl
  | succ m ih =>
    intro dt dst
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .encTrue), var := (M.initialState, none),
                stk := mk M [] [] yr [] (List.replicate (m + 1) true) (List.replicate dt true) []
                  (List.replicate (kRem + 1) true) rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inr .encTrue), var := (M.initialState, none),
               stk := mk M [] [] yr [] (List.replicate m true) (List.replicate (dt + 1) true) []
                 (List.replicate (kRem + 1) true) rr
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                   (eIn.symm true :: eIn.symm true :: eIn.symm false :: dst)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [List.replicate_succ, upd_done, upd_doneTmp, upd_inr, mk, List.head?_cons,
        List.tail_cons, Option.isSome_some, cond_true, update_self, update_idem]
      rfl
    rw [h1, ih (dt + 1)]
    have hdt : dt + 1 + m = dt + (m + 1) := by omega
    rw [hdt, List.replicate_succ' (n := m) (a := true), bitEncode_concat, List.map_append]
    simp [List.append_assoc]

private lemma run_restDone (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr rt rr : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) (m : ℕ) :
    ∀ (dn : ℕ),
      (flip bind (N M eIn eOut).step)^[m + 1]
        (some { l := some (.inr .restDone), var := (M.initialState, none),
                stk := mk M [] [] yr [] (List.replicate dn true) (List.replicate m true) [] rt rr
                  ms }) =
      some { l := some (.inr .restRem), var := (M.initialState, none),
             stk := mk M [] [] yr [] (List.replicate (dn + m) true) [] [] rt rr ms } := by
  induction m with
  | zero =>
    intro dn
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [List.replicate_zero, upd_doneTmp, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, Nat.add_zero]
    rfl
  | succ m ih =>
    intro dn
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .restDone), var := (M.initialState, none),
                stk := mk M [] [] yr [] (List.replicate dn true) (List.replicate (m + 1) true) []
                  rt rr ms }) =
        some { l := some (.inr .restDone), var := (M.initialState, none),
               stk := mk M [] [] yr [] (List.replicate (dn + 1) true) (List.replicate m true) []
                 rt rr ms } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [List.replicate_succ, upd_doneTmp, upd_done, mk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true]
      rfl
    rw [h1, ih (dn + 1)]
    have hdn : dn + 1 + m = dn + (m + 1) := by omega
    rw [hdn]

private lemma run_restRem (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rr : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) (m : ℕ) :
    ∀ (rm : ℕ),
      (flip bind (N M eIn eOut).step)^[m + 1]
        (some { l := some (.inr .restRem), var := (M.initialState, none),
                stk := mk M [] [] yr [] dn [] (List.replicate rm true) (List.replicate m true) rr
                  ms }) =
      some { l := some (.inr .encY), var := (M.initialState, none),
             stk := mk M [] [] yr [] dn [] (List.replicate (rm + m) true) [] rr ms } := by
  induction m with
  | zero =>
    intro rm
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [List.replicate_zero, upd_remTmp, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, Nat.add_zero]
    rfl
  | succ m ih =>
    intro rm
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .restRem), var := (M.initialState, none),
                stk := mk M [] [] yr [] dn [] (List.replicate rm true) (List.replicate (m + 1) true)
                  rr ms }) =
        some { l := some (.inr .restRem), var := (M.initialState, none),
               stk := mk M [] [] yr [] dn [] (List.replicate (rm + 1) true) (List.replicate m true)
                 rr ms } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [List.replicate_succ, upd_remTmp, upd_rem, mk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true]
      rfl
    rw [h1, ih (rm + 1)]
    have hrm : rm + 1 + m = rm + (m + 1) := by omega
    rw [hrm]

private lemma run_encY (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (dn rm rr : List Bool) (ls : List Bool) :
    ∀ (yt : List Bool) (dst : List (M.Γ M.k₀)),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .encY), var := (M.initialState, none),
                stk := mk M [] [] ls.reverse yt dn [] rm [] rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
      some { l := some (.inr .restY), var := (M.initialState, none),
             stk := mk M [] [] [] (ls ++ yt) dn [] rm [] rr
               (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                 ((bitEncode ls).map eIn.symm ++ dst)) } := by
  induction ls using List.reverseRecOn with
  | nil =>
    intro yt dst
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [List.reverse_nil, upd_yRev, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, List.nil_append]
    rw [bitEncode_nil]
    simp only [List.map_nil, List.nil_append]
    rfl
  | append_singleton ls b ih =>
    intro yt dst
    rw [List.length_append, List.length_singleton, Nat.add_right_comm, Function.iterate_succ_apply]
    have hrev : (ls ++ [b]).reverse = b :: ls.reverse := by simp
    rw [hrev]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .encY), var := (M.initialState, none),
                stk := mk M [] [] (b :: ls.reverse) yt dn [] rm [] rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inr .encY), var := (M.initialState, none),
               stk := mk M [] [] ls.reverse (b :: yt) dn [] rm [] rr
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                   (eIn.symm true :: eIn.symm b :: eIn.symm false :: dst)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [upd_yRev, upd_yTmp, upd_inr, mk, List.head?_cons, List.tail_cons,
        Option.isSome_some, Option.getD_some, cond_true, update_self, update_idem]
      rfl
    rw [h1, ih (b :: yt)]
    rw [bitEncode_concat, List.map_append]
    simp [List.append_assoc]

private lemma run_restY (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (dn rm rr : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) (ls : List Bool) :
    ∀ (acc : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .restY), var := (M.initialState, none),
                stk := mk M [] [] acc ls dn [] rm [] rr ms }) =
      some { l := some (.inl M.main), var := (M.initialState, none),
             stk := mk M [] [] (ls.reverse ++ acc) [] dn [] rm [] rr ms } := by
  induction ls with
  | nil =>
    intro acc
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [upd_yTmp, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    intro acc
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .restY), var := (M.initialState, none),
                stk := mk M [] [] acc (b :: r) dn [] rm [] rr ms }) =
        some { l := some (.inr .restY), var := (M.initialState, none),
               stk := mk M [] [] (b :: acc) r dn [] rm [] rr ms } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [upd_yTmp, upd_yRev, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      rfl
    rw [h1, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_postM (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rm rr outL : List Bool) :
    ∃ ks : List (M.Γ M.k₁), ks.length ≤ (bitEncode outL).length ∧
      flip bind (N M eIn eOut).step
        (some { l := some (.inr .postM), var := (M.initialState, none),
                stk := mk M [] [] yr [] dn [] rm [] rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁
                    ((bitEncode outL).map eOut.symm)) }) =
      some { l := some (.inr .drainK1), var := (M.initialState, none),
             stk := mk M [] [] yr [] dn [] rm [] (outL.headD false :: rr)
               (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁ ks) } := by
  cases outL with
  | nil =>
    refine ⟨[], le_rfl, ?_⟩
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    rw [bitEncode_nil]
    simp only [List.map_nil, upd_inr, upd_resRev, mk, update_self, update_idem, List.head?_nil,
      List.tail_nil, Option.map_none, List.headD_nil]
    rfl
  | cons b rest =>
    refine ⟨(bitEncode rest).map eOut.symm, ?_, ?_⟩
    · rw [List.length_map, len_bitEncode_list, len_bitEncode_list, List.length_cons]
      omega
    · dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      rw [bitEncode_cons]
      simp only [List.map_cons, upd_inr, upd_resRev, mk, update_self, update_idem, List.head?_cons,
        List.tail_cons, Option.map_some, Equiv.apply_symm_apply, BEq.rfl, cond_true,
        Option.getD_some, List.headD_cons]
      rfl

private lemma run_drainK1 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr dn rm rr : List Bool) (ks : List (M.Γ M.k₁)) :
    (flip bind (N M eIn eOut).step)^[ks.length + 1]
      (some { l := some (.inr .drainK1), var := (M.initialState, none),
              stk := mk M [] [] yr [] dn [] rm [] rr
                (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁ ks) }) =
    some { l := some (.inr .loop), var := (M.initialState, none),
           stk := mk M [] [] yr [] dn [] rm [] rr (fun _ => []) } := by
  induction ks with
  | nil =>
    have hupd0 : update (fun s : M.K => ([] : List (M.Γ s))) M.k₁ [] = fun _ => [] := by
      funext s; by_cases hs : s = M.k₁
      · subst hs; simp [update]
      · simp [update, hs]
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [upd_inr, update_self, List.head?_nil, List.tail_nil,
      Option.map_none, Option.isSome_none, cond_false, hupd0]
    rfl
  | cons a r ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainK1), var := (M.initialState, none),
                stk := mk M [] [] yr [] dn [] rm [] rr
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁ (a :: r)) }) =
        some { l := some (.inr .drainK1), var := (M.initialState, none),
               stk := mk M [] [] yr [] dn [] rm [] rr
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₁ r) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [upd_inr, update_self, update_idem, List.head?_cons, List.tail_cons,
        Option.map_some, Option.isSome_some, cond_true]
      rfl
    rw [h1, ih]

private lemma run_drainDone (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yr rr : List Bool) (m : ℕ) :
    (flip bind (N M eIn eOut).step)^[m + 1]
      (some { l := some (.inr .drainDone), var := (M.initialState, none),
              stk := mk M [] [] yr [] (List.replicate m true) [] [] [] rr (fun _ => []) }) =
    some { l := some (.inr .drainYRev), var := (M.initialState, none),
           stk := mk M [] [] yr [] [] [] [] [] rr (fun _ => []) } := by
  induction m with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [List.replicate_zero, upd_done, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false]
    rfl
  | succ m ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainDone), var := (M.initialState, none),
                stk := mk M [] [] yr [] (List.replicate (m + 1) true) [] [] [] rr (fun _ => []) }) =
        some { l := some (.inr .drainDone), var := (M.initialState, none),
               stk := mk M [] [] yr [] (List.replicate m true) [] [] [] rr (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [List.replicate_succ, upd_done, List.head?_cons, List.tail_cons, Option.isSome_some,
        cond_true]
      rfl
    rw [h1, ih]

private lemma run_drainYRev (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (rr : List Bool) (ls : List Bool) :
    (flip bind (N M eIn eOut).step)^[ls.length + 1]
      (some { l := some (.inr .drainYRev), var := (M.initialState, none),
              stk := mk M [] [] ls [] [] [] [] [] rr (fun _ => []) }) =
    some { l := some (.inr .encOut), var := (M.initialState, none),
           stk := mk M [] [] [] [] [] [] [] [] rr (fun _ => []) } := by
  induction ls with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [upd_yRev, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    rfl
  | cons b r ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainYRev), var := (M.initialState, none),
                stk := mk M [] [] (b :: r) [] [] [] [] [] rr (fun _ => []) }) =
        some { l := some (.inr .drainYRev), var := (M.initialState, none),
               stk := mk M [] [] r [] [] [] [] [] rr (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [upd_yRev, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      rfl
    rw [h1, ih]

private lemma run_encOut (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (ls : List Bool) :
    ∀ (dst : List Bool),
      (flip bind (N M eIn eOut).step)^[ls.length + 1]
        (some { l := some (.inr .encOut), var := (M.initialState, none),
                stk := mk M [] dst [] [] [] [] [] [] ls.reverse (fun _ => []) }) =
      some (haltList (N M eIn eOut) (bitEncode ls ++ dst)) := by
  induction ls using List.reverseRecOn with
  | nil =>
    intro dst
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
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
        (some { l := some (.inr .encOut), var := (M.initialState, none),
                stk := mk M [] dst [] [] [] [] [] [] (b :: ls.reverse) (fun _ => []) }) =
        some { l := some (.inr .encOut), var := (M.initialState, none),
               stk := mk M [] (true :: b :: false :: dst) [] [] [] [] [] [] ls.reverse
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [upd_resRev, upd_out, mk, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, cond_true]
      rfl
    rw [h1, ih, bitEncode_concat, List.append_assoc]
    rfl

private lemma run_loop (D : List Bool → List Bool)
    (M : TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (bitEncode : List Bool → List Bool) D)
    (y : List Bool) (k : ℕ) :
    ∀ (i : ℕ) (acc : List Bool), i + k = y.length →
      ∃ st ≤ k * ((maxPush M.tm + 1) * M.time.eval (6 * y.length) + 10 * y.length + 20) + 1,
        (flip bind (N M.tm M.inputAlphabet M.outputAlphabet).step)^[st]
          (some { l := some (.inr .loop), var := (M.tm.initialState, none),
                  stk := mk M.tm [] [] y.reverse [] (List.replicate i true) []
                    (List.replicate k true) [] acc (fun _ => []) }) =
        some { l := some (.inr .drainDone), var := (M.tm.initialState, none),
               stk := mk M.tm [] [] y.reverse [] (List.replicate y.length true) [] [] []
                 ((List.ofFn fun j : Fin k =>
                   (D (y ++ (List.replicate (i + j.val) true ++
                     List.replicate (y.length - (i + j.val)) false))).headD false).reverse ++ acc)
                 (fun _ => []) } := by
  induction k with
  | zero =>
    intro i acc hik
    have hi : i = y.length := by omega
    subst hi
    refine ⟨1, by omega, ?_⟩
    rw [Function.iterate_one]
    have h0 := run_loop_zero M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate y.length true) acc
    simpa only [List.replicate_zero, List.ofFn_zero, List.reverse_nil, List.nil_append] using h0
  | succ k ih =>
    intro i acc hik
    let M' := N M.tm M.inputAlphabet M.outputAlphabet
    set arg := y ++ (List.replicate i true ++ List.replicate (y.length - i) false)
    have hsub : y.length - i = k + 1 := by omega
    have harg_len : (bitEncode arg).length = 6 * y.length := by
      rw [len_bitEncode_list]
      dsimp only [arg]
      simp only [List.length_append, List.length_replicate]
      omega
    have hupd0 : update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₀ [] = fun _ => [] := by
      funext s; by_cases hs : s = M.tm.k₀
      · subst hs; simp [update]
      · simp [update, hs]
    have hlp := run_loop_succ M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate i true) acc k
    have hef := run_encFalse M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate i true) acc (k + 1) 0 []
    rw [hupd0] at hef
    simp only [Nat.zero_add, List.replicate_zero, List.append_nil] at hef
    have het := run_encTrue M.tm M.inputAlphabet M.outputAlphabet y.reverse acc k i 0
      ((bitEncode (List.replicate (k + 1) false)).map M.inputAlphabet.symm)
    simp only [Nat.zero_add, List.replicate_zero] at het
    have htag : (bitEncode (List.replicate i true)).map M.inputAlphabet.symm ++
        (bitEncode (List.replicate (k + 1) false)).map M.inputAlphabet.symm =
        (bitEncode (List.replicate i true ++ List.replicate (y.length - i) false)).map
          M.inputAlphabet.symm := by
      rw [hsub, ← List.map_append, ← bitEncode_append]
    rw [htag] at het
    have hrd := run_restDone M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate k true) acc
      (update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₀
        ((bitEncode (List.replicate i true ++ List.replicate (y.length - i) false)).map
          M.inputAlphabet.symm)) i 1
    have h1i : 1 + i = i + 1 := by omega
    rw [h1i] at hrd
    have hrr := run_restRem M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate (i + 1) true) acc
      (update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₀
        ((bitEncode (List.replicate i true ++ List.replicate (y.length - i) false)).map
          M.inputAlphabet.symm)) k 0
    simp only [Nat.zero_add, List.replicate_zero] at hrr
    have hey := run_encY M.tm M.inputAlphabet M.outputAlphabet
      (List.replicate (i + 1) true) (List.replicate k true) acc y []
      ((bitEncode (List.replicate i true ++ List.replicate (y.length - i) false)).map
        M.inputAlphabet.symm)
    simp only [List.append_nil] at hey
    have harg_enc : (bitEncode y).map M.inputAlphabet.symm ++
        (bitEncode (List.replicate i true ++ List.replicate (y.length - i) false)).map
          M.inputAlphabet.symm = (bitEncode arg).map M.inputAlphabet.symm := by
      rw [← List.map_append, ← bitEncode_append]
    rw [harg_enc] at hey
    have hry := run_restY M.tm M.inputAlphabet M.outputAlphabet
      (List.replicate (i + 1) true) (List.replicate k true) acc
      (update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₀
        ((bitEncode arg).map M.inputAlphabet.symm)) y []
    simp only [List.append_nil] at hry
    obtain ⟨⟨sM, hrunM⟩, hsM⟩ := M.outputsFun arg
    change sM ≤ M.time.eval (bitEncode arg).length at hsM
    rw [harg_len] at hsM
    have hrunMN := iter_lC M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate (i + 1) true) (List.replicate k true) acc sM _ _ hrunM
    have hinitM :
        ({ l := some (.inl M.tm.main), var := (M.tm.initialState, none),
           stk := mk M.tm [] [] y.reverse [] (List.replicate (i + 1) true) []
             (List.replicate k true) [] acc
             (update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₀
               ((bitEncode arg).map M.inputAlphabet.symm)) } : M'.Cfg) =
        lC M.tm M.inputAlphabet M.outputAlphabet y.reverse (List.replicate (i + 1) true)
          (List.replicate k true) acc
          (initList M.tm ((bitEncode arg).map M.inputAlphabet.invFun)) := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
      all_goals try rfl
      by_cases hs : s = M.tm.k₀
      · subst hs; simp [mk, update, initList]
      · simp [mk, update, initList, hs]
    have hhaltM :
        lC M.tm M.inputAlphabet M.outputAlphabet y.reverse (List.replicate (i + 1) true)
          (List.replicate k true) acc
          (haltList M.tm ((bitEncode (D arg)).map M.outputAlphabet.invFun)) =
        ({ l := some (.inr .postM), var := (M.tm.initialState, none),
           stk := mk M.tm [] [] y.reverse [] (List.replicate (i + 1) true) []
             (List.replicate k true) [] acc
             (update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₁
               ((bitEncode (D arg)).map M.outputAlphabet.symm)) } : M'.Cfg) := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
      all_goals try rfl
      by_cases hs : s = M.tm.k₁
      · subst hs; simp [mk, update, haltList]
      · simp [mk, update, haltList, hs]
    have hD_len : (bitEncode (D arg)).length ≤ 6 * y.length + sM * maxPush M.tm := by
      have hlen_step := iter_stk_len M.tm sM _ _ hrunM M.tm.k₁
      change ((haltList M.tm ((bitEncode (D arg)).map M.outputAlphabet.invFun)).stk M.tm.k₁).length ≤
          ((initList M.tm ((bitEncode arg).map M.inputAlphabet.invFun)).stk M.tm.k₁).length +
            sM * maxPush M.tm at hlen_step
      have h_out : ((haltList M.tm ((bitEncode (D arg)).map M.outputAlphabet.invFun)).stk
          M.tm.k₁).length = (bitEncode (D arg)).length := by
        simp [haltList]
      have h_in : ∀ s : M.tm.K,
          ((initList M.tm ((bitEncode arg).map M.inputAlphabet.invFun)).stk s).length ≤
            6 * y.length := by
        intro s
        dsimp only [initList]
        by_cases hsk : s = M.tm.k₀
        · subst hsk
          simp [harg_len]
        · rw [dif_neg hsk]
          simp
      have h_in_k1 := h_in M.tm.k₁
      rw [h_out] at hlen_step
      omega
    obtain ⟨ks, hks_le, hpm⟩ := run_postM M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate (i + 1) true) (List.replicate k true) acc (D arg)
    have hdk := run_drainK1 M.tm M.inputAlphabet M.outputAlphabet y.reverse
      (List.replicate (i + 1) true) (List.replicate k true) ((D arg).headD false :: acc) ks
    obtain ⟨stRest, hstRest, hrunRest⟩ := ih (i + 1) ((D arg).headD false :: acc) (by omega)
    refine ⟨stRest + (ks.length + 1) + 1 + sM + (y.length + 1) + (y.length + 1) +
        (k + 1) + (i + 1) + (i + 1) + (k + 1 + 1) + 1, ?_, ?_⟩
    · have hsM_mul : sM * maxPush M.tm ≤ M.time.eval (6 * y.length) * maxPush M.tm :=
        Nat.mul_le_mul_right _ hsM
      have hstep_mul : (maxPush M.tm + 1) * M.time.eval (6 * y.length) =
          M.time.eval (6 * y.length) * maxPush M.tm + M.time.eval (6 * y.length) := by ring
      have hmul_k : (k + 1) * ((maxPush M.tm + 1) * M.time.eval (6 * y.length) +
          10 * y.length + 20) =
          k * ((maxPush M.tm + 1) * M.time.eval (6 * y.length) + 10 * y.length + 20) +
          ((maxPush M.tm + 1) * M.time.eval (6 * y.length) + 10 * y.length + 20) := by ring
      omega
    · rw [Function.iterate_add_apply, Function.iterate_one]
      erw [hlp]
      rw [Function.iterate_add_apply]; erw [hef]
      rw [Function.iterate_add_apply]; erw [het]
      rw [Function.iterate_add_apply]; erw [hrd]
      rw [Function.iterate_add_apply]; erw [hrr]
      rw [Function.iterate_add_apply]; erw [hey]
      rw [Function.iterate_add_apply]; erw [hry]
      rw [Function.iterate_add_apply]; erw [hinitM, hrunMN, hhaltM]
      rw [Function.iterate_add_apply, Function.iterate_one]; erw [hpm]
      rw [Function.iterate_add_apply]; erw [hdk]
      rw [hrunRest]
      have hof :
          (List.ofFn fun j : Fin (k + 1) =>
            (D (y ++ (List.replicate (i + j.val) true ++
              List.replicate (y.length - (i + j.val)) false))).headD false) =
          (D arg).headD false ::
          (List.ofFn fun j : Fin k =>
            (D (y ++ (List.replicate (i + 1 + j.val) true ++
              List.replicate (y.length - (i + 1 + j.val)) false))).headD false) := by
        rw [List.ofFn_succ]
        congr 1
        apply congrArg List.ofFn
        funext j
        have heq : i + j.succ.val = i + 1 + j.val := by simp [Fin.val_succ]; omega
        rw [heq]
      rw [hof, List.reverse_cons, List.append_assoc, List.singleton_append]

end OMA.PneNPR1H2R3H1R3H1R1H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1.H3 := by
  intro D hD
  obtain ⟨M⟩ := hD
  let M' := OMA.PneNPR1H2R3H1R3H1R1H3.N M.tm M.inputAlphabet M.outputAlphabet
  let B := OMA.PneNPR1H2R3H1R3H1R1H3.maxPush M.tm
  let Q : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C (B + 1) * M.time.comp (Polynomial.C 2 * Polynomial.X) +
      Polynomial.C 10 * Polynomial.X + Polynomial.C 20) +
    Polynomial.C 4 * Polynomial.X + Polynomial.C 10
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Q
    outputsFun := fun y => ?_
  }⟩
  set res := List.ofFn fun i : Fin y.length =>
    (D (y ++ (List.replicate i.val true ++ List.replicate (y.length - i.val) false))).headD false
  have hL : (bitEncode y).length = 3 * y.length :=
    OMA.PneNPR1H2R3H1R3H1R1H3.len_bitEncode_list y
  have h_ex : ∃ steps ≤ Q.eval (bitEncode y).length,
      (flip bind M'.step)^[steps] (some (initList M' (bitEncode y))) =
        some (haltList M' (bitEncode res)) := by
    have hinit : initList M' (bitEncode y) =
        { l := some (.inr .readY), var := (M.tm.initialState, none),
          stk := OMA.PneNPR1H2R3H1R3H1R1H3.mk M.tm (bitEncode y) [] [] [] [] [] [] [] []
            (fun _ => []) } := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext k
      rcases k with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
    have h1 := OMA.PneNPR1H2R3H1R3H1R1H3.run_readY M.tm M.inputAlphabet M.outputAlphabet y [] 0
    simp only [List.append_nil, List.replicate_zero, Nat.zero_add] at h1
    obtain ⟨stLoop, hstLoop, h2⟩ := OMA.PneNPR1H2R3H1R3H1R1H3.run_loop D M y y.length 0 []
      (Nat.zero_add y.length)
    simp only [List.replicate_zero, Nat.zero_add, List.append_nil] at h2
    have hres_eq : (List.ofFn fun j : Fin y.length =>
        (D (y ++ (List.replicate j.val true ++
          List.replicate (y.length - j.val) false))).headD false) = res := rfl
    rw [hres_eq] at h2
    have h3 := OMA.PneNPR1H2R3H1R3H1R1H3.run_drainDone M.tm M.inputAlphabet M.outputAlphabet
      y.reverse res.reverse y.length
    have h4 := OMA.PneNPR1H2R3H1R3H1R1H3.run_drainYRev M.tm M.inputAlphabet M.outputAlphabet
      res.reverse y.reverse
    simp only [List.length_reverse] at h4
    have h5 := OMA.PneNPR1H2R3H1R3H1R1H3.run_encOut M.tm M.inputAlphabet M.outputAlphabet res []
    simp only [List.append_nil] at h5
    refine ⟨(res.length + 1) + (y.length + 1) + (y.length + 1) + stLoop + (y.length + 1), ?_, ?_⟩
    · set L := (bitEncode y).length
      have hres_len : res.length = y.length := List.length_ofFn
      have h2L : 2 * L = 6 * y.length := by omega
      have hQ : Q.eval L =
          L * ((B + 1) * M.time.eval (2 * L) + 10 * L + 20) + 4 * L + 10 := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_comp]
      rw [hQ, h2L]
      have hB : OMA.PneNPR1H2R3H1R3H1R1H3.maxPush M.tm = B := rfl
      rw [hB] at hstLoop
      have hyL : y.length ≤ L := by omega
      have hmul_le :
          y.length * ((B + 1) * M.time.eval (6 * y.length) + 10 * y.length + 20) ≤
          L * ((B + 1) * M.time.eval (6 * y.length) + 10 * L + 20) :=
        Nat.mul_le_mul hyL (by omega)
      omega
    · rw [hinit, Function.iterate_add_apply]
      erw [h1]
      rw [Function.iterate_add_apply]; erw [h2]
      rw [Function.iterate_add_apply]; erw [h3]
      rw [Function.iterate_add_apply]; erw [h4]
      exact h5
  refine ⟨⟨Classical.choose h_ex, ?_⟩, (Classical.choose_spec h_ex).1⟩
  have hspec := (Classical.choose_spec h_ex).2
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode y) = bitEncode y := List.map_id _
  have hout : List.map (Equiv.refl Bool).invFun (bitEncode res) = bitEncode res := List.map_id _
  exact (congrArg (fun l : List Bool =>
    (flip bind M'.step)^[Classical.choose h_ex] (some (initList M' l))) hin).trans
    (hspec.trans (congrArg (fun l => some (haltList M' l)) hout.symm))
