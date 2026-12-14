import FormalConjectures.Wikipedia.BusyBeaver

/-!
SPDX-License-Identifier: Apache-2.0
Original proof: Ian Qvist (@Genbox).
Previous shorter proofs: @MMexicann, @thatoneguy006, @bamlokiAT.
Simplified via direct pointed relabelling, `ENat.ne_top_iff_exists`, and `Set.Finite.of_finite_image`.
-/

open Turing Turing.BusyBeaver Machine

theorem OMA.solution : type_of% @BusyBeaver.sanity_check := by
  intro n _
  have pt {α : Type} [Fintype α] [Inhabited α] {m : ℕ} [NeZero m] (h : Fintype.card α = m) :
      ∃ e : α ≃ Fin m, e default = default :=
    let e := Fintype.equivFinOfCardEq h
    ⟨e.trans (.swap (e default) default), by simp⟩
  let S := {k : ℕ | ∃ C : BusyBeaver.Candidate n, C.M.haltingNumber = ↑k}
  have he : {t | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting), M.haltingNumber = t} =
      ((↑) : ℕ → ℕ∞) '' S := by
    ext t; constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨k, hk⟩ := (isHalting_iff_exists_haltsAt M).mp hM
      obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp <|
        ne_top_of_le_ne_top (ENat.natCast_ne_top k) (sInf_le ⟨k, hk, rfl⟩ : M.haltingNumber ≤ k)
      exact ⟨l, ⟨⟨Fin 2, Fin n, inferInstance, by simp, inferInstance, inferInstance,
        by simp, inferInstance, M, hM⟩, hl.symm⟩, hl⟩
    · rintro ⟨k, ⟨C, hC⟩, rfl⟩
      obtain ⟨eΓ, hΓ⟩ := pt C.Γ_card
      obtain ⟨eΛ, hΛ⟩ := pt C.Λ_card
      let M' : Machine (Fin 2) (Fin n) := fun q a => (C.M (eΛ.symm q) (eΓ.symm a)).map
        fun (q', s) => (q'.map eΛ, ⟨eΓ s.symbol, s.dir⟩)
      have hs : Function.Semiconj (Option.map fun c : Cfg C.Γ C.Λ => ⟨c.q.map eΛ, c.tape.map ⟨eΓ, hΓ⟩⟩)
          (·.bind C.M.step) (·.bind M'.step) := by
        rintro (_ | ⟨_ | q, t⟩) <;> try rfl
        simp only [Option.bind_some, Option.map_some, step, M', Tape.map_fst, Equiv.symm_apply_apply]
        rcases C.M q t.head with _ | ⟨q', s, d⟩ <;> simp [Tape.map_move, Tape.map_write]
      have halts (m : ℕ) : M'.HaltsAfter (init []) m ↔ C.M.HaltsAfter (init []) m := by
        simpa [HaltsAfter, multiStep, init, hΛ, Tape.map_mk₁] using
          (congrArg (· = none) (hs.iterate_right (m + 1) (some (init [])))).symm
      exact ⟨M', by simpa [isHalting_iff_exists_haltsAt, halts] using C.M_isHalting,
        by simpa [haltingNumber, halts] using hC⟩
  have : Finite (Stmt (Fin 2)) := Finite.of_injective (fun s => (s.symbol, s.dir = .left))
    (by rintro ⟨_, d⟩ ⟨_, e⟩; cases d <;> cases e <;> simp)
  have : Finite (Machine (Fin 2) (Fin n)) := by unfold Machine; infer_instance
  rw [BusyBeaver.BB, ENat.natCast_sSup <| (Set.Finite.of_finite_image (f := ((↑) : ℕ → ℕ∞))
    (he ▸ (Set.finite_range haltingNumber).subset fun _ ⟨M, _, h⟩ => ⟨M, h⟩)
    Nat.cast_injective.injOn).bddAbove, ← sSup_image, ← he]
