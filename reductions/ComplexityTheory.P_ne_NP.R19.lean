import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.P_ne_NP.R19 of ComplexityTheory.P_ne_NP
-- Agent: gemini-task
-- Model: gemini-4-neon

/-!
# Cook–Reckhow proof complexity reduction for `P ≠ NP`

By Cook and Reckhow (1979), `NP = coNP` holds if and only if every nonempty language in `coNP`
admits a **polynomially bounded proof system**—a polynomial-time surjective map
`f : List Bool → List Bool` onto `{x | T x = true}` together with a polynomial `p` such that every
`x ∈ T` has a proof `π` of length `|π| ≤ p(|x|)` with `f π = x`.

Contrapositively, exhibiting a single nonempty language `T ∈ coNP` (such as `TAUT` or `UNSAT`)
that has no polynomially bounded proof system (`H1`) implies `NP ≠ coNP`, and hence `P ≠ NP`.

Inside `main`, we directly prove closure of `P` under complement (`mem_P_compl`, without using the
upstream `sorry` lemma `coP_eq_P`) and show that under `P = NP`, every nonempty `T ∈ coNP` lies in
`P` and therefore admits the linearly bounded (`p = X`) self-validating proof system
`π ↦ if T π = true then π else x₀` (`H2`), contradicting `H1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R19

open ComplexityTheory

/-- Cook–Reckhow open core: some nonempty `coNP` language has no polynomially bounded proof system
(every polynomial-time proof system requires super-polynomial proof lengths). -/
def H1 : Prop :=
  ∃ T : DecisionProblem, T ∈ coNP ∧ (∃ x₀ : List Bool, T x₀ = true) ∧
    ∀ f : List Bool → List Bool, IsPolyTime f →
      (∀ x : List Bool, T x = true ↔ ∃ π : List Bool, f π = x) →
      ∀ p : Polynomial ℕ, ∃ x : List Bool, T x = true ∧
        ∀ π : List Bool, f π = x → p.eval x.length < π.length

/-- Polynomial-time bridge: for any polynomial-time decider `T` and fixed witness `x₀`, the
self-validating proof system `π ↦ if T π = true then π else x₀` is polynomial-time computable. -/
def H2 : Prop :=
  ∀ (T : DecisionProblem) (x₀ : List Bool), IsPolyTime T →
    IsPolyTime (fun π : List Bool => if T π = true then π else x₀)

private lemma mem_P_compl {L : DecisionProblem} (hL : L ∈ P) : Lᶜ ∈ P := by
  rcases hL with ⟨⟨⟨m, i, o⟩, t, h⟩⟩
  exact ⟨⟨⟨m, i, o.trans .boolNot⟩, t, fun a => by
    simpa [BitstringEncoding.toEncoding] using h a⟩⟩

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2 hPeqNP
  rcases h1 with ⟨T, hTcoNP, ⟨x₀, hx₀⟩, hno⟩
  have hTcNP : Tᶜ ∈ NP := hTcoNP
  have hTcP : Tᶜ ∈ P := hPeqNP.symm ▸ hTcNP
  have hTP : T ∈ P := by
    have h := mem_P_compl hTcP
    simpa using h
  let f : List Bool → List Bool := fun π => if T π = true then π else x₀
  have hf : IsPolyTime f := h2 T x₀ hTP
  have hrange : ∀ x : List Bool, T x = true ↔ ∃ π : List Bool, f π = x := by
    intro x
    constructor
    · intro hx
      exact ⟨x, by simp [f, hx]⟩
    · rintro ⟨π, hπ⟩
      dsimp [f] at hπ
      by_cases hTπ : T π = true
      · rw [if_pos hTπ] at hπ
        simpa [hπ] using hTπ
      · rw [if_neg hTπ] at hπ
        simpa [hπ] using hx₀
  obtain ⟨x, hx, hlen⟩ := hno f hf hrange Polynomial.X
  have hfx : f x = x := by simp [f, hx]
  have hlt := hlen x hfx
  simp only [Polynomial.eval_X] at hlt
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R19
