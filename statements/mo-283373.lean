import Mathlib.Logic.ExistsUnique

/-!
# Undetermined copy/diagonalize games without CH
Source: Noah Schweber, MathOverflow question 283373 (2017, CC BY-SA 3.0).
https://mathoverflow.net/questions/283373
Formalization: @lee-pedri

By first-order completeness, ZFC proves the sentence iff it holds in every
set-sized model of ZFC (a countable countermodel would suffice). In particular
we do not restrict to transitive models or to models with standard omega.
Only the formula codes for the two axiom schemes are external. All ordinals,
finite positions, plays, isomorphisms and strategies below are internal sets.
The ambient relation E interprets membership, with ordinary equality.
-/

namespace OMA.S_mo_283373

inductive Fml where
  | eqv : Nat → Nat → Fml
  | mem : Nat → Nat → Fml
  | neg : Fml → Fml
  | conj : Fml → Fml → Fml
  | ex : Nat → Fml → Fml

variable {M : Type} (E : M → M → Prop)

def assign (v : Nat → M) (i : Nat) (x : M) : Nat → M :=
  fun j => if j = i then x else v j

def holds : Fml → (Nat → M) → Prop
  | .eqv i j, v => v i = v j
  | .mem i j, v => E (v i) (v j)
  | .neg p, v => ¬ holds p v
  | .conj p q, v => holds p v ∧ holds q v
  | .ex i p, v => ∃ x, holds p (assign v i x)

def sub (a b : M) : Prop := ∀ x, E x a → E x b

def empty (a : M) : Prop := ∀ x, ¬ E x a

def pair (a b p : M) : Prop := ∀ z, E z p ↔ z = a ∨ z = b

def opair (a b p : M) : Prop :=
  ∃ s t, pair E a a s ∧ pair E a b t ∧ pair E s t p

def value (f a b : M) : Prop := ∃ p, E p f ∧ opair E a b p

def successor (a b : M) : Prop := ∀ z, E z b ↔ E z a ∨ z = a

def inductiveSet (a : M) : Prop :=
  (∃ z, empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, successor E x y ∧ E y a

def omegaSet (w : M) : Prop :=
  inductiveSet E w ∧ ∀ a, inductiveSet E a → sub E w a

-- Variables 0 and 1 stand for the input and output. All other free
-- variables range over arbitrary parameters, not just definable ones.
def schemes : Prop :=
  ∀ (p : Fml) (v : Nat → M) (a : M),
    (∃ b, ∀ x, E x b ↔ E x a ∧ holds E p (assign v 0 x)) ∧
    ((∀ x, E x a → ∃! y, holds E p (assign (assign v 0 x) 1 y)) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ holds E p (assign (assign v 0 x) 1 y))

def modelsZFC : Prop :=
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, empty E a) ∧
  (∀ a b, ∃ p, pair E a b p) ∧
  (∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y) ∧
  (∀ a, ∃ b, ∀ x, E x b ↔ sub E x a) ∧
  (∃ a, inductiveSet E a) ∧
  (∀ a, ¬ empty E a → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a) ∧
  (∀ a, (∀ x, E x a → ¬ empty E x) →
    ∃ f, ∀ x, E x a → ∃! y, E y x ∧ value E f x y) ∧
  schemes E

def transSet (a : M) : Prop := ∀ x, E x a → sub E x a

def ordinalSet (a : M) : Prop :=
  transSet E a ∧ (∀ x, E x a → transSet E x) ∧
  ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x

-- An injection into b, with domain specified by a formula.
def embeds (D : M → Prop) (b : M) : Prop :=
  ∃ f, (∀ x, D x → ∃! y, E y b ∧ value E f x y) ∧
    ∀ x z y, D x → D z → E y b → value E f x y → value E f z y → x = z

def subsetOmegaOne (w K : M) : Prop :=
  ∀ a, E a K → ordinalSet E a ∧ embeds E (fun x => E x a) w

-- A board is a finite set of triples (i,x,y) recording x ≤ᵢ y.
-- Each component is labelled by an initial segment of omega, including
-- the empty segment. Player I uses only index 0. II uses the whole array.
def triple (i x y p : M) : Prop :=
  ∃ q, opair E x y q ∧ opair E i q p

def edge (B i x y : M) : Prop := ∃ p, E p B ∧ triple E i x y p

def onBoard (B i x : M) : Prop := edge E B i x x

def board (w : M) (first : Bool) (B : M) : Prop :=
  (∃ n, E n w ∧ embeds E (fun p => E p B) n) ∧
  (∀ p, E p B → ∃ i x y, E i w ∧ (first = true → empty E i) ∧
    E x w ∧ E y w ∧ triple E i x y p ∧ onBoard E B i x ∧ onBoard E B i y) ∧
  (∀ i x y, onBoard E B i x → E y x → onBoard E B i y) ∧
  (∀ i x y, onBoard E B i x → onBoard E B i y → edge E B i x y ∨ edge E B i y x) ∧
  (∀ i x y, edge E B i x y → edge E B i y x → x = y) ∧
  ∀ i x y z, edge E B i x y → edge E B i y z → edge E B i x z

-- Inclusion preserves every old comparison by totality and antisymmetry.
-- New points may be inserted anywhere. Equality of boards permits passing.
def stream (w : M) (first : Bool) (s : M) : Prop :=
  (∀ p, E p s → ∃ t B, E t w ∧ opair E t B p) ∧
  (∀ t, E t w → ∃! B, value E s t B) ∧
  (∀ t B, value E s t B → board E w first B) ∧
  ∀ t u B C, E t u → value E s t B → value E s u C → sub E B C

def finalEdge (s i x y : M) : Prop :=
  ∃ t B, value E s t B ∧ edge E B i x y

def hasType (s i a : M) : Prop :=
  let R := finalEdge E s i
  ∃ f, (∀ x, R x x → ∃! u, E u a ∧ value E f x u) ∧
    (∀ u, E u a → ∃ x, R x x ∧ value E f x u) ∧
    ∀ x y u v, R x x → R y y → E u a → E v a →
      value E f x u → value E f y v → (R x y ↔ u = v ∨ E u v)

def secondWins (w K A B : M) : Prop :=
  (∀ i, E i w → ∃ a, E a K ∧ hasType E B i a) ∧
  ∀ z a, empty E z → E a K → hasType E A z a → ∃ i, E i w ∧ hasType E B i a

-- Restrict a stream to all previous rounds, optionally including this one.
def history (s t : M) (includeNow : Bool) (h : M) : Prop :=
  ∀ p, E p h ↔ E p s ∧ ∃ u C, opair E u C p ∧ (E u t ∨ (includeNow = true ∧ u = t))

-- At round t player II sees I's new position. I sees only earlier rounds.
-- A strategy is an internal table on history pairs. A missing, ambiguous or
-- illegal entry defaults to a pass. Thus every table acts as a strategy,
-- and every ordinary legal strategy has a table.
def follows (w : M) (first : Bool) (A B S : M) : Prop :=
  ∀ t, E t w → ∀ h g p, history E A t (!first) h → history E B t false g →
    opair E h g p →
    let s := if first then A else B
    let legal := fun C => board E w first C ∧
      ∀ u D, E u t → value E s u D → sub E D C
    let requested := fun C => legal C ∧ value E S p C
    ∀ C, value E s t C →
      ((∃! D, requested D) → requested C) ∧
      (¬ (∃! D, requested D) → ∀ x, E x C ↔ ∃ u D, E u t ∧ value E s u D ∧ E x D)

def undetermined (w K : M) : Prop :=
  (∀ S, ∃ A B, stream E w true A ∧ stream E w false B ∧
    follows E w true A B S ∧ secondWins E w K A B) ∧
  (∀ S, ∃ A B, stream E w true A ∧ stream E w false B ∧
    follows E w false A B S ∧ ¬ secondWins E w K A B)

theorem main :
    ∀ (M : Type) (memRel : M → M → Prop), modelsZFC memRel →
      ∃ w K, omegaSet memRel w ∧ subsetOmegaOne memRel w K ∧
        undetermined memRel w K := by
  sorry

end OMA.S_mo_283373
