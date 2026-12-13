import Mathlib.Logic.ExistsUnique

/-!
# A model with 𝔭 < 𝔟 < 𝔮
Source: Alexander Osipov, MathOverflow 301240 (2018, CC BY-SA 4.0)
https://mathoverflow.net/questions/301240
Credit: @lee-pedri

We take "set theory" in the usual sense of ZFC. The final min question
in the post is the complementary formulation: since 𝔭 ≤ 𝔟, the minimum
of 𝔟 and 𝔮 lies outside {𝔭, 𝔮} exactly when 𝔭 < 𝔟 < 𝔮.

E is membership in an arbitrary first-order model, not necessarily transitive
or ω-standard. Only syntax for the axiom schemes is external. In particular
injections, finite subfamilies, reals and sequences of open sets are internal.
The elementary satisfaction and ZFC definitions below adapt the encoding in
@lee-pedri's statements/mo-283373.lean and are self-contained.
-/

namespace OMA.S_mo_301240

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

-- A function is its graph of Kuratowski pairs, with exactly the given domain.
def graphOn (f a : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ opair E x y p) ∧
  ∀ x, E x a → ∃! y, value E f x y

def maps (f a b : M) : Prop :=
  graphOn E f a ∧ ∀ x y, value E f x y → E y b

-- Only cardinalities matter. Any set can represent its own cardinality.
def sizeLE (a b : M) : Prop :=
  ∃ f, maps E f a b ∧ ∀ x y z, value E f x z → value E f y z → x = y

def sizeLT (a b : M) : Prop := sizeLE E a b ∧ ¬ sizeLE E b a

def leastSize (P : M → Prop) (a : M) : Prop :=
  P a ∧ ∀ b, P b → sizeLE E a b

def finiteIn (w a : M) : Prop := ∃ n, E n w ∧ sizeLE E a n

def infinitePart (w a : M) : Prop := sub E a w ∧ ¬ finiteIn E w a

def almostSubset (w a b : M) : Prop :=
  ∃ d, finiteIn E w d ∧ ∀ x, E x a → ¬ E x b → E x d

-- 𝔭. The intersection of an empty subfamily is understood relative to ω.
def centeredWithoutPseudo (w F : M) : Prop :=
  (∀ a, E a F → infinitePart E w a) ∧
  (∀ G, sub E G F → finiteIn E w G →
    ∃ s, infinitePart E w s ∧ ∀ a, E a G → sub E s a) ∧
  ¬ ∃ s, infinitePart E w s ∧ ∀ a, E a F → almostSubset E w s a

-- 𝔟. For von Neumann naturals, k ∈ n means k < n.
def eventuallyLE (w f g : M) : Prop :=
  ∃ k, E k w ∧ ∀ n i j, E n w → ¬ E n k →
    value E f n i → value E g n j → i = j ∨ E i j

def unboundedFamily (w B : M) : Prop :=
  (∀ f, E f B → maps E f w w) ∧
  ¬ ∃ g, maps E g w w ∧ ∀ f, E f B → eventuallyLE E w f g

-- Any dense strict linear order without endpoints on ω is a copy of ℚ.
-- Its nonempty proper lower cuts without a maximum give the real line.
def rationalOrder (w r : M) : Prop :=
  (∀ p, E p r → ∃ i j, E i w ∧ E j w ∧ opair E i j p) ∧
  (∀ i, E i w → ¬ value E r i i) ∧
  (∀ i j k, value E r i j → value E r j k → value E r i k) ∧
  (∀ i j, E i w → E j w → i = j ∨ value E r i j ∨ value E r j i) ∧
  (∀ i j, value E r i j → ∃ k, value E r i k ∧ value E r k j) ∧
  ∀ i, E i w → ∃ j k, value E r j i ∧ value E r i k

def realCut (w r x : M) : Prop :=
  sub E x w ∧ ¬ empty E x ∧ ¬ sub E w x ∧
  (∀ i j, value E r i j → E j x → E i x) ∧
  ∀ i, E i x → ∃ j, E j x ∧ value E r i j

-- Basic clopen tests on cuts would give the wrong topology at rational cuts.
-- Instead use open intervals (a,b) in the full real line, intersected with X.
def between (a x b : M) : Prop :=
  sub E a x ∧ a ≠ x ∧ sub E x b ∧ x ≠ b

def openIn (w r X U : M) : Prop :=
  sub E U X ∧ ∀ x, E x U →
    ∃ a b, realCut E w r a ∧ realCut E w r b ∧ between E a x b ∧
      ∀ y, E y X → between E a y b → E y U

-- Every subset of X is relatively Gδ (equivalently, relatively Fσ).
def qSet (w r X : M) : Prop :=
  (∀ x, E x X → realCut E w r x) ∧
  ∀ Y, sub E Y X → ∃ u, graphOn E u w ∧
    (∀ n U, value E u n U → openIn E w r X U) ∧
    ∀ x, E x X → (E x Y ↔ ∀ n U, value E u n U → E x U)

-- 𝔮 is the first size at or above which there are NO Q-sets.
-- This is not 𝔮₀, the smallest size of a non-Q-set.
def qThreshold (w r q : M) : Prop :=
  ¬ ∃ X, qSet E w r X ∧ sizeLE E q X

theorem main :
    ∃ (M : Type) (memRel : M → M → Prop), modelsZFC memRel ∧
      ∃ w r p b q, omegaSet memRel w ∧ rationalOrder memRel w r ∧
        leastSize memRel (centeredWithoutPseudo memRel w) p ∧
        leastSize memRel (unboundedFamily memRel w) b ∧
        leastSize memRel (qThreshold memRel w r) q ∧
        sizeLT memRel p b ∧ sizeLT memRel b q := by
  sorry

end OMA.S_mo_301240
