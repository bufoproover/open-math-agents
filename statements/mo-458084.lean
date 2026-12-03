import Mathlib

/-!
# Can well-ordering of the universe due to global choice survive extensive failure of Extensionality?

Source: https://mathoverflow.net/questions/458084
Credit: @bufoproover

Start with ZF, omit Extensionality, and use Collection and Separation in place
of Replacement. Retain Foundation. Replace Power Set by the assertion that for
every set X there is a set Y such that, for every set S whose members all belong
to X, some member of Y has exactly the same members as S. Add a primitive total
unary function C. For every nonempty X require C(X) ∈ X, and for every empty X
require C(X) = X. Is the well-ordering of the universe a theorem of this theory?

All set quantifiers range over the objects of the first-order structure, and
equality is identity, not agreement of members. Infinity requires a set containing
an empty object and, for each of its members x, a member with exactly the members
of x together with x itself. Separation and Collection range over all formulas
in the language with membership and C, with arbitrary finite tuples of parameters.
The distinguished free variables are indexed from zero, with the parameters
indexed separately by `Fin n`, including the case `n = 0`.

The affirmative assertion is stated as semantic consequence: a single
first-order formula, with two distinguished variables and finitely many parameter
variables, must define a global well-order for some values of its parameters in
every model of the theory. A global well-order here is a strict linear order of
all objects in which every nonempty set of the model has a least member. It is
not required to have set-sized initial segments or to well-order external subsets.
-/

namespace OMA.S_mo_458084

def L : FirstOrder.Language.{0, 0} where
  Functions n := PLift (n = 1)
  Relations n := PLift (n = 2)

def mem {M : Type*} [L.Structure M] (x y : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := L) (⟨rfl⟩ : L.Relations 2) ![x, y]

def choose {M : Type*} [L.Structure M] (x : M) : M :=
  FirstOrder.Language.Structure.funMap (L := L) (⟨rfl⟩ : L.Functions 1) ![x]

def Separation (M : Type*) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)) (p : Fin n → M) (a : M),
    ∃ b : M, ∀ x : M,
      mem x b ↔ mem x a ∧ φ.Realize (Sum.elim ![x] p)

def Collection (M : Type*) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin 2 ⊕ Fin n)) (p : Fin n → M) (a : M),
    (∀ x : M, mem x a → ∃ y : M, φ.Realize (Sum.elim ![x, y] p)) →
      ∃ b : M, ∀ x : M, mem x a →
        ∃ y : M, mem y b ∧ φ.Realize (Sum.elim ![x, y] p)

def ModelsAxioms (M : Type*) [L.Structure M] : Prop :=
  (∃ e : M, ∀ z : M, ¬ mem z e) ∧
  (∀ x y : M, ∃ p : M, ∀ z : M, mem z p ↔ z = x ∨ z = y) ∧
  (∀ x : M, ∃ u : M, ∀ z : M, mem z u ↔ ∃ y : M, mem y x ∧ mem z y) ∧
  (∃ i e : M, mem e i ∧ (∀ z : M, ¬ mem z e) ∧
    ∀ x : M, mem x i → ∃ s : M, mem s i ∧
      ∀ z : M, mem z s ↔ mem z x ∨ z = x) ∧
  (∀ x : M, (∃ y : M, mem y x) →
    ∃ y : M, mem y x ∧ ∀ z : M, mem z x → ¬ mem z y) ∧
  (∀ x : M, ∃ y : M, ∀ s : M, (∀ k : M, mem k s → mem k x) →
    ∃ m : M, mem m y ∧ ∀ k : M, mem k m ↔ mem k s) ∧
  (∀ x : M, ((∃ y : M, mem y x) → mem (choose x) x) ∧
    ((∀ y : M, ¬ mem y x) → choose x = x)) ∧
  Separation M ∧ Collection M

def IsGlobalWellOrder {M : Type*} [L.Structure M] (r : M → M → Prop) : Prop :=
  IsStrictTotalOrder M r ∧
    ∀ a : M, (∃ x : M, mem x a) →
      ∃ x : M, mem x a ∧ ∀ y : M, mem y a → x = y ∨ r x y

theorem main :
    ∃ (n : ℕ) (φ : L.Formula (Fin 2 ⊕ Fin n)),
      ∀ (M : Type*) [L.Structure M], ModelsAxioms M →
        ∃ p : Fin n → M,
          IsGlobalWellOrder (M := M) (fun x y => φ.Realize (Sum.elim ![x, y] p)) := by
  sorry

end OMA.S_mo_458084
