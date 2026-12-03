import Mathlib

/-!
# Analogy between Mac Lane's coherence theorem and independence of bracketing

Source: https://mathoverflow.net/questions/238660
Credit: @bufoproover

An associative binary operation makes a product independent of how its factors
are bracketed. Is the coherence theorem for monoidal categories a higher-order
version of this fact, and can the analogy be made precise?

Here a bracketing is a binary tree whose leaves form a finite nonempty list of
factors, read from left to right. Repeated factors are allowed, and neither
reordering nor an empty product is intended. In the categorical version, two
bracketings of the same list have a unique structural comparison, rather than
being equal as objects. Comparisons are taken in the free monoidal category,
so distinct composites of associators and their inverses count as the same
comparison when they agree modulo the monoidal category laws. The ambient
category also has unitors, but the bracketings themselves have no unit leaves.

The ordinary version is recovered under any assignment of the factors to a
semigroup: the existence of a structural comparison forces the two evaluated
products to be equal. This is the discrete interpretation, with a unit adjoined
to the semigroup for the ambient monoidal category, not for the products.
-/

namespace OMA.S_mo_238660

open CategoryTheory

def orderedFactors {A : Type*} (p : FreeMagma A) : FreeSemigroup A :=
  (FreeMagma.lift (fun a : A => (⟨a, []⟩ : FreeSemigroup A))) p

def tensorBracketing {A : Type*} : FreeMagma A → FreeMonoidalCategory A
  | .of a => .of a
  | .mul p q => .tensor (tensorBracketing p) (tensorBracketing q)

theorem main :
    ∀ (A : Type*) (p q : FreeMagma A), orderedFactors p = orderedFactors q →
      (∃! k : tensorBracketing p ⟶ tensorBracketing q, True) ∧
      (∀ (S : Type*) [Semigroup S] (f : A → S),
        Nonempty (tensorBracketing p ⟶ tensorBracketing q) →
          (FreeMagma.lift f) p = (FreeMagma.lift f) q) := by
  sorry

end OMA.S_mo_238660
