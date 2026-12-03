import Mathlib

/-!
# Schemes locally of finite type

Source: https://mathoverflow.net/questions/244497
Credit: @bufoproover

Let $k$ be a field. Does it exist an irreducible and separated $k$-scheme
locally of finite type which is not of finite type?

The statement gives the affirmative answer for every field $k$. A witness is
a scheme $X$ with a structure morphism $f : X \to \operatorname{Spec}(k)$.
Irreducibility refers to the underlying topological space of $X$.
Separatedness and the finiteness conditions refer to $f$. Being of finite
type means being both locally of finite type and quasi-compact.
-/

namespace OMA.S_mo_244497

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (k : Type*) [Field k],
      ∃ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)),
        IrreducibleSpace (↥X) ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧
          ¬ (LocallyOfFiniteType f ∧ AlgebraicGeometry.QuasiCompact f) := by
  sorry

end OMA.S_mo_244497
