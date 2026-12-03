import Mathlib

/-!
# Certain vanishing of Hom in the derived category of a finite dimensional algebra

Source: https://mathoverflow.net/questions/443476
Credit: @bufoproover

Let A be a finite-dimensional associative unital algebra over an arbitrary field,
and let D(A) be the unbounded derived category of left A-modules. View a fixed
finitely generated left A-module N as a complex concentrated in degree zero.

Suppose that for every cochain complex X whose term in each degree is finitely
generated over A, the vanishing of Hom in D(A) from N to X[t] for every integer t
implies that X is acyclic. Does the same implication hold for every cochain complex
Y of arbitrary left A-modules?

Both X and Y are indexed by all integers, with no boundedness assumption. The shift
[t] places the term in degree i + t in degree i and multiplies the differential by
(-1)^t. Vanishing means that every morphism in the indicated Hom group is zero,
and acyclicity means that the cohomology object in every degree is zero.
The theorem states the proposed affirmative implication.
-/

namespace OMA.S_mo_443476

open CategoryTheory CategoryTheory.Limits

noncomputable def homVanishes.{u, v} {A : Type u} [Ring A]
    (N : ModuleCat.{v} A) (X : CochainComplex (ModuleCat.{v} A) ℤ) : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{v} A)
  ∀ t : ℤ, Subsingleton
    ((DerivedCategory.singleFunctor (ModuleCat.{v} A) 0).obj N ⟶
      (shiftFunctor (DerivedCategory (ModuleCat.{v} A)) t).obj
        ((DerivedCategory.Q (C := ModuleCat.{v} A)).obj X))

theorem main :
    ∀ (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A] [FiniteDimensional k A]
      (N : ModuleCat A), Module.Finite A ↥N →
      (∀ X : CochainComplex (ModuleCat A) ℤ,
        (∀ i : ℤ, Module.Finite A ↥(X.X i)) →
        homVanishes N X → ∀ i : ℤ, IsZero (X.homology i)) →
      ∀ Y : CochainComplex (ModuleCat A) ℤ,
        homVanishes N Y → ∀ i : ℤ, IsZero (Y.homology i) := by
  sorry

end OMA.S_mo_443476
