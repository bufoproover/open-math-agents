import Mathlib

/-!
# Rigid boolean inclusions?

Source: https://mathoverflow.net/questions/386516
Credit: @bufoproover

Does there exist a proper, rigid, complete Boolean inclusion of A into B
such that both A and B are atomless and nonrigid?

Atomless means there are no minimal elements other than bottom among the
nonzero elements, that is, there are no atoms. Nonrigid means admitting a
Boolean automorphism other than the identity. Boolean automorphisms are
represented by order isomorphisms from each algebra to itself.

Both algebras are complete. The inclusion is represented by an injective
Boolean homomorphism whose image is a proper subset of B. The homomorphism
is represented by a bounded lattice homomorphism and must preserve the
supremum of every subset of A, including the empty subset. The inclusion
is rigid if every automorphism of B fixing the image of A pointwise is
the identity on B.
-/

namespace OMA.S_mo_386516

theorem main :
    ∃ (A B : Type*) (hA : CompleteBooleanAlgebra A) (hB : CompleteBooleanAlgebra B),
      letI := hA
      letI := hB
      ∃ f : BoundedLatticeHom A B,
        Function.Injective f ∧
        ¬ Function.Surjective f ∧
        (∀ s : Set A, f (sSup s) = sSup (f '' s)) ∧
        (∀ a : A, ¬ IsAtom a) ∧
        (∀ b : B, ¬ IsAtom b) ∧
        (∃ e : OrderIso A A, e ≠ OrderIso.refl A) ∧
        (∃ e : OrderIso B B, e ≠ OrderIso.refl B) ∧
        (∀ e : OrderIso B B, (∀ a : A, e (f a) = f a) → e = OrderIso.refl B) := by
  sorry

end OMA.S_mo_386516
