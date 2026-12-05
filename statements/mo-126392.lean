import Mathlib

/-!
# Recursive presentability of outer automorphism group

Source: https://mathoverflow.net/questions/126392
Credit: @bufoproover

Can a finitely generated, recursively presented group have an outer
automorphism group that is not recursively presented? The statement below
asserts that every finitely generated, recursively presented group has a
recursively presented outer automorphism group.

The hypothesis requires a recursive presentation on finitely many generators.
A finite alphabet is indexed by `Fin n`, with indices from zero to `n - 1`
and with the empty alphabet allowed. The conclusion also allows a countably
infinite alphabet indexed by `ℕ`, starting at zero.

Relators are finite lists of signed letters, with the sign convention of
`FreeGroup.mk`. Words need not be reduced, and the empty word is allowed.
The set of natural-number codes of the relators under `Encodable.encode`
must be computably enumerable, not necessarily decidable. A presentation
exists when the free group on the alphabet modulo the normal closure of
the relators is isomorphic to the given group. No uniform procedure for
obtaining a presentation of the outer automorphism group is required.

The outer automorphism group is the group of all automorphisms modulo the
image of conjugation by elements of the group. This image is normal, so its
normal closure in the definition below is the image itself.
-/

namespace OMA.S_mo_126392

def HasRecursivePresentation (G : Type*) [Group G] (A : Type) [Encodable A] : Prop :=
  ∃ R : Set (List (A × Bool)),
    REPred (fun n : ℕ => n ∈ Set.image Encodable.encode R) ∧
      Nonempty (PresentedGroup (Set.image FreeGroup.mk R) ≃* G)

abbrev OuterAut (G : Type*) [Group G] :=
  MulAut G ⧸ Subgroup.normalClosure (Set.range (fun g : G => MulAut.conj g))

theorem main :
    ∀ (G : Type*) [Group G],
      (∃ n : ℕ, HasRecursivePresentation G (Fin n)) →
        ((∃ n : ℕ, HasRecursivePresentation (OuterAut G) (Fin n)) ∨
          HasRecursivePresentation (OuterAut G) ℕ) := by
  sorry

end OMA.S_mo_126392
