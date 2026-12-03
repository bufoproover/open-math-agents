import Mathlib

/-!
# Combinatorial Avatar of Irrep Dimensions Dividing the Order of the Group

Source: https://mathoverflow.net/questions/253135
Credit: @bufoproover

Let G be a finite group and let V be an irreducible complex representation of
G. For a sufficiently generic vector v in V, can its orbit O(v) be written as
the union of |G| / dim V bases of V? If not, are there conditions on G that
make the answer positive?

The orbit is taken with one occurrence of g v for each g in G, even when
distinct group elements give the same vector. A solution partitions these
occurrences into exactly k = |G| / dim V blocks, indexed by 0 through k - 1.
Each occurrence is assigned to exactly one block, and the vectors indexed by
each block must be linearly independent over ℂ and span V.

Sufficiently generic means that, for each representation, there is a nonzero
polynomial in the coordinates of V such that every vector where it does not
vanish admits such a partition. The coordinates are taken in Mathlib's chosen
finite basis of V, and the partition may depend on v.
-/

namespace OMA.S_mo_253135

theorem main :
    ∀ (G : Type*) [Group G] [Fintype G]
      (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), ρ.IsIrreducible →
    let d := Module.finrank ℂ V
    ∃ p : MvPolynomial (Fin d) ℂ, p ≠ 0 ∧
      ∀ v : V, MvPolynomial.eval (fun i => (Module.finBasis ℂ V).repr v i) p ≠ 0 →
        ∃ block : G → Fin (Fintype.card G / d),
          let orbitMap : G → V := fun g => ρ g v
          ∀ i : Fin (Fintype.card G / d),
            LinearIndepOn ℂ orbitMap {g | block g = i} ∧
              Submodule.span ℂ (orbitMap '' {g | block g = i}) = ⊤ := by
  sorry

end OMA.S_mo_253135
