import Mathlib

/-!
# The subtlety with (an algebraic phrasing of) the Whitehead conjecture?

Source: https://mathoverflow.net/questions/265770
Credit: @bufoproover

Let `X` be an arbitrary set of generators, let `r` be a set of words in `F(X)`,
and let `s ⊆ r` be the relators of a subpresentation on the same generators.
Write `G = ⟨X | r⟩` and `H = ⟨X | s⟩`. For either relator set `t`, its
relation module is the abelianization of the normal closure of `t`, written
additively. The left action of a group element on a relator class is
conjugation by a lift to `F(X)`, followed by abelianization. This is
independent of the lift and extends by integer linearity to the group ring.

The algebraic Whitehead conjecture in the post says that if the relator
classes for `r` freely generate their relation module over `ℤG`, then the
relator classes for `s` freely generate theirs over `ℤH`. Free generation
means that the evaluation map from finitely supported families of group-ring
coefficients, indexed by the relator words themselves, is bijective.

The question is why ambient freeness does not immediately give independence
for the subpresentation. The affirmative formulation is that any
hypothetical relation in the smaller module, on distinct relators
`R₁, …, Rₙ` with nonzero coefficients `z₁, …, zₙ` in `ℤH`, maps to a zero
sum in the ambient module and forces each `zᵢ` into the kernel of the
canonical map `ℤH → ℤG`, not necessarily to zero in `ℤH`. This does not
assert that such a relation exists. The range `1, …, n` is encoded by
`Fin n` with `n > 0`, using index `i.val + 1` in the source convention.
-/

namespace OMA.S_mo_265770

open scoped BigOperators

variable {X : Type*}

abbrev RelationModule (r : Set (FreeGroup X)) :=
  Additive (Abelianization ↥(Subgroup.normalClosure r))

noncomputable def relatorTerm (r : Set (FreeGroup X)) (R : r)
    (z : MonoidAlgebra ℤ (PresentedGroup r)) : RelationModule r :=
  let coeffs : PresentedGroup r →₀ ℤ := by
    first
    | exact z.coeff
    | exact z
  coeffs.sum fun g k =>
    let w := Classical.choose (PresentedGroup.mk_surjective r g)
    let c : ↥(Subgroup.normalClosure r) := ⟨w * R.val * w⁻¹, by
      have hR : R.val ∈ Subgroup.normalClosure r :=
        Subgroup.subset_normalClosure R.property
      first
      | exact Subgroup.Normal.conj_mem _ hR w
      | exact (inferInstance : (Subgroup.normalClosure r).Normal).conj_mem _ hR w
      | exact?⟩
    k • Additive.ofMul (Abelianization.of c)

noncomputable def relatorCombination (r : Set (FreeGroup X))
    (z : r →₀ MonoidAlgebra ℤ (PresentedGroup r)) : RelationModule r :=
  z.sum (relatorTerm r)

def toAmbientGroup {r s : Set (FreeGroup X)} (h : s ⊆ r) :
    PresentedGroup s →* PresentedGroup r :=
  QuotientGroup.map (Subgroup.normalClosure s) (Subgroup.normalClosure r)
    (MonoidHom.id (FreeGroup X)) (by
      intro w hw
      exact Subgroup.normalClosure_mono h hw)

noncomputable def coefficientMap {r s : Set (FreeGroup X)} (h : s ⊆ r) :
    MonoidAlgebra ℤ (PresentedGroup s) →+* MonoidAlgebra ℤ (PresentedGroup r) :=
  MonoidAlgebra.mapDomainRingHom ℤ (toAmbientGroup h)

theorem main :
    ∀ (r s : Set (FreeGroup X)) (h : s ⊆ r),
      Function.Bijective (relatorCombination r) →
      ∀ (n : ℕ), 0 < n →
        ∀ (R : Fin n ↪ s) (z : Fin n → MonoidAlgebra ℤ (PresentedGroup s)),
          (∀ i, z i ≠ 0) →
          (∑ i, relatorTerm s (R i) (z i)) = 0 →
          (∑ i, relatorTerm r ⟨(R i).val, h (R i).property⟩
            (coefficientMap h (z i))) = 0 ∧
          (∀ i, coefficientMap h (z i) = 0) := by
  sorry

end OMA.S_mo_265770
