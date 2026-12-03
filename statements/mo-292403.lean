import Mathlib

/-!
# Is the property of being a connected component local?

Source: https://mathoverflow.net/questions/292403
Credit: @bufoproover

Let `X` be a quasi-compact, quasi-separated scheme and `Z` a closed subscheme
of `X`. Suppose there exists an affine open subscheme `U` of `X` containing
`Z` such that `Z` is a connected component of `U`. Must `Z` be a connected
component of `X`? The statement below asserts that it is.

The question is about underlying topological spaces: `Z` is represented by
its closed subset in `X`, and `U` carries the subspace topology. For a point
`z` of `Z`, `connectedComponentIn` takes the component of the lift of `z`
to `U` and views it as a subset of `X`. Being a component means equality
with the component of some point of `Z`, so the empty set does not count
as a component.
-/

namespace OMA.S_mo_292403

open AlgebraicGeometry

theorem main :
    ∀ (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X] (Z : Set X),
      IsClosed Z →
      (∃ U : X.Opens, IsAffineOpen U ∧ Z ⊆ (U : Set X) ∧
        ∃ z ∈ Z, connectedComponentIn (U : Set X) z = Z) →
      ∃ z ∈ Z, connectedComponent z = Z := by
  sorry

end OMA.S_mo_292403
