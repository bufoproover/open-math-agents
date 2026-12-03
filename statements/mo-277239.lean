import Mathlib

/-!
# A contractible space which is not a H-space

Source: https://mathoverflow.net/questions/277239
Credit: @bufoproover

Is there a contractible space that admits no multiplication with a strict unit?

A space is contractible if it is homotopy equivalent to a point. No separation
axiom is assumed. A multiplication is a continuous map `m : X × X → X`, where
`X × X` has the product topology. A strict unit is a point `e : X` such that
`m (e, x) = x` and `m (x, e) = x` for every `x : X`. These are equalities,
not just identities up to homotopy, and associativity is not required.
-/

namespace OMA.S_mo_277239

theorem main :
    ∃ (X : Type) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      ContractibleSpace X ∧
        ¬ (∃ (m : ContinuousMap (X × X) X) (e : X),
          ∀ x : X, m (e, x) = x ∧ m (x, e) = x) := by
  sorry

end OMA.S_mo_277239
