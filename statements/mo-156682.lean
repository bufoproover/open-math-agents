import Mathlib

/-!
# Fusion pattern in a cyclic subgroup of order 8

Source: https://mathoverflow.net/questions/156682
Credit: @bufoproover

Does there exist a finite simple group `G` containing an element `x` of exact
order 8 for which `x²` and `x⁻²` are conjugate, while none of `x³`, `x⁵`, and
`x⁷` is conjugate to `x`? All conjugacy is taken in `G`, and `x⁻²` denotes
the inverse of `x²`.
-/

namespace OMA.S_mo_156682

def Claim : Prop :=
    ∃ (G : Type) (grp : Group G),
      letI := grp
      Finite G ∧ IsSimpleGroup G ∧
        ∃ x : G,
          orderOf x = 8 ∧
          IsConj (x ^ (2 : ℕ)) (x ^ (-2 : ℤ)) ∧
          ¬ IsConj x (x ^ (3 : ℕ)) ∧
          ¬ IsConj x (x ^ (5 : ℕ)) ∧
          ¬ IsConj x (x ^ (7 : ℕ))


theorem main : Claim := by
  sorry

end OMA.S_mo_156682
