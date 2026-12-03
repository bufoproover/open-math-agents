import Mathlib

/-!
# Is there a normal space with a $G_\delta$ diagonal which is not submetrizable?

Source: https://mathoverflow.net/questions/289075
Credit: @bufoproover

Does there exist a normal space with a $G_\delta$ diagonal that is not
submetrizable? Here normal means $T_1$ and that any two disjoint closed
sets have disjoint open neighborhoods. The diagonal consists of all
pairs $(x,x)$ and must be the intersection of an at most countable
family of open sets in the product topology on the square.

A topology on the same underlying set is weaker if the identity map
from the original topology to it is continuous; equality is allowed.
The space is not submetrizable if no such weaker topology is
metrizable. No countable chain condition is imposed.
-/

namespace OMA.S_mo_289075

theorem main :
    ∃ (X : Type*) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      NormalSpace X ∧ T1Space X ∧ IsGδ (Set.diagonal X) ∧
        ¬ ∃ s : TopologicalSpace X,
          @TopologicalSpace.MetrizableSpace X s ∧ @Continuous X X t s id := by
  sorry

end OMA.S_mo_289075
