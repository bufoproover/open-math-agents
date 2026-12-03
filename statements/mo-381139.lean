import Mathlib

/-!
# Covering image of a connected CW-complex need not be a CW-complex

Source: https://mathoverflow.net/questions/381139
Credit: @bufoproover

Let X be a connected CW-complex, let Y be a connected topological space,
and let p : X → Y be a covering map. Must Y admit a CW structure for its
given topology? Must Y be homotopy equivalent to a CW-complex? The expected
answer to both questions is no: find such a covering for which Y has
neither property.

Connected spaces are nonempty, and a covering map is required to be
surjective and to evenly cover every point of Y. No Hausdorff assumption
is imposed on Y. A CW structure means a classical CW structure on the
whole space with its given topology, including Hausdorffness, with cells
in dimensions indexed by the nonnegative integers and no restriction on
their number. No compatibility with p is required of a putative CW
structure on Y. Homotopy equivalence means continuous maps in both
directions whose composites are homotopic to the respective identity maps.
-/

namespace OMA.S_mo_381139

abbrev HasCWStructure (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ Nonempty (Topology.CWComplex (Set.univ : Set X))

theorem main :
    ∃ (X : Type*) (Y : Type*) (tX : TopologicalSpace X) (tY : TopologicalSpace Y)
      (p : X → Y),
      letI : TopologicalSpace X := tX
      letI : TopologicalSpace Y := tY
      ConnectedSpace X ∧ HasCWStructure X ∧ ConnectedSpace Y ∧
        Function.Surjective p ∧ IsCoveringMap p ∧
        ¬ HasCWStructure Y ∧
        ¬ (∃ (Z : Type*) (tZ : TopologicalSpace Z),
          letI : TopologicalSpace Z := tZ
          HasCWStructure Z ∧ Nonempty (ContinuousMap.HomotopyEquiv Y Z)) := by
  sorry

end OMA.S_mo_381139
