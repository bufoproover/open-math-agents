import Mathlib

/-!
# Perimeter points in triangle

Source: https://mathoverflow.net/questions/370111
Credit: @bufoproover

Does every nondegenerate triangle ABC in the Euclidean plane have perimeter
points? The vertices A, B, and C have indices 0, 1, and 2, respectively, and
are affinely independent. The points O₁ and O₂ must both lie strictly inside
ABC, meaning their barycentric coordinates are all positive. No distinctness
condition is imposed on O₁ and O₂.

The same pair O₁ and O₂ must admit points a, b, and c on the closed side
segments BC, AC, and AB, respectively, satisfying all three equations:
- p(BO₁a) + p(aO₂C) = p(ABC),
- p(CO₁b) + p(bO₂A) = p(ABC),
- p(AO₁c) + p(cO₂B) = p(ABC).

Here p(XYZ) is the sum of the three Euclidean distances between successive
vertices X, Y, Z, and back to X. The side segments include their endpoints,
and the same distance formula is used even if vertices coincide.
-/

namespace OMA.S_mo_370111

noncomputable def perimeter (X Y Z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist X Y + dist Y Z + dist Z X

def Claim : Prop := ∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    ∃ O₁ O₂ a b c : EuclideanSpace ℝ (Fin 2),
      O₁ ∈ Affine.Simplex.interior T ∧
      O₂ ∈ Affine.Simplex.interior T ∧
      a ∈ segment ℝ B C ∧
      b ∈ segment ℝ A C ∧
      c ∈ segment ℝ A B ∧
      perimeter B O₁ a + perimeter a O₂ C = perimeter A B C ∧
      perimeter C O₁ b + perimeter b O₂ A = perimeter A B C ∧
      perimeter A O₁ c + perimeter c O₂ B = perimeter A B C


theorem main : Claim := by
  sorry

end OMA.S_mo_370111
