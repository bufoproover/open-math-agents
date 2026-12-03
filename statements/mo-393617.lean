import Mathlib

/-!
# Arrangement of points, lines, and planes

Source: https://mathoverflow.net/questions/393617
Credit: @bufoproover

Does there exist a finite nontrivial arrangement of points, lines, and planes
in three-dimensional Euclidean space in which every selected line contains
exactly four selected points and is contained in exactly four selected planes,
and for every selected point lying in a selected plane, exactly four selected
lines pass through that point and lie in that plane?

The three collections are finite sets, so no object is counted more than once.
The ambient space is `EuclideanSpace ℝ (Fin 3)`, with coordinates indexed by
0, 1, and 2. Lines and planes are affine subspaces whose directions have
dimension one and two, respectively. Incidence means point membership or
line containment, as appropriate. Nontriviality requires at least one
incident selected point–plane pair.
-/

namespace OMA.S_mo_393617

open scoped Classical

theorem main :
    ∃ (points : Finset (EuclideanSpace ℝ (Fin 3)))
      (lines planes : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))),
      (∃ p ∈ points, ∃ E ∈ planes, p ∈ E) ∧
      (∀ l ∈ lines,
        Module.finrank ℝ l.direction = 1 ∧
        (points.filter (fun p => p ∈ l)).card = 4 ∧
        (planes.filter (fun E => l ≤ E)).card = 4) ∧
      (∀ E ∈ planes, Module.finrank ℝ E.direction = 2) ∧
      (∀ p ∈ points, ∀ E ∈ planes, p ∈ E →
        (lines.filter (fun l => p ∈ l ∧ l ≤ E)).card = 4) := by
  sorry

end OMA.S_mo_393617
