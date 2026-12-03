import Mathlib

/-!
# Does this iterated Delaunay triangulation process always explode?

Source: https://mathoverflow.net/questions/283093
Credit: @bufoproover

Start at stage 0 with a set of exactly three noncollinear points in the
Euclidean plane. At each stage, keep all current sites and simultaneously adjoin
the circumcenters of the triangles of their Delaunay triangulation. To avoid
choosing a triangulation in cocircular cases, use every noncollinear triple of
current sites whose open circumdisk contains no current site. Sites on the
circumcircle are allowed, and repeated centers are included only once. A
collinear triple is not a triangular face and contributes no point at infinity.

Must every initial triangle lead either to a stage containing three distinct
collinear sites or to unbounded growth of the diameter? The latter is the
meaning of nearly collinear in the question: for every real bound R there is
a stage with a pair of sites at distance strictly greater than R. Stages are
indexed by the natural numbers, with one simultaneous update per successor.
-/

namespace OMA.S_mo_283093

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def step (P : Finset Plane) : Finset Plane := by
  classical
  exact P ∪ (Finset.univ : Finset (Fin 3 → ↥P)).biUnion (fun p =>
    if h : AffineIndependent ℝ (fun i => (p i).val) then
      let t : Affine.Triangle ℝ Plane := ⟨fun i => (p i).val, h⟩
      if ∀ x ∈ P, x ∉ Metric.ball t.circumcenter t.circumradius then
        {t.circumcenter}
      else ∅
    else ∅)

theorem main : ∀ (P : Finset Plane), P.card = 3 → ¬ Collinear ℝ (P : Set Plane) →
    let sites (n : ℕ) := Nat.iterate step n P
    (∃ (n : ℕ) (a b c : Plane),
      a ∈ sites n ∧ b ∈ sites n ∧ c ∈ sites n ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Collinear ℝ {a, b, c}) ∨
    (∀ R : ℝ, ∃ (n : ℕ) (x y : Plane),
      x ∈ sites n ∧ y ∈ sites n ∧ R < dist x y) := by
  sorry

end OMA.S_mo_283093
