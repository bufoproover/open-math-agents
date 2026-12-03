import Mathlib

/-!
# Does a polytope have a self-indexing shelling?

Source: https://mathoverflow.net/questions/200264
Credit: @bufoproover

For a smooth projective toric variety `X` with moment polytope `P` in real
coordinate space, a generic linear functional induces a Morse function on
`X` and a line shelling of the dual polytope. The critical points correspond
to vertices of `P` and hence to facets of the dual. In critical-value order,
the Morse index at each point is twice the size of the corresponding
restriction set. At the corresponding vertex `v` of `P`, that set can be
identified with the incident edges on which the functional is at most its
value at `v`, rather than the incident edges on which it is at least that
value. Compact manifolds admit self-indexing Morse functions.

Can a simplicial polytope fail to admit a self-indexing shelling, that is,
a shelling whose restriction-set sizes are nondecreasing, starting at zero?
The question allows all shellings of the fixed polytope, not just line
shellings, and imposes no toric realizability condition.

A polytope is the convex hull of its nonempty finite vertex set in some
real coordinate space, with no restriction on dimension. A proper face is
represented by its vertex set: a strict subset of the polytope's vertices
whose convex hull is an extreme subset of the polytope. Facets are the
inclusion-maximal proper faces, and the polytope is simplicial when each
facet's vertices are affinely independent. The empty face is included.

A shelling lists every facet exactly once, with indices `0` through `m - 1`
for `m` facets. At index `j`, the new faces are the subsets of the current
facet that are not subsets of any earlier facet. These must form the
inclusion interval from the restriction set to the current facet, so the
first restriction set is empty. The affirmative answer asserts that some
simplicial polytope has no shelling with nondecreasing restriction sizes.
-/

namespace OMA.S_mo_200264

def polytopeFacets {n : ℕ} (V : Finset (Fin n → ℝ)) :
    Set (Finset (Fin n → ℝ)) :=
  let P := convexHull ℝ (V : Set (Fin n → ℝ))
  {F | Maximal (fun G : Finset (Fin n → ℝ) =>
    G < V ∧ IsExtreme ℝ P (convexHull ℝ (G : Set (Fin n → ℝ)))) F}

def HasSelfIndexingShelling {α : Type*} (facets : Set (Finset α)) : Prop :=
  ∃ (m : ℕ) (e : Fin m ≃ ↥facets) (r : Fin m → Finset α),
    (∀ j : Fin m,
      r j ≤ (e j).val ∧
        {s : Finset α | s ≤ (e j).val ∧
          ¬ (∃ i : Fin m, i < j ∧ s ≤ (e i).val)} =
          Set.Icc (r j) (e j).val) ∧
    Monotone (fun j => (r j).card)

theorem main :
    ∃ (n : ℕ) (V : Finset (Fin n → ℝ)),
      V.Nonempty ∧
      (V : Set (Fin n → ℝ)) = Set.extremePoints ℝ (convexHull ℝ (V : Set (Fin n → ℝ))) ∧
      (∀ F ∈ polytopeFacets V,
        AffineIndependent ℝ (Subtype.val : ↥(F : Set (Fin n → ℝ)) → (Fin n → ℝ))) ∧
      ¬ HasSelfIndexingShelling (polytopeFacets V) := by
  sorry

end OMA.S_mo_200264
