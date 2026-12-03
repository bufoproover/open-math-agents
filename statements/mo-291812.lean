import Mathlib

/-!
# Dimensions of faces of convex hull of convex bodies

Source: https://mathoverflow.net/questions/291812
Credit: @bufoproover

Let n be a positive integer and m an integer with m ≥ n. Let K₁, …, Kₘ
be compact convex subsets of Euclidean ℝⁿ with nonempty interior, and let K
be the convex hull of their union. The question asks for sufficient criteria
for K to have a face of dimension n − 1. In particular, suppose that for every
subset I of the index set, the convex hull of the union of the bodies indexed
by I is disjoint from the convex hull of the union of the remaining bodies.
Is this sufficient for every m ≥ n?

The indices are represented by Fin m, with index i corresponding to i + 1
in the original numbering. The subsets include the empty and full index
sets, and the convex hull of the empty union is empty. A face here is a
nonempty convex subset F of K such that, if an open segment joining two
points of K meets F, both endpoints belong to F. Its dimension is the
dimension of the direction of its affine span.
-/

namespace OMA.S_mo_291812

open Set

theorem main :
    ∀ (n m : ℕ), 0 < n → n ≤ m →
      ∀ (K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))),
        (∀ i, (interior (K i).carrier).Nonempty) →
        (∀ I : Set (Fin m),
          Disjoint (convexHull ℝ (⋃ i ∈ I, (K i).carrier))
            (convexHull ℝ (⋃ j ∈ Iᶜ, (K j).carrier))) →
        let C := convexHull ℝ (⋃ i, (K i).carrier)
        ∃ F : Set (EuclideanSpace ℝ (Fin n)),
          F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ C F ∧
            Module.finrank ℝ (affineSpan ℝ F).direction = n - 1 := by
  sorry

end OMA.S_mo_291812
