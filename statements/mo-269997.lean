import Mathlib

/-!
# On point sets with many distinct distances

Source: https://mathoverflow.net/questions/269997
Credit: @bufoproover

Let `P` be a set of `n` points in the Euclidean plane, and let `D` be the set
of distances determined by its unordered pairs of distinct points. Suppose
each distance in `D` is realized by at most five such pairs. Must `P` have a
subset `P'` of size `Ω(n)` in which different unordered pairs have different
distances?

The source points to a collinear obstruction and asks whether a linear-size
subset is guaranteed if no line contains `Ω(n)` points of `P`. Here a line is
an affine subspace with one-dimensional direction, and the line condition
means that the maximum number of points on any line is `o(n)`. A linear-size
guarantee requires a uniform real constant `c > 0` with `|P'| ≥ c n`.

The statement gives the negative answer to the question with the line
condition: for every real `c, δ > 0` and every natural number `N`, there is
such a set with `n > N`, fewer than `δ n` points on every line, and no
distinct-distance subset of size at least `c n`. Each pair is represented by
a two-element subset, whose diameter is the distance between its endpoints.
-/

namespace OMA.S_mo_269997

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pairDistance (e : Finset Plane) : ℝ :=
  Metric.diam (e : Set Plane)

def realizedDistances (P : Finset Plane) : Set ℝ :=
  pairDistance '' (↑(Finset.powersetCard 2 P) : Set (Finset Plane))

def BoundedDistanceMultiplicity (P : Finset Plane) : Prop :=
  ∀ d ∈ realizedDistances P,
    Set.ncard {e : Finset Plane |
      e ∈ Finset.powersetCard 2 P ∧ pairDistance e = d} ≤ 5

def DistinctDistances (P : Finset Plane) : Prop :=
  Set.InjOn pairDistance (↑(Finset.powersetCard 2 P) : Set (Finset Plane))

theorem main :
    ∀ (c δ : ℝ), 0 < c → 0 < δ → ∀ N : ℕ,
      ∃ P : Finset Plane,
        N < P.card ∧
        BoundedDistanceMultiplicity P ∧
        (∀ L : AffineSubspace ℝ Plane, Module.finrank ℝ ↥(L.direction) = 1 →
          (((P : Set Plane) ∩ (L : Set Plane)).ncard : ℝ) < δ * (P.card : ℝ)) ∧
        (∀ P' : Finset Plane, P' ⊆ P → DistinctDistances P' →
          (P'.card : ℝ) < c * (P.card : ℝ)) := by
  sorry

end OMA.S_mo_269997
