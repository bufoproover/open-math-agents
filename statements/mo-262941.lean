import Mathlib

/-!
# Converse on the rectifiability of products of rectifiable sets

Source: https://mathoverflow.net/questions/262941
Credit: @bufoproover

Fix integers `1 ≤ k ≤ m` and `1 ≤ l ≤ n`. Suppose `E ⊆ ℝ^m` is Borel and
`(ℋ^k, k)` rectifiable. If `E × F` is `(ℋ^(k+l), k+l)` rectifiable for
every Borel `(ℋ^l, l)` rectifiable set `F ⊆ ℝ^n`, must `E` be countably
`k` rectifiable?

A set is `d` rectifiable if it is exactly the image of a Lipschitz map
from a bounded subset of `ℝ^d`, with the induced metric on that subset.
It is countably `d` rectifiable if it is exactly the union of a family
of `d` rectifiable sets indexed by `ℕ` starting at zero. Empty pieces
are allowed. It is countably `(ℋ^d, d)` rectifiable if there is a
countably `d` rectifiable set `K` in the same ambient space with
`ℋ^d(E \ K) = 0`. Neither `K ⊆ E` nor Borel measurability of `K` is
required. It is `(ℋ^d, d)` rectifiable if it also has finite `ℋ^d`
measure. Mathlib's normalization of Hausdorff measure is used, since
only nullity and finiteness matter here.

Coordinates are indexed by `Fin d` in `ℝ^d`, and the product is taken
in `ℝ^(m+n)` by concatenating coordinates with the Euclidean metric.
The statement gives the affirmative form of the fixed-dimension
question with every test set and the countable conclusion. The source
also suggests an unspecified large class of test sets, a single-image
conclusion, and testing all dimension pairs simultaneously as variants.
-/

namespace OMA.S_mo_262941

open MeasureTheory

abbrev Rn (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Rectifiable (d : ℕ) {a : ℕ} (E : Set (Rn a)) : Prop :=
  ∃ C : Set (Rn d), Bornology.IsBounded C ∧
    ∃ f : C → Rn a, (∃ L : NNReal, LipschitzWith L f) ∧ Set.range f = E

def CountablyRectifiable (d : ℕ) {a : ℕ} (E : Set (Rn a)) : Prop :=
  ∃ A : ℕ → Set (Rn a), (∀ i, Rectifiable d (A i)) ∧ E = ⋃ i, A i

def CountablyHausdorffRectifiable (d : ℕ) {a : ℕ} (E : Set (Rn a)) : Prop :=
  ∃ K : Set (Rn a), CountablyRectifiable d K ∧
    Measure.hausdorffMeasure (d : ℝ) (E \ K) = 0

def HausdorffRectifiable (d : ℕ) {a : ℕ} (E : Set (Rn a)) : Prop :=
  CountablyHausdorffRectifiable d E ∧ Measure.hausdorffMeasure (d : ℝ) E < ⊤

def euclideanProduct {m n : ℕ} (E : Set (Rn m)) (F : Set (Rn n)) :
    Set (Rn (m + n)) :=
  Set.image
    (fun p : Rn m × Rn n => WithLp.toLp 2 (Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2)))
    (Set.prod E F)

theorem main :
    ∀ (k m l n : ℕ), 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ n →
      ∀ E : Set (Rn m), MeasurableSet E → HausdorffRectifiable k E →
        (∀ F : Set (Rn n), MeasurableSet F → HausdorffRectifiable l F →
          HausdorffRectifiable (k + l) (euclideanProduct E F)) →
        CountablyRectifiable k E := by
  sorry

end OMA.S_mo_262941
