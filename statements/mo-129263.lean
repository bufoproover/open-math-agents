import Mathlib

/-!
# Variant of an Expander graph: Probability that S random points cast a shadow/projection of size at most S/2 on each face of a cube.

Source: https://mathoverflow.net/questions/129263
Credit: @bufoproover

Fix a small real constant α > 0, then let the perfect square k = n² tend to
infinity through positive integer side lengths n. Place k points independently
and uniformly in the integer cube of side length n. Samples are labeled
0 through k − 1, coordinates are indexed by 0, 1, 2, and each coordinate
takes values from 0 through n − 1. Repeated locations are allowed.

Let E be the event that some subset of S sample labels has a projection of
size at most S/2 on every face. Here S = floor(α k), agreeing with S = α k
when α k is integral. Projection size counts distinct coordinate pairs.
Opposite faces retain the same two coordinates, so the three pairs to check
are (0, 1), (0, 2), and (1, 2). Since the sizes are integers, the test uses
natural number division for S/2. The subset may be chosen after seeing the
whole sample; it is not fixed in advance.

The question asks for an upper bound on P(E). The bound proposed here is
exp(−c k), where c > 0 and the threshold for n may depend on the fixed α.
The statement uses the explicit range α > 0, with no numerical cutoff for
smallness.
-/

namespace OMA.S_mo_129263

abbrev Sample (n : ℕ) := Fin (n * n) → Fin 3 → Fin n

def projectionEvent (n s : ℕ) : Set (Sample n) :=
  {x | ∃ t : Finset (Fin (n * n)),
    t.card = s ∧
    (t.image fun i => (x i 0, x i 1)).card ≤ s / 2 ∧
    (t.image fun i => (x i 0, x i 2)).card ≤ s / 2 ∧
    (t.image fun i => (x i 1, x i 2)).card ≤ s / 2}

theorem main :
    ∀ α : ℝ, 0 < α →
      ∃ c : ℝ, 0 < c ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n.succ →
          let k : ℕ := n.succ * n.succ
          ((PMF.uniformOfFintype (Sample n.succ)).toOuterMeasure
            (projectionEvent n.succ (Nat.floor (α * (k : ℝ))))).toReal ≤
            Real.exp (-c * (k : ℝ)) := by
  sorry

end OMA.S_mo_129263
