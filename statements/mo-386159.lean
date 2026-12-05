import Mathlib

/-!
# Maximum number of regions in a disk partitioned by pairs of parallel chords

Source: https://mathoverflow.net/questions/386159
Credit: @bufoproover

Let D be a disk in the Euclidean plane with center o and radius r, and let C
be its boundary circle. For a positive integer n and a distance 0 < d < r,
choose a set of n unordered pairs of chords of C. The two chords in each
pair are parallel and are at distance d. Cut D along all the chords. Count
each connected region that contains no point of any cut, has boundary
contained in the cuts and C, and lies entirely between the two chords of
at least one pair.

What is the maximum m(n,d) over all such sets of pairs? The question gives
m(1,d) = 1, m(2,d) = 5, and m(3,d) = 13 for all admissible d, and conjectures
that m depends only on n. The theorem states the exact-value conjecture
suggested in the comments: m(n,d) = 2n² − 2n + 1. This value must be attained
and no admissible arrangement may exceed it.

The disk is taken closed. The pairs are indexed by Fin n, with distinct
indices representing distinct unordered pairs; different pairs may share
a chord. Each pair is represented by a unit normal and two signed offsets
from o, a and a + d, both strictly between −r and r so that the chords are
nondegenerate. Their supporting lines are at distance d, which is also
the distance between the chord segments. No general position is required.
Regions are the connected components after removing all the chords.
Lying between a pair means being contained in its open strip; neither
chord of that pair is required to meet the region boundary. Each qualifying
component is counted once, even if it lies in several strips.
-/

namespace OMA.S_mo_386159

open Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def chord (o : Plane) (r : ℝ) (u : Plane) (a : ℝ) : Set Plane :=
  Metric.closedBall o r ∩ {x | @Inner.inner ℝ Plane _ u (x - o) = a}

def countedRegions {n : ℕ} (o : Plane) (r d : ℝ)
    (u : Fin n → Plane) (a : Fin n → ℝ) : Set (Set Plane) :=
  let cuts := ⋃ i : Fin n, (chord o r (u i) (a i) ∪ chord o r (u i) (a i + d))
  let remaining := Metric.closedBall o r \ cuts
  {A | (∃ x ∈ remaining, A = connectedComponentIn remaining x) ∧
    frontier A ⊆ cuts ∪ Metric.sphere o r ∧
    ∃ i : Fin n, A ⊆ {x | a i < @Inner.inner ℝ Plane _ (u i) (x - o) ∧
      @Inner.inner ℝ Plane _ (u i) (x - o) < a i + d}}

noncomputable def attainableCounts (n : ℕ) (o : Plane) (r d : ℝ) : Set ENat :=
  {k | ∃ (u : Fin n → Plane) (a : Fin n → ℝ),
    (∀ i, ‖u i‖ = 1 ∧ |a i| < r ∧ |a i + d| < r) ∧
    Function.Injective (fun i : Fin n =>
      ({chord o r (u i) (a i), chord o r (u i) (a i + d)} : Set (Set Plane))) ∧
    (countedRegions o r d u a).encard = k}

theorem main : ∀ (n : ℕ) (o : Plane) (r d : ℝ),
    0 < n → 0 < d → d < r →
    IsGreatest (attainableCounts n o r d) ((2 * n ^ 2 - 2 * n + 1 : ℕ) : ENat) := by
  sorry

end OMA.S_mo_386159
