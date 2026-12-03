import Mathlib

/-!
# Local isometry of complete length spaces that is not a covering map

Source: https://mathoverflow.net/questions/295900
Credit: @bufoproover

Let π : M̃ → M be a surjective local isometry between complete length spaces.
Here local isometry means that each x in M̃ has an open neighborhood U on
which π preserves the metric distances and whose image is open in M.
Both U and its image use the metrics restricted from their ambient spaces.

If M is locally convex, meaning that each point has a neighborhood in
which any two points are joined by a unique geodesic, then π is a
covering map. Can local convexity be dropped? If not, give a
counterexample: a map as above that is not a covering map in the sense
of a locally trivial bundle with discrete fibers.

The length-space condition means that for each pair x, y and every
real ε > 0 there is a continuous path on [0, 1] from x to y whose
length is strictly less than the distance from x to y plus ε. Path
length is the total metric variation on [0, 1].
-/

namespace OMA.S_mo_295900

def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) (ε : ℝ), 0 < ε →
    ∃ p : Path x y,
      eVariationOn (fun t : ℝ => p.extend t) (Set.Icc (0 : ℝ) 1) <
        edist x y + ENNReal.ofReal ε

def IsLocalIsometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ x : X, ∃ U : Set X,
    IsOpen U ∧ x ∈ U ∧ IsOpen (f '' U) ∧
      Isometry (fun u : U => f u.val)

theorem main :
    ∃ (Mtilde M : Type) (dtilde : MetricSpace Mtilde) (d : MetricSpace M),
      letI : MetricSpace Mtilde := dtilde
      letI : MetricSpace M := d
      CompleteSpace Mtilde ∧ CompleteSpace M ∧
        IsLengthSpace Mtilde ∧ IsLengthSpace M ∧
        ∃ π : Mtilde → M,
          Function.Surjective π ∧ IsLocalIsometry π ∧ ¬ IsCoveringMap π := by
  sorry

end OMA.S_mo_295900
