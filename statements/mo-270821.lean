import Mathlib

/-!
# The image of annuli of the non-Archimedean projective line by rational functions

Source: https://mathoverflow.net/questions/270821
Credit: @bufoproover

Let `K` be an algebraically closed field complete for its non-Archimedean
absolute value. Write `D(a, r)` for the closed metric ball with center `a`
and radius `r`, and `D(a, r)⁻` for the corresponding open metric ball.
For every `a ∈ K`, every real `r`, and every polynomial `φ ∈ K[T]`, can one
choose a finite set `A` of centers in `D(a, r)` so that the image under
evaluation of `φ` of `D(a, r)` minus the union of the `D(x, r)⁻` for
`x ∈ A` is exactly `D(b, R)` minus the union of the `D(y, R)⁻` for
`y ∈ B`, for some finite set `B` of centers in `K`, some `b ∈ K`, and some
real `R`?

The source centers are chosen existentially, not prescribed. Each union is
indexed by its finite set of centers, which may be empty. There is no
requirement that the target centers lie in `D(b, R)`. Both radii range over
all reals, and the balls use the usual non-strict and strict distance
inequalities, respectively. On each side all deleted open balls have the
same radius as the closed ball on that side.
-/

namespace OMA.S_mo_270821

theorem main :
    ∀ (K : Type*) [NormedField K] [IsUltrametricDist K]
      [CompleteSpace K] [IsAlgClosed K] (a : K) (r : ℝ) (φ : Polynomial K),
      ∃ (A B : Finset K) (b : K) (R : ℝ),
        (∀ x ∈ A, x ∈ Metric.closedBall a r) ∧
          Set.image (fun x : K => φ.eval x)
              (Metric.closedBall a r \ (⋃ x ∈ A, Metric.ball x r)) =
            Metric.closedBall b R \ (⋃ y ∈ B, Metric.ball y R) := by
  sorry

end OMA.S_mo_270821
