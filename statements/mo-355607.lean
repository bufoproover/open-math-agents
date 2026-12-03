import Mathlib

/-!
# When does $\min_x \max_y f(x,y) = \min_y \max_x f(x,y)$ hold for a real function $f(x,y)$?

Source: https://mathoverflow.net/questions/355607
Credit: @bufoproover

For a real-valued function of two real scalars or vectors, under what
conditions are these two iterated optimization values equal? Unlike in
von Neumann's minimax theorem, both outer operations minimize and both inner
operations maximize; the variables exchange roles. The source asks whether
convexity or concavity plays a role and suggests that equality may hold when
both optimizations are attained at points where the gradient vanishes.

The variables range over nonempty sets X and Y of real vectors, with
coordinates indexed by Fin m and Fin n respectively. The dimensions may
differ, and dimension one includes the scalar case. To include the source's
example f(x,y) = xy on all of ℝ, interpret the maxima as suprema and the
minima as infima in the extended reals, without requiring attainment. Both
values in that example are zero, although the slices at nonzero fixed
scalars are unbounded above.

The equality holds exactly when the following two tests agree for every real
threshold t: every superlevel set at a real level s strictly below t projects
onto all of X; and every such superlevel set projects onto all of Y. The
superlevel set at s consists of the pairs with s ≤ f(x,y). Testing levels
strictly below t allows a slice to have supremum t without attaining it.
-/

namespace OMA.S_mo_355607

theorem main :
    ∀ (m n : ℕ) (X : Set (Fin m → ℝ)) (Y : Set (Fin n → ℝ)),
      X.Nonempty → Y.Nonempty → ∀ f : X → Y → ℝ,
        ((⨅ x : X, ⨆ y : Y, (f x y : EReal)) =
          (⨅ y : Y, ⨆ x : X, (f x y : EReal))) ↔
          (∀ t : ℝ,
            (∀ s : ℝ, s < t → ∀ x : X, ∃ y : Y, s ≤ f x y) ↔
            (∀ s : ℝ, s < t → ∀ y : Y, ∃ x : X, s ≤ f x y)) := by
  sorry

end OMA.S_mo_355607
