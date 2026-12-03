import Mathlib

/-!
# A plane ray which limits onto itself

Source: https://mathoverflow.net/questions/418244
Credit: @bufoproover

A plane ray is the range `X` of a continuous injective map `f` from the
nonnegative real half-line `[0, ∞)` into `ℝ × ℝ`. The half-line includes
zero, and `X` carries the subspace topology inherited from the plane.

The ray limits onto itself if for every `x ∈ X` there is a sequence
`(aₙ)` in `[0, ∞)`, indexed by the natural numbers starting at zero, with
`aₙ → +∞` and `f(aₙ) → x`. This is expressed below by requiring the
image of `[t, ∞)` to be dense in `X` for every `t ∈ [0, ∞)`. Equivalently,
the image of each initial segment `[0, t]` is nowhere dense in `X`.

Is every such ray indecomposable? The affirmative statement is that no
two proper closed connected subsets of `X` have union `X`. Closedness
and connectedness are taken in the range subtype, and proper means
not equal to the whole ray. The optional assumption that `X` is
nowhere dense in the plane is not imposed.
-/

namespace OMA.S_mo_418244

theorem main :
    ∀ (f : Set.Ici (0 : ℝ) → ℝ × ℝ),
      Continuous f →
      Function.Injective f →
      (∀ t : Set.Ici (0 : ℝ), Dense (Set.rangeFactorization f '' Set.Ici t)) →
      ¬ (∃ A B : Set (Set.range f),
        IsClosed A ∧ IsConnected A ∧ A ≠ Set.univ ∧
        IsClosed B ∧ IsConnected B ∧ B ≠ Set.univ ∧
        A ∪ B = Set.univ) := by
  sorry

end OMA.S_mo_418244
