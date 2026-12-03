import Mathlib

/-!
# Roberts orthogonality and α-Isosceles orthogonality

Source: https://mathoverflow.net/questions/278779
Credit: @bufoproover

What distinguishes Roberts orthogonality from the α-isosceles orthogonality
of Alonso and Benítez? ([mathoverflow.net](https://mathoverflow.net/questions/278779/roberts-orthogonality-and-alpha-isosceles-orthogonality))

For vectors x and y in a real normed vector space, Roberts orthogonality
requires ‖x + t • y‖ = ‖x - t • y‖ for every real t, including zero.
In contrast, α-isosceles orthogonality tests this equality only at the fixed
nonzero real scalar α. ([revistas.ucm.es](https://revistas.ucm.es/index.php/REMA/article/download/REMA8989330053A/17209))

Thus Roberts orthogonality is the intersection of the α-isosceles relations
over all nonzero real α. For each such α, the converse fails in ℝ × ℝ with
the standard product sup norm: x = (2, 1) and y = (0, 1 / α) are
α-isosceles orthogonal but not Roberts orthogonal. ([leanprover-community.github.io](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Group/Constructions.html))
-/

namespace OMA.S_mo_278779

def RobertsOrthogonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : Prop :=
  ∀ t : ℝ, ‖x + t • y‖ = ‖x - t • y‖

def AlphaIsoscelesOrthogonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (x y : E) : Prop :=
  ‖x + α • y‖ = ‖x - α • y‖

theorem main :
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E),
      RobertsOrthogonal x y ↔
        ∀ α : ℝ, α ≠ 0 → AlphaIsoscelesOrthogonal α x y) ∧
    (∀ α : ℝ, α ≠ 0 →
      AlphaIsoscelesOrthogonal α ((2, 1) : ℝ × ℝ) (0, 1 / α) ∧
        ¬ RobertsOrthogonal ((2, 1) : ℝ × ℝ) (0, 1 / α)) := by
  sorry

end OMA.S_mo_278779
