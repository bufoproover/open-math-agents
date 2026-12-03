import Mathlib

/-!
# Enveloping a Jordan curve with a trace of another one

Source: https://mathoverflow.net/questions/296585
Credit: @bufoproover

Let γ and δ be parametrised Jordan curves in the plane: homeomorphisms from
the unit circle onto their respective images. Here the unit circle is
Mathlib's `Circle`, the plane is `EuclideanSpace ℝ (Fin 2)`, and the
parametrisations are expressed as continuous injective maps.

For every s on the unit circle, translate γ by δ(s) − γ(s), so that the
translated curve is γₛ(t) = γ(t) − γ(s) + δ(s). Assume that the image of γₛ
intersects the image of δ exactly in the singleton {δ(s)} for every s on the
circle. The hypothesis is not restricted to a dense subset, and δ need not
be a rotation of γ.

Does it follow that there exist convex bodies G and D whose topological
boundaries are the images of γ and δ, respectively, and that for every s
there are parallel supporting lines to G at γ(s) and to D at δ(s)?

A convex body here is a compact convex set with nonempty interior. The
supporting lines at the two points are level sets of a common nonzero real
linear functional, which may depend on s. Each body may lie in either of
the two closed half-planes determined by its supporting line, independently
of the other body.
-/

namespace OMA.S_mo_296585

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (γ δ : Circle → Plane),
      Continuous γ → Function.Injective γ →
      Continuous δ → Function.Injective δ →
      (∀ s : Circle, Set.range (fun t : Circle => γ t - γ s + δ s) ∩
        Set.range δ = {δ s}) →
      ∃ G D : ConvexBody Plane,
        (interior (G : Set Plane)).Nonempty ∧
        (interior (D : Set Plane)).Nonempty ∧
        Set.range γ = frontier (G : Set Plane) ∧
        Set.range δ = frontier (D : Set Plane) ∧
        (∀ s : Circle, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
          IsExtrOn (⇑ℓ) (G : Set Plane) (γ s) ∧
          IsExtrOn (⇑ℓ) (D : Set Plane) (δ s)) := by
  sorry

end OMA.S_mo_296585
