import Mathlib

/-!
# Matrix representation of the automorphisms of the octonion's algebra without Lie's theory

Source: https://mathoverflow.net/questions/263006
Credit: @bufoproover

For every automorphism g of the real octonion algebra, the claimed form uses an
orthogonal real basis indexed by 0 through 7, with e₀ = 1 and e₁ through e₇
imaginary. It satisfies e₃ = e₁e₂, e₅ = e₁e₄, e₆ = e₂e₄, and e₇ = e₃e₄,
with e₂ perpendicular to e₁ and e₄ perpendicular to e₁, e₂, and e₁e₂.
The basis is not required to be normalized. The automorphism fixes e₁ and acts
on the ordered pairs (e₂, e₃), (e₄, e₅), and (e₆, e₇) by rotations with real
angles φ₁, φ₂, and φ₃, respectively. In each pair the first vector maps to
cosine times the first plus sine times the second, and the second maps to
negative sine times the first plus cosine times the second. The angles have
no prescribed range, and their sum is exactly π, not a congruence. ([mathoverflow.net](https://mathoverflow.net/questions/263006/matrix-representation-of-the-automorphisms-of-the-octonions-algebra-without-lie))

The source asks for a proof using composition algebras and linear algebra,
without Lie groups or Lie algebras. It treats preservation of the metric,
pointwise fixation of the real scalars, and preservation of the imaginary
subspace as facts about g, not additional hypotheses. ([mathoverflow.net](https://mathoverflow.net/questions/263006/matrix-representation-of-the-automorphisms-of-the-octonions-algebra-without-lie))

The octonions are modeled as Cayley–Dickson pairs of real quaternions, with the
Euclidean product inner product. The unit is (1, 0), and a pair is imaginary
when its first quaternion has zero real part. An automorphism is a real-linear
bijection preserving this unit and the Cayley–Dickson product. ([pages.uoregon.edu](https://pages.uoregon.edu/koch/Octonions.pdf))
-/

namespace OMA.S_mo_263006

abbrev Octonion := WithLp 2 (Quaternion ℝ × Quaternion ℝ)

noncomputable def octOne : Octonion :=
  WithLp.toLp 2 (1, 0)

noncomputable def octMul (x y : Octonion) : Octonion :=
  let (a, b) := WithLp.ofLp x
  let (c, d) := WithLp.ofLp y
  WithLp.toLp 2 (a * c - d * star b, star a * d + c * b)

theorem main :
    ∀ g : Octonion ≃ₗ[ℝ] Octonion,
      g octOne = octOne →
      (∀ x y : Octonion, g (octMul x y) = octMul (g x) (g y)) →
      ∃ (e : Module.Basis (Fin 8) ℝ Octonion) (φ₁ φ₂ φ₃ : ℝ),
        e 0 = octOne ∧
        (∀ i j : Fin 8, i ≠ j → inner ℝ (e i) (e j) = 0) ∧
        (∀ i : Fin 8, i ≠ 0 → (WithLp.ofLp (e i)).1.re = 0) ∧
        e 3 = octMul (e 1) (e 2) ∧
        e 5 = octMul (e 1) (e 4) ∧
        e 6 = octMul (e 2) (e 4) ∧
        e 7 = octMul (e 3) (e 4) ∧
        inner ℝ (e 2) (e 1) = 0 ∧
        inner ℝ (e 4) (e 1) = 0 ∧
        inner ℝ (e 4) (e 2) = 0 ∧
        inner ℝ (e 4) (octMul (e 1) (e 2)) = 0 ∧
        φ₁ + φ₂ + φ₃ = Real.pi ∧
        g (e 1) = e 1 ∧
        g (e 2) = Real.cos φ₁ • e 2 + Real.sin φ₁ • e 3 ∧
        g (e 3) = (-Real.sin φ₁) • e 2 + Real.cos φ₁ • e 3 ∧
        g (e 4) = Real.cos φ₂ • e 4 + Real.sin φ₂ • e 5 ∧
        g (e 5) = (-Real.sin φ₂) • e 4 + Real.cos φ₂ • e 5 ∧
        g (e 6) = Real.cos φ₃ • e 6 + Real.sin φ₃ • e 7 ∧
        g (e 7) = (-Real.sin φ₃) • e 6 + Real.cos φ₃ • e 7 := by
  sorry

end OMA.S_mo_263006
