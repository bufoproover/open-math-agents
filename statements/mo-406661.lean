import Mathlib

/-!
# Axiomatizing projective Hilbert spaces

Source: https://mathoverflow.net/questions/406661
Credit: @bufoproover

Let H be a complex Hilbert space. Its projectivization consists of nonzero
vectors modulo multiplication by nonzero complex scalars. The ray product
of [v] and [w] is |⟨v, w⟩| / (‖v‖ ‖w‖), independent of the representatives.
This product is symmetric, equals 1 exactly on equal rays, and has the
following orthogonal combination property: if f(x, y) = 0, then for every
a, b ∈ [0, 1] with a² + b² = 1 there is a z with f(x, z) = a and f(y, z) = b.

The question asks for necessary and sufficient conditions on a function
f : X × X → [0, 1] for it to be the ray product of a complex projective
Hilbert space. A realization is a bijection onto all rays of H that
preserves the ray product, not just an embedding into its rays. The formula
uses Mathlib's chosen nonzero representatives. There is no dimension or
separability restriction; X may be empty, realized by the zero space.
The carrier of H is taken in the same Lean universe as X.

The criterion below allows auxiliary phases, which are not part of the
input. The distance √(1 − f(x, y)²) must define a complete metric on X.
There must also be a complex kernel K with K(x, x) = 1 and |K(x, y)| = f(x, y)
whose matrix on every finite tuple in X is Hermitian positive semidefinite.
Tuples are indexed by Fin n for every natural n, including zero, and may
have repeated entries. For finitely supported complex coefficients c, let
Q_K(c) be the sum of conj(c(x)) K(x, y) c(y) over both indices in the
support of c. Whenever Q_K(c) is nonzero, there must be a z ∈ X and a
nonzero complex scalar a such that Q_K(c − a δ_z) = 0, where δ_z is 1 at z
and zero elsewhere. This says that every nonzero finite combination of
the Gram vectors is proportional to one of them.
-/

namespace OMA.S_mo_406661

open scoped ComplexOrder

noncomputable def gramSq {X : Type*} (K : X → X → ℂ) (c : X →₀ ℂ) : ℂ :=
  c.sum fun x a => c.sum fun y b => star a * K x y * b

def IsRayProduct.{u} {X : Type u} (f : X × X → Set.Icc (0 : ℝ) 1) : Prop :=
  ∃ (H : Type u) (g : NormedAddCommGroup H),
    letI : NormedAddCommGroup H := g
    ∃ i : InnerProductSpace ℂ H,
      letI : InnerProductSpace ℂ H := i
      CompleteSpace H ∧
        ∃ e : X ≃ Projectivization ℂ H, ∀ x y : X,
          (f (x, y)).val =
            ‖Inner.inner ℂ (e x).rep (e y).rep‖ / (‖(e x).rep‖ * ‖(e y).rep‖)

variable {X : Type*} (f : X × X → Set.Icc (0 : ℝ) 1)

theorem main :
    IsRayProduct f ↔
      ((∃ m : MetricSpace X,
          letI : MetricSpace X := m
          CompleteSpace X ∧
            ∀ x y : X, dist x y = Real.sqrt (1 - (f (x, y)).val ^ 2)) ∧
        ∃ K : X → X → ℂ,
          (∀ (n : ℕ) (s : Fin n → X),
            (Matrix.of (fun (i j : Fin n) => K (s i) (s j))).PosSemidef) ∧
          (∀ x : X, K x x = 1) ∧
          (∀ x y : X, ‖K x y‖ = (f (x, y)).val) ∧
          (∀ c : X →₀ ℂ, gramSq K c ≠ 0 →
            ∃ (z : X) (a : ℂ), a ≠ 0 ∧ gramSq K (c - Finsupp.single z a) = 0)) := by
  sorry

end OMA.S_mo_406661
