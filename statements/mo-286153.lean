import Mathlib

/-!
# Some quasi differential equations

Source: https://mathoverflow.net/questions/286153
Credit: @bufoproover

Let Hol(ℂ) be the ring of entire holomorphic functions with pointwise
operations. The source asks which entire functions `f` have derivatives
`f, f′, f″, …` that generate the whole ring as a Hol(ℂ)-module. It also asks
which entire functions have a derivative-tail span independent of the
starting index, both over ℂ and over Hol(ℂ).

Derivative orders and starting indices range over all natural numbers,
including zero, with `f⁽⁰⁾ = f`. The tail starting at `n` includes every
derivative of order at least `n`. Independence means equality for every
pair of starting indices, not just eventual equality. Spans use finite
linear combinations, with constant coefficients over ℂ and entire
coefficients over Hol(ℂ). A span over Hol(ℂ) is an ideal.

The first classification consists of the nonzero entire functions whose
zero multiplicities have a uniform natural-number bound. The ℂ-tail
classification consists of the finite sums of `p(z) exp(a z)` with `p` a
complex polynomial and `a` a nonzero complex number. The empty sum is
allowed and represents the zero function.

For the Hol(ℂ)-tail classification, for every `n` there must be a
natural-number bound on the multiplicities of the zeros of `f⁽ⁿ⁺¹⁾` at
points where `f⁽ⁿ⁾` does not vanish. The bound may depend on `f` and `n`,
but not on the point. An identically zero derivative has infinite order
of vanishing at every point. In particular, the zero function satisfies
both tail conditions.
-/

namespace OMA.S_mo_286153

open scoped BigOperators

noncomputable def entireFunctions : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ∀ z : ℂ, AnalyticAt ℂ f z}
  zero_mem' := by
    intro z
    change AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z
    exact analyticAt_const
  one_mem' := by
    intro z
    change AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z
    exact analyticAt_const
  add_mem' := by
    intro f g hf hg z
    exact AnalyticAt.add (hf z) (hg z)
  mul_mem' := by
    intro f g hf hg z
    exact AnalyticAt.mul (hf z) (hg z)
  algebraMap_mem' := by
    intro c z
    change AnalyticAt ℂ (fun _ : ℂ => c) z
    exact analyticAt_const

abbrev Entire := ↥entireFunctions

noncomputable def entireDerivative (f : Entire) (n : ℕ) : Entire :=
  ⟨iteratedDeriv n (f : ℂ → ℂ), by
    intro z
    change AnalyticAt ℂ (iteratedDeriv n (f : ℂ → ℂ)) z
    rw [iteratedDeriv_eq_iterate]
    apply AnalyticAt.iterated_deriv
    exact f.property z⟩

noncomputable def derivativeTail (f : Entire) (n : ℕ) : Set Entire :=
  entireDerivative f '' Set.Ici n

def IsExpPolyWithNonzeroFrequencies (f : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ),
    (∀ i, a i ≠ 0) ∧
      ∀ z : ℂ, f z = ∑ i, (p i).eval z * Complex.exp (a i * z)

theorem main : ∀ f : Entire,
    (Ideal.span (derivativeTail f 0) = ⊤ ↔
      f ≠ 0 ∧ ∃ N : ℕ, ∀ z : ℂ, (f : ℂ → ℂ) z = 0 →
        analyticOrderAt (f : ℂ → ℂ) z ≤ ↑N) ∧
    ((∀ n m : ℕ, Submodule.span ℂ (derivativeTail f n) =
        Submodule.span ℂ (derivativeTail f m)) ↔
      IsExpPolyWithNonzeroFrequencies (f : ℂ → ℂ)) ∧
    ((∀ n m : ℕ, Ideal.span (derivativeTail f n) =
        Ideal.span (derivativeTail f m)) ↔
      ∀ n : ℕ, ∃ N : ℕ, ∀ z : ℂ,
        iteratedDeriv n (f : ℂ → ℂ) z ≠ 0 →
        iteratedDeriv (n + 1) (f : ℂ → ℂ) z = 0 →
        analyticOrderAt (iteratedDeriv (n + 1) (f : ℂ → ℂ)) z ≤ ↑N) := by
  sorry

end OMA.S_mo_286153
