import Mathlib

/-!
# Asymptotics for $\sum_{n \leq x} \frac{(-1)^{n-1} \overline{\chi}(n)M(n,\chi)}{n}$

Source: https://mathoverflow.net/questions/445289
Credit: @bufoproover

Let $\mu$ be the Möbius function and let $\chi$ be a primitive complex-valued
Dirichlet character of positive integer modulus $q$. Evaluate $\chi$ at an
integer by reducing it modulo $q$, and let $\overline{\chi}(n)$ denote the
complex conjugate of $\chi(n)$. Define
$M(n,\chi)=\sum_{1\le j\le n}\mu(j)\chi(j)$ and
$f(x,\chi)=\sum_{1\le n\le x}(-1)^{n-1}\overline{\chi}(n)M(n,\chi)/n$.
Both sums are over positive integers, with the upper endpoint included.
For real $x$, the outer sum therefore ends at $\lfloor x\rfloor$.

Fix any real $\varepsilon>0$. Is $f(x,\chi)=\Omega(x^{1/2-\varepsilon})$
for infinitely many $x$ tending to infinity? The source expects an affirmative
answer. Here this means that a single constant $c>0$, which may depend on
$q$, $\chi$, and $\varepsilon$, satisfies
$\lVert f(x,\chi)\rVert \ge c x^{1/2-\varepsilon}$ for arbitrarily large
real $x$, where the norm is the complex modulus.
-/

namespace OMA.S_mo_445289

open scoped BigOperators

noncomputable def M {q : ℕ} (n : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, (↑(ArithmeticFunction.moebius j) : ℂ) * χ (j : ZMod q)

noncomputable def f {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    (-1 : ℂ) ^ (n - 1) * star (χ (n : ZMod q)) * M n χ / (n : ℂ)

theorem main : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    DirichletCharacter.IsPrimitive χ → ∀ (ε : ℝ), 0 < ε →
      ∃ c : ℝ, 0 < c ∧
        Filter.Frequently
          (fun x : ℝ => c * Real.rpow x ((1 : ℝ) / 2 - ε) ≤ ‖f x χ‖)
          Filter.atTop := by
  sorry

end OMA.S_mo_445289
