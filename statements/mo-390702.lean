import Mathlib

/-!
# Convergence of Hahn series

Source: https://mathoverflow.net/questions/390702
Credit: @bufoproover

Let `f` be a bijection from the strictly positive integers to the strictly
positive rationals, and let `c n` be arbitrary complex coefficients. On the
slit plane `Ω`, obtained by removing the nonpositive real axis from `ℂ`,
consider `P_f(z) = ∑_{n=1}^∞ c n * z^(f n)`. Each power uses the holomorphic
branch that takes positive real values on the positive real axis.

The convergence set consists of the points of `Ω` where the partial sums
from index `1` through index `N`, in the order specified by `f`, tend to a
finite complex limit as `N` tends to infinity. Absolute convergence means
summability of the norms of the terms. A convergence set is nontrivial if
it has nonempty interior. Interior and boundary are taken in `ℂ`, measure
means planar Lebesgue measure, and paths must stay in the convergence set.

Q1: As for ordinary power series, does every such series with a nontrivial
convergence set have conditional convergence only on the boundary of that
set, with the boundary having measure zero? The statement is affirmative.

Q2: Nontrivial convergence sets of ordinary power series lie between an
open disk about the origin and its closure. What shapes can the nontrivial
convergence sets here have? The classification below is given as an exact
set description using ordinary complex polynomials: take a single sequence
`p` indexed by the nonnegative integers. For each positive integer `k` and
nonnegative integer `N`, intersect the closed sublevel sets
`‖p_i(z) - p_j(z)‖ ≤ 1/k` for all `i, j ≥ N`. Take the union over `N`,
the intersection over `k`, and finally restrict to `Ω`. Among sets with
nonempty interior, the sets given by this description are asserted to be
exactly the possible convergence sets.

Q2, specific existence question: Is there a series with a nontrivial
convergence set that is not path connected? The statement is affirmative.
-/

namespace OMA.S_mo_390702

abbrev Enumeration := PNat ≃ {q : ℚ // 0 < q}

noncomputable def seriesTerm (f : Enumeration) (c : PNat → ℂ) (z : ℂ)
    (n : PNat) : ℂ :=
  c n * Complex.cpow z ((f n).val : ℂ)

def convergenceSet (f : Enumeration) (c : PNat → ℂ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∧
    ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => (Finset.range N).sum
        (fun k => seriesTerm f c z (Nat.succPNat k)))
      Filter.atTop (nhds L)}

def absoluteConvergenceSet (f : Enumeration) (c : PNat → ℂ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∧ Summable (fun n : PNat => ‖seriesTerm f c z n‖)}

def polynomialShape (p : ℕ → Polynomial ℂ) : Set ℂ :=
  Complex.slitPlane ∩
    (⋂ k : PNat, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
      {z : ℂ | ‖Polynomial.eval z (p (N + m) - p (N + n))‖ ≤
        1 / ((k : ℕ) : ℝ)})

theorem main :
    (∀ (f : Enumeration) (c : PNat → ℂ),
      let D := convergenceSet f c
      (interior D).Nonempty →
        ((D \ absoluteConvergenceSet f c) ⊆ frontier D) ∧
          MeasureTheory.volume (frontier D) = 0) ∧
    (∀ D : Set ℂ, (interior D).Nonempty →
      ((∃ (f : Enumeration) (c : PNat → ℂ), convergenceSet f c = D) ↔
        (∃ p : ℕ → Polynomial ℂ, polynomialShape p = D))) ∧
    (∃ (f : Enumeration) (c : PNat → ℂ),
      let D := convergenceSet f c
      (interior D).Nonempty ∧ ¬ IsPathConnected D) := by
  sorry

end OMA.S_mo_390702
