import Mathlib

/-!
# probabilistic interpretation of a finite difference scheme

Source: https://mathoverflow.net/questions/208039
Credit: @bufoproover

For the Langevin process obtained by pairing the time integral of a standard
Wiener process with the Wiener process itself, can the finite difference scheme
printed in the source be interpreted as a discrete Fokker–Planck equation
for a random walker?

The lattice sites are `(i Δx, j Δy, n Δt)`, with `i, j ∈ ℤ`, `n ∈ ℕ`
starting at zero, and arbitrary positive `Δx`, `Δy`, and `Δt`.
The scheme uses `D = (Δy)^2 / Δt`, the centered second difference in `j`,
the backward first difference in `i` when `j < 0`, and the forward first
difference in `i` when `j > 0`, with neither first difference at `j = 0`.
The initial mass is one at `(0, 0)` and zero elsewhere. A probabilistic
interpretation must give a probability mass function at each time whose
site masses satisfy the printed update at every site.

The answer for the printed scheme is negative. The first update puts mass
`1/2` at each of `(0, -1)` and `(0, 1)` and zero elsewhere. The second update
therefore gives mass `-Δt Δy / (2 Δx)` at the index `(-1, 1)`, ruling out
even a sequence of probability marginals.
-/

namespace OMA.S_mo_208039

noncomputable def langevinStep (dx dy dt : ℝ) (p : ℤ × ℤ → ℝ) :
    ℤ × ℤ → ℝ :=
  fun z =>
    let i := z.1
    let j := z.2
    let D := dy ^ 2 / dt
    p (i, j) + dt *
      (D / 2 * ((p (i, j + 1) - 2 * p (i, j) + p (i, j - 1)) / dy ^ 2)
        - (if j < 0 then
            (j : ℝ) * dy * ((p (i, j) - p (i - 1, j)) / dx)
          else 0)
        - (if 0 < j then
            (j : ℝ) * dy * ((p (i + 1, j) - p (i, j)) / dx)
          else 0))

def Claim : Prop := ∀ (dx dy dt : ℝ), 0 < dx → 0 < dy → 0 < dt →
    ¬ ∃ p : ℕ → PMF (ℤ × ℤ),
      p 0 = PMF.pure (0, 0) ∧
        ∀ n : ℕ,
          (fun z : ℤ × ℤ => ENNReal.toReal (p (n + 1) z)) =
            langevinStep dx dy dt (fun z => ENNReal.toReal (p n z))


theorem main : Claim := by
  sorry

end OMA.S_mo_208039
