import Mathlib

/-!
# Connecting the higher energies of GP and KdV via a Riccati equation

Source: https://mathoverflow.net/questions/453704
Credit: @bufoproover

Let `u` and `v` be real-valued Schwartz functions on ℝ. Take `ε > 0`,
`x ∈ ℝ`, and `Y ∈ ℂ` with `Re Y < 0`. The square root sends
`r exp(i θ)` to `√r exp(i θ / 2)` for `r > 0` and `0 ≤ θ < 2π`.

The matrix equation is `0 = -Mₓ + YM - (M² + (σ₁ M)²)/2 + F`, where
`σ₁ = [[0, 1], [1, 0]]`. Write `a = -u - ε²v/2`, `d = v - ε²v/2`,
`q = ε²Y²(u + v)/4`, and `s = √(1 - ε²Y²/2)`. Then the rows of `F` are
`(a, i(d - q)/s)` and `(-i(a + q)/s, d)`. The scalar equations are
`0 = -φₓ + Yφ - φ² - u` and `0 = -ψₓ + Yψ - ψ² + v`.

The question concerns the coefficients obtained by substituting the series
for `M`, `φ`, and `ψ` in powers of `t = Y⁻¹`, starting at degree zero.
A formal solution is obtained by multiplying each equation by `t` and
matching coefficients, differentiating in `x` coefficientwise. The chosen
branch gives `1/s = t (i√2/ε) (1 - 2t²/ε²)^(-1/2)` at infinity in the
left half-plane, with the last factor expanded with constant coefficient one.
The source describes a vanishing boundary condition at `|Y| = ∞` for the
analytic matrix equation. The coefficient question uses the formal recursion:
it does not require convergence or set `M₀ = 0`, since matching the constant
coefficient forces `M₀` to be minus the constant coefficient of `tF`.
Starting the rearranged equations at zero and iterating `n + 1` times gives
the degree `n` coefficients.

For every `n ≥ 0` and every fixed `u`, `v`, and `x`, the claim is that
`(Mₙ)₁₁ - φₙ` and `(Mₙ)₂₂ - ψₙ` are both `O(ε²)` as `ε → 0` from above.
The source uses one-based matrix indices; the corresponding Lean indices
are `0, 0` and `1, 1`.
-/

namespace OMA.S_mo_453704

abbrev SeriesMatrix := Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)

noncomputable def sigma1 : SeriesMatrix :=
  !![0, 1; 1, 0]

noncomputable def reciprocalRootOverT (ε : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    let k := n / 2
    if n % 2 = 0 then
      (Complex.I * (Real.sqrt 2 : ℂ) / (ε : ℂ)) *
        ((Nat.choose (2 * k) k : ℂ) / (4 : ℂ) ^ k) *
        (2 / (ε : ℂ) ^ 2) ^ k
    else 0

noncomputable def scaledForcing (ε u v : ℝ) : SeriesMatrix :=
  let t : PowerSeries ℂ := PowerSeries.X
  let U := PowerSeries.C (u : ℂ)
  let V := PowerSeries.C (v : ℂ)
  let b := PowerSeries.C ((ε : ℂ) ^ 2 / 2) * V
  let a := -U - b
  let d := V - b
  let q := PowerSeries.C ((ε : ℂ) ^ 2 / 4) * (U + V)
  let i := PowerSeries.C Complex.I
  let h := reciprocalRootOverT ε
  !![t * a, i * (t ^ 2 * d - q) * h;
     -i * (t ^ 2 * a + q) * h, t * d]

noncomputable def seriesDeriv (f : ℝ → PowerSeries ℂ) (x : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => deriv (fun y => PowerSeries.coeff n (f y)) x

noncomputable def matrixIter (u v : SchwartzMap ℝ ℝ) (ε : ℝ) :
    ℕ → ℝ → SeriesMatrix
  | 0 => fun _ => 0
  | k + 1 => fun x =>
      let m := matrixIter u v ε k
      let a := m x
      let dx : SeriesMatrix :=
        Matrix.of fun i j => seriesDeriv (fun y => m y i j) x
      (PowerSeries.X : PowerSeries ℂ) •
        (dx + PowerSeries.C (1 / 2 : ℂ) • (a ^ 2 + (sigma1 * a) ^ 2)) -
        scaledForcing ε (u x) (v x)

noncomputable def scalarIter (f : ℝ → ℂ) : ℕ → ℝ → PowerSeries ℂ
  | 0 => fun _ => 0
  | k + 1 => fun x =>
      let a := scalarIter f k
      PowerSeries.X * (seriesDeriv a x + (a x) ^ 2 - PowerSeries.C (f x))

theorem main :
    ∀ (u v : SchwartzMap ℝ ℝ) (n : ℕ) (x : ℝ),
      let M := fun ε : ℝ => matrixIter u v ε (n + 1) x
      let φ := scalarIter (fun y => -(u y : ℂ)) (n + 1) x
      let ψ := scalarIter (fun y => (v y : ℂ)) (n + 1) x
      let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
      Asymptotics.IsBigO l
        (fun ε : ℝ => PowerSeries.coeff n (M ε 0 0) - PowerSeries.coeff n φ)
        (fun ε : ℝ => ε ^ 2) ∧
      Asymptotics.IsBigO l
        (fun ε : ℝ => PowerSeries.coeff n (M ε 1 1) - PowerSeries.coeff n ψ)
        (fun ε : ℝ => ε ^ 2) := by
  sorry

end OMA.S_mo_453704
