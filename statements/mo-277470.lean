import Mathlib

/-!
# A sum with integer parts

Source: https://mathoverflow.net/questions/277470
Credit: @bufoproover

The source considers sets `A` of reals for which the sum of `1/a` diverges
to positive infinity and the sum of `1/a²` is finite. Its examples are the
positive integers and `A = {k log(k + 1) : k = 1, 2, ...}`, with the natural
logarithm. It reports divergence on the scale of `(log n)²` for the first
example and numerical evidence of a finite limit for the second, without
specifying its value. ([mathoverflow.net](https://mathoverflow.net/questions/277470/a-sum-with-integer-parts))

For each positive integer `n`, set `φₙ(x, x) = 0` and, for distinct `x, y` in
`A`, set `φₙ(x, y) = ⌊n/(xy)⌋/n − (⌊n/x⌋/n)(⌊n/y⌋/n)`. The brackets are
integer floors, cast to reals before division. The defining sum `Sₙ(A)`
runs over all ordered pairs of elements of `A`, each counted once.

The displayed restriction to `xy ≤ n` is not valid: at `n = 5`, the omitted
pairs `(2 log 3, 3 log 4)` and its reverse each contribute `−2/25`, and all
other omitted terms vanish. The statement uses the unrestricted defining
sum. For the logarithmic set this sum has finite support at each `n`:
`k log(k + 1) > k/2`, so either index exceeding `4n` makes both terms of
the summand vanish. The limit to be shown for this set, as `n` tends to
infinity through the positive integers, is `−π²/6`.
-/

namespace OMA.S_mo_277470

noncomputable def logSet : Set ℝ :=
  Set.range (fun k : ℕ+ =>
    let r : ℝ := ((k : ℕ) : ℝ)
    r * Real.log (r + 1))

noncomputable def phi (n : ℕ+) (x y : ℝ) : ℝ := by
  classical
  let t : ℝ := ((n : ℕ) : ℝ)
  exact if x = y then 0 else
    (Int.floor (t / (x * y)) : ℝ) / t -
      ((Int.floor (t / x) : ℝ) / t) * ((Int.floor (t / y) : ℝ) / t)

noncomputable def unrestrictedSum (n : ℕ+) : ℝ :=
  tsum (fun p : ↥logSet × ↥logSet => phi n p.1.val p.2.val)

theorem main :
    Filter.Tendsto unrestrictedSum Filter.atTop (nhds (-(Real.pi ^ 2 / 6))) := by
  sorry

end OMA.S_mo_277470
