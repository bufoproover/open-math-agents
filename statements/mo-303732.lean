import Mathlib

/-!
# A system of homogeneous linear equations

Source: https://mathoverflow.net/questions/303732
Credit: @bufoproover

Let `p > 10` be a prime natural number and fix a primitive `p`-th root of unity
`ω` in `ℂ`. The points of the affine plane are pairs in `ZMod p × ZMod p`.
Let `X = {(x, 0)}`, `Y = {(0, y)}`, and `Z = {(z, z)}`, with `x`, `y`, and `z`
ranging over `ZMod p`. The pencils parallel to `X`, `Y`, and `Z` consist,
respectively, of the lines with `y = c`, `x = c`, and `x - y = c`, where
`c` ranges over all of `ZMod p` in each pencil.

For a subset `S` of the plane, take one complex unknown `x_s` for each
`s ∈ S`. For each line `ℓ` in the first two pencils, require the sum of `x_s`
over `S ∩ ℓ` to be zero. For each line in the third pencil, require the sum
of `χ(s) * x_s` over `S ∩ ℓ` to be zero, where `χ(x, y) = ω ^ (ZMod.val x)`.
Here `ZMod.val x` is the representative in `0, ..., p - 1`. Empty sums are
zero. Thus there are `3p` equations in `|S|` unknowns.

Does there exist such an `S` with `|S| < 3p` and a solution whose support
`{s ∈ S | x_s ≠ 0}` meets every affine line? An arbitrary affine line is
parametrized by `a + t • d`, where `a` is any point, `d` is any nonzero
direction vector, and `t` ranges over all of `ZMod p`.
-/

namespace OMA.S_mo_303732

open scoped BigOperators

theorem main :
    ∀ (p : ℕ), Nat.Prime p → 10 < p →
    ∀ (ω : ℂ), IsPrimitiveRoot ω p →
    ∃ (S : Finset (ZMod p × ZMod p)) (x : {s // s ∈ S} → ℂ),
      S.card < 3 * p ∧
      (∀ c : ZMod p,
        (∑ s ∈ S.attach.filter (fun s => s.val.2 = c), x s) = 0) ∧
      (∀ c : ZMod p,
        (∑ s ∈ S.attach.filter (fun s => s.val.1 = c), x s) = 0) ∧
      (∀ c : ZMod p,
        (∑ s ∈ S.attach.filter (fun s => s.val.1 - s.val.2 = c),
          ω ^ (ZMod.val s.val.1) * x s) = 0) ∧
      (∀ a d : ZMod p × ZMod p, d ≠ 0 →
        ∃ (t : ZMod p) (s : {s // s ∈ S}),
          s.val = a + t • d ∧ x s ≠ 0) := by
  sorry

end OMA.S_mo_303732
