import Mathlib

/-!
# Most visited vertex in a random walk with place dependent drift

Source: https://mathoverflow.net/questions/233210
Credit: @bufoproover

Consider the Markov chain on the integers with
$P(x,x+1)=1-P(x,x-1)=\frac12+e^{-|x|}\mathbf{1}_{\{x\ne 0\}}$.
The indicator is one off zero and zero at zero. All transitions other than
the two indicated nearest-neighbor steps have probability zero.

Do there exist positive real constants $c,C$ such that
$c P^t(z,z)\le P^t(0,0)\le C P^t(z,z)$ for every integer $z$ and
every natural number $t$? Here $P^t(x,y)$ is the probability of being at
$y$ after exactly $t$ steps starting at $x$. Time zero is included, with
$P^0(x,y)$ equal to one when $x=y$ and zero otherwise. The same pair of
constants must work at all vertices and times, including odd times.
-/

namespace OMA.S_mo_233210

noncomputable def transition (x y : ℤ) : ℝ :=
  let p : ℝ := 1 / 2 + Real.exp (-abs (x : ℝ)) * (if x ≠ 0 then 1 else 0)
  if y = x + 1 then p else if y = x - 1 then 1 - p else 0

noncomputable def transitionPow : ℕ → ℤ → ℤ → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y =>
      transition x (x + 1) * transitionPow t (x + 1) y +
        transition x (x - 1) * transitionPow t (x - 1) y

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (z : ℤ) (t : ℕ),
        c * transitionPow t z z ≤ transitionPow t 0 0 ∧
          transitionPow t 0 0 ≤ C * transitionPow t z z := by
  sorry

end OMA.S_mo_233210
