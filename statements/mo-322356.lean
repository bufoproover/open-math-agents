import Mathlib

/-!
# Random walk on $\mathbf{Z}_d$ with Jacobi $\theta$ transition probabilities

Source: https://mathoverflow.net/questions/322356
Credit: @bufoproover

Let $d$ be a positive odd integer and consider the random walk on the integers
modulo $d$ with one-step transition probabilities
\[
p_{kl}=\sqrt{\frac{\xi^2}{d}}\,
\frac{1}{\theta_3(0,i/(d\xi^2))}\,
\theta_3((l-k)/d,i\xi^2/d),
\qquad
\theta_3(z,\tau)=\sum_{n\in\mathbf Z}\exp(i\pi\tau n^2+2\pi inz),
\quad \operatorname{Im}\tau>0,\ z\in\mathbf C.
\]
Here $\xi$ is real and nonzero, and the square root is nonnegative. The
difference $l-k$ in the theta argument is taken using representatives in
$\{0,\ldots,d-1\}$. Mathlib calls this two-variable theta function `jacobiTheta₂`;
the transition formula is real-valued and is represented by its real part.

For a walk of $M$ steps, compute the probability of visiting the residue
$a=(d-1)/2$ an even number of times minus the probability of visiting it an
odd number of times. The starting state is left as a parameter $x=X_0$.
Visits are counted at times $1$ through $M$, including repeated stays at $a$
but not the initial state. Here $M$ is a natural number. A path records the
$M$ post-step positions and has weight given by the product of its transition
probabilities, with empty product one.

The exact finite answer asserted here is the sum of row $x$ of $(PD)^M$,
where $P=(p_{kl})$ has departure states as rows and arrival states as columns,
and $D$ is diagonal with entry $-1$ at $a$ and $1$ at every other state.
-/

namespace OMA.S_mo_322356

open scoped BigOperators

noncomputable def transition (d : ℕ) (ξ : ℝ) : Matrix (ZMod d) (ZMod d) ℝ :=
  fun k l =>
    (Complex.ofReal (Real.sqrt (ξ ^ 2 / (d : ℝ))) *
      (1 / jacobiTheta₂ 0 (Complex.I / ((d : ℂ) * (ξ : ℂ) ^ 2))) *
      jacobiTheta₂ (((l.val : ℂ) - (k.val : ℂ)) / (d : ℂ))
        (Complex.I * (ξ : ℂ) ^ 2 / (d : ℂ))).re

theorem main : ∀ (d : ℕ) (hd : Odd d) (ξ : ℝ) (_ : ξ ≠ 0)
    (M : ℕ) (x : ZMod d),
    letI : NeZero d := ⟨by
      rcases hd with ⟨q, hq⟩
      omega⟩
    let P := transition d ξ
    let a : ZMod d := ↑((d - 1) / 2 : ℕ)
    let D : Matrix (ZMod d) (ZMod d) ℝ :=
      Matrix.diagonal (fun j => if j = a then -1 else 1)
    let N (w : Fin M → ZMod d) : ℕ :=
      (Finset.univ.filter (fun t => w t = a)).card
    let W (w : Fin M → ZMod d) : ℝ :=
      ∏ t : Fin M, P (Matrix.vecCons x w t.castSucc) (w t)
    (∑ w : Fin M → ZMod d, if Even (N w) then W w else 0) -
      (∑ w : Fin M → ZMod d, if Odd (N w) then W w else 0) =
      ∑ y : ZMod d, ((P * D) ^ M) x y := by
  sorry

end OMA.S_mo_322356
