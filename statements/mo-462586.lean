import Mathlib

/-!
# Sufficient condition for a probability distribution on $\mathbb Z_p$ to admit a square-root w.r.t convolution

Source: https://mathoverflow.net/questions/462586
Credit: @bufoproover

Let $p \ge 2$ be an integer, not necessarily prime, and let $Q$ be a probability
distribution on the additive group $\mathbb Z/p\mathbb Z$. What are necessary and
sufficient conditions on $Q$ for there to exist a probability distribution $D$
such that $D \star D = Q$? A probability distribution is a nonnegative real mass
function whose masses sum to one. Convolution at $k$ is the sum of
$D(j)D(k-j)$ over all residues $j$, with subtraction modulo $p$, and the
equality must hold at every residue. The source illustrates the question at
$p=2$, where the condition is $Q(1)\le 1/2$.

The general condition is stated using the counting-normalized discrete
Fourier transform, with kernel $\exp(-2\pi i jk/p)$ and no forward prefactor.
This is the transform in the source's Fourier discussion multiplied by
$\sqrt p$. A root exists exactly when one can choose a complex square root of
each Fourier coefficient, equal to one at frequency zero and conjugate
symmetric under $k \mapsto -k$, whose inverse transform is nonnegative at
every residue. Conjugate symmetry makes the inverse transform real.

The source asks in particular about Zipf laws. Here $k$ in the Zipf weight
is represented by its least nonnegative representative $0,\ldots,p-1$.
The mass at $k$ is proportional to $(k+1)^{-\beta}$ for a real $\beta>1$,
with one positive proportionality constant for all residues, fixed by the
unit total mass. The Zipf assertion is that every such law has a convolution
square root.
-/

namespace OMA.S_mo_462586

open scoped BigOperators

noncomputable def convolution {p : ℕ} [NeZero p]
    (f g : ZMod p → ℝ) (k : ZMod p) : ℝ :=
  ∑ j : ZMod p, f j * g (k - j)

theorem main :
    ∀ (p : ℕ) (hp : 2 ≤ p),
      letI : NeZero p := ⟨by omega⟩
      ∀ Q : ZMod p → ℝ, Q ∈ stdSimplex ℝ (ZMod p) →
        let hasRoot : Prop :=
          ∃ D : ZMod p → ℝ, D ∈ stdSimplex ℝ (ZMod p) ∧ convolution D D = Q
        (hasRoot ↔
          ∃ R : ZMod p → ℂ,
            R 0 = 1 ∧
            (∀ k, R k ^ 2 = ZMod.dft (fun j : ZMod p => Complex.ofReal (Q j)) k) ∧
            (∀ k, R (-k) = star (R k)) ∧
            (∀ j, 0 ≤ ((ZMod.dft (N := p) (E := ℂ)).symm R j).re)) ∧
        ((∃ β : ℝ, 1 < β ∧ ∃ c : ℝ, 0 < c ∧
            ∀ k : ZMod p, Q k = c * Real.rpow ((k.val : ℝ) + 1) (-β)) → hasRoot) := by
  sorry

end OMA.S_mo_462586
