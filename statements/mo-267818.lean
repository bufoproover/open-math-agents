import Mathlib

/-!
# A proof for this equivalent version of the Infrared Bound/Gaussian Domination

Source: https://mathoverflow.net/questions/267818
Credit: @bufoproover

Consider the zero-field, nearest-neighbor Ising model on the periodic torus
T = (ℤ/Lℤ)^d, with positive integers d and L, ferromagnetic coupling J > 0,
and inverse temperature β > 0. Two distinct sites are neighbors if they
agree in all but one coordinate, in which they differ by ±1 modulo L.
Each ordered neighbor pair is counted once, including when the two signs
give the same residue. Write C(x,y) for the Gibbs expectation of σ_x σ_y.
Spins take values −1 and +1, and the Gibbs weight before normalization is
exp(β J times the sum of σ_x σ_y over unordered neighbor edges).

The momenta are the points of (2π/L)ℤ^d in (−π,π]^d. They are indexed by
the residue classes of Lp/(2π), with the zero class omitted wherever the
source specifies nonzero momenta. Write χ_p(x) = exp(i p · x) and let
E(p) = J times the sum of 1 − χ_p(z) over the torus neighbors z of 0.
Let G_L(x,y) be the sum of χ_p(x − y)/E(p) over nonzero momenta, divided
by L^d.

The requested equivalence is between the Fourier bound
∑_x χ_p(x) C(0,x) ≤ 1/(2β E(p)) for every nonzero p, and the bound, for
every complex function v on T, of the sum of v_x conjugate(v_y) C(x,y)
over ordered neighbor pairs by 1/(2β) times the sum of
v_x conjugate(v_y) G_L(x,y) over the same ordered neighbor pairs, plus
|∑_x v_x|² (∑_x C(0,x))/L^d. The sums in this last term are over all
sites. The Fourier and Hermitian expressions are compared by their real
parts. A proof of the stated equivalence would establish both directions
for each choice of the model parameters.
-/

namespace OMA.S_mo_267818

open scoped BigOperators

abbrev Torus (d L : ℕ) := Fin d → ZMod L

abbrev Configuration (d L : ℕ) := Torus d L → Bool

def Adjacent {d L : ℕ} (x y : Torus d L) : Prop :=
  x ≠ y ∧ ∃ i : Fin d,
    (x i - y i = 1 ∨ x i - y i = -1) ∧
      ∀ j : Fin d, j ≠ i → x j = y j

noncomputable def neighborPairs (d L : ℕ) [NeZero L] :
    Finset (Torus d L × Torus d L) := by
  classical
  exact Finset.univ.filter (fun xy => Adjacent xy.1 xy.2)

def spin (b : Bool) : ℝ :=
  if b then 1 else -1

noncomputable def gibbsWeight {d L : ℕ} [NeZero L] (J β : ℝ)
    (σ : Configuration d L) : ℝ :=
  Real.exp ((β * J / 2) *
    (∑ xy ∈ neighborPairs d L, spin (σ xy.1) * spin (σ xy.2)))

noncomputable def correlation {d L : ℕ} [NeZero L] (J β : ℝ)
    (x y : Torus d L) : ℝ :=
  (∑ σ : Configuration d L, gibbsWeight J β σ * spin (σ x) * spin (σ y)) /
    (∑ σ : Configuration d L, gibbsWeight J β σ)

noncomputable def phase {d L : ℕ} [NeZero L] (p x : Torus d L) : ℂ :=
  ZMod.stdAddChar (∑ i : Fin d, p i * x i)

noncomputable def dispersion {d L : ℕ} [NeZero L] (J : ℝ)
    (p : Torus d L) : ℂ := by
  classical
  exact (J : ℂ) *
    (∑ z ∈ (Finset.univ : Finset (Torus d L)).filter (Adjacent 0), (1 - phase p z))

noncomputable def green {d L : ℕ} [NeZero L] (J : ℝ)
    (x y : Torus d L) : ℂ := by
  classical
  exact ∑ p ∈ (Finset.univ : Finset (Torus d L)).erase 0,
    (1 / (L : ℂ) ^ d) * (phase p (x - y) / dispersion J p)

theorem main :
    ∀ (d L : ℕ) [NeZero L] (_hd : 0 < d) (J β : ℝ) (_hJ : 0 < J) (_hβ : 0 < β),
      (∀ p : Torus d L, p ≠ 0 →
        (∑ x : Torus d L, phase p x * (correlation J β 0 x : ℂ)).re ≤
          (1 / (2 * (β : ℂ) * dispersion J p)).re) ↔
      (∀ v : Torus d L → ℂ,
        (∑ xy ∈ neighborPairs d L,
          v xy.1 * star (v xy.2) * (correlation J β xy.1 xy.2 : ℂ)).re ≤
          (1 / (2 * β)) *
            (∑ xy ∈ neighborPairs d L, v xy.1 * star (v xy.2) * green J xy.1 xy.2).re +
          (1 / (L : ℝ) ^ d) * Complex.normSq (∑ x : Torus d L, v x) *
            (∑ x : Torus d L, correlation J β 0 x)) := by
  sorry

end OMA.S_mo_267818
