import Mathlib

/-!
# Combinatorial identity of Derivatives of super-Gaussian function

Source: https://mathoverflow.net/questions/252651
Credit: @bufoproover

For positive integers `m` and `n`, let `E_θ(ξ) = exp(-θ ‖ξ‖^(2m))` on
Euclidean `ℝ^n`, for `0 < θ ≤ 1`. For nonnegative integers `i` and `j` and
any multi-index `α : Fin n → ℕ`, define `cᵅᵢⱼ` by integrating
`θ^i (1 - θ)^j D^α(E_θ ∗ E_(1-θ))(0)` from `0` to `1`.
Convolution uses Lebesgue measure and the convention
`(f ∗ g)(x) = ∫ f(y) g(x - y) dy`. The derivative `D^α` is the
composition of the coordinate derivatives raised to the orders `α r`.
The source's coordinates numbered `1` through `n` correspond to `Fin n`
in increasing order, with the rightmost derivative acting first.
The parameter integrand is set to zero at the endpoints, which does not
change the Lebesgue integral and avoids defining `E_0`.

The question asks for an explicit formula for every `cᵅᵢⱼ`. The source
suggests writing the differentiated convolution as the integral of a
polynomial against `exp(-‖ξ‖^(2m))` and asks how to determine which
multi-indices contribute and whether the integration in `θ` helps.

The formula below uses no unevaluated derivatives or integrals. Set
`Δ = (∑ r, (x_r + y_r)^2)^m - (∑ r, y_r^2)^m`. For each `k` from `0`
through `∑ r, α r`, sum over the monomials `x^α y^β` in the support of `Δ^k`.
Weight their coefficients by zero if any `β r` is odd. Otherwise, writing
`β = 2γ` and `s = ∑ r, γ r`, the weight is
`Γ((n + 2s)/(2m)) ∏ r, Γ(γ r + 1/2) / (m Γ(n/2 + s))`, with the
quotients taken over the reals. Multiply each inner sum by
`(-1)^k B(i+1,j+k+1)/k!`, where `B(a,b) = Γ(a) Γ(b) / Γ(a+b)`,
and multiply the resulting sum by `∏ r, (α r)!`.
-/

namespace OMA.S_mo_252651

open MeasureTheory
open scoped BigOperators Convolution

noncomputable def superGaussian {n : ℕ} (m : ℕ) (θ : Set.Ioc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(θ.val * ‖x‖ ^ (2 * m)))

noncomputable def multiDeriv {n : ℕ} (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (List.finRange n).foldr
    (fun r g x =>
      iteratedDeriv (α r) (fun t : ℝ => g (x + t • EuclideanSpace.single r (1 : ℝ))) 0)
    f

noncomputable def coefficient {n : ℕ} (m i j : ℕ) (α : Fin n → ℕ) : ℝ := by
  classical
  exact ∫ θ in (0 : ℝ)..1,
    if h : θ ∈ Set.Ioo (0 : ℝ) 1 then
      let a : Set.Ioc (0 : ℝ) 1 := ⟨θ, h.1, le_of_lt h.2⟩
      let b : Set.Ioc (0 : ℝ) 1 :=
        ⟨1 - θ, sub_pos.mpr h.2, sub_le_self (1 : ℝ) (le_of_lt h.1)⟩
      θ ^ i * (1 - θ) ^ j *
        multiDeriv α
          (superGaussian m a ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] superGaussian m b) 0
    else 0

noncomputable def deltaPoly (n m : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  let x : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun r => MvPolynomial.X (Sum.inl r)
  let y : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun r => MvPolynomial.X (Sum.inr r)
  (∑ r : Fin n, (x r + y r) ^ 2) ^ m - (∑ r : Fin n, (y r) ^ 2) ^ m

noncomputable def momentWeight {n : ℕ} (m : ℕ) (β : Fin n → ℕ) : ℝ := by
  classical
  exact
    if ∀ r : Fin n, Even (β r) then
      let γ : Fin n → ℕ := fun r => β r / 2
      let s : ℝ := ∑ r : Fin n, (γ r : ℝ)
      Real.Gamma (((n : ℝ) + 2 * s) / (2 * (m : ℝ))) *
        (∏ r : Fin n, Real.Gamma ((γ r : ℝ) + 1 / 2)) /
        ((m : ℝ) * Real.Gamma ((n : ℝ) / 2 + s))
    else 0

noncomputable def explicitCoefficient {n : ℕ} (m i j : ℕ) (α : Fin n → ℕ) : ℝ := by
  classical
  exact
    (∏ r : Fin n, (Nat.factorial (α r) : ℝ)) *
      (∑ k ∈ Finset.range ((∑ r : Fin n, α r) + 1),
        let p := (deltaPoly n m) ^ k
        ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) *
          ProbabilityTheory.beta ((i : ℝ) + 1) ((j : ℝ) + (k : ℝ) + 1) *
          (∑ d ∈ p.support,
            if ∀ r : Fin n, d (Sum.inl r) = α r then
              MvPolynomial.coeff d p * momentWeight m (fun r => d (Sum.inr r))
            else 0))

theorem main :
    ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (i j : ℕ) (α : Fin n → ℕ),
      coefficient m i j α = explicitCoefficient m i j α := by
  sorry

end OMA.S_mo_252651
