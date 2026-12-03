import Mathlib

/-!
# Is $A$ is small on bounded functions, is there a large subdomain on which $A$ is small?

Source: https://mathoverflow.net/questions/368289
Credit: @bufoproover

Let `S` have `N > 0` elements, indexed by `Fin N` from `0` through `N - 1`.
Give each point mass `1/N`, so that the inner product is the average of the
coordinatewise products and the L² norm is the square root of the average of
the squares. Let `A` be a symmetric real linear operator with L² operator norm
at most `1`. The matrix L² operator norm is unchanged by the normalization.

For real `K > 0` and `α ≥ 0`, suppose that `|⟨f, A f⟩| ≤ α` for every
real-valued `f` on `S` with L² norm `1` and `|f i| ≤ K` at every coordinate.
Must there be a subset `Y` of measure `O(1/K)` such that, for `X = S \ Y`
and every `f` of L² norm `1` on `S`, one has `|⟨f|ₓ, A(f|ₓ)⟩| ≤ 10α`?

Here `Y` is a finset and the measure bound means `Y.card / N ≤ C / K`
for a single positive constant `C` independent of all inputs. The restriction
`f|ₓ` is extended by zero on `Y`, without renormalizing it or the inner product.
-/

namespace OMA.S_mo_368289

open scoped Matrix.Norms.L2Operator

noncomputable def normalizedInner {N : ℕ} (f g : Fin N → ℝ) : ℝ :=
  dotProduct f g / (N : ℝ)

noncomputable def normalizedL2 {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  Real.sqrt (normalizedInner f f)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 0 < N →
        ∀ (K α : ℝ), 0 < K → 0 ≤ α →
          ∀ (A : Matrix (Fin N) (Fin N) ℝ), A.IsSymm → ‖A‖ ≤ 1 →
            (∀ f : Fin N → ℝ, normalizedL2 f = 1 →
              (∀ i : Fin N, |f i| ≤ K) →
                |normalizedInner f (A.mulVec f)| ≤ α) →
            ∃ Y : Finset (Fin N), (Y.card : ℝ) / (N : ℝ) ≤ C / K ∧
              ∀ f : Fin N → ℝ, normalizedL2 f = 1 →
                let g := Set.indicator ((↑Y : Set (Fin N))ᶜ) f
                |normalizedInner g (A.mulVec g)| ≤ 10 * α := by
  sorry

end OMA.S_mo_368289
