import Mathlib

/-!
# System of 2 linear q-difference equations with singular matrix

Source: https://mathoverflow.net/questions/154146
Credit: @bufoproover

Given a real parameter `q < 1` and four real functions `aᵢⱼ` on `ℝ`,
determine all pairs of functions `f, g : ℝ → ℝ` satisfying, for every real `x`,
including zero,
`a₁₁(x) f(x) + a₁₂(x) g(x) = f(qx)` and
`a₂₁(x) f(x) + a₂₂(x) g(x) = g(qx)`.

The coefficients are real analytic on all of `ℝ` and take values in the closed
interval `[0, 1]`. For the matrix `A(x)` with entries `aᵢⱼ(x)`, assume
`det A(x) ≠ 0` for every `x ≠ 0` and `det (I - A(0)) ≠ 0`. The source reports
a nonzero solution for its instance; this is taken as a hypothesis, not as a
restriction on which solutions to classify. Nonzero means that `f` and `g`
are not both identically zero. No regularity is imposed on `f` or `g`.

Lean uses indices `0, 1` in place of `1, 2` for the rows and columns of `A`,
and stores `f, g` in that order as the coordinates of a vector-valued function
`u`. The classification for `q = 0` gives only the zero solution, so that case
cannot realize the reported nonzero solution. For `q ≠ 0`, take one nonzero
representative `r` of each orbit `{qⁿr | n ∈ ℤ}`. Restriction to the representatives
identifies solutions with assignments of a vector to each representative.
These assignments are arbitrary unless `q = -1`, when the vector at `r`
must be fixed by `A(-r) A(r)`. The inverse to restriction sets `u(0) = 0`
and transports each assigned vector along its orbit. Forward transport
starts at the identity and left-multiplies by `A(qᵏr)` for `k = 0, …, n - 1`
in increasing order. Backward transport inverts the forward product from
the destination back to the representative.
-/

namespace OMA.S_mo_154146

open scoped Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def Solves (q : ℝ) (A : ℝ → Mat) (u : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ x : ℝ, Matrix.mulVec (A x) (u x) = u (q * x)

noncomputable def orbitTransport (q : ℝ) (A : ℝ → Mat) (r : ℝ) (n : ℤ) : Mat :=
  if 0 ≤ n then
    (List.range n.toNat).foldl (fun (P : Mat) k => A (q ^ k * r) * P) 1
  else
    ((List.range (Int.toNat (-n))).foldl
      (fun (P : Mat) k => A (q ^ k * (q ^ n * r)) * P) 1)⁻¹

def Claim : Prop :=
    ∀ (q : ℝ) (hq : q < 1) (A : ℝ → Mat)
      (hAnalytic : ∀ i j, AnalyticOnNhd ℝ (fun x : ℝ => A x i j) Set.univ)
      (hBound : ∀ x i j, A x i j ∈ Set.Icc (0 : ℝ) 1)
      (hDet : ∀ x : ℝ, x ≠ 0 → (A x).det ≠ 0)
      (hDetZero : (1 - A 0).det ≠ 0)
      (hNonzero : ∃ u : ℝ → Fin 2 → ℝ, Solves q A u ∧ u ≠ 0),
      (q = 0 → ∀ u : ℝ → Fin 2 → ℝ, Solves q A u ↔ u = 0) ∧
      (q ≠ 0 →
        ∃ R : Set ℝ,
          (∀ r ∈ R, r ≠ 0) ∧
          (∀ x : ℝ, x ≠ 0 → ∃! r : R, ∃ n : ℤ, x = q ^ n * (r : ℝ)) ∧
          ∃ e : {u : ℝ → Fin 2 → ℝ // Solves q A u} ≃
              {v : R → Fin 2 → ℝ // q = -1 → ∀ r : R,
                Matrix.mulVec (A (-(r : ℝ)) * A (r : ℝ)) (v r) = v r},
            (∀ u (r : R), (e u).val r = u.val (r : ℝ)) ∧
            (∀ v, (e.symm v).val 0 = 0 ∧
              ∀ (r : R) (n : ℤ),
                (e.symm v).val (q ^ n * (r : ℝ)) =
                  Matrix.mulVec (orbitTransport q A (r : ℝ) n) (v.val r)))


theorem main : Claim := by
  sorry

end OMA.S_mo_154146
