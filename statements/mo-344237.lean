import Mathlib

/-!
# An ODE argument of Hitchin

Source: https://mathoverflow.net/questions/344237
Credit: @bufoproover

Let ε > 0, let A be a skew-Hermitian n × n complex matrix with distinct
eigenvalues, and let S be a real analytic map from the neighbourhood
(-ε, ε) of 0 into the skew-Hermitian n × n matrices. The question asks why
the equation dx/dt = (iA/t)x + iS(t)x on (0, ε) has a complex basis of
solutions x₁, …, xₙ and a basis v₁, …, vₙ of eigenvectors of A, with
corresponding eigenvalues λ₁, …, λₙ, such that t^(−λⱼ)xⱼ(t) tends to vⱼ
as t tends to 0 through (0, ε).

Rows, columns, and both bases are indexed by Fin n, starting at 0.
Distinct eigenvalues means that the characteristic polynomial has no
repeated roots. The values of S outside (-ε, ε) are immaterial. A solution
has the indicated real derivative at every point of (0, ε); each solution
is represented by its zero extension off that interval, with no derivative
condition at either endpoint. For positive t, the complex power t^z means
exp(z log t), with the real logarithm.

The source also notes that in Hitchin's application A is the image of
diag(i, −i) under an irreducible representation of su(2). The displayed
claim is stated for general A. This formalizes it as written, retaining
the eigenvalues of A rather than those of the residue iA.
-/

namespace OMA.S_mo_344237

open scoped Matrix.Norms.Elementwise

noncomputable def odeCoefficient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (S : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLin' ((Complex.I / (t : ℂ)) • A + Complex.I • S t)

noncomputable def odeSolutions {n : ℕ} (ε : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (S : ℝ → Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (ℝ → Fin n → ℂ) where
  carrier := {x | (∀ t ∉ Set.Ioo (0 : ℝ) ε, x t = 0) ∧
    IsIntegralCurveOn x (fun t v => odeCoefficient A S t v) (Set.Ioo 0 ε)}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro t ht
    change HasDerivWithinAt (0 : ℝ → Fin n → ℂ)
      (odeCoefficient A S t 0) (Set.Ioo 0 ε) t
    rw [map_zero]
    exact (hasDerivAt_const t (0 : Fin n → ℂ)).hasDerivWithinAt
  add_mem' := by
    intro x y hx hy
    rcases hx with ⟨hxOut, hxEq⟩
    rcases hy with ⟨hyOut, hyEq⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      change x t + y t = 0
      rw [hxOut t ht, hyOut t ht, add_zero]
    · intro t ht
      change HasDerivWithinAt (x + y)
        (odeCoefficient A S t (x t + y t)) (Set.Ioo 0 ε) t
      rw [map_add]
      exact (hxEq t ht).add (hyEq t ht)
  smul_mem' := by
    intro c x hx
    rcases hx with ⟨hxOut, hxEq⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      change c • x t = 0
      rw [hxOut t ht, smul_zero]
    · intro t ht
      change HasDerivWithinAt (c • x)
        (odeCoefficient A S t (c • x t)) (Set.Ioo 0 ε) t
      rw [map_smul]
      exact (hxEq t ht).const_smul c

theorem main :
    ∀ (n : ℕ) (ε : ℝ) (_hε : 0 < ε)
      (A : Matrix (Fin n) (Fin n) ℂ)
      (_hA : A ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ))
      (_hDistinct : A.charpoly.roots.Nodup)
      (S : ℝ → Matrix (Fin n) (Fin n) ℂ)
      (_hS : ∀ t ∈ Set.Ioo (-ε) ε, S t ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ))
      (_hAnalytic : AnalyticOnNhd ℝ S (Set.Ioo (-ε) ε)),
      ∃ (x : Module.Basis (Fin n) ℂ (odeSolutions ε A S))
        (v : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (lam : Fin n → ℂ),
        ∀ j : Fin n,
          Module.End.HasEigenvector (Matrix.toLin' A) (lam j) (v j) ∧
          Filter.Tendsto
            (fun t : ℝ => Complex.exp (-(lam j) * (Real.log t : ℂ)) • (x j).val t)
            (nhdsWithin (0 : ℝ) (Set.Ioo 0 ε)) (nhds (v j)) := by
  sorry

end OMA.S_mo_344237
