import Mathlib

/-!
# Perturb a given smooth function to a Morse function relative to fixed level sets, which are already fine

Source: https://mathoverflow.net/questions/207209
Credit: @bufoproover

Let M be a finite-dimensional smooth manifold without boundary, not necessarily
compact, smoothly embedded in ℝⁿ, and let f : M → ℝ be smooth. The motivating
observation is that adding a linear function from the ambient space to f gives
a Morse function for almost every choice of that linear function.

Given a finite set of regular values c₁, …, cₙ of f, can f be perturbed slightly
to a Morse function g with f⁻¹({cᵢ}) = g⁻¹({cᵢ}) for every i? The statement
uses the same n for the ambient dimension and the length of the displayed list,
with `Fin n` indexing the distinct values from zero. Regularity means that the
manifold derivative is surjective at every point of the fiber, including
vacuously for an empty fiber. A Morse function is smooth and has a
nondegenerate Hessian in a chart at each critical point.

Here slightly means arbitrarily close in the strong Whitney smooth topology:
given any finite derivative order r, any locally finite family of compact
subsets of M each contained in a chosen chart domain, and a positive tolerance
for each compact set, the chart derivatives of g − f of orders zero through r
must have norm strictly below the corresponding tolerance on each compact set.
The fibers must be equal as subsets of M, not merely diffeomorphic.
-/

namespace OMA.S_mo_207209

open Manifold
open scoped ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E d) M]

def IsMorse (g : M → ℝ) : Prop :=
  ContMDiff (modelWithCornersSelf ℝ (E d)) (modelWithCornersSelf ℝ ℝ) ∞ g ∧
    ∀ x : M,
      mfderiv (modelWithCornersSelf ℝ (E d)) (modelWithCornersSelf ℝ ℝ) g x = 0 →
        let e := chartAt (E d) x
        Function.Injective
          (fderiv ℝ (fderiv ℝ (fun y : E d => g (e.symm y))) (e x))

theorem main :
    ∀ {n : ℕ} [IsManifold (modelWithCornersSelf ℝ (E d)) ∞ M]
      (emb : M → E n),
      IsSmoothEmbedding (modelWithCornersSelf ℝ (E d))
        (modelWithCornersSelf ℝ (E n)) ∞ emb →
      ∀ (f : M → ℝ),
        ContMDiff (modelWithCornersSelf ℝ (E d)) (modelWithCornersSelf ℝ ℝ) ∞ f →
      ∀ (c : Fin n → ℝ), Function.Injective c →
        (∀ (i : Fin n) (x : M), f x = c i →
          Function.Surjective
            (mfderiv (modelWithCornersSelf ℝ (E d)) (modelWithCornersSelf ℝ ℝ) f x)) →
      ∀ {J : Type*} (r : ℕ) (p : J → M) (K : J → Set M) (ε : J → ℝ),
        LocallyFinite K →
        (∀ i, IsCompact (K i)) →
        (∀ i, K i ⊆ (chartAt (E d) (p i)).source) →
        (∀ i, 0 < ε i) →
        ∃ g : M → ℝ, IsMorse (d := d) g ∧
          (∀ i : Fin n, Set.preimage f ({c i} : Set ℝ) =
            Set.preimage g ({c i} : Set ℝ)) ∧
          (∀ (i : J) (x : M), x ∈ K i → ∀ j : ℕ, j ≤ r →
            let e := chartAt (E d) (p i)
            ‖iteratedFDeriv ℝ j (fun y : E d => g (e.symm y) - f (e.symm y))
              (e x)‖ < ε i) := by
  sorry

end OMA.S_mo_207209
