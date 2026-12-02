import Mathlib

/-!
# Must a space that is locally injective image of $\mathbb{R}^n$ be a manifold?

Source: https://mathoverflow.net/questions/420509
Credit: @bufoproover

Let `n` and `m` be natural numbers, including zero, and give
`X ⊆ ℝ^m` the subspace topology. Here `ℝ^d` is `EuclideanSpace ℝ (Fin d)`.
Suppose that for every `x ∈ X` and every ambient open set `U` containing `x`,
there is an ambient open set `V` with `x ∈ V ⊆ U` such that `V ∩ X` is the
image of an injective continuous map `f : ℝ^n → ℝ^m`. The inclusion
`V ⊆ U` need not be strict, and the image is taken over all of `ℝ^n`.

An embedded topological `n`-manifold without boundary has this property.
Must the converse hold? In particular, does it hold for `n = 1`?
The smooth variants ask whether `X` is a topological `n`-manifold if the
maps can be chosen smooth, and whether `X` is a smooth `n`-manifold if
they can be chosen to be immersions. Smooth means `C^∞`, and a smooth
immersion between these Euclidean spaces has injective derivative
everywhere. The smooth conclusion asks for a smooth atlas on the given
subspace topology, not for the inclusion into `ℝ^m` to be a smooth embedding.

All conclusions are for manifolds without boundary. Hausdorffness and
second countability are inherited from the ambient space. No nonemptiness
assumption is imposed on `X`. The statement gives the affirmative answer
to each question, with `n = 1` included in the general quantification.
-/

namespace OMA.S_mo_420509

open scoped ContDiff

abbrev Rn (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasLocalParametrizations (n m : ℕ) (X : Set (Rn m))
    (P : (Rn n → Rn m) → Prop) : Prop :=
  ∀ x ∈ X, ∀ U : Set (Rn m), IsOpen U → x ∈ U →
    ∃ V : Set (Rn m), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ f : Rn n → Rn m, Function.Injective f ∧ P f ∧ Set.range f = V ∩ X

theorem main :
    ∀ (n m : ℕ) (X : Set (Rn m)),
      (HasLocalParametrizations n m X Continuous →
        Nonempty (ChartedSpace (Rn n) X)) ∧
      (HasLocalParametrizations n m X (ContDiff ℝ ∞) →
        Nonempty (ChartedSpace (Rn n) X)) ∧
      (HasLocalParametrizations n m X
        (fun f => Manifold.IsImmersion
          (modelWithCornersSelf ℝ (Rn n)) (modelWithCornersSelf ℝ (Rn m)) ∞ f) →
        ∃ c : ChartedSpace (Rn n) X,
          letI := c
          IsManifold (modelWithCornersSelf ℝ (Rn n)) ∞ X) := by
  sorry

end OMA.S_mo_420509
