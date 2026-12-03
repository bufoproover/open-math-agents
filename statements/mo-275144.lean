import Mathlib

/-!
# Representations of the algebra of shift-invariant operators on ℓ∞(ℤ)

Source: https://mathoverflow.net/questions/275144
Credit: @bufoproover

Let ℓ∞(ℤ) be the space of bounded complex sequences indexed by all integers,
with the supremum norm. An operator on this space is a bounded complex-linear
endomorphism; weak-star continuity is not required. Let S be the bilateral
shift given by (S ξ)(n) = ξ(n − 1) for every n ∈ ℤ, and let B be the algebra
of all operators that commute with S, with composition as multiplication
and the operator norm inherited from the ambient operator algebra. The source
notes that B can be identified with the bidual of ℓ¹(ℤ) with its first Arens
product and that it contains a copy of the semigroup βℤ.

A representation π : B → ℬ(X) is a complex-linear multiplicative map into
the bounded linear endomorphisms of X, continuous for the operator norms.
Preservation of the identity is not imposed separately. A complex linear
subspace M of X is invariant if π(b)x belongs to M for every b ∈ B and x ∈ M.

Question 1: Does there exist an infinite-dimensional complex Banach space X
and such a representation for which the only nonzero invariant linear
subspace of X is X itself, with no closedness requirement?

Question 2: Does there exist an infinite-dimensional complex Banach space X
and such a representation for which the only nonzero closed invariant linear
subspace of X is X itself? Closedness refers to the norm topology on X.

The two existence questions are stated separately in the affirmative.
-/

namespace OMA.S_mo_275144

noncomputable abbrev SequenceSpace := lp (fun _ : ℤ => ℂ) ⊤

noncomputable def shift : SequenceSpace →L[ℂ] SequenceSpace := by
  let L : SequenceSpace →ₗ[ℂ] SequenceSpace :=
    { toFun := fun ξ => ⟨fun n => ξ (n - 1), by
        refine memℓp_infty ⟨‖ξ‖, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero ξ (n - 1)⟩
      map_add' := by
        intro ξ η
        exact lp.ext (funext fun n => rfl)
      map_smul' := by
        intro c ξ
        exact lp.ext (funext fun n => rfl) }
  refine L.mkContinuous 1 ?_
  intro ξ
  rw [one_mul]
  apply lp.norm_le_of_forall_le (norm_nonneg ξ)
  intro n
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero ξ (n - 1)

noncomputable def B : Subalgebra ℂ (SequenceSpace →L[ℂ] SequenceSpace) :=
  Subalgebra.centralizer ℂ ({shift} : Set (SequenceSpace →L[ℂ] SequenceSpace))

def HasIrreducibleRepresentations.{u} (A : Type) [Ring A] [Algebra ℂ A]
    [TopologicalSpace A] : Prop :=
  let hasRepresentation (closedOnly : Bool) : Prop :=
    ∃ (X : Type u) (g : NormedAddCommGroup X),
      letI := g
      ∃ s : NormedSpace ℂ X,
        letI := s
        ∃ (_ : CompleteSpace X) (π : A →ₙₐ[ℂ] (X →L[ℂ] X)),
          ¬ FiniteDimensional ℂ X ∧
          Continuous (fun b : A => π b) ∧
          ∀ M : Submodule ℂ X,
            (closedOnly = true → IsClosed (M : Set X)) →
            M ≠ ⊥ →
            (∀ (b : A) (x : X), x ∈ M → π b x ∈ M) →
            M = ⊤
  hasRepresentation false ∧ hasRepresentation true

theorem main : HasIrreducibleRepresentations ↥B := by
  sorry

end OMA.S_mo_275144
