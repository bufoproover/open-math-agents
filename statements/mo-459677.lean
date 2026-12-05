import Mathlib

/-!
# Can the Weyl algebra be free over its invariant subalgebra?

Source: https://mathoverflow.net/questions/459677
Credit: @bufoproover

Let `k` be an algebraically closed field of characteristic zero and let `G`
be a finite group of `k`-algebra automorphisms of the Weyl algebra `A_n`.
Can `A_n` be a finitely generated free left module over its invariant
subalgebra `A_n^G`? The source is particularly interested in the canonical
action of `S_n`, which simultaneously permutes the variables and their
corresponding derivations, but asks the question for arbitrary `G`.

We take `n` to be a natural number. The Weyl algebra has generators `x_i`
and `d_i` indexed by `Fin n`. For all `i, j`, the `x_i` commute with the
`x_j`, the `d_i` commute with the `d_j`, and
`d_i * x_j = x_j * d_i + δ_ij`, where `δ_ij` is `1` when `i = j` and `0`
otherwise. For `n = 0` there are no generators or relations.

We state the affirmative answer for an arbitrary finite subgroup `G` of
the automorphism group, including the trivial subgroup. The invariant
subalgebra consists of the elements fixed by every member of `G`. It acts
on `A_n` by left multiplication. Finite freeness means that this left
module has a finite basis.
-/

namespace OMA.S_mo_459677

abbrev WeylAlgebra (k : Type*) [CommRing k] (n : ℕ) :=
  let x : Fin n → FreeAlgebra k (Fin n ⊕ Fin n) :=
    fun i => FreeAlgebra.ι k (Sum.inl i)
  let d : Fin n → FreeAlgebra k (Fin n ⊕ Fin n) :=
    fun i => FreeAlgebra.ι k (Sum.inr i)
  RingQuot (R := FreeAlgebra k (Fin n ⊕ Fin n)) (fun a b =>
    ∃ i j : Fin n,
      (a = x i * x j ∧ b = x j * x i) ∨
      (a = d i * d j ∧ b = d j * d i) ∨
      (a = d i * x j ∧ b = x j * d i + (if i = j then 1 else 0)))

def invariantSubalgebra {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    (G : Subgroup (A ≃ₐ[k] A)) : Subalgebra k A :=
  letI : MulSemiringAction (A ≃ₐ[k] A) A := AlgEquiv.applyMulSemiringAction
  let act : MulSemiringAction ↥G A := MulSemiringAction.compHom A G.subtype
  @FixedPoints.subalgebra k A _ _ _ ↥G _ act (by
    constructor
    intro g c a
    change g.val (c • a) = c • g.val a
    exact map_smul g.val.toLinearEquiv c a)

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
      (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Finite ↥G],
      let S := invariantSubalgebra (k := k) (A := WeylAlgebra k n) G
      letI : Module ↥S (WeylAlgebra k n) := S.val.toRingHom.toModule
      Module.Free ↥S (WeylAlgebra k n) ∧ Module.Finite ↥S (WeylAlgebra k n) := by
  sorry

end OMA.S_mo_459677
