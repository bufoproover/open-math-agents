import Mathlib

/-!
# Symmetric monoidal structure on cosimplicial spaces

Source: https://mathoverflow.net/questions/42912
Credit: @bufoproover

Does the category `Spc^Δ` admit a monoidal structure making the left adjoint
`Δ^• ⊗ -` to totalization `Tot` strong symmetric monoidal? If so, does the
same assertion hold with `Spc` replaced by an arbitrary symmetric monoidal
category?

Here `Spc` is the category of topological spaces and continuous maps, with
Cartesian product. The indexing category `Δ` has objects `[n] = {0, …, n}`
for all `n ≥ 0` and all nondecreasing maps as morphisms. Cosimplicial spaces
are covariant functors on `Δ`. The standard cosimplicial simplex `Δ^•` uses
the topological simplex in each degree and pushes barycentric coordinates
forward by summing over fibers. The specified left adjoint sends `X` to
the diagram with degree `n` equal to `Δ^n × X`. Its right adjoint is
totalization, the space of natural transformations from `Δ^•` with the
subspace topology of the product of the compact-open mapping spaces.

A positive answer requires a symmetric monoidal structure on the target
and coherent, invertible unit and tensor comparisons for the specified
left adjoint that preserve the braiding. The statement gives the negative
answer. The proposed generalization is conditional on a positive answer
and would in particular have to hold for `Spc` itself.
-/

namespace OMA.S_mo_42912

open CategoryTheory

noncomputable def simplexTensor.{u} : TopCat.{u} ⥤ CosimplicialObject TopCat.{u} :=
  (MonoidalCategory.curriedTensor TopCat.{u}).flip ⋙
    (Functor.whiskeringLeft SimplexCategory TopCat.{u} TopCat.{u}).obj SimplexCategory.toTop

def admitsStrongSymmetricStructure.{u} : Prop :=
  ∃ M : MonoidalCategory (CosimplicialObject TopCat.{u}),
    letI := M
    ∃ S : SymmetricCategory (CosimplicialObject TopCat.{u}),
      letI := S
      Nonempty (Functor.Braided simplexTensor.{u})

theorem main : ¬ admitsStrongSymmetricStructure := by
  sorry

end OMA.S_mo_42912
