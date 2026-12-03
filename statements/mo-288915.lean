import Mathlib

/-!
# Characterisation of reflexive modules for general rings

Source: https://mathoverflow.net/questions/288915
Credit: @bufoproover

Let `A` be an arbitrary associative ring with identity, not necessarily
commutative, and let `M` be a unital left `A`-module. The dual
`M* = Hom_A(M, A)` is a right `A`-module: right multiplication by `a`
sends `f` to the map `x ↦ f x * a`. We view this as a left action of
`Aᵐᵒᵖ`. The bidual `M**` consists of `Aᵐᵒᵖ`-linear maps from `M*` to `A`,
where `Aᵐᵒᵖ` acts on `A` by right multiplication. The left `A`-action on
`M**` is left multiplication on values.

The canonical evaluation map `e_M : M → M**` sends `x` to `f ↦ f x`.
The module `M` is reflexive when this map is an isomorphism, equivalently
when it is bijective.

For finitely generated or finitely presented `M`, is `M` reflexive if
and only if there exists an `A`-linear isomorphism from `M` to `M**`,
not necessarily the evaluation map? The source asks for proofs or
counterexamples in these finiteness ranges, pointing to a counterexample
for infinitely generated modules and to positive answers in special
cases. The statement below takes the affirmative answer.
-/

namespace OMA.S_mo_288915

variable (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module A M]

abbrev Bidual := Module.Dual A M →ₗ[Aᵐᵒᵖ] A

def evaluation : M →ₗ[A] Bidual A M where
  toFun x :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro f
    change f (x + y) = f x + f y
    exact f.map_add x y
  map_smul' a x := by
    apply LinearMap.ext
    intro f
    change f (a • x) = a • f x
    exact f.map_smul a x

theorem main :
    ∀ (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module A M],
      (Module.Finite A M ∨ Module.FinitePresentation A M) →
        (Function.Bijective (evaluation A M) ↔ Nonempty (M ≃ₗ[A] Bidual A M)) := by
  sorry

end OMA.S_mo_288915
