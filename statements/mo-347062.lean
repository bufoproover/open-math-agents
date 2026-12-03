import Mathlib

/-!
# When is the Jacobson radical reflexive?

Source: https://mathoverflow.net/questions/347062
Credit: @bufoproover

For an Artin algebra, global dimension at most one is equivalent to
projectivity of its Jacobson radical `J`. For Nakayama algebras, the source
notes that reflexivity of `J` is equivalent to finitistic dimension at most one.

Is there an easy counterexample to the implication that reflexivity of `J`
forces finitistic dimension at most one? The converse is not part of the
question. The affirmative statement asks for a counterexample, with no
separate formal condition on how easy it is.

An Artin algebra `A` is an algebra that is finitely generated as a module
over a commutative Artinian ring `R`. We use left `A`-modules, so `J` is
viewed as the Jacobson radical of the left regular module. The first dual of
`M` consists of `A`-linear maps from `M` to `A`, with the right action given
by multiplication on the values. The second dual consists of `Aᵐᵒᵖ`-linear
maps from that dual to `A`. Reflexivity means that the canonical evaluation
map, sending `m` to the map `h ↦ h m`, is a linear isomorphism.

A counterexample consists of such an `A` with reflexive `J` and a finitely
generated left `A`-module whose projective dimension is bounded by some
natural number but is not at most one. Thus the dimension in question is the
little finitistic dimension.
-/

namespace OMA.S_mo_347062

open CategoryTheory

def IsReflexiveOver (A : Type*) [Ring A] (M : Type*) [AddCommGroup M]
    [Module A M] : Prop := by
  letI : SMulCommClass A Aᵐᵒᵖ A :=
    ⟨fun a b x => (mul_assoc a x (MulOpposite.unop b)).symm⟩
  letI : SMulCommClass Aᵐᵒᵖ A A :=
    ⟨fun b a x => mul_assoc a x (MulOpposite.unop b)⟩
  let eval : M →ₗ[A] (Module.Dual A M →ₗ[Aᵐᵒᵖ] A) :=
    (LinearMap.id : Module.Dual A M →ₗ[Aᵐᵒᵖ] Module.Dual A M).flip
  exact Function.Bijective ⇑eval

theorem main :
    ∃ (R A M : Type*) (rR : CommRing R) (rA : Ring A) (gM : AddCommGroup M),
      letI : CommRing R := rR
      letI : Ring A := rA
      letI : AddCommGroup M := gM
      ∃ (alg : Algebra R A) (modM : Module A M),
        letI : Algebra R A := alg
        letI : Module A M := modM
        let X := ModuleCat.of A M
        IsArtinianRing R ∧ Module.Finite R A ∧
          IsReflexiveOver A ↥(Module.jacobson A A) ∧ Module.Finite A M ∧
          (∃ n : ℕ, HasProjectiveDimensionLE X n) ∧
          ¬ HasProjectiveDimensionLE X 1 := by
  sorry

end OMA.S_mo_347062
