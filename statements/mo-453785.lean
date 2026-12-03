import Mathlib

/-!
# The group of the modular automorphisms of the Shimura curves

Source: https://mathoverflow.net/questions/453785
Credit: @bufoproover

Let B be an indefinite quaternion division algebra over ℚ, and let G be the
group of units of B after base change. For every compact open subgroup K of
G(𝔸_f), form the Shimura curve with complex points
G(ℚ) \ (X × G(𝔸_f)) / K. For β in the normalizer N(K) of K in G(𝔸_f),
right multiplication sends [x, g] to [x, gβ]. The modular automorphisms
are the image of this map ρ. Show that its kernel is Z(ℚ)K = ℚˣK, where
Z(ℚ) is the center of G(ℚ) and rational units are embedded diagonally.

Indefiniteness is expressed by a real splitting into two-by-two matrices,
indexed by 0 and 1. For the action of the full rational unit group, X is
the union of the upper and lower half-planes, with the fractional linear
action from that splitting. The left action on the finite adelic coordinate
is by the diagonal embedding, and the right action is multiplication by K.
Compactness and openness use the usual unit-group topology, with the
topology on the finite adelic algebra given by the product topology in any
rational basis of B. The kernel is tested by equality on every complex
point of the double quotient.
-/

namespace OMA.S_mo_453785

open scoped TensorProduct

abbrev FiniteAdeles := IsDedekindDomain.FiniteAdeleRing ℤ ℚ

abbrev FiniteAdelicAlgebra (B : Type*) [Ring B] [Algebra ℚ B] :=
  FiniteAdeles ⊗[ℚ] B

abbrev AdelicUnits (B : Type*) [Ring B] [Algebra ℚ B] :=
  (FiniteAdelicAlgebra B)ˣ

noncomputable def adelicUnitTopology {B : Type*} [Ring B] [Algebra ℚ B]
    (b : Module.Basis (Fin 4) ℚ B) : TopologicalSpace (AdelicUnits B) :=
  letI : TopologicalSpace (FiniteAdelicAlgebra B) :=
    TopologicalSpace.induced
      (fun (x : FiniteAdelicAlgebra B) (i : Fin 4) =>
        (Algebra.TensorProduct.basis FiniteAdeles b).repr x i)
      inferInstance
  inferInstance

noncomputable def diagonalUnits {B : Type*} [Ring B] [Algebra ℚ B] :
    Bˣ →* AdelicUnits B :=
  Units.map
    (Algebra.TensorProduct.includeRight :
      B →ₐ[ℚ] FiniteAdelicAlgebra B).toRingHom.toMonoidHom

abbrev HalfPlanes := {z : ℂ // z.im ≠ 0}

noncomputable def fractionalLinear (m : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℂ :=
  (Complex.ofReal (m 0 0) * z + Complex.ofReal (m 0 1)) /
    (Complex.ofReal (m 1 0) * z + Complex.ofReal (m 1 1))

def doubleCosetRel {B : Type*} [Ring B] [Algebra ℚ B]
    (split : (ℝ ⊗[ℚ] B) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (K : Subgroup (AdelicUnits B)) (p q : HalfPlanes × AdelicUnits B) : Prop :=
  ∃ (γ : Bˣ) (k : K),
    fractionalLinear (split (Algebra.TensorProduct.includeRight (γ : B))) p.1.val =
      q.1.val ∧
    diagonalUnits γ * p.2 * (k : AdelicUnits B) = q.2

theorem main :
    ∀ (B : Type*) [DivisionRing B] [Algebra ℚ B] [Algebra.IsCentral ℚ B]
      (b : Module.Basis (Fin 4) ℚ B)
      (split : (ℝ ⊗[ℚ] B) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ),
      letI : TopologicalSpace (AdelicUnits B) := adelicUnitTopology b
      ∀ (K : Subgroup (AdelicUnits B)),
        IsOpen (K : Set (AdelicUnits B)) →
        IsCompact (K : Set (AdelicUnits B)) →
        {β : AdelicUnits B | β ∈ Subgroup.normalizer K ∧
          ∀ p : HalfPlanes × AdelicUnits B,
            Quot.mk (doubleCosetRel split K) (p.1, p.2 * β) =
              Quot.mk (doubleCosetRel split K) p} =
        {β : AdelicUnits B | ∃ (a : ℚˣ) (k : K),
          diagonalUnits (Units.map (algebraMap ℚ B).toMonoidHom a) *
            (k : AdelicUnits B) = β} := by
  sorry

end OMA.S_mo_453785
