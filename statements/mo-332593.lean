import Mathlib

/-!
# First adjoint cohomology space of simple Lie algebras

Source: https://mathoverflow.net/questions/332593
Credit: @bufoproover

Let `L` and `g` be Lie algebras over the same field `k`, with no restriction
on dimension or characteristic. Suppose `g` is simple (nonabelian with no
nonzero proper ideals) and `L` is a central extension of `g`: there is a
surjective `k`-linear Lie homomorphism `p : L → g` whose kernel lies in the
center of `L`. Assume `L` is perfect, meaning that its derived ideal
`[L, L]`, the linear span of all brackets, is the whole of `L`. This is
term `1` of the derived series, whose term `0` is the whole algebra.

The source observes that if `H¹(g, g) = 0`, then `H¹(L, L) = 0`, and asks
whether the converse holds. For either algebra, vanishing means that every
`k`-linear self-derivation is inner, that is, given by bracketing with a
fixed element of that algebra. The converse holds for the universal central
extension, but the question concerns arbitrary perfect central extensions.

The theorem states the expected negative answer: there is such an extension
for which every derivation of `L` is inner but some derivation of `g` is not.
-/

namespace OMA.S_mo_332593

theorem main :
    ¬ (∀ (k : Type*) [Field k] (L : Type*) (g : Type*)
        [LieRing L] [LieAlgebra k L] [LieRing g] [LieAlgebra k g]
        [LieAlgebra.IsSimple k g] (p : LieHom k L g),
        Function.Surjective p →
        p.ker ≤ LieAlgebra.center k L →
        LieAlgebra.derivedSeries k L 1 = ⊤ →
        Function.Surjective (LieDerivation.inner (R := k) (L := L) (M := L)) →
        Function.Surjective (LieDerivation.inner (R := k) (L := g) (M := g))) := by
  sorry

end OMA.S_mo_332593
