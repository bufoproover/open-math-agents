import Mathlib

/-!
# Endomorphism rings of commutative algebraic groups are Noetherian?

Source: https://mathoverflow.net/questions/298614
Credit: @bufoproover

Let K be an algebraically closed field of arbitrary characteristic, and let G
be a smooth connected commutative algebraic group over K. Is the endomorphism
ring of G always left or right Noetherian?

An algebraic group here is a group scheme of finite type over Spec K.
Connectedness refers to the underlying topological space of the scheme.
Endomorphisms are homomorphisms of group schemes over Spec K. Their addition
is pointwise by the group law, and their multiplication is composition, with
the right factor applied first. The ring is represented below using Yoneda:
natural endomorphisms of the abelian-group-valued functor H ↦ Hom(H, G)
on group schemes correspond to the group-scheme endomorphisms of G.

The affirmative statement is that for each such K and G, the ring is
Noetherian on at least one side. Left Noetherianity means that every left
ideal is finitely generated as a left ideal; right Noetherianity is the
same condition on the opposite ring.

The source notes that the endomorphism ring of an abelian variety is free
of finite rank over the integers, and that the decomposition of a connected
commutative complex linear algebraic group into additive and multiplicative
factors also gives Noetherianity in that case. It asks whether Chevalley's
structure theorem can help in the general case.
-/

namespace OMA.S_mo_298614

open AlgebraicGeometry CategoryTheory

abbrev CommGroupScheme (K : Type*) [Field K] :=
  CategoryTheory.CommGrp (Over (Spec (CommRingCat.of K)))

abbrev EndRing {K : Type*} [Field K] (G : CommGroupScheme K) :=
  CategoryTheory.End
    (yonedaCommGrpGrpObj G ⋙ commGroupAddCommGroupEquivalence.functor)

theorem main :
    ∀ (K : Type*) [Field K] [IsAlgClosed K] (G : CommGroupScheme K),
      let X := G.toGrp.X
      Smooth X.hom →
      LocallyOfFiniteType X.hom →
      QuasiCompact X.hom →
      ConnectedSpace ↥(X.left) →
      IsNoetherianRing (EndRing G) ∨ IsNoetherianRing (MulOpposite (EndRing G)) := by
  sorry

end OMA.S_mo_298614
