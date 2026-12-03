import Mathlib

/-!
# When $D$ and $D[x]$ have isomorphic $t$-class groups

Source: https://mathoverflow.net/questions/300245
Credit: @bufoproover

For a commutative integral domain D, extension of ideals sends I to I D[x],
where D[x] is the polynomial ring in one indeterminate. The induced map on
t-class groups is injective, and Gabelli showed that it is an isomorphism
exactly when D is integrally closed. In particular, a trivial t-class group
for D[x] forces D to be integrally closed.

Does there exist a domain D that is not integrally closed for which the
t-class groups of D and D[x] are abstractly isomorphic, but the natural
extension map is not an isomorphism? No finiteness condition is imposed on D.

For a domain R, all fractional ideals are taken in its fraction field.
Writing (R : J) for the ideal quotient, the t-closure of I is the union of
(R : (R : J)) over the nonzero finitely generated fractional ideals J
contained in I. The t-class group consists of the nonzero fractional ideals
I satisfying I^t = I and (I(R : I))^t = R, modulo multiplication by nonzero
fraction-field elements. Its multiplication is represented by the graph
of [I][J] = [(IJ)^t], so an abstract group isomorphism is a bijection
preserving this graph. Since every class has an integral representative,
the image of the natural map is computed by extending integral
representatives along the inclusion of constants. The requirement that
this injection is not an isomorphism is stated as failure of surjectivity.
-/

namespace OMA.S_mo_300245

abbrev FracIdeal (R : Type*) [CommRing R] :=
  FractionalIdeal (nonZeroDivisors R) (FractionRing R)

def tClosure (R : Type*) [CommRing R] [IsDomain R]
    (I : FracIdeal R) : Set (FractionRing R) :=
  {x | ∃ J : FracIdeal R, J ≠ 0 ∧ J ≤ I ∧
    (J : Submodule R (FractionRing R)).FG ∧ x ∈ (1 / (1 / J) : FracIdeal R)}

def IsTInvertibleTIdeal (R : Type*) [CommRing R] [IsDomain R]
    (I : FracIdeal R) : Prop :=
  I ≠ 0 ∧ tClosure R I = (I : Set (FractionRing R)) ∧
    tClosure R (I * (1 / I)) = ((1 : FracIdeal R) : Set (FractionRing R))

abbrev TInvertibleTIdeal (R : Type*) [CommRing R] [IsDomain R] :=
  {I : FracIdeal R // IsTInvertibleTIdeal R I}

def tClassRel (R : Type*) [CommRing R] [IsDomain R]
    (I J : TInvertibleTIdeal R) : Prop :=
  ∃ a : (FractionRing R)ˣ,
    J.val = FractionalIdeal.spanSingleton (nonZeroDivisors R)
      (a : FractionRing R) * I.val

abbrev TClass (R : Type*) [CommRing R] [IsDomain R] :=
  Quot (tClassRel R)

def tClassOf (R : Type*) [CommRing R] [IsDomain R]
    (I : TInvertibleTIdeal R) : TClass R :=
  Quot.mk (tClassRel R) I

def tClassProduct (R : Type*) [CommRing R] [IsDomain R]
    (a b c : TClass R) : Prop :=
  ∃ I J K : TInvertibleTIdeal R,
    tClassOf R I = a ∧ tClassOf R J = b ∧ tClassOf R K = c ∧
      tClosure R (I.val * J.val) = (K.val : Set (FractionRing R))

def inExtensionRange (R : Type*) [CommRing R] [IsDomain R]
    (b : TClass (Polynomial R)) : Prop :=
  ∃ (I : Ideal R) (J : TInvertibleTIdeal (Polynomial R)),
    IsTInvertibleTIdeal R (I : FracIdeal R) ∧
      J.val = (Ideal.map Polynomial.C I : FracIdeal (Polynomial R)) ∧
      tClassOf (Polynomial R) J = b

theorem main :
    ∃ (D : Type) (hD : CommRing D),
      letI : CommRing D := hD
      ∃ hDom : IsDomain D,
        letI : IsDomain D := hDom
        ¬ IsIntegrallyClosed D ∧
          (∃ e : TClass D ≃ TClass (Polynomial D),
            ∀ a b c : TClass D,
              tClassProduct D a b c ↔
                tClassProduct (Polynomial D) (e a) (e b) (e c)) ∧
          (∃ b : TClass (Polynomial D), ¬ inExtensionRange D b) := by
  sorry

end OMA.S_mo_300245
