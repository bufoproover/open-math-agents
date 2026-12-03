import Mathlib

/-!
# When does HSP reduce to SPH?

Source: https://mathoverflow.net/questions/442608
Credit: @bufoproover

Characterize the varieties `V` such that, for every class `K` of algebras
with `V = HSP(K)`, one also has `V = SPH(K)`. In other words, whenever `K`
generates `V` as a variety, every algebra in `V` embeds into a product of
quotients of members of `K`.

Each instance uses a fixed signature with only operations of finite arity,
including arity zero. Algebras have nonempty carriers. The operation symbols,
carriers, and product index types lie in a common arbitrary universe. Classes
are predicates on bundled algebras, and `K` may be empty. The operators are
composed from right to left: `H` takes surjective homomorphic images, `S`
takes algebras that embed into a member, and `P` takes direct products up to
isomorphism, including the one-element empty product. A direct product is
specified by coordinate homomorphisms whose joint map is bijective.

A variety is the class of models of a set of identities. An identity is a pair
of terms in a context `Fin n`, with variables indexed from zero and with
`n = 0` allowed. It holds if the terms agree under every assignment.

A nontrivial algebra is subdirectly irreducible if every family of surjective
homomorphisms out of it whose joint map is injective has an injective
coordinate. The characterization is that, for every subdirectly irreducible
algebra `A` in `V`, there is an identity that fails in some member of `V`
but holds in every `B` in `V` for which `A` embeds into no quotient of `B`.
-/

namespace OMA.S_mo_442608

abbrev AlgebraType.{u} (L : FirstOrder.Language.{u, u}) : Type (u + 1) :=
  FirstOrder.Language.Theory.ModelType.{u, u, u}
    (∅ : FirstOrder.Language.Theory L)

abbrev Identity.{u} (L : FirstOrder.Language.{u, u}) : Type u :=
  Σ n : ℕ, FirstOrder.Language.Term L (Fin n) × FirstOrder.Language.Term L (Fin n)

def SatisfiesIdentity.{u} {L : FirstOrder.Language.{u, u}}
    (A : AlgebraType L) (e : Identity L) : Prop :=
  letI : L.Structure A.Carrier := A.struc
  ∀ v : Fin e.1 → A.Carrier,
    FirstOrder.Language.Term.realize v e.2.1 =
      FirstOrder.Language.Term.realize v e.2.2

def IsVariety.{u} {L : FirstOrder.Language.{u, u}}
    (V : Set (AlgebraType L)) : Prop :=
  ∃ E : Set (Identity L),
    ∀ A : AlgebraType L, A ∈ V ↔ ∀ e ∈ E, SatisfiesIdentity A e

abbrev AlgebraHom.{u} {L : FirstOrder.Language.{u, u}}
    (A B : AlgebraType L) :=
  letI : L.Structure A.Carrier := A.struc
  letI : L.Structure B.Carrier := B.struc
  L.Hom A.Carrier B.Carrier

def H.{u} {L : FirstOrder.Language.{u, u}}
    (K : Set (AlgebraType L)) : Set (AlgebraType L) :=
  {B : AlgebraType L | ∃ A ∈ K,
    ∃ f : AlgebraHom A B, Function.Surjective (fun a : A.Carrier => f a)}

def S.{u} {L : FirstOrder.Language.{u, u}}
    (K : Set (AlgebraType L)) : Set (AlgebraType L) :=
  {A : AlgebraType L | ∃ B ∈ K,
    letI : L.Structure A.Carrier := A.struc
    letI : L.Structure B.Carrier := B.struc
    Nonempty (L.Embedding A.Carrier B.Carrier)}

def P.{u} {L : FirstOrder.Language.{u, u}}
    (K : Set (AlgebraType L)) : Set (AlgebraType L) :=
  {A : AlgebraType L | ∃ (ι : Type u) (B : ι → AlgebraType L),
    (∀ i, B i ∈ K) ∧
      ∃ f : (i : ι) → AlgebraHom A (B i),
        Function.Bijective (fun a : A.Carrier => fun i : ι => f i a)}

def IsSubdirectlyIrreducible.{u} {L : FirstOrder.Language.{u, u}}
    (A : AlgebraType L) : Prop :=
  Nontrivial A.Carrier ∧
    ∀ (ι : Type u) (B : ι → AlgebraType L)
      (f : (i : ι) → AlgebraHom A (B i)),
      (∀ i, Function.Surjective (fun a : A.Carrier => f i a)) →
      Function.Injective (fun a : A.Carrier => fun i : ι => f i a) →
      ∃ i, Function.Injective (fun a : A.Carrier => f i a)

theorem main : ∀ (L : FirstOrder.Language), L.IsAlgebraic →
    ∀ V : Set (AlgebraType L), IsVariety V →
      ((∀ K : Set (AlgebraType L), V = H (S (P K)) → V = S (P (H K))) ↔
        ∀ A ∈ V, IsSubdirectlyIrreducible A →
          ∃ e : Identity L,
            (∃ C ∈ V, ¬ SatisfiesIdentity C e) ∧
            (∀ B ∈ V, A ∉ S (H ({B} : Set (AlgebraType L))) →
              SatisfiesIdentity B e)) := by
  sorry

end OMA.S_mo_442608
