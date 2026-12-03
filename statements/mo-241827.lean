import Mathlib

/-!
# Proper full submodels of full models of type theory

Source: https://mathoverflow.net/questions/241827
Credit: @bufoproover

Let N be the standard full model of the simply typed lambda calculus with one
infinite base type o. Let X be a subset of N(o) such that both X and its
complement in N(o) are infinite. Does N have a full functional submodel M
with M(o) disjoint from X? The statement below asserts the affirmative answer.

The simple types are finite ordered binary trees: a leaf represents o, and
a node with children σ and τ represents σ → τ. In N, the latter type is
interpreted as the set of all functions from N(σ) to N(τ). The typed
components of the ambient union are kept separate, so a subset M of that
union is represented by a family of subsets M(σ) of N(σ).

A submodel is closed under application and contains the ambient combinators
K x y = x and S f g x = f x (g x) at every well-typed instance. It is not
enough for these equations to hold only on the submodel. At each pair of
types σ and τ, application induces a restriction map from M(σ → τ) to
the set of all functions M(σ) → M(τ). Functionality means that every
such map is injective, and fullness means that every such map is surjective.

The source also conjectures that every functional submodel maximal under
sortwise inclusion among those disjoint from X at the base type is full.
-/

namespace OMA.S_mo_241827

abbrev SimpleType := Tree Unit

abbrev base : SimpleType := Tree.nil

abbrev arr (σ τ : SimpleType) : SimpleType := Tree.node () σ τ

def N.{u} (A : Type u) (t : SimpleType) : Type u := by
  induction t with
  | nil => exact A
  | node _ _ _ dom cod => exact dom → cod

def ClosedUnderApplication {A : Type*}
    (M : ∀ t : SimpleType, Set (N A t)) : Prop :=
  ∀ (σ τ : SimpleType) (f : N A (arr σ τ)), f ∈ M (arr σ τ) →
    Set.MapsTo (show N A σ → N A τ from f) (M σ) (M τ)

def restriction {A : Type*} (M : ∀ t : SimpleType, Set (N A t))
    (h : ClosedUnderApplication (A := A) M) (σ τ : SimpleType) :
    ↥(M (arr σ τ)) → (↥(M σ) → ↥(M τ)) :=
  fun f => Set.MapsTo.restrict (show N A σ → N A τ from f.val)
    (M σ) (M τ) (h σ τ f.val f.property)

def IsFullFunctionalSubmodel {A : Type*}
    (M : ∀ t : SimpleType, Set (N A t)) : Prop :=
  ∃ h : ClosedUnderApplication (A := A) M,
    (∀ σ τ : SimpleType,
      (fun (x : N A σ) (_ : N A τ) => x) ∈ M (arr σ (arr τ σ))) ∧
    (∀ σ τ υ : SimpleType,
      (fun (f : N A σ → N A τ → N A υ) (g : N A σ → N A τ)
          (x : N A σ) => f x (g x)) ∈
        M (arr (arr σ (arr τ υ)) (arr (arr σ τ) (arr σ υ)))) ∧
    (∀ σ τ : SimpleType, Function.Bijective (restriction (A := A) M h σ τ))

theorem main :
    ∀ (A : Type*) [Infinite A] (X : Set A), X.Infinite → Xᶜ.Infinite →
      ∃ M : ∀ t : SimpleType, Set (N A t),
        IsFullFunctionalSubmodel (A := A) M ∧ Disjoint (M base) X := by
  sorry

end OMA.S_mo_241827
