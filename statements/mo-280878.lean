import Mathlib

/-!
# What classifies involutive automorphisms on finite groups? What classifies involutions on finite based rings?

Source: https://mathoverflow.net/questions/280878
Credit: @bufoproover

Questions 1 and 1.1 ask how to classify the involutive automorphisms of a given
finite nonabelian group, in particular by group cohomology, and whether their
set is a torsor for some group. Involutive means that the square is the identity,
so the identity itself is included. These automorphisms need not form a group
under composition. The post observes that if h = i(h)⁻¹ for an involutive
automorphism i, then g ↦ h⁻¹ i(g) h is again involutive, but the composite of
two involutive automorphisms need not be inner. It also contrasts the question
with the Frobenius–Schur count of involutions in a finite group.

Questions 2 and 2.1 ask the corresponding questions for fusion rings. The
chosen ℤ-basis is indexed by `Fin n`, from 0 through n − 1, and contains the
unit at index u. Every coefficient of every product of basis elements is
nonnegative. There is a chosen anti-involution d such that the coefficient at u
in b · d(b) is 1 for each basis element b. The automorphisms in the question
are ring automorphisms that permute the basis, not anti-automorphisms.

In both cases let A be the indicated automorphism group. The classification
of individual involutive automorphisms is by evaluation of homomorphisms
C₂ → A at the nonidentity element of C₂. Up to conjugacy in A, the invariant
is the nonabelian H¹ of C₂ with coefficients in A for the trivial action:
the homomorphisms are the cocycles, and cohomology identifies them by
conjugation by a single element of A. The torsor question concerns the
unquotiented set and asks for a free and transitive action of some group,
without requiring compatibility with composition in A.
-/

namespace OMA.S_mo_280878

open scoped Pointwise

abbrev C₂ := Multiplicative (ZMod 2)

def generator : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

abbrev Involutions (A : Type*) [Group A] := {a : A // a ^ 2 = 1}

def TrivialHOne (A : Type*) [Group A] :=
  Quot (fun f g : C₂ →* A => ∃ a : A, ∀ s : C₂, g s = a⁻¹ * f s * a)

def cohomologyClass {A : Type*} [Group A] (f : C₂ →* A) : TrivialHOne A :=
  Quot.mk _ f

def HasClassification.{u} (A : Type u) [Group A] : Prop :=
  (∃ e : (C₂ →* A) ≃ Involutions A,
    (∀ f, (e f).val = f generator) ∧
    (∀ f g, cohomologyClass f = cohomologyClass g ↔ IsConj (e f).val (e g).val)) ∧
  (∃ (T : Type u) (groupT : Group T),
    letI : Group T := groupT
    Nonempty (Torsor T (Involutions A)))

def basisAut {R : Type*} [Ring R] {n : ℕ} (b : Module.Basis (Fin n) ℤ R) :
    Subgroup (RingAut R) :=
  (MulAction.stabilizer (Equiv.Perm R) (Set.range fun j : Fin n => b j)).comap
    (RingAut.toPerm R)

theorem main :
    (∀ (G : Type*) [Group G] [Finite G],
      (∃ x y : G, x * y ≠ y * x) → HasClassification (MulAut G)) ∧
    (∀ (R : Type*) [Ring R] (n : ℕ) (b : Module.Basis (Fin n) ℤ R)
      (u : Fin n) (d : R ≃+* Rᵐᵒᵖ),
      b u = 1 →
      (∀ i j k : Fin n, 0 ≤ b.repr (b i * b j) k) →
      Function.Involutive (fun x : R => MulOpposite.unop (d x)) →
      (∀ j : Fin n, b.repr (b j * MulOpposite.unop (d (b j))) u = 1) →
      HasClassification ↥(basisAut b)) := by
  sorry

end OMA.S_mo_280878
