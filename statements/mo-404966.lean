import Mathlib

/-!
# Harvey Friedman's minimalist axioms for set theory

Source: https://mathoverflow.net/questions/404966
Credit: @bufoproover

Work in first-order logic with equality, a binary membership predicate ∈, and
a constant U. Subworld Separation (SS) says that for every x ∈ U there is a
y ∈ U such that for every z, z ∈ y if and only if z ∈ x and φ holds. The
formula φ may mention U but may not contain y free. Any free variables other
than x and z are parameters universally quantified over the ambient domain.

Reducibility (RED) says that for every tuple x₁, …, xₙ of members of U, if
there is a y in the ambient domain satisfying φ, then there is a y ∈ U
satisfying φ. The formula φ does not mention U and has free variables only
among x₁, …, xₙ, y. Both schemes allow unused variables.

The source states that SS and RED interpret ZFC and that adding extensionality
gives ZF without Foundation. It asks whether the system can be simplified
while still interpreting ZFC. The pure-predication proposal restricts SS
further but leaves the proposed restriction on RED unspecified. This file
states the source's alternative question affirmatively: there is a finite
upper bound on the number of parameters needed in the two schemes. A bound
suffices if the instances at or below that bound imply all instances of both
schemes in every structure, without assuming extensionality.

For SS, the count excludes the base set x and the tested element z; the
constant U is not a parameter. For RED, the count excludes the witness y.
In both schemes the n parameter positions are indexed by Fin n, starting
at zero and allowing n = 0. Assigned values need not be distinct. The
distinguished SS positions false and true stand for x and z, respectively;
the single distinguished RED position stands for y. All formulas are
evaluated in the ambient domain, which contains the value of U.
-/

namespace OMA.S_mo_404966

def membershipLanguage (hasU : Bool) : FirstOrder.Language where
  Functions := fun n => PLift (hasU = true ∧ n = 0)
  Relations := fun n => PLift (n = 2)

def membershipStructure (hasU : Bool) {M : Type*} (R : M → M → Prop) (U : M) :
    (membershipLanguage hasU).Structure M where
  funMap := fun {_} _ _ => U
  RelMap := fun {n} r a =>
    let h : n = 2 := PLift.down r
    R (a (Fin.cast h.symm 0)) (a (Fin.cast h.symm 1))

def SS {M : Type*} (R : M → M → Prop) (U : M) (n : ℕ) : Prop :=
  letI : (membershipLanguage true).Structure M := membershipStructure true R U
  ∀ (φ : (membershipLanguage true).Formula (Bool ⊕ Fin n)) (p : Fin n → M)
    (x : M), R x U → ∃ y : M, R y U ∧ ∀ z : M,
      R z y ↔ R z x ∧ φ.Realize (Sum.elim (fun b => if b then z else x) p)

def RED {M : Type*} (R : M → M → Prop) (U : M) (n : ℕ) : Prop :=
  letI : (membershipLanguage false).Structure M := membershipStructure false R U
  ∀ (φ : (membershipLanguage false).Formula (Unit ⊕ Fin n)) (p : Fin n → M),
    (∀ i, R (p i) U) →
      (∃ y : M, φ.Realize (Sum.elim (fun _ => y) p)) →
      ∃ y : M, R y U ∧ φ.Realize (Sum.elim (fun _ => y) p)

theorem main :
    ∃ k : ℕ, ∀ (M : Type*) (R : M → M → Prop) (U : M),
      (∀ n : ℕ, n ≤ k → SS R U n ∧ RED R U n) →
      ∀ n : ℕ, SS R U n ∧ RED R U n := by
  sorry

end OMA.S_mo_404966
