import Mathlib

/-!
# Periodic modules in Frobenius algebras

Source: https://mathoverflow.net/questions/323371/periodic-modules-in-frobenius-algebras
Credit: @bufoproover

Suppose a finite-dimensional Frobenius algebra A has an indecomposable module M
such that Ωⁿ(M) ≅ M for some n. Does this imply that there is an indecomposable
periodic module N that is a submodule of A?

The base field k is arbitrary, and A is associative and unital. The Frobenius
condition is an isomorphism of left A-modules from the left regular module A to
its k-linear dual, with dual action given by (a • f)(x) = f(x * a).
All modules are finite-dimensional left A-modules; since A is finite-dimensional
over k, this is equivalent to finite generation over A. Indecomposable means
nonzero and not a direct sum of two nonzero submodules.

A period is a positive integer n. The syzygies are indexed from 0 through n,
with both endpoints isomorphic to the module in question. For each index i
from 0 through n - 1, the next syzygy is isomorphic to the kernel of a
projective cover of the current one. A projective cover is a surjective map
from a projective module whose kernel is superfluous: adding the kernel to a
submodule gives the whole projective module only if that submodule was already
the whole module. All isomorphisms in the syzygy cycle are A-linear.

The statement is the affirmative implication. N must be a submodule of the
single left regular module A and need not have the same period as M.
-/

namespace OMA.S_mo_323371

def HasFrobeniusDuality (k A : Type*) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ e : A ≃ₗ[k] Module.Dual k A,
    ∀ a b x : A, e (a * b) x = e b (x * a)

def IsIndecomposableModule (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] :
    Prop :=
  Nontrivial M ∧
    ∀ U V : Submodule A M, IsCompl U V → U = ⊥ ∨ V = ⊥

variable {A : Type*} [Ring A]

def IsSyzygyPeriodic.{v} (M : ModuleCat.{v} A) : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ X : Fin (n + 1) → ModuleCat.{v} A,
      (∀ i, Module.Finite A ↥(X i)) ∧
      Nonempty (↥(X 0) ≃ₗ[A] ↥M) ∧
      Nonempty (↥(X (Fin.last n)) ≃ₗ[A] ↥M) ∧
      ∀ i : Fin n,
        ∃ (P : ModuleCat.{v} A) (p : ↥P →ₗ[A] ↥(X i.castSucc)),
          Module.Finite A ↥P ∧
          Module.Projective A ↥P ∧
          Function.Surjective p ∧
          (∀ U : Submodule A ↥P, U ⊔ p.ker = ⊤ → U = ⊤) ∧
          Nonempty (↥(X i.succ) ≃ₗ[A] ↥(p.ker))

theorem main :
    ∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A],
      HasFrobeniusDuality k A →
      (∃ M : ModuleCat A, IsIndecomposableModule A ↥M ∧ IsSyzygyPeriodic M) →
      ∃ N : Submodule A A,
        IsIndecomposableModule A ↥N ∧ IsSyzygyPeriodic (ModuleCat.of A ↥N) := by
  sorry

end OMA.S_mo_323371
