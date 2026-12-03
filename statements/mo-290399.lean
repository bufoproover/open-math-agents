import Mathlib

/-!
# Dual of representation is irreducible implies the representation is irreducible?

Source: https://mathoverflow.net/questions/290399
Credit: @bufoproover

Let p be a prime and let V be an infinite-dimensional representation of a Lie
algebra 𝔤 over ℚₚ. Suppose V is a Hausdorff locally convex topological ℚₚ-vector
space and each element of 𝔤 acts by a continuous linear endomorphism. Local
convexity means that the ℤₚ-submodules that are neighborhoods of zero form a
neighborhood basis at zero. This includes the special case in which the
topology is defined by a nonarchimedean norm.

Take V′ to be the continuous dual with the strong topology of uniform
convergence on bounded subsets of V and the contragredient action
(x · f)(v) = −f(x · v). A representation is topologically irreducible if it
is nonzero and its only closed invariant linear subspaces are zero and the
whole space. If V′ is topologically irreducible, must V be topologically
irreducible? The statement asserts that it must.
-/

namespace OMA.S_mo_290399

def IsPadicLocallyConvex (p : ℕ) [Fact (Nat.Prime p)] (V : Type*)
    [AddCommGroup V] [Module (Padic p) V] [TopologicalSpace V] : Prop :=
  letI : Module (PadicInt p) V :=
    Module.compHom V (algebraMap (PadicInt p) (Padic p))
  ∀ U : Set V, U ∈ nhds (0 : V) →
    ∃ S : Submodule (PadicInt p) V,
      (S : Set V) ∈ nhds (0 : V) ∧ (S : Set V) ⊆ U

def IsTopologicallyIrreducible (K : Type*) [Field K] {L : Type*} {M : Type*}
    [AddCommGroup M] [Module K M] [TopologicalSpace M]
    (act : L → M → M) : Prop :=
  Nontrivial M ∧
    ∀ W : Submodule K M, IsClosed (W : Set M) →
      (∀ (x : L) (m : M), m ∈ W → act x m ∈ W) →
      W = ⊥ ∨ W = ⊤

noncomputable def strongDualAction {K : Type*} [NormedField K]
    {L : Type*} {V : Type*} [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [LieRingModule L V] [LieModule K L V]
    (h : ∀ x : L, Continuous (fun v : V => ⁅x, v⁆))
    (x : L) (f : StrongDual K V) : StrongDual K V :=
  let A : V →L[K] V :=
    { toLinearMap := (LieModule.toEnd K L V) x
      cont := h x }
  Neg.neg (f.comp A)

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)]
    (L : Type*) (V : Type*) [LieRing L] [LieAlgebra (Padic p) L]
    [AddCommGroup V] [Module (Padic p) V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul (Padic p) V] [T2Space V]
    [LieRingModule L V] [LieModule (Padic p) L V],
    ¬ Module.Finite (Padic p) V →
    IsPadicLocallyConvex p V →
    ∀ (hAction : ∀ x : L, Continuous (fun v : V => ⁅x, v⁆)),
      IsTopologicallyIrreducible (Padic p)
        (strongDualAction (K := Padic p) (L := L) (V := V) hAction) →
      IsTopologicallyIrreducible (Padic p) (fun (x : L) (v : V) => ⁅x, v⁆) := by
  sorry

end OMA.S_mo_290399
