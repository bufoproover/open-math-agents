import Mathlib

/-!
# Point of confusion in Topological Representations of Algebras

Source: https://mathoverflow.net/questions/27926
Credit: @bufoproover

In the setup described in the question about Theorem 6.1, let K be a field,
let M be its algebraic closure Kᵃˡᵍ with the discrete topology, and let L
be the separable closure of K inside M. Let X be a Stone space, meaning a
compact Hausdorff totally disconnected space. For each α in an arbitrary
index set, let Xα be a closed subset of X and Lα an intermediate field
between L and M. The coefficient field denoted Kα in the definition of R
is read as Lα. Thus R consists of all continuous functions from X to M
whose values on Xα lie in Lα for every α.

Is the action of the absolute Galois group Aut(L/K), identified with
Aut(M/K), well-defined by (g f)(x) = g(f(x))? Here the formula acts only
on values and does not move points of X. Well-definedness means that for
every g and every f in R the resulting function is continuous and
satisfies every coefficient restriction, without assuming that Lα is
normal over K.
-/

namespace OMA.S_mo_27926

theorem main :
    ∀ (K : Type*) (M : Type*) [Field K] [Field M] [Algebra K M]
      [IsAlgClosure K M] [TopologicalSpace M] [DiscreteTopology M]
      (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TotallyDisconnectedSpace X] (ι : Type*) (Xα : ι → Set X)
      (Lα : ι → IntermediateField K M),
      (∀ a, IsClosed (Xα a)) →
      (∀ a, separableClosure K M ≤ Lα a) →
      ∀ (g : M ≃ₐ[K] M) (f : ContinuousMap X M),
        (∀ a, Set.MapsTo (f : X → M) (Xα a) (Lα a : Set M)) →
        Continuous (fun x : X => g (f x)) ∧
          (∀ a, Set.MapsTo (fun x : X => g (f x)) (Xα a) (Lα a : Set M)) := by
  sorry

end OMA.S_mo_27926
