import Mathlib

/-!
# Subgroups and quotients of an abelian pro-finite group

Source: https://mathoverflow.net/questions/270227
Credit: @bufoproover

Every subgroup of a finite abelian group is isomorphic to a quotient of that
group. The source asks whether every open subgroup H of an abelian profinite
group G is isomorphic to a quotient of G. It also asks whether, more weakly,
every such H contains an open subgroup K that is isomorphic to a quotient of G.
For a direct product of finite groups with the product topology, the source
notes that the weaker assertion holds: H contains a cylinder subgroup at the
identity that is a direct factor with a finite complementary factor. ([mathoverflow.net](https://mathoverflow.net/questions/270227/subgroups-and-quotients-of-an-abelian-pro-finite-group))

Here G is a compact Hausdorff totally disconnected abelian topological group.
Both H and K are open in G and carry their induced topologies. The containment
K ≤ H need not be strict. A subgroup is isomorphic to a topological quotient
of G if there is a surjective continuous group homomorphism from G onto it.
The theorem states the negative answer to each of the two general assertions.
-/

namespace OMA.S_mo_270227

theorem main :
    (¬ (∀ (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
        (H : OpenSubgroup G),
      ∃ f : ContinuousMonoidHom G (↥(H.toSubgroup)), Function.Surjective f)) ∧
    (¬ (∀ (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
        (H : OpenSubgroup G),
      ∃ K : OpenSubgroup G, K.toSubgroup ≤ H.toSubgroup ∧
        ∃ f : ContinuousMonoidHom G (↥(K.toSubgroup)), Function.Surjective f)) := by
  sorry

end OMA.S_mo_270227
