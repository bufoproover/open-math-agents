import Mathlib

/-!
# Automorphisms of an infinite graph built from a finite motif

Source: https://mathoverflow.net/questions/244692
Credit: @bufoproover

Take a full lattice L in ℝⁿ, with coordinates indexed by `Fin n`, and a
fundamental domain D homeomorphic to the closed unit ball in ℝⁿ. The lattice
translates of D cover all of ℝⁿ, and two distinct translates can meet only
at points on the boundaries of both.

Embed a finite undirected graph G₀ in D, with at least one vertex on the
boundary but no point of an open edge on the boundary. Vertices are
represented by their distinct positions. Each edge is parametrized on
[0, 1], with its endpoints at the incident vertices in either order. Its
restriction to (0, 1) is injective and avoids all vertices and all other
open edges. Edges are distinguished by their identities, not just by their
endpoints.

Take the union G of all lattice translates of G₀, identifying vertices
exactly when their translated positions agree. Its edges are the pairs
(l, e) with l in L and e in E(G₀), with the endpoints of e translated by l.
Require G to be infinite and connected. The inherited colouring
c : E(G) → E(G₀) assigns (l, e) the colour e, so there is one colour per
motif edge.

Can such a G have a graph automorphism with edge action φ for which no
permutation ρ of E(G₀) satisfies c(φ(e)) = ρ(c(e)) for every e in E(G)?
Lattice translations preserve every colour, and other automorphisms can
permute the colours. Here any incidence-preserving pair of vertex and edge
permutations counts as a graph automorphism; it need not be induced by a
homeomorphism of ℝⁿ. The statement asserts that an automorphism not
permuting the colours exists for some choice of the data above.
-/

namespace OMA.S_mo_244692

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def translateSet {n : ℕ} (a : Ambient n) (S : Set (Ambient n)) :
    Set (Ambient n) :=
  (fun x => a + x) '' S

def ClosedFundamentalDomain {n : ℕ} (L : Submodule ℤ (Ambient n))
    (D : Set (Ambient n)) : Prop :=
  Nonempty (Homeomorph (↥D) (↥(Metric.closedBall (0 : Ambient n) 1))) ∧
  (∀ x : Ambient n, ∃ l : ↥L, x ∈ translateSet l.val D) ∧
  ∀ a b : ↥L, a ≠ b →
    translateSet a.val D ∩ translateSet b.val D ⊆
      frontier (translateSet a.val D) ∩ frontier (translateSet b.val D)

def EmbeddedMotif {n : ℕ} {E : Type} (G₀ : Graph (Ambient n) E)
    (D : Set (Ambient n)) : Prop :=
  G₀.vertexSet.Finite ∧ G₀.edgeSet.Finite ∧
  G₀.vertexSet ⊆ D ∧ (G₀.vertexSet ∩ frontier D).Nonempty ∧
  ∃ p : ↥G₀.edgeSet → ℝ → Ambient n,
    (∀ e : ↥G₀.edgeSet,
      G₀.IsLink e.val (p e 0) (p e 1) ∧
      ContinuousOn (p e) (Set.Icc 0 1) ∧
      Set.InjOn (p e) (Set.Ioo 0 1) ∧
      Set.MapsTo (p e) (Set.Ioo 0 1) (interior D) ∧
      Disjoint (p e '' Set.Ioo 0 1) G₀.vertexSet) ∧
    ∀ e f : ↥G₀.edgeSet, e ≠ f →
      Disjoint (p e '' Set.Ioo 0 1) (p f '' Set.Ioo 0 1)

def IsTranslatedUnion {n : ℕ} {E : Type} (L : Submodule ℤ (Ambient n))
    (G₀ : Graph (Ambient n) E)
    (G : Graph (Ambient n) (↥L × ↥G₀.edgeSet)) : Prop :=
  G.vertexSet = (⋃ l : ↥L, translateSet l.val G₀.vertexSet) ∧
  G.edgeSet = Set.univ ∧
  ∀ (e : ↥L × ↥G₀.edgeSet) (x y : Ambient n),
    G.IsLink e x y ↔ G₀.IsLink e.2.val (x - e.1.val) (y - e.1.val)

theorem main :
    ∃ (n : ℕ) (L : Submodule ℤ (Ambient n)) (D : Set (Ambient n))
      (E : Type) (G₀ : Graph (Ambient n) E)
      (G : Graph (Ambient n) (↥L × ↥G₀.edgeSet)),
      (∃ h : DiscreteTopology ↥L, letI := h; IsZLattice ℝ L) ∧
      ClosedFundamentalDomain L D ∧
      EmbeddedMotif G₀ D ∧
      IsTranslatedUnion L G₀ G ∧
      Infinite ↥G.vertexSet ∧
      (∀ u v : ↥G.vertexSet,
        Relation.ReflTransGen (fun x y : ↥G.vertexSet => G.Adj x.val y.val) u v) ∧
      ∃ (ψ : Equiv.Perm ↥G.vertexSet) (φ : Equiv.Perm (↥L × ↥G₀.edgeSet)),
        (∀ (e : ↥L × ↥G₀.edgeSet) (u v : ↥G.vertexSet),
          G.IsLink (φ e) (ψ u).val (ψ v).val ↔ G.IsLink e u.val v.val) ∧
        ¬ (∃ ρ : Equiv.Perm ↥G₀.edgeSet,
          ∀ e : ↥L × ↥G₀.edgeSet, (φ e).2 = ρ e.2) := by
  sorry

end OMA.S_mo_244692
