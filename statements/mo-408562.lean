import Mathlib

/-!
# Find a good drawing for the edges of any two component of $G-S$ that do not cross

Source: https://mathoverflow.net/questions/408562
Credit: @bufoproover

Let G be a finite simple undirected graph and let S be a vertex separator
with at most two vertices. Here G − S is the induced graph on the vertices
outside S, and S is a separator if G − S has at least two connected
components. An edge belongs to a component of G − S only if both endpoints
are in that component; edges incident with S do not count.

A drawing places the vertices at distinct points of the real plane and
represents each edge by a Jordan arc joining its endpoints, parametrized
injectively and continuously on [0,1] in either orientation. No edge passes
through another vertex. Distinct edges meet only at common endpoints or
proper crossings. At a proper crossing a local plane chart takes the two
arcs to the two coordinate axes through the origin. Common endpoints do not
count as crossings.

Question 1 asks whether G has a good drawing in which edges belonging to
different components of G − S do not cross. A good drawing has no
self-crossing, no pair of edges crossing more than once, and no crossing
between edges sharing a vertex.

Question 2 asks whether, given G together with a 1-planar drawing, G has
a 1-planar drawing in which edges belonging to different components of
G − S do not cross. A drawing is 1-planar if each edge is crossed at most
once, counting a crossing by its point and the other edge. The new drawing
need not preserve the given drawing. Both questions are stated affirmatively.
-/

namespace OMA.S_mo_408562

variable {V : Type*}

abbrev Plane := ℝ × ℝ

abbrev EdgeArcs (G : SimpleGraph V) :=
  G.edgeSet → ContinuousMap (↥unitInterval) Plane

abbrev deleteVertices (G : SimpleGraph V) (S : Set V) :
    SimpleGraph (↥(Sᶜ)) :=
  SimpleGraph.induce Sᶜ G

def IsSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ u v : ↥(Sᶜ), ¬ (deleteVertices G S).Reachable u v

variable {G : SimpleGraph V}

def edgeTrace (a : EdgeArcs G) (e : G.edgeSet) : Set Plane :=
  Set.range (fun t : ↥unitInterval => a e t)

def crossings (a : EdgeArcs G) (e f : G.edgeSet) : Set Plane :=
  {x | ∃ h : Plane → Plane,
    Topology.IsOpenEmbedding h ∧ h (0, 0) = x ∧
    (∀ z : Plane, h z ∈ edgeTrace a e ↔ z.2 = 0) ∧
    (∀ z : Plane, h z ∈ edgeTrace a f ↔ z.1 = 0)}

def IsDrawing (p : V → Plane) (a : EdgeArcs G) : Prop :=
  Function.Injective p ∧
  (∀ e : G.edgeSet,
    Function.Injective (fun t : ↥unitInterval => a e t) ∧
    ({a e 0, a e 1} : Set Plane) = p '' {v : V | v ∈ e.val} ∧
    (∀ v : V, p v ∈ edgeTrace a e → v ∈ e.val)) ∧
  Pairwise (fun e f : G.edgeSet =>
    ∀ x ∈ edgeTrace a e ∩ edgeTrace a f,
      (∃ v : V, v ∈ e.val ∧ v ∈ f.val ∧ x = p v) ∨ x ∈ crossings a e f)

def IsGood (a : EdgeArcs G) : Prop :=
  Pairwise (fun e f : G.edgeSet =>
    (crossings a e f).Subsingleton ∧
    ((∃ v : V, v ∈ e.val ∧ v ∈ f.val) → crossings a e f = ∅))

def IsOnePlanar (a : EdgeArcs G) : Prop :=
  ∀ e : G.edgeSet,
    ({q : ↥G.edgeSet × Plane | q.1 ≠ e ∧ q.2 ∈ crossings a e q.1}).Subsingleton

def NoIntercomponentCrossings (S : Set V) (a : EdgeArcs G) : Prop :=
  ∀ e f : G.edgeSet,
    (∀ v : V, v ∈ e.val → v ∉ S) →
    (∀ v : V, v ∈ f.val → v ∉ S) →
    (∃ u v : ↥(Sᶜ),
      u.val ∈ e.val ∧ v.val ∈ f.val ∧ ¬ (deleteVertices G S).Reachable u v) →
    crossings a e f = ∅

theorem main :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V) (S : Set V),
      S.encard ≤ 2 → IsSeparator G S →
      (∃ (p : V → Plane) (a : EdgeArcs G),
        IsDrawing p a ∧ IsGood a ∧ NoIntercomponentCrossings S a) ∧
      (∀ (p₀ : V → Plane) (a₀ : EdgeArcs G),
        IsDrawing p₀ a₀ → IsOnePlanar a₀ →
        ∃ (p : V → Plane) (a : EdgeArcs G),
          IsDrawing p a ∧ IsOnePlanar a ∧ NoIntercomponentCrossings S a) := by
  sorry

end OMA.S_mo_408562
