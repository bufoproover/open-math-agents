import Mathlib

/-!
# Is a vertex- and edge-transitive polytope already a uniform polytope?

Source: https://mathoverflow.net/questions/322045
Credit: @bufoproover

Consider a convex polytope P = conv{p₁, …, pₙ} in ℝᵈ that is both
vertex-transitive and edge-transitive. Is every such polytope already uniform?
The statement below gives the affirmative answer. The source also mentions
the stronger hypothesis of 1-flag transitivity, but does not require it in
the main question.

The ambient dimension d is arbitrary and n is positive. The generating points
are indexed by `Fin n`, from 0 through n − 1, and need not be distinct or be
vertices. No full-dimensionality assumption is imposed. Dimension is affine
dimension. A nonempty face is a convex extreme subset, with the whole
polytope allowed as a face. Vertices are extreme points, edges are
one-dimensional faces, and facets have codimension one.

A symmetry is a bijective Euclidean isometry of the affine span preserving
the polytope as a set. Vertex transitivity and edge transitivity concern the
separate actions on vertices and on edges. A 1-flag is an incident
vertex–edge pair, and 1-flag transitivity requires one symmetry to carry both
members of any such pair to the corresponding members of any other pair.

Points and segments are uniform. A convex polygon is uniform exactly when it
is regular, expressed here as 1-flag transitivity. In dimension at least
three, uniformity means vertex transitivity and uniformity of every facet.
The symmetries used to test a facet are those of the facet in its own affine
span; they need not preserve the parent polytope.
-/

namespace OMA.S_mo_322045

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def affineDim {d : ℕ} (P : Set (Ambient d)) : ℕ :=
  Module.finrank ℝ ↥(affineSpan ℝ P).direction

def IsFaceOfDim {d : ℕ} (k : ℕ) (P F : Set (Ambient d)) : Prop :=
  F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ P F ∧ affineDim F = k

abbrev SpanPoints {d : ℕ} (P : Set (Ambient d)) :=
  ↥(affineSpan ℝ P)

def inSpan {d : ℕ} (P F : Set (Ambient d)) : Set (SpanPoints P) :=
  {x | (x : Ambient d) ∈ F}

abbrev Symmetry {d : ℕ} (P : Set (Ambient d)) :=
  {g : IsometryEquiv (SpanPoints P) (SpanPoints P) //
    g '' inSpan P P = inSpan P P}

def VertexTransitive {d : ℕ} (P : Set (Ambient d)) : Prop :=
  ∀ (x y : SpanPoints P),
    x ∈ inSpan P (Set.extremePoints ℝ P) →
    y ∈ inSpan P (Set.extremePoints ℝ P) →
    ∃ g : Symmetry P, g.1 x = y

def EdgeTransitive {d : ℕ} (P : Set (Ambient d)) : Prop :=
  ∀ (F G : Set (Ambient d)), IsFaceOfDim 1 P F → IsFaceOfDim 1 P G →
    ∃ g : Symmetry P, g.1 '' inSpan P F = inSpan P G

def OneFlagTransitive {d : ℕ} (P : Set (Ambient d)) : Prop :=
  ∀ (x y : SpanPoints P) (F G : Set (Ambient d)),
    x ∈ inSpan P (Set.extremePoints ℝ P) →
    y ∈ inSpan P (Set.extremePoints ℝ P) →
    IsFaceOfDim 1 P F → IsFaceOfDim 1 P G →
    x ∈ inSpan P F → y ∈ inSpan P G →
    ∃ g : Symmetry P, g.1 x = y ∧ g.1 '' inSpan P F = inSpan P G

def UniformAtDim {d : ℕ} : ℕ → Set (Ambient d) → Prop
  | 0, _ => True
  | 1, _ => True
  | 2, P => OneFlagTransitive P
  | k + 3, P =>
      VertexTransitive P ∧
        ∀ F : Set (Ambient d), IsFaceOfDim (k + 2) P F → UniformAtDim (k + 2) F
termination_by k _ => k
decreasing_by simp_wf <;> omega

def Uniform {d : ℕ} (P : Set (Ambient d)) : Prop :=
  UniformAtDim (affineDim P) P

theorem main :
    ∀ (d n : ℕ) (p : Fin n → Ambient d), 0 < n →
      let P := convexHull ℝ (Set.range p)
      VertexTransitive P → EdgeTransitive P → Uniform P := by
  sorry

end OMA.S_mo_322045
