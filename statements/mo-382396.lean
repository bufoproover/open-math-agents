import Mathlib

/-!
# Are there uniform compounds of 135 $BC_8$ polytopes?

Source: https://mathoverflow.net/questions/382396
Credit: @bufoproover

The Coxeter group $D_8$ has index 135 in $E_8$. The rectified 8-orthoplex,
whose vertices are the permutations and sign changes of
$(1,1,0,0,0,0,0,0)$, forms a uniform compound with 134 rotated copies
and $E_8$ symmetry. Although each component has 112 vertices, 63
component vertices coincide at each vertex of the compound, giving
$112 \cdot 135 / 63 = 240$ distinct vertices. The analogous construction
with 8-cubes, whose vertices are the sign changes of
$(1,1,1,1,1,1,1,1)$, has two vertex orbits rather than one.

The question asks whether a polytope that is uniform under $BC_8$ but
not under $D_8$ can never form a uniform compound of this kind with
135 components. The source suggests a possible exception if the two
orbits coincide for the polytope with vertices given by permutations
and sign changes of $(\sqrt{2}-1,1,1,1,1,1,1,\sqrt{2}+1)$.

Coordinates are indexed by `Fin 8`, from 0 through 7. The group $BC_8$
consists of all signed coordinate permutations, and $D_8$ consists of
those with an even number of sign changes. The standard realization of
$E_8$ is the orthogonal symmetry group of the root set consisting of
the signed permutations of $(1,1,0,0,0,0,0,0)$ and the vectors with every
coordinate equal to $\pm 1/2$ and an even number of minus signs.

A component is a full-dimensional convex polytope. Uniformity means
that the polytope and each of its faces are vertex-transitive and that
all edges have the same length. Being uniform under $BC_8$ but not
under $D_8$ means that $BC_8$ is transitive on the vertices but its
subgroup $D_8$ is not; it does not mean that $D_8$ fails to preserve the
polytope.

The corresponding compound is the family of distinct images of the
component under $E_8$, including the original component. Its vertices
are the union of the vertex sets of the components, with coincident
points counted only once. Uniformity of the compound is transitivity on
that union under the full group of Euclidean isometries that preserve
the component family as a set.
-/

namespace OMA.S_mo_382396

open scoped BigOperators

abbrev Point := EuclideanSpace ℝ (Fin 8)
abbrev Orthogonal := Point ≃ₗᵢ[ℝ] Point
abbrev EuclideanMotion := Point ≃ᵃⁱ[ℝ] Point

def IsSignedPermutation (g : Orthogonal) (s : Fin 8 → ℝ) : Prop :=
  (∀ i, s i = 1 ∨ s i = -1) ∧
    ∃ p : Equiv.Perm (Fin 8),
      ∀ (x : Point) (i : Fin 8),
        WithLp.ofLp (g x) i = s i * WithLp.ofLp x (p i)

def BC8 : Set Orthogonal :=
  {g | ∃ s, IsSignedPermutation g s}

def D8 : Set Orthogonal :=
  {g | ∃ s, IsSignedPermutation g s ∧ (∏ i : Fin 8, s i) = 1}

def e8Roots : Set Point :=
  {x |
    ((∀ i : Fin 8,
        WithLp.ofLp x i = 0 ∨ WithLp.ofLp x i = 1 ∨ WithLp.ofLp x i = -1) ∧
      (∑ i : Fin 8, (WithLp.ofLp x i) ^ 2) = 2) ∨
    ((∀ i : Fin 8, WithLp.ofLp x i = 1 / 2 ∨ WithLp.ofLp x i = -(1 / 2)) ∧
      (∏ i : Fin 8, 2 * WithLp.ofLp x i) = 1)}

def E8 : Set Orthogonal :=
  {g | (fun x : Point => g x) '' e8Roots = e8Roots}

def IsUniformPolytope (P : Set Point) : Prop :=
  (∃ S : Finset Point, P = convexHull ℝ (S : Set Point)) ∧
    affineSpan ℝ P = ⊤ ∧
    (∀ F : Set Point, IsExtreme ℝ P F → Convex ℝ F →
      ∀ x ∈ Set.extremePoints ℝ F, ∀ y ∈ Set.extremePoints ℝ F,
        ∃ f : EuclideanMotion, (fun z : Point => f z) '' F = F ∧ f x = y) ∧
    (∃ l : ℝ, 0 < l ∧
      ∀ x y : Point, x ≠ y → IsExtreme ℝ P (segment ℝ x y) → dist x y = l)

def VertexTransitiveUnder (G : Set Orthogonal) (P : Set Point) : Prop :=
  (∀ g ∈ G, (fun x : Point => g x) '' P = P) ∧
    ∀ x ∈ Set.extremePoints ℝ P, ∀ y ∈ Set.extremePoints ℝ P,
      ∃ g ∈ G, g x = y

def compound (P : Set Point) : Set (Set Point) :=
  {Q | ∃ g ∈ E8, (fun x : Point => g x) '' P = Q}

def compoundVertices (C : Set (Set Point)) : Set Point :=
  {x | ∃ Q ∈ C, x ∈ Set.extremePoints ℝ Q}

def CompoundVertexTransitive (C : Set (Set Point)) : Prop :=
  ∀ x ∈ compoundVertices C, ∀ y ∈ compoundVertices C,
    ∃ f : EuclideanMotion,
      (fun Q : Set Point => (fun z : Point => f z) '' Q) '' C = C ∧ f x = y

theorem main :
    ∀ P : Set Point, IsUniformPolytope P →
      VertexTransitiveUnder BC8 P → ¬ VertexTransitiveUnder D8 P →
      (compound P).encard = 135 → ¬ CompoundVertexTransitive (compound P) := by
  sorry

end OMA.S_mo_382396
