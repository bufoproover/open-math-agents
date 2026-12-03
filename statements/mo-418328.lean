import Mathlib

/-!
# Lindström-Gessel-Viennot from properties of the $Alt^k$ functor?

Source: https://mathoverflow.net/questions/418328
Credit: @bufoproover

Let A be the adjacency matrix of a finite acyclic digraph, with A(u,v) equal
to a distinct indeterminate for the edge u → v, and zero when that edge is
absent. The (u,v) entry of (I − A)⁻¹ is the sum of the weights of directed
paths from u to v. Can the Lindström–Gessel–Viennot formula for the entries
of Alt^k((I − A)⁻¹) be proved by linear algebra using the functoriality of
Alt^k, rather than by a sign-reversing involution? Applying functoriality
to powers of A alone only rules out collisions at equal step numbers.

The vertices are labeled by Fin n in topological order, with at most one
edge for each ordered pair, and the edge variables are over ℤ. For every
natural k, the source and target tuples a and b are indexed by Fin k in
their given order. Their alternating entry is the minor with rows a and
columns b in that order, including the zero value for repeated indices.
A family for a permutation σ has a path from a i to b (σ i) for each i,
with no vertex shared by two different paths, including endpoints. Each
path is encoded by its vertex set, read in increasing order. A singleton
is a length-zero path. The weight of a family is the sign of σ times the
product of all its edge labels, with empty products equal to one.

The affirmative answer is stated as a functorial factorization: write
(I − A)⁻¹ as the product of I + A_v in increasing vertex order, where A_v
keeps only row v. On row wedges the induced maps compose with the first
vertex acting first, so their list product is written in reverse order.
The statement identifies this product with Alt^k((I − A)⁻¹) and evaluates
its entries as the signed sums over vertex-disjoint path families.
-/

namespace OMA.S_mo_418328

open scoped BigOperators Matrix

abbrev EdgeRing {n : ℕ} (G : Digraph (Fin n)) : Type :=
  MvPolynomial {e : Fin n × Fin n // G.Adj e.1 e.2} ℤ

noncomputable def adjacency {n : ℕ} (G : Digraph (Fin n)) :
    Matrix (Fin n) (Fin n) (EdgeRing G) := by
  classical
  exact Matrix.of (fun u v =>
    if h : G.Adj u v then MvPolynomial.X ⟨(u, v), h⟩ else 0)

def IsPathVertices {n : ℕ} (G : Digraph (Fin n))
    (u v : Fin n) (s : Finset (Fin n)) : Prop :=
  let vs := s.sort (· ≤ ·)
  vs.head? = some u ∧ vs.getLast? = some v ∧ vs.IsChain G.Adj

noncomputable def pathWeight {n : ℕ} (G : Digraph (Fin n))
    (s : Finset (Fin n)) : EdgeRing G :=
  let vs := s.sort (· ≤ ·)
  ((vs.zip vs.tail).map (fun e => adjacency G e.1 e.2)).prod

noncomputable def signedPathSum {n k : ℕ} (G : Digraph (Fin n))
    (a b : Fin k → Fin n) : EdgeRing G := by
  classical
  exact ∑ σ : Equiv.Perm (Fin k),
    let families := (Finset.univ : Finset (Fin k → Finset (Fin n))).filter
      (fun p => (∀ i, IsPathVertices G (a i) (b (σ i)) (p i)) ∧
        Pairwise (fun i j => Disjoint (p i) (p j)))
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : EdgeRing G) *
      families.sum (fun p => ∏ i : Fin k, pathWeight G (p i))

noncomputable def altRow {n : ℕ} {R : Type} [CommRing R] (k : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    Module.End R (↥(ExteriorAlgebra.exteriorPower R k (Fin n → R))) :=
  exteriorPower.map k (Matrix.toLin' M.transpose)

noncomputable def exteriorEntry {n k : ℕ} {R : Type} [CommRing R]
    (F : Module.End R (↥(ExteriorAlgebra.exteriorPower R k (Fin n → R))))
    (a b : Fin k → Fin n) : R :=
  let select : (Fin n → R) →ₗ[R] (Fin k → R) :=
    LinearMap.pi (fun i => LinearMap.proj (b i))
  let coeff : AlternatingMap R (Fin n → R) R (Fin k) :=
    Matrix.detRowAlternating.compLinearMap select
  let e : Fin k → Fin n → R := fun i => Pi.single (a i) 1
  exteriorPower.alternatingMapLinearEquiv coeff
    (F (exteriorPower.ιMulti R k e))

theorem main : ∀ (n : ℕ) (G : Digraph (Fin n)),
    (∀ ⦃u v : Fin n⦄, G.Adj u v → u < v) →
    ∀ k : ℕ,
      let A := adjacency G
      let step : Fin n → Matrix (Fin n) (Fin n) (EdgeRing G) :=
        fun v => 1 + Matrix.of (fun i j => if i = v then A i j else 0)
      let P := ((List.finRange n).reverse.map (fun v => altRow k (step v))).prod
      altRow k ((1 - A)⁻¹) = P ∧
        ∀ a b : Fin k → Fin n, exteriorEntry P a b = signedPathSum G a b := by
  sorry

end OMA.S_mo_418328
