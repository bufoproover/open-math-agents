import Mathlib

/-!
# Smallest class of linear algebraic groups that is closed under intersections and contains all reductive groups

Source: https://mathoverflow.net/questions/331142
Credit: @bufoproover

Let k be an algebraically closed field. Consider a class C of linear algebraic
groups over k containing every reductive group, such that whenever H₁ and H₂
embed in G and all three groups belong to C, the intersection of the images
of H₁ and H₂ in G also belongs to C. Can we describe the smallest such class?
Does it contain any solvable group? Does it contain every solvable group?

The motivation is that the intersection of two reductive subgroups inside a
reductive group need not be reductive.

We use reduced linear algebraic groups, not necessarily connected. Each is
presented as a Zariski-closed subgroup of GLₙ(k), with rows and columns indexed
by Fin n for any natural number n. The affine coordinates are the entries of
the matrix and its inverse. Embeddings are closed algebraic embeddings over k,
and intersections are taken on k-points with the reduced algebraic structure.
Class membership is up to algebraic group isomorphism over k: the isomorphism
and its inverse must both be regular in the affine coordinates. Thus the closure
condition can be expressed using inclusions of closed subgroups in a common
matrix group. A reductive group is connected with no nontrivial connected
closed normal unipotent subgroup. A matrix is unipotent if its difference
from the identity is nilpotent. Solvability is that of the group of k-points.

The asserted answer is that the smallest such class consists of all linear
algebraic groups over k, and in particular contains every solvable one.
-/

namespace OMA.S_mo_331142

abbrev MatrixGroup (k : Type*) [Field k] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) k

abbrev CoordinateIndex (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n)

def matrixCoordinates {k : Type*} [Field k] {n : ℕ}
    (g : MatrixGroup k n) : CoordinateIndex n → k
  | Sum.inl (i, j) => g.val i j
  | Sum.inr (i, j) => (g⁻¹).val i j

abbrev matrixZariski (k : Type*) [Field k] (n : ℕ) :
    TopologicalSpace (MatrixGroup k n) :=
  TopologicalSpace.generateFrom
    (Set.range fun p : MvPolynomial (CoordinateIndex n) k =>
      {g : MatrixGroup k n | MvPolynomial.eval (matrixCoordinates g) p ≠ 0})

abbrev MatrixAlgebraicSubgroup (k : Type*) [Field k] (n : ℕ) :=
  @ClosedSubgroup (MatrixGroup k n) inferInstance (matrixZariski k n)

abbrev underlying {k : Type*} [Field k] {n : ℕ}
    (H : MatrixAlgebraicSubgroup k n) : Subgroup (MatrixGroup k n) :=
  @ClosedSubgroup.toSubgroup (MatrixGroup k n) inferInstance (matrixZariski k n) H

def intersection {k : Type*} [Field k] {n : ℕ}
    (H K : MatrixAlgebraicSubgroup k n) : MatrixAlgebraicSubgroup k n := by
  letI : TopologicalSpace (MatrixGroup k n) := matrixZariski k n
  have hH : IsClosed (underlying H : Set (MatrixGroup k n)) :=
    ClosedSubgroup.isClosed' H
  have hK : IsClosed (underlying K : Set (MatrixGroup k n)) :=
    ClosedSubgroup.isClosed' K
  refine { toSubgroup := underlying H ⊓ underlying K, isClosed' := ?_ }
  change IsClosed
    ((underlying H : Set (MatrixGroup k n)) ∩ (underlying K : Set (MatrixGroup k n)))
  exact hH.inter hK

def IsReductive {k : Type*} [Field k] {n : ℕ}
    (H : MatrixAlgebraicSubgroup k n) : Prop :=
  @IsConnected (MatrixGroup k n) (matrixZariski k n)
      (underlying H : Set (MatrixGroup k n)) ∧
    ∀ N : MatrixAlgebraicSubgroup k n,
      underlying N ≤ underlying H →
      ((underlying N).subgroupOf (underlying H)).Normal →
      @IsConnected (MatrixGroup k n) (matrixZariski k n)
        (underlying N : Set (MatrixGroup k n)) →
      (∀ g : ↥(underlying N), IsNilpotent (g.val.val - 1)) →
      underlying N = ⊥

abbrev Presentation (k : Type*) [Field k] :=
  Σ n : ℕ, MatrixAlgebraicSubgroup k n

def IsRegular {k : Type*} [Field k] (H K : Presentation k)
    (f : ↥(underlying H.2) → ↥(underlying K.2)) : Prop :=
  ∀ i : CoordinateIndex K.1, ∃ p : MvPolynomial (CoordinateIndex H.1) k,
    ∀ x : ↥(underlying H.2),
      MvPolynomial.eval (matrixCoordinates x.val) p =
        matrixCoordinates (f x).val i

def AlgebraicallyIsomorphic {k : Type*} [Field k] (H K : Presentation k) : Prop :=
  ∃ e : ↥(underlying H.2) ≃* ↥(underlying K.2),
    IsRegular H K e ∧ IsRegular K H e.symm

abbrev GroupClass (k : Type*) [Field k] :=
  Quot (AlgebraicallyIsomorphic (k := k))

def isoClass {k : Type*} [Field k] (n : ℕ)
    (H : MatrixAlgebraicSubgroup k n) : GroupClass k :=
  Quot.mk (AlgebraicallyIsomorphic (k := k)) ⟨n, H⟩

def Admissible {k : Type*} [Field k] (C : Set (GroupClass k)) : Prop :=
  (∀ (n : ℕ) (G : MatrixAlgebraicSubgroup k n),
    IsReductive G → isoClass n G ∈ C) ∧
  (∀ (n : ℕ) (G H₁ H₂ : MatrixAlgebraicSubgroup k n),
    underlying H₁ ≤ underlying G → underlying H₂ ≤ underlying G →
    isoClass n H₁ ∈ C → isoClass n H₂ ∈ C → isoClass n G ∈ C →
    isoClass n (intersection H₁ H₂) ∈ C)

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k],
      let Cmin := Set.sInter {C : Set (GroupClass k) | Admissible (k := k) C}
      Cmin = Set.univ ∧
        ∀ (n : ℕ) (H : MatrixAlgebraicSubgroup k n),
          Group.IsSolvable (↥(underlying H)) → isoClass n H ∈ Cmin := by
  sorry

end OMA.S_mo_331142
