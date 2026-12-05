import Mathlib

/-!
# Singling out irreducible components

Source: https://mathoverflow.net/questions/391224
Credit: @bufoproover

Let V be a variety in affine n-space defined by equations of total degree
at most D, and let V₀⁺ be a chosen irreducible component of V of maximal
dimension d. Can one find a variety W defined by equations of bounded
total degree such that V₀⁺ is the only top-dimensional irreducible
component of V ∩ W? Other irreducible components of V ∩ W may have
dimension strictly less than d.

The original question proposes O(nD), asks whether Gröbner bases can give
an answer, and notes that degree at most D is insufficient. The update
reports that O(nD) fails in general and asks whether O(D²) suffices or,
failing that, whether O(nD²) suffices. The two affirmative claims from the
update are the two alternatives in `main`: a refutation of `main` rules
out each proposed bound separately. The Gröbner-basis remark does not
specify an algorithm or an additional degree bound.

Affine n-space means the K-points over an algebraically closed field K.
The coordinates are indexed by `Fin n`, starting at zero. Both n and D
range over the natural numbers, including zero. A variety here is a common
zero set of polynomials and need not be irreducible. Components and their
Krull dimensions are taken in the Zariski subspace topology. The
convention for O(b(n,D)) is that a single positive integer c, independent
of K, n, D, V, and the chosen component, bounds the total degree of each
equation in some defining family for W by c · b(n,D).
-/

namespace OMA.S_mo_391224

def affineZariski (K : Type*) [Field K] (n : ℕ) :
    TopologicalSpace (Fin n → K) :=
  TopologicalSpace.generateFrom
    (Set.range fun I : Ideal (MvPolynomial (Fin n) K) =>
      (MvPolynomial.zeroLocus K I)ᶜ)

noncomputable def topDimensionalComponents {X : Type*} [TopologicalSpace X]
    (V : Set X) : Set (Set X) :=
  {C | ∃ A : Set ↥V,
    A ∈ irreducibleComponents (↥V) ∧
    (Subtype.val : ↥V → X) '' A = C ∧
    (∀ B : Set ↥V, B ∈ irreducibleComponents (↥V) →
      topologicalKrullDim (↥B) ≤ topologicalKrullDim (↥A))}

def definedInDegree {K : Type*} [Field K] {n : ℕ}
    (V : Set (Fin n → K)) (D : ℕ) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) K),
    (∀ f ∈ S, MvPolynomial.totalDegree f ≤ D) ∧
    V = MvPolynomial.zeroLocus K (Ideal.span S)

def boundHolds.{u} (b : ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (n D : ℕ),
      letI : TopologicalSpace (Fin n → K) := affineZariski K n
      ∀ V C : Set (Fin n → K),
        definedInDegree V D →
        C ∈ topDimensionalComponents V →
        ∃ W : Set (Fin n → K),
          definedInDegree W (c * b n D) ∧
          topDimensionalComponents (V ∩ W) = {C}

def updatedAlternatives.{u} : Prop :=
  boundHolds.{u} (fun _ D => D ^ 2) ∨
  boundHolds.{u} (fun n D => n * D ^ 2)

theorem main : updatedAlternatives := by
  sorry

end OMA.S_mo_391224
