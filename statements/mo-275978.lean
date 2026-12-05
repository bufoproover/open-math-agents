import Mathlib

/-!
# A question on deformation theory of triples of matrices

Source: https://mathoverflow.net/questions/275978
Credit: @bufoproover

Let n be a positive integer. A simultaneously diagonalizable triple of
traceless complex n by n matrices is regular if its common centralizer in
sl(n, ℂ) is a Cartan subalgebra. The group SL(n, ℂ) acts on regular triples
by simultaneous conjugation.

The question is whether there is a global holomorphic family of regular
triples, transverse to these orbits, parametrized by the manifold of unordered
configurations of n distinct points of ℂ³ whose sum is zero. The configuration
at each parameter must be the joint spectrum of the triple at that parameter.
The source does not propose an answer, so the theorem states the affirmative.

Matrix rows, matrix columns, and ordered points are indexed by `Fin n`, and
the three coordinates by `Fin 3`. The ordered configuration space is the open
injective locus in the kernel of the summation map. Two injective lists have
the same range exactly when they differ by a permutation, so the quotient
by equality of ranges is the quotient by the full symmetric group. The
quotient map is locally biholomorphic. Holomorphicity is therefore tested
by complex analyticity of each pulled-back matrix entry at every point of
the ordered locus. The zero extension of an entry outside that open locus
imposes no condition there.

A triple has the prescribed joint spectrum if it is simultaneously
SL-conjugate to the three diagonal matrices formed from any ordering of the
configuration. The conjugating matrix is only a pointwise witness. The
zero sum forces each matrix to be traceless, and distinct joint eigenvalues
make the common centralizer the diagonal Cartan in a simultaneous eigenbasis.
A linear combination that separates the joint eigenvalues gives local
holomorphic eigenbasis coordinates in which the joint-spectrum map is a
submersion with the orbits as fibers. Thus a section has tangent image
complementary to the orbit tangent space.
-/

namespace OMA.S_mo_275978

open scoped BigOperators

noncomputable def centeredSpace (n : ℕ) : Submodule ℂ (Fin n → Fin 3 → ℂ) :=
  LinearMap.ker
    (∑ i : Fin n, (LinearMap.proj i : (Fin n → Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)))

def distinctConfigurations (n : ℕ) : Set ↥(centeredSpace n) :=
  {p | Function.Injective p.val}

def configurationSetoid (n : ℕ) : Setoid ↥(distinctConfigurations n) :=
  Setoid.ker (fun p : ↥(distinctConfigurations n) => Set.range p.val.val)

abbrev UnorderedConfiguration (n : ℕ) :=
  Quotient (configurationSetoid n)

def unordered {n : ℕ} (p : ↥(distinctConfigurations n)) : UnorderedConfiguration n :=
  Quotient.mk (configurationSetoid n) p

abbrev MatrixTriple (n : ℕ) := Fin 3 → Matrix (Fin n) (Fin n) ℂ

noncomputable def pullbackEntry {n : ℕ}
    (F : UnorderedConfiguration n → MatrixTriple n)
    (k : Fin 3) (i j : Fin n) (p : ↥(centeredSpace n)) : ℂ := by
  classical
  exact if h : p ∈ distinctConfigurations n then F (unordered ⟨p, h⟩) k i j else 0

def hasJointSpectrum {n : ℕ}
    (A : MatrixTriple n) (p : ↥(distinctConfigurations n)) : Prop :=
  ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ, ∀ k : Fin 3,
    A k = (↑g : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i : Fin n => p.val.val i k) *
      (↑(g⁻¹) : Matrix (Fin n) (Fin n) ℂ)

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ F : UnorderedConfiguration n → MatrixTriple n,
        (∀ (k : Fin 3) (i j : Fin n),
          AnalyticOnNhd ℂ (pullbackEntry F k i j) (distinctConfigurations n)) ∧
        (∀ p : ↥(distinctConfigurations n), hasJointSpectrum (F (unordered p)) p) := by
  sorry

end OMA.S_mo_275978
