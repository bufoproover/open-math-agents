import Mathlib

/-!
# Open subset of the commuting variety

Source: https://mathoverflow.net/questions/395155
Credit: @bufoproover

Let `C_n` be the variety of pairs of commuting `n × n` matrices over `ℂ`.
It is known to be irreducible and is conjecturally normal. Let `f` send
`(X, Y)` to `XY`, and let `C_n^0` be the inverse image of the open subset
of regular matrices in `gl(n)`, where regular means that the matrix
centralizer has dimension `n`.

Is `C_n^0` affine? Equivalently, is its complement a Cartier divisor in
`C_n`? If yes, what are the components of this divisor?

Here `n` ranges over the positive integers, rows and columns are indexed
by `Fin n`, and `C_n` is the reduced affine scheme cut out by the entries
of `XY - YX`. At a point with residue field `K`, the centralizer of the
specialized product `M = XY` is the kernel of `Z ↦ MZ - ZM` on the space
of `n × n` matrices over `K`. Since this kernel has dimension at least
`n`, rank-nullity identifies dimension `n` with nonvanishing of some
minor of size `n² - n` of the commutator map in the matrix-unit basis.
The empty minor has determinant one.

Affineness is scheme affineness. The Cartier question asks whether the
complement is the support of an effective Cartier divisor: an ideal
locally generated on basic opens by a non-zero-divisor, with radical
equal to the radical of the minor ideal. The empty divisor is allowed.
Components are irreducible components of the support with its subspace
topology.

The answer is stated for each size: the open is affine exactly when
`n = 1`, and an effective Cartier complement exists exactly when
`n = 1`. In that case the complement is empty and has no irreducible
components.
-/

namespace OMA.S_mo_395155

open AlgebraicGeometry

abbrev EntryIndex (n : ℕ) := Fin n × Fin n

abbrev PolynomialRing (n : ℕ) := MvPolynomial (Fin 2 × EntryIndex n) ℂ

noncomputable def genericMatrix (n : ℕ) (k : Fin 2) :
    Matrix (Fin n) (Fin n) (PolynomialRing n) :=
  Matrix.of fun i j => MvPolynomial.X (k, (i, j))

noncomputable def commutationIdeal (n : ℕ) : Ideal (PolynomialRing n) :=
  Ideal.span (Set.range fun ij : EntryIndex n =>
    (genericMatrix n 0 * genericMatrix n 1 -
      genericMatrix n 1 * genericMatrix n 0) ij.1 ij.2)

abbrev CoordinateRing (n : ℕ) := PolynomialRing n ⧸ (commutationIdeal n).radical

noncomputable def commutingVariety (n : ℕ) : Scheme :=
  Spec (CommRingCat.of (CoordinateRing n))

noncomputable def productCommutatorMatrix (n : ℕ) :
    Matrix (EntryIndex n) (EntryIndex n) (PolynomialRing n) :=
  let M := genericMatrix n 0 * genericMatrix n 1
  Matrix.of fun ij kl =>
    let E : Matrix (Fin n) (Fin n) (PolynomialRing n) :=
      Matrix.single kl.1 kl.2 1
    (M * E - E * M) ij.1 ij.2

noncomputable def minorIdeal (n : ℕ) : Ideal (CoordinateRing n) :=
  Ideal.span (Set.range fun rc :
      (Fin (n * n - n) ↪ EntryIndex n) × (Fin (n * n - n) ↪ EntryIndex n) =>
    Ideal.Quotient.mk (commutationIdeal n).radical
      ((productCommutatorMatrix n).submatrix rc.1 rc.2).det)

noncomputable def regularProductOpen (n : ℕ) : (commutingVariety n).Opens := by
  change TopologicalSpace.Opens (PrimeSpectrum (CoordinateRing n))
  exact ⨆ f : ↥(minorIdeal n), PrimeSpectrum.basicOpen (f : CoordinateRing n)

def IsCartierComplementIdeal (n : ℕ) (I : Ideal (CoordinateRing n)) : Prop :=
  I.radical = (minorIdeal n).radical ∧
    ∀ p : PrimeSpectrum (CoordinateRing n), ∃ s : CoordinateRing n,
      s ∉ p.asIdeal ∧
        ∃ a : Localization.Away s, a ∈ nonZeroDivisors (Localization.Away s) ∧
          Ideal.map (algebraMap (CoordinateRing n) (Localization.Away s)) I =
            Ideal.span {a}

theorem main : ∀ n : ℕ, 0 < n →
    (IsAffineOpen (regularProductOpen n) ↔ n = 1) ∧
      ((∃ I : Ideal (CoordinateRing n), IsCartierComplementIdeal n I) ↔ n = 1) ∧
      (∀ I : Ideal (CoordinateRing n), IsCartierComplementIdeal n I →
        irreducibleComponents
          ↥(PrimeSpectrum.zeroLocus (I : Set (CoordinateRing n))) = ∅) := by
  sorry

end OMA.S_mo_395155
