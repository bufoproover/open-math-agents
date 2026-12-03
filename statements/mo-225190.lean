import Mathlib

/-!
# irreducibility of linear intersection?

Source: https://mathoverflow.net/questions/225190
Credit: @bufoproover

Let `Gr(k,n)` be the Grassmannian of `k`-dimensional complex linear subspaces
through the origin in `ℂ^n`, where `0 ≤ k ≤ n` and coordinates are indexed by
`Fin n`. Fix a nonsingular affine algebraic variety `X` in `ℂ^n`, taken to be
a Zariski-closed irreducible set whose reduced coordinate ring is smooth over
`ℂ`. Let `Z` consist of the planes `L` for which `L ∩ X` has dimension at
least one. If some `L` in `Z` has irreducible intersection `L ∩ X`, must
`L' ∩ X` be irreducible for a generic `L'` in `Z`?

The Grassmannian has the Zariski topology, presented as the quotient topology
from full-row-rank `k` by `n` matrices under the row-span map. Generic means
on a dense open subset of `Z` in its induced topology. The intersections
are taken as reduced algebraic sets: dimension is the Krull dimension of
their coordinate rings, and irreducibility means that their vanishing ideals
are prime.

The answer is negative in general. The source suggests that Bertini's theorem
gives an affirmative answer when `dim X ≥ n - k + 1 ≥ 2`; this is not a
hypothesis of the general question.
-/

namespace OMA.S_mo_225190

abbrev Gr (k n : ℕ) :=
  {L : Submodule ℂ (Fin n → ℂ) // Module.finrank ℂ ↥L = k}

def affineZariski (ι : Type) : TopologicalSpace (ι → ℂ) :=
  TopologicalSpace.generateFrom
    {U | ∃ I : Ideal (MvPolynomial ι ℂ), U = (MvPolynomial.zeroLocus ℂ I)ᶜ}

def rowSpan {k n : ℕ} (A : (Fin k × Fin n) → ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (Set.range (fun (i : Fin k) (j : Fin n) => A (i, j)))

def grassmannZariski (k n : ℕ) : TopologicalSpace (Gr k n) :=
  TopologicalSpace.coinduced
    (fun A : {A : (Fin k × Fin n) → ℂ // Module.finrank ℂ ↥(rowSpan A) = k} =>
      (⟨rowSpan A.val, A.property⟩ : Gr k n))
    (TopologicalSpace.induced Subtype.val (affineZariski (Fin k × Fin n)))

abbrev CoordinateRing {n : ℕ} (Y : Set (Fin n → ℂ)) :=
  MvPolynomial (Fin n) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ Y

def linearSection {k n : ℕ} (X : Set (Fin n → ℂ)) (L : Gr k n) :
    Set (Fin n → ℂ) :=
  (L.val : Set (Fin n → ℂ)) ∩ X

def sectionLocus {n : ℕ} (k : ℕ) (X : Set (Fin n → ℂ)) : Set (Gr k n) :=
  {L | 1 ≤ ringKrullDim (CoordinateRing (linearSection X L))}

def genericallyIrreducible {n : ℕ} (k : ℕ) (X : Set (Fin n → ℂ)) : Prop :=
  letI : TopologicalSpace (Gr k n) := grassmannZariski k n
  ∃ U : Set (↥(sectionLocus k X)), IsOpen U ∧ Dense U ∧
    ∀ L ∈ U, (MvPolynomial.vanishingIdeal ℂ (linearSection X L.val)).IsPrime

theorem main :
    ¬ (∀ (n k : ℕ), k ≤ n → ∀ X : Set (Fin n → ℂ),
      X = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ X) →
      (MvPolynomial.vanishingIdeal ℂ X).IsPrime →
      Algebra.Smooth ℂ (CoordinateRing X) →
      (∃ L : ↥(sectionLocus k X),
        (MvPolynomial.vanishingIdeal ℂ (linearSection X L.val)).IsPrime) →
      genericallyIrreducible k X) := by
  sorry

end OMA.S_mo_225190
