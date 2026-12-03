import Mathlib

/-!
# Result of Larsen and Lunts on rationality of power series with coefficients in a free abelian group

Source: https://mathoverflow.net/questions/237187
Credit: @bufoproover

Let G be a free abelian group, with no finiteness assumption on its basis, and
let F be the fraction field of the integral group ring ℤ[G]. Identify each
element of G with its basis monomial of coefficient 1 in F. Let Θ consist of
the formal power series in F[[t]] whose nonzero coefficients belong to G.
A series is rational if multiplication by some nonzero polynomial in F[t]
gives a polynomial in F[t].

The question asks for a proof of the auxiliary lemma used in the proof of
Lemma 2.8 of Larsen and Lunts. Let f ∈ Θ be rational, and let q ∈ F[t] be a
polynomial of degree m such that qf ∈ F[t]. Here m is a natural number, so
the zero polynomial, whose degree is bottom, is excluded.

Suppose f₁, …, fᵣ belong to Θ and sum to f. Write gⱼⁱ for the coefficient
of tʲ in fᵢ, with j starting at 0. Assume there is a single finite set
K ⊆ G such that for every i and every j, k with |j − k| ≤ m, whenever
both gⱼⁱ and gₖⁱ are nonzero, their ratio gⱼⁱ (gₖⁱ)⁻¹ lies in K.
Assume r is minimal among all sequences with these properties for the
same f and m. The summands are indexed by Fin r, so the displayed
one-based indexing is shifted by one and the empty sum is zero.

Then for every finite set S ⊆ G there are infinitely many natural numbers
n such that, for every pair of distinct summands i and i′ and every j, k
in the inclusive window from n through n + m, the ratio gⱼⁱ (gₖⁱ′)⁻¹
lies outside S whenever both coefficients are nonzero. The indices j and
k may coincide. Infinitely many windows means that their starting indices
are arbitrarily large.
-/

namespace OMA.S_mo_237187

open scoped BigOperators

variable {G F : Type*} [CommGroup G] [Field F] [Algebra (MonoidAlgebra ℤ G) F]

noncomputable def groupCoeff (g : G) : F :=
  algebraMap (MonoidAlgebra ℤ G) F (MonoidAlgebra.single g 1)

def Theta : Set (PowerSeries F) :=
  {f | ∀ j : ℕ, PowerSeries.coeff j f ≠ 0 →
    PowerSeries.coeff j f ∈ Set.range (groupCoeff (G := G) (F := F))}

def ClearsDenominator (f : PowerSeries F) (q : Polynomial F) : Prop :=
  ∃ p : Polynomial F, (q : PowerSeries F) * f = (p : PowerSeries F)

def Admissible (m : ℕ) (f : PowerSeries F) {r : ℕ}
    (fs : Fin r → PowerSeries F) : Prop :=
  (∑ i, fs i) = f ∧
  (∀ i, fs i ∈ Theta (G := G) (F := F)) ∧
  ∃ K : Finset G, ∀ (i : Fin r) (j k : ℕ),
    Nat.dist j k ≤ m →
    PowerSeries.coeff j (fs i) ≠ 0 →
    PowerSeries.coeff k (fs i) ≠ 0 →
    PowerSeries.coeff j (fs i) / PowerSeries.coeff k (fs i) ∈
      Set.image (groupCoeff (F := F)) (K : Set G)

variable {ι : Type*}

theorem main :
    Nonempty (G ≃* Multiplicative (FreeAbelianGroup ι)) →
    IsFractionRing (MonoidAlgebra ℤ G) F →
    ∀ f : PowerSeries F, f ∈ Theta (G := G) (F := F) →
      (∃ d : Polynomial F, d ≠ 0 ∧ ClearsDenominator f d) →
      ∀ (q : Polynomial F) (m : ℕ), ClearsDenominator f q →
        q.degree = (m : WithBot ℕ) →
        ∀ (r : ℕ) (fs : Fin r → PowerSeries F),
          Admissible (G := G) m f fs →
          (∀ (s : ℕ) (gs : Fin s → PowerSeries F),
            Admissible (G := G) m f gs → r ≤ s) →
          ∀ (S : Finset G) (N : ℕ), ∃ n : ℕ, N ≤ n ∧
            ∀ i i' : Fin r, i ≠ i' →
              ∀ j k : ℕ, j ∈ Set.Icc n (n + m) → k ∈ Set.Icc n (n + m) →
                PowerSeries.coeff j (fs i) ≠ 0 →
                PowerSeries.coeff k (fs i') ≠ 0 →
                PowerSeries.coeff j (fs i) / PowerSeries.coeff k (fs i') ∉
                  Set.image (groupCoeff (F := F)) (S : Set G) := by
  sorry

end OMA.S_mo_237187
