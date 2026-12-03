import Mathlib

/-!
# Catenarity and epimorphisms of rings

Source: https://mathoverflow.net/questions/332659
Credit: @bufoproover

Quotients by ideals and localizations at subsets of a catenary commutative
ring are catenary. Here localization at a subset means localization at the
multiplicative submonoid it generates. Does catenarity also pass from R to R'
along every epimorphism f : R → R' of commutative rings? The statement below
asserts an affirmative answer. Epimorphism is meant categorically; f need not
be surjective. ([mathoverflow.net](https://mathoverflow.net/questions/332659/catenarity-and-epimorphisms-of-rings))

No Noetherian hypothesis is imposed. For every pair of prime ideals p ⊊ q,
ordered by inclusion, catenarity requires that all inclusion-maximal chains
in the closed interval from p to q be finite and have a common length.
These are the saturated chains from p to q, and length counts strict
inclusions: a chain of length n contains n + 1 primes. ([stacks.math.columbia.edu](https://stacks.math.columbia.edu/tag/00NH))
-/

namespace OMA.S_mo_332659

open CategoryTheory

def IsCatenary (R : Type*) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, p < q →
    ∃ n : ℕ, ∀ s : Set ↥(Set.Icc p q),
      IsMaxChain (· ≤ ·) s → s.Finite ∧ s.ncard = n + 1

theorem main :
    ∀ (R R' : CommRingCat) (f : R ⟶ R'),
      IsCatenary R → CategoryTheory.Epi f → IsCatenary R' := by
  sorry

end OMA.S_mo_332659
