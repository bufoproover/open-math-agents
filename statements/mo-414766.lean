import Mathlib

/-!
# Algebraically characterizing morphisms of commutative rings that are a homeomorphism on the prime spectra

Source: https://mathoverflow.net/questions/414766
Credit: @bufoproover

Let φ : A → B be a unit-preserving homomorphism of commutative rings, with
the zero ring allowed. Can one characterize, purely in ring-theoretic terms,
when the map Spec B → Spec A sending each prime ideal to its inverse image
is a homeomorphism for the Zariski topologies? The preferred characterization
is a single first-order sentence in the two-sorted language of the rings and
φ. Quantification over natural numbers or polynomials is also acceptable,
but quantification over ideals or other subsets of the rings is not.

The criterion below uses natural numbers and finite tuples of ring elements.
For a tuple d of length m, indexed from 0 through m − 1, write R(c; d) if
some positive integer power of c is a sum of the entries of d multiplied by
coefficients in the same ring. Length zero is allowed, with empty sum zero.

The criterion has two conditions. First, for every c and every finite tuple d
in A, if R holds for their images in B, it already holds in A. Second, for
every b in B there is a finite tuple a in A such that R holds for b with the
tuple of images of a, and for each image of an entry of a with the
one-entry tuple consisting of b.
-/

namespace OMA.S_mo_414766

open scoped BigOperators

def PowerCombination {R : Type*} [CommRing R] {m : ℕ}
    (c : R) (d : Fin m → R) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ r : Fin m → R,
    c ^ n = ∑ i : Fin m, r i * d i

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B]

theorem main :
    ∀ (φ : A →+* B),
      IsHomeomorph (PrimeSpectrum.comap φ) ↔
        (∀ (m : ℕ) (c : A) (d : Fin m → A),
          PowerCombination (φ c) (fun i : Fin m => φ (d i)) →
            PowerCombination c d) ∧
        (∀ b : B, ∃ (m : ℕ) (a : Fin m → A),
          PowerCombination b (fun i : Fin m => φ (a i)) ∧
            ∀ i : Fin m, PowerCombination (φ (a i)) (fun _ : Fin 1 => b)) := by
  sorry

end OMA.S_mo_414766
