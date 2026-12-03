import Mathlib

/-!
# Counting chain maps

Source: https://mathoverflow.net/questions/211449
Credit: @bufoproover

Let `F` be a field and let `C` and `K` be bounded chain complexes of
`F`-vector spaces. Degrees are indexed by the natural numbers, starting at
zero, and differentials lower degree by one. Bounded means that each
complex is zero in every degree at or above some bound. The individual
terms are not assumed to be finite-dimensional.

What is the dimension of the `F`-vector space `W` of chain maps from `C`
to `K`? A chain map is a degree-preserving family of linear maps that
commutes with the differentials, with no quotient by chain homotopy.
The suggestion that `W` is a proper subspace of the direct sum of the
degreewise map spaces and is finite-dimensional is not an assumption.

The dimension is the cardinal sum over all degrees `n` of two contributions:
the dimension of the space of linear maps from the degree `n` homology of
`C` to the degree `n` cycles of `K`, and the dimension of the space of
linear maps from the image of the outgoing differential of `C` in degree
`n` to `K.X n`. In degree zero the outgoing differential is zero, so the
cycles are all of `K.X 0` and the image term contributes zero.
-/

namespace OMA.S_mo_211449

open CategoryTheory CategoryTheory.Limits

variable (F : Type*) [Field F]
variable (C K : ChainComplex (ModuleCat F) ℕ)

theorem main :
    (∃ N : ℕ, ∀ n ≥ N, IsZero (C.X n)) →
    (∃ N : ℕ, ∀ n ≥ N, IsZero (K.X n)) →
    Module.rank F (C ⟶ K) =
      Cardinal.sum (fun n : ℕ =>
        Module.rank F (C.homology n ⟶ K.cycles n) +
          Module.rank F (image (C.d n (n - 1)) ⟶ K.X n)) := by
  sorry

end OMA.S_mo_211449
